import ProximityPrize.SubmissionLower.RevisedNorth053
set_option linter.all false
set_option Elab.async false

section AgMerge_RevisedNorth054
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzHom -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
structure Map2 where
  D : Panel
  U : Panel
  V : Panel
def index (d : Exp) := d 0 + 2*d 1
namespace Map2
variable (M : Map2) {n : ℕ} {P : Panel}
def mono (n : ℕ) (d : Exp) (a : L) :=
  MvPolynomial.C a * M.U^(d 0) * M.V^(d 1) * xVar^(d 2) * zVar^(d 3) * M.D^(n-index d)
def lift (n : ℕ) (P : Panel) := ∑ d ∈ P.support, M.mono n d (P.coeff d)
theorem index_bound {d : Exp} (hx : jdeg P + degreeOf 1 P ≤ n) (hd : d ∈ P.support) :
    index d ≤ n := by
  have h₀ := jdeg_index hd
  have h₁ := le_degreeOf_of_mem_support 1 hd
  unfold index
  omega
variable {R : Type} [CommRing R] (ρ τ : Panel →+* R)
structure Respects : Prop where
  ground : ∀ a, ρ (MvPolynomial.C a) = τ (MvPolynomial.C a)
  x : ρ xVar = τ xVar
  z : ρ zVar = τ zVar
  u : ρ M.U = ρ M.D * τ uVar
  v : ρ M.V = ρ M.D^2 * τ vVar
variable {M ρ τ}
theorem Respects.read_mono (h : M.Respects ρ τ) {d : Exp} (hn : index d ≤ n) (a : L) :
    ρ (M.mono n d a) = ρ M.D^n * τ (monomial d a) := by
  have he : ρ M.D^n = ρ M.D^(d 0) * (ρ M.D^2)^(d 1) * ρ M.D^(n-index d) := by
    rw [← pow_mul,← pow_add,← pow_add,show d 0+2*d 1 = index d by rfl,Nat.add_sub_of_le hn]
  rw [he,mono,monomial4]
  simp only [map_mul,map_pow,h.ground,h.x,h.z,h.u,h.v,mul_pow]
  ring
theorem Respects.read (h : M.Respects ρ τ) (hx : jdeg P + degreeOf 1 P ≤ n) :
    ρ (M.lift n P) = ρ M.D^n * τ P := by
  rw [lift,map_sum]
  conv_rhs => rhs; rw [P.as_sum,map_sum]
  rw [mul_sum]
  exact sum_congr rfl fun d hd => h.read_mono (index_bound hx hd) _
theorem Respects.zero (h : M.Respects ρ τ) (hx : jdeg P + degreeOf 1 P ≤ n)
    (he : τ P = 0) : ρ (M.lift n P) = 0 := by
  rw [h.read hx,he,mul_zero]
theorem mono_wt (M : Map2) (w : Fin 4 → ℕ) (n : ℕ) (d : Exp) (a : L) :
    weightedTotalDegree w (M.mono n d a) ≤
      d 0 * weightedTotalDegree w M.U + d 1 * weightedTotalDegree w M.V +
      d 2*w 2 + d 3*w 3 + (n-index d)*weightedTotalDegree w M.D := by
  refine (weightedTotalDegree_mul_le ..).trans (Nat.add_le_add ?_ (weightedTotalDegree_pow_le ..))
  refine (weightedTotalDegree_mul_le ..).trans (Nat.add_le_add ?_ ?_)
  · refine (weightedTotalDegree_mul_le ..).trans (Nat.add_le_add ?_ ?_)
    · refine (weightedTotalDegree_mul_le ..).trans (Nat.add_le_add ?_ (weightedTotalDegree_pow_le ..))
      refine (weightedTotalDegree_mul_le ..).trans ?_
      rw [weightedTotalDegree_C,zero_add]
      exact weightedTotalDegree_pow_le ..
    · refine (weightedTotalDegree_pow_le ..).trans ?_
      rw [wt_var]
  · refine (weightedTotalDegree_pow_le ..).trans ?_
    rw [wt_var]
theorem mono_deg (M : Map2) (i : Fin 4) (hi : i ≠ 2) (n : ℕ) (d : Exp) (a : L) :
    degreeOf i (M.mono n d a) ≤
      d 0 * degreeOf i M.U + d 1 * degreeOf i M.V + (if i = 3 then d 3 else 0) +
      (n-index d)*degreeOf i M.D := by
  have he := mono_wt M (Pi.single i 1) n d a
  fin_cases i <;> simp at he hi ⊢ <;> exact he
end Map2
end Pressure
end Quartz72
end
end

/- QuartzGauge -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Map2
variable {M : Map2} {d : Exp} {P : Panel} {n : ℕ}
structure Linear (M : Map2) : Prop where
  hd : jdeg M.D = 0
  hu : jdeg M.U ≤ 1
  hv : jdeg M.V ≤ 1
  hs : degreeOf 1 M.U = 0
theorem Linear.mono_jet (h : M.Linear) (n : ℕ) (d : Exp) (a : L) :
    jdeg (M.mono n d a) ≤ d 0+d 1 := by
  refine (mono_wt ..).trans ?_
  have hu := Nat.mul_le_mul_left (d 0) h.hu
  have hv := Nat.mul_le_mul_left (d 1) h.hv
  have hd := h.hd
  unfold jdeg at hu hv hd
  simp [hd]
  omega
theorem Linear.mono_slope (h : M.Linear) (n : ℕ) (d : Exp) (a : L) :
    degreeOf 1 (M.mono n d a) ≤ d 1 := by
  refine (mono_deg M 1 (by decide) ..).trans ?_
  have hd : degreeOf 1 M.D = 0 := Nat.eq_zero_of_le_zero ((degree1 _).trans h.hd.le)
  have hv := Nat.mul_le_mul_left (d 1) ((degree1 M.V).trans h.hv)
  simp [hd,h.hs]
  simpa using hv
theorem Linear.jet (h : M.Linear) (n : ℕ) (P : Panel) :
    jdeg (M.lift n P) ≤ jdeg P :=
  wt_sum _ _ _ fun _ hd => (h.mono_jet ..).trans (jdeg_index hd)
theorem Linear.slope (h : M.Linear) (n : ℕ) (P : Panel) :
    degreeOf 1 (M.lift n P) ≤ degreeOf 1 P :=
  (degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr fun _ hd =>
    (h.mono_slope ..).trans (le_degreeOf_of_mem_support 1 hd))
theorem Linear.thin (h : M.Linear) (n : ℕ) (hp : Thin P) : Thin (M.lift n P) := by
  intro d hd
  obtain ⟨e,he,hm⟩ := mem_biUnion.mp (support_sum hd)
  rcases hp e he with hh|hh
  · exact Or.inl (Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 1 hm).trans
      ((h.mono_slope ..).trans hh.le)))
  · exact Or.inr ((jdeg_index hm).trans ((h.mono_jet ..).trans hh))
theorem seed_out (h₀ : degreeOf 3 M.D = 0) (h₁ : degreeOf 3 M.U ≤ 1)
    (h₂ : degreeOf 3 M.V ≤ 1) (n : ℕ) (P : Panel) :
    degreeOf 3 (M.lift n P) ≤ degreeOf 3 P + jdeg P := by
  refine (degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr fun d hd =>
    (mono_deg M 3 (by decide) ..).trans ?_)
  have hu := Nat.mul_le_mul_left (d 0) h₁
  have hv := Nat.mul_le_mul_left (d 1) h₂
  have hz := le_degreeOf_of_mem_support 3 hd
  have hj := jdeg_index hd
  simp only [h₀,↓reduceIte,mul_zero,add_zero]
  omega
theorem seed_in (h₀ : degreeOf 3 M.D ≤ 1) (h₁ : degreeOf 3 M.U ≤ 1)
    (h₂ : degreeOf 3 M.V ≤ 2) (hx : jdeg P + degreeOf 1 P ≤ n) :
    degreeOf 3 (M.lift n P) ≤ degreeOf 3 P + n := by
  refine (degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr fun d hd =>
    (mono_deg M 3 (by decide) ..).trans ?_)
  have hu := Nat.mul_le_mul_left (d 0) h₁
  have hv := Nat.mul_le_mul_left (d 1) h₂
  have hz := le_degreeOf_of_mem_support 3 hd
  have ht := Nat.mul_le_mul_left (n-index d) h₀
  have hh := index_bound hx hd
  simp only [↓reduceIte]
  unfold index at *
  omega
end Map2
end Pressure
end Quartz72
end
end

/- QuartzSwap -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
structure Switch where
  B : Panel
  F : Panel
  G : Panel
namespace Switch
variable (J : Switch) {P : Panel} {n : ℕ}
def rev : Switch := ⟨J.F,J.B,-J.G⟩
def N := J.F * uVar + J.G
def dN := pderiv 2 J.F * uVar + J.F * vVar + pderiv 2 J.G
def map2 : Map2 := ⟨J.B,J.N,J.B*J.dN-pderiv 2 J.B*J.N⟩
structure Base : Prop where
  b : jdeg J.B = 0
  f : jdeg J.F = 0
  g : jdeg J.G = 0
  bn : J.B ≠ 0
  fn : J.F ≠ 0
variable {J}
theorem base_deriv (h : jdeg P = 0) : jdeg (pderiv 2 P) = 0 := by
  apply Nat.eq_zero_of_le_zero
  refine jdeg_le.mpr fun d hd => ?_
  have he := (jdeg_index (derivative_index hd)).trans h.le
  simpa using he
theorem base_slope (h : jdeg P = 0) : degreeOf 1 P = 0 :=
  Nat.eq_zero_of_le_zero ((degree1 P).trans h.le)
theorem Base.revBase (h : J.Base) : J.rev.Base where
  b := h.f
  f := h.b
  g := by
    apply Nat.eq_zero_of_le_zero
    apply jdeg_le.mpr
    intro d hd
    have hd' : d ∈ J.G.support := by
      rw [mem_support_iff] at *
      change (-J.G).coeff d ≠ 0 at hd
      simpa using hd
    exact (jdeg_index hd').trans h.g.le
  bn := h.fn
  fn := h.bn
theorem Base.base_linear (h : J.Base) : J.map2.Linear := by
  have hu : jdeg uVar = 1 := wt_var _ _
  have hv : jdeg vVar = 1 := wt_var _ _
  have hm : jdeg J.N ≤ 1 := by
    refine (wt_add ..).trans (max_le ((weightedTotalDegree_mul_le ..).trans ?_)
      (h.g.le.trans (Nat.zero_le _)))
    change jdeg J.F + jdeg uVar ≤ 1
    rw [h.f,hu]
  have hn : jdeg J.dN ≤ 1 := by
    refine (wt_add ..).trans (max_le ((wt_add ..).trans (max_le
      ((weightedTotalDegree_mul_le ..).trans ?_) ((weightedTotalDegree_mul_le ..).trans ?_)))
      ((base_deriv h.g).le.trans (Nat.zero_le _)))
    · change jdeg (pderiv 2 J.F) + jdeg uVar ≤ 1
      rw [base_deriv h.f,hu]
    · change jdeg J.F + jdeg vVar ≤ 1
      rw [h.f,hv]
  refine ⟨h.b,hm,?_,?_⟩
  · refine (wt_sub ..).trans (max_le ((weightedTotalDegree_mul_le ..).trans ?_)
      ((weightedTotalDegree_mul_le ..).trans ?_))
    · change jdeg J.B + jdeg J.dN ≤ 1
      rwa [h.b,zero_add]
    · change jdeg (pderiv 2 J.B) + jdeg J.N ≤ 1
      rwa [base_deriv h.b,zero_add]
  · apply Nat.eq_zero_of_le_zero
    refine (degreeOf_add_le ..).trans (max_le ((degreeOf_mul_le ..).trans ?_)
      (base_slope h.g).le)
    rw [base_slope h.f,uVar,degreeOf_X_of_ne (by decide : (1 : Fin 4) ≠ 0)]
theorem Base.out_seed (h : J.Base)
    (hb : degreeOf 3 J.B = 0) (hf : degreeOf 3 J.F ≤ 1) (hg : degreeOf 3 J.G ≤ 1)
    (n : ℕ) (P : Panel) :
    degreeOf 3 (J.map2.lift n P) ≤ degreeOf 3 P + jdeg P := by
  have hu : degreeOf 3 J.N ≤ 1 := by
    refine (degreeOf_add_le ..).trans (max_le ((degreeOf_mul_le ..).trans ?_) hg)
    simpa [uVar,degreeOf_X] using hf
  have hd : degreeOf 3 J.dN ≤ 1 := by
    refine (degreeOf_add_le ..).trans (max_le ((degreeOf_add_le ..).trans (max_le
      ((degreeOf_mul_le ..).trans ?_) ((degreeOf_mul_le ..).trans ?_)))
      ((degreeOf_pderiv_le ..).trans hg))
    · simpa [uVar,degreeOf_X] using (degreeOf_pderiv_le 2 3 J.F).trans hf
    · simpa [vVar,degreeOf_X] using hf
  refine Map2.seed_out hb hu ?_ n P
  refine (degreeOf_sub_le ..).trans (max_le ((degreeOf_mul_le ..).trans ?_)
    ((degreeOf_mul_le ..).trans ?_))
  · rwa [hb,zero_add]
  · exact (Nat.add_le_add ((degreeOf_pderiv_le ..).trans hb.le) hu).trans (by decide)
theorem Base.in_seed (h : J.Base)
    (hb : degreeOf 3 J.B = 0) (hf : degreeOf 3 J.F ≤ 1) (hg : degreeOf 3 J.G ≤ 1)
    (hx : jdeg P + degreeOf 1 P ≤ n) :
    degreeOf 3 (J.rev.map2.lift n P) ≤ degreeOf 3 P + n := by
  have hg' : degreeOf 3 (-J.G) ≤ 1 := by
    rw [degreeOf_neg]
    exact hg
  have hu : degreeOf 3 J.rev.N ≤ 1 := by
    refine (degreeOf_add_le ..).trans (max_le ((degreeOf_mul_le ..).trans ?_) hg')
    simp [rev,hb,uVar,degreeOf_X]
  have hd : degreeOf 3 J.rev.dN ≤ 1 := by
    refine (degreeOf_add_le ..).trans (max_le ((degreeOf_add_le ..).trans (max_le
      ((degreeOf_mul_le ..).trans ?_) ((degreeOf_mul_le ..).trans ?_)))
      ((degreeOf_pderiv_le ..).trans hg'))
    · have he := (degreeOf_pderiv_le 2 3 J.B).trans hb.le
      simp [rev,uVar,degreeOf_X]
      omega
    · simp [rev,hb,vVar,degreeOf_X]
  refine Map2.seed_in hf hu ?_ hx
  refine (degreeOf_sub_le ..).trans (max_le ((degreeOf_mul_le ..).trans ?_)
    ((degreeOf_mul_le ..).trans ?_))
  · exact Nat.add_le_add hf hd
  · exact Nat.add_le_add ((degreeOf_pderiv_le ..).trans hf) hu
end Switch
end Pressure
end Quartz72
end
end

/- QuartzInverse -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Switch
abbrev FieldP := FractionRing Panel
abbrev inc := algebraMap Panel FieldP
def backU (J : Switch) := (inc J.B * inc uVar-inc J.G)/inc J.F
def backV (J : Switch) :=
  (inc J.B * inc vVar+inc (pderiv 2 J.B)*inc uVar-
    inc (pderiv 2 J.F)*J.backU-inc (pderiv 2 J.G))/inc J.F
def back (J : Switch) : Panel →+* FieldP :=
  eval₂Hom (inc.comp MvPolynomial.C) ![J.backU,J.backV,inc xVar,inc zVar]
theorem back_u (J : Switch) : J.back uVar = J.backU := eval₂Hom_X' ..
theorem back_v (J : Switch) : J.back vVar = J.backV := eval₂Hom_X' ..
theorem inc_ne {P : Panel} (hn : P ≠ 0) : inc P ≠ 0 :=
  (map_ne_zero_iff inc (IsFractionRing.injective Panel FieldP)).mpr hn
theorem fixed_base (J : Switch) {P : Panel} (hp : jdeg P = 0) : J.back P = inc P := by
  rw [P.as_sum,map_sum,map_sum]
  refine sum_congr rfl fun d hd => ?_
  have hx := (jdeg_index hd).trans hp.le
  rw [monomial4,show d 0 = 0 by omega,show d 1 = 0 by omega,pow_zero,pow_zero]
  simp [back,xVar,zVar]
variable {J : Switch}
theorem Base.back_N (h : J.Base) : J.back J.N = inc J.B * inc uVar := by
  rw [N,map_add,map_mul,fixed_base _ h.f,fixed_base _ h.g]
  rw [back_u]
  rw [backU,mul_div_cancel₀ _ (inc_ne h.fn),sub_add_cancel]
theorem Base.back_dN (h : J.Base) :
    J.back J.dN = inc J.B * inc vVar + inc (pderiv 2 J.B)*inc uVar := by
  rw [dN,map_add,map_add,map_mul,map_mul,fixed_base _ (base_deriv h.f),
    fixed_base _ h.f,fixed_base _ (base_deriv h.g)]
  rw [back_u,back_v]
  rw [backV,mul_div_cancel₀ _ (inc_ne h.fn)]
  ring
theorem Base.back_spec (h : J.Base) : J.map2.Respects J.back inc := by
  refine ⟨fun a => eval₂Hom_C ..,eval₂Hom_X' ..,eval₂Hom_X' ..,?_,?_⟩
  · change J.back J.N = J.back J.B * inc uVar
    rw [h.back_N,fixed_base _ h.b]
  · change J.back (J.B * J.dN - pderiv 2 J.B * J.N) = J.back J.B ^ 2 * inc vVar
    rw [map_sub,map_mul,map_mul,h.back_N,h.back_dN,fixed_base _ h.b,
      fixed_base _ (base_deriv h.b)]
    ring
theorem Base.lift_ne (h : J.Base) {P : Panel} {n : ℕ} (hn : P ≠ 0)
    (hx : jdeg P + degreeOf 1 P ≤ n) : J.map2.lift n P ≠ 0 := by
  intro hz
  have he := h.back_spec.read hx
  rw [hz,map_zero] at he
  have hm : J.back J.map2.D ≠ 0 := (fixed_base J h.b).trans_ne (inc_ne h.bn)
  exact mul_ne_zero (pow_ne_zero _ hm) (inc_ne hn) he.symm
end Switch
end Pressure
end Quartz72
end
end

/- QuartzFitted -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
lemma derivative_static {P : Panel} (hp : jdeg P = 0) (f : Polynomial L) (z : L) :
    sample f z (pderiv 2 P) = (sample f z P).derivative := by
  rw [P.as_sum,map_sum,map_sum,map_sum,map_sum]
  refine sum_congr rfl fun d hd => ?_
  have h := (jdeg_index hd).trans hp.le
  have hx : d 0 = 0 := by omega
  have hv : d 1 = 0 := by omega
  rw [monomial4,hx,hv,pow_zero,pow_zero,one_mul,one_mul,pderiv_C_mul,pderiv_mul,
    pderiv_pow,pderiv_pow]
  simp [sample,insert,xVar,zVar,pderiv_X,Polynomial.derivative_pow]
theorem read_u (f : Polynomial L) (z : L) : sample f z uVar = f := insert_U ..
theorem read_v (f : Polynomial L) (z : L) : sample f z vVar = f.derivative := insert_V ..
namespace Switch
variable {J : Switch} {f g : Polynomial L} {z : L}
def Fit (J : Switch) (f g : Polynomial L) (z : L) : Prop :=
  sample f z J.B * g = sample f z J.F * f + sample f z J.G
theorem Base.fit_rev (h : J.Base) (hh : J.Fit f g z) : J.rev.Fit g f z := by
  change sample g z J.F * f = sample g z J.B * g + sample g z (-J.G)
  rw [map_neg,sample_fixed h.f g f,sample_fixed h.b g f,sample_fixed h.g g f,hh]
  ring
theorem Base.fit_spec (h : J.Base) (hh : J.Fit f g z) :
    J.map2.Respects (sample f z) (sample g z) := by
  refine ⟨fun a => by rw [sample,sample,insert_C,insert_C],
    by rw [sample,sample,insert_X,insert_X],
    by rw [sample,sample,insert_Z,insert_Z],?_,?_⟩
  · change sample f z (J.F*uVar+J.G) = sample f z J.B * sample g z uVar
    rw [map_add,map_mul,read_u,read_u]
    exact hh.symm
  · change sample f z (J.B*J.dN-pderiv 2 J.B*J.N) = sample f z J.B ^ 2 * sample g z vVar
    have hd := congrArg Polynomial.derivative hh
    rw [Polynomial.derivative_mul,Polynomial.derivative_add,Polynomial.derivative_mul] at hd
    have hN : sample f z J.N = sample f z J.B * g := by
      rw [N,map_add,map_mul,read_u]
      exact hh.symm
    have hdN : sample f z J.dN = (sample f z J.B).derivative * g +
        sample f z J.B * g.derivative := by
      rw [dN,map_add,map_add,map_mul,map_mul,derivative_static h.f,derivative_static h.g,read_u,read_v]
      exact hd.symm
    rw [map_sub,map_mul,map_mul,hN,hdN,derivative_static h.b,read_v]
    change _ = sample f z J.B ^ 2 * g.derivative
    ring
end Switch
end Pressure
end Quartz72
end
end

/- QuartzPrimitive -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
variable {ι κ : Type} [Fintype ι]
theorem normalize_aux (M : κ → ι → Polynomial L) (x : L)
    (v : ι → Polynomial L) (i : ι) (hn : v i ≠ 0)
    (hv : ∀ z, ∑ j, v j * M z j = 0) :
    ∃ w : ι → Polynomial L, (∃ j, (w j).eval x ≠ 0) ∧ ∀ z, ∑ j, w j * M z j = 0 := by
  by_cases hp : ∃ j, (v j).eval x ≠ 0
  · exact ⟨v,hp,hv⟩
  push Not at hp
  have hd (j : ι) := Polynomial.dvd_iff_isRoot.mpr (show (v j).IsRoot x from hp j)
  choose u hu using hd
  have hn' : u i ≠ 0 := by
    intro h
    exact hn ((hu i).trans (by rw [h,mul_zero]))
  have hv' (z : κ) : ∑ j, u j * M z j = 0 := by
    apply (mul_eq_zero.mp (show (Polynomial.X-Polynomial.C x) * (∑ j, u j * M z j) = 0 from ?_)).resolve_left
      (Polynomial.X_sub_C_ne_zero x)
    rw [mul_sum]
    simpa only [hu,mul_assoc] using hv z
  exact normalize_aux M x u i hn' hv'
termination_by (v i).natDegree
decreasing_by
  rw [hu i,Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) hn',Polynomial.natDegree_X_sub_C]
  omega
theorem normalize (M : κ → ι → Polynomial L) (x : L)
    (v : ι → XField) (hn : v ≠ 0)
    (hv : ∀ z, ∑ j, v j * algebraMap (Polynomial L) XField (M z j) = 0) :
    ∃ w : ι → Polynomial L, (∃ j, (w j).eval x ≠ 0) ∧ ∀ z, ∑ j, w j * M z j = 0 := by
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (Polynomial L)) v
  have hu (j : ι) : ∃ f : Polynomial L, algebraMap (Polynomial L) XField f =
      algebraMap (Polynomial L) XField b.val * v j := by
    rw [← Algebra.smul_def]
    exact hb j
  choose u h using hu
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  refine normalize_aux M x u i ?_ ?_
  · have hb' : b.val ≠ 0 := nonZeroDivisors.ne_zero b.property
    have hb'' := (map_ne_zero_iff _ (RatFunc.algebraMap_injective L)).mpr hb'
    intro hz
    have he := h i
    rw [hz,map_zero] at he
    exact mul_ne_zero hb'' hi he.symm
  · intro z
    apply RatFunc.algebraMap_injective L
    rw [map_sum,map_zero]
    simp only [map_mul,h,mul_assoc,← mul_sum,hv,mul_zero]
end Sheet
end Quartz72
end
end

/- QuartzAxisSix -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
namespace Six
abbrev Spot (e : ℕ) := Fin 6 × Fin (e+1)
variable {e : ℕ}
section Algebra
variable {R : Type} [CommRing R]
def jets (u v : R) : Fin 6 → R := ![1,u,u^2,v,u*v,u^3]
def entry (e : ℕ) (u v z : R) (i : Spot e) := z^(i.2 : ℕ) * jets u v i.1
def coef (P : Spot e → R) (z : R) (i : Fin 6) := ∑ k : Fin (e+1), P (i,k) * z^(k:ℕ)
def value6 (P : Spot e → R) (u v z : R) :=
  coef P z 0 + coef P z 1 * u + coef P z 2 * u^2 + coef P z 3 * v + coef P z 4 * (u*v) + coef P z 5 * u^3
theorem entry_eq (P : Spot e → R) (u v z : R) :
    ∑ i, P i * entry e u v z i = value6 P u v z := by
  rw [Fintype.sum_prod_type]
  have h (i : Fin 6) :
      (∑ k, P (i,k) * entry e u v z (i,k)) = coef P z i * jets u v i := by
    simp only [entry,coef,sum_mul,mul_assoc]
  simp_rw [h]
  rw [Fin.sum_univ_six]
  change coef P z 0 * 1 + _ + _ + _ + _ + _ = _
  rw [mul_one]
  rfl
theorem entry_map {S : Type} [CommRing S] (j : R →+* S) (u v z : R) (i : Spot e) :
    j (entry e u v z i) = entry e (j u) (j v) (j z) i := by
  have h (a : Fin 6) : j (jets u v a) = jets (j u) (j v) a := by
    fin_cases a <;> simp [jets]
  rw [entry,entry,map_mul,map_pow,h]
def center (P : Spot e → R) (y : R) (i : Spot e) :=
  ![P (0,i.2) + P (1,i.2)*y + P (2,i.2)*y^2 + P (5,i.2)*y^3,
    P (1,i.2) + 2*P (2,i.2)*y + 3*P (5,i.2)*y^2, P (2,i.2) + 3*P (5,i.2)*y,
    P (3,i.2) + P (4,i.2)*y,P (4,i.2),P (5,i.2)] i.1
theorem center_ne {P : Spot e → R} (hn : P ≠ 0) (y : R) : center P y ≠ 0 := by
  intro hz
  apply hn
  funext i
  obtain ⟨a,k⟩ := i
  have h₅ : P (5,k) = 0 := congrFun hz (5,k)
  have h₂ : P (2,k) + 3*P (5,k)*y = 0 := congrFun hz (2,k)
  simp only [h₅,mul_zero,zero_mul,add_zero] at h₂
  have h₄ : P (4,k) = 0 := congrFun hz (4,k)
  have h₁ : P (1,k) + 2*P (2,k)*y + 3*P (5,k)*y^2 = 0 := congrFun hz (1,k)
  have h₃ : P (3,k) + P (4,k)*y = 0 := congrFun hz (3,k)
  simp only [h₂,h₄,h₅,mul_zero,zero_mul,add_zero] at h₁ h₃
  have h₀ : P (0,k) + P (1,k)*y + P (2,k)*y^2 + P (5,k)*y^3 = 0 := congrFun hz (0,k)
  simp only [h₁,h₂,h₅,zero_mul,add_zero] at h₀
  fin_cases a
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄
  · exact h₅
theorem center_eq (P : Spot e → R) (y u v z : R) :
    value6 (center P y) (u-y) v z = value6 P u v z := by
  have h₀ : coef (center P y) z 0 = coef P z 0 + coef P z 1*y + coef P z 2*y^2 + coef P z 5*y^3 := by
    simp only [coef,sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    change (P (0,i) + P (1,i)*y + P (2,i)*y^2 + P (5,i)*y^3) * z^(i:ℕ) = _
    ring
  have h₁ : coef (center P y) z 1 = coef P z 1 + 2*coef P z 2*y + 3*coef P z 5*y^2 := by
    simp only [coef,mul_sum,sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    change (P (1,i) + 2*P (2,i)*y + 3*P (5,i)*y^2) * z^(i:ℕ) = _
    ring
  have h₃ : coef (center P y) z 3 = coef P z 3 + coef P z 4*y := by
    simp only [coef,sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    change (P (3,i) + P (4,i)*y) * z^(i:ℕ) = _
    ring
  have h₂ : coef (center P y) z 2 = coef P z 2 + 3*coef P z 5*y := by
    simp only [coef,mul_sum,sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    change (P (2,i) + 3*P (5,i)*y) * z^(i:ℕ) = _
    ring
  have h₅ : coef (center P y) z 5 = coef P z 5 := rfl
  have h₄ : coef (center P y) z 4 = coef P z 4 := rfl
  rw [value6,value6,h₀,h₁,h₂,h₃,h₄,h₅]
  ring
end Algebra
theorem produce_primitive {κ : Type} (x y : L)
    (f : κ → Polynomial L) (a : κ → L) (P : Spot e → XField)
    (hn : P ≠ 0) (h : ∀ z, value6 P
      (algebraMap (Polynomial L) XField (f z))
      (algebraMap (Polynomial L) XField (f z).derivative) (RatFunc.C (a z)) = 0) :
    ∃ Q : Spot e → Polynomial L, (∃ i, (Q i).eval x ≠ 0) ∧
    ∀ z, value6 Q (f z - Polynomial.C y) (f z).derivative (Polynomial.C (a z)) = 0 := by
  let M (z : κ) := entry e (f z - Polynomial.C y) (f z).derivative (Polynomial.C (a z))
  let P' := center P (RatFunc.C y)
  have hv (z : κ) : ∑ j, P' j * algebraMap (Polynomial L) XField (M z j) = 0 := by
    simp only [M,P',entry_map,map_sub,RatFunc.algebraMap_C]
    rw [entry_eq,center_eq]
    exact h z
  obtain ⟨Q,hQ,hw⟩ := normalize M x P' (center_ne hn _) hv
  refine ⟨Q,hQ,fun z => ?_⟩
  rw [← entry_eq]
  exact hw z
end Six
end Sheet
end Quartz72
end
end

/- QuartzCastSix -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
namespace Six
def jetsPair : Fin 6 → ℕ × ℕ := ![(0,0),(1,0),(2,0),(0,1),(1,1),(3,0)]
def jetsSmall : Finset (ℕ × ℕ) := {(0,0),(1,0),(2,0),(0,1),(1,1),(3,0)}
variable {e : ℕ} {H : Law}
theorem jetsSmall_index (hx : jetDegree H ≤ 3) (hl : degreeOf 0 (pderiv 1 H) ≤ 1) (hv : degreeOf 1 H ≤ 1) :
    ∀ d ∈ H.support, jetIndex d ∈ jetsSmall := by
  intro d hd
  have h₀ := (jet_index hd).trans hx
  have h₁ := (le_degreeOf_of_mem_support 1 hd).trans hv
  have ht : d 1 = 1 → d 0 ≤ 1 := by
    intro he
    let m := d - Finsupp.single 1 1
    have hh : m + Finsupp.single 1 1 = d := by
      ext j
      by_cases hj : j = 1
      · subst j
        simp [m,he]
      · simp [m,hj]
    have hₘ : m ∈ (pderiv 1 H).support := by
      rw [MvPolynomial.mem_support_iff,coeff_pderiv,hh]
      simpa [m,he] using MvPolynomial.mem_support_iff.mp hd
    have hk := (le_degreeOf_of_mem_support 0 hₘ).trans hl
    simpa [m] using hk
  simp only [jetsSmall,jetIndex,mem_insert,mem_singleton,Prod.mk.injEq]
  omega
theorem jetsSmall_exists (d : ℕ × ℕ) (hd : d ∈ jetsSmall) : ∃ i : Fin 6, jetsPair i = d := by
  simp only [jetsSmall,mem_insert,mem_singleton] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩
  · exact ⟨4,rfl⟩
  · exact ⟨5,rfl⟩
def entries (e : ℕ) (H : Law) (j : Spot e) :=
  (slice H (jetsPair j.1).1 (jetsPair j.1).2).coeff j.2
theorem entries_ne (hn : H ≠ 0) (hm : degreeOf 2 H < p) (he : seedDegree H ≤ e)
    (hx : jetDegree H ≤ 3) (hl : degreeOf 0 (pderiv 1 H) ≤ 1) (hv : degreeOf 1 H ≤ 1) : entries e H ≠ 0 := by
  intro hz
  obtain ⟨d,hd⟩ := support_nonempty.mpr hn
  obtain ⟨i,hi⟩ := jetsSmall_exists _ (jetsSmall_index hx hl hv d hd)
  have hh := slice_ne hm hd
  let P := slice H (d 0) (d 1)
  have ht : P.natDegree < e+1 := Nat.lt_succ_of_le ((slice_degree ..).trans he)
  apply Polynomial.leadingCoeff_ne_zero.mpr hh
  have hv' : entries e H (i,⟨P.natDegree,ht⟩) = 0 := congrFun hz _
  simp only [entries,hi,jetIndex] at hv'
  exact hv'
theorem entries_coef (he : seedDegree H ≤ e) (i : Fin 6) (z : K) :
    coef (entries e H) (seed z) i = atom H (jetsPair i).1 (jetsPair i).2 z := by
  rw [atom,Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le ((slice_degree ..).trans he)),
    ← Fin.sum_univ_eq_sum_range]
  rfl
theorem entries_eval (he : seedDegree H ≤ e) (hx : jetDegree H ≤ 3) (hl : degreeOf 0 (pderiv 1 H) ≤ 1) (hv : degreeOf 1 H ≤ 1)
    (u v : XField) (z : K) : value6 (entries e H) u v (seed z) =
    eval ![u,v,seed z,seed (σ z)] H := by
  rw [value6,eval_slices _ (jetsSmall_index hx hl hv)]
  simp only [entries_coef he,jetsSmall,sum_insert (by decide : (0,0) ∉
    ({(1,0),(2,0),(0,1),(1,1),(3,0)} : Finset (ℕ × ℕ))),
    sum_insert (by decide : (1,0) ∉ ({(2,0),(0,1),(1,1),(3,0)} : Finset (ℕ × ℕ))),
    sum_insert (by decide : (2,0) ∉ ({(0,1),(1,1),(3,0)} : Finset (ℕ × ℕ))),
    sum_insert (by decide : (0,1) ∉ ({(1,1),(3,0)} : Finset (ℕ × ℕ))),
    sum_insert (by decide : (1,1) ∉ ({(3,0)} : Finset (ℕ × ℕ))),sum_singleton]
  change atom H 0 0 z + atom H 1 0 z * u + atom H 2 0 z * u^2 +
    atom H 0 1 z * v + atom H 1 1 z * (u*v) + atom H 3 0 z * u^3 = _
  unfold atom
  ring
theorem entries_apply (he : seedDegree H ≤ e) (hx : jetDegree H ≤ 3) (hl : degreeOf 0 (pderiv 1 H) ≤ 1) (hv : degreeOf 1 H ≤ 1)
    {g : Decoders} {z : K} (hz : eval (point g z) H = 0) :
    value6 (entries e H) (algebraMap (Polynomial L) XField (liftPoly (g z)))
      (algebraMap (Polynomial L) XField (liftPoly (g z)).derivative)
      (RatFunc.C (algebraMap K L z)) = 0 := by
  change value6 (entries e H) _ _ (seed z) = 0
  have hh : (liftPoly (g z)).derivative = liftPoly (g z).derivative := Polynomial.derivative_map ..
  rw [entries_eval he hx hl hv,hh]
  exact hz
end Six
end Sheet
end Quartz72
end
end

/- QuartzForm -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
abbrev Vec (e : ℕ) := Fin (e+1) → L
abbrev Mat (b e : ℕ) := Fin (b+1) → Vec e
variable {b e : ℕ}
def atZ (v : Vec e) (z : L) := ∑ j, v j * z ^ (j : ℕ)
def form (Q : Mat b e) (u z : L) := ∑ i, atZ (Q i) z * u ^ (i : ℕ)
def poly (Q : Mat b e) : Row :=
  ∑ ij : Fin (b+1) × Fin (e+1), monomial (powers (ij.1,ij.2)) (Q ij.1 ij.2)
theorem poly_ne {Q : Mat b e} (h : Q ≠ 0) : poly Q ≠ 0 := by
  intro he
  apply h
  funext i j
  have hh : (poly Q).coeff (powers (i,j)) = (0 : Row).coeff (powers (i,j)) := by rw [he]
  rw [poly,coeff_sum,sum_eq_single_of_mem (i,j) (mem_univ _),coeff_monomial,ite_eq_left rfl] at hh
  · exact hh
  · intro a ha hne
    rw [coeff_monomial]
    apply ite_eq_right
    intro ht
    have hv := powers_inj ht
    exact hne (Prod.ext (Fin.ext (congrArg Prod.fst hv)) (Fin.ext (congrArg Prod.snd hv)))
theorem poly_deg (Q : Mat b e) : degreeOf 0 (poly Q) ≤ b ∧ degreeOf 1 (poly Q) ≤ e := by
  by_cases hz : poly Q = 0
  · simp [hz]
  have hp : poly Q ∈ rect (b+1) (e+1) := by
    refine mem_rect.mpr fun d hd => ?_
    unfold poly at hd
    obtain ⟨a,ha,hh⟩ := mem_biUnion.mp (support_sum hd)
    rw [support_monomial] at hh
    split at hh
    · exact (notMem_empty _ hh).elim
    · rw [mem_singleton] at hh
      subst d
      exact ⟨a.1.isLt,a.2.isLt⟩
  obtain ⟨hu,hv⟩ := degree_of_rect hp hz
  exact ⟨Nat.le_of_lt_succ hu,Nat.le_of_lt_succ hv⟩
theorem poly_eval (Q : Mat b e) (u z : L) : eval ![u,z] (poly Q) = form Q u z := by
  rw [poly,map_sum,Fintype.sum_prod_type,form]
  refine sum_congr rfl fun i _ => ?_
  rw [atZ,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [eval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),Fin.prod_univ_two]
  change Q i j * (u ^ (i : ℕ) * z ^ (j : ℕ)) = _
  rw [mul_comm (u^_),mul_assoc]
theorem atZ_add (A B : Vec e) (z : L) : atZ (A+B) z = atZ A z + atZ B z := by
  simp only [atZ,Pi.add_apply,add_mul,sum_add_distrib]
theorem atZ_sub (A B : Vec e) (z : L) : atZ (A-B) z = atZ A z - atZ B z := by
  simp only [atZ,Pi.sub_apply,sub_mul,sum_sub_distrib]
theorem atZ_smul (a : L) (A : Vec e) (z : L) : atZ (a • A) z = a * atZ A z := by
  simp only [atZ,Pi.smul_apply,smul_eq_mul,mul_sum,mul_assoc]
@[simp] theorem atZ_zero (z : L) : atZ (0 : Vec e) z = 0 := by simp [atZ]
theorem form2 (A B C : Vec e) (u z : L) :
    form (b := 2) ![A,B,C] u z = atZ A z + atZ B z * u + atZ C z * u^2 := by
  rw [form,Fin.sum_univ_three]
  change atZ A z * u^0 + atZ B z * u^1 + atZ C z * u^2 = _
  rw [pow_zero,pow_one,mul_one]
theorem form1 (A B : Vec e) (u z : L) :
    form (b := 1) ![A,B] u z = atZ A z + atZ B z * u := by
  rw [form,Fin.sum_univ_two]
  change atZ A z * u^0 + atZ B z * u^1 = _
  rw [pow_zero,pow_one,mul_one]
end Sheet
end Quartz72
end
end

/- QuartzLocalSix -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
namespace Six
variable {e : ℕ}
def sp (Q : Spot e → Polynomial L) (x : L) (i : Fin 6) : Vec e :=
  fun k => (Q (i,k)).eval x
def spD (Q : Spot e → Polynomial L) (x : L) (i : Fin 6) : Vec e :=
  fun k => (Q (i,k)).derivative.eval x
theorem coef_sp (Q : Spot e → Polynomial L) (x z : L) (i : Fin 6) :
    (coef Q (Polynomial.C z) i).eval x = atZ (sp Q x i) z := by
  rw [coef,Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C,atZ,sp]
theorem coef_spD (Q : Spot e → Polynomial L) (x z : L) (i : Fin 6) :
    (coef Q (Polynomial.C z) i).derivative.eval x = atZ (spD Q x i) z := by
  rw [coef,Polynomial.derivative_sum,Polynomial.eval_finsetSum]
  refine sum_congr rfl fun j _ => ?_
  rw [← map_pow,Polynomial.derivative_mul,Polynomial.derivative_C,mul_zero,add_zero,
    Polynomial.eval_mul,Polynomial.eval_C]
  rfl
variable {Q : Spot e → Polynomial L} {f : Polynomial L} {x y z : L}
theorem hit₀ (hh : f.eval x = y)
    (he : value6 Q (f - Polynomial.C y) f.derivative (Polynomial.C z) = 0) :
    form (b := 2) ![sp Q x 0,sp Q x 3,0] (f.derivative.eval x) z = 0 := by
  have ha : (value6 Q (f - Polynomial.C y) f.derivative (Polynomial.C z)).eval x = 0 := by
    rw [he,Polynomial.eval_zero]
  rw [form2,atZ_zero,zero_mul,add_zero]
  simpa only [value6,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_pow,
    Polynomial.eval_C,hh,sub_self,mul_zero,zero_mul,add_zero,zero_pow (by decide : 2 ≠ 0),zero_pow (by decide : 3 ≠ 0),
    coef_sp] using ha
theorem hit₁ (hh : f.eval x = y) (hd : sp Q x 3 = 0)
    (he : value6 Q (f - Polynomial.C y) f.derivative (Polynomial.C z) = 0) :
    form (b := 2) ![spD Q x 0,sp Q x 1 + spD Q x 3,sp Q x 4] (f.derivative.eval x) z = 0 := by
  have ha : (value6 Q (f - Polynomial.C y) f.derivative (Polynomial.C z)).derivative.eval x = 0 := by
    rw [he,map_zero,Polynomial.eval_zero]
  rw [form2,atZ_add]
  simp only [value6,show ∀ a : Polynomial L, a^3 = a^2 * a from fun a => pow_succ a 2,pow_two,map_add,Polynomial.derivative_mul,map_sub,Polynomial.derivative_C,
    Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_C,
    hh,sub_self,sub_zero,mul_zero,zero_mul,add_zero,zero_add,coef_spD,coef_sp,hd,atZ_zero] at ha
  linear_combination ha
theorem miss₀ (hh : f.eval x ≠ y) (ha : sp Q x 0 = 0) (hd : sp Q x 3 = 0)
    (hr : sp Q x 4 = 0)
    (he : value6 Q (f - Polynomial.C y) f.derivative (Polynomial.C z) = 0) :
    form (b := 2) ![sp Q x 1 - y • sp Q x 2 + y^2 • sp Q x 5,
      sp Q x 2 - (2*y) • sp Q x 5,sp Q x 5] (f.eval x) z = 0 := by
  have hv : (value6 Q (f - Polynomial.C y) f.derivative (Polynomial.C z)).eval x = 0 := by
    rw [he,Polynomial.eval_zero]
  simp only [value6,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_pow,
    Polynomial.eval_C,coef_sp,ha,hd,hr,atZ_zero,zero_mul,zero_add,add_zero] at hv
  rw [form2,atZ_add,atZ_sub,atZ_sub,atZ_smul,atZ_smul,atZ_smul]
  apply mul_left_cancel₀ (sub_ne_zero.mpr hh)
  rw [mul_zero]
  linear_combination hv
end Six
end Sheet
end Quartz72
end
end

/- QuartzGrid -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
variable {B C D h m v e s r : ℕ}
variable {ι : Type} [Fintype ι]
def Station.bill (A : Station s r e) (B C D h m v : ℕ) :=
  ∑ j : Fin (A.orders m v), (A.clause B C D h m v j).cost
theorem choose_series (A : ι → Station s r e) (B C D h m v : ℕ)
    (hd : ∑ i, (A i).bill B C D h m v < finrank L (Series B C D h)) :
    ∃ Q : Series B C D h, Q ≠ 0 ∧ ∀ i, (A i).satisfies m v Q := by
  let R : (Σ i : ι, Fin ((A i).orders m v)) → Clause (Series B C D h) :=
    fun p => (A p.1).clause B C D h m v p.2
  have ht : ∑ p, (R p).cost < finrank L (Series B C D h) := by
    rw [Fintype.sum_sigma]
    exact hd
  obtain ⟨Q,hQ,hr⟩ := Clause.select R ht
  exact ⟨Q,hQ,fun i j hj => hr ⟨i,⟨j,hj⟩⟩⟩
theorem read_zero {Q : Series B C D h} (A : ι → Station s r e)
    (ha : Function.Injective fun i => (A i).x) (f : Polynomial L) (z : L)
    (hf : f.natDegree ≤ D) (hw : ∀ i, (A i).covers f z) (hs : ∀ i, (A i).satisfies m v Q)
    (hc : h ≤ ∑ i, (A i).contact m v f) : read Q f z = 0 := by
  let b : ι → Polynomial L := fun i =>
    (Polynomial.X - Polynomial.C (A i).x)^((A i).contact m v f)
  have hd : (∏ i, b i) ∣ read Q f z :=
    Fintype.prod_dvd_of_coprime (fun i j hij =>
      (Polynomial.pairwise_coprime_X_sub_C ha hij).pow) (fun i => Station.vanish (hw i) (hs i))
  have he : (∏ i, b i).natDegree = ∑ i, (A i).contact m v f := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => (Polynomial.monic_X_sub_C _).pow _)]
    simp only [b,Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C,mul_one]
  by_contra hn
  have h₁ := Polynomial.natDegree_le_of_dvd hd hn
  rw [he] at h₁
  exact (hc.trans h₁).not_gt ((Polynomial.natDegree_lt_iff_degree_lt hn).mpr (read_degree Q z hf))
def score (A : ι → Station s r e) (f : Polynomial L) :=
  (univ.filter fun i => f.eval (A i).x = (A i).y).card
def residue (A : ι → Station s r e) := (univ.filter fun i => (A i).slope ≠ true).card
theorem contact_total (A : ι → Station s r e) (f : Polynomial L) (m v : ℕ) :
    ∑ i, (A i).contact m v f = score A f * m + residue A * v := by
  simp only [Station.contact,Station.extra,sum_add_distrib,score,residue]
  congr 1
  · rw [← sum_filter,sum_const,smul_eq_mul]
  · have hs (i : ι) : (if (A i).slope then 0 else v) =
        (if (A i).slope ≠ true then v else 0) := by cases he : (A i).slope <;> simp
    simp_rw [hs]
    rw [← sum_filter,sum_const,smul_eq_mul]
theorem interpolation (A : ι → Station s r e) (ha : Function.Injective fun i => (A i).x)
    (B C D m v a : ℕ)
    (hd : ∑ i, (A i).bill B C D (a*m + residue A*v) m v <
      finrank L (Series B C D (a*m + residue A*v))) :
    ∃ H : Law, H ≠ 0 ∧ H.degreeOf 0 ≤ B ∧ H.degreeOf 1 = 0 ∧ H.degreeOf 2 = 0 ∧
      H.degreeOf 3 ≤ C ∧ ∀ (g : Decoders) (z : K),
        let f := liftPoly (g z)
        f.natDegree ≤ D → a ≤ score A f → (∀ i, (A i).covers f (algebraMap K L z)) →
        eval (Curve.scalarPoint g z) H = 0 := by
  obtain ⟨Q,hQ,hs⟩ := choose_series A _ _ _ _ _ _ hd
  obtain ⟨h₀,h₁,h₂,h₃⟩ := law_degree Q
  refine ⟨law Q,law_ne hQ,h₀,h₁,h₂,h₃,?_⟩
  intro g z f hf hh hw
  rw [law_eval,read_zero A ha f _ hf hw hs, map_zero]
  rw [contact_total]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hh) _
end Sheet
end Quartz72
end
end

/- QuartzBill -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
theorem cost_estimate (w h u b e : ℕ) :
    w * h - (w-u)*(h-b*e) ≤ (w-(w-u))*h + (w-u)*b*e := by
  have hh := Nat.mul_le_mul_left (w-u) (show h ≤ h-b*e+b*e by omega)
  have he : (w-(w-u))*h + (w-u)*h = w*h := by
    rw [← Nat.add_mul,Nat.sub_add_cancel (Nat.sub_le w u)]
  rw [Nat.mul_add,← Nat.mul_assoc] at hh
  omega
variable {ι : Type} [Fintype ι] {s r e : ℕ}
namespace Station
variable (A : Station s r e)
def fee₀ (B m v : ℕ) :=
  ∑ j ∈ range (A.orders m v), (A.width B j - (A.width B j - A.charge m v j))
def fee₁ (B m v : ℕ) :=
  ∑ j ∈ range (A.orders m v), (A.width B j - A.charge m v j) * A.power m v j
theorem bill_le (B C D h m v : ℕ) :
    A.bill B C D h m v ≤ A.fee₀ B m v * (C+1) + A.fee₁ B m v * e := by
  unfold bill fee₀ fee₁
  rw [sum_mul,sum_mul,← sum_add_distrib,← Fin.sum_univ_eq_sum_range]
  exact sum_le_sum fun j _ => cost_estimate (A.width B j) (C+1)
    (A.charge m v j) (A.power m v j) e
theorem witness_bill (A : Station 2 1 e) (C D h : ℕ) :
    A.bill 23 C D h 13 5 ≤
      65*(C+1) + 50*e + (if A.slope ≠ true then 121*(C+1)+5*e else 0) := by
  refine (A.bill_le ..).trans ?_
  cases hs : A.slope
  · have h₀ : A.fee₀ 23 13 5 = 186 := by
      simp only [fee₀,orders,extra,width,charge,hs,Bool.false_eq_true,ite_false]
      decide
    have h₁ : A.fee₁ 23 13 5 = 55 := by
      simp only [fee₁,orders,extra,width,charge,power,hs,Bool.false_eq_true,ite_false]
      decide
    rw [h₀,h₁,ite_eq_left (by decide)]
    omega
  · have h₀ : A.fee₀ 23 13 5 = 65 := by
      simp only [fee₀,orders,extra,width,charge,hs,ite_true]
      decide
    have h₁ : A.fee₁ 23 13 5 = 50 := by
      simp only [fee₁,orders,extra,width,charge,power,hs,ite_true]
      decide
    rw [h₀,h₁,ite_eq_right (by decide),add_zero]
end Station
end Sheet
end Quartz72
end
end

/- QuartzBudget -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
variable {e : ℕ}
theorem finrank_lower (C D h : ℕ) :
    (C+1) * (24*h) ≤ finrank L (Series 23 C D h) + (C+1) * (D*276) := by
  rw [dimension,← Nat.mul_add]
  apply Nat.mul_le_mul_left
  have hs : (∑ j : Fin (23+1), (j:ℕ)) = 276 := by
    rw [Fin.sum_univ_eq_sum_range (fun j => j)]
    decide
  have h₀ := sum_le_sum (s := (univ : Finset (Fin (23+1))))
    (fun j _ => (show h ≤ h-D*(j:ℕ)+D*(j:ℕ) by omega))
  rw [sum_add_distrib,← mul_sum,hs,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h₀
  exact h₀
theorem slack (e f : ℕ) (hf : f ≤ 262144) :
    262144*(65*(21*e+777*e/1000+1)+50*e) + f*(121*(21*e+777*e/1000+1)+5*e) + (21*e+777*e/1000+1)*(136531*276) <
      (21*e+777*e/1000+1)*(24*(178353*13+f*5)) := by
  have hn := Nat.mul_le_mul_right e hf
  have hm := Nat.mul_le_mul_right (777*e/1000) hf
  have hb : 777*e ≤ (777*e/1000)*1000+999 := by omega
  linarith only [hn,hf,hm,hb,Nat.zero_le e]
theorem budget (A : I → Station 2 1 e) :
    ∑ i, (A i).bill 23 (21*e+777*e/1000) 136531 (178353*13+residue A*5) 13 5 <
      finrank L (Series 23 (21*e+777*e/1000) 136531 (178353*13+residue A*5)) := by
  have hw : residue A ≤ 262144 := by
    unfold residue
    exact (card_filter_le _ _).trans (by rw [card_univ,IRSProfile.card_index])
  refine lt_of_le_of_lt (sum_le_sum fun i _ => Station.witness_bill (A i) _ _ _) ?_
  rw [sum_add_distrib,sum_const,card_univ,IRSProfile.card_index,smul_eq_mul,
    ← sum_filter,sum_const,smul_eq_mul]
  exact Nat.lt_of_add_lt_add_right ((slack e (residue A) hw).trans_le (finrank_lower ..))
def anchor (i : I) := algebraMap K L (P1.node i)
def symbol (r : I → K) (i : I) := algebraMap K L (r i)
theorem anch_injective : Function.Injective anchor :=
  (algebraMap K L).injective.comp P1.node.injective
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
theorem score_eq {s q : ℕ} {A : I → Station s q e}
    (hx : ∀ i, (A i).x = anchor i) (hy : ∀ i, (A i).y = symbol r i) (f : Polynomial K) :
    score A (liftPoly f) = (marks r f).card := by
  apply congrArg Finset.card
  ext i
  simp only [mem_filter,marks,mem_univ,true_and,hx,hy,anchor,symbol,liftPoly,
    Polynomial.eval_map_apply,(algebraMap K L).injective.eq_iff]
end Sheet
open Sheet
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {e : ℕ}
theorem Input.station_count (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    (A : I → Station 2 1 e) (hx : ∀ i, (A i).x = anchor i) (hy : ∀ i, (A i).y = symbol r i)
    (hw : ∀ z ∈ Γ, ∀ i, (A i).covers (liftPoly (g z)) (algebraMap K L z)) :
    Γ.card ≤ 4286*e+23 := by
  have hinj : Function.Injective (fun i => (A i).x) := by
    exact (fun i j hij => anch_injective ((hx i).symm.trans (hij.trans (hx j))))
  obtain ⟨H,hn,h₀,h₁,h₂,h₃,hh⟩ := interpolation A hinj 23 (21*e+777*e/1000) 136531 13 5 178353 (budget A)
  have he : ∀ z ∈ Γ, eval (Curve.scalarPoint g z) H = 0 := by
    intro z hz
    apply hh g z _ _ (hw z hz)
    · exact Polynomial.natDegree_map_le.trans (h.degree71 (hΓ hz))
    · rw [score_eq hx hy]
      exact h.hits z (hΓ hz)
  have := h.scalar_small hΓ hn h₁ h₂ h₀ h₃ (by decide) (by decide) he
  omega
end Quartz72
end
end

/- QuartzChooseSix -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
namespace Six
variable {e : ℕ} {κ : Type}
def Allowed (f : κ → Polynomial L) (a : κ → L) (x y : L) (e : ℕ) : Prop :=
  ∃ A : Station 2 2 e, A.x = x ∧ A.y = y ∧ ∀ z, A.covers (f z) (a z)
variable {f : κ → Polynomial L} {a : κ → L} {x y : L}
theorem of_slope {P : Mat 2 e} (hn : P ≠ 0)
    (hh : ∀ z, (f z).eval x = y → form P ((f z).derivative.eval x) (a z) = 0) :
    Allowed f a x y e := by
  refine ⟨⟨x,y,true,poly P,poly_ne hn,(poly_deg P).1,(poly_deg P).2⟩,rfl,rfl,?_⟩
  intro z hz
  change eval ![(f z).derivative.eval x,a z] (poly P) = 0
  rw [poly_eval]
  exact hh z hz
theorem of_value {P : Mat 2 e} (hn : P ≠ 0)
    (hh : ∀ z, (f z).eval x ≠ y → form P ((f z).eval x) (a z) = 0) :
    Allowed f a x y e := by
  refine ⟨⟨x,y,false,poly P,poly_ne hn,(poly_deg P).1,(poly_deg P).2⟩,rfl,rfl,?_⟩
  intro z hz
  change eval ![(f z).eval x,a z] (poly P) = 0
  rw [poly_eval]
  exact hh z hz
theorem allowed_of_primitive {Q : Spot e → Polynomial L}
    (hn : ∃ i, (Q i).eval x ≠ 0)
    (hq : ∀ z, value6 Q (f z - Polynomial.C y) (f z).derivative (Polynomial.C (a z)) = 0) :
    Allowed f a x y e := by
  by_contra hall
  have h₀ : (![sp Q x 0,sp Q x 3,0] : Mat 2 e) = 0 := by
    by_contra hn'
    exact hall (of_slope hn' fun z hz => hit₀ hz (hq z))
  have ha : sp Q x 0 = 0 := congrFun h₀ 0
  have hd : sp Q x 3 = 0 := congrFun h₀ 1
  have h₁ : (![spD Q x 0,sp Q x 1 + spD Q x 3,sp Q x 4] : Mat 2 e) = 0 := by
    by_contra hn'
    exact hall (of_slope hn' fun z hz => hit₁ hz hd (hq z))
  have hr : sp Q x 4 = 0 := congrFun h₁ 2
  have h₂ : (![sp Q x 1 - y • sp Q x 2 + y^2 • sp Q x 5,
      sp Q x 2 - (2*y) • sp Q x 5,sp Q x 5] : Mat 2 e) = 0 := by
    by_contra hn'
    exact hall (of_value hn' fun z hz => miss₀ hz ha hd hr (hq z))
  have hh₅ : sp Q x 5 = 0 := congrFun h₂ 2
  have hc : sp Q x 2 - (2*y) • sp Q x 5 = 0 := congrFun h₂ 1
  have hb : sp Q x 1 - y • sp Q x 2 + y^2 • sp Q x 5 = 0 := congrFun h₂ 0
  rw [hh₅,smul_zero,sub_zero] at hc
  rw [hc,hh₅,smul_zero,sub_zero,smul_zero,add_zero] at hb
  obtain ⟨⟨i,j⟩,hh⟩ := hn
  apply hh
  fin_cases i
  · exact congrFun ha j
  · exact congrFun hb j
  · exact congrFun hc j
  · exact congrFun hd j
  · exact congrFun hr j
  · exact congrFun hh₅ j
theorem allowed_of_value6 {P : Spot e → XField} (hn : P ≠ 0)
    (hp : ∀ z, value6 P (algebraMap (Polynomial L) XField (f z))
      (algebraMap (Polynomial L) XField (f z).derivative) (RatFunc.C (a z)) = 0)
    (x y : L) : Allowed f a x y e := by
  obtain ⟨Q,hu,hw⟩ := produce_primitive x y f a P hn hp
  exact allowed_of_primitive hu hw
end Six
end Sheet
end Quartz72
end
end

/- QuartzExtra -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
variable {B C D h m v e s r : ℕ}
variable {ι : Type} [Fintype ι]
variable {T W : Type} [AddCommGroup T] [AddCommGroup W] [Module L T] [Module L W]
  [Module.Finite L T] [Module.Finite L W]
namespace Clause
theorem select_extra (C : ι → Clause T) (P : T →ₗ[L] W)
    (hc : (∑ i, (C i).cost) + finrank L W < finrank L T) :
    ∃ a : T, a ≠ 0 ∧ P a = 0 ∧ ∀ i, (C i).factor ∣ (C i).lhs a := by
  let E := P.comp (LinearMap.fst L T ((i : ι) → (C i).source))
  let M := (combine C).prod E
  have hd : finrank L (((i : ι) → (C i).target) × W) <
      finrank L (T × ((i : ι) → (C i).source)) := by
    rw [finrank_prod,finrank_prod,finrank_pi_fintype,finrank_pi_fintype]
    simp only [target,source,rect_finrank]
    refine lt_of_le_of_lt ?_ (Nat.add_lt_add_right hc _)
    rw [add_right_comm (∑ i, (C i).cost),← sum_add_distrib]
    exact Nat.add_le_add_right (sum_le_sum fun i _ => by unfold cost; omega) _
  obtain ⟨⟨a,b⟩,hab,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := M) hd)
  have ha := congrArg Prod.fst (LinearMap.mem_ker.mp hab)
  have he (i : ι) : (C i).lhs a = (C i).factor * (b i).val := by
    have := congrArg Subtype.val (congrFun ha i)
    exact sub_eq_zero.mp this
  refine ⟨a,?_,congrArg Prod.snd (LinearMap.mem_ker.mp hab),fun i => ⟨(b i).val,he i⟩⟩
  intro ha
  apply hn
  refine Prod.ext ha ?_
  funext i
  apply Subtype.ext
  exact (mul_eq_zero.mp ((he i).symm.trans (ha ▸ map_zero _))).resolve_left (C i).ne
end Clause
theorem choose_extra (A : ι → Station s r e) (m v : ℕ) (P : Series B C D h →ₗ[L] W)
    (hd : (∑ i, (A i).bill B C D h m v) + finrank L W < finrank L (Series B C D h)) :
    ∃ Q : Series B C D h, Q ≠ 0 ∧ P Q = 0 ∧ ∀ i, (A i).satisfies m v Q := by
  let R : (Σ i : ι, Fin ((A i).orders m v)) → Clause (Series B C D h) :=
    fun p => (A p.1).clause B C D h m v p.2
  have ht : (∑ p, (R p).cost) + finrank L W < finrank L (Series B C D h) := by
    rw [Fintype.sum_sigma]
    exact hd
  obtain ⟨Q,hQ,hP,hr⟩ := Clause.select_extra R P ht
  exact ⟨Q,hQ,hP,fun i j hj => hr ⟨i,⟨j,hj⟩⟩⟩
def remainder (q : Polynomial L) (hq : q ≠ 0) :
    Polynomial L →ₗ[L] Polynomial.degreeLT L q.natDegree where
  toFun p := ⟨p % q,Polynomial.mem_degreeLT.mpr
    ((Polynomial.degree_mod_lt p hq).trans_le Polynomial.degree_le_natDegree)⟩
  map_add' _ _ := Subtype.ext (Polynomial.add_mod ..)
  map_smul' a p := by
    apply Subtype.ext
    change a • p % q = a • (p % q)
    rw [Polynomial.mod_def,Polynomial.mod_def,Polynomial.smul_modByMonic]
theorem remainder_dvd {p q : Polynomial L} {hq : q ≠ 0} (h : remainder q hq p = 0) : q ∣ p :=
  EuclideanDomain.mod_eq_zero.mp (congrArg Subtype.val h)
end Sheet
end Quartz72
end
end

/- QuartzPole -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
abbrev Beam := Polynomial (Polynomial L)
abbrev coeffMap (P : Beam) (z : L) := P.eval (Polynomial.C z)
structure Pole (w : ℕ) where
  divisor : Polynomial L
  nz : divisor ≠ 0
  F : Beam
  G : Beam
  smallF : F.natDegree ≤ w
  smallG : G.natDegree ≤ w
namespace Pole
variable {B C D h w : ℕ} (A : Pole w)
def term (i : Ix B C) (j : ℕ) : Beam :=
  if j ≤ (i.1 : ℕ) then
    Polynomial.X^(i.2 : ℕ) * A.F^(B-(i.1 : ℕ)) * (-A.G)^((i.1 : ℕ)-j) *
      ((i.1 : ℕ).choose j : Beam)
  else 0
theorem term_degree (i : Ix B C) (j : ℕ) :
    (A.term i j).natDegree ≤ C + (B-j)*w := by
  unfold term
  split
  · rename_i hj
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.natDegree_natCast,add_zero]
    have h₀ : B - j = B - (i.1 : ℕ) + ((i.1 : ℕ)-j) := by omega
    rw [h₀,Nat.add_mul,← Nat.add_assoc]
    refine Polynomial.natDegree_mul_le.trans (Nat.add_le_add
      (Polynomial.natDegree_mul_le.trans (Nat.add_le_add ?_ ?_)) ?_)
    · rw [Polynomial.natDegree_X_pow]
      exact Nat.le_of_lt_succ i.2.isLt
    · rw [Polynomial.natDegree_pow]
      exact Nat.mul_le_mul_left _ A.smallF
    · rw [Polynomial.natDegree_pow,Polynomial.natDegree_neg]
      exact Nat.mul_le_mul_left _ A.smallG
  · simp
def trans (Q : Series B C D h) (j : ℕ) : Beam :=
  ∑ i, Polynomial.C (Q i).val * A.term i j
theorem trans_degree (Q : Series B C D h) (j : ℕ) :
    (A.trans Q j).natDegree ≤ C + (B-j)*w :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (Polynomial.natDegree_C_mul_le ..).trans (A.term_degree i j)
def functional (B C D h j k : ℕ) : Series B C D h →ₗ[L] Polynomial L where
  toFun Q := (A.trans Q j).coeff k
  map_add' Q R := by
    simp only [trans,Pi.add_apply,Submodule.coe_add,map_add,add_mul,sum_add_distrib,
      Polynomial.coeff_add]
  map_smul' a Q := by
    simp only [trans,Pi.smul_apply,Submodule.coe_smul,Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul,RingHom.id_apply,Finset.smul_sum,smul_mul_assoc]
abbrev output (B C : ℕ) := (j : Fin (B+1)) →
  Fin (C + (B-(j:ℕ))*w + 1) → ↥(Polynomial.degreeLT L (A.divisor^(B-(j:ℕ))).natDegree)
def project (B C D h : ℕ) : Series B C D h →ₗ[L] A.output B C :=
  LinearMap.pi fun j => LinearMap.pi fun k =>
    (remainder _ (pow_ne_zero _ A.nz)).comp (A.functional B C D h j k)
theorem trans_dvd {Q : Series B C D h} (hq : A.project B C D h Q = 0)
    (z : L) (j : ℕ) (hj : j < B+1) : A.divisor^(B-j) ∣ coeffMap (A.trans Q j) z := by
  rw [coeffMap,Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (A.trans_degree Q j))]
  refine Finset.dvd_sum fun k hk => dvd_mul_of_dvd_left ?_ _
  exact remainder_dvd (hq := pow_ne_zero _ A.nz)
    (congrFun (congrFun hq ⟨j,hj⟩) ⟨k,mem_range.mp hk⟩)
def size (B C w n : ℕ) := ∑ j ∈ range (B+1), (C + (B-j)*w + 1)*((B-j)*n)
theorem project_dim (B C : ℕ) : finrank L (A.output B C) = size B C w A.divisor.natDegree := by
  unfold output size
  rw [finrank_pi_fintype,← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun j _ => ?_
  rw [finrank_pi_fintype,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,
    LinearEquiv.finrank_eq (Polynomial.degreeLTEquiv L _),finrank_pi,Fintype.card_fin,
    Polynomial.natDegree_pow]
end Pole
end Sheet
end Quartz72
end
end

/- QuartzRestore -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
namespace Pole
variable {B C D h w : ℕ} (A : Pole w)
def value (f : Polynomial L) (z : L) := coeffMap A.F z * f + coeffMap A.G z
theorem term_sum (i : Ix B C) (z : L) (f : Polynomial L) :
    (∑ j ∈ range (B+1), coeffMap (A.term i j) z * (A.value f z)^j) =
      (coeffMap A.F z)^B * f^(i.1 : ℕ) * (Polynomial.C z)^(i.2 : ℕ) := by
  have hs := (show range ((i.1 : ℕ)+1) ⊆ range (B+1) from
    range_mono (Nat.succ_le_succ (Nat.le_of_lt_succ i.1.isLt)))
  rw [← sum_subset hs (by
    intro j hj hji
    have ht : ¬j ≤ (i.1 : ℕ) := fun h => hji (mem_range.mpr (Nat.lt_succ_of_le h))
    rw [term,ite_eq_right ht,coeffMap,Polynomial.eval_zero,zero_mul])]
  let pointValue := A.value f z
  have hk : pointValue + -coeffMap A.G z = coeffMap A.F z * f := add_neg_cancel_right ..
  calc
    _ = Polynomial.C z^(i.2 : ℕ) * (coeffMap A.F z)^(B-(i.1 : ℕ)) *
        (pointValue + -coeffMap A.G z)^(i.1 : ℕ) := by
      rw [add_pow,mul_sum]
      refine sum_congr rfl fun j hj => ?_
      rw [term,ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hj))]
      simp only [coeffMap,Polynomial.eval_mul,Polynomial.eval_neg,Polynomial.eval_pow,
        Polynomial.eval_X,Polynomial.eval_natCast]
      unfold pointValue
      ring
    _ = _ := by
      rw [hk,mul_pow]
      calc
        _ = (coeffMap A.F z)^(B-(i.1 : ℕ)) * (coeffMap A.F z)^(i.1 : ℕ) *
              f^(i.1 : ℕ) * (Polynomial.C z)^(i.2 : ℕ) := by ring
        _ = _ := by rw [← pow_add,Nat.sub_add_cancel (Nat.le_of_lt_succ i.1.isLt)]
theorem trans_sum (Q : Series B C D h) (z : L) (f : Polynomial L) :
    (∑ j ∈ range (B+1), coeffMap (A.trans Q j) z * (A.value f z)^j) =
      (coeffMap A.F z)^B * read Q f z := by
  simp only [trans,coeffMap,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,sum_mul]
  rw [sum_comm,read,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [mul_assoc,← mul_sum]
  have ht := A.term_sum i z f
  unfold coeffMap at ht
  rw [ht]
  ring
def works (f : Polynomial L) (z : L) : Prop :=
  IsCoprime A.divisor (coeffMap A.F z) ∧ A.divisor ∣ A.value f z
theorem read_dvd {Q : Series B C D h} (hq : A.project B C D h Q = 0)
    {z : L} {f : Polynomial L} (hw : A.works f z) : A.divisor^B ∣ read Q f z := by
  apply hw.1.pow.dvd_of_dvd_mul_left (y := (coeffMap A.F z)^B)
  rw [← A.trans_sum]
  refine Finset.dvd_sum fun j hj => ?_
  have he := mul_dvd_mul (A.trans_dvd hq z j (mem_range.mp hj)) (pow_dvd_pow_of_dvd hw.2 j)
  rwa [← pow_add,Nat.sub_add_cancel (Nat.le_of_lt_succ (mem_range.mp hj))] at he
end Pole
end Sheet
end Quartz72
end
end
end AgMerge_RevisedNorth054

section AgMerge_RevisedNorth055
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzDuo -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
variable {B C D h m v e s r w₁ w₂ : ℕ}
variable {ι : Type} [Fintype ι]
def avoids (P : Pole w₁) (A : ι → Station s r e) : Prop :=
  ∀ i, P.divisor.eval (A i).x ≠ 0
theorem coprime_grid {P : Pole w₁} {A : ι → Station s r e} (hp : avoids P A)
    (j : ι → ℕ) :
    IsCoprime (P.divisor ^ B)
      (∏ i, (Polynomial.X - Polynomial.C (A i).x) ^ (j i)) := by
  refine IsCoprime.prod_right fun i _ => IsCoprime.pow ?_
  apply IsCoprime.symm
  exact (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr
    (fun hh => hp i (Polynomial.dvd_iff_isRoot.mp hh))
theorem read_poles {Q : Series B C D h} {P : Pole w₁} {R : Pole w₂}
    (A : ι → Station s r e) (ha : Function.Injective fun i => (A i).x)
    (hp : avoids P A) (hr : avoids R A) (hpr : IsCoprime P.divisor R.divisor)
    (f : Polynomial L) (z : L) (hf : f.natDegree ≤ D)
    (hw : ∀ i, (A i).covers f z) (hs : ∀ i, (A i).satisfies m v Q)
    (hw₁ : P.works f z) (hw₂ : R.works f z)
    (hx : P.project B C D h Q = 0) (hy : R.project B C D h Q = 0)
    (hc : h ≤ B * P.divisor.natDegree + B * R.divisor.natDegree + ∑ i, (A i).contact m v f) :
    read Q f z = 0 := by
  let j (i : ι) := (A i).contact m v f
  let b (i : ι) := (Polynomial.X - Polynomial.C (A i).x)^j i
  have hd : (∏ i, b i) ∣ read Q f z :=
    Fintype.prod_dvd_of_coprime (fun i k hik =>
      (Polynomial.pairwise_coprime_X_sub_C ha hik).pow) (fun i => Station.vanish (hw i) (hs i))
  have he : (∏ i, b i).natDegree = ∑ i, (A i).contact m v f := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => (Polynomial.monic_X_sub_C _).pow _)]
    simp only [b,j,Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C,mul_one]
  have h₀ : P.divisor ^ B * R.divisor ^ B ∣ read Q f z :=
    hpr.pow.mul_dvd (P.read_dvd hx hw₁) (R.read_dvd hy hw₂)
  have h₁ := ((coprime_grid (B := B) hp j).mul_left
    (coprime_grid (B := B) hr j)).mul_dvd h₀ hd
  by_contra hn
  have hb : ∏ i, b i ≠ 0 := ne_zero_of_dvd_ne_zero hn hd
  have h₂ := Polynomial.natDegree_le_of_dvd h₁ hn
  change (P.divisor ^ B * R.divisor ^ B * ∏ i, b i).natDegree ≤ _ at h₂
  rw [Polynomial.natDegree_mul (ne_zero_of_dvd_ne_zero hn h₀) hb,
    Polynomial.natDegree_mul (pow_ne_zero _ P.nz) (pow_ne_zero _ R.nz),
    Polynomial.natDegree_pow,Polynomial.natDegree_pow,he] at h₂
  exact (hc.trans h₂).not_gt ((Polynomial.natDegree_lt_iff_degree_lt hn).mpr (read_degree Q z hf))
theorem interpolation_poles (P : Pole w₁) (R : Pole w₂)
    (A : ι → Station s r e) (ha : Function.Injective fun i => (A i).x)
    (hp : avoids P A) (hr : avoids R A) (hpr : IsCoprime P.divisor R.divisor)
    (B C D m v a h : ℕ)
    (hh : h ≤ B * P.divisor.natDegree + B * R.divisor.natDegree + (a*m + residue A*v))
    (hd : (∑ i, (A i).bill B C D h m v) +
      (Pole.size B C w₁ P.divisor.natDegree + Pole.size B C w₂ R.divisor.natDegree) <
      finrank L (Series B C D h)) :
    ∃ H : Law, H ≠ 0 ∧ H.degreeOf 0 ≤ B ∧ H.degreeOf 1 = 0 ∧ H.degreeOf 2 = 0 ∧
      H.degreeOf 3 ≤ C ∧ ∀ (g : Decoders) (z : K),
        let f := liftPoly (g z)
        let l := algebraMap K L z
        f.natDegree ≤ D → a ≤ score A f → (∀ i, (A i).covers f l) →
        P.works f l → R.works f l → eval (Curve.scalarPoint g z) H = 0 := by
  let M := (P.project B C D h).prod (R.project B C D h)
  rw [← P.project_dim,← R.project_dim,← finrank_prod] at hd
  obtain ⟨Q,hQ,hM,hs⟩ := choose_extra A m v M hd
  obtain ⟨h₀,h₁,h₂,h₃⟩ := law_degree Q
  refine ⟨law Q,law_ne hQ,h₀,h₁,h₂,h₃,?_⟩
  intro g z f l hf hh' hw hw₁ hw₂
  rw [law_eval,read_poles A ha hp hr hpr f l hf hw hs hw₁ hw₂ (congrArg Prod.fst hM)
    (congrArg Prod.snd hM),map_zero]
  rw [contact_total]
  exact hh.trans (Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_right _ hh') _) _)
end Sheet
end Quartz72
end
end

/- QuartzPost -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
def lift : Polynomial K →+* Polynomial L := Polynomial.mapRingHom (algebraMap K L)
theorem lift_C (z : K) : lift (Polynomial.C z) = Polynomial.C (algebraMap K L z) :=
  Polynomial.map_C ..
theorem lift_inj : Function.Injective lift := Polynomial.map_injective _ (algebraMap K L).injective
theorem lift_degree (U : Polynomial K) : (lift U).natDegree = U.natDegree :=
  Polynomial.natDegree_map _
theorem lift_clean {U : Polynomial K} (hu : NoSites U) (i : I) :
    (lift U).eval (anchor i) ≠ 0 := by
  change (U.map (algebraMap K L)).eval (algebraMap K L (P1.node i)) ≠ 0
  rw [Polynomial.eval_map_apply]
  exact (map_ne_zero_iff _ (algebraMap K L).injective).mpr (hu i)
def post (m : ℕ) (φ : Polynomial K →+* Polynomial L) (B V : Polynomial K)
    (F : Decoders) (w : K) (hn : φ B ≠ 0) : Pole m where
  divisor := φ B
  nz := hn
  F := Polynomial.C (φ (F 0)) + Polynomial.C (φ (F 1 - F 0)) * Polynomial.X ^ m
  G := (Polynomial.X ^ m - Polynomial.C (φ (Polynomial.C w))) * Polynomial.C (φ V)
  smallF := by
    refine (Polynomial.natDegree_add_le ..).trans (max_le (by simp)
      ((Polynomial.natDegree_C_mul_le ..).trans ?_))
    exact (Polynomial.natDegree_X_pow _).le
  smallG := by
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.natDegree_C,add_zero]
    exact (Polynomial.natDegree_sub_le ..).trans
      (max_le (Polynomial.natDegree_X_pow _).le (by simp))
theorem post_works (h : Input r g t B V F a w) (m : ℕ) (φ : Polynomial K →+* Polynomial L)
    (hn : φ B ≠ 0) {z : K} (hz : z ∈ t)
    (hs : φ (Polynomial.C z) = Polynomial.C ((algebraMap K L z)^m))
    (hf : φ (g z) = liftPoly (g z)) :
    (post m φ B V F w hn).works (liftPoly (g z)) (algebraMap K L z) := by
  let P := post m φ B V F w hn
  have h₀ : coeffMap P.F (algebraMap K L z) = φ (F z) := by
    rw [h.affine z,map_add,map_mul,hs,map_pow]
    simp only [P,post,coeffMap,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_X,Polynomial.eval_C]
    rw [mul_comm]
  have h₁ : coeffMap P.G (algebraMap K L z) = φ (Polynomial.C (z-w) * V) := by
    rw [map_mul,map_sub,map_sub,hs,map_pow]
    simp only [P,post,coeffMap,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_X,Polynomial.eval_C]
  change IsCoprime (φ B) (coeffMap P.F (algebraMap K L z)) ∧
    φ B ∣ coeffMap P.F (algebraMap K L z) * liftPoly (g z) + coeffMap P.G (algebraMap K L z)
  rw [h₀,h₁,← hf,add_comm,← map_mul,← map_add]
  exact ⟨(h.clean z hz).map φ,map_dvd φ (h.residue z hz)⟩
theorem posts (h : Input r g t B V F a w) :
    ∃ (P : Pole 1) (R : Pole p), P.divisor.natDegree = B.natDegree ∧
      R.divisor.natDegree = B.natDegree ∧ IsCoprime P.divisor R.divisor ∧
      (∀ i, P.divisor.eval (anchor i) ≠ 0) ∧ (∀ i, R.divisor.eval (anchor i) ≠ 0) ∧
      ∀ z ∈ t, P.works (liftPoly (g z)) (algebraMap K L z) ∧
        R.works (liftPoly (g z)) (algebraMap K L z) := by
  have hn : lift B ≠ 0 := (map_ne_zero_iff _ lift_inj).mpr h.nonzero
  have hn' : turn B ≠ 0 := (Polynomial.map_ne_zero_iff σ.injective).mpr h.nonzero
  have hn₂ : (lift.comp turn) B ≠ 0 := (map_ne_zero_iff _ lift_inj).mpr hn'
  have ht : NoSites (turn B) := by
    intro i
    rw [eval_turn]
    exact (map_ne_zero_iff _ σ.injective).mpr (h.sites i)
  refine ⟨post 1 lift B V F w hn,post p (lift.comp turn) B V F w hn₂,lift_degree B,
    (lift_degree _).trans (turn_degree _),h.sep.map lift,lift_clean h.sites,lift_clean ht,?_⟩
  intro z hz
  refine ⟨post_works h _ _ _ hz (by rw [lift_C,pow_one]) rfl,
    post_works h _ _ _ hz ?_ ?_⟩
  · have ht' : turn (Polynomial.C z) = Polynomial.C (σ z) := Polynomial.map_C ..
    rw [RingHom.comp_apply,ht',lift_C]
    change Polynomial.C (algebraMap K L (z^p)) = _
    rw [map_pow]
  · rw [RingHom.comp_apply,h.fixed z hz]
    rfl
end Sheet
end Quartz72
end
end

/- QuartzMargin -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
variable {e : ℕ}
theorem finrank_lower41 (C D h : ℕ) :
    (C+1) * (42*h) ≤ finrank L (Series 41 C D h) + (C+1) * (D*861) := by
  rw [dimension,← Nat.mul_add]
  apply Nat.mul_le_mul_left
  have hs : (∑ j : Fin (41+1), (j:ℕ)) = 861 := by
    rw [Fin.sum_univ_eq_sum_range (fun j => j)]
    decide
  have h₀ := sum_le_sum (s := (univ : Finset (Fin (41+1))))
    (fun j _ => (show h ≤ h-D*(j:ℕ)+D*(j:ℕ) by omega))
  rw [sum_add_distrib,← mul_sum,hs,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h₀
  exact h₀
theorem size41 (C w n : ℕ) :
    Pole.size 41 C w n = (C+1)*861*n + w*23821*n := by
  have h₁ : (∑ i ∈ range 42, (41-i)) = 861 := by decide
  have h₂ : (∑ i ∈ range 42, (41-i)^2) = 23821 := by decide
  calc
    _ = ∑ i ∈ range 42, ((C+1)*(41-i)*n + w*(41-i)^2*n) := by
      refine sum_congr rfl fun i _ => ?_
      ring
    _ = _ := by rw [sum_add_distrib,← sum_mul,← sum_mul,← mul_sum,← mul_sum,h₁,h₂]
theorem Station.cubic_bill (A : Station 2 2 e) (D h : ℕ) :
    A.bill 41 (27*e) D h 23 6 ≤
      192*(27*e+1) + 252*e + (if A.slope ≠ true then 7569*e+285 else 0) := by
  refine (A.bill_le ..).trans ?_
  cases hs : A.slope
  · have h₀ : A.fee₀ 41 23 6 = 477 := by
      simp only [fee₀,orders,extra,width,charge,hs,Bool.false_eq_true,ite_false]
      decide
    have h₁ : A.fee₁ 41 23 6 = 126 := by
      simp only [fee₁,orders,extra,width,charge,power,hs,Bool.false_eq_true,ite_false]
      decide
    rw [h₀,h₁,ite_eq_left (by decide)]
    omega
  · have h₀ : A.fee₀ 41 23 6 = 192 := by
      simp only [fee₀,orders,extra,width,charge,hs,ite_true]
      decide
    have h₁ : A.fee₁ 41 23 6 = 252 := by
      simp only [fee₁,orders,extra,width,charge,power,hs,ite_true]
      decide
    rw [h₀,h₁,ite_eq_right (by decide),add_zero]
theorem cubic_slack {e b D f : ℕ} (he : 42614129160 ≤ e) (hb : 953 ≤ b)
    (hd : D ≤ 131071 + b) (hf : f ≤ 262144) :
    262144*(192*(27*e+1)+252*e) + f*(7569*e+285) +
      (Pole.size 41 (27*e) 1 b + Pole.size 41 (27*e) p b) + (27*e+1)*(D*861) <
      (27*e+1)*(42*(41*b+41*b+(178353*23+f*6))) := by
  rw [size41,size41]
  unfold Soft.Twist.p
  have hde := Nat.mul_le_mul_right e hd
  have hfe := Nat.mul_le_mul_right e hf
  have hbe := Nat.mul_le_mul_left (b-953) he
  rw [Nat.mul_sub_right_distrib,Nat.mul_sub_right_distrib] at hbe
  have hm₁ := Nat.mul_le_mul_right 42614129160 hb
  have hm₂ := Nat.mul_le_mul_right e hb
  have hprod : b*42614129160 + 953*e ≤ b*e + 953*42614129160 := by omega
  linarith only [hd,hde,hf,hfe,hprod,he,hb]
def budgetHeight (b f : ℕ) := 41*b+41*b+(178353*23+f*6)
theorem cubic_budget (A : I → Station 2 2 e) {b D : ℕ} (he : 42614129160 ≤ e)
    (hb : 953 ≤ b) (hd : D ≤ 131071 + b) :
    (∑ i, (A i).bill 41 (27*e) D (budgetHeight b (residue A)) 23 6) +
      (Pole.size 41 (27*e) 1 b + Pole.size 41 (27*e) p b) <
      finrank L (Series 41 (27*e) D (budgetHeight b (residue A))) := by
  have hw : residue A ≤ 262144 := by
    unfold residue
    exact (card_filter_le _ _).trans (by rw [card_univ,IRSProfile.card_index])
  refine lt_of_le_of_lt (Nat.add_le_add_right (sum_le_sum fun i _ =>
    Station.cubic_bill (A i) _ _) _) ?_
  rw [sum_add_distrib,sum_const,card_univ,IRSProfile.card_index,smul_eq_mul,
    ← sum_filter,sum_const,smul_eq_mul]
  exact Nat.lt_of_add_lt_add_right ((cubic_slack he hb hd hw).trans_le (finrank_lower41 ..))
end Sheet
end Quartz72
end
end

/- QuartzPoleCap -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical Polynomial
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
open Sheet
variable {e : ℕ}
theorem Input.cubic_station (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    (A : I → Station 2 2 e) (he : 42614129160 ≤ e)
    (hx : ∀ i, (A i).x = anchor i) (hy : ∀ i, (A i).y = symbol r i)
    (hw : ∀ z ∈ Γ, ∀ i, (A i).covers (liftPoly (g z)) (algebraMap K L z)) :
    Γ.card ≤ 9639*e+41 := by
  have hinj : Function.Injective (fun i => (A i).x) := by
    exact (fun i j hij => anch_injective ((hx i).symm.trans (hij.trans (hx j))))
  have hb : 953 ≤ B.natDegree := by
    have := h.lower
    omega
  obtain ⟨P,R,hP,hR,hpr,hu,hv,hz⟩ := posts h
  have hp : avoids P A := fun i => by rw [hx]; exact hu i
  have hr : avoids R A := fun i => by rw [hx]; exact hv i
  let D := 131071 + B.natDegree - a
  let L₀ := budgetHeight B.natDegree (residue A)
  obtain ⟨H,hn,h₀,h₁,h₂,h₃,hh⟩ := interpolation_poles P R A hinj hp hr hpr 41 (27*e) D 23 6
    178353 L₀ (by rw [hP,hR]; exact le_rfl)
    (by rw [hP,hR]; exact cubic_budget A he hb (Nat.sub_le ..))
  have he' : ∀ z ∈ Γ, eval (Curve.scalarPoint g z) H = 0 := by
    intro z hz'
    obtain ⟨hw₁,hw₂⟩ := hz z (hΓ hz')
    apply hh g z _ _ (hw z hz') hw₁ hw₂
    · exact Polynomial.natDegree_map_le.trans (h.degree z (hΓ hz'))
    · rw [score_eq hx hy]
      exact h.hits z (hΓ hz')
  have := h.scalar_small hΓ hn h₁ h₂ h₀ h₃ (by decide) (by decide) he'
  omega
end Quartz72
end
end

/- QuartzPlace -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
variable {P : Panel} {H : Law} {d : Exp} {E : ℕ}
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
def placeIdx (d : Exp) := vector (d 0) (d 1) (d 3) 0
def place (P : Panel) := reindex (embed P) (embed P).support placeIdx
theorem place_ne (hn : P ≠ 0) : place P ≠ 0 := by
  obtain ⟨d,hd⟩ := support_nonempty.mpr (embed_ne hn)
  unfold place
  refine reindex_ne (H := embed P) (f := placeIdx) (S := (embed P).support) ?_ hd hd
  intro u hu v hv he
  have h₂ : u 2 = v 2 := (Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 2 hu).trans
    (embed_deg₂ P).le)).trans (Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 2 hv).trans
      (embed_deg₂ P).le)).symm
  ext i
  fin_cases i
  · exact DFunLike.congr_fun he 0
  · exact DFunLike.congr_fun he 1
  · exact h₂
  · exact DFunLike.congr_fun he 2
theorem place_seed (P : Panel) : seedDegree (place P) ≤ degreeOf 3 P := by
  have h₃ : degreeOf 3 (place P) = 0 := Nat.eq_zero_of_le_zero
    (reindex_degree (H := embed P) (f := placeIdx) (S := (embed P).support) fun _ _ => le_rfl)
  rw [seedDegree,h₃,mul_zero,add_zero]
  refine reindex_degree (H := embed P) (f := placeIdx) (S := (embed P).support) fun d hd => ?_
  exact (le_degreeOf_of_mem_support 3 hd).trans (embed_deg P 3)
theorem place_deg₃ (P : Panel) : degreeOf 3 (place P) = 0 :=
  Nat.eq_zero_of_le_zero (reindex_degree (H := embed P) (f := placeIdx) (S := (embed P).support) fun _ _ => le_rfl)
theorem place_deg₁ (P : Panel) : degreeOf 1 (place P) ≤ degreeOf 1 P :=
  reindex_degree (H := embed P) (f := placeIdx) (S := (embed P).support) fun _ hd => (le_degreeOf_of_mem_support 1 hd).trans (embed_deg P 1)
theorem place_jdeg (P : Panel) : jetDegree (place P) ≤ jdeg P := by
  refine jetDegree_le fun d hd => ?_
  obtain ⟨e,he,rfl⟩ := reindex_index (H := embed P) (f := placeIdx) hd
  exact (jet_index he).trans (embed_jdeg P)
theorem place_slope (ht : Thin P) : degreeOf 0 (pderiv 1 (place P)) ≤ 1 := by
  apply degreeOf_le_iff.mpr
  intro d hd
  obtain ⟨e,he,hd'⟩ := reindex_index (H := embed P) (f := placeIdx) (pderiv_index hd)
  obtain ⟨u,hu,rfl⟩ := embed_index he
  have he₀ := DFunLike.congr_fun hd' 0
  have he₁ := DFunLike.congr_fun hd' 1
  simp [placeIdx,reduced] at he₀ he₁
  have := ht u hu
  omega
theorem place_eval (P : Panel) (u v x y : XField) :
    eval ![u,v,x,y] (place P) = eval ![u,v,0,x] (embed P) := by
  rw [place,reindex_eval,eval_eq']
  refine sum_congr rfl fun d hd => ?_
  have hx := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 2 hd).trans (embed_deg₂ P).le)
  rw [Fin.prod_univ_four,placeIdx,vector₀,vector₁,vector₂,vector₃,hx,pow_zero,pow_zero,
    mul_one,mul_one]
  rfl
theorem place_count (hf : Solves (raw g) Γ P) : Counts g Γ (place P) := by
  intro z hz
  have he : eval (point g z) (place P) = eval (lifted g z) (embed P) :=
    place_eval P (physical (g z)) (physical (g z).derivative) (seed z) (seed (σ z))
  rw [he,embed_eval]
  exact (congrArg (algebraMap (Polynomial L) XField) (hf z hz)).trans (map_zero _)
end Pressure
end Quartz72
end
end

/- QuartzWeak -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Sheet Sheet.Six
variable {P : Panel} {H : Law} {d : Exp} {E i j : ℕ}
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
theorem slice_low_ne (hm : degreeOf 3 H = 0) (hd : d ∈ H.support) :
    slice H (d 0) (d 1) ≠ 0 := by
  have h₃ : d 3 = 0 := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 3 hd).trans hm.le)
  have hs : d ∈ sliceSupport H (d 0) (d 1) := mem_filter.mpr ⟨hd,rfl,rfl⟩
  have hc : (slice H (d 0) (d 1)).coeff (tag d) = H.coeff d := by
    rw [slice,Polynomial.finsetSum_coeff,sum_eq_single_of_mem d hs,
      Polynomial.coeff_monomial_same]
    intro u hu hne
    obtain ⟨hu,hu₀,hu₁⟩ := mem_filter.mp hu
    have hu₃ := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 3 hu).trans hm.le)
    apply Polynomial.coeff_monomial_of_ne
    intro he
    rw [tag,tag,h₃,hu₃,mul_zero,add_zero,add_zero] at he
    apply hne
    ext i
    fin_cases i
    · exact hu₀
    · exact hu₁
    · exact he.symm
    · exact hu₃.trans h₃.symm
  intro hz
  rw [hz,Polynomial.coeff_zero] at hc
  exact mem_support_iff.mp hd hc.symm
theorem entries_low_ne (hn : H ≠ 0) (hm : degreeOf 3 H = 0) (he : seedDegree H ≤ E)
    (hx : jetDegree H ≤ 3) (hl : degreeOf 0 (pderiv 1 H) ≤ 1) (hv : degreeOf 1 H ≤ 1) :
    Six.entries E H ≠ 0 := by
  intro hz
  obtain ⟨d,hd⟩ := support_nonempty.mpr hn
  obtain ⟨i,hi⟩ := Six.jetsSmall_exists _ (Six.jetsSmall_index hx hl hv d hd)
  have hh := slice_low_ne hm hd
  let Q := slice H (d 0) (d 1)
  have ht : Q.natDegree < E+1 := Nat.lt_succ_of_le ((slice_degree ..).trans he)
  apply Polynomial.leadingCoeff_ne_zero.mpr hh
  have hv' : Six.entries E H (i,⟨Q.natDegree,ht⟩) = 0 := congrFun hz _
  simp only [Six.entries,hi,jetIndex] at hv'
  exact hv'
theorem weak_law (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    (hn : H ≠ 0) (hv : degreeOf 1 H ≤ 1) (hm : degreeOf 3 H = 0)
    (hx : jetDegree H ≤ 3) (hl : degreeOf 0 (pderiv 1 H) ≤ 1)
    (he : seedDegree H ≤ E) (hE : 42614129160 ≤ E)
    (hc : Counts g Γ H) : Γ.card ≤ 9639*E+41 := by
  let f (z : Γ) := liftPoly (g z)
  let l (z : Γ) := algebraMap K L z
  have ht (i : I) : Six.Allowed f l (anchor i) (symbol r i) E := by
    exact Six.allowed_of_value6 (f := f) (a := l) (entries_low_ne hn hm he hx hl hv)
      (fun z => Six.entries_apply he hx hl hv (hc z z.property)) _ _
  unfold Six.Allowed at ht
  choose A hx hy hw using ht
  exact h.cubic_station hΓ A hE hx hy fun z hz i => hw i ⟨z,hz⟩
theorem raw_weak (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    (hn : P ≠ 0) (hv : degreeOf 1 P ≤ 1) (hx : jdeg P ≤ 3) (ht : Thin P)
    (he : degreeOf 3 P ≤ E) (hE : 42614129160 ≤ E)
    (hf : Solves (raw g) Γ P) : Γ.card ≤ 9639*E+41 :=
  weak_law h hΓ (place_ne hn) ((place_deg₁ P).trans hv) (place_deg₃ P)
    ((place_jdeg P).trans hx) (place_slope ht) ((place_seed P).trans he) hE (place_count hf)
end Pressure
end Quartz72
end
end

/- QuartzPacketShift -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Sheet
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {P : Panel} {H : Law} {J : Switch} {f : Decoders} {E : ℕ}
structure Transfer (J : Switch) (sf sg : Decoders) (t : Finset K) : Prop extends J.Base where
  degreeB : degreeOf 3 J.B = 0
  degreeF : degreeOf 3 J.F ≤ 1
  degreeG : degreeOf 3 J.G ≤ 1
  fit : ∀ z ∈ t, J.Fit (raw sg z) (raw sf z) (label z)
theorem Transfer.shift (ht : Transfer J f g t) (hΓ : Γ ⊆ t)
    (hn : P ≠ 0) (hv : degreeOf 1 P ≤ 1) (hu : jdeg P ≤ 3) (hz : degreeOf 3 P + 7 ≤ E)
    (hf : Solves (raw g) Γ P) :
    ∃ Q : Panel, Q ≠ 0 ∧ jdeg Q ≤ 3 ∧ degreeOf 1 Q ≤ 1 ∧ degreeOf 3 Q + 3 ≤ E ∧
      Solves (raw f) Γ Q := by
  let Q := J.rev.map2.lift 4 P
  have hx : jdeg P + degreeOf 1 P ≤ 4 := by omega
  have he := ht.toBase.revBase
  have hs : degreeOf 3 Q ≤ degreeOf 3 P + 4 :=
    ht.toBase.in_seed ht.degreeB ht.degreeF ht.degreeG hx
  refine ⟨Q,he.lift_ne hn hx,(he.base_linear.jet _ _).trans hu,
    (he.base_linear.slope _ _).trans hv,by omega,?_⟩
  intro z hz
  have hh := ht.toBase.fit_rev (ht.fit z (hΓ hz))
  exact (he.fit_spec hh).zero hx (hf z hz)
theorem Transfer.back (ht : Transfer J f g t) (hΓ : Γ ⊆ t)
    (hf : Solves (raw f) Γ P) : Solves (raw g) Γ (J.map2.lift (jdeg P + degreeOf 1 P) P) := by
  intro z hz
  exact (ht.toBase.fit_spec (ht.fit z (hΓ hz))).zero le_rfl (hf z hz)
theorem Transfer.valuePrices (ht : Transfer J f g t) (h : Input r g t B V F a w) :
    ValuePrices (raw f) t := by
  intro Δ hs P n e hn hv hu he hlo hhi hf
  have hj : jdeg P ≤ n := by
    refine jdeg_le.mpr fun d hd => ?_
    have h₀ := degreeOf_le_iff.mp hu d hd
    have h₁ := le_degreeOf_of_mem_support 1 hd
    omega
  have hl := ht.toBase.base_linear
  have hc : degreeOf 3 (J.map2.lift (jdeg P+degreeOf 1 P) P) ≤ e+n :=
    (ht.toBase.out_seed ht.degreeB ht.degreeF ht.degreeG _ P).trans (Nat.add_le_add he hj)
  let Q := J.map2.lift (jdeg P+degreeOf 1 P) P
  have hq : Q ≠ 0 := ht.toBase.lift_ne hn le_rfl
  have hv' : degreeOf 1 Q = 0 := Nat.eq_zero_of_le_zero ((hl.slope _ P).trans hv.le)
  have hu' := (degree0 Q).trans ((hl.jet _ P).trans hj)
  refine h.scalar_small hs (embed_ne hq) (Nat.eq_zero_of_le_zero ((embed_deg Q 1).trans hv'.le))
    (embed_deg₂ Q) ((embed_deg Q 0).trans hu') ((embed_deg Q 3).trans hc) hlo hhi ?_
  intro z hz
  have heQ : eval (Curve.scalarPoint g z) (embed Q) = eval (lifted g z) (embed Q) := by
    rw [eval_eq',eval_eq']
    refine sum_congr rfl fun d hd => ?_
    have he' := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 1 hd).trans
      ((embed_deg Q 1).trans hv'.le))
    rw [Fin.prod_univ_four,Fin.prod_univ_four,he',pow_zero,pow_zero]
    rfl
  rw [heQ,embed_eval]
  exact (congrArg _ (ht.back hs hf z hz)).trans (map_zero _)
theorem Transfer.weakPrices (ht : Transfer J f g t) (h : Input r g t B V F a w)
    (hE : 42614129160 ≤ E) : WeakPrices (raw f) t E := by
  intro Δ hs P hn hv hu hl he hf
  have hb := ht.toBase
  have hc := hb.base_linear
  have hd : degreeOf 3 (J.map2.lift (jdeg P+degreeOf 1 P) P) ≤ E :=
    (hb.out_seed ht.degreeB ht.degreeF ht.degreeG _ P).trans
      ((Nat.add_le_add_left hu _).trans he)
  exact raw_weak h hs (hb.lift_ne hn le_rfl) ((hc.slope _ P).trans hv.le)
    ((hc.jet _ P).trans hu) (hc.thin _ (thin_of hv.le hl)) hd hE (ht.back hs hf)
end Pressure
end Quartz72
end
end

/- QuartzChord -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Sheet
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {f : Decoders} {z : K}
def Output (B V : Polynomial K) (F g f : Decoders) (w : K) (t : Finset K) : Prop :=
  ∀ z ∈ t, B * f z = F z * g z + Polynomial.C (z-w) * (V % B)
theorem output_exists (h : Input r g t B V F a w) : ∃ f, Output B V F g f w t := by
  have hex (z : K) : ∃ f, z ∈ t → B * f = F z * g z + Polynomial.C (z-w) * (V % B) := by
    by_cases hz : z ∈ t
    · have hd : B ∣ F z * g z + Polynomial.C (z-w) * (V % B) := by
        have hres := h.residue z hz
        have hm : F z * g z + Polynomial.C (z-w)*(V % B) +
            B * (Polynomial.C (z-w)*(V/B)) =
            Polynomial.C (z-w)*V + F z * g z := by
          calc
            _ = Polynomial.C (z-w)*((V % B)+B*(V/B)) + F z * g z := by ring
            _ = _ := by rw [EuclideanDomain.mod_add_div]
        exact (dvd_add_left (dvd_mul_right _ _)).mp (hm.symm ▸ hres)
      obtain ⟨Q,hQ⟩ := hd
      exact ⟨Q,fun _ => hQ.symm⟩
    · exact ⟨0,fun h' => (hz h').elim⟩
  choose f hf using hex
  exact ⟨f,hf⟩
theorem Output.degree (ho : Output B V F g f w t) (h : Input r g t B V F a w)
    (hz : z ∈ t) : (raw f z).natDegree ≤ d₀ := by
  change (Sheet.lift (f z)).natDegree ≤ d₀
  rw [lift_degree]
  by_cases hn : f z = 0
  · rw [hn,Polynomial.natDegree_zero]; exact Nat.zero_le _
  have hu := h.degree z hz
  have hh := h.lower
  have hw := h.width
  have hm := Polynomial.natDegree_mod_lt V (show B.natDegree ≠ 0 by omega)
  have hd : (B * f z).natDegree ≤ B.natDegree + d₀ := by
    rw [ho z hz]
    refine (Polynomial.natDegree_add_le ..).trans (max_le
      (Polynomial.natDegree_mul_le.trans ?_) ((Polynomial.natDegree_C_mul_le ..).trans ?_))
    · rw [h.height z hz]
      unfold d₀
      omega
    · omega
  rw [Polynomial.natDegree_mul h.nonzero hn] at hd
  omega
def frame (r : I → K) (B V : Polynomial K) (F : Decoders) (w : K) (i : I) : Frame :=
  let u := P1.node i
  let m := (V%B).eval u
  ⟨anchor i,label (((F 0).eval u * r i - w*m) / B.eval u),
    label (((F 1 - F 0).eval u * r i + m) / B.eval u)⟩
theorem Output.hit (ho : Output B V F g f w t) (h : Input r g t B V F a w)
    (hz : z ∈ t) (i : I) (hi : i ∈ marks r (g z)) :
    (frame r B V F w i).hit (raw f z) (label z) := by
  let u := P1.node i
  have hs : B.eval u ≠ 0 := h.sites i
  have hh : (g z).eval u = r i := (mem_filter.mp hi).2
  have he := congrArg (Polynomial.eval u) (ho z hz)
  rw [h.affine z,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_add,
    Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_C,hh] at he
  have he' : (f z).eval u = ((F 0).eval u * r i - w*(V%B).eval u)/B.eval u +
      (((F 1 - F 0).eval u * r i + (V%B).eval u) / B.eval u)*z := by
    rw [div_mul_eq_mul_div,← add_div,eq_div_iff hs,mul_comm,he]
    ring
  change ((f z).map label).eval (label u) =
    label (((F 0).eval u * r i - w*(V%B).eval u)/B.eval u) +
      label (((F 1 - F 0).eval u * r i + (V%B).eval u)/B.eval u)*label z
  rw [Polynomial.eval_map_apply,he',map_add,map_mul]
theorem Output.hits (ho : Output B V F g f w t) (h : Input r g t B V F a w)
    (hz : z ∈ t) : target ≤ score (frame r B V F w) (raw f z) (label z) := by
  refine (h.hits z hz).trans (Finset.card_le_card ?_)
  exact fun i hi => mem_filter.mpr ⟨mem_univ _,ho.hit h hz i hi⟩
def bank (B V : Polynomial K) (F : Decoders) (w : K) : Switch :=
  ⟨xp (Sheet.lift B),
    xp (Sheet.lift (F 0)) + zVar*xp (Sheet.lift (F 1-F 0)),
    (zVar-MvPolynomial.C (label w))*xp (Sheet.lift (V%B))⟩
theorem sample_xp (b f : Polynomial L) (z : L) : sample f z (xp b) = b := by
  induction b using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add,map_add,hP,hQ]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,xp_C,xp_X,map_mul,
      map_pow,sample,insert_C,insert_X]
theorem bank_value (h : Input r g t B V F a w) (f : Polynomial L) (z : K) :
    sample f (label z) (bank B V F w).F = Sheet.lift (F z) := by
  conv_rhs => rw [h.affine z,map_add,map_mul,lift_C]
  dsimp only [bank]
  rw [map_add,map_mul,sample_xp,sample_xp,sample,insert_Z]
theorem bank_fit (h : Input r g t B V F a w) (ho : Output B V F g f w t) (hz : z ∈ t) :
    (bank B V F w).Fit (raw g z) (raw f z) (label z) := by
  rw [Switch.Fit,bank_value h]
  change sample (raw g z) (label z) (xp (Sheet.lift B)) * Sheet.lift (f z) =
    Sheet.lift (F z) * Sheet.lift (g z) + sample (raw g z) (label z)
      ((zVar - MvPolynomial.C (label w)) * xp (Sheet.lift (V%B)))
  rw [sample_xp,map_mul,map_sub,sample_xp,sample,insert_Z,insert_C,← map_sub,← map_sub]
  have hh := congrArg Sheet.lift (ho z hz)
  rw [map_mul,map_add,map_mul,map_mul,lift_C] at hh
  exact hh
end Pressure
end Quartz72
end
end

/- QuartzBank -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Sheet
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {f : Decoders} {P : Panel} {H : Law} {E : ℕ}
theorem xp_jdeg (b : Polynomial L) : jdeg (xp b) = 0 := xp_wt _ (by decide) _
theorem bank_transfer (h : Input r g t B V F a w) (ho : Output B V F g f w t) :
    Transfer (bank B V F w) f g t := by
  have hz : jdeg zVar = 0 := wt_var _ _
  have h₀ : jdeg (zVar - MvPolynomial.C (label w)) = 0 := by
    refine Nat.eq_zero_of_le_zero ((wt_sub ..).trans ?_)
    rw [weightedTotalDegree_C]
    exact max_le hz.le le_rfl
  have hb : (bank B V F w).B ≠ 0 := by
    intro hh
    have he := congrArg (sample 0 0) hh
    change sample 0 0 (xp (Sheet.lift B)) = sample 0 0 0 at he
    rw [sample_xp,map_zero] at he
    exact (map_ne_zero_iff _ lift_inj).mpr h.nonzero he
  have hf : (bank B V F w).F ≠ 0 := by
    intro hh
    have he := bank_value h 0 w
    rw [hh,map_zero] at he
    have hn : F w ≠ 0 := by
      intro h'
      have hg := h.safe w h.anchor 0
      rw [h',Polynomial.eval_zero] at hg
      exact hg rfl
    exact (map_ne_zero_iff _ lift_inj).mpr hn he.symm
  refine ⟨⟨xp_jdeg _,?_,?_,hb,hf⟩,xp_deg (by decide) _,?_,?_,
    fun z hz => bank_fit h ho hz⟩
  · apply Nat.eq_zero_of_le_zero
    refine (wt_add ..).trans (max_le (xp_jdeg _).le ((weightedTotalDegree_mul_le ..).trans ?_))
    exact Nat.add_le_add hz.le (xp_jdeg _).le
  · apply Nat.eq_zero_of_le_zero
    exact (weightedTotalDegree_mul_le ..).trans (Nat.add_le_add h₀.le (xp_jdeg _).le)
  · refine (degreeOf_add_le ..).trans (max_le ?_ ((degreeOf_mul_le ..).trans ?_))
    · rw [xp_deg (by decide)]; decide
    · rw [xp_deg (by decide),zVar,degreeOf_X_self]
  · refine (degreeOf_mul_le ..).trans ?_
    rw [xp_deg (by decide),add_zero]
    refine (degreeOf_sub_le ..).trans ?_
    rw [degreeOf_C,zVar,degreeOf_X_self]
    decide
theorem cubic_bound (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    (hE : 42614129160 ≤ E) (hn : H ≠ 0) (hm : degreeOf 2 H < p)
    (hx : jetDegree H ≤ 3) (hv : degreeOf 1 H ≤ 1) (he : seedDegree H + 7 ≤ E)
    (hc : Counts g Γ H) : Γ.card ≤ 9650*E := by
  obtain ⟨f,hf⟩ := output_exists h
  have ht := bank_transfer h hf
  obtain ⟨P,hp,hu,hv,hz,hP⟩ := raw_law hn hm hx hv le_rfl hc
  obtain ⟨Q,hq,hj,hl,hd,hQ⟩ := ht.shift hΓ hp hv hu (show degreeOf 3 P+7 ≤ E by omega) hP
  have hg : GridData (frame r B V F w) (raw f) t :=
    ⟨(algebraMap K L).injective.comp P1.node.injective,fun _ hz => hf.degree h hz,
      fun _ hz => hf.hits h hz,ht.valuePrices h⟩
  exact (hg.mono hΓ).full hE (fun hs => ht.weakPrices h hE (hs.trans hΓ)) hq hl hj hd hQ
end Pressure
end Quartz72
end
end

/- QuartzDirect -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical Polynomial
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
theorem Input.general_cubic (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    {H : Law} {E : ℕ} (hE : 42614129160 ≤ E) (hn : H ≠ 0) (hm : degreeOf 2 H < p)
    (hx : jetDegree H ≤ 3) (hv : degreeOf 1 H ≤ 1) (he : seedDegree H + 7 ≤ E)
    (hc : Counts g Γ H) : Γ.card ≤ 9650*E :=
  Pressure.cubic_bound h hΓ hE hn hm hx hv he hc
theorem Input.general_cubic20 (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    {H : Law} (hn : H ≠ 0) (hx : jetDegree H ≤ 3) (hv : degreeOf 1 H ≤ 1)
    (ha : degreeOf 2 H ≤ 30000) (hb : degreeOf 3 H ≤ 20)
    (hc : Counts g Γ H) : Γ.card ≤ 412*10^12 := by
  refine (h.general_cubic hΓ (E := 42614158667) (by decide) hn
    (ha.trans_lt (by decide)) hx hv ?_ hc).trans (by decide)
  unfold seedDegree Soft.Twist.p
  omega
theorem Input.general_cubic30 (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    {H : Law} (hn : H ≠ 0) (hx : jetDegree H ≤ 3) (hv : degreeOf 1 H ≤ 1)
    (ha : degreeOf 2 H ≤ 30000) (hb : degreeOf 3 H ≤ 30)
    (hc : Counts g Γ H) : Γ.card ≤ 617*10^12 := by
  refine (h.general_cubic hΓ (E := 63921222997) (by decide) hn
    (ha.trans_lt (by decide)) hx hv ?_ hc).trans (by decide)
  unfold seedDegree Soft.Twist.p
  omega
end Quartz72
end
end
end AgMerge_RevisedNorth055

section AgMerge_RevisedNorth065
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzScheme -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
structure Exact (A : I → Frame) (P : Panel) (q : I → ℕ) : Prop where
  vanish : ∀ i, xVar^(q i) ∣ (A i).shift P
  exactOrder : ∀ i, ¬ xVar^(q i+1) ∣ (A i).shift P
structure Scheme where
  B : ℕ
  w : ℕ
  need : I → ℕ
namespace Scheme
variable (p : Scheme)
def regular : Prop := 4 ≤ p.B ∧ 1 ≤ p.w
def fullFee := ∑ i, area p.B p.w (p.need i)
def subFee (q : I → ℕ) := ∑ i, area (p.B-4) (p.w-1) (p.need i-q i)
end Scheme
variable {B w S h m n : ℕ} {P Q : Panel}
theorem strip_product₄ (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1) (hl : 4 ≤ B)
    (hw : 1 ≤ w) (hq : Q ∈ strip (B-4) (w-1) (S-degreeOf 3 P-B+(B-4)))
    (hs : degreeOf 3 P + B ≤ S) : P*Q ∈ strip B w S := by
  by_cases hn : Q = 0
  · rw [hn,mul_zero]; exact Submodule.zero_mem _
  obtain ⟨h₀,h₁,h₃⟩ := strip_caps hq hn
  exact strip_of ((weightedTotalDegree_mul_le ..).trans
      (show jdeg P+jdeg Q ≤ B by omega))
    ((degreeOf_mul_le ..).trans (by omega)) ((degreeOf_mul_le ..).trans_lt (by omega))
namespace Frame
variable (A : Frame)
abbrev Small₄ (P : Panel) (B w S m n : ℕ) :=
  Local (B-4) (w-1) (S-degreeOf 3 P-B) (m-n)
def multiplier₄ (P : Panel) (B w S m n : ℕ) : (Small₄ P B w S m n → L) →ₗ[L] Panel :=
  mix A.restore
theorem multiplier₄_room (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1) (hl : 4 ≤ B)
    (hw : 1 ≤ w) (f : Small₄ P B w S m n → L) :
    P*A.multiplier₄ P B w S m n f ∈ strip B w S := by
  rw [multiplier₄,mix_apply,Finset.mul_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [mul_smul_comm]
  have hi := i.hk
  exact Submodule.smul_mem _ _ (strip_product₄ hu hv hl hw
    (A.reverse.move_strip i.base_mem) (by omega))
theorem multiplier₄_test (h : xVar^n ∣ A.shift P) (hn : ¬xVar^(n+1) ∣ A.shift P)
    {f : Small₄ P B w S m n → L}
    (hz : trim m (A.shift (P*A.multiplier₄ P B w S m n f)) = 0) : f = 0 := by
  rw [map_mul,trim_zero] at hz
  have hd := divide_product h hn hz
  simp only [multiplier₄,mix_apply,map_sum,map_smul,A.shift_restore] at hd
  exact funext (Slot.out_test hd)
end Frame
open Module
namespace Scheme
variable (p : Scheme) (P : Panel) (A : I → Frame) (q : I → ℕ) (S : ℕ)
abbrev Extra := (i : I) → Frame.Small₄ P p.B p.w S (p.need i) (q i) → L
abbrev Report := (i : I) → hub p.B p.w (S+p.B) (p.need i)
theorem extra_rank : finrank L (p.Extra P q S) = (S-degreeOf 3 P-p.B)*p.subFee q := by
  rw [finrank_pi_fintype,subFee,mul_sum]
  exact sum_congr rfl fun i _ => (finrank_pi L).trans (Slot.local_card ..)
theorem report_rank : finrank L (p.Report S) ≤ (S+p.B)*p.fullFee := by
  let _ : ∀ i : I, Module.Free L (hub p.B p.w (S+p.B) (p.need i)) := fun _ => by infer_instance
  rw [finrank_pi_fintype,fullFee,mul_sum]
  exact sum_le_sum fun i _ => hub_rank ..
end Scheme
end Pressure
end Quartz72
end
end

/- QuartzOrderFour -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
variable {P : Panel} {d : Exp} {A : I → Frame} {q : I → ℕ} {f : Polynomial L} {z : L}
namespace Frame
variable (A : Frame)
theorem boundary_order₄ {n : ℕ} (hu : jdeg P ≤ 4) (hv : degreeOf 1 P = 1)
    (hq : xVar^(n+1) ∣ A.shift P) (hd : d ∈ (A.move P).support) (hx : d 2 = 0) :
    n ≤ d 0 + d 1 ∧ (d 1 = 1 → n ≤ d 0) ∧ d 0 + d 1 ≤ 4 ∧ d 1 ≤ 1 := by
  have hs := (A.move_slope P).trans hv.le
  rw [A.shift_scale] at hq
  obtain ⟨h₀,h₁⟩ := scale_bottom hs hq hd
  rw [hx,zero_add] at h₀ h₁
  exact ⟨h₀,h₁,(jdeg_index hd).trans ((A.move_jdeg P).trans hu),degreeOf_le_iff.mp hs _ hd⟩
theorem order_cap₄ (hi : Irreducible P) (hu : jdeg P ≤ 4) (hv : degreeOf 1 P = 1) :
    ¬xVar^6 ∣ A.shift P := by
  intro hh
  obtain ⟨d,hd,hx⟩ := A.boundary hi hv
  have h := A.boundary_order₄ (n := 5) hu hv hh hd hx
  omega
end Frame
theorem exists_profile₄ (A : I → Frame) (hi : Irreducible P) (hu : jdeg P ≤ 4)
    (hv : degreeOf 1 P = 1) : ∃ q : I → ℕ, (∀ i, q i ≤ 5) ∧ Exact A P q := by
  have hh (i : I) : ∃ n, ¬xVar^(n+1) ∣ (A i).shift P := ⟨5,(A i).order_cap₄ hi hu hv⟩
  refine ⟨fun i => Nat.find (hh i),fun i => Nat.find_min' (hh i) ((A i).order_cap₄ hi hu hv),?_,
    fun i => Nat.find_spec (hh i)⟩
  intro i
  cases he : Nat.find (hh i) with
  | zero => rw [pow_zero]; exact one_dvd _
  | succ n => exact not_not.mp (Nat.find_min (hh i) (show n < Nat.find (hh i) by omega))
theorem tip_cap₄ (hh : Exact A P q) (ha : Function.Injective fun i => (A i).α)
    (hf : f.natDegree ≤ d₀) (hn : sample f z (tip P) ≠ 0)
    (hx : degreeOf 0 (slope P) ≤ 2) (hv : degreeOf 1 P ≤ 1) :
    cnt q 3 ≤ ht P - 3*d₀ := by
  have hz : jdeg (tip P) = 0 := by
    apply Nat.eq_zero_of_le_zero
    refine jdeg_le.mpr fun d hd => ?_
    change d ∈ (pderiv 0 (pderiv 0 (slope P))).support at hd
    have ht : d + Finsupp.single 0 1 + Finsupp.single 0 1 ∈ (slope P).support :=
      derivative_index (i := 0) (derivative_index (i := 0) hd)
    have h₀ := degreeOf_le_iff.mp hx _ ht
    have h₁ := degreeOf_le_iff.mp (slope_low hv).le _ ht
    simp at h₀ h₁
    omega
  refine le_trans ?_ (tip_ht P)
  unfold cnt
  rw [Finset.card_filter]
  apply degree_floor ha hf hn
  intro i
  split
  · rename_i hi
    exact (A i).contact_fixed ((A i).tip_dvd₃ hv
      ((pow_dvd_pow _ hi).trans (hh.vanish i))) hz
  · rw [pow_zero]
    exact one_dvd _
end Pressure
end Quartz72
end
end

/- QuartzGateFour -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Scheme
variable (p : Scheme) (P : Panel) (A : I → Frame) (q : I → ℕ) (S h : ℕ)
abbrev Grid := (box p.B p.w S h) × (p.Extra P q S)
def adjust (i : I) : p.Grid P q S h →ₗ[L] Panel :=
  ((box p.B p.w S h).subtype.comp (LinearMap.fst L _ _)) -
    (LinearMap.mulLeft L P).comp
      (((A i).multiplier₄ P p.B p.w S (p.need i) (q i)).comp
        ((LinearMap.proj i).comp (LinearMap.snd L _ _)))
def gate (i : I) : p.Grid P q S h →ₗ[L] Panel ⧸ curtain (p.need i) :=
  (trim _).comp ((A i).shift.toLinearMap.comp (p.adjust P A q S h i))
theorem gate_value (i : I) (x : p.Grid P q S h) :
    p.gate P A q S h i x =
      trim (p.need i) ((A i).shift
        (x.1.val-P*(A i).multiplier₄ P p.B p.w S (p.need i) (q i) (x.2 i))) := rfl
variable {p P q A S h}
theorem gate_room (hp : p.regular) (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (i : I) (x : p.Grid P q S h) :
    p.gate P A q S h i x ∈ hub p.B p.w (S+p.B) (p.need i) := by
  rw [gate_value]
  exact (A i).shift_room (Submodule.sub_mem _ (box_strip x.1.property)
    ((A i).multiplier₄_room hu hv hp.1 hp.2 (x.2 i))) _
def gridMap (hp : p.regular) (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1) (A : I → Frame)
    (q : I → ℕ) (S h : ℕ) : p.Grid P q S h →ₗ[L] p.Report S :=
  LinearMap.pi fun i => (p.gate P A q S h i).codRestrict _ (gate_room hp hu hv i)
theorem gate_zero {hp : p.regular} {hu : jdeg P ≤ 4} {hv : degreeOf 1 P ≤ 1}
    {x : p.Grid P q S h} (hx : gridMap hp hu hv A q S h x = 0) (i : I) :
    p.gate P A q S h i x = 0 := congrArg Subtype.val (congrFun hx i)
theorem gate_test (hh : Exact A P q) {hp : p.regular} {hu : jdeg P ≤ 4}
    {hv : degreeOf 1 P ≤ 1} (f : p.Extra P q S)
    (hx : gridMap hp hu hv A q S h (0,f) = 0) : f = 0 := by
  funext i
  have he := gate_zero hx i
  rw [gate_value] at he
  apply (A i).multiplier₄_test (hh.vanish i) (hh.exactOrder i)
  simpa only [Submodule.coe_zero,zero_sub,map_neg,neg_eq_zero] using he
end Scheme
open Module
variable {P Q : Panel} {B w S h E : ℕ} {p : Scheme} {A : I → Frame} {q : I → ℕ}
instance (p : Scheme) (S : ℕ) : Module.Finite L (p.Report S) := by
  unfold Scheme.Report
  infer_instance
instance (P : Panel) (p : Scheme) (q : I → ℕ) (S : ℕ) : Module.Finite L (p.Extra P q S) := by
  unfold Scheme.Extra
  infer_instance
theorem fit_rank₄ (hu : jdeg P = 4) (hv : degreeOf 1 P = 1)
    (hc : (S-degreeOf 3 P)*layers (p.B-4) (p.w-1) (h-ht P) + (S+p.B)*p.fullFee <
      S*layers p.B p.w h + (S-degreeOf 3 P-p.B)*p.subFee q) :
    (S-degreeOf 3 P)*layers (p.B-jdeg P) (p.w-degreeOf 1 P) (h-ht P) +
      finrank L (p.Report S) < S*layers p.B p.w h + finrank L (p.Extra P q S) := by
  rw [hu,hv,p.extra_rank]
  exact lt_of_le_of_lt (Nat.add_le_add_left (p.report_rank S) _) hc
theorem fit_grid₄ (hp : p.regular) (hn : P ≠ 0) (hu : jdeg P = 4) (hv : degreeOf 1 P = 1)
    (hh : Exact A P q)
    (hc : (S-degreeOf 3 P)*layers (p.B-4) (p.w-1) (h-ht P) + (S+p.B)*p.fullFee <
      S*layers p.B p.w h + (S-degreeOf 3 P-p.B)*p.subFee q) :
    ∃ Q : box p.B p.w S h, ∃ f : p.Extra P q S,
      Scheme.gridMap hp hu.le hv.le A q S h (Q,f) = 0 ∧ ¬P ∣ Q.val :=
  escape (B := p.B) (w := p.w) (S := S) (h := h)
    (M := p.Extra P q S) (N := p.Report S) (Scheme.gridMap hp hu.le hv.le A q S h) hn
    (Scheme.gate_test hh (hp := hp) (hu := hu.le) (hv := hv.le)) (fit_rank₄ hu hv hc)
theorem quartic_ht (hu : jdeg P = 4) : 4*d₀ ≤ ht P := by
  by_contra! he
  have hx : jdeg P ≤ 3 := by
    refine jdeg_le.mpr fun d hd => ?_
    have hm := height_index hd
    unfold grade at hm
    unfold d₀ at *
    omega
  omega
def trained₄ (A : I → Frame) (q : I → ℕ) (p : Scheme) (P Q : Panel) : Prop :=
  ∀ i, ∃ M : Panel, xVar^(p.need i) ∣ (A i).shift (Q-P*M)
theorem train₄ (hp : p.regular) (hn : P ≠ 0) (hu : jdeg P = 4) (hv : degreeOf 1 P = 1)
    (hh : Exact A P q)
    (hc : (S-degreeOf 3 P)*layers (p.B-4) (p.w-1) (h-ht P) + (S+p.B)*p.fullFee <
      S*layers p.B p.w h + (S-degreeOf 3 P-p.B)*p.subFee q) :
    ∃ Q ∈ box p.B p.w S h, ¬P ∣ Q ∧ trained₄ A q p P Q := by
  obtain ⟨Q,f,hf,hnd⟩ := fit_grid₄ hp hn hu hv hh hc
  refine ⟨Q,Q.property,hnd,fun i => ?_⟩
  have hz := Scheme.gate_zero (x := (Q,f)) (hp := hp) (hu := hu.le) (hv := hv.le) hf i
  rw [Scheme.gate_value,trim_zero] at hz
  exact ⟨(A i).multiplier₄ P p.B p.w S (p.need i) (q i) (f i),hz⟩
end Pressure
end Quartz72
end
end

/- QuartzReach -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {p : Scheme} {B w h S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
theorem cancel_degree₄ (hu : jdeg P ≤ 4) (hj : jdeg Q ≤ B) (hw : degreeOf 1 Q ≤ w) :
    degreeOf 0 (cancel P Q w) ≤ B+3*w := by
  refine (degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr fun d hd => ?_)
  have h₀ := (bias_degree (i := 0) (by decide) P).trans ((degree0 P).trans hu)
  have h₁ := (slope_deg P).trans (show jdeg P-1 ≤ 3 by omega)
  refine (term_degree h₀ h₁ w d _).trans ?_
  have hc := jdeg_le.mp hj d hd
  have he := degreeOf_le_iff.mp hw d hd
  simp [uVar,zVar,xVar,degreeOf_X]
  omega
def Scheme.credit (p : Scheme) (A : I → Frame) (F : Polynomial L) (z : L) : ℕ :=
  ∑ i, if (A i).hit F z then p.need i else 0
theorem trained₄.zero (ht : trained₄ A q p P Q)
    (ha : Function.Injective fun i => (A i).α)
    {F : Polynomial L} {z : L} (hf : F.natDegree ≤ d₀) (he : sample F z P = 0)
    (hx : Pressure.ht Q < p.credit A F z) : sample F z Q = 0 := by
  by_contra hn
  apply hx.not_ge
  apply degree_floor ha hf hn
  intro i
  split
  · rename_i hh
    obtain ⟨M,hM⟩ := ht i
    have hh' := (A i).contact_at hh hM
    rwa [map_sub,map_mul,he,zero_mul,sub_zero] at hh'
  · rw [pow_zero]; exact one_dvd _
theorem GridData.reach (hg : GridData A f Γ) (hi : Irreducible P)
    (hu : jdeg P = 4) (hv : degreeOf 1 P = 1) (hh : Exact A P q) (hz : Solves f Γ P)
    (he : degreeOf 3 P ≤ E) (hp : p.regular) (hd : p.B+3*p.w ≤ 448)
    (ht : ∀ z ∈ Γ, h ≤ p.credit A (f z) (label z))
    (hc : (S-degreeOf 3 P)*layers (p.B-4) (p.w-1) (h-Pressure.ht P) + (S+p.B)*p.fullFee <
      S*layers p.B p.w h + (S-degreeOf 3 P-p.B)*p.subFee q) :
    let n := p.B+3*p.w
    let c := S+p.w*E+n
    10000*Γ.card ≤ 10000*n + 10000*c + 89000*(n-1)*c := by
  obtain ⟨Q,hQ,hnd,hq⟩ := train₄ hp hi.ne_zero hu hv hh hc
  have hne : Q ≠ 0 := fun hz => hnd (hz ▸ dvd_zero _)
  obtain ⟨h₀,h₁,hz',hx⟩ := box_caps hQ hne
  have he' := (cancel_seed P h₁).trans (Nat.add_le_add hz'.le (Nat.mul_le_mul_left _ he))
  have hn : 2 ≤ p.B+3*p.w := by have := hp.1; omega
  refine hg.values (Subset.refl _) (cancel_ne hi hv h₁ hnd) (cancel_low hv.le _ _)
    (cancel_degree₄ hu.le h₀ h₁) he' hn hd ?_
  intro z h
  exact cancel_zero h₁ (hz z h)
    (hq.zero hg.injective (hg.degree z h) (hz z h) (hx.trans_le (ht z h)))
end Pressure
end Quartz72
end
end

/- QuartzEdgeFour -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Frame
variable (A : Frame) {P : Panel} {d : Exp} {f : Polynomial L} {z : L}
theorem boundary_quartic (hu : jdeg P ≤ 4) (hv : degreeOf 1 P = 1)
    (hq : xVar^5 ∣ A.shift P) (hd : d ∈ (A.move P).support) (hx : d 2 = 0) :
    d 0 = 4 ∧ d 1 = 0 := by
  have hh := A.boundary_order₄ (n := 4) hu hv hq hd hx
  omega
theorem edge_ne₄ (hi : Irreducible P) (hu : jdeg P ≤ 4) (hv : degreeOf 1 P = 1)
    (hq : xVar^5 ∣ A.shift P) : A.edge P ≠ 0 := by
  obtain ⟨d,hd,hx⟩ := A.boundary hi hv
  have hb := A.boundary_quartic hu hv hq hd hx
  have hc : (A.edge P).coeff (d 3) = (A.move P).coeff d := by
    have hh : d ∈ A.layer P := mem_filter.mpr ⟨hd,hx⟩
    rw [edge,Polynomial.finsetSum_coeff,sum_eq_single_of_mem d hh,
      Polynomial.coeff_monomial_same]
    intro e he hne
    obtain ⟨he,hy⟩ := mem_filter.mp he
    have hg := A.boundary_quartic hu hv hq he hy
    apply Polynomial.coeff_monomial_of_ne
    intro heq
    apply hne
    ext i
    fin_cases i
    · exact hg.1.trans hb.1.symm
    · exact hg.2.trans hb.2.symm
    · exact hy.trans hx.symm
    · exact heq.symm
  intro hz
  rw [hz,Polynomial.coeff_zero] at hc
  exact mem_support_iff.mp hd hc.symm
theorem edge_eval₄ (hu : jdeg P ≤ 4) (hv : degreeOf 1 P = 1) (hq : xVar^5 ∣ A.shift P)
    (u v z : L) : eval ![u,v,0,z] (A.move P) = u^4 * (A.edge P).eval z := by
  rw [eval_eq',edge,layer,Polynomial.eval_finsetSum,mul_sum,Finset.sum_filter]
  refine sum_congr rfl fun d hd => ?_
  rw [Fin.prod_univ_four]
  by_cases hx : d 2 = 0
  · obtain ⟨h₀,h₁⟩ := A.boundary_quartic hu hv hq hd hx
    simp [h₀,h₁,hx,Polynomial.eval_monomial]
    ring
  · simp [hx,zero_pow hx]
theorem edge_miss₄ (hu : jdeg P ≤ 4) (hv : degreeOf 1 P = 1) (hq : xVar^5 ∣ A.shift P)
    (hf : sample f z P = 0) (hh : ¬A.hit f z) : (A.edge P).eval z = 0 := by
  have he := A.read_sample P f z
  rw [hf,Polynomial.eval_zero,reader,A.edge_eval₄ hu hv hq] at he
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr hh))
end Frame
end Pressure
end Quartz72
end
end

/- QuartzLossFour -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
theorem charge_select {ι β : Type} [Fintype ι] (Γ : Finset β)
    (q : ι → ℕ) (R : β → ι → Prop) [∀ z, DecidablePred (R z)] [∀ i, DecidablePred fun z => R z i]
    {m E : ℕ} (hb : ∀ i, (Γ.filter fun z => R z i).card ≤ if 5 ≤ q i then E else 0) :
    (m+1)*(Γ.filter fun z => m < (univ.filter (R z)).card).card ≤ (univ.filter fun i => 5 ≤ q i).card * E := by
  let S := Γ.filter fun z => m < (univ.filter (R z)).card
  calc
    _ = ∑ _ ∈ S, (m+1) := by rw [sum_const,smul_eq_mul,mul_comm]
    _ ≤ ∑ z ∈ S, (univ.filter (R z)).card :=
      sum_le_sum fun z hz => (mem_filter.mp hz).2
    _ ≤ ∑ z ∈ Γ, (univ.filter (R z)).card :=
      sum_le_sum_of_subset (filter_subset ..)
    _ = ∑ i, (Γ.filter fun z => R z i).card := by
      simp only [Finset.card_filter]
      rw [sum_comm]
    _ ≤ ∑ i : ι, if 5 ≤ q i then E else 0 := sum_le_sum fun i _ => hb i
    _ = _ := by rw [← sum_filter,sum_const,smul_eq_mul]
variable {A : I → Frame} {P : Panel} {q : I → ℕ} {f : K → Polynomial L}
    {Γ : Finset K} {E : ℕ}
variable {μ m u : ℕ}
def lost₄ (A : I → Frame) (f : Polynomial L) (z : L) (q : I → ℕ) :=
  (univ.filter fun i => 5 ≤ q i ∧ ¬(A i).hit f z).card
def bad₄ (μ : ℕ) (A : I → Frame) (q : I → ℕ) (f : K → Polynomial L) (Γ : Finset K) :=
  Γ.filter fun z => μ < lost₄ A (f z) (label z) q
theorem bad₄_price (hh : Exact A P q) (hi : Irreducible P) (hu : jdeg P ≤ 4)
    (hv : degreeOf 1 P = 1) (he : degreeOf 3 P + 4 ≤ E)
    (hf : ∀ z ∈ Γ, sample (f z) (label z) P = 0) :
    (μ+1)*(bad₄ μ A q f Γ).card ≤ cnt q 5 * E := by
  let R (z : K) (i : I) := 5 ≤ q i ∧ ¬(A i).hit (f z) (label z)
  have hbound (i : I) : (Γ.filter fun z => R z i).card ≤ if 5 ≤ q i then E else 0 := by
    by_cases hq : 5 ≤ q i
    · rw [ite_eq_left hq]
      have hc := (pow_dvd_pow _ hq).trans (hh.vanish i)
      refine le_trans (Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero
        ((A i).edge_ne₄ hi hu hv hc) label.injective.injOn ?_)
        (((A i).edge_degree P).trans ((Nat.add_le_add_left hu _).trans he))
      intro z hz
      obtain ⟨hz,_,hm⟩ := mem_filter.mp hz
      exact (A i).edge_miss₄ hu hv hc (hf z hz) hm
    · simp [R,hq]
  exact charge_select Γ q R hbound
def boost (q : I → ℕ) (B w m u : ℕ) : Scheme :=
  ⟨B,w,fun i => m + if 5 ≤ q i then u else 0⟩
theorem gain_generic {ι : Type} [Fintype ι] (h : ι → Prop) [DecidablePred h] (q : ι → ℕ)
    (m u : ℕ) :
    m * (univ.filter h).card + u*(univ.filter fun i => 5 ≤ q i).card =
      (∑ i, if h i then m + if 5 ≤ q i then u else 0 else 0) +
        u*(univ.filter fun i => 5 ≤ q i ∧ ¬h i).card := by
  rw [Finset.card_filter,Finset.card_filter,Finset.card_filter,mul_sum,mul_sum,mul_sum,
    ← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : h i <;> by_cases hq : 5 ≤ q i <;> simp [hi,hq]
theorem gain_arith {x y z a b c : ℕ} (hh : x+y = z+a) (he : b ≤ x) (hc : a ≤ c)
    (hd : a ≤ y) : b + (y-c) ≤ z := by omega
theorem gain_abstract {ι : Type} [Fintype ι] (h : ι → Prop) [DecidablePred h] (q : ι → ℕ)
    (hs : target ≤ (univ.filter h).card)
    (hl : (univ.filter fun i => 5 ≤ q i ∧ ¬h i).card ≤ μ) (m u : ℕ) :
    m*target + u*((univ.filter fun i => 5 ≤ q i).card-μ) ≤
      (∑ i, if h i then m + if 5 ≤ q i then u else 0 else 0) := by
  have hh := gain_generic h q m u
  have he := Nat.mul_le_mul_left m hs
  have hc := Nat.mul_le_mul_left u hl
  rw [Nat.mul_sub]
  have hd := Nat.mul_le_mul_left u
    (card_le_card (show (univ.filter fun i => 5 ≤ q i ∧ ¬h i) ⊆
      (univ.filter fun i => 5 ≤ q i) from
      fun _ hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.1⟩))
  exact gain_arith hh he hc hd
theorem gain_floor {f : Polynomial L} {z : L} (hs : target ≤ score A f z)
    (hl : lost₄ A f z q ≤ μ) (B w m u : ℕ) :
    m*target + u*(cnt q 5-μ) ≤ (boost q B w m u).credit A f z :=
  gain_abstract (fun i => (A i).hit f z) q hs hl _ _
end Pressure
end Quartz72
end
end

/- QuartzTipFive -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
variable {A : I → Frame} {P : Panel} {q : I → ℕ} {f : Polynomial L} {z : L} {μ : ℕ}
theorem Frame.tip_dvd₅ (A : Frame) (hv : degreeOf 1 P ≤ 1) (hq : xVar^5 ∣ A.shift P) :
    xVar^2 ∣ A.shift (tip P) := by
  have hh := divide_partial (i := 1) (by decide) hq
  rw [shift_slope] at hh
  have hu := divide_partial (i := 0) (by decide) (divide_x (n := 4) hh)
  rw [shift_shape,flat hv,map_zero,add_zero] at hu
  have ht := divide_partial (i := 0) (by decide) (divide_x (n := 3) hu)
  have hm : pderiv 1 (pderiv 0 (pderiv 1 P)) = 0 :=
    pderiv_eq_zero_of_degreeOf_eq_zero (Nat.eq_zero_of_le_zero
      ((degreeOf_pderiv_le ..).trans (slope_low hv).le))
  rw [shift_shape,hm,map_zero,add_zero] at ht
  exact divide_x ht
def strength₄ (A : I → Frame) (f : Polynomial L) (z : L) (q : I → ℕ) (i : I) :=
  if (A i).hit f z then (if 3 ≤ q i then 1 else 0) + (if 5 ≤ q i then 1 else 0) else 0
theorem strength₄_generic {ι : Type} [Fintype ι] (q : ι → ℕ) (h : ι → Prop)
    [DecidablePred h] :
    (univ.filter fun i => 3 ≤ q i).card + (univ.filter fun i => 5 ≤ q i).card +
    (univ.filter h).card ≤
    (∑ i, if h i then (if 3 ≤ q i then 1 else 0) + (if 5 ≤ q i then 1 else 0) else 0) +
    Fintype.card ι + (univ.filter fun i => 5 ≤ q i ∧ ¬h i).card := by
  have ht : Fintype.card ι = (∑ _ : ι, 1 : ℕ) := by rw [sum_const,card_univ,smul_eq_mul,mul_one]
  rw [Finset.card_filter,Finset.card_filter,Finset.card_filter,Finset.card_filter,ht,
    ← sum_add_distrib,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : h i <;>
    simp only [hi,not_true_eq_false,not_false_eq_true,and_false,and_true,↓reduceIte] <;>
    split_ifs <;> omega
theorem strength₄_sum (A : I → Frame) (f : Polynomial L) (z : L) (q : I → ℕ) :
    cnt q 3 + cnt q 5 + score A f z ≤ (∑ i, strength₄ A f z q i) + sites + lost₄ A f z q := by
  have he := strength₄_generic q (fun i => (A i).hit f z)
  rw [IRSProfile.card_index] at he
  exact he
theorem tip_cap₅ (hh : Exact A P q) (ha : Function.Injective fun i => (A i).α)
    (hf : f.natDegree ≤ d₀) (hn : sample f z (tip P) ≠ 0)
    (hv : degreeOf 1 P ≤ 1) (hs : target ≤ score A f z) (hl : lost₄ A f z q ≤ μ) :
    cnt q 3 + cnt q 5 ≤ 214862 + μ + (ht P - 4*d₀) := by
  have hu : ∑ i, strength₄ A f z q i ≤ ht (tip P) := by
    apply degree_floor ha hf hn
    intro i
    by_cases hi : (A i).hit f z
    · refine (A i).contact_at hi ?_
      rw [strength₄,ite_eq_left hi]
      by_cases h₄ : 5 ≤ q i
      · rw [ite_eq_left (show 3 ≤ q i by omega),ite_eq_left h₄]
        exact (A i).tip_dvd₅ hv ((pow_dvd_pow _ h₄).trans (hh.vanish i))
      · rw [ite_eq_right h₄,add_zero]
        split
        · rename_i h₂
          exact (A i).tip_dvd₃ hv ((pow_dvd_pow _ h₂).trans (hh.vanish i))
        · rw [pow_zero]; exact one_dvd _
    · rw [strength₄,ite_eq_right hi,pow_zero]; exact one_dvd _
  have he := strength₄_sum A f z q
  have hm := hu.trans (tip_ht P)
  unfold d₀ sites target at *
  omega
end Pressure
end Quartz72
end
end

/- QuartzCrown -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
def crown (P : Panel) := pderiv 0 (tip P)
variable {P : Panel}
theorem crown_fixed (hu : jdeg P ≤ 4) : jdeg (crown P) = 0 := by
  have ht := tip_deg P
  exact Nat.eq_zero_of_le_zero ((jdeg_partial 0 (.inl rfl) (tip P)).trans (by omega))
theorem crown_ht (P : Panel) : ht (crown P) ≤ ht P - 4*d₀ := by
  have ht := tip_ht P
  exact (ht_partial 0 (.inl rfl) (tip P)).trans (by unfold d₀ at *; omega)
theorem crown_ne (hb : degreeOf 0 (slope P) = 3) : crown P ≠ 0 := by
  have hh : ∃ d ∈ (slope P).support, d 0 = 3 := by
    by_contra! hn
    have hc : degreeOf 0 (slope P) ≤ 2 := by
      refine degreeOf_le_iff.mpr fun d hd => ?_
      have he := hn d hd
      have hz := le_degreeOf_of_mem_support 0 hd
      omega
    omega
  obtain ⟨d,hd,h₀⟩ := hh
  let e := vector 0 (d 1) (d 2) (d 3)
  have he : e + Finsupp.single 0 1 + Finsupp.single 0 1 + Finsupp.single 0 1 = d := by
    ext i
    fin_cases i <;> simp [e,h₀]
  have h₂ : (2 : L) ≠ 0 := by
    change ((2 : ℕ) : L) ≠ 0
    rw [Ne,CharP.cast_eq_zero_iff L K1.p]
    decide
  have h₃ : (3 : L) ≠ 0 := by
    change ((3 : ℕ) : L) ≠ 0
    rw [Ne,CharP.cast_eq_zero_iff L K1.p]
    decide
  intro hz
  have hc : (pderiv 0 (pderiv 0 (pderiv 0 (slope P)))).coeff e = 0 := by
    change (crown P).coeff e = 0
    rw [hz]; rfl
  rw [coeff_pderiv,coeff_pderiv,coeff_pderiv,he] at hc
  have hh : e 0 = 0 := rfl
  norm_num [hh] at hc
  exact mem_support_iff.mp hd ((hc.resolve_right h₂).resolve_right h₃)
namespace Frame
variable (A : Frame)
theorem shift₄ {P : Panel} (hv : pderiv 1 (pderiv 1 P) = 0) :
    pderiv 0 (pderiv 0 (pderiv 0 (pderiv 0 (A.shift P)))) =
      xVar^4 * A.shift (pderiv 0 (pderiv 0 (pderiv 0 (pderiv 0 P)))) +
      4*xVar^3 * A.shift (pderiv 0 (pderiv 0 (pderiv 0 (pderiv 1 P)))) := by
  have hx : pderiv 0 xVar = 0 := by simp [xVar,pderiv_X]
  have hh : pderiv 0 (3 : Panel) = 0 := by
    have hc : (MvPolynomial.C (3:L) : Panel) = 3 := map_ofNat _ _
    rw [← hc,pderiv_C]
  rw [A.shift₃ hv,map_add,pderiv_mul,pderiv_pow,hx,pderiv_mul,pderiv_mul,pderiv_pow,hx,hh,
    shift_shape,shift_shape,pderiv_comm 1 0 (pderiv 0 (pderiv 0 P)),
    pderiv_comm 1 0 (pderiv 0 P),pderiv_comm 1 0 P,
    pderiv_comm 1 0 (pderiv 0 (pderiv 1 P)),pderiv_comm 1 0 (pderiv 1 P),hv,
    map_zero,map_zero,map_zero]
  ring
theorem crown_dvd (hv : degreeOf 1 P ≤ 1) (hq : xVar^4 ∣ A.shift P) :
    xVar^1 ∣ A.shift (crown P) := by
  have hh := divide_partial (i := 0) (by decide) (divide_partial (i := 0) (by decide)
    (divide_partial (i := 0) (by decide) (divide_partial (i := 0) (by decide) hq)))
  rw [A.shift₄ (flat hv)] at hh
  have hu := (dvd_add_right (dvd_mul_right _ _)).mp hh
  rw [mul_comm (4 : Panel),mul_assoc] at hu
  have hc : (4 : L) ≠ 0 := by
    change ((4 : ℕ) : L) ≠ 0
    rw [Ne,CharP.cast_eq_zero_iff L K1.p]
    decide
  refine divide_constant _ hc ?_
  rw [show (MvPolynomial.C (4:L) : Panel) = 4 from map_ofNat _ _]
  exact divide_cancel (m := 3) hu
end Frame
theorem crown_cap {A : I → Frame} {q : I → ℕ} {f : Polynomial L} {z : L}
    (hh : Exact A P q) (ha : Function.Injective fun i => (A i).α)
    (hf : f.natDegree ≤ d₀) (hn : sample f z (crown P) ≠ 0)
    (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1) :
    cnt q 4 ≤ ht P - 4*d₀ := by
  refine le_trans ?_ (crown_ht P)
  unfold cnt
  rw [Finset.card_filter]
  apply degree_floor ha hf hn
  intro i
  split
  · rename_i hi
    exact (A i).contact_fixed ((A i).crown_dvd hv
      ((pow_dvd_pow _ hi).trans (hh.vanish i))) (crown_fixed hu)
  · rw [pow_zero]
    exact one_dvd _
end Pressure
end Quartz72
end
end

/- QuartzAxisTri -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
variable {P : Panel} {A : Frame}
theorem sample_affine (hu : degreeOf 0 P ≤ 1) (hv : degreeOf 1 P = 0)
    (f : Polynomial L) (z : L) :
    sample f z P = sample 0 z P + f * sample 0 z (pderiv 0 P) := by
  rw [P.as_sum,map_sum,map_sum,map_sum,map_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun d hd => ?_
  have h₀ := (le_degreeOf_of_mem_support 0 hd).trans hu
  have h₁ := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 1 hd).trans hv.le)
  rw [pderiv_monomial,sample,sample,insert_monomial,insert_monomial,insert_monomial]
  rcases show d 0 = 0 ∨ d 0 = 1 by omega with e|e <;> simp [e,h₁]
  ring
theorem tip_low (hv : degreeOf 1 P ≤ 1) : degreeOf 1 (tip P) = 0 :=
  Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le ..).trans
    ((degreeOf_pderiv_le ..).trans (slope_low hv).le))
theorem tip_affine (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1) (f : Polynomial L) (z : L) :
    sample f z (tip P) = sample 0 z (tip P) + f * sample 0 z (crown P) :=
  sample_affine ((degree0 _).trans ((tip_deg P).trans (by omega))) (tip_low hv) _ _
def triangleRow (P : Panel) (u : L → Polynomial L) (a b c : L) : Polynomial L :=
  Polynomial.C (b-c) * (sample (u a) a (tip P) * sample 0 b (crown P) * sample 0 c (crown P))
def triangle (P : Panel) (a b c : L) : Polynomial L :=
  triangleRow P 0 a b c + triangleRow P 0 b c a + triangleRow P 0 c a b
theorem triangle_change (A : Frame) (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1) (a b c : L) :
    triangle P a b c = triangleRow P (Polynomial.C ∘ A.c) a b c +
      triangleRow P (Polynomial.C ∘ A.c) b c a + triangleRow P (Polynomial.C ∘ A.c) c a b := by
  simp only [triangle,triangleRow,Function.comp_apply,Pi.zero_apply ]
  rw [tip_affine hu hv (Polynomial.C _),tip_affine hu hv (Polynomial.C _),
    tip_affine hu hv (Polynomial.C _)]
  simp only [Frame.c,map_sub,map_add,map_mul]
  ring
theorem triangle_row_degree (P : Panel) (a b c : L) :
    (triangleRow P 0 a b c).natDegree ≤ d₀+3*(ht P-4*d₀) := by
  refine (Polynomial.natDegree_C_mul_le ..).trans (Polynomial.natDegree_mul_le.trans ?_)
  refine (Nat.add_le_add (Polynomial.natDegree_mul_le.trans
    (Nat.add_le_add (sample_degree (f := 0) (by simp) a _) (sample_degree (f := 0) (by simp) b _)))
    (sample_degree (f := 0) (by simp) c _)).trans ?_
  have hc := crown_ht P
  have ht := tip_ht P
  unfold d₀ at *
  omega
theorem triangle_degree (P : Panel) (a b c : L) :
    (triangle P a b c).natDegree ≤ d₀+3*(ht P-4*d₀) :=
  Polynomial.natDegree_add_le_of_degree_le
    (Polynomial.natDegree_add_le_of_degree_le (triangle_row_degree ..)
      (triangle_row_degree ..)) (triangle_row_degree ..)
end Pressure
end Quartz72
end
end

/- QuartzAxisCount -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
variable {P : Panel} {A : I → Frame} {q : I → ℕ}
def tripleOrder (n : ℕ) := ((if 3 ≤ n then 1 else 0) + (if 5 ≤ n then 1 else 0)) +
  (if 4 ≤ n then 1 else 0) + (if 4 ≤ n then 1 else 0)
theorem Frame.triangle_local (A : Frame) {n : ℕ} (hq : xVar^n ∣ A.shift P)
    (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1) (a b c : L) :
    (Polynomial.X - Polynomial.C A.α)^(tripleOrder n) ∣
      triangleRow P (Polynomial.C ∘ A.c) a b c := by
  have h₁ : xVar^((if 3 ≤ n then 1 else 0) + (if 5 ≤ n then 1 else 0)) ∣ A.shift (tip P) := by
    by_cases hh : 5 ≤ n
    · rw [ite_eq_left (show 3 ≤ n by omega),ite_eq_left hh]
      exact A.tip_dvd₅ hv ((pow_dvd_pow _ hh).trans hq)
    rw [ite_eq_right hh,add_zero]
    split
    · rename_i ht
      exact A.tip_dvd₃ hv ((pow_dvd_pow _ ht).trans hq)
    · rw [pow_zero]; exact one_dvd _
  have h₂ : xVar^(if 4 ≤ n then 1 else 0) ∣ A.shift (crown P) := by
    split
    · rename_i ht
      exact A.crown_dvd hv ((pow_dvd_pow _ ht).trans hq)
    · rw [pow_zero]; exact one_dvd _
  rw [tripleOrder,pow_add,pow_add]
  refine dvd_mul_of_dvd_right (mul_dvd_mul (mul_dvd_mul ?_ ?_) ?_) _
  · exact A.contact_at Polynomial.eval_C h₁
  · exact A.contact_fixed h₂ (crown_fixed hu)
  · exact A.contact_fixed h₂ (crown_fixed hu)
theorem triangle_sum (q : I → ℕ) :
    ∑ i, tripleOrder (q i) = cnt q 3 + cnt q 5 + cnt q 4 + cnt q 4 := by
  unfold tripleOrder cnt
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib]
  simp only [Finset.card_filter]
theorem divisibility_bound {R : Polynomial L} (ha : Function.Injective fun i => (A i).α)
    (hn : R ≠ 0) (m : I → ℕ)
    (hm : ∀ i, (Polynomial.X - Polynomial.C (A i).α)^(m i) ∣ R) :
    ∑ i, m i ≤ R.natDegree := by
  let b (i : I) := (Polynomial.X - Polynomial.C (A i).α)^m i
  have hd : (∏ i, b i) ∣ R :=
    Fintype.prod_dvd_of_coprime (fun i j hij =>
      (Polynomial.pairwise_coprime_X_sub_C ha hij).pow) hm
  have hd' := Polynomial.natDegree_le_of_dvd hd hn
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => (Polynomial.monic_X_sub_C _).pow _)] at hd'
  simpa only [b,Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C,mul_one] using hd'
theorem triangle_bound (hh : Exact A P q) (ha : Function.Injective fun i => (A i).α)
    (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1) {a b c : L}
    (hn : triangle P a b c ≠ 0) :
    cnt q 3 + cnt q 5 + cnt q 4 + cnt q 4 ≤ d₀+3*(ht P-4*d₀) := by
  rw [← triangle_sum]
  refine (divisibility_bound ha hn _ ?_).trans (triangle_degree ..)
  intro i
  rw [triangle_change (A i) hu hv]
  have ht := (A i).triangle_local (hh.vanish i) hu hv
  exact dvd_add (dvd_add (ht ..) (ht ..)) (ht ..)
end Pressure
end Quartz72
end
end

/- QuartzWideNumbers -/
section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Wide
def depth : ℕ := 75*target
theorem area_large : area 100 24 75 = 53650 := by decide +kernel
theorem area₂ : area 96 23 73 = 49000 := by decide +kernel
theorem area₃ : area 96 23 72 = 47524 := by decide +kernel
theorem area₄ : area 96 23 71 = 46072 := by decide +kernel
theorem area₅ : area 96 23 70 = 44644 := by decide +kernel
theorem depth_large : layers 100 24 depth = 13516406425 := by decide +kernel
theorem depth_small : layers 96 23 (depth-4*d₀) = 11991585812 := by decide +kernel
theorem cols_small : cols 96 23 = 2052 := by decide +kernel
end Wide
end Pressure
end Quartz72
end
end

/- QuartzWideShape -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Wide
def plan : Scheme := ⟨100,24,fun _ => 75⟩
theorem slide {B w L x : ℕ} (h : x + d₀*B ≤ L) :
    layers B w (L-x) + cols B w*x = layers B w L := by
  rw [layers,layers,cols,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [← Nat.left_distrib]
  have hu : i ≤ B := Nat.le_of_lt_succ (mem_range.mp hi)
  have hd := Nat.mul_le_mul_left d₀ hu
  exact congrArg (fun r => (min i w + 1)*r) (by omega : L-x-d₀*i+x = L-d₀*i)
theorem depth_linear {x : ℕ} (hx : x ≤ 269375) :
    layers 96 23 (depth-(4*d₀+x)) + 2052*x = 11991585812 := by
  have he := slide (B := 96) (w := 23) (L := depth-4*d₀)
    (x := x) (by unfold depth target d₀; omega)
  rw [cols_small,depth_small,Nat.sub_sub] at he
  exact he
end Wide
end Pressure
end Quartz72
end
end

/- QuartzAxisLayer -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
variable {B w L₀ e x y H : ℕ}
theorem linear (h : d₀*B ≤ L₀) :
    layers B w L₀ + d₀*weights B w = cols B w * L₀ := by
  rw [layers,cols,weights,mul_sum,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have hi' := (Nat.mul_le_mul_left d₀ (show i ≤ B from
    Nat.le_of_lt_succ (mem_range.mp hi))).trans h
  rw [← Nat.mul_assoc d₀, Nat.mul_comm (d₀*i),← Nat.left_distrib,Nat.sub_add_cancel hi']
theorem strip (h : d₀*B ≤ L₀) (he : e ≤ d₀) :
    layers B w (L₀-e) + cols B w*e ≤ layers B w L₀ + (w+1)*e := by
  cases B with
  | zero =>
    simp only [layers,cols,zero_add,sum_range_one,min_eq_left (Nat.zero_le _),Nat.mul_zero,
      Nat.sub_zero,Nat.one_mul]
    exact Nat.add_le_add (Nat.sub_le ..) (Nat.le_mul_of_pos_left e (Nat.succ_pos _))
  | succ B =>
    have hs := Wide.slide (w := w) (B := B) (x := e) (L := L₀)
      (by rw [Nat.mul_succ] at h; omega)
    have hb := Nat.mul_le_mul_right e (Nat.add_le_add_right (min_le_right (B+1) w) 1)
    have hl := Nat.mul_le_mul_left (min (B+1) w + 1)
      (Nat.sub_le_sub_right (Nat.sub_le L₀ e) (d₀*(B+1)))
    unfold layers cols at *
    rw [sum_range_succ _ (B+1),sum_range_succ _ (B+1),sum_range_succ _ (B+1),Nat.add_mul _ _ e]
    omega
theorem cut (hb : 4 ≤ B) (hw : 1 ≤ w) (hd : d₀*B+x ≤ L₀) (hy : y ≤ d₀)
    (hh : 4*d₀+x+y ≤ H) :
    layers (B-4) (w-1) (L₀-H) + d₀*weights (B-4) (w-1) +
        cols (B-4) (w-1)*(4*d₀+x+y) ≤ cols (B-4) (w-1)*L₀ + w*y := by
  have hh' : 4*d₀+x ≤ L₀ := by unfold d₀ at *; omega
  have hd' : d₀*(B-4) ≤ L₀-(4*d₀+x) := by
    rw [Nat.mul_sub]
    unfold d₀ at *
    omega
  have h₁ := strip (w := w-1) hd' hy
  have h₂ := linear (w := w-1) hd'
  have h₃ : layers (B-4) (w-1) (L₀-H) ≤ layers (B-4) (w-1) (L₀-(4*d₀+x)-y) := by
    rw [Nat.sub_sub]
    exact layers_mono (Nat.sub_le_sub_left hh _)
  have he : cols (B-4) (w-1)*(L₀-(4*d₀+x)) + cols (B-4) (w-1)*(4*d₀+x) =
      cols (B-4) (w-1)*L₀ := by rw [← Nat.left_distrib,Nat.sub_add_cancel hh']
  rw [Nat.sub_add_cancel hw] at h₁
  rw [Nat.mul_add _ _ y]
  omega
end Axis
end Pressure
end Quartz72
end
end
end AgMerge_RevisedNorth065

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzAxisPlate -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
structure Plate where
  B : ℕ
  w : ℕ
  m : ℕ
  u : ℕ
  s : ℕ
  μ : ℕ
  lo : ℕ
  hi : ℕ
  C : ℕ
  H : ℕ
  c : ℕ
  t : ℕ
  f : ℕ
  e : ℕ
  F : ℕ
  v : ℕ
  y : ℕ
  p : ℕ
namespace Plate
variable (d : Plate)
def plan (q : I → ℕ) := boost q d.B d.w d.m d.u
def depth (k : ℕ) := d.m*target + d.u*(k-d.μ)
def jet := d.B + 3*d.w
def dropped := (d.hi + d.μ)/(d.μ+1)
def total (k : ℕ) := sites*d.f + k*d.e
def small (k : ℕ) := sites*d.F + k*d.p
def Safe : Prop :=
  4 ≤ d.B ∧ d.B ≤ 200 ∧ 1 ≤ d.w ∧ 1 ≤ d.s ∧ 5 ≤ d.u ∧ d.jet ≤ 448 ∧
  d.f+d.e+d.F+d.p ≤ 10000000 ∧
  (10000+89000*(d.jet-1))*(d.s+d.w)+10000*d.dropped ≤ 10000*391970
def Match : Prop :=
  cols d.B d.w = d.C ∧ weights d.B d.w = d.H ∧
  cols (d.B-4) (d.w-1) = d.c ∧ weights (d.B-4) (d.w-1) = d.t ∧
  area d.B d.w d.m = d.f ∧ area d.B d.w (d.m+d.u) = d.f+d.e ∧
  area (d.B-4) (d.w-1) (d.m-2) = d.F ∧
  area (d.B-4) (d.w-1) (d.m-3) + d.v = d.F ∧
  area (d.B-4) (d.w-1) (d.m-4) + d.v + d.y = d.F ∧
  area (d.B-4) (d.w-1) (d.m+d.u-5) + d.v + d.y = d.F+d.p
def Budget (r a b k x δ h : ℕ) : Prop :=
  d.s*(d.total k + d₀*d.H) + r*(d.c*h + d.w*δ + a*d.v + b*d.y) + 1000000 ≤
  d.s*(d.C*h) + r*(d.small k + d₀*d.t + d.c*(4*d₀+x+δ))
def Valid : Prop :=
  ∀ (a b k x δ h : ℕ),
    d.lo ≤ k → k ≤ d.hi → a ≤ sites → a+k ≤ 214862+d.μ+x →
    b ≤ x+δ → a+k+2*b ≤ d₀+3*x+2*δ → x ≤ 131073+k →
    (δ = 0 ∨ x = 131073+k) → d.m*target+d.u*k ≤ h+d.u*d.μ →
    d₀*d.B+x ≤ h ∧ d.Budget d.s a b k x δ h ∧ d.Budget (d.s-1) a b k x δ h
theorem fee_at (hm : d.Match) (i : ℕ) :
    area d.B d.w (d.m + if 5 ≤ i then d.u else 0) = d.f + if 5 ≤ i then d.e else 0 := by
  split
  · exact hm.2.2.2.2.2.1
  · simp only [Nat.add_zero,hm.2.2.2.2.1]
theorem sub_at (hm : d.Match) {i : ℕ} (hi : i ≤ 5) :
    d.F + (if 5 ≤ i then d.p else 0) ≤
      area (d.B-4) (d.w-1) (d.m + (if 5 ≤ i then d.u else 0) - i) +
      (if 3 ≤ i then d.v else 0) + (if 4 ≤ i then d.y else 0) := by
  obtain ⟨_,_,_,_,_,_,h₂,h₃,h₄,h₅⟩ := hm
  by_cases h : i ≤ 2
  · simp only [ite_eq_right (show ¬5 ≤ i by omega),
      ite_eq_right (show ¬3 ≤ i by omega),ite_eq_right (show ¬4 ≤ i by omega),
      Nat.add_zero,← h₂]
    exact Plan.area_mono (Nat.sub_le_sub_left h _)
  rcases show i = 3 ∨ i = 4 ∨ i = 5 by omega with rfl|rfl|rfl
  · simpa using h₃.ge
  · simpa using h₄.ge
  · simpa using h₅.ge
theorem max_at (hs : d.Safe) (hm : d.Match) {i : ℕ} (hi : i ≤ 5) :
    area d.B d.w (d.m + if 5 ≤ i then d.u else 0) +
      area (d.B-4) (d.w-1) (d.m + (if 5 ≤ i then d.u else 0) - i) ≤ 10000000 := by
  have hu := hs.2.2.2.2.1
  have hb := hs.2.2.2.2.2.2.1
  have hh := hm.2.2.2.2.2.2.2.2.2
  rw [d.fee_at hm]
  have hd : d.m + (if 5 ≤ i then d.u else 0) - i ≤ d.m + d.u - 5 := by
    split <;> omega
  have ht := Plan.area_mono (B := d.B-4) (w := d.w-1) hd
  exact (Nat.add_le_add (show d.f + (if 5 ≤ i then d.e else 0) ≤ d.f+d.e by split <;> omega) ht).trans (by omega)
end Plate
end Axis
end Pressure
end Quartz72
end
end

/- QuartzAxisFee -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
namespace Plate
variable (d : Plate)
theorem fee (hm : d.Match) (q : I → ℕ) :
    (d.plan q).fullFee = d.total (cnt q 5) := by
  simp only [Scheme.fullFee,plan,boost,d.fee_at hm,sum_add_distrib,
    ← sum_filter,sum_const,smul_eq_mul,card_univ,IRSProfile.card_index]
  rfl
theorem sum_abstract {ι : Type} [Fintype ι] (f g : ι → ℕ) {M : ℕ}
    (h : ∀ i, f i + g i ≤ M) : (∑ i, f i) + (∑ i, g i) ≤ Fintype.card ι*M := by
  rw [← sum_add_distrib]
  refine (sum_le_sum (s := univ) (fun i _ => h i)).trans ?_
  rw [sum_const,smul_eq_mul,card_univ]
theorem sum_generic {ι : Type} [Fintype ι] (hi : Fintype.card ι = 262144) (hs : d.Safe) (hm : d.Match) {q : ι → ℕ} (hq : ∀ i, q i ≤ 5) :
    (∑ i, area d.B d.w (d.m + if 5 ≤ q i then d.u else 0)) +
    (∑ i, area (d.B-4) (d.w-1) (d.m + (if 5 ≤ q i then d.u else 0) - q i)) ≤
      262144 * 10000000 := by
  rw [← hi]
  exact sum_abstract _ _ (fun i => d.max_at hs hm (hq i))
theorem sum_bound (hs : d.Safe) (hm : d.Match) {q : I → ℕ} (hq : ∀ i, q i ≤ 5) :
    (d.plan q).fullFee + (d.plan q).subFee q ≤ 262144*10000000 := by
  simp only [Scheme.fullFee,Scheme.subFee,plan,boost]
  exact d.sum_generic (by rw [IRSProfile.card_index]) hs hm hq
theorem fee_generic {ι : Type} [Fintype ι] (hi : Fintype.card ι = sites) (hm : d.Match) {q : ι → ℕ}
    (hq : ∀ i, q i ≤ 5) :
    sites*d.F + (univ.filter fun i => 5 ≤ q i).card * d.p ≤
      (∑ i, area (d.B-4) (d.w-1) (d.m + (if 5 ≤ q i then d.u else 0) - q i)) +
      (univ.filter fun i => 3 ≤ q i).card * d.v +
      (univ.filter fun i => 4 ≤ q i).card * d.y := by
  have hh := sum_le_sum (s := univ) fun i _ => d.sub_at hm (hq i)
  simp only [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,card_univ] at hh
  rw [hi] at hh
  exact hh
theorem fee_small (hm : d.Match) {q : I → ℕ} (hq : ∀ i, q i ≤ 5) :
    d.small (cnt q 5) ≤ (d.plan q).subFee q + cnt q 3*d.v + cnt q 4*d.y := by
  simp only [small,cnt,Scheme.subFee,plan,boost]
  exact d.fee_generic (by rw [IRSProfile.card_index]) hm hq
theorem trim {a b k H μ : ℕ} (ha : a ≤ sites) (hb : b ≤ sites)
    (hc : a+k ≤ 214862+μ+H) (hd : a+k+b+b ≤ d₀+3*H) (hf : b ≤ H) :
    ∃ x δ : ℕ, x+δ ≤ H ∧ δ ≤ d₀ ∧
      a+k ≤ 214862+μ+x ∧ b ≤ x+δ ∧ a+k+2*b ≤ d₀+3*x+2*δ ∧ x ≤ 131073+k ∧
      (δ = 0 ∨ x = 131073+k) := by
  unfold sites d₀ at *
  by_cases he : H ≤ 131073+k
  · exact ⟨H,0,by omega⟩
  · exact ⟨131073+k,b-(131073+k),by omega⟩
end Plate
end Axis
end Pressure
end Quartz72
end
end

/- QuartzAxisCheck -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
namespace Plate
variable (d : Plate)
theorem interior (hs : d.Safe) (hm : d.Match)
    {q : I → ℕ} (hq : ∀ i, q i ≤ 5) {H x δ h r : ℕ}
    (hd : d₀*d.B+x ≤ h) (hy : δ ≤ d₀) (hh : 4*d₀+x+δ ≤ H)
    (hb : d.Budget r (cnt q 3) (cnt q 4) (cnt q 5) x δ h) :
    d.s*(d.plan q).fullFee + r*layers (d.B-4) (d.w-1) (h-H) + 1000000 ≤
    d.s*layers d.B d.w h + r*(d.plan q).subFee q := by
  have hc := cut hs.1 hs.2.2.1 hd hy hh
  rw [hm.2.2.1,hm.2.2.2.1] at hc
  have hl := linear (w := d.w) ((Nat.le_add_right _ _).trans hd)
  rw [hm.1,hm.2.1] at hl
  have hm' := d.fee_small hm hq
  rw [d.fee hm]
  unfold Budget at hb
  linarith only [hb,Nat.mul_le_mul_left r hc,Nat.mul_le_mul_left r hm',
    congrArg (d.s * ·) hl]
theorem combine {s E e L M F G B : ℕ} (hs : 1 ≤ s) (hE : 2130706434 ≤ E)
    (he : e ≤ E) (hb : B ≤ 200) (hf : F+G ≤ 262144*10000000)
    (h₀ : s*F + s*M + 1000000 ≤ s*L + s*G)
    (h₁ : s*F + (s-1)*M + 1000000 ≤ s*L + (s-1)*G) :
    (s*E-e)*M + (s*E+B)*F < s*E*L + (s*E-e-B)*G := by
  have h₂ : e ≤ s*E := he.trans (Nat.le_mul_of_pos_left E hs)
  have h₃ : (s*E-e)*G ≤ (s*E-e-B)*G + B*G := by
    rw [Nat.sub_mul (s*E-e) B G]
    omega
  have h₄ : B*(F+G) < 1000000*E :=
    (Nat.mul_le_mul hb hf).trans_lt (by omega)
  have h₅ := Nat.mul_le_mul_left (E-e) h₀
  have h₆ := Nat.mul_le_mul_left e h₁
  zify [hs,h₂,he] at h₅ h₆ h₃ h₄ ⊢
  linarith only [h₃,h₄,h₅,h₆]
theorem rate {E n s w m D R : ℕ} (hE : 2130706434 ≤ E) (hn : n ≤ 448)
    (hc : (10000+89000*(n-1))*(s+w)+10000*m ≤ 10000*391970)
    (hd : D ≤ m*E)
    (hr : 10000*R ≤ 10000*n + 10000*(s*E+w*E+n) + 89000*(n-1)*(s*E+w*E+n)) :
    D+R ≤ 391972*E := by
  have hl := Nat.mul_le_mul_right E hc
  have hx := Nat.mul_le_mul
    (show 10000+89000*(n-1) ≤ 10000+89000*450 by omega) hn
  linarith only [hl,hr,hx,hn,hd,hE]
theorem rebate (a b : ℕ) : a ≤ a-b+b := by omega
theorem budget {q : I → ℕ} {E e H : ℕ} (hs : d.Safe) (hm : d.Match) (hv : d.Valid)
    (hq : ∀ i, q i ≤ 5) (hl : d.lo ≤ cnt q 5) (hh : cnt q 5 ≤ d.hi)
    (hE : 2130706434 ≤ E) (he : e ≤ E) (hH : 4*d₀ ≤ H)
    (hc : cnt q 3+cnt q 5 ≤ 214862+d.μ+(H-4*d₀))
    (ha : cnt q 3+cnt q 5+cnt q 4+cnt q 4 ≤ d₀+3*(H-4*d₀))
    (hb : cnt q 4 ≤ H-4*d₀) :
    let h := d.depth (cnt q 5)
    (d.s*E-e)*layers (d.B-4) (d.w-1) (h-H) + (d.s*E+d.B)*(d.plan q).fullFee <
      d.s*E*layers d.B d.w h + (d.s*E-e-d.B)*(d.plan q).subFee q := by
  obtain ⟨x,δ,hx,hδ,hh₁,hh₂,hh₃,hh₄,hh₅⟩ := trim (cnt_le ..) (cnt_le ..) hc ha hb
  have hh' : 4*d₀+x+δ ≤ H := by omega
  have he' : d.m*target+d.u*cnt q 5 ≤ d.depth (cnt q 5)+d.u*d.μ := by
    unfold depth
    rw [Nat.mul_sub,Nat.add_assoc]
    exact Nat.add_le_add_left (rebate _ _) _
  obtain ⟨hd,h₁,h₂⟩ := hv _ _ _ _ _ _ hl hh (cnt_le ..) hh₁ hh₂ hh₃ hh₄ hh₅ he'
  exact combine hs.2.2.2.1 hE he hs.2.1 (d.sum_bound hs hm hq)
    (d.interior hs hm hq hd hδ hh' h₁) (d.interior hs hm hq hd hδ hh' h₂)
end Plate
end Axis
end Pressure
end Quartz72
end
end

/- QuartzAxisPrice -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
namespace Plate
variable (d : Plate) {A : I → Frame} {P : Panel} {q : I → ℕ}
  {f : K → Polynomial L} {Γ : Finset K} {E : ℕ}
theorem gap {k : ℕ} (hk : k ≤ d.hi) : k ≤ (d.μ+1)*d.dropped := by
  have hh := Nat.div_add_mod (d.hi + d.μ) (d.μ+1)
  have ht : (d.hi+d.μ) % (d.μ+1) < d.μ+1 := Nat.mod_lt (d.hi+d.μ) (Nat.succ_pos d.μ)
  unfold dropped
  omega
theorem discard (hh : Exact A P q) (hi : Irreducible P) (hu : jdeg P ≤ 4)
    (hv : degreeOf 1 P = 1) (he : degreeOf 3 P + 4 ≤ E)
    (hf : Solves f Γ P) (hk : cnt q 5 ≤ d.hi) :
    (bad₄ d.μ A q f Γ).card ≤ d.dropped*E := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos d.μ)
  rw [← Nat.mul_assoc]
  exact (bad₄_price hh hi hu hv he hf).trans (Nat.mul_le_mul_right E (d.gap hk))
theorem simple (hs : d.Safe) {D : ℕ} (hd : D ≤ d.dropped*E) (hE : 2130706434 ≤ E)
    (hg : GridData A f Γ) (hn : P ≠ 0) (hv : degreeOf 1 P = 0)
    (hu : jdeg P ≤ 2) (he : degreeOf 3 P ≤ E) (hf : Solves f Γ P) :
    D + Γ.card ≤ 391972*E := by
  refine rate hE hs.2.2.2.2.2.1 hs.2.2.2.2.2.2.2 hd ?_
  have hn' : 2 ≤ d.jet := by
    have := hs.1
    unfold jet
    omega
  have hw : E ≤ d.s*E + d.w*E :=
    (Nat.le_mul_of_pos_left _ hs.2.2.2.1).trans (Nat.le_add_right ..)
  have hc := hg.values (Subset.refl _) hn hv ((degree0 _).trans hu) he
    (by decide) (by decide) hf
  exact hc.trans (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ hn')
    (Nat.mul_le_mul_left _ (Nat.add_le_add hw hn'))) (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hn' _)) (Nat.add_le_add hw hn')))
theorem retained (hs : d.Safe) (hm : d.Match) (hv' : d.Valid)
    (hq : ∀ i, q i ≤ 5) (hl : d.lo ≤ cnt q 5) (hk : cnt q 5 ≤ d.hi)
    (hE : 2130706434 ≤ E) (he : degreeOf 3 P + 4 ≤ E)
    (hg : GridData A f Γ) (hh : Exact A P q) (hi : Irreducible P)
    (hu : jdeg P = 4) (hv : degreeOf 1 P = 1) (hb : degreeOf 0 (slope P) = 3)
    (hf : Solves f Γ P) (ha : cnt q 3+cnt q 5+cnt q 4+cnt q 4 ≤ d₀+3*(ht P-4*d₀))
    (ht : ∀ z ∈ Γ, lost₄ A (f z) (label z) q ≤ d.μ)
    {D : ℕ} (hd : D ≤ d.dropped*E) :
    D + Γ.card ≤ 391972*E := by
  have hs' : degreeOf 3 (tip P) ≤ E :=
    (degreeOf_pderiv_le ..).trans ((degreeOf_pderiv_le ..).trans ((slope_seed P).trans (by omega)))
  by_cases h₁ : Solves f Γ (crown P)
  · exact d.simple hs hd hE hg (crown_ne hb)
      (Nat.eq_zero_of_le_zero ((degree1 _).trans (crown_fixed hu.le).le))
      ((crown_fixed hu.le).le.trans (by decide)) ((degreeOf_pderiv_le ..).trans hs') h₁
  by_cases h₂ : Solves f Γ (tip P)
  · have hn : tip P ≠ 0 := fun hz => crown_ne hb (by rw [crown,hz,map_zero])
    exact d.simple hs hd hE hg hn (tip_low hv.le)
      ((tip_deg P).trans (by omega)) hs' h₂
  unfold Solves at h₁ h₂
  push Not at h₁ h₂
  obtain ⟨z,hz,h₁⟩ := h₁
  obtain ⟨y,hy,h₂⟩ := h₂
  have hc := tip_cap₅ hh hg.injective (hg.degree y hy) h₂ hv.le (hg.hits y hy) (ht y hy)
  have hl' := crown_cap hh hg.injective (hg.degree z hz) h₁ hu.le hv.le
  have hm' := d.budget hs hm hv' hq hl hk hE (show degreeOf 3 P ≤ E by omega)
    (quartic_ht hu) hc ha hl'
  apply rate hE hs.2.2.2.2.2.1 hs.2.2.2.2.2.2.2 hd
  exact hg.reach hi hu hv hh hf (by omega : degreeOf 3 P ≤ E)
    (p := d.plan q) ⟨hs.1,hs.2.2.1⟩ hs.2.2.2.2.2.1
    (fun z hz => gain_floor (hg.hits z hz) (ht z hz) d.B d.w d.m d.u) hm'
theorem price (hs : d.Safe) (hm : d.Match) (hv' : d.Valid)
    (hq : ∀ i, q i ≤ 5) (hl : d.lo ≤ cnt q 5) (hk : cnt q 5 ≤ d.hi)
    (hE : 2130706434 ≤ E) (he : degreeOf 3 P + 4 ≤ E)
    (hg : GridData A f Γ) (hh : Exact A P q) (hi : Irreducible P)
    (hu : jdeg P = 4) (hv : degreeOf 1 P = 1) (hb : degreeOf 0 (slope P) = 3)
    (hf : Solves f Γ P) (ha : cnt q 3+cnt q 5+cnt q 4+cnt q 4 ≤ d₀+3*(ht P-4*d₀)) :
    Γ.card ≤ 391972*E := by
  let Δ := Γ.filter fun z => ¬d.μ < lost₄ A (f z) (label z) q
  have hΔ : Δ ⊆ Γ := filter_subset ..
  have ht : ∀ z ∈ Δ, lost₄ A (f z) (label z) q ≤ d.μ :=
    fun _ hz => le_of_not_gt (mem_filter.mp hz).2
  have hc := d.retained hs hm hv' hq hl hk hE he (hg.mono hΔ) hh hi hu hv hb
    (fun z hz => hf z (hΔ hz)) ha ht (d.discard hh hi hu.le hv he hf hk)
  have hsize : (bad₄ d.μ A q f Γ).card + Δ.card = Γ.card := card_filter_add_card_filter_not _
  exact hsize ▸ hc
end Plate
end Axis
end Pressure
end Quartz72
end
end

/- QuartzAxisNumOne -/
section
set_option maxHeartbeats 4800000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
def panelOne : Plate := ⟨116,33,86,51,160,0,0,325,3417,224740,3201,203368,91474,152118,84891,2240,2209,138925⟩
theorem panelOne_safe : panelOne.Safe := by unfold Plate.Safe; decide +kernel
theorem panelOne_match : panelOne.Match := by unfold Plate.Match; decide +kernel
theorem panelOne_valid : panelOne.Valid := by
  simp only [Plate.Valid,Plate.Budget,Plate.total,Plate.small,sites,d₀,target,panelOne]
  intro a b k x δ h hlo hhi ha hc hb hr hx hδ hh
  omega
def panelMiddle : Plate := ⟨111,31,82,203,156,0,325,1210,3088,193952,2883,174623,78639,607489,72692,2013,1983,563921⟩
theorem panelMiddle_safe : panelMiddle.Safe := by unfold Plate.Safe; decide +kernel
theorem panelMiddle_match : panelMiddle.Match := by unfold Plate.Match; decide +kernel
theorem panelMiddle_valid : panelMiddle.Valid := by
  simp only [Plate.Valid,Plate.Budget,Plate.total,Plate.small,sites,d₀,target,panelMiddle]
  intro a b k x δ h hlo hhi ha hc hb hr hx hδ hh
  omega
end Axis
end Pressure
end Quartz72
end
end

/- QuartzAxisNumTwo -/
section
set_option maxHeartbeats 4800000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
def panelTwo : Plate := ⟨92,27,67,200,191,0,1210,5239,2226,116508,2052,102807,45387,432447,41298,1402,1376,396297⟩
theorem panelTwo_safe : panelTwo.Safe := by unfold Plate.Safe; decide +kernel
theorem panelTwo_match : panelTwo.Match := by unfold Plate.Match; decide +kernel
theorem panelTwo_valid : panelTwo.Valid := by
  simp only [Plate.Valid,Plate.Budget,Plate.total,Plate.small,sites,d₀,target,panelTwo]
  intro a b k x δ h hlo hhi ha hc hb hr hx hδ hh
  omega
end Axis
end Pressure
end Quartz72
end
end

/- QuartzAxisNumThree -/
section
set_option maxHeartbeats 4800000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
def panelThree : Plate := ⟨117,29,81,196,157,4,5239,16845,3105,203030,2900,183135,72950,584105,67280,1885,1856,542126⟩
theorem panelThree_safe : panelThree.Safe := by unfold Plate.Safe; decide +kernel
theorem panelThree_match : panelThree.Match := by unfold Plate.Match; decide +kernel
theorem panelThree_valid : panelThree.Valid := by
  simp only [Plate.Valid,Plate.Budget,Plate.total,Plate.small,sites,d₀,target,panelThree]
  intro a b k x δ h hlo hhi ha hc hb hr hx hδ hh
  omega
end Axis
end Pressure
end Quartz72
end
end

/- QuartzAxisNumFour -/
section
set_option maxHeartbeats 4800000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
def panelFour : Plate := ⟨147,34,93,168,117,6,16845,41412,4585,374185,4335,344080,111335,711165,103802,2533,2499,666910⟩
theorem panelFour_safe : panelFour.Safe := by unfold Plate.Safe; decide +kernel
theorem panelFour_match : panelFour.Match := by unfold Plate.Match; decide +kernel
theorem panelFour_valid : panelFour.Valid := by
  simp only [Plate.Valid,Plate.Budget,Plate.total,Plate.small,sites,d₀,target,panelFour]
  intro a b k x δ h hlo hhi ha hc hb hr hx hδ hh
  omega
end Axis
end Pressure
end Quartz72
end
end

/- QuartzAxisNumFive -/
section
set_option maxHeartbeats 4800000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
def panelFive : Plate := ⟨75,19,44,54,240,6,41412,262144,1330,55860,1197,47595,13910,60570,12084,627,608,52877⟩
theorem panelFive_safe : panelFive.Safe := by unfold Plate.Safe; decide +kernel
theorem panelFive_match : panelFive.Match := by unfold Plate.Match; decide +kernel
theorem panelFive_valid : panelFive.Valid := by
  simp only [Plate.Valid,Plate.Budget,Plate.total,Plate.small,sites,d₀,target,panelFive]
  intro a b k x δ h hlo hhi ha hc hb hr hx hδ hh
  omega
end Axis
end Pressure
end Quartz72
end
end


/- QuartzAxisFinish -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
theorem choose {k : ℕ} (hk : k ≤ sites) :
    ∃ d : Plate, d.Safe ∧ d.Match ∧ d.Valid ∧ d.lo ≤ k ∧ k ≤ d.hi := by
  by_cases hp : k ≤ 325
  · exact ⟨panelOne,panelOne_safe,panelOne_match,panelOne_valid,
    (show 0 ≤ k by omega),hp⟩
  by_cases h0 : k ≤ 1210
  · exact ⟨panelMiddle,panelMiddle_safe,panelMiddle_match,panelMiddle_valid,
    (show 325 ≤ k by omega),h0⟩
  by_cases h1 : k ≤ 5239
  · exact ⟨panelTwo,panelTwo_safe,panelTwo_match,panelTwo_valid,
    (show 1210 ≤ k by omega),h1⟩
  by_cases h2 : k ≤ 16845
  · exact ⟨panelThree,panelThree_safe,panelThree_match,panelThree_valid,
    (show 5239 ≤ k by omega),h2⟩
  by_cases h3 : k ≤ 41412
  · exact ⟨panelFour,panelFour_safe,panelFour_match,panelFour_valid,
    (show 16845 ≤ k by omega),h3⟩
  exact ⟨panelFive,panelFive_safe,panelFive_match,panelFive_valid,
    (show 41412 ≤ k by omega),hk⟩
end Axis
variable {A : I → Frame} {P : Panel} {q : I → ℕ} {f : K → Polynomial L}
  {Γ : Finset K} {E : ℕ}
theorem GridData.ordered (hg : GridData A f Γ) (hi : Irreducible P)
    (hu : jdeg P = 4) (hv : degreeOf 1 P = 1) (hb : degreeOf 0 (slope P) = 3)
    (he : degreeOf 3 P + 4 ≤ E) (hE : 2130706434 ≤ E)
    (hf : Solves f Γ P) (hq : ∀ i, q i ≤ 5) (hh : Exact A P q)
    (ha : cnt q 3+cnt q 5+cnt q 4+cnt q 4 ≤ d₀+3*(ht P-4*d₀)) :
    Γ.card ≤ 391972*E := by
  obtain ⟨d,hs,hm,hy,hl,hk⟩ := Axis.choose (cnt_le q 5)
  exact d.price hs hm hy hq hl hk hE he hg hh hi hu hv hb hf ha
theorem GridData.nonaffine (hg : GridData A f Γ) (hi : Irreducible P)
    (hu : jdeg P = 4) (hv : degreeOf 1 P = 1) (hb : degreeOf 0 (slope P) = 3)
    (he : degreeOf 3 P + 4 ≤ E) (hE : 2130706434 ≤ E)
    (hf : Solves f Γ P) {a b c : L} (hn : triangle P a b c ≠ 0) :
    Γ.card ≤ 391972*E := by
  obtain ⟨q,hq,hh⟩ := exists_profile₄ A hi hu.le hv
  exact hg.ordered hi hu hv hb he hE hf hq hh (triangle_bound hh hg.injective hu.le hv.le hn)
end Pressure
end Quartz72
end
end

/- QuartzAxisSeven -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
namespace Seven
abbrev Spot (e : ℕ) := Fin 7 × Fin (e+1)
variable {e : ℕ}
section Algebra
variable {R : Type} [CommRing R]
def jets (u v : R) : Fin 7 → R := ![1,u,u^2,v,u*v,u^3,u^4]
def entry (e : ℕ) (u v z : R) (i : Spot e) := z^(i.2 : ℕ) * jets u v i.1
def coef (P : Spot e → R) (z : R) (i : Fin 7) := ∑ k : Fin (e+1), P (i,k) * z^(k:ℕ)
def value7 (P : Spot e → R) (u v z : R) :=
  coef P z 0 + coef P z 1 * u + coef P z 2 * u^2 + coef P z 3 * v + coef P z 4 * (u*v) + coef P z 5 * u^3 + coef P z 6 * u^4
theorem entry_eq (P : Spot e → R) (u v z : R) :
    ∑ i, P i * entry e u v z i = value7 P u v z := by
  rw [Fintype.sum_prod_type]
  have h (i : Fin 7) :
      (∑ k, P (i,k) * entry e u v z (i,k)) = coef P z i * jets u v i := by
    simp only [entry,coef,sum_mul,mul_assoc]
  simp_rw [h]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_six]
  change coef P z 0 * 1 + _ + _ + _ + _ + _ + _ = _
  rw [mul_one]
  rfl
theorem entry_map {S : Type} [CommRing S] (j : R →+* S) (u v z : R) (i : Spot e) :
    j (entry e u v z i) = entry e (j u) (j v) (j z) i := by
  have h (a : Fin 7) : j (jets u v a) = jets (j u) (j v) a := by
    fin_cases a <;> simp [jets]
  rw [entry,entry,map_mul,map_pow,h]
def center (P : Spot e → R) (y : R) (i : Spot e) :=
  ![P (0,i.2) + P (1,i.2)*y + P (2,i.2)*y^2 + P (5,i.2)*y^3 + P (6,i.2)*y^4,
    P (1,i.2) + 2*P (2,i.2)*y + 3*P (5,i.2)*y^2 + 4*P (6,i.2)*y^3, P (2,i.2) + 3*P (5,i.2)*y + 6*P (6,i.2)*y^2,
    P (3,i.2) + P (4,i.2)*y,P (4,i.2),P (5,i.2)+4*P (6,i.2)*y,P (6,i.2)] i.1
theorem center_ne {P : Spot e → R} (hn : P ≠ 0) (y : R) : center P y ≠ 0 := by
  intro hz
  apply hn
  funext i
  obtain ⟨a,k⟩ := i
  have h₆ : P (6,k) = 0 := congrFun hz (6,k)
  have h₅ : P (5,k) + 4*P (6,k)*y = 0 := congrFun hz (5,k)
  simp only [h₆,mul_zero,zero_mul,add_zero] at h₅
  have h₂ : P (2,k) + 3*P (5,k)*y + 6*P (6,k)*y^2 = 0 := congrFun hz (2,k)
  simp only [h₅,h₆,mul_zero,zero_mul,add_zero] at h₂
  have h₄ : P (4,k) = 0 := congrFun hz (4,k)
  have h₁ : P (1,k) + 2*P (2,k)*y + 3*P (5,k)*y^2 + 4*P (6,k)*y^3 = 0 := congrFun hz (1,k)
  have h₃ : P (3,k) + P (4,k)*y = 0 := congrFun hz (3,k)
  simp only [h₂,h₄,h₅,h₆,mul_zero,zero_mul,add_zero] at h₁ h₃
  have h₀ : P (0,k) + P (1,k)*y + P (2,k)*y^2 + P (5,k)*y^3 + P (6,k)*y^4 = 0 := congrFun hz (0,k)
  simp only [h₁,h₂,h₅,h₆,zero_mul,add_zero] at h₀
  fin_cases a
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄
  · exact h₅
  · exact h₆
theorem center_eq (P : Spot e → R) (y u v z : R) :
    value7 (center P y) (u-y) v z = value7 P u v z := by
  have h₀ : coef (center P y) z 0 = coef P z 0 + coef P z 1*y + coef P z 2*y^2 + coef P z 5*y^3 + coef P z 6*y^4 := by
    simp only [coef,sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    change (P (0,i) + P (1,i)*y + P (2,i)*y^2 + P (5,i)*y^3 + P (6,i)*y^4) * z^(i:ℕ) = _
    ring
  have h₁ : coef (center P y) z 1 = coef P z 1 + 2*coef P z 2*y + 3*coef P z 5*y^2 + 4*coef P z 6*y^3 := by
    simp only [coef,mul_sum,sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    change (P (1,i) + 2*P (2,i)*y + 3*P (5,i)*y^2 + 4*P (6,i)*y^3) * z^(i:ℕ) = _
    ring
  have h₃ : coef (center P y) z 3 = coef P z 3 + coef P z 4*y := by
    simp only [coef,sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    change (P (3,i) + P (4,i)*y) * z^(i:ℕ) = _
    ring
  have h₂ : coef (center P y) z 2 = coef P z 2 + 3*coef P z 5*y + 6*coef P z 6*y^2 := by
    simp only [coef,mul_sum,sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    change (P (2,i) + 3*P (5,i)*y + 6*P (6,i)*y^2) * z^(i:ℕ) = _
    ring
  have h₅ : coef (center P y) z 5 = coef P z 5 + 4*coef P z 6*y := by
    simp only [coef,mul_sum,sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    change (P (5,i) + 4*P (6,i)*y) * z^(i:ℕ) = _
    ring
  have h₆ : coef (center P y) z 6 = coef P z 6 := rfl
  have h₄ : coef (center P y) z 4 = coef P z 4 := rfl
  rw [value7,value7,h₀,h₁,h₂,h₃,h₄,h₅,h₆]
  ring
end Algebra
theorem produce_primitive {κ : Type} (x y : L)
    (f : κ → Polynomial L) (a : κ → L) (P : Spot e → XField)
    (hn : P ≠ 0) (h : ∀ z, value7 P
      (algebraMap (Polynomial L) XField (f z))
      (algebraMap (Polynomial L) XField (f z).derivative) (RatFunc.C (a z)) = 0) :
    ∃ Q : Spot e → Polynomial L, (∃ i, (Q i).eval x ≠ 0) ∧
    ∀ z, value7 Q (f z - Polynomial.C y) (f z).derivative (Polynomial.C (a z)) = 0 := by
  let M (z : κ) := entry e (f z - Polynomial.C y) (f z).derivative (Polynomial.C (a z))
  let P' := center P (RatFunc.C y)
  have hv (z : κ) : ∑ j, P' j * algebraMap (Polynomial L) XField (M z j) = 0 := by
    simp only [M,P',entry_map,map_sub,RatFunc.algebraMap_C]
    rw [entry_eq,center_eq]
    exact h z
  obtain ⟨Q,hQ,hw⟩ := normalize M x P' (center_ne hn _) hv
  refine ⟨Q,hQ,fun z => ?_⟩
  rw [← entry_eq]
  exact hw z
end Seven
end Sheet
end Quartz72
end
end

/- QuartzCastSeven -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
namespace Seven
def jetsPair : Fin 7 → ℕ × ℕ := ![(0,0),(1,0),(2,0),(0,1),(1,1),(3,0),(4,0)]
def jetsSmall : Finset (ℕ × ℕ) := {(0,0),(1,0),(2,0),(0,1),(1,1),(3,0),(4,0)}
variable {e : ℕ} {H : Law}
theorem jetsSmall_index (hx : jetDegree H ≤ 4) (hl : degreeOf 0 (pderiv 1 H) ≤ 1) (hv : degreeOf 1 H ≤ 1) :
    ∀ d ∈ H.support, jetIndex d ∈ jetsSmall := by
  intro d hd
  have h₀ := (jet_index hd).trans hx
  have h₁ := (le_degreeOf_of_mem_support 1 hd).trans hv
  have ht : d 1 = 1 → d 0 ≤ 1 := by
    intro he
    let m := d - Finsupp.single 1 1
    have hh : m + Finsupp.single 1 1 = d := by
      ext j
      by_cases hj : j = 1
      · subst j
        simp [m,he]
      · simp [m,hj]
    have hₘ : m ∈ (pderiv 1 H).support := by
      rw [MvPolynomial.mem_support_iff,coeff_pderiv,hh]
      simpa [m,he] using MvPolynomial.mem_support_iff.mp hd
    have hk := (le_degreeOf_of_mem_support 0 hₘ).trans hl
    simpa [m] using hk
  simp only [jetsSmall,jetIndex,mem_insert,mem_singleton,Prod.mk.injEq]
  omega
theorem jetsSmall_exists (d : ℕ × ℕ) (hd : d ∈ jetsSmall) : ∃ i : Fin 7, jetsPair i = d := by
  simp only [jetsSmall,mem_insert,mem_singleton] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩
  · exact ⟨4,rfl⟩
  · exact ⟨5,rfl⟩
  · exact ⟨6,rfl⟩
def entries (e : ℕ) (H : Law) (j : Spot e) :=
  (slice H (jetsPair j.1).1 (jetsPair j.1).2).coeff j.2
theorem entries_ne (hn : H ≠ 0) (hm : degreeOf 2 H < p) (he : seedDegree H ≤ e)
    (hx : jetDegree H ≤ 4) (hl : degreeOf 0 (pderiv 1 H) ≤ 1) (hv : degreeOf 1 H ≤ 1) : entries e H ≠ 0 := by
  intro hz
  obtain ⟨d,hd⟩ := support_nonempty.mpr hn
  obtain ⟨i,hi⟩ := jetsSmall_exists _ (jetsSmall_index hx hl hv d hd)
  have hh := slice_ne hm hd
  let P := slice H (d 0) (d 1)
  have ht : P.natDegree < e+1 := Nat.lt_succ_of_le ((slice_degree ..).trans he)
  apply Polynomial.leadingCoeff_ne_zero.mpr hh
  have hv' : entries e H (i,⟨P.natDegree,ht⟩) = 0 := congrFun hz _
  simp only [entries,hi,jetIndex] at hv'
  exact hv'
theorem entries_coef (he : seedDegree H ≤ e) (i : Fin 7) (z : K) :
    coef (entries e H) (seed z) i = atom H (jetsPair i).1 (jetsPair i).2 z := by
  rw [atom,Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le ((slice_degree ..).trans he)),
    ← Fin.sum_univ_eq_sum_range]
  rfl
theorem entries_eval (he : seedDegree H ≤ e) (hx : jetDegree H ≤ 4) (hl : degreeOf 0 (pderiv 1 H) ≤ 1) (hv : degreeOf 1 H ≤ 1)
    (u v : XField) (z : K) : value7 (entries e H) u v (seed z) =
    eval ![u,v,seed z,seed (σ z)] H := by
  rw [value7,eval_slices _ (jetsSmall_index hx hl hv)]
  simp only [entries_coef he,jetsSmall,sum_insert (by decide : (0,0) ∉
    ({(1,0),(2,0),(0,1),(1,1),(3,0),(4,0)} : Finset (ℕ × ℕ))),
    sum_insert (by decide : (1,0) ∉ ({(2,0),(0,1),(1,1),(3,0),(4,0)} : Finset (ℕ × ℕ))),
    sum_insert (by decide : (2,0) ∉ ({(0,1),(1,1),(3,0),(4,0)} : Finset (ℕ × ℕ))),
    sum_insert (by decide : (0,1) ∉ ({(1,1),(3,0),(4,0)} : Finset (ℕ × ℕ))),
    sum_insert (by decide : (1,1) ∉ ({(3,0),(4,0)} : Finset (ℕ × ℕ))),
    sum_insert (by decide : (3,0) ∉ ({(4,0)} : Finset (ℕ × ℕ))),sum_singleton]
  change atom H 0 0 z + atom H 1 0 z * u + atom H 2 0 z * u^2 +
    atom H 0 1 z * v + atom H 1 1 z * (u*v) + atom H 3 0 z * u^3 + atom H 4 0 z * u^4 = _
  unfold atom
  ring
theorem entries_apply (he : seedDegree H ≤ e) (hx : jetDegree H ≤ 4) (hl : degreeOf 0 (pderiv 1 H) ≤ 1) (hv : degreeOf 1 H ≤ 1)
    {g : Decoders} {z : K} (hz : eval (point g z) H = 0) :
    value7 (entries e H) (algebraMap (Polynomial L) XField (liftPoly (g z)))
      (algebraMap (Polynomial L) XField (liftPoly (g z)).derivative)
      (RatFunc.C (algebraMap K L z)) = 0 := by
  change value7 (entries e H) _ _ (seed z) = 0
  have hh : (liftPoly (g z)).derivative = liftPoly (g z).derivative := Polynomial.derivative_map ..
  rw [entries_eval he hx hl hv,hh]
  exact hz
end Seven
end Sheet
end Quartz72
end
end

/- QuartzRelay -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
variable {B C D h m v e : ℕ}
structure Relay (e : ℕ) where
  base : Station 2 3 e
  pair : Wall
  nz : pair.coeff 0 ≠ 0
  band : Band 0 5 (2*e) pair
namespace Relay
variable (A : Relay e)
def covers (f : Polynomial L) (z : L) : Prop :=
  A.base.covers f z ∧ (A.base.slope = false → f.eval A.base.x ≠ A.base.y →
    Polynomial.X^2 ∣ pour (Polynomial.taylor A.base.x f) z A.pair)
def charge (m v j : ℕ) := if A.base.slope then 2*(m-j)
  else m+v-j + 3*((v-j)%2) + 5*((v-j)/2)
def block (m v j : ℕ) : Wall :=
  if A.base.slope then Polynomial.C (A.base.G ^ (m-j))
  else Polynomial.C (offset A.base.y) ^ (m+v-j) *
    Polynomial.C A.base.G ^ ((v-j)%2) * A.pair ^ ((v-j)/2)
theorem block_ne (m v j : ℕ) : (A.block m v j).coeff 0 ≠ 0 := by
  unfold block
  split
  · rw [Polynomial.coeff_C_zero]; exact pow_ne_zero _ A.base.nz
  · simp only [Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_mul,
      Polynomial.eval_pow,Polynomial.eval_C]
    have hb : A.pair.eval 0 ≠ 0 := by rw [← Polynomial.coeff_zero_eq_eval_zero]; exact A.nz
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (offset_ne A.base.y))
      (pow_ne_zero _ A.base.nz)) (pow_ne_zero _ hb)
theorem block_band (m v j : ℕ) :
    Band 0 (A.charge m v j) (A.base.power m v j * e) (A.block m v j) := by
  have hd := A.base.dx
  unfold charge block Station.power
  split
  · rename_i ht
    rw [ite_eq_left ht] at hd
    exact Band.C ((degreeOf_pow_le ..).trans
      ((Nat.mul_le_mul_left _ hd).trans_eq (Nat.mul_comm _ _)))
      ((degreeOf_pow_le ..).trans (Nat.mul_le_mul_left _ A.base.dz))
  · rename_i ht
    rw [ite_eq_right ht] at hd
    have hb := (((Band.C (s := 0) (offset_deg₀ A.base.y) (offset_deg₁ A.base.y)).pow
      (m+v-j)).mul ((Band.C hd A.base.dz).pow ((v-j)%2))).mul (A.band.pow ((v-j)/2))
    refine hb.mono (by omega) ?_
    have he := Nat.mod_add_div (v-j) 2
    rw [zero_mul,zero_add, Nat.mul_comm 2 e, Nat.mul_assoc, ← Nat.left_distrib, he, Nat.mul_comm]
def clause (B C D h m v j : ℕ) : Clause (Series B C D h) where
  width := A.base.width B j
  height := C+1
  cols := A.base.width B j - A.charge m v j
  rows := C+1 - A.base.power m v j*e
  factor := (A.block m v j).coeff 0
  ne := A.block_ne m v j
  horizontal := by have := (A.block_band m v j 0).1; omega
  vertical := by have := (A.block_band m v j 0).2; omega
  lhs := row A.base.x A.base.base j
  shape := (A.base.clause B C D h m v j).shape
def bill (B C D h m v : ℕ) :=
  ∑ j : Fin (A.base.orders m v), (A.clause B C D h m v j).cost
end Relay
end Sheet
end Quartz72
end
end

/- QuartzTranslated -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
variable {B C D h m v e : ℕ}
namespace Seven
variable {b : ℕ}
def translated (P : Mat b e) (y : L) : Row :=
  ∑ ij : Fin (b+1) × Fin (e+1),
    MvPolynomial.C (P ij.1 ij.2) * offset y ^ (ij.1:ℕ) * MvPolynomial.X 1 ^ (ij.2:ℕ)
theorem translated_degree (P : Mat b e) (y : L) :
    degreeOf 0 (translated P y) ≤ b ∧ degreeOf 1 (translated P y) ≤ e := by
  have ht (j : Fin 2) (i : Fin (b+1)) (k : Fin (e+1)) :
      degreeOf j (MvPolynomial.C (P i k) * offset y ^ (i:ℕ) * MvPolynomial.X 1 ^ (k:ℕ)) ≤
        (i:ℕ)*degreeOf j (offset y) + (k:ℕ)*degreeOf j (MvPolynomial.X 1 : Row) := by
    refine (degreeOf_mul_le ..).trans (Nat.add_le_add ?_ (degreeOf_pow_le ..))
    refine (degreeOf_mul_le ..).trans ?_
    rw [degreeOf_C,zero_add]
    exact degreeOf_pow_le ..
  constructor
  · refine (degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr ?_)
    rintro ⟨i,k⟩ _
    refine (ht 0 i k).trans ?_
    rw [degreeOf_X_of_ne (by decide),mul_zero,add_zero]
    exact (Nat.mul_le_mul_left _ (offset_deg₀ y)).trans
      (by rw [mul_one]; exact Nat.le_of_lt_succ i.isLt)
  · refine (degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr ?_)
    rintro ⟨i,k⟩ _
    refine (ht 1 i k).trans ?_
    rw [Nat.eq_zero_of_le_zero (offset_deg₁ y),mul_zero,zero_add,degreeOf_X_self,mul_one]
    exact Nat.le_of_lt_succ k.isLt
theorem translated_ne {P : Mat b e} (hp : P ≠ 0) (y : L) : translated P y ≠ 0 := by
  let T : Row →ₐ[L] Row := bind₁ ![MvPolynomial.X 0 + MvPolynomial.C y, MvPolynomial.X 1]
  have he : T (translated P y) = poly P := by
    have ho : T (offset y) = MvPolynomial.X 0 := by
      simp [T,offset]
    have hx : T (MvPolynomial.X 1) = MvPolynomial.X 1 := by simp [T]
    have hc (a : L) : T (MvPolynomial.C a) = MvPolynomial.C a := bind₁_C_right ..
    rw [translated,poly,map_sum]
    refine sum_congr rfl fun ij _ => ?_
    rw [map_mul,map_mul,hc,map_pow,ho,map_pow,hx,C_mul_X_pow_eq_monomial,
      X_pow_eq_monomial,monomial_mul_monomial,mul_one]
    have eq : Finsupp.single (0 : Fin 2) (ij.1:ℕ) + Finsupp.single 1 (ij.2:ℕ) =
        powers ((ij.1:ℕ),(ij.2:ℕ)) := by
      ext i
      fin_cases i <;> simp
    rw [eq]
  intro hz
  rw [hz,map_zero] at he
  exact poly_ne hp he.symm
theorem translated_fall (P : Mat b e) (y z : L) (u : Polynomial L) :
    fall u z (translated P y) = ∑ i : Fin (b+1),
      Polynomial.C (atZ (P i) z) * (u - Polynomial.C y)^(i:ℕ) := by
  have ho : fall u z (offset y) = u - Polynomial.C y := by
    rw [offset,map_sub,fall,eval₂Hom_X',eval₂Hom_C]
    rfl
  have hx : fall u z (MvPolynomial.X 1) = Polynomial.C z := by
    rw [fall,eval₂Hom_X']
    rfl
  have hc (a : L) : fall u z (MvPolynomial.C a) = Polynomial.C a := eval₂Hom_C ..
  rw [translated,map_sum,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [atZ,map_sum,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [map_mul,map_mul,hc,map_pow,ho,map_pow,hx,map_mul,map_pow,mul_right_comm]
theorem translated_eval (P : Mat b e) (y z u : L) :
    eval ![u,z] (translated P y) = form P (u-y) z := by
  rw [translated,map_sum,Fintype.sum_prod_type,form]
  refine sum_congr rfl fun i _ => ?_
  rw [atZ,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  simp only [map_mul,map_pow,offset,map_sub,eval_X,eval_C]
  exact mul_right_comm _ _ _
end Seven
end Sheet
end Quartz72
end
end

/- QuartzLocalSeven -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
namespace Seven
variable {e : ℕ}
def sp (Q : Spot e → Polynomial L) (x : L) (i : Fin 7) : Vec e :=
  fun k => (Q (i,k)).eval x
def spD (Q : Spot e → Polynomial L) (x : L) (i : Fin 7) : Vec e :=
  fun k => (Q (i,k)).derivative.eval x
theorem coef_sp (Q : Spot e → Polynomial L) (x z : L) (i : Fin 7) :
    (coef Q (Polynomial.C z) i).eval x = atZ (sp Q x i) z := by
  rw [coef,Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C,atZ,sp]
theorem coef_spD (Q : Spot e → Polynomial L) (x z : L) (i : Fin 7) :
    (coef Q (Polynomial.C z) i).derivative.eval x = atZ (spD Q x i) z := by
  rw [coef,Polynomial.derivative_sum,Polynomial.eval_finsetSum]
  refine sum_congr rfl fun j _ => ?_
  rw [← map_pow,Polynomial.derivative_mul,Polynomial.derivative_C,mul_zero,add_zero,
    Polynomial.eval_mul,Polynomial.eval_C]
  rfl
variable {Q : Spot e → Polynomial L} {f : Polynomial L} {x y z : L}
theorem hit₀ (hh : f.eval x = y)
    (he : value7 Q (f - Polynomial.C y) f.derivative (Polynomial.C z) = 0) :
    form (b := 2) ![sp Q x 0,sp Q x 3,0] (f.derivative.eval x) z = 0 := by
  have ha : (value7 Q (f - Polynomial.C y) f.derivative (Polynomial.C z)).eval x = 0 := by
    rw [he,Polynomial.eval_zero]
  rw [form2,atZ_zero,zero_mul,add_zero]
  simpa only [value7,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_pow,
    Polynomial.eval_C,hh,sub_self,mul_zero,zero_mul,add_zero,zero_pow (by decide : 2 ≠ 0),zero_pow (by decide : 3 ≠ 0),zero_pow (by decide : 4 ≠ 0),
    coef_sp] using ha
theorem hit₁ (hh : f.eval x = y) (hd : sp Q x 3 = 0)
    (he : value7 Q (f - Polynomial.C y) f.derivative (Polynomial.C z) = 0) :
    form (b := 2) ![spD Q x 0,sp Q x 1 + spD Q x 3,sp Q x 4] (f.derivative.eval x) z = 0 := by
  have ha : (value7 Q (f - Polynomial.C y) f.derivative (Polynomial.C z)).derivative.eval x = 0 := by
    rw [he,map_zero,Polynomial.eval_zero]
  rw [form2,atZ_add]
  simp only [value7,show ∀ a : Polynomial L, a^4 = a^3 * a from fun a => pow_succ a 3,
    show ∀ a : Polynomial L, a^3 = a^2 * a from fun a => pow_succ a 2,pow_two,map_add,Polynomial.derivative_mul,map_sub,Polynomial.derivative_C,
    Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_C,
    hh,sub_self,sub_zero,mul_zero,zero_mul,add_zero,zero_add,coef_spD,coef_sp,hd,atZ_zero] at ha
  linear_combination ha
def core (Q : Spot e → Polynomial L) (x z u : L) : L :=
  atZ (sp Q x 1) z + atZ (sp Q x 2) z*u + atZ (sp Q x 5) z*u^2 + atZ (sp Q x 6) z*u^3
def tangentCore (Q : Spot e → Polynomial L) (x z u : L) : L :=
  atZ (sp Q x 2) z + 2*atZ (sp Q x 5) z*u + 3*atZ (sp Q x 6) z*u^2
def drift (Q : Spot e → Polynomial L) (x z u : L) : L :=
  atZ (spD Q x 1) z + atZ (spD Q x 2) z*u + atZ (spD Q x 5) z*u^2 + atZ (spD Q x 6) z*u^3
def incl (Q : Spot e → Polynomial L) (x z u : L) : L :=
  atZ (spD Q x 3) z + atZ (spD Q x 4) z*u
theorem miss₀ (hh : f.eval x ≠ y) (ha : sp Q x 0 = 0) (hd : sp Q x 3 = 0)
    (hr : sp Q x 4 = 0)
    (he : value7 Q (f - Polynomial.C y) f.derivative (Polynomial.C z) = 0) :
    core Q x z (f.eval x-y) = 0 := by
  have hv : (value7 Q (f - Polynomial.C y) f.derivative (Polynomial.C z)).eval x = 0 := by
    rw [he,Polynomial.eval_zero]
  simp only [value7,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_pow,
    Polynomial.eval_C,coef_sp,ha,hd,hr,atZ_zero,zero_mul,zero_add,add_zero] at hv
  apply mul_left_cancel₀ (sub_ne_zero.mpr hh)
  rw [mul_zero]
  unfold core
  linear_combination hv
theorem miss₁ (hh : f.eval x ≠ y) (ha : sp Q x 0 = 0) (hd : sp Q x 3 = 0)
    (hr : sp Q x 4 = 0) (ha' : spD Q x 0 = 0)
    (he : value7 Q (f - Polynomial.C y) f.derivative (Polynomial.C z) = 0) :
    (incl Q x z (f.eval x-y) + (f.eval x-y) * tangentCore Q x z (f.eval x-y)) *
      f.derivative.eval x + (f.eval x-y)*drift Q x z (f.eval x-y) = 0 := by
  have h₀ := miss₀ hh ha hd hr he
  have h₁ : (value7 Q (f - Polynomial.C y) f.derivative (Polynomial.C z)).derivative.eval x = 0 := by
    rw [he,map_zero,Polynomial.eval_zero]
  simp only [value7,show ∀ a : Polynomial L, a^4 = a^3 * a from fun a => pow_succ a 3,
    show ∀ a : Polynomial L, a^3 = a^2 * a from fun a => pow_succ a 2,pow_two,map_add,
    Polynomial.derivative_mul,map_sub,Polynomial.derivative_C,Polynomial.eval_add,
    Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_C,sub_zero,mul_zero,
    zero_mul,add_zero,zero_add,coef_spD,coef_sp,ha',hd,hr,atZ_zero] at h₁
  unfold core at h₀
  unfold incl tangentCore drift
  linear_combination h₁ - f.derivative.eval x * h₀
end Seven
end Sheet
end Quartz72
end
end

/- QuartzDim -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
variable {B C D h m v e : ℕ}
namespace Seven
variable (Q : Spot e → Polynomial L) (x y z : L)
def residual : Mat 3 e := ![sp Q x 1,sp Q x 2,sp Q x 5,sp Q x 6]
def reduced : Mat 2 e := ![sp Q x 2,sp Q x 5,sp Q x 6]
def trim : Mat 2 e :=
  ![0 - (3:L) • sp Q x 1,0 - (2:L) • sp Q x 2,0 - sp Q x 5]
def direction : Mat 2 e :=
  ![spD Q x 3 - (3:L) • sp Q x 1,spD Q x 4 - (2:L) • sp Q x 2,0 - sp Q x 5]
def increment : Mat 3 e := ![spD Q x 1,spD Q x 2,spD Q x 5,spD Q x 6]
theorem form3 (a b c d : Vec e) (u : L) :
    form (b := 3) ![a,b,c,d] u z = atZ a z + atZ b z*u + atZ c z*u^2 + atZ d z*u^3 := by
  rw [form,Fin.sum_univ_four]
  change atZ a z * u^0 + atZ b z*u^1 + atZ c z*u^2 + atZ d z*u^3 = _
  rw [pow_zero,mul_one,pow_one]
theorem residual_form (u : L) : form (residual Q x) u z = core Q x z u :=
  form3 z _ _ _ _ _
theorem increment_form (u : L) : form (increment Q x) u z = drift Q x z u :=
  form3 z _ _ _ _ _
theorem direction_form (u : L) :
    form (direction Q x) u z = incl Q x z u + u*tangentCore Q x z u - 3*core Q x z u := by
  rw [direction,form2,atZ_sub,atZ_sub,atZ_sub,atZ_zero,atZ_smul,atZ_smul]
  unfold incl tangentCore core
  ring
theorem trim_form (u : L) :
    form (trim Q x) u z = u*tangentCore Q x z u - 3*core Q x z u := by
  rw [trim,form2,atZ_sub,atZ_sub,atZ_sub,atZ_zero,atZ_smul,atZ_smul]
  unfold tangentCore core
  ring
theorem direction_ne (hne : sp Q x 1 ≠ 0) (he : sp Q x 1 + spD Q x 3 = 0) :
    direction Q x ≠ 0 := by
  have hc : (4 : L) ≠ 0 := by
    change ((4 : ℕ) : L) ≠ 0
    rw [Ne,CharP.cast_eq_zero_iff L K1.p]
    decide
  intro hz
  have hh : spD Q x 3 - (3:L) • sp Q x 1 = 0 := congrFun hz 0
  apply hne
  funext i
  have h₀ : sp Q x 1 i + spD Q x 3 i = 0 := congrFun he i
  have h₁ : spD Q x 3 i - 3 * sp Q x 1 i = 0 := congrFun hh i
  exact (mul_eq_zero.mp (show (4:L) * sp Q x 1 i = 0 by linear_combination h₀ - h₁)).resolve_left hc
theorem derivative_form (u : Polynomial L) :
    (fall u z (translated (residual Q x) y)).derivative.eval 0 =
      u.derivative.eval 0 * tangentCore Q x z (u.eval 0-y) := by
  rw [translated_fall,Fin.sum_univ_four]
  change (Polynomial.C (atZ (sp Q x 1) z) * (u - Polynomial.C y)^0 +
    Polynomial.C (atZ (sp Q x 2) z) * (u - Polynomial.C y)^1 +
    Polynomial.C (atZ (sp Q x 5) z) * (u - Polynomial.C y)^2 +
    Polynomial.C (atZ (sp Q x 6) z) * (u - Polynomial.C y)^3).derivative.eval 0 = _
  simp only [pow_zero,pow_one,pow_succ _ 2,pow_two,mul_one,map_add,Polynomial.derivative_mul,
    map_sub,Polynomial.derivative_C,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_sub,
    Polynomial.eval_C,sub_zero,mul_zero,zero_mul,add_zero,zero_add]
  unfold tangentCore
  ring
end Seven
end Sheet
end Quartz72
end
end

/- QuartzRemainder -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
variable {B C D h m v e : ℕ}
namespace Seven
variable (Q : Spot e → Polynomial L) (x y z : L)
def second : Wall :=
  Polynomial.C (translated (direction Q x) y * translated (residual Q x) y)
  + Polynomial.X * Polynomial.C (translated (increment Q x) y * translated (trim Q x) y)
theorem second_band : Band 0 5 (2*e) (second Q x y) := by
  have h₁ := translated_degree (direction Q x) y
  have h₂ := translated_degree (residual Q x) y
  have h₃ := translated_degree (increment Q x) y
  have h₄ := translated_degree (trim Q x) y
  have hx : Band 0 0 0 Polynomial.X := by
    intro j
    rw [Polynomial.coeff_X]
    split <;> simp
  have hh (R S : Row) (a b : ℕ) (hr : degreeOf 0 R ≤ a ∧ degreeOf 1 R ≤ e)
      (hs : degreeOf 0 S ≤ b ∧ degreeOf 1 S ≤ e) (hab : a+b = 5) :
      Band 0 5 (2*e) (Polynomial.C (R*S)) :=
    Band.C ((degreeOf_mul_le ..).trans ((Nat.add_le_add hr.1 hs.1).trans_eq hab))
      ((degreeOf_mul_le ..).trans ((Nat.add_le_add hr.2 hs.2).trans_eq (two_mul e).symm))
  exact (hh _ _ _ _ h₁ h₂ rfl).add ((hx.mul (hh _ _ _ _ h₃ h₄ rfl)).mono
    (by omega) (by omega))
theorem second_ne (hne : sp Q x 1 ≠ 0) (he : sp Q x 1 + spD Q x 3 = 0) :
    (second Q x y).coeff 0 ≠ 0 := by
  have hr : residual Q x ≠ 0 := fun hz => hne (congrFun hz 0)
  rw [second,Polynomial.coeff_add,Polynomial.coeff_C_zero,Polynomial.coeff_X_mul_zero,add_zero]
  exact mul_ne_zero (translated_ne (direction_ne Q x hne he) y) (translated_ne hr y)
theorem double_root {p : Polynomial L} (h₀ : p.eval 0 = 0)
    (h₁ : p.derivative.eval 0 = 0) : Polynomial.X^2 ∣ p := by
  rw [Polynomial.X_pow_dvd_iff]
  intro j hj
  interval_cases j
  · exact (Polynomial.coeff_zero_eq_eval_zero _).trans h₀
  · simpa using (Polynomial.taylor_coeff_one 0 p).trans h₁
theorem second_equations (u : Polynomial L)
    (hc : core Q x z (u.eval 0-y) = 0)
    (hd : (incl Q x z (u.eval 0-y) + (u.eval 0-y) * tangentCore Q x z (u.eval 0-y)) *
      u.derivative.eval 0 + (u.eval 0-y)*drift Q x z (u.eval 0-y) = 0) :
    Polynomial.X^2 ∣ pour u z (second Q x y) := by
  rw [second,map_add,map_mul (pour u z),pour_X,pour_C,pour_C,map_mul (fall u z),map_mul (fall u z)]
  apply double_root
  · rw [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_mul,Polynomial.eval_X,
      fall_base _ _ (translated (residual Q x) y),translated_eval,residual_form,hc,
      mul_zero,zero_mul,zero_add]
  · simp only [map_add,Polynomial.derivative_mul,Polynomial.derivative_X,one_mul,
      Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,zero_mul,add_zero,
      fall_base,translated_eval,residual_form,hc,mul_zero,zero_add,derivative_form,
      direction_form,increment_form,trim_form,sub_zero]
    linear_combination tangentCore Q x z (u.eval 0-y) * hd
theorem second_miss {f : Polynomial L} (hh : f.eval x ≠ y) (ha : sp Q x 0 = 0)
    (hd : sp Q x 3 = 0) (hr : sp Q x 4 = 0) (ha' : spD Q x 0 = 0)
    (he : value7 Q (f - Polynomial.C y) f.derivative (Polynomial.C z) = 0) :
    Polynomial.X^2 ∣ pour (Polynomial.taylor x f) z (second Q x y) := by
  apply second_equations
  · rw [taylor_0]
    exact miss₀ hh ha hd hr he
  · have he' : (Polynomial.taylor x f).derivative.eval 0 = f.derivative.eval x := by
      rw [←Polynomial.taylor_coeff_one,←Polynomial.taylor_coeff_one]
      simp
    rw [taylor_0,he']
    exact miss₁ hh ha hd hr ha' he
end Seven
end Sheet
end Quartz72
end
end

/- QuartzChooseSeven -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
namespace Seven
variable {e : ℕ} {κ : Type}
def Allowed (f : κ → Polynomial L) (a : κ → L) (x y : L) (e : ℕ) : Prop :=
  ∃ A : Relay e, A.base.x = x ∧ A.base.y = y ∧ ∀ z, A.covers (f z) (a z)
variable {f : κ → Polynomial L} {a : κ → L} {x y : L}
theorem of_slope {P : Mat 2 e} (hn : P ≠ 0)
    (hh : ∀ z, (f z).eval x = y → form P ((f z).derivative.eval x) (a z) = 0) :
    Allowed f a x y e := by
  refine ⟨⟨⟨x,y,true,poly P,poly_ne hn,(poly_deg P).1,(poly_deg P).2⟩,1,
    by simp,?_⟩,rfl,rfl,?_⟩
  · intro j
    rw [Polynomial.coeff_one]
    split <;> simp
  · intro z
    refine ⟨?_,fun he => by contradiction⟩
    intro hz
    change eval ![(f z).derivative.eval x,a z] (poly P) = 0
    rw [poly_eval]
    exact hh z hz
theorem of_value {P : Mat 2 e} (hn : P ≠ 0)
    (hh : ∀ z, (f z).eval x ≠ y → form P ((f z).eval x-y) (a z) = 0) :
    Allowed f a x y e := by
  let G := translated P y
  have hb : Band 0 2 e (Polynomial.C G) :=
    Band.C (translated_degree P y).1 (translated_degree P y).2
  have hn' : G ≠ 0 := translated_ne hn y
  have hd₀ : degreeOf 0 G ≤ 3 := (translated_degree P y).1.trans (by decide)
  refine ⟨⟨⟨x,y,false,G,hn',hd₀,(translated_degree P y).2⟩,(Polynomial.C G)^2,?_,
    (hb.pow 2).mono (by decide) (by omega)⟩,rfl,rfl,?_⟩
  · rw [←map_pow,Polynomial.coeff_C_zero]
    exact pow_ne_zero _ hn'
  · intro z
    have he (hz : (f z).eval x ≠ y) : eval ![(f z).eval x,a z] G = 0 := by
      unfold G
      rw [translated_eval]
      exact hh z hz
    refine ⟨he,?_⟩
    intro _ hz
    change Polynomial.X^2 ∣ pour (Polynomial.taylor x (f z)) (a z) ((Polynomial.C G)^2)
    rw [map_pow,pour_C]
    exact pow_dvd_pow_of_dvd (fall_dvd (by rw [taylor_0]; exact he hz)) _
theorem allowed_of_primitive {Q : Spot e → Polynomial L}
    (hn : ∃ i, (Q i).eval x ≠ 0)
    (hq : ∀ z, value7 Q (f z - Polynomial.C y) (f z).derivative (Polynomial.C (a z)) = 0) :
    Allowed f a x y e := by
  by_contra hall
  have h₀ : (![sp Q x 0,sp Q x 3,0] : Mat 2 e) = 0 := by
    by_contra hn'
    exact hall (of_slope hn' fun z hz => hit₀ hz (hq z))
  have ha : sp Q x 0 = 0 := congrFun h₀ 0
  have hd : sp Q x 3 = 0 := congrFun h₀ 1
  have h₁ : (![spD Q x 0,sp Q x 1 + spD Q x 3,sp Q x 4] : Mat 2 e) = 0 := by
    by_contra hn'
    exact hall (of_slope hn' fun z hz => hit₁ hz hd (hq z))
  have hr : sp Q x 4 = 0 := congrFun h₁ 2
  have ha' : spD Q x 0 = 0 := congrFun h₁ 0
  have hb : sp Q x 1 + spD Q x 3 = 0 := congrFun h₁ 1
  by_cases hne : sp Q x 1 = 0
  · have hn' : reduced Q x ≠ 0 := by
      intro he
      have h₂ : sp Q x 2 = 0 := congrFun he 0
      have h₅ : sp Q x 5 = 0 := congrFun he 1
      have h₆ : sp Q x 6 = 0 := congrFun he 2
      obtain ⟨⟨i,j⟩,hh⟩ := hn
      apply hh
      fin_cases i
      · exact congrFun ha j
      · exact congrFun hne j
      · exact congrFun h₂ j
      · exact congrFun hd j
      · exact congrFun hr j
      · exact congrFun h₅ j
      · exact congrFun h₆ j
    apply hall
    apply of_value hn'
    intro z hz
    have h₀ := miss₀ hz ha hd hr (hq z)
    rw [core,hne,atZ_zero] at h₀
    rw [reduced,form2]
    apply mul_left_cancel₀ (sub_ne_zero.mpr hz)
    rw [mul_zero]
    linear_combination h₀
  · apply hall
    have hn' : residual Q x ≠ 0 := fun he => hne (congrFun he 0)
    refine ⟨⟨⟨x,y,false,translated (residual Q x) y,translated_ne hn' y,
      (translated_degree _ _).1,(translated_degree _ _).2⟩,second Q x y,
      second_ne Q x y hne hb,second_band Q x y⟩,rfl,rfl,?_⟩
    intro z
    refine ⟨?_,fun _ hz => second_miss Q x y (a z) hz ha hd hr ha' (hq z)⟩
    intro hz
    change eval ![(f z).eval x,a z] (translated (residual Q x) y) = 0
    rw [translated_eval,residual_form]
    exact miss₀ hz ha hd hr (hq z)
theorem allowed_of_value7 {P : Spot e → XField} (hn : P ≠ 0)
    (hp : ∀ z, value7 P (algebraMap (Polynomial L) XField (f z))
      (algebraMap (Polynomial L) XField (f z).derivative) (RatFunc.C (a z)) = 0)
    (x y : L) : Allowed f a x y e := by
  obtain ⟨Q,hu,hw⟩ := produce_primitive x y f a P hn hp
  exact allowed_of_primitive hu hw
end Seven
end Sheet
end Quartz72
end
end
