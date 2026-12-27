-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.TwiceNorth053
set_option linter.all false
set_option Elab.async false

namespace Twice
set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzHom -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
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
end Quartz71
end
end

/- QuartzGauge -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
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
end Quartz71
end
end

/- QuartzSwap -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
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
end Quartz71
end
end

/- QuartzInverse -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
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
end Quartz71
end
end

/- QuartzFitted -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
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
end Quartz71
end
end

/- QuartzPrimitive -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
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
end Quartz71
end
end

/- QuartzAxisSix -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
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
end Quartz71
end
end

/- QuartzCastSix -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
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
end Quartz71
end
end

/- QuartzForm -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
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
end Quartz71
end
end

/- QuartzLocalSix -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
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
end Quartz71
end
end

/- QuartzGrid -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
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
end Quartz71
end
end

/- QuartzBill -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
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
end Quartz71
end
end

/- QuartzBudget -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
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
    262144*(65*(21*e+435*e/1000+1)+50*e) + f*(121*(21*e+435*e/1000+1)+5*e) + (21*e+435*e/1000+1)*(136504*276) <
      (21*e+435*e/1000+1)*(24*(178363*13+f*5)) := by
  have hn := Nat.mul_le_mul_right e hf
  have hm := Nat.mul_le_mul_right (435*e/1000) hf
  have hb : 435*e ≤ (435*e/1000)*1000+999 := by omega
  linarith only [hn,hf,hm,hb,Nat.zero_le e]
theorem budget (A : I → Station 2 1 e) :
    ∑ i, (A i).bill 23 (21*e+435*e/1000) 136504 (178363*13+residue A*5) 13 5 <
      finrank L (Series 23 (21*e+435*e/1000) 136504 (178363*13+residue A*5)) := by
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
    Γ.card ≤ 4219*e+23 := by
  have hinj : Function.Injective (fun i => (A i).x) := by
    exact (fun i j hij => anch_injective ((hx i).symm.trans (hij.trans (hx j))))
  obtain ⟨H,hn,h₀,h₁,h₂,h₃,hh⟩ := interpolation A hinj 23 (21*e+435*e/1000) 136504 13 5 178363 (budget A)
  have he : ∀ z ∈ Γ, eval (Curve.scalarPoint g z) H = 0 := by
    intro z hz
    apply hh g z _ _ (hw z hz)
    · exact Polynomial.natDegree_map_le.trans (h.degree71 (hΓ hz))
    · rw [score_eq hx hy]
      exact h.hits z (hΓ hz)
  have := h.scalar_small hΓ hn h₁ h₂ h₀ h₃ (by decide) (by decide) he
  omega
end Quartz71
end
end

/- QuartzChooseSix -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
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
end Quartz71
end
end

/- QuartzExtra -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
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
end Quartz71
end
end

/- QuartzPole -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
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
end Quartz71
end
end

/- QuartzRestore -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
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
end Quartz71
end
end
end Twice
