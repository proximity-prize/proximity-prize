import ProximityPrize.SubmissionLower.QuadLoomFluxRate
import ProximityPrize.SubmissionLower.QuadLoomFluxMatch
import Mathlib
import ProximityPrize.SubmissionLower.QuadTensorRock
import ProximityPrize.SubmissionLower.QuadFreezeBudget
import ProximityPrize.SubmissionLower.QuadChannelPure
import ProximityPrize.SubmissionLower.QuadTensorPlait
import ProximityPrize.SubmissionLower.QuadFreezeTwoMinor
import ProximityPrize.SubmissionLower.QuadReliefGrade
import ProximityPrize.SubmissionLower.QuadTensorPair
import ProximityPrize.SubmissionLower.QuadFreezeExact
import ProximityPrize.SubmissionLower.QuadFreezeKernel
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace Aster71.Plane.Cramer.Flux
section
open Polynomial Filter
open scoped Classical
section
variable {K : Type} [Field K] {P Q : K[X][X]} {m n w : ℕ} {x y : LiftField K[X]}
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
def Slow (w n : ℕ) (x : LiftField K[X]) : Prop :=
  ∃ U V : K[X][X], Rate w n U ∧ Rate w 0 V ∧ V.eval 0=1 ∧ x * up K[X] V = up K[X] U

namespace Slow

theorem fixed (w : ℕ) {r : K[X]} (hr : r.natDegree ≤ n) : Slow w n (stay K[X] r) :=
  ⟨C r,1,Rate.const w hr,Rate.one w,by simp,by simp [stay]⟩

theorem one (w : ℕ) : Slow w 0 (1 : LiftField K[X]) := by
  simpa using fixed w (show (1:K[X]).natDegree≤0 by simp)

theorem mul (hx : Slow w n x) (hy : Slow w m y) : Slow w (n+m) (x*y) := by
  obtain ⟨u,v,hu,hv,hz,h⟩ := hx
  obtain ⟨u',v',hu',hv',hz',h'⟩ := hy
  exact ⟨u*u',v*v',hu.mul hu',hv.mul_zero hv',by simp [hz,hz'],
    by rw [map_mul,map_mul,mul_mul_mul_comm,h,h']⟩

theorem mul_zero (hx : Slow w n x) (hy : Slow w 0 y) : Slow w n (x*y) := by simpa using hx.mul hy

theorem add (hx : Slow w n x) (hy : Slow w n y) : Slow w n (x+y) := by
  obtain ⟨u,v,hu,hv,hz,h⟩ := hx
  obtain ⟨u',v',hu',hv',hz',h'⟩ := hy
  refine ⟨u*v'+u'*v,v*v',(hu.mul_zero hv').add (hu'.mul_zero hv),hv.mul_zero hv',
    by simp [hz,hz'],?_⟩
  rw [map_add,map_mul,map_mul,map_mul,←h,←h']
  ring

theorem pow (hx : Slow w 0 x) (r : ℕ) : Slow w 0 (x^r) := by
  induction r with
  | zero => simpa using one (K:=K) w
  | succ n ih => rw [pow_succ]; exact ih.mul_zero hx

theorem inv (hx : Slow w 0 x) {a : K} (ha : a ≠ 0) (hl : Lift (C a) x) :
    Slow w 0 x⁻¹ := by
  obtain ⟨u,v,hu,hv,hv₀,h⟩ := hx
  obtain ⟨p,q,hp,hq,h'⟩ := hl
  have he : u*q = p*v := by
    apply up_injective K[X]
    rw [map_mul,map_mul,←h,←h']
    ring
  have hu₀ : u.eval 0=C a := by simpa [hp,hq,hv₀] using congrArg (Polynomial.eval 0) he
  have hz : x ≠ 0 := by
    intro hz
    rw [hz,zero_mul] at h
    have : u=0 := up_injective _ (by rw [←h,map_zero])
    rw [this,eval_zero] at hu₀
    exact ha (C_injective (hu₀.symm.trans (map_zero C).symm))
  have hr : Rate w 0 (C (C a⁻¹)) := Rate.const _ (by simp)
  refine ⟨_,_,hr.mul_zero hv,hr.mul_zero hu,?_,?_⟩
  · rw [eval_mul,hu₀,eval_C,←map_mul,inv_mul_cancel₀ ha,map_one]
  rw [map_mul,map_mul,←h]
  field_simp

theorem inv_one (hx : Slow w 0 x) (hl : Lift 1 x) : Slow w 0 x⁻¹ :=
  hx.inv one_ne_zero (by simpa using hl)

theorem back (hx : Slow w n (up K[X] P)) : Rate w n P := by
  obtain ⟨u,v,hu,hv,hv₀,h⟩ := hx
  have ht : P*v=u := up_injective K[X] (by rw [map_mul];exact h)
  exact (show Rate w n (P*v) from ht.symm ▸ hu).peel hv hv₀

theorem apply {σ : K[X] →+* LiftField K[X]} (hs : ∀a:K, Slow w 0 (σ (C a)))
    (hz : σ «X» = stay K[X] «X») (r : K[X]) : Slow w r.natDegree (σ r) := by
  have hp (n : ℕ) (s : K[X]) (hr : s.natDegree ≤ n) :
      Slow w n (σ s) := by
    have hh (i : ℕ) : Slow w n (σ (C (s.coeff i)*«X»^i)) := by
      by_cases hi : i ≤ n
      · rw [map_mul,map_pow,hz,mul_comm,←map_pow]
        exact (fixed w (by simpa using hi)).mul_zero (hs _)
      rw [coeff_eq_zero_of_natDegree_lt (by omega),map_zero,zero_mul,map_zero]
      simpa using fixed w (show (0:K[X]).natDegree ≤ n by simp)
    have he := s.as_sum_range_C_mul_X_pow
    rw [he,map_sum]
    generalize Finset.range _ = I
    induction I using Finset.induction_on with
    | empty =>
      simpa using fixed w (show (0:K[X]).natDegree ≤ n by simp)
    | @insert i I h ih =>
      rw [Finset.sum_insert h]
      exact (hh i).add ih
  exact hp _ _ le_rfl
end Slow
end
section
variable {k : Type} [Field k] {w : ℕ}
local notation "mc" => MvPolynomial.C
local notation "mx" => MvPolynomial.X
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
theorem slow_tag {σ : R k →+* L k}
    (hs : ∀r, Lift r (σ r))
    (hc : ∀x : k, σ (C (Aster71.Plane.Cramer.incl k x)) = stay (R k) (C (Aster71.Plane.Cramer.incl k x)))
    (hy : ∀i, Slow w 0 (σ (atom k i))) (z : Frozen k) :
    Slow w 0 (σ (C z)) := by
  let ι := algebraMap (Salt k) (Frozen k)
  have hi := IsFractionRing.injective (Salt k) (Frozen k)
  have hf (r : Salt k) : Slow w 0 (σ (C (ι r))) := by
    induction r using MvPolynomial.induction_on with
    | C a =>
      change Slow w 0 (σ (C (Aster71.Plane.Cramer.incl k a)))
      rw [hc]; exact Slow.fixed _ (by simp)
    | add p q hp hq => rw [map_add,map_add,map_add];exact hp.add hq
    | mul_X p i hp =>
      rw [map_mul,map_mul,map_mul]
      exact hp.mul_zero (hy i)
  obtain ⟨r,s,hs',h⟩ := IsFractionRing.div_surjective (Salt k) z
  have hn : ι s ≠ 0 := (map_ne_zero_iff _ hi).mpr (nonZeroDivisors.ne_zero hs')
  have hu := (hf s).inv hn (hs _)
  have hz : z * ι s = ι r := (eq_div_iff hn).mp h.symm
  have he := congrArg (fun x => σ (C x)) hz
  simp only [map_mul] at he
  have h₀ : σ (C (ι s)) ≠ 0 :=
    (IsUnit.map σ ((isUnit_iff_ne_zero.mpr hn).map C)).ne_zero
  rw [show σ (C z) = σ (C (ι r)) * (σ (C (ι s)))⁻¹ by rw [←he,mul_inv_cancel_right₀ h₀]]
  exact (hf r).mul_zero hu

def sprout (a b : R k) : L k := up (R k) (C a+C b*«X»)

theorem sprout_lift (a b : R k) : Lift a (sprout a b) :=
  ⟨C a+C b*«X»,1,by simp,by simp,by simp [sprout]⟩

theorem sprout_slow {a b : R k} (ha : a.natDegree ≤ 0) (hb : b.natDegree ≤ w) :
    Slow w 0 (sprout a b) :=
  ⟨_,1,(Rate.const _ ha).add (Rate.linear hb),Rate.one _,by simp,by simp [sprout]⟩

def ratio (a b c : R k) := sprout a c * (sprout 1 b)⁻¹
theorem ratio_lift (a b c : R k) : Lift a (ratio a b c) :=
  (sprout_lift _ _).smul (sprout_lift (1:R k) _).inv
theorem ratio_slow {a b c : R k} (ha : a.natDegree ≤ 0) (hb : b.natDegree ≤ w)
    (hc : c.natDegree ≤ w) : Slow w 0 (ratio a b c) :=
  (sprout_slow ha hc).mul_zero
    ((sprout_slow (show (1:R k).natDegree≤0 by simp) hb).inv_one (sprout_lift ..))

theorem ratio_mul (a b c : R k) : sprout 1 b * ratio a b c = sprout a c := by
  have h := (sprout_lift (1:R k) b).ne
  unfold ratio
  field_simp
end
section
open MvPolynomial (degreeOf)
variable {k : Type} [Field k] {F : Form4 k}
variable {σ : R k →+* L k} {l m n p : R k}
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
def fan (F : Form4 k) (a b c d : L k) : (L k)[X] :=
  C (a*c) * (liftPlane (plane 0 0 F)).map (stay (R k)) +
  C (b*c) * (liftPlane (plane 1 0 F-plane 0 0 F)).map (stay (R k)) +
  C (a*d) * (liftPlane (plane 0 1 F-plane 0 0 F)).map (stay (R k)) +
  C (b*d) * (liftPlane (plane 1 1 F-plane 1 0 F-plane 0 1 F+plane 0 0 F)).map (stay (R k))

theorem fan_scale (F : Form4 k) (a b c d u v : L k) :
    C (u*v)*fan F a b c d = fan F (u*a) (u*b) (v*c) (v*d) := by
  simp only [fan,map_mul]
  ring

theorem fan_map (F : Form4 k) (a b c d : R k) :
    fan F (stay (R k) a) (stay (R k) b) (stay (R k) c) (stay (R k) d) =
      (tile F a b c d).map (stay (R k)) := by
  simp only [tile,fan,Polynomial.map_add,Polynomial.map_mul,map_C,map_mul]

set_option synthInstance.maxHeartbeats 180000 in
theorem fan_beam (F : Form4 k) (a b c d l m n p : R k) :
    let h := C (up (R k) «X»)
    fan F (sprout a l) (sprout b m) (sprout c n) (sprout d p) =
      fan F (stay _ a) (stay _ b) (stay _ c) (stay _ d) +
      h*(fan F (stay _ l) (stay _ m) (stay _ c) (stay _ d) +
        fan F (stay _ a) (stay _ b) (stay _ n) (stay _ p)) +
      h^2 * fan F (stay _ l) (stay _ m) (stay _ n) (stay _ p) := by
  simp only [sprout,fan,stay,map_mul,map_add,RingHom.comp_apply]
  ring

theorem tile_beam (h : degreeOf 2 F ≤ 1 ∧ degreeOf 3 F ≤ 1)
    (hc : ∀x : k, σ (C (Aster71.Plane.Cramer.incl k x)) = stay (R k) (C (Aster71.Plane.Cramer.incl k x)))
    (hz : σ «X» = stay (R k) «X»)
    (h₁ : σ (atom k 0) = ratio (atom k 0) l m)
    (h₂ : σ (atom k 1) = ratio (atom k 1) n p)
    (ht : tile F l m n p = 0) :
    C (sprout 1 l * sprout 1 n) * (polar k F).map σ =
      (polar k F).map (stay (R k)) + C (up (R k) «X»)*(step F l m n p).map (stay (R k)) := by
  have hm : (polar k F).map σ = fan F 1 (σ (atom k 0)) 1 (σ (atom k 1)) := by
    rw [tile_full h]
    simp only [tile,fan,Polynomial.map_add,Polynomial.map_mul,map_C,map_mul,map_one,Polynomial.map_one,
      tile_natural σ hc hz]
  rw [hm,fan_scale,h₁,h₂,mul_one,mul_one,ratio_mul,ratio_mul,fan_beam]
  simp only [fan_map,ht,Polynomial.map_zero,mul_zero,add_zero,step,Polynomial.map_add,tile_full h]
end
section
variable {k L Γ : Type*} [Field k] [Field L] [LinearOrderedCommGroupWithZero Γ]
variable (v : Valuation L Γ) (ι : k →+* L) (hι : ∀a, v (ι a) ≤ 1)
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
include hι
private theorem short {g : Γ} {a : L}
    (ha : v a < g) (x : k) : v (ι x * a) < g := by
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' (hι x)) ha

private theorem unscale {g : Γ} {a : L} {x y : k} (hxy : x ≠ y)
    (ha : v ((ι x - ι y) * a) < g) : v a < g := by
  have ht := short v ι hι ha (x-y)⁻¹
  rwa [←map_sub, ←mul_assoc, ←map_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hxy),
    map_one, one_mul] at ht

theorem quad_eventual (A B D a b c : L)
    (ha : v a ≤ 1) (hb : v b ≤ 1) (hc : v c ≤ 1) :
    ∀ᶠ x in cofinite, v (a*A+b*B+c*D) ≤ v (A+ι x*B+ι x^2*D) := by
  let t := v (a*A+b*B+c*D)
  let s := {x : k | ¬ t ≤ v (A+ι x*B+ι x^2*D)}
  rw [eventually_cofinite]
  change s.Finite
  by_contra h
  have hi : s.Infinite := h
  obtain ⟨x,hx⟩ := hi.nonempty
  obtain ⟨y,hy,hn⟩ := hi.exists_notMem_finite (Set.finite_singleton x)
  obtain ⟨z,hz,hz'⟩ := hi.exists_notMem_finite (show ({x,y} : Set k).Finite by simp)
  have hxy : x ≠ y := Ne.symm hn
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz'
  have h₁ (i j : k) (hij : i ≠ j) (he : i ∈ s) (hf : j ∈ s) :
      v (B + (ι i+ι j)*D) < t := by
    apply unscale v ι hι hij
    convert lt_of_le_of_lt (v.map_sub _ _)
        (max_lt (lt_of_not_ge he) (lt_of_not_ge hf)) using 2
    ring
  have h₂ := h₁ x y hxy hx hy
  have h₃ := h₁ x z (Ne.symm hz'.1) hx hz
  have hD : v D < t := by
    apply unscale v ι hι (Ne.symm hz'.2)
    convert lt_of_le_of_lt (v.map_sub _ _) (max_lt h₂ h₃) using 2
    ring
  have hB : v B < t := by
    convert lt_of_le_of_lt (v.map_sub _ _)
      (max_lt h₂ (v.map_add_lt (short v ι hι hD x) (short v ι hι hD y))) using 2
    ring
  have hA : v A < t := by
    have h₀ : v (A+ι x*B+ι x^2*D) < t := lt_of_not_ge hx
    convert lt_of_le_of_lt (v.map_sub _ _)
      (max_lt h₀ (v.map_add_lt (short v ι hι hB x) (short v ι hι hD (x^2)))) using 2
    rw [map_pow]
    ring
  have hm {u w : L} (hu : v u ≤ 1) (hw : v w < t) : v (u*w) < t := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' hu) hw
  exact lt_irrefl t (v.map_add_lt (v.map_add_lt (hm ha hA) (hm hb hB)) (hm hc hD))
end
section
variable {R K L : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
  [Field K] [Field L] [Algebra R K] [IsFractionRing R K] [Algebra K L] [Algebra R L]
  [IsScalarTower R K L]
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
theorem descend (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K] [Algebra K L]
    [IsScalarTower R K L] {a b : R} (ha : a ≠ 0)
    (hv : ∀ V : ValuationSubring L, (∀ r, V.valuation (algebraMap R L r) ≤ 1) →
      V.valuation (algebraMap R L b) ≤ V.valuation (algebraMap R L a)) :
    a ∣ b := by
  let φ := algebraMap R K
  let ψ := algebraMap K L
  have h : Function.Injective φ := IsFractionRing.injective R K
  have h₀ : φ a ≠ 0 := (map_ne_zero_iff φ h).mpr ha
  have ht : IsIntegral R (ψ (φ b / φ a)) := by
    have hi : IsIntegrallyClosedIn (integralClosure R L).toSubring L :=
      inferInstanceAs (IsIntegrallyClosedIn (integralClosure R L) L)
    by_contra hx
    obtain ⟨V,hV,hn⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn
      (K:=L) (R:=(integralClosure R L).toSubring) (x:=ψ (φ b / φ a)) hx
    have hv' := hv V fun r => (V.valuation_le_one_iff _).mpr
      (hV ((integralClosure R L).algebraMap_mem r))
    rw [IsScalarTower.algebraMap_apply R K L, IsScalarTower.algebraMap_apply R K L] at hv'
    obtain ⟨u,hu⟩ := (V.valuation_le_iff _ _).mp hv'
    apply hn
    rw [map_div₀, ←(eq_div_iff (show ψ (φ a) ≠ 0 from (map_ne_zero_iff ψ ψ.injective).mpr h₀)).mpr hu]
    exact u.property
  obtain ⟨r,hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp (IsIntegral.tower_bot
    (A:=K) (B:=L) ψ.injective ht)
  refine ⟨r,h ?_⟩
  rw [map_mul, hr, mul_comm]
  exact ((div_mul_cancel₀ _ h₀)).symm
end
section
variable {R k : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field k] [Infinite k]
    {P A B D : R[X]} {e d : ℕ} {G : R}
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
def row (A B D : R[X]) (a b c : R) := C a * A + C b * B + C c * D

theorem span (ι : k →+* R) (hg : G ≠ 0) (hp : P.natDegree = e)
    (ha : A.natDegree ≤ d) (hb : B.natDegree ≤ d) (hd : D.natDegree ≤ d)
    (h : ∀ᶠ x in cofinite, G ∣ resultant P (row A B D 1 (ι x) ((ι x)^2)) e d)
    (a b c : R) :
    G ∣ resultant P (row A B D a b c) e d := by
  let K := FractionRing R
  let L := AlgebraicClosure K
  let φ := algebraMap R L
  have hi : Function.Injective φ :=
    (algebraMap K L).injective.comp (IsFractionRing.injective R K)
  let p := P.map φ
  have he : p.natDegree = e := (natDegree_map_eq_of_injective hi P).trans hp
  let F := fun (x y z : R) (r : L) =>
    φ x * (A.map φ).eval r + φ y * (B.map φ).eval r + φ z * (D.map φ).eval r
  have hr (x y z : R) : φ (resultant P (row A B D x y z) e d) =
      p.leadingCoeff ^ d * (p.roots.map (F x y z)).prod := by
    have hs : ((row A B D x y z).map φ).natDegree ≤ d :=
      natDegree_map_le.trans (natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
        ((natDegree_C_mul_le _ _).trans ha) ((natDegree_C_mul_le _ _).trans hb)) ((natDegree_C_mul_le _ _).trans hd))
    rw [←resultant_map_map,←he,resultant_eq_prod_eval _ _ _ hs (IsAlgClosed.splits _)]
    simp only [F,row,Polynomial.map_add,Polynomial.map_mul,map_C,eval_add,eval_mul,eval_C]
    rfl
  refine descend (L:=L) K hg ?_
  intro V hv
  let v := V.valuation
  have hs : ∀ᶠ x in cofinite, ∀ r ∈ p.roots.toFinset,
      v (F a b c r) ≤ v (F 1 (ι x) ((ι x)^2) r) := by
    apply (eventually_all_finite p.roots.toFinset.finite_toSet).mpr
    intro r _
    simpa only [F,v,map_pow,map_one,one_mul,RingHom.comp_apply] using
      quad_eventual V.valuation (φ.comp ι) (fun x=>hv (ι x))
        ((A.map φ).eval r) ((B.map φ).eval r) ((D.map φ).eval r)
        (φ a) (φ b) (φ c) (hv a) (hv b) (hv c)
  obtain ⟨x,hx,hw⟩ := (hs.and h).exists
  let w := row A B D 1 (ι x) ((ι x)^2)
  have hs' : v (φ (resultant P w e d)) ≤ v (φ G) := by
    obtain ⟨q,hq⟩ := hw
    unfold w
    rw [hq,map_mul,map_mul]
    exact mul_le_of_le_one_right' (hv q)
  refine le_trans ?_ hs'
  change v (φ _) ≤ _
  unfold w
  rw [hr,hr,map_mul,map_mul,map_multiset_prod,map_multiset_prod,Multiset.map_map,Multiset.map_map]
  exact mul_le_mul_right (Multiset.prod_map_le_prod_map _ _
    (fun r hr => hx r (Multiset.mem_toFinset.mpr hr))) _
end
section
variable {R k : Type*} [CommRing R] [IsDomain R] [NormalizedGCDMonoid R] [Field k]
  {σ : R →+* LiftField R} {P A E : R[X]} {G : R} {e d : ℕ}
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
def route (A L J : R[X]) : R[X][X] :=
  A.map C + C «X» * L.map C + C («X»^2) * J.map C

structure Path (σ : R →+* LiftField R) (A E : R[X]) (d : ℕ) where
  v : R
  J : R[X]
  cap : J.natDegree ≤ d
  scale : LiftField R
  regular : Lift 1 scale
  form : (route A (E + C v * A) J).map (up R) = C scale * A.map σ

theorem path_bound (hs : ∀r, Lift r (σ r)) (hp : Glide σ P)
    (t : Path σ A E d) (hf : Pure σ G) (hg : G ∣ resultant P A e d) (z : R) :
    G ∣ resultant P (row A (E + C t.v*A) t.J 1 z (z^2)) e d := by
  let W := route A (E + C t.v*A) t.J
  let F := resultant (P.map C) W e d
  obtain ⟨x,hx,h⟩ := hp
  have hl {u : LiftField R} (hu : Lift 1 u) (n : ℕ) : Lift 1 (u^n) := by
    induction n with
    | zero => simp [Lift.one]
    | succ n ih => rw [pow_succ]; exact ih.smul hu
  have hh : C G ∣ F := by
    refine Pure.retained hs hf hg ((hl t.regular e).smul (hl hx.inv d)) ?_
    have h' : P.map (stay R) = C x⁻¹ * P.map σ := by
      rw [h,←mul_assoc,←map_mul,inv_mul_cancel₀ hx.ne,map_one,one_mul]
    change up R (resultant (P.map C) W e d) = _
    rw [←resultant_map_map,Polynomial.map_map]
    change resultant (P.map (stay R)) _ e d = _
    rw [h',show W.map (up R)=_ from t.form,resultant_C_mul_left,resultant_C_mul_right,
      resultant_map_map]
    ring
  have hm := map_dvd (evalRingHom z) hh
  rw [coe_evalRingHom,eval_C] at hm
  change G ∣ evalRingHom z (resultant _ _ _ _) at hm
  rw [←resultant_map_map,Polynomial.map_map] at hm
  have hid : (evalRingHom z).comp C = RingHom.id R := by
    ext r; simp
  have hw : W.map (evalRingHom z)=row A (E+C t.v*A) t.J 1 z (z^2) := by
    simp [W,route,row,Polynomial.map_map,hid]
  rwa [hw,hid,Polynomial.map_id] at hm

theorem path_all [IsIntegrallyClosed R] [Infinite k] (ι : k →+* R)
    (hs : ∀r, Lift r (σ r)) (hp : Glide σ P) (t : Path σ A E d)
    (hf : Pure σ G) (hg : G ∣ resultant P A e d) (hn : G ≠ 0) (he : P.natDegree=e)
    (ha : A.natDegree ≤ d) (hd : E.natDegree ≤ d) (a b : R) :
    G ∣ resultant P (C a * A + C b * E) e d := by
  have hw := natDegree_add_le_of_degree_le hd ((natDegree_C_mul_le t.v A).trans ha)
  have hh := span ι hn he ha hw t.cap
    (Filter.Eventually.of_forall fun w => path_bound hs hp t hf hg (ι w)) (a-b*t.v) b 0
  have hq : row A (E + C t.v * A) t.J (a-b*t.v) b 0 = C a * A + C b * E := by
    simp only [row,map_zero,map_sub,map_mul]; ring
  rwa [hq] at hh
end
section
open Finset Tensor Koala29.Contact.Syl
variable {K : Type} [Field K] [Infinite K] {P A E : K[X][X]} {U «Z» G : K[X]} {e d n : ℕ}
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
structure Tangent (A B E : K[X][X]) («Z» : K[X]) (d : ℕ) where
  act : K[X] →+* LiftField K[X]
  lift : ∀r, Lift r (act r)
  mesh : Pure act «Z»
  fixed : Glide act B
  line : Path act A E d

theorem pencil_saved {σ : K[X] →+* LiftField K[X]} (hs : ∀r,Lift r (σ r))
    (hp : Glide σ P) (t : Path σ A E d)
    (hf : Pure σ G) (hg : G ∣ resultant P A e d) (hn : G ≠ 0) (he : P.natDegree=e)
    (ha : A.natDegree ≤ d) (hd : E.natDegree ≤ d) :
    C G ∣ pencil P A E e d := by
  let W : Submodule K K[X] :=
    { carrier := {u | G∣u}
      add_mem' := fun hx hy => dvd_add hx hy
      zero_mem' := dvd_zero _
      smul_mem' := by
        intro a x hx
        change G ∣ a • x
        rw [smul_eq_C_mul]
        exact dvd_mul_of_dvd_right hx _ }
  rw [C_dvd_iff_dvd_coeff]
  change ∀i, (pencil P A E e d).coeff i ∈ W
  refine coeff_space (f:=pencil P A E e d) W (s:=Set.univ) Set.infinite_univ ?_
  intro x _
  change G ∣ (pencil P A E e d).eval (C x)
  rw [pencil_at]
  have h := path_all (C : K →+* K[X]) hs hp t hf hg hn he ha hd (-1) (C x)
  rw [map_neg,map_one,neg_one_mul,add_comm] at h
  rwa [sub_eq_add_neg]

variable {ι : Type*} {I : Finset ι} {site value : ι → K} {μ : ι → ℕ}

theorem tangent_toll (t : Tangent A (C U * P) E «Z» d)
    (hU : U ≠ 0) (he : e ≠ 0) (hp : P.natDegree=e) (hf : P.IsPrimitive)
    (ha : A.natDegree ≤ d) (hd : E.natDegree ≤ d)
    (hr : resultant P A e d ≠ 0) (hn : resultant P E e d ≠ 0)
    (hk : resultant P P.derivative e (e-1) ≠ 0) (hz : «Z» ≠ 0)
    (hx : (resultant P E e d).natDegree ≤ (resultant P A e d).natDegree + n)
    (hi : Set.InjOn site ↑I)
    (hm : ∀ i∈I, Koala29.Contact.Syl.ordinary (moved (site i) (value i) A) (μ i-1) ∧
      (0<μ i → Koala29.Contact.Syl.ordinary (C «X»*moved (site i) (value i) A-«X»*moved (site i) (value i) (C U * P)) (μ i+1)) ∧
      Koala29.Contact.Syl.ordinary (moved (site i) (value i) E) (μ i)) :
    ∃ q : K[X], q ≠ 0 ∧ q ∣ resultant P A e d ∧
      IsCoprime P.leadingCoeff q ∧ IsCoprime (resultant P P.derivative e (e-1)) q ∧
      IsCoprime U q ∧ IsCoprime «Z» q ∧
      (I.filter fun i => eligible P U (site i) (value i) (μ i)).card ≤ q.natDegree+n := by
  have hp' : P ≠ 0 := fun h => he (hp.symm.trans (by simp [h]))
  obtain ⟨pu,pp⟩ := t.fixed.split t.lift (mul_ne_zero (by simpa using hU) hp')
  let J := P.leadingCoeff * resultant P P.derivative e (e-1) * U * «Z»
  have hj : J ≠ 0 := mul_ne_zero (mul_ne_zero
    (mul_ne_zero (leadingCoeff_ne_zero.mpr hp') hk) hU) hz
  have hs : Pure t.act J :=
    ((pp.leading.mul (pp.result pp.deriv _ _)).mul pu).mul t.mesh
  obtain ⟨G,q,hg,hq,r,hG⟩ := peel_fixed J hr
  have hG' : G ∣ resultant P A e d := by rw [hg];exact dvd_mul_right ..
  have hq' : q ∣ resultant P A e d := by rw [hg];exact dvd_mul_left ..
  have hcp := (isRelPrime_iff_isCoprime.mp hq).symm
  unfold J at hcp
  simp only [IsCoprime.mul_left_iff] at hcp
  obtain ⟨⟨⟨hc,hk'⟩,hu⟩,hz'⟩ := hcp
  refine ⟨q,ne_zero_of_dvd_ne_zero hr hq',hq',hc,hk',hu,hz',?_⟩
  have hdvd := pencil_saved t.lift pp t.line
    (Pure.of_dvd t.lift (pow_ne_zero _ hj) (hs.pow r) hG)
    hG' (ne_zero_of_dvd_ne_zero hr hG') hp ha hd
  have ht := pencil_toll he hp.le hf ha hd hn hdvd hU hi hm
  rw [hg,natDegree_mul (ne_zero_of_dvd_ne_zero hr hG') (ne_zero_of_dvd_ne_zero hr hq')] at hx
  omega
end
section
variable {k : Type} [Field k] {A B : Form4 k} {E : (R k)[X]} {w : ℕ}
open MvPolynomial (degreeOf)
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
structure Orbit (A B E : (R k)[X]) (w : ℕ) where
  act : R k →+* L k
  lift : ∀x, Lift x (act x)
  scalar : ∀z : k, act (C (Aster71.Plane.Cramer.incl k z)) = stay (R k) (C (Aster71.Plane.Cramer.incl k z))
  vel : act «X» = stay (R k) «X»
  speed : ∀z : Frozen k, Slow w 0 (act (C z))
  u : L k
  unit : Lift 1 u
  rate : Slow w 0 u
  den : C u * B.map act = B.map (stay (R k))
  num : C u * A.map act = A.map (stay (R k)) + C (up (R k) «X») * E.map (stay (R k))

theorem Track.orbit (h : Track A B E w)
    (ha : degreeOf 2 A ≤ 1 ∧ degreeOf 3 A ≤ 1)
    (hb : degreeOf 2 B ≤ 1 ∧ degreeOf 3 B ≤ 1) :
    Nonempty (Orbit (polar k A) (polar k B) E w) := by
  let «Y» : Fin 2 → L k := ![ratio (atom k 0) h.l h.m, ratio (atom k 1) h.n h.p]
  have hy : ∀i, Lift (atom k i) («Y» i) := by
    intro i
    fin_cases i
    · exact ratio_lift (atom k 0) h.l h.m
    exact ratio_lift (atom k 1) h.n h.p
  obtain ⟨σ,hs,hc,hz,hx⟩ := Flux.act «Y» hy
  have hy' : ∀i, Slow w 0 (σ (atom k i)) := by
    intro i
    rw [hx]
    fin_cases i
    · exact ratio_slow (a:=atom k 0) (by simp [atom]) h.hl h.hm
    exact ratio_slow (a:=atom k 1) (by simp [atom]) h.hn h.hp
  have h₁ : σ (atom k 0)=ratio (atom k 0) h.l h.m := hx 0
  have h₂ : σ (atom k 1)=ratio (atom k 1) h.n h.p := hx 1
  have ho : (1:R k).natDegree ≤ 0 := by simp
  refine ⟨σ,hs,hc,hz,slow_tag hs hc hy',sprout 1 h.l * sprout 1 h.n,
    (sprout_lift _ _).smul (sprout_lift _ _),
    (sprout_slow ho h.hl).mul_zero (sprout_slow ho h.hn),?_,?_⟩
  · rw [tile_beam hb hc hz h₁ h₂ h.secondB,h.firstB,Polynomial.map_zero,mul_zero,add_zero]
  rw [tile_beam ha hc hz h₁ h₂ h.secondA,h.firstA]

variable {P Q : (R k)[X]}

def Orbit.tangent (o : Orbit P Q E w) («Z» : k[X]) (d : ℕ) :
    Tangent P Q E («Z».map (Aster71.Plane.Cramer.incl k)) d where
  act := o.act
  lift := o.lift
  mesh := by
    apply Pure.fixed
    change o.act («Z».map (Aster71.Plane.Cramer.incl k)) = stay (R k) («Z».map (Aster71.Plane.Cramer.incl k))
    have hh : o.act.comp (mapRingHom (Aster71.Plane.Cramer.incl k)) = (stay (R k)).comp (mapRingHom (Aster71.Plane.Cramer.incl k)) := by
      apply Polynomial.ringHom_ext
      · intro x
        change o.act ((C x).map (Aster71.Plane.Cramer.incl k)) = stay (R k) ((C x).map (Aster71.Plane.Cramer.incl k))
        rw [map_C]
        exact o.scalar x
      change o.act («X».map (Aster71.Plane.Cramer.incl k)) = stay (R k) («X».map (Aster71.Plane.Cramer.incl k))
      rw [map_X,o.vel]
    exact DFunLike.congr_fun hh «Z»
  fixed := by
    refine ⟨o.u⁻¹,o.unit.inv,?_⟩
    rw [←o.den,←mul_assoc,←map_mul,inv_mul_cancel₀ o.unit.ne,map_one,one_mul]
  line := ⟨0,0,by simp,o.u,o.unit,by
    rw [o.num]
    simp [route,Polynomial.map_map,stay]⟩
end
section
open Tensor
variable {k : Type} [Field k] {A B E P : (R k)[X]} {e d w : ℕ} {U : R k}
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
theorem Orbit.peak_core (o : Orbit A B E w) (e d : ℕ) :
    (resultant B E e d).natDegree ≤ (resultant B A e d).natDegree + e*w := by
  let f := pencil B (-A) E e d
  have hm : up (R k) f = (o.act (resultant B A e d)) * (o.u^d * o.u^e) := by
    rw [←resultant_map_map]
    unfold f pencil
    rw [←resultant_map_map,Polynomial.map_sub,Polynomial.map_neg,Polynomial.map_neg,Polynomial.map_mul,
      map_C,sub_neg_eq_add,add_comm (C _ *_)]
    rw [Polynomial.map_map,Polynomial.map_map,Polynomial.map_map]
    change resultant (B.map (stay (R k))) (A.map (stay (R k)) +
      C (up (R k) «X»)*E.map (stay (R k))) e d = _
    rw [←o.den,←o.num,resultant_C_mul_left,resultant_C_mul_right]
    ring
  have hv : Slow w (resultant B A e d).natDegree (up (R k) f) := by
    rw [hm]
    exact (Slow.apply o.speed o.vel _).mul_zero ((o.rate.pow d).mul_zero (o.rate.pow e))
  rw [←pencil_coeff B (-A) E e d]
  exact hv.back e

theorem Orbit.peak (o : Orbit A (C U * P) E w) (hu : U≠0)
    (hr : resultant P A e d ≠ 0) (hn : resultant P E e d ≠ 0) :
    (resultant P E e d).natDegree ≤ (resultant P A e d).natDegree + e*w := by
  have h := o.peak_core e d
  rw [resultant_C_mul_left,resultant_C_mul_left,
    natDegree_mul (pow_ne_zero _ hu) hn,natDegree_mul (pow_ne_zero _ hu) hr] at h
  omega

theorem Orbit.dash (o : Orbit A B E w) (ha : A.natDegree ≤ d) : E.natDegree ≤ d := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  have h := congrArg (fun p : (L k)[X] => p.coeff j) o.num
  simp only [coeff_C_mul,coeff_map,coeff_add,coeff_eq_zero_of_natDegree_lt (ha.trans_lt hj),
    map_zero,mul_zero,zero_add] at h
  have hw : up (R k) «X» ≠ 0 := (map_ne_zero_iff _ (up_injective _)).mpr X_ne_zero
  exact (map_eq_zero_iff (stay (R k)) ((up_injective _).comp C_injective)).mp
    ((mul_eq_zero.mp h.symm).resolve_left hw)
end
section
open Koala29.Contact.Syl
variable {k : Type} [Field k] {A B E : (R k)[X]} {w : ℕ}
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
private def cross (A B : (R k)[X]) (a b : k) :=
  C («X»-C (Aster71.Plane.Cramer.incl k a))*taylor (C (Aster71.Plane.Cramer.incl k b)) A-«X»*taylor (C (Aster71.Plane.Cramer.incl k b)) B

private theorem shift (b a : Frozen k) (F : (R k)[X]) :
    (taylor (C b) F).map (taylorAlgHom a).toRingHom = moved a b F := by
  rw [map_taylor,moved_def]
  have h : (taylorAlgHom a).toRingHom (C b) = C b := taylor_C ..
  rw [h]

private theorem cross_at (A B : (R k)[X]) (a b : k) :
    (cross A B a b).map (taylorAlgHom (Aster71.Plane.Cramer.incl k a)).toRingHom =
      C «X» * moved (Aster71.Plane.Cramer.incl k a) (Aster71.Plane.Cramer.incl k b) A - «X» * moved (Aster71.Plane.Cramer.incl k a) (Aster71.Plane.Cramer.incl k b) B := by
  rw [cross,Polynomial.map_sub,Polynomial.map_mul,map_C,shift,Polynomial.map_mul,map_X,shift]
  have h : (taylorAlgHom (Aster71.Plane.Cramer.incl k a)).toRingHom («X»-C (Aster71.Plane.Cramer.incl k a))=«X» := taylor_X_sub_C _
  rw [h]

private theorem rex {K : Type} [Field K] (u a b z : K) (A B E T V : K[X])
    (h : C u*A=T + C z*E) (g : C u*B=V) :
    C u * (C a*A-«X»*B)=C a*T-«X»*V+C z*(C a*E) := by
  linear_combination C a * h - «X»*g

private theorem tilt (o : Orbit A B E w) (a b : k) :
    C o.u * (cross A B a b).map o.act =
      (cross A B a b).map (stay (R k)) +
        C (up (R k) «X»)*(C («X»-C (Aster71.Plane.Cramer.incl k a))*taylor (C (Aster71.Plane.Cramer.incl k b)) E).map (stay (R k)) := by
  let r := «X»-C (Aster71.Plane.Cramer.incl k a)
  have hr : o.act r = stay (R k) r := by unfold r;rw [map_sub,map_sub,o.vel,o.scalar]
  let y := stay (R k) (C (Aster71.Plane.Cramer.incl k b))
  have hE := congrArg (taylor y) o.num
  have hB := congrArg (taylor y) o.den
  rw [map_add,taylor_mul,taylor_mul,taylor_C,taylor_C] at hE
  rw [taylor_mul,taylor_C] at hB
  unfold cross
  rw [Polynomial.map_sub,Polynomial.map_mul,map_C,hr,map_taylor,o.scalar,
    Polynomial.map_mul,map_X,map_taylor,o.scalar,Polynomial.map_sub,
    Polynomial.map_mul,map_C,map_taylor,Polynomial.map_mul,map_X,map_taylor,
    Polynomial.map_mul,map_C,map_taylor]
  exact rex _ _ y _ _ _ _ _ _ hE hB

theorem Orbit.radial (o : Orbit A B E w) (a b : k) (n : ℕ)
    (hc : Koala29.Contact.Syl.ordinary (C «X» * moved (Aster71.Plane.Cramer.incl k a) (Aster71.Plane.Cramer.incl k b) A -
      «X» * moved (Aster71.Plane.Cramer.incl k a) (Aster71.Plane.Cramer.incl k b) B) (n+1)) :
    Koala29.Contact.Syl.ordinary (moved (Aster71.Plane.Cramer.incl k a) (Aster71.Plane.Cramer.incl k b) E) n := by
  intro j
  by_cases hj : j≤n
  · rw [←cross_at] at hc
    have h := hc j
    rw [coeff_map] at h
    have hd := (xd_taylor _ _ _).mp h
    let r := «X»-C (Aster71.Plane.Cramer.incl k a)
    let c := (cross A B a b).coeff j
    let z := (taylor (C (Aster71.Plane.Cramer.incl k b)) E).coeff j
    have ht := congrArg (fun F : (L k)[X] => F.coeff j) (tilt o a b)
    simp only [coeff_C_mul,coeff_map,coeff_add,stay,RingHom.comp_apply] at ht
    have hp : Pure o.act r := Pure.fixed (by
      unfold r
      change _ = stay (R k) _
      rw [map_sub,map_sub,o.vel,o.scalar])
    have hv : up (R k) (C c+«X»*C (r*z))=o.act c*o.u := by
      rw [map_add,map_mul,mul_comm (o.act c)]
      exact ht.symm
    have fw := Pure.retained o.lift (hp.pow _) hd o.unit hv
    have hr := (C_dvd_iff_dvd_coeff _ _).mp fw 1
    rw [coeff_add,coeff_C_of_ne_zero (by decide : 1≠0),zero_add,coeff_X_mul,coeff_C_zero,
      show n+1-j=n-j+1 by omega,pow_succ',mul_dvd_mul_iff_left (X_sub_C_ne_zero _)] at hr
    rw [←shift,coeff_map]
    exact (xd_taylor _ _ _).mpr hr
  rw [Nat.sub_eq_zero_of_le (le_of_not_ge hj),pow_zero]
  exact one_dvd _
end
section
open Koala29.Contact.Syl Tensor Finset
open MvPolynomial (degreeOf)
variable {k : Type} [Field k] [Infinite k] {A B : Form4 k}
    {E P : (R k)[X]} {U : R k} {w e d N : ℕ} {«Z» : k[X]}
    {ι : Type*} {I : Finset ι} {site value : ι → k} {μ : ι → ℕ}
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
theorem Track.protected (t : Track A B E w)
    (ha : degreeOf 2 A ≤ 1 ∧ degreeOf 3 A ≤ 1)
    (hb : degreeOf 2 B ≤ 1 ∧ degreeOf 3 B ≤ 1)
    (hB : polar k B = C U * P) (hu : U ≠ 0)
    (hh : (polar k A).natDegree ≤ d) (he : e ≠ 0) (hp : P.natDegree=e)
    (hf : P.IsPrimitive) (hn : IsRelPrime P E)
    (hr : resultant P (polar k A) e d ≠ 0)
    (hk : resultant P P.derivative e (e-1) ≠ 0)
    (hz : «Z» ≠ 0) (hi : Set.InjOn site ↑I) (hs : I.card ≤ 2*N)
    (ht : ∀i∈I,MvPolynomial.C («X»-C (site i))^(μ i) ∣ tube (site i) (value i) (law A B)) :
    ∃ q : R k, q ≠ 0 ∧ q ∣ resultant P (polar k A) e d ∧
      IsCoprime P.leadingCoeff q ∧ IsCoprime (resultant P P.derivative e (e-1)) q ∧
      IsCoprime U q ∧ IsCoprime («Z».map (Aster71.Plane.Cramer.incl k)) q ∧
      (I.filter fun i => eligible P U (Aster71.Plane.Cramer.incl k (site i)) (Aster71.Plane.Cramer.incl k (value i)) (μ i)).card ≤
        min q.natDegree (2*N) + e*w := by
  letI : Infinite (Frozen k) := Infinite.of_injective _ (Aster71.Plane.Cramer.incl k).injective
  obtain ⟨o⟩ := t.orbit ha hb
  have hd := o.dash hh
  have hv : resultant P E e d ≠ 0 := by
    rw [←hp]
    exact Koala29.Contact.resultant_ne_of_isRelPrime (by omega) hd hn
  have hS : Set.InjOn (fun i => Aster71.Plane.Cramer.incl k (site i)) ↑I :=
    fun _ hx _ hy h => hi hx hy ((Aster71.Plane.Cramer.incl k).injective h)
  have hz' : «Z».map (Aster71.Plane.Cramer.incl k) ≠ 0 := Polynomial.map_ne_zero hz
  rw [hB] at o
  have hm : ∀ i∈I,
      Koala29.Contact.Syl.ordinary (moved (Aster71.Plane.Cramer.incl k (site i)) (Aster71.Plane.Cramer.incl k (value i)) (polar k A)) (μ i-1) ∧
      (0<μ i → Koala29.Contact.Syl.ordinary (C «X» * moved (Aster71.Plane.Cramer.incl k (site i)) (Aster71.Plane.Cramer.incl k (value i)) (polar k A) -
        «X»*moved (Aster71.Plane.Cramer.incl k (site i)) (Aster71.Plane.Cramer.incl k (value i)) (C U * P)) (μ i+1)) ∧
      Koala29.Contact.Syl.ordinary (moved (Aster71.Plane.Cramer.incl k (site i)) (Aster71.Plane.Cramer.incl k (value i)) E) (μ i) := by
    intro i hI
    obtain ⟨h₀,_,h₁⟩ := center_contact_pow (ht i hI)
    rw [hB] at h₁
    have hc (h : 0<μ i) := h₁ h
    refine ⟨h₀,fun hx => by simpa [show μ i-1+2=μ i+1 by omega] using hc hx,?_⟩
    by_cases h : μ i=0
    · rw [h]
      exact ordinary_zero _
    apply o.radial
    simpa [show μ i-1+2=μ i+1 by omega] using hc (by omega)
  obtain ⟨q,hq,hr',hc,hk',hu',hx,hw⟩ :=
    tangent_toll (o.tangent «Z» d) hu he hp hf hh hd hr hv hk hz' (o.peak hu hr hv) hS
      (value:=fun i => Aster71.Plane.Cramer.incl k (value i)) hm
  refine ⟨q,hq,hr',hc,hk',hu',hx,?_⟩
  have hy := (card_filter_le I (fun i =>
    eligible P U (Aster71.Plane.Cramer.incl k (site i)) (Aster71.Plane.Cramer.incl k (value i)) (μ i))).trans hs
  omega
end
end
section
set_option backward.isDefEq.respectTransparency false
open Polynomial Filter
open scoped Classical
section
open Tensor Koala29.Contact.Syl Finset
variable {k : Type} [Field k] [Infinite k] {B : Form4 k} {T : Fin 4 → Fin 4 → k[X]} {w : ℕ}
    {ι : Type} {I : Finset ι} {site value : ι → k} {μ : ι → ℕ}
    {H : k[X][X]} {D A : (R k)[X]} {F : R k} {m N h p q : ℕ}
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
theorem Parts.paid (z : Parts I site value B w H D F) (g : Plucker B T w)
    (hb : MvPolynomial.degreeOf 2 B ≤ 1 ∧ MvPolynomial.degreeOf 3 B ≤ 1)
    (hi : Set.InjOn site ↑I) (hd : (liftPlane H).natDegree=p) (he : D.natDegree=q)
    (hl : 3≤p+q) (hc : gates I (fun i => Aster71.Plane.Cramer.incl k (site i)) (fun i => Aster71.Plane.Cramer.incl k (value i))
      μ A (polar k B))
    (ha : A.natDegree≤p+q+2) (hw : weighted A N ((p+q+2)*N+h))
    (hh : weighted (polar k B) N ((p+q+2)*N+h-N)) (hr : IsRelPrime A (polar k B))
    (ht : ∀j:ℕ, 0<j → j≤p+q → (j:Frozen k)≠0)
    (hf : 2≤p → IsRelPrime (liftPlane H) (liftPlane H).derivative)
    (hy : (q=1 ∨ p≤1) →
      (I.filter fun i => eligible (liftPlane H * D) F (Aster71.Plane.Cramer.incl k (site i)) (Aster71.Plane.Cramer.incl k (value i))
        (μ i)).card ≤ m+(p+q)*w) :
    Paid I μ p q N h m := by
  have hi' : Set.InjOn (fun i => Aster71.Plane.Cramer.incl k (site i)) ↑I :=
    fun _ hx _ hy hxy => hi hx hy ((Aster71.Plane.Cramer.incl k).injective hxy)
  rw [z.eq] at hc hh hr
  have hr' : IsRelPrime (liftPlane H) A :=
    fun L h₁ h₂ => hr h₂ (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h₁ D) (C F))
  obtain ⟨x,y,hx,hy',h₁,h₂⟩ := divide_weight z.hp.ne_zero z.hq.ne_zero z.hu hd he hh
  obtain ⟨a,ha'⟩ := records z.hp z.hq I (fun i => Aster71.Plane.Cramer.incl k (site i))
    (fun i => Aster71.Plane.Cramer.incl k (value i)) F
  have hp := z.d2
  rw [he] at hp
  refine ha'.collect hi' z.hp z.hq hd he z.hu (by omega) hc ha hw hr' ht hf hx h₁ h₂ hp hy ?_
  intro h₃ h₄
  subst p q
  exact z.top g hb hi ha' (ht 3 Dp (by omega)) h₃ h₄ (h₃ ▸ hx) (h₄ ▸ hy')

theorem Parts.protect (z : Parts I site value B w H D F) {A : Form4 k} {E : (R k)[X]}
    (t : Track A B E w)
    (ha : MvPolynomial.degreeOf 2 A ≤ 1 ∧ MvPolynomial.degreeOf 3 A ≤ 1)
    (hb : MvPolynomial.degreeOf 2 B ≤ 1 ∧ MvPolynomial.degreeOf 3 B ≤ 1)
    (hi : Set.InjOn site ↑I) (hd : (liftPlane H).natDegree=p) (he : D.natDegree=q)
    (hl : 3≤p+q) (hh : (polar k A).natDegree≤p+q+2)
    (hr : IsRelPrime (polar k A) (polar k B))
    (hcast : ((p+q:ℕ):Frozen k)≠0)
    (hk : IsRelPrime (liftPlane H * D) (liftPlane H * D).derivative)
    (hn : IsRelPrime (liftPlane H * D) E)
    {«Z» : k[X]} (hz : «Z»≠0) (hs : I.card≤2*N)
    (ht : ∀i∈I,MvPolynomial.C («X»-C (site i))^(μ i) ∣ tube (site i) (value i) (law A B)) :
    let P := liftPlane H * D
    ∃ f : R k, f ≠ 0 ∧ f ∣ resultant P (polar k A) (p+q) (p+q+2) ∧
      IsCoprime P.leadingCoeff f ∧ IsCoprime (resultant P P.derivative (p+q) (p+q-1)) f ∧
      IsCoprime F f ∧ IsCoprime («Z».map (Aster71.Plane.Cramer.incl k)) f ∧
      (I.filter fun i => eligible P F (Aster71.Plane.Cramer.incl k (site i)) (Aster71.Plane.Cramer.incl k (value i)) (μ i)).card ≤
        min f.natDegree (2*N) + (p+q)*w := by
  have hp : (liftPlane H * D).natDegree=p+q := by
    rw [natDegree_mul z.hp.ne_zero z.hq.ne_zero,hd,he]
  have hi' := (simple_axis (by omega : 2≤p+q) hp hcast hk).2.2
  rw [z.eq] at hr
  have hu := Koala29.Contact.resultant_ne_of_isRelPrime
    (by omega : 0<(liftPlane H*D).natDegree) hh (hr.symm.of_dvd_left (dvd_mul_left ..))
  rw [hp] at hu
  exact t.protected ha hb z.eq z.hu hh (by omega) hp (z.hp.mul z.hq) hn hu hi' hz hi hs ht
end
section
open Finset Lens Lens.Sieve Lens.Sieve.River
variable {k ι : Type} [Field k] [CharP k 2130706433] {Γ : Finset k} {g : k → Polynomial k}
  {S T : k → k} {I : Finset ι} {site value : ι → k} {μ : ι → ℕ}
  {A B : Form4 k} {e h D b L n m : ℕ}
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
structure Scene (Γ : Finset k) (g : k → Polynomial k) (S T : k → k) (I : Finset ι)
    (site value : ι → k) (A B : Form4 k) (μ : ι → ℕ) (e h : ℕ) : Prop where
  chart : Aster71.Plane.Cramer.Lens.Sieve.River.Chart Γ g S T A B e
  data : Data Γ g S T I site value (law A B) (e+2) 1 132162 μ
  cap : ∀D b L : ℕ, D+b*(e+2)+2*(e+2)*(L+b)≤148980 → Cuts Γ g S T (law A B) D b L
  hit : ∀z∈Γ,178305 ≤ (I.filter (fun i => (g z).eval (site i)=value i)).card
  low : 178305≤I.card
  high : I.card≤262144
  maxOrder : ∀i∈I, μ i≤e+2
  height : altitude 132162 (law A B) = 132162*(e+2)+h

theorem Scene.width (z : Scene Γ g S T I site value A B μ e h)
    (D b L n : ℕ) (hd : 2*b+e≤D) (hb : 1≤b) (hl : 1≤L) (hn : e+2≤n)
    (hc : D+D+b*(e+2)+2*(e+2)*(L+b)≤148980) :
    Window I μ (fun _ => n) (132162*(e+2)+h) (e+2) D b L (n*178305) := by
  rw [←z.height]
  exact z.data.window ⟨by omega,hb,hl,by omega,by omega⟩ (by omega) (by omega) (z.cap _ _ _ hc)
    (fun g hg => by
      rw [sum_const,smul_eq_mul,mul_comm n]
      exact Nat.mul_le_mul_right _ (z.hit g hg))
    (fun i hi => (z.maxOrder i hi).trans hn)

def charge (e D b L : ℕ) := size D b L - size (D-(e+2)) (b-1) (L-1)

theorem Scene.rich (z : Scene Γ g S T I site value A B μ e h)
    (hs : Supply A B (mesh I site D * mesh I site n) e L 132162 m)
    (j c : ℕ) (hj : 2*j+1≤b) (hb : b≤2130706433) (hd : 2*b+e≤D) (hl : 1≤L)
    (hn : e+2≤n) (hc : D+D+b*(e+2)+2*(e+2)*(L+b)≤148980)
    (hc' : D+j*e+b*(e+2)+2*(e+2)*(L+j+b)≤148980)
    (hgap : charge e (D+j*e) (b-j) (L+j) = charge e D b L + c) :
    Rich I μ (132162*(e+2)+h) (e+2) D b L n (j*(b-j-1)*(m*(L+1)^2))
      (c*(132162*D+(132162*(e+2)+h)+I.card*n+1-n*178305)) := by
  have hq := hs.current (D:=D) (B:=b) (j:=j) (R:=132162*D+altitude 132162 (law A B)+I.card*n)
    z.chart z.data hd hl (by omega) hj hb (z.cap _ _ _ hc')
  have hh : gap (e+2) 1 (D+j*e) (b-j) (L+j) = gap (e+2) 1 D b L + c := by
    unfold gap
    rw [size_eq (by omega),size_eq (by omega),size_eq (by omega),size_eq (by omega)]
    exact hgap
  rw [hh] at hq
  rw [←z.height]
  exact Lens.Sieve.River.rich z.data ⟨by omega,by omega,hl,by omega,by omega⟩
    (by omega) (by omega) (z.cap _ _ _ hc) z.hit
    (fun i hi => (z.maxOrder i hi).trans hn) z.low hq
end
end
section
open Finset Lens Tensor
open scoped Classical
variable {ι : Type} {I : Finset ι} {μ : ι → ℕ} {h:ℕ}
set_option maxHeartbeats 4700000
set_option maxRecDepth 19000
private theorem fee_bill6 (u:ℕ) (hu:u≤6) :
    fee 6 1152 320 11743 662 u ≤ 7307493412608*bill6 (u)+68174709525498 := by
  interval_cases u <;> decide +kernel

theorem stop_bill6 (hi : I.card≤262144) (hu:∀i∈I,μ i≤6)
    (hcost : (∑i∈I,bill6 (μ i)) ≤ 1453782+4*h)
    (hw : Window I μ (fun _ => 662) (132162*6+h) 6 1152 320 11743 (662*178305)) : False := by
  have ht := sum_le_sum (s:=I) fun i hi => fee_bill6 (μ i) (hu i hi)
  rw [sum_add_distrib,←mul_sum,sum_const,smul_eq_mul] at ht
  norm_num [Window,weight,size] at hw
  omega

private theorem fee_twin6 (u:ℕ) (hu:u≤6) :
    fee 6 863 288 11839 443 u ≤ 11524673792304*(u-2)+33017388527703 := by
  interval_cases u <;> decide +kernel

theorem stop_twin6 (hi : I.card≤262144) (hu:∀i∈I,μ i≤6)
    (hcost : (∑i∈I,(μ i-2)) ≤ 528648+2*h)
    (hw : Window I μ (fun _ => 443) (132162*6+h) 6 863 288 11839 (443*178305)) : False := by
  have ht := sum_le_sum (s:=I) fun i hi => fee_twin6 (μ i) (hu i hi)
  rw [sum_add_distrib,←mul_sum,sum_const,smul_eq_mul] at ht
  norm_num [Window,weight,size] at hw
  omega

private theorem fee_stamp6 (u:ℕ) (hu:u≤6) :
    fee 6 252 90 12238 123 u ≤ 212971011768*stamp6 (u)+1645735782784 := by
  interval_cases u <;> decide +kernel

theorem stop_stamp6 (hi : I.card≤262144) (hu:∀i∈I,μ i≤6)
    (hcost : (∑i∈I,stamp6 (μ i)) ≤ 3964860+10*h)
    (hw : Window I μ (fun _ => 123) (132162*6+h) 6 252 90 12238 (123*178305)) : False := by
  have ht := sum_le_sum (s:=I) fun i hi => fee_stamp6 (μ i) (hu i hi)
  rw [sum_add_distrib,←mul_sum,sum_const,smul_eq_mul] at ht
  norm_num [Window,weight,size] at hw
  omega

private theorem fee_bill7 (u:ℕ) (hu:u≤7) :
    fee 7 313 154 10365 120 u ≤ 77208677700*bill7 (u)+3635158608872 := by
  interval_cases u <;> decide +kernel

theorem stop_bill7 (hi : I.card≤262144) (hu:∀i∈I,μ i≤7)
    (hcost : (∑i∈I,bill7 (μ i)) ≤ 4000376+9*h)
    (hw : Window I μ (fun _ => 120) (132162*7+h) 7 313 154 10365 (120*178305)) : False := by
  have ht := sum_le_sum (s:=I) fun i hi => fee_bill7 (μ i) (hu i hi)
  rw [sum_add_distrib,←mul_sum,sum_const,smul_eq_mul] at ht
  norm_num [Window,weight,size] at hw
  omega

private theorem fee_twin7 (u:ℕ) (hu:u≤7) :
    fee 7 377 174 10326 151 u ≤ 918372115188*(u-3)+5640396545809 := by
  interval_cases u <;> decide +kernel

theorem stop_twin7 (hi : I.card≤262144) (hu:∀i∈I,μ i≤7)
    (hcost : (∑i∈I,(μ i-3)) ≤ 528648+2*h)
    (hw : Window I μ (fun _ => 151) (132162*7+h) 7 377 174 10326 (151*178305)) : False := by
  have ht := sum_le_sum (s:=I) fun i hi => fee_twin7 (μ i) (hu i hi)
  rw [sum_add_distrib,←mul_sum,sum_const,smul_eq_mul] at ht
  norm_num [Window,weight,size] at hw
  omega

private theorem fee_stamp7 (u:ℕ) (hu:u≤7) :
    fee 7 129 61 10531 52 u ≤ 17047849444*stamp7 (u)+583063395315 := by
  interval_cases u <;> decide +kernel

theorem stop_stamp7 (hi : I.card≤262144) (hu:∀i∈I,μ i≤7)
    (hcost : (∑i∈I,stamp7 (μ i)) ≤ 4625670+11*h)
    (hw : Window I μ (fun _ => 52) (132162*7+h) 7 129 61 10531 (52*178305)) : False := by
  have ht := sum_le_sum (s:=I) fun i hi => fee_stamp7 (μ i) (hu i hi)
  rw [sum_add_distrib,←mul_sum,sum_const,smul_eq_mul] at ht
  norm_num [Window,weight,size] at hw
  omega

end
section
open Polynomial Filter
open scoped Classical
open Finset Lens Lens.Sieve.River
variable {ι : Type} {I : Finset ι} {μ : ι → ℕ} {h m : ℕ}
set_option maxHeartbeats 6500000
set_option maxRecDepth 10000
section
private def card61 : RateCard := ⟨75051087702981518,10121384391882812,33687402716096288,0,7676282270788942,8421845514704505⟩
private def floor61 (u : ℕ) : ℕ := [0,0,10121384391882812,30364153175648436,80149683677238171,128981259202843430,177143079041163620].getD u 0

private theorem tested61 : Check card61 3 1 floor61 := by
  decide +kernel

private theorem bounded61 (u : ℕ) (hu : u≤3+1+2) :
    1750*fee 6 795 241 11921 425 u + 136981*fee 6 122 43 12320 62 u ≤
      floor61 u + 169744689023655409 := by
  interval_cases u <;> decide +kernel

theorem paid61 (hi : I.card≤262144) (hu : ∀i∈I,μ i≤6)
    (hz : Paid I μ 3 1 132162 h m)
    (hw : Window I μ (fun _ => 425) (132162*6+h) 6 795 241 11921 (425*178305))
    (hr : Rich I μ (132162*6+h) 6 122 43 12320 62 (15*(43-15-1)*(m*(12320+1)^2))
      (133258200*(132162*122+(132162*6+h)+I.card*62+1-62*178305))) : False := by
  have ht := hz.dual (F:=fee 6 795 241 11921 425) (G:=fee 6 122 43 12320 62) hu
    (by decide +kernel : card61.valid 3 1) tested61 bounded61
  norm_num [RateCard.cap,card61] at ht
  norm_num [Window,weight,size] at hw
  norm_num [Rich,weight,size] at hr
  omega
end
section
private def card62 : RateCard := ⟨71364265057211128,26761599396454172,17841066264302782,0,0,0⟩
private def floor62 (u : ℕ) : ℕ := [0,0,17841066264302782,35682132528605564,89205331321513908,142728530114422254,196251728907330600].getD u 0

private theorem tested62 : Check card62 2 2 floor62 := by
  decide +kernel

private theorem bounded62 (u : ℕ) (hu : u≤2+2+2) :
    5309*fee 6 795 241 11921 425 u + 0*fee 6 122 43 12320 62 u ≤
      floor62 u + 168166014843572456 := by
  interval_cases u <;> decide +kernel

theorem paid62 (hi : I.card≤262144) (hu : ∀i∈I,μ i≤6)
    (hz : Paid I μ 2 2 132162 h m)
    (hw : Window I μ (fun _ => 425) (132162*6+h) 6 795 241 11921 (425*178305)) : False := by
  have ht := hz.dual (F:=fee 6 795 241 11921 425) (G:=fee 6 122 43 12320 62) hu
    (by decide +kernel : card62.valid 2 2) tested62 bounded62
  norm_num [RateCard.cap,card62] at ht
  norm_num [Window,weight,size] at hw
  omega
end
section
private def card63 : RateCard := ⟨56660204597623944,0,9443367432937324,9443367432937324,0,7082524859341185⟩
private def floor63 (u : ℕ) : ℕ := [0,9443367432937324,18886734865874648,47216837164686620,92072831755777101,141650511494059860,198310716091683804].getD u 0

private theorem tested63 : Check card63 1 3 floor63 := by
  decide +kernel

private theorem bounded63 (u : ℕ) (hu : u≤1+3+2) :
    2316*fee 6 795 241 11921 425 u + 115197*fee 6 122 43 12320 62 u ≤
      floor63 u + 159010035054637434 := by
  interval_cases u <;> decide +kernel

theorem paid63 (hi : I.card≤262144) (hu : ∀i∈I,μ i≤6)
    (hz : Paid I μ 1 3 132162 h m)
    (hw : Window I μ (fun _ => 425) (132162*6+h) 6 795 241 11921 (425*178305))
    (hr : Rich I μ (132162*6+h) 6 122 43 12320 62 (15*(43-15-1)*(m*(12320+1)^2))
      (133258200*(132162*122+(132162*6+h)+I.card*62+1-62*178305))) : False := by
  have ht := hz.dual (F:=fee 6 795 241 11921 425) (G:=fee 6 122 43 12320 62) hu
    (by decide +kernel : card63.valid 1 3) tested63 bounded63
  norm_num [RateCard.cap,card63] at ht
  norm_num [Window,weight,size] at hw
  norm_num [Rich,weight,size] at hr
  omega
end
section
private def card64 : RateCard := ⟨65301279765614016,0,8162659970701752,0,0,8162638028337825⟩
private def floor64 (u : ℕ) : ℕ := [0,8162659970701752,16325319941403504,40813299853508760,89789237735355345,138765219501929784,195903839296842048].getD u 0

private theorem tested64 : Check card64 0 4 floor64 := by
  decide +kernel

private theorem bounded64 (u : ℕ) (hu : u≤0+4+2) :
    1860*fee 6 795 241 11921 425 u + 132765*fee 6 122 43 12320 62 u ≤
      floor64 u + 160360133393505291 := by
  interval_cases u <;> decide +kernel

theorem paid64 (hi : I.card≤262144) (hu : ∀i∈I,μ i≤6)
    (hz : Paid I μ 0 4 132162 h m)
    (hw : Window I μ (fun _ => 425) (132162*6+h) 6 795 241 11921 (425*178305))
    (hr : Rich I μ (132162*6+h) 6 122 43 12320 62 (15*(43-15-1)*(m*(12320+1)^2))
      (133258200*(132162*122+(132162*6+h)+I.card*62+1-62*178305))) : False := by
  have ht := hz.dual (F:=fee 6 795 241 11921 425) (G:=fee 6 122 43 12320 62) hu
    (by decide +kernel : card64.valid 0 4) tested64 bounded64
  norm_num [RateCard.cap,card64] at ht
  norm_num [Window,weight,size] at hw
  norm_num [Rich,weight,size] at hr
  omega
end
section
private def card71 : RateCard := ⟨22901830131339612,3812096977329852,11450915065669806,0,0,2290183013133961⟩
private def floor71 (u : ℕ) : ℕ := [0,0,3812096977329852,11436290931989556,22887205997659362,40425776920112731,57225327060988530,80097908924967642].getD u 0

private theorem tested71 : Check card71 4 1 floor71 := by
  decide +kernel

private theorem bounded71 (u : ℕ) (hu : u≤4+1+2) :
    26030*fee 7 363 179 10321 137 u + 47438*fee 7 97 46 10546 37 u ≤
      floor71 u + 142585661414039640 := by
  interval_cases u <;> decide +kernel

theorem paid71 (hi : I.card≤262144) (hu : ∀i∈I,μ i≤7)
    (hz : Paid I μ 4 1 132162 h m)
    (hw : Window I μ (fun _ => 137) (132162*7+h) 7 363 179 10321 (137*178305))
    (hr : Rich I μ (132162*7+h) 7 97 46 10546 37 (14*(46-14-1)*(m*(10546+1)^2))
      (140158508*(132162*97+(132162*7+h)+I.card*37+1-37*178305))) : False := by
  have ht := hz.dual (F:=fee 7 363 179 10321 137) (G:=fee 7 97 46 10546 37) hu
    (by decide +kernel : card71.valid 4 1) tested71 bounded71
  norm_num [RateCard.cap,card71] at ht
  norm_num [Window,weight,size] at hw
  norm_num [Rich,weight,size] at hr
  omega
end
section
private def card72 : RateCard := ⟨22358852719952584,3844033165839599,5589713179988146,0,0,0⟩
private def floor72 (u : ℕ) : ℕ := [0,0,3844033165839599,9433746345827745,17121812677506943,33890952217471381,51012764894978324,67781904434942762].getD u 0

private theorem tested72 : Check card72 3 2 floor72 := by
  decide +kernel

private theorem bounded72 (u : ℕ) (hu : u≤3+2+2) :
    29299*fee 7 363 179 10321 137 u + 0*fee 7 97 46 10546 37 u ≤
      floor72 u + 148369326905768941 := by
  interval_cases u <;> decide +kernel

theorem paid72 (hi : I.card≤262144) (hu : ∀i∈I,μ i≤7)
    (hz : Paid I μ 3 2 132162 h m)
    (hw : Window I μ (fun _ => 137) (132162*7+h) 7 363 179 10321 (137*178305)) : False := by
  have ht := hz.dual (F:=fee 7 363 179 10321 137) (G:=fee 7 97 46 10546 37) hu
    (by decide +kernel : card72.valid 3 2) tested72 bounded72
  norm_num [RateCard.cap,card72] at ht
  norm_num [Window,weight,size] at hw
  omega
end
section
private def card73 : RateCard := ⟨20546175213008328,8560906338753471,3424362535501388,0,0,0⟩
private def floor73 (u : ℕ) : ℕ := [0,0,3424362535501388,6848725071002776,17121812677506940,34243625355013880,51365438032520820,68487250710027762].getD u 0

private theorem tested73 : Check card73 2 3 floor73 := by
  decide +kernel

private theorem bounded73 (u : ℕ) (hu : u≤2+3+2) :
    29299*fee 7 363 179 10321 137 u + 0*fee 7 97 46 10546 37 u ≤
      floor73 u + 148016560487205276 := by
  interval_cases u <;> decide +kernel

theorem paid73 (hi : I.card≤262144) (hu : ∀i∈I,μ i≤7)
    (hz : Paid I μ 2 3 132162 h m)
    (hw : Window I μ (fun _ => 137) (132162*7+h) 7 363 179 10321 (137*178305)) : False := by
  have ht := hz.dual (F:=fee 7 363 179 10321 137) (G:=fee 7 97 46 10546 37) hu
    (by decide +kernel : card73.valid 2 3) tested73 bounded73
  norm_num [RateCard.cap,card73] at ht
  norm_num [Window,weight,size] at hw
  omega
end
section
private def card74 : RateCard := ⟨20228141675860594,0,2528517709482574,2889734525122942,0,2022792242164694⟩
private def floor74 (u : ℕ) : ℕ := [0,2528517709482574,5057035418965148,12642588547412870,24201526647904638,41756641962605144,60323208211941412,80912566703442372].getD u 0

private theorem tested74 : Check card74 1 4 floor74 := by
  decide +kernel

private theorem bounded74 (u : ℕ) (hu : u≤1+4+2) :
    26412*fee 7 363 179 10321 137 u + 41899*fee 7 97 46 10546 37 u ≤
      floor74 u + 141168885795245733 := by
  interval_cases u <;> decide +kernel

theorem paid74 (hi : I.card≤262144) (hu : ∀i∈I,μ i≤7)
    (hz : Paid I μ 1 4 132162 h m)
    (hw : Window I μ (fun _ => 137) (132162*7+h) 7 363 179 10321 (137*178305))
    (hr : Rich I μ (132162*7+h) 7 97 46 10546 37 (14*(46-14-1)*(m*(10546+1)^2))
      (140158508*(132162*97+(132162*7+h)+I.card*37+1-37*178305))) : False := by
  have ht := hz.dual (F:=fee 7 363 179 10321 137) (G:=fee 7 97 46 10546 37) hu
    (by decide +kernel : card74.valid 1 4) tested74 bounded74
  norm_num [RateCard.cap,card74] at ht
  norm_num [Window,weight,size] at hw
  norm_num [Rich,weight,size] at hr
  omega
end
section
private def card75 : RateCard := ⟨21930734851385980,0,2193073485138598,0,0,2193068101686756⟩
private def floor75 (u : ℕ) : ℕ := [0,2193073485138598,4386146970277196,10965367425692990,21930734851385980,39475317349042922,57019910613603548,76757571979850930].getD u 0

private theorem tested75 : Check card75 0 5 floor75 := by
  decide +kernel

private theorem bounded75 (u : ℕ) (hu : u≤0+5+2) :
    26169*fee 7 363 179 10321 137 u + 45426*fee 7 97 46 10546 37 u ≤
      floor75 u + 143506373271538294 := by
  interval_cases u <;> decide +kernel

theorem paid75 (hi : I.card≤262144) (hu : ∀i∈I,μ i≤7)
    (hz : Paid I μ 0 5 132162 h m)
    (hw : Window I μ (fun _ => 137) (132162*7+h) 7 363 179 10321 (137*178305))
    (hr : Rich I μ (132162*7+h) 7 97 46 10546 37 (14*(46-14-1)*(m*(10546+1)^2))
      (140158508*(132162*97+(132162*7+h)+I.card*37+1-37*178305))) : False := by
  have ht := hz.dual (F:=fee 7 363 179 10321 137) (G:=fee 7 97 46 10546 37) hu
    (by decide +kernel : card75.valid 0 5) tested75 bounded75
  norm_num [RateCard.cap,card75] at ht
  norm_num [Window,weight,size] at hw
  norm_num [Rich,weight,size] at hr
  omega
end
end
section
set_option backward.isDefEq.respectTransparency false
open Polynomial Filter
open scoped Classical
open Finset Lens Lens.Sieve Lens.Sieve.River
variable {k ι : Type} [Field k] [CharP k 2130706433] {Γ : Finset k} {g : k → Polynomial k}
  {S T : k → k} {I : Finset ι} {site value : ι → k} {μ : ι → ℕ}
  {A B : Form4 k} {e h D b L n m : ℕ}
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
def lock (I : Finset ι) (site : ι → k) (e : ℕ) :=
  if e=4 then mesh I site 122 * mesh I site 62 else mesh I site 97 * mesh I site 37

def slots (e : ℕ) := if e=4 then 12320 else 10546

theorem Scene.no {p q : ℕ} (z : Scene Γ g S T I site value A B μ e h)
    (he : 4≤e) (he' : e≤5) (hpos : q≠0) (hp : p+q=e)
    (hz : Paid I μ p q 132162 h m)
    (hSup : (q=1 ∨ p≤1) → Supply A B (lock I site e) e (slots e) 132162 m) : False := by
  interval_cases e
  · have hw := z.width 795 241 11921 425 Dp Dp Dp Dp Dp
    have hr (hx : q=1 ∨ p≤1) :
        Rich I μ (132162*6+h) 6 122 43 12320 62 (15*(43-15-1)*(m*(12320+1)^2))
          (133258200*(132162*122+(132162*6+h)+I.card*62+1-62*178305)) := by
      exact z.rich (D:=122) (b:=43) (n:=62) (L:=12320) (hSup hx)
        15 133258200 Dp Dp Dp Dp Dp
        Dp Dp (by decide +kernel)
    have hq : q≤4 := by omega
    have hl : 1≤q := by omega
    interval_cases q
    · have hh : p=3 := by omega
      subst p
      exact paid61 z.high z.maxOrder hz hw (hr Dp)
    · have hh : p=2 := by omega
      subst p
      exact paid62 z.high z.maxOrder hz hw
    · have hh : p=1 := by omega
      subst p
      exact paid63 z.high z.maxOrder hz hw (hr Dp)
    · have hh : p=0 := by omega
      subst p
      exact paid64 z.high z.maxOrder hz hw (hr Dp)
  · have hw := z.width 363 179 10321 137 Dp Dp Dp Dp Dp
    have hr (hx : q=1 ∨ p≤1) :
        Rich I μ (132162*7+h) 7 97 46 10546 37 (14*(46-14-1)*(m*(10546+1)^2))
          (140158508*(132162*97+(132162*7+h)+I.card*37+1-37*178305)) := by
      exact z.rich (D:=97) (b:=46) (n:=37) (L:=10546) (hSup hx)
        14 140158508 Dp Dp Dp Dp Dp
        Dp Dp (by decide +kernel)
    have hq : q≤5 := by omega
    have hl : 1≤q := by omega
    interval_cases q
    · have hh : p=4 := by omega
      subst p
      exact paid71 z.high z.maxOrder hz hw (hr Dp)
    · have hh : p=3 := by omega
      subst p
      exact paid72 z.high z.maxOrder hz hw
    · have hh : p=2 := by omega
      subst p
      exact paid73 z.high z.maxOrder hz hw
    · have hh : p=1 := by omega
      subst p
      exact paid74 z.high z.maxOrder hz hw (hr Dp)
    · have hh : p=0 := by omega
      subst p
      exact paid75 z.high z.maxOrder hz hw (hr Dp)
end
section
open Polynomial Tensor Koala29.Contact.Syl
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
def Grant (A B : Form4 k) (I : Finset ι) (site : ι → k) (e : ℕ) : Prop :=
  ∀ (P : (R k)[X]) (F f : R k), f≠0 → e≠0 → P.natDegree=e → polar k B=C F*P →
    (polar k A).natDegree≤e+2 → f ∣ resultant P (polar k A) e (e+2) →
    IsCoprime P.leadingCoeff f → IsCoprime (resultant P P.derivative e (e-1)) f →
    IsCoprime F f → IsCoprime ((lock I site e).map (Aster71.Plane.Cramer.incl k)) f →
    Supply A B (lock I site e) e (slots e) 132162 (min f.natDegree (2*132162))

variable [Infinite k] {W : Fin 4 → Fin 4 → k[X]} {w : ℕ} {E D : (R k)[X]} {F : R k}
  {H : k[X][X]}

theorem Scene.exclude (z : Scene Γ g S T I site value A B μ e h)
    (he : 4≤e) (he' : e≤5) (hB : (polar k B).natDegree=e)
    (hwt : weighted (polar k A) 132162 (altitude 132162 (law A B)) ∧
      weighted (polar k B) 132162 (altitude 132162 (law A B)-132162))
    (hr : IsRelPrime A B) (hg : Grant A B I site e)
    (hp : Plucker B W w) (t : Track A B E w)
    (parts : Parts I site value B w H D F)
    (hf : 2≤(liftPlane H).natDegree → IsRelPrime (liftPlane H) (liftPlane H).derivative)
    (hc : D.natDegree=1 ∨ (liftPlane H).natDegree≤1 →
      IsRelPrime (liftPlane H * D) (liftPlane H * D).derivative ∧ IsRelPrime (liftPlane H * D) E) :
    False := by
  have hd : (liftPlane H).natDegree+D.natDegree=e := by
    rwa [parts.eq,natDegree_C_mul parts.hu,natDegree_mul parts.hp.ne_zero parts.hq.ne_zero] at hB
  have hj := z.data.inj
  have ha : (polar k A).natDegree≤e+2 := by rw [polar_natDegree];exact z.chart.y
  have h₁ := polar_prime hr
  have h₂ := z.data.lower
  have hh := z.height
  rw [mul_comm 132162] at hh
  obtain ⟨hx,hy⟩ := hwt
  rw [hh] at hx hy
  have go (m : ℕ)
      (h₄ : D.natDegree=1 ∨ (liftPlane H).natDegree≤1 →
        (I.filter fun i => eligible (liftPlane H * D) F (Aster71.Plane.Cramer.incl k (site i)) (Aster71.Plane.Cramer.incl k (value i))
          (μ i)).card ≤ m+e*w)
      (h₅ : D.natDegree=1 ∨ (liftPlane H).natDegree≤1 →
        Supply A B (lock I site e) e (slots e) 132162 m) : False := by
    refine z.no he he' parts.hpos hd ?_ h₅
    refine parts.paid hp z.chart.n hj rfl rfl (by omega)
      (fun i hI => center_contact_pow (h₂ i hI))
      (by rw [hd];exact ha) (by rw [hd];exact hx) (by rw [hd];exact hy) h₁
      (fun j hl hu => small_degree hl (by omega)) hf ?_
    rw [hd]
    exact h₄
  by_cases h₃ : D.natDegree=1 ∨ (liftPlane H).natDegree≤1
  · have hz : lock I site e ≠ 0 := by
      unfold lock
      split <;> exact mul_ne_zero (mesh_ne _ _ _) (mesh_ne _ _ _)
    have ht := parts.protect t z.chart.m z.chart.n hj rfl rfl (by omega) (by rw [hd]; exact ha)
      h₁ (small_degree (by omega) (by omega)) (hc h₃).1 (hc h₃).2 hz
      (z.high.trans (by decide : 262144≤2*132162)) h₂
    rw [hd] at ht
    obtain ⟨f,hf,hq,hl,hk,hU,hZ,hh⟩ := ht
    have hy' : (liftPlane H * D).natDegree=e := by
      rw [natDegree_mul parts.hp.ne_zero parts.hq.ne_zero,hd]
    exact go _ (fun _ => hh) (fun _ => hg _ _ f hf (by omega) hy' parts.eq ha hq hl hk hU hZ)
  exact go 0 (fun h => (h₃ h).elim) (fun h => (h₃ h).elim)
end
end
end Aster71.Plane.Cramer.Flux
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
section
set_option backward.isDefEq.respectTransparency true
open Polynomial Finset Cramer Cramer.Flux
open MvPolynomial (degreeOf)
open scoped Classical
variable {k ι : Type} [Field k] [CharP k 2130706433] [Infinite k]
    {Γ : Finset k} {g : k → k[X]} {S T : k → k} {I : Finset ι} {site value : ι → k}
    {A B : Form k} {e w : ℕ} {W : Fin 4 → Fin 4 → k[X]}
    {H : k[X][X]} {D E : (Flux.R k)[X]} {F : Flux.R k}
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000
theorem Firm.square_low (h : Firm Γ g S T I site value A B)
    (he : 4≤e) (he' : e≤5) (hd : e+2=max (degreeOf 1 A) (degreeOf 1 B+1))
    (hB : (polar k B).natDegree=e)
    {P:(Flux.R k)[X]} (hp:P∣polar k B) (hf:P.IsPrimitive) :
    IsRelPrime P P.derivative := by
  by_contra hn
  have hn' := (map_ne_zero_iff _ (polar_injective k)).mpr h.live
  obtain ⟨U,hU,h₀,h₁,h₂⟩ := Tensor.double_divisor hn' hp hf
    (fun j hj hj' => Tensor.small_degree hj (by omega)) hn
  obtain ⟨μ,hμ⟩ := tube_powers site value (law_ne (A:=A) h.live)
  have hl : degreeOf 1 B+2≤e+2 := by rw [←polar_natDegree,hB]
  have ht : Lens.Sieve.River.Chart Γ g S T A B e :=
    ⟨⟨h.num.2,h.den.2,by omega,by omega⟩,h.equation,h.reg⟩
  have hμ' := (radial_budget (μ:=μ) h.reduced h.live hd hB le_rfl h.sites
    (fun i _ => (hμ i).1) 132162).1
  have hh : (e+2)*132162≤altitude 132162 (law A B) := hd ▸ law_altitude A h.live 132162
  rw [mul_comm] at hh
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hh
  obtain ⟨q,_⟩ := h.sieve_data hd hμ
  have hw : Lens.Sieve.Data Γ g S T I site value (law A B) (e+2) 1 132162 μ :=
    ⟨q.ne,Lens.law_slope h.num.2 h.den.2 h.live hd hl,q.velocity,q.fst,q.snd,
     q.lower,q.upper,q.inj,h.degrees,q.zero⟩
  have hi : 178305≤I.card := by
    have := h.large
    obtain ⟨z,hz⟩ := Finset.card_pos.mp (by omega : 0<Γ.card)
    exact (h.hits z hz).trans (Finset.card_filter_le ..)
  have z : Flux.Scene Γ g S T I site value A B μ e r :=
    ⟨ht,hw,Lens.Sieve.River.cuts_of_firm h hd,h.hits,hi,h.size,hμ',hr⟩

  have ha : (polar k A).natDegree≤e+2 := by rw [polar_natDegree];omega
  obtain ⟨w₀,w₁⟩ := polar_weights A B 132162
  have hs : Set.InjOn (fun i => Aster71.Plane.Cramer.incl k (site i)) ↑I :=
    fun _ ha _ hb hxy => h.sites ha hb ((Aster71.Plane.Cramer.incl k).injective hxy)
  have hh' : (e+2)*132162≤altitude 132162 (law A B) := by rw [mul_comm];exact hh
  interval_cases e
  · have hc := Tensor.recast6 (value:=fun i => Aster71.Plane.Cramer.incl k (value i)) ha hB (polar_prime h.reduced) w₀ w₁ hh'
      (fun j hj hj' => Tensor.small_degree hj (by omega)) hU h₂ hs
      (fun i _ => center_contact_pow (hμ i).1) hμ' h.frozen_samples h.size
    rw [hr] at hc
    rcases hc with hc|hc|hc
    · have hwide := z.width 1152 320 11743 662 Dp Dp Dp Dp Dp
      exact stop_bill6 h.size hμ' (by omega) hwide
    · have hwide := z.width 863 288 11839 443 Dp Dp Dp Dp Dp
      exact stop_twin6 h.size hμ' (by omega) hwide
    · have hwide := z.width 252 90 12238 123 Dp Dp Dp Dp Dp
      exact stop_stamp6 h.size hμ' (by omega) hwide
  · have hc := Tensor.recast7 (value:=fun i => Aster71.Plane.Cramer.incl k (value i)) ha hB (polar_prime h.reduced) w₀ w₁ hh'
      (fun j hj hj' => Tensor.small_degree hj (by omega)) hU h₂ hs
      (fun i _ => center_contact_pow (hμ i).1) hμ' h.frozen_samples h.size
    rw [hr] at hc
    rcases hc with hc|hc|hc
    · have hwide := z.width 313 154 10365 120 Dp Dp Dp Dp Dp
      exact stop_bill7 h.size hμ' (by omega) hwide
    · have hwide := z.width 377 174 10326 151 Dp Dp Dp Dp Dp
      exact stop_twin7 h.size hμ' (by omega) hwide
    · have hwide := z.width 129 61 10531 52 Dp Dp Dp Dp Dp
      exact stop_stamp7 h.size hμ' (by omega) hwide
end
section
set_option backward.isDefEq.respectTransparency false
open Polynomial Finset Cramer Euler.Simple
open MvPolynomial (degreeOf)
open scoped Classical
variable {k K : Type} [Field k] [Field K]
variable {A B P Q β R : Form k}
variable {α : Type} {Γ : Finset k} {g : k → k[X]} {S T : k → k}
    {I : Finset α} {site value : α → k} {δ d e H N : ℕ} {μ : α → ℕ}
local notation "mc" => MvPolynomial.C
open Tensor (fixedPlane)
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
private theorem divisor_simple {D L : (Frozen k)[X][X]} (h : IsRelPrime D D.derivative)
    (hd : L ∣ D) : IsRelPrime L L.derivative := by
  intro t ht ht'
  apply h (ht.trans hd)
  obtain ⟨q,hq⟩:=hd
  rw [hq,derivative_mul]
  exact dvd_add (dvd_mul_of_dvd_left ht' _) (dvd_mul_of_dvd_left ht _)

variable [Infinite k] [CharP k 2130706433] {P₀ : k[X][X]} {U : (Frozen k)[X]}

theorem Firm.no_channel (h : Firm Γ g S T I site value A B)
    (hd : d=max (degreeOf 1 A) (degreeOf 1 B+1))
    (he : (4≤e ∧ e≤6 ∧ d=e+1) ∨ (d=7 ∧ e=5) ∨ (d=6 ∧ e=4))
    (hp : (fixedPlane k P₀).natDegree=e) (hB : polar k B=C U * fixedPlane k P₀)
    (hn : IsRelPrime (fixedPlane k P₀) (Tensor.angular k A B e))
    (hk : IsRelPrime (fixedPlane k P₀) (fixedPlane k P₀).derivative) : False := by
  have hU : U≠0 := by
    have hv := (map_ne_zero_iff _ (polar_injective k)).mpr h.live
    rw [hB] at hv
    exact fun h => hv (by rw [h,map_zero,zero_mul])
  rcases he with ⟨hl,hh,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · obtain ⟨β,R,hpure,hdiv⟩:=h.channel hd hl hh hp hB hU
    apply h.no_iron hd hl hh hpure
    · intro t ht ht'
      exact hn (ht.trans hdiv) ht'
    · exact divisor_simple (k:=k) hk hdiv
  · obtain ⟨β,R,hpure,_⟩:=h.channel_lens hd Dp Dp hp hB hU
    obtain ⟨hf,hf',hm⟩:=Tensor.simple_axis (by decide : 2≤5) hp
      (Tensor.small_degree Dp Dp) hk
    have ha : (polar k A).natDegree≤7 := by rw [polar_natDegree];omega
    have hr := Koala29.Contact.resultant_ne_of_isRelPrime
      (by omega : 0<(fixedPlane k P₀).natDegree) ha
      ((polar_prime h.reduced).symm.of_dvd_left (by rw [hB];exact dvd_mul_left ..))
    rw [hp] at hr
    obtain ⟨μ,hμ⟩ := tube_powers site value (law_ne (A:=A) h.live)
    exact Lens.Sieve.River.end_seven h hd hμ hpure hp hf hB hn hf' hr hm hU
  obtain ⟨β,R,hpure,_⟩:=h.channel_lens hd Dp Dp hp hB hU
  obtain ⟨hf,hf',hm⟩:=Tensor.simple_axis (by decide : 2≤4) hp
    (Tensor.small_degree Dp Dp) hk
  have ha : (polar k A).natDegree≤6 := by rw [polar_natDegree];omega
  have hr := Koala29.Contact.resultant_ne_of_isRelPrime
    (by omega : 0<(fixedPlane k P₀).natDegree) ha
    ((polar_prime h.reduced).symm.of_dvd_left (by rw [hB];exact dvd_mul_left ..))
  rw [hp] at hr
  obtain ⟨μ,hμ⟩ := tube_powers site value (law_ne (A:=A) h.live)
  exact Lens.Sieve.River.end_six h hd hμ hpure hp hf hB hn hf' hr hm hU

end
section
set_option backward.isDefEq.respectTransparency true
open Polynomial Finset Freeze Cramer Cramer.Sieve Cramer.Sieve.River
open MvPolynomial (degreeOf)
open scoped Classical
open Tensor (fixedPlane angular)
open Origin
open Euler.Simple (applyTo)
variable {k : Type} [Field k] [CharP k 2130706433] [Infinite k]
variable {κ : Type} {Γ : Finset k} {g : k → Polynomial k} {S T : k → k}
    {I : Finset κ} {site value : κ → k} {A B : Form k} {d e : ℕ}
    {P₀ : k[X][X]} {U : (Frozen k)[X]} {L : (Frozen k)[X][X]}
set_option maxHeartbeats 2700000
set_option maxRecDepth 25000
private theorem angular_step {R:Type} [CommRing R] [IsDomain R] {a b u v «Y» L:R}
    (hy:«Y»≠0) (h:u*«Y»*b-v*«Y»*a=0) : a*(v*L)-b*(u*L)=0 := by
  apply mul_left_cancel₀ hy
  linear_combination -L*h

theorem Firm.angular_ne (h : Firm Γ g S T I site value A B)
    (hp : (fixedPlane k P₀).natDegree=e) (hB : polar k B=C U * fixedPlane k P₀) :
    angular k A B e≠0 := by
  obtain ⟨«Y»,t,ht⟩ := Cross.free h false
  obtain ⟨σ,hσ,hm⟩ := nudge_lift k
  have hn := (map_ne_zero_iff _ (polar_injective k)).mpr h.live
  have hP : fixedPlane k P₀≠0 := right_ne_zero_of_mul (hB ▸ hn)
  have hx : (fixedPlane k P₀).coeff e≠0 := by
    rw [←hp,coeff_natDegree];exact leadingCoeff_ne_zero.mpr hP
  intro h₀
  have he : polar k (A*nudge k B-nudge k A*B)=0 := by
    have hn' : polar k (nudge k B) = C (U.map σ) * fixedPlane k P₀ := by
      rw [←hm B,hB,Polynomial.map_mul,map_C,Tensor.fixed_plane_map hσ];rfl
    rw [angular,hB,hn',coeff_C_mul,coeff_C_mul,map_mul,map_mul] at h₀
    rw [map_sub,map_mul,map_mul,hn',hB]
    exact angular_step (R:=(Frozen k)[X][X]) (a:=polar k A) (b:=polar k (nudge k A))
      (u:=C U) (v:=C (U.map σ)) (L:=fixedPlane k P₀) (C_ne_zero.mpr hx) h₀
  have hz := congrArg (applyTo «Y» 0 t) (zero_polar he)
  simp only [map_sub,map_mul,nudge_apply,zero_add,map_zero] at hz
  exact ht hz

theorem empty_common {K:Type} [Field K] {P «Z»:K[X][X]} (hf:P.IsPrimitive)
    (hg:(gcd P «Z»).natDegree=0) : IsRelPrime P «Z» := by
  have hd := gcd_dvd_left P «Z»
  have h := eq_C_of_natDegree_eq_zero hg
  rw [h] at hd
  have hu : IsUnit (gcd P «Z») := by rw [h];exact isUnit_C.mpr (hf _ hd)
  exact fun T ht hz => isUnit_of_dvd_unit (dvd_gcd ht hz) hu

theorem full_common {K:Type} [Field K] {P «Z»:K[X][X]} (hn:P≠0) (hf:P.IsPrimitive)
    (hg:(gcd P «Z»).natDegree=P.natDegree) : P ∣ «Z» := by
  have hx := gcd_dvd_right P «Z»
  obtain ⟨R,hR⟩ := gcd_dvd_left P «Z»
  have hr : gcd P «Z» * R ≠0 := hR ▸ hn
  have h₀ := natDegree_mul (left_ne_zero_of_mul hr) (right_ne_zero_of_mul hr)
  rw [←hR,hg] at h₀
  have he := eq_C_of_natDegree_eq_zero (show R.natDegree=0 by omega)
  have hd : R∣P := by rw [hR];exact dvd_mul_left R (gcd P «Z»)
  rw [he] at hd
  have hu : IsUnit R := by rw [he];exact isUnit_C.mpr (hf _ hd)
  rw [hR]
  exact (mul_dvd_mul (dvd_refl (gcd P «Z»)) (hu.dvd : R∣1)).trans (by rw [mul_one];exact hx)

end
end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
noncomputable section
namespace Aster71.Plane.Padded
section
open FreezeTwo
open MvPolynomial Finset QuadTaylor.Euler.Simple
open scoped Classical
variable {k ι : Type} [Field k]
set_option maxHeartbeats 850000
set_option maxRecDepth 7000
private def powers (i:Aster71.Plane.FreezeTwo.Col) (n:ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![n,i.1.val,i.2.2.1.val,i.2.2.2.val]

def piece (Q:Aster71.Plane.FreezeTwo.Col→Polynomial k) (b:Fin 3) : Four k :=
  ∑ i:Aster71.Plane.FreezeTwo.Col, if i.2.1=b then
    ∑ n∈(Q i).support, monomial (powers i n) ((Q i).coeff n)
    else 0

theorem piece_degree (Q:Aster71.Plane.FreezeTwo.Col→Polynomial k) (b:Fin 3) (j:Fin 4) (d:ℕ)
    (h:∀ i n, powers i n j ≤ d) : degreeOf j (piece Q b)≤d := by
  unfold piece
  refine (degreeOf_sum_le ..).trans (Finset.sup_le fun i hi => ?_)
  split
  · refine (degreeOf_sum_le ..).trans (Finset.sup_le fun n hn => ?_)
    rw [degreeOf_monomial_eq _ _ (Polynomial.mem_support_iff.mp hn)]
    exact h i n
  simp

theorem piece_size (Q:Aster71.Plane.FreezeTwo.Col→Polynomial k) (b:Fin 3) :
    narrow (piece Q b) ∧ degreeOf 1 (piece Q b)≤171 :=
  ⟨⟨piece_degree Q b 2 1 (fun i n => Nat.le_of_lt_succ i.2.2.1.isLt),
    piece_degree Q b 3 1 (fun i n => Nat.le_of_lt_succ i.2.2.2.isLt)⟩,
    piece_degree Q b 1 171 (fun i n => Nat.le_of_lt_succ i.1.isLt)⟩

private theorem powers_inj {i j:Aster71.Plane.FreezeTwo.Col} {n m:ℕ} (hb:i.2.1=j.2.1) (he:powers i n=powers j m) :
    i=j ∧ n=m := by
  have h (a:Fin 4) : powers i n a=powers j m a := congrArg (fun u:Fin 4 →₀ ℕ => u a) he
  exact ⟨Prod.ext (Fin.ext (h 1)) (Prod.ext hb (Prod.ext (Fin.ext (h 2)) (Fin.ext (h 3)))),h 0⟩

theorem piece_coeff (Q:Aster71.Plane.FreezeTwo.Col→Polynomial k) (i:Aster71.Plane.FreezeTwo.Col) (n:ℕ)
    (hn:n∈(Q i).support) :
    (piece Q i.2.1).coeff (powers i n) = (Q i).coeff n := by
  rw [piece,coeff_sum,Finset.sum_eq_single_of_mem i (mem_univ _)]
  · rw [if_pos rfl,coeff_sum,Finset.sum_eq_single_of_mem n hn,coeff_monomial,if_pos rfl]
    intro m hm hne
    rw [coeff_monomial,if_neg (fun h => hne (powers_inj rfl h).2)]
  intro j _ hj
  split
  · next hb =>
    rw [coeff_sum]
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [coeff_monomial,if_neg (fun h => hj (powers_inj hb h).1)]
  simp

theorem piece_nonzero {Q : Aster71.Plane.FreezeTwo.Col → Polynomial k} (hQ : Q≠0) :
    ∃ b, piece Q b≠0 := by
  by_contra! he
  apply hQ
  funext i
  apply Polynomial.ext
  intro n
  rw [Pi.zero_apply,Polynomial.coeff_zero]
  by_contra hn
  have hx := piece_coeff Q i n (Polynomial.mem_support_iff.mpr hn)
  simp [he] at hx
  exact hn hx.symm

theorem piece_apply (Q:Aster71.Plane.FreezeTwo.Col→Polynomial k) (g:Polynomial k) (s t:k) (b:Fin 3) :
    applyTo g s t (piece Q b) =
      ∑ i:Aster71.Plane.FreezeTwo.Col, if i.2.1=b then
        Q i * g^i.1.val * Polynomial.C s ^ i.2.2.1.val * Polynomial.C t ^ i.2.2.2.val
        else 0 := by
  rw [piece,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split
  · rw [map_sum]
    conv_rhs => rw [Polynomial.as_sum_support_C_mul_X_pow (Q i),
      Finset.sum_mul,Finset.sum_mul,Finset.sum_mul]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [applyTo,eval₂Hom_monomial,Finsupp.prod_fintype]
    · simp [powers,Fin.prod_univ_succ]
      ring
    intro i
    exact pow_zero _
  exact map_zero _



def probe (y : Polynomial k) (s t : k) (a b : Polynomial k) (i : Aster71.Plane.FreezeTwo.Col) : Polynomial k :=
  y^i.1.val * a^i.2.1.val * b^(2-i.2.1.val) * Polynomial.C s^i.2.2.1.val * Polynomial.C t^i.2.2.2.val

def assess (H : Fin 3 → Four k) (y : Polynomial k) (s t : k) (a b : Polynomial k) :=
  ∑ j, applyTo y s t (H j)*a^j.val*b^(2-j.val)

theorem probe_one (y : Polynomial k) (s t : k) (i : Aster71.Plane.FreezeTwo.Col) :
    probe y s t y.derivative 1 i=mon y s t i := by simp [probe,mon]

theorem assess_sum (Q : Aster71.Plane.FreezeTwo.Col → Polynomial k) (y : Polynomial k) (s t : k)
    (a b : Polynomial k) : assess (piece Q) y s t a b = ∑ i,Q i*probe y s t a b i := by
  simp only [assess,piece_apply,sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp only [ite_mul,zero_mul]
  rw [sum_eq_single i.2.1]
  · simp [probe];ring
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

end
section
set_option backward.isDefEq.respectTransparency true
open Polynomial Finset Matrix
open scoped Classical
variable {k α ι : Type} [Field k] [Fintype ι] [DecidableEq ι]
open QuadTaylor QuadTaylor.Singular.Fine QuadTaylor.Singular.Fine.Arrow
open Euler.Simple (applyTo Four)
open Cramer Cubic.Grid.Arc FreezeTwo
open MvPolynomial (degreeOf)
variable {Γ : Finset k} {g : k → k[X]} {S T : k → k}
    {I : Finset α} {site value : α → k} {A B : Four k} {H : Fin 3 → Four k}
variable [Infinite k] [CharP k 2130706433]
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
theorem cut (h : Firm Γ g S T I site value A B)
    (hh : ∀ b, Cubic.Grid.Arc.Short (H b))
    (hz : ∀ z∈Γ, assess H (g z) (S z) (T z) (g z).derivative 1=0) :
    law A B ∣ conic H := by
  apply h.mixed_cuts rfl 173 2 1 (by
    have hy := h.num.1
    have := h.den.1
    omega)
  · intro u hu
    have hc (i:Fin 4) := (MvPolynomial.monomial_le_degreeOf i hu).trans (conic_size hh i)
    exact ⟨Nat.add_le_add (hc 0) (hc 1),hc 1,hc 2,hc 3⟩
  exact conic_runs (fun z h' => by simpa only [assess,one_pow,mul_one] using hz z h')

private theorem root {R : Type} [CommRing R] [IsDomain R] {a b u v w:R} (hb:b≠0)
    (h : C b*«X»-C a ∣ C u+C v*«X»+C w*«X»^2) :
    u*b^2+v*a*b+w*a^2=0 := by
  let e := algebraMap R (FractionRing R)
  have hi : Function.Injective e := IsFractionRing.injective ..
  have hn := (map_ne_zero_iff e hi).mpr hb
  have hd := map_dvd (Polynomial.eval₂RingHom e (e a / e b)) h
  simp only [map_add,map_mul,map_pow,map_sub,coe_eval₂RingHom,eval₂_C,eval₂_X,
    mul_div_cancel₀ _ hn,mul_div_cancel_left₀ _ hn,sub_self,zero_dvd_iff] at hd
  apply hi
  simp only [map_add,map_mul,map_pow,map_zero]
  field_simp at hd
  linear_combination hd

theorem annihilate (hb : B≠0) (hd : law A B ∣ conic H)
    (q:k[X]) (s t:k) :
    assess H q s t (applyTo q s t A) (applyTo q s t B)=0 := by
  have hm := map_dvd (velocity k) hd
  have he (a:Four k) : velocity k (embed k a) = C a := forward_embed _
  have hr : C B*«X»-C A ∣ C (H 0)+C (H 1)*«X»+C (H 2)*«X»^2 := by
    simpa [law,conic,Fin.sum_univ_three,he,velocity_X,add_assoc] using hm
  simpa [assess,Fin.sum_univ_three,add_assoc] using
    congrArg (applyTo q s t) (root hb hr)

theorem piece_short (Q:Aster71.Plane.FreezeTwo.Col→k[X]) (j:Fin 3) : Cubic.Grid.Arc.Short (piece Q j) :=
  ⟨(piece_size Q j).2,(piece_size Q j).1⟩

end
end Aster71.Plane.Padded
end
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency true
noncomputable section
namespace Aster71.Plane.Padded
open Polynomial Finset Matrix
open scoped Classical
variable {k α ι : Type} [Field k] [Fintype ι] [DecidableEq ι]
variable {R : Type} [CommRing R] {D E : Finset α} {M : α → ι → R}
def frame (f : ι → α) (M : α → ι → R) : Matrix ι ι R :=
  Matrix.of fun i j => M (f i) j

theorem extend (hs : D⊆E) (hn : ∃ f : ι → α,(∀i,f i∈E) ∧ (frame f M).det≠0) :
    ∃ f : ι → α,(∀i,f i∈E) ∧ (frame f M).det≠0 ∧
      ∀ i, f i∉D → ∀z∈D, ∑j, (frame f M).adjugate j i * M z j=0 := by
  let F := (Fintype.piFinset fun _:ι => E).filter fun f => (frame f M).det≠0
  obtain ⟨g,hg,hg'⟩ := hn
  have hf : F.Nonempty := ⟨g,mem_filter.mpr ⟨Fintype.mem_piFinset.mpr hg,hg'⟩⟩
  let J := fun f : ι → α => univ.filter fun i => f i ∈ D
  obtain ⟨f,hf,hm⟩ := Finset.exists_max_image F (fun f => (J f).card) hf
  obtain ⟨hu,hh⟩ := mem_filter.mp hf
  have hv := Fintype.mem_piFinset.mp hu
  refine ⟨f,hv,hh,?_⟩
  intro i hi z hz
  let f' := Function.update f i z
  have he : (frame f' M).det=0 := by
    by_contra he
    have h' : f'∈F := by
      refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun j => ?_),he⟩
      by_cases hji : j=i
      · simpa only [f',hji,Function.update_self] using hs hz
      · simpa only [f',Function.update_of_ne hji] using hv j
    have hh : J f ⊂ J f' := by
      constructor
      · intro j hj
        have hji : j≠i := by rintro rfl; exact hi (mem_filter.mp hj).2
        simpa only [J,f',mem_filter,Function.update_of_ne hji] using hj
      · intro hx
        have hj : i ∈ J f' := mem_filter.mpr ⟨mem_univ _,by simpa [f']⟩
        exact hi (mem_filter.mp (hx hj)).2
    exact (not_lt_of_ge (hm f' h')) (Finset.card_lt_card hh)
  have hd : frame f' M = (frame f M).updateRow i (M z) := by
    ext l m
    by_cases h : l=i
    · simp [frame,f',h]
    · simp [frame,f',h,updateRow_ne h]
  rw [hd,← Matrix.cramer_transpose_apply,Matrix.cramer_eq_adjugate_mulVec,
    ←Matrix.adjugate_transpose] at he
  exact he

theorem evaluate {f : ι → α} (h : ∀ i, f i∉D → ∀z∈D,
      ∑j,(frame f M).adjugate j i * M z j=0)
    {p : R} {P L : ι → R} (hp : ∀ z∈D,p ∣ ∑ i,P i * M z i)
    (hl : ∀ Q : ι → R, (∀z∈D,∑ i,Q i * M z i=0) → ∑ i,Q i * L i=0) :
    p ∣ (frame f M).det * ∑ i,P i * L i := by
  let A := frame f M
  have he : A.adjugate *ᵥ (A *ᵥ P) = A.det • P := by
    rw [Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec]
  have hx : p ∣ ∑ j,(A.adjugate *ᵥ (A *ᵥ P)) j * L j := by
    change p ∣ ∑ j,(∑ i, A.adjugate j i * (A *ᵥ P) i) * L j
    simp only [sum_mul]
    rw [sum_comm]
    refine dvd_sum fun i _ => ?_
    have hm : ∑ j,A.adjugate j i * (A *ᵥ P) i * L j =
        (A *ᵥ P) i * ∑j,A.adjugate j i * L j := by
      rw [mul_sum];exact sum_congr rfl fun _ _ => by ring
    rw [hm]
    by_cases hi : f i∈D
    · apply dvd_mul_of_dvd_left
      change p ∣ ∑j, M (f i) j * P j
      simpa only [mul_comm] using hp (f i) hi
    rw [hl (fun j => A.adjugate j i) (h i hi),mul_zero]
    exact dvd_zero _
  rw [he] at hx
  simpa only [Pi.smul_apply,smul_eq_mul,mul_assoc,mul_sum] using hx

end Aster71.Plane.Padded
end
