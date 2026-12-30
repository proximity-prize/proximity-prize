import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.MvPolynomial.MonomialOrder
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Localization.FractionRing

set_option linter.all false
set_option Elab.async false

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000

noncomputable section
open Finset Module
open scoped Classical
namespace JetVolume7111

section Leading
open MvPolynomial
variable {k : Type} [Field k]
local notation "R" => MvPolynomial (Fin 2) k
local notation "E" => Fin 2 →₀ ℕ

private theorem independent_leads {ι : Type} (m : MonomialOrder (Fin 2)) (f : ι → R)
    (hn : ∀ i, f i ≠ 0) (hd : Function.Injective (fun i => m.degree (f i))) :
    LinearIndependent k f := by
  classical
  rw [linearIndependent_iff']
  intro s a he i hi
  by_contra h
  let t := s.filter (fun j => a j ≠ 0)
  have ht : t.Nonempty := ⟨i,mem_filter.mpr ⟨hi,h⟩⟩
  obtain ⟨j,hj,hmax⟩ := exists_max_image t (fun j => m.toSyn (m.degree (f j))) ht
  have hjs := (mem_filter.mp hj).1
  have hjn := (mem_filter.mp hj).2
  have hjc : (f j).coeff (m.degree (f j)) ≠ 0 :=
    m.leadingCoeff_ne_zero_iff.mpr (hn j)
  have hsum : ∑ l ∈ s, a l * (f l).coeff (m.degree (f j)) = 0 := by
    have hz := congrArg (fun F : R => F.coeff (m.degree (f j))) he
    simpa [coeff_sum,coeff_smul] using hz
  rw [sum_eq_single_of_mem j hjs] at hsum
  · exact mul_ne_zero hjn hjc hsum
  intro l hl hlj
  by_cases ha : a l = 0
  · rw [ha,zero_mul]
  have hlt : m.toSyn (m.degree (f l)) < m.toSyn (m.degree (f j)) :=
    lt_of_le_of_ne (hmax _ (mem_filter.mpr ⟨hl,ha⟩))
      (fun heq => hlj (hd (m.toSyn.injective heq)))
  rw [m.coeff_eq_zero_of_lt hlt,mul_zero]

private theorem leading_family (m : MonomialOrder (Fin 2)) (V : Submodule k R)
    [Module.Finite k V] :
    ∃ f : Fin (finrank k V) → R, (∀ i, f i ∈ V) ∧ (∀ i, f i ≠ 0) ∧
      Function.Injective (fun i => m.degree (f i)) := by
  classical
  let A : Set E := {a | ∃ x ∈ V, x ≠ 0 ∧ m.degree x = a}
  choose f hf hn hd using (fun a : A => show ∃ x ∈ V, x ≠ 0 ∧ m.degree x = a.val from a.property)
  have hi : Function.Injective (fun a => m.degree (f a)) := by
    intro x y h
    apply Subtype.ext
    exact (hd x).symm.trans (h.trans (hd y))
  let g : A → V := fun i => ⟨f i,hf i⟩
  have ind : LinearIndependent k g :=
    LinearIndependent.of_comp V.subtype (show LinearIndependent k (V.subtype ∘ g) from
      independent_leads m f hn hi)
  letI : Finite A := ind.finite
  letI : Fintype A := Fintype.ofFinite A
  let evals : V →ₗ[k] (A → k) := LinearMap.pi (fun a => (lcoeff k a.val).comp V.subtype)
  have he : Function.Injective evals := by
    apply (LinearMap.ker_eq_bot.mp)
    rw [LinearMap.ker_eq_bot']
    intro x hx
    by_contra hx0
    have hv : x.val ≠ 0 := by
      intro h
      apply hx0
      exact Subtype.ext h
    let a : A := ⟨m.degree x.val,x.val,x.property,hv,rfl⟩
    exact (m.leadingCoeff_ne_zero_iff.mpr hv) (congrFun hx a)
  have hc : finrank k V ≤ Fintype.card A := by
    simpa only [finrank_pi] using LinearMap.finrank_le_finrank_of_injective he
  let j := (Fin.castLEEmb hc).trans (Fintype.equivFin A).symm.toEmbedding
  exact ⟨fun i => f (j i),fun i => hf _,fun i => hn _,hi.comp j.injective⟩

private def offset {t : ℕ} (i : Fin 2 → Fin t) : E :=
  Finsupp.equivFunOnFinite.symm (fun j => (i j).val)

private theorem translated_inj {ι : Type} {q : ι → E} (hi : Function.Injective q)
    {t : ℕ} (ht : 0 < t) :
    Function.Injective (fun x : ι × (Fin 2 → Fin t) => t • q x.1 + offset x.2) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ h
  have hu (l : Fin 2) : q a l = q b l ∧ i l = j l := by
    have he : t * q a l + (i l).val = t * q b l + (j l).val := by
      simpa [offset,Finsupp.smul_apply,smul_eq_mul] using DFunLike.congr_fun h l
    have hn : q a l = q b l := by
      rcases lt_trichotomy (q a l) (q b l) with hd|hd|hd
      · have hh := Nat.mul_le_mul_left t (Nat.succ_le_of_lt hd)
        rw [Nat.mul_succ] at hh
        omega
      · exact hd
      · have hh := Nat.mul_le_mul_left t (Nat.succ_le_of_lt hd)
        rw [Nat.mul_succ] at hh
        omega
    refine ⟨hn,Fin.ext ?_⟩
    rw [hn] at he
    exact Nat.add_left_cancel he
  exact Prod.ext (hi (Finsupp.ext (fun l => (hu l).1))) (funext fun l => (hu l).2)

/-- Keep the whole original space and allow t-1 extra degrees in each variable.
The translates of the t-th powers have pairwise distinct leading terms. -/
theorem power_rank (V U : Submodule k R) [Module.Finite k V] [Module.Finite k U]
    {t : ℕ} (ht : 0 < t)
    (h : ∀ f ∈ V, ∀ a : E, (∀ l, a l < t) → f^t * monomial a (1:k) ∈ U) :
    finrank k V * t^2 ≤ finrank k U := by
  classical
  let m : MonomialOrder (Fin 2) := MonomialOrder.lex
  obtain ⟨f,hf,hn,hq⟩ := leading_family m V
  let ι := Fin (finrank k V) × (Fin 2 → Fin t)
  let g : ι → R := fun x => f x.1 ^ t * monomial (offset x.2) (1:k)
  have hg (x : ι) : g x ∈ U := h _ (hf x.1) _ (fun l => by simpa [offset] using (x.2 l).isLt)
  have hm (a : E) : monomial a (1:k) ≠ 0 := by simp
  have hne (x : ι) : g x ≠ 0 := mul_ne_zero (pow_ne_zero _ (hn _)) (hm _)
  have hd (x : ι) : m.degree (g x) = t • m.degree (f x.1) + offset x.2 := by
    unfold g
    rw [m.degree_mul (pow_ne_zero _ (hn _)) (hm _),m.degree_pow,m.degree_monomial,if_neg one_ne_zero]
  have hin : Function.Injective (fun x => m.degree (g x)) := by
    simp_rw [hd]
    exact translated_inj hq ht
  have H : LinearIndependent k (fun x : ι => (⟨g x,hg x⟩ : U)) :=
    LinearIndependent.of_comp U.subtype (independent_leads m g hne hin)
  simpa [ι,Fintype.card_fun] using H.fintype_card_le_finrank
end Leading

/-- Each restriction to the next member has a linear rank bound.
Summing the finite differences gives the quadratic coefficient exactly. -/
private theorem accumulateRanks {f : ℕ → ℚ} {B C : ℚ}
    (h : ∀ i, f (i+1) ≤ f i + ((i:ℚ)+1)*B + C) (n : ℕ) :
    2*f n ≤ 2*f 0 + (n:ℚ)*(n+1)*B + 2*n*C := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    linarith only [ih,h n]

private theorem linear_remainder {x y : ℚ}
    (h : ∀ t : ℕ, 0 < t → x*(t:ℚ)^2 ≤ y*t) : x ≤ 0 := by
  by_contra! hx
  obtain ⟨t,ht⟩ := exists_nat_gt (max (y/x) 0)
  have hp := lt_of_le_of_lt (le_max_right _ _) ht
  have hd := (div_lt_iff₀ hx).mp (lt_of_le_of_lt (le_max_left _ _) ht)
  have ha := mul_lt_mul_of_pos_right hd hp
  linarith only [ha,h t (by exact_mod_cast hp)]

section Volume
open MvPolynomial
variable {k : Type} [Field k]
local notation "R" => MvPolynomial (Fin 2) k
local notation "E" => Fin 2 →₀ ℕ

/-- Finite power and restriction certificates for a moving system of bidegree
(d,e). The coefficient S is the sum of the squared orders of its base points. -/
def RestrictionBounds (V : Submodule k R) (d e S H : ℚ) : Prop :=
  ∀ t : ℕ, 0 < t → ∃ U : ℕ → Submodule k R,
    (∀ i, Module.Finite k (U i)) ∧
    (∀ f ∈ V, ∀ a : E, (∀ l, a l < t) → f^t * monomial a (1:k) ∈ U t) ∧
    (finrank k (U 0):ℚ) ≤ (t:ℚ)^2 ∧
    (∀ i, (finrank k (U (i+1)):ℚ) ≤ finrank k (U i) + ((i:ℚ)+1)*(2*d*e-S) +
      ((t:ℚ)*(d+e) + H))

theorem moving_volume {V : Submodule k R} [Module.Finite k V] {d e S H : ℚ}
    (h : RestrictionBounds V d e S H) :
    2*(finrank k V:ℚ) + S ≤ 2*d*e + 2*(d+e+1) := by
  suffices 2*(finrank k V:ℚ)+S-2*d*e-2*(d+e+1) ≤ 0 by linarith only [this]
  apply linear_remainder (y := 2*d*e-S+2*H)
  intro t ht
  obtain ⟨U,hu,hpow,hz,hs⟩ := h t ht
  letI := hu t
  have hb : (finrank k V:ℚ)*(t:ℚ)^2 ≤ finrank k (U t) := by
    exact_mod_cast power_rank V (U t) ht hpow
  have hsum := accumulateRanks (f := fun i => (finrank k (U i):ℚ))
    (B := 2*d*e-S) (C := (t:ℚ)*(d+e)+H) hs t
  linarith only [hb,hsum,hz]
end Volume

section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
namespace Second
open Finset
variable {ι : Type} {T : Finset ι} {d e d₁ e₁ c K s b u v : ℚ}
variable {g : ι → ℚ}

/-- The transition point v is chosen to make the second-moment slack
a square. The two bounds agree at the transition up to that square. -/
private theorem choose_threshold (hk : 89/10 ≤ K) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hu : 0 < u) (hr : u*K = 2) :
    ∃ v : ℚ, 0 ≤ v ∧ v ≤ 1 ∧ (2-u)*v = 2*s-u*s^2 ∧
      K-(K-2)*v-2*s^2 ≤ (1-s)*(K+(1127/1000)*s) := by
  let v := s+s*(1-s)/(K-1)
  have hp : 0 < K-1 := by linarith
  have hx : v*(K-1) = s*K-s^2 := by unfold v;field_simp;ring
  refine ⟨v,?_,?_,?_,?_⟩
  · have : 0 ≤ 1-s := sub_nonneg.mpr hs'
    unfold v;positivity
  · apply le_of_mul_le_mul_right _ hp
    linarith only [hx,mul_nonneg (sub_nonneg.mpr hs') (show 0 ≤ K-1-s by linarith)]
  · linear_combination u*hx + (s-v)*hr
  · have ht : s*(1-s)/(K-1) ≤ 127/1000*s*(1-s) := by
      rw [div_le_iff₀ hp]
      linarith only [mul_nonneg (mul_nonneg hs (sub_nonneg.mpr hs'))
        (show 0 ≤ 127/1000*(K-1)-1 by linarith)]
    have hv : v ≤ s+127/1000*s*(1-s) := add_le_add le_rfl ht
    linarith only [hx,hv]

private theorem square_gap (hu : u*K=2) (hv : (2-u)*v=2*s-u*s^2)
    (hp : 0 ≤ u) (hl : u ≤ 1/4) (h₀ : 0 ≤ v) (h₁ : v ≤ 1) :
    4*(u*v)*(1-v)^2+2*(1+u-2*(u*v))*(v^2-s^2) ≤
      (2*(u*v)*u-(1+u)*(u*v)^2)*(K-(K-2)*v-2*s^2) := by
  have hsq : s^2*(1-u*v)-(1-u)*v^2=(v-s)^2 := by
    linear_combination -v*hv
  have hid : (2*(u*v)*u-(1+u)*(u*v)^2)*(K-(K-2)*v-2*s^2) -
      (4*(u*v)*(1-v)^2+2*(1+u-2*(u*v))*(v^2-s^2)) =
      2*(1+u)*(1-u*v)*(s^2*(1-u*v)-(1-u)*v^2) := by
    linear_combination (2*u*v-(1+u)*u*v*v)*(1-v)*hu
  rw [hsq] at hid
  have hv' : 0 ≤ 1-u*v := by nlinarith
  exact sub_nonneg.mp (hid.symm ▸ (show 0 ≤ 2*(1+u)*(1-u*v)*(v-s)^2 by positivity))

private theorem cap_product (hd : 0 ≤ d) (he : 0 ≤ e) (hd₁ : 0 ≤ d₁) (he₁ : 0 ≤ e₁)
    (hprod : s^2*d*e ≤ d₁*e₁) (ht : d₁*e+e₁*d < 2*v*d*e)
    (h₀ : 0 ≤ s) (h₁ : 0 ≤ v) (hu : 0 ≤ u) (hl : u ≤ 1/4) :
    4*(u*v)*(d-d₁)*(e-e₁)+2*(1+u-2*(u*v))*(d₁*e₁-s^2*d*e) ≤
      (4*(u*v)*(1-v)^2+2*(1+u-2*(u*v))*(v^2-s^2))*d*e := by
  have hp : 0 < d*e := by
    by_contra! hn
    rw [mul_assoc (2*v)] at ht
    exact not_lt_of_ge ((mul_nonpos_of_nonneg_of_nonpos (by positivity) hn).trans
      (by positivity : 0 ≤ d₁*e+e₁*d)) ht
  have hs : 2*s*d*e ≤ d₁*e+e₁*d := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [mul_le_mul_of_nonneg_right hprod hp.le,sq_nonneg (d₁*e-e₁*d)]
  have hxy : 2*d₁*e₁ ≤ (s+v)*(d₁*e+e₁*d)-2*s*v*d*e := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr ht.le),sq_nonneg (d₁*e-e₁*d)]
  have hc : 0 ≤ (1+u)*(s+v)-4*u*v := by
    linarith only [show 0 ≤ (1+u)*s by positivity,mul_nonneg (show 0 ≤ 1-3*u by linarith) h₁]
  linarith only [mul_le_mul_of_nonneg_left hxy (show 0 ≤ 1+u by positivity),
    mul_le_mul_of_nonneg_left ht.le hc]

private theorem centered (u v b : ℚ) (T : Finset ι) (g : ι → ℚ) :
    (2*(u*v)*u-(1+u)*(u*v)^2)*((T.card:ℚ)*b^2) =
      2*(u*v)*(∑ z ∈ T, g z*(g z-(1-u)*b)) +
      (1+u-2*(u*v))*(∑ z ∈ T, (b-g z)^2) -
      (1+u)*(∑ z ∈ T, (b-g z-u*v*b)^2) := by
  rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  calc
    _ = ∑ _z ∈ T, (2*(u*v)*u-(1+u)*(u*v)^2)*b^2 := by rw [sum_const,nsmul_eq_mul];ring
    _ = _ := by apply sum_congr rfl;intro z _;ring

private theorem near (hd : 0 ≤ d) (he : 0 ≤ e) (hd₁ : 0 ≤ d₁) (he₁ : 0 ≤ e₁) (hb : 0 ≤ b)
    (hu : 0 < u) (hl : u ≤ 1/4) (hr : u*K=2)
    (hs : 0 ≤ s) (hv : (2-u)*v=2*s-u*s^2) (hv₀ : 0 ≤ v) (hv₁ : v ≤ 1)
    (hprod : s^2*d*e ≤ d₁*e₁) (ht : d₁*e+e₁*d < 2*v*d*e)
    (hscore : ∑ z ∈ T, g z*(g z-(1-u)*b) ≤
      2*(d-d₁)*(e-e₁)+u*b*((d-d₁)+(e-e₁)))
    (hmove : ∑ z ∈ T, (b-g z)^2 ≤ 2*(d₁*e₁-s^2*d*e)) :
    (T.card:ℚ)*b^2 ≤ d*e*(K-(K-2)*v-2*s^2)+3*b*(d+e) := by
  have hv' : 0 < v := by
    by_contra! h
    rw [le_antisymm h hv₀] at ht
    linarith only [ht,show 0 ≤ d₁*e+e₁*d by positivity]
  have hs₁ := mul_le_mul_of_nonneg_left hscore (show 0 ≤ 2*(u*v) by positivity)
  have hs₂ := mul_le_mul_of_nonneg_left hmove (show 0 ≤ 1+u-2*(u*v) by nlinarith)
  have hs₃ : 0 ≤ (1+u)*(∑ z ∈ T, (b-g z-u*v*b)^2) := by positivity
  have hx := cap_product hd he hd₁ he₁ hprod ht hs hv₀ hu.le hl
  have hy := mul_le_mul_of_nonneg_right (square_gap hr hv hu.le hl hv₀ hv₁) (mul_nonneg hd he)
  have ha : 2*(u*v)*u ≤ 3*(2*(u*v)*u-(1+u)*(u*v)^2) := by
    have ha₀ : 0 ≤ 4-3*(1+u)*v := by nlinarith
    linarith only [mul_nonneg ha₀ (show 0 ≤ u^2*v by positivity)]
  have hp : 0 < 2*(u*v)*u-(1+u)*(u*v)^2 := by
    linarith only [ha,show 0 < 2*(u*v)*u by positivity]
  have hz := mul_le_mul_of_nonneg_right ha (show 0 ≤ b*(d+e) by positivity)
  have hh : 0 ≤ 2*(u*v)*u*b*(d₁+e₁) := by positivity
  apply le_of_mul_le_mul_left _ hp
  linarith only [hs₁,hs₂,hs₃,hx,hy,hz,hh,centered u v b T g]

private theorem far (hd₁ : 0 ≤ d₁) (he₁ : 0 ≤ e₁) (hb : 0 ≤ b)
    (hu : 0 < u) (hl : u ≤ 1/4) (hr : u*K=2) (ht : 2*v*d*e ≤ d₁*e+e₁*d)
    (hscore : ∑ z ∈ T, g z*(g z-(1-u)*b) ≤
      2*(d-d₁)*(e-e₁)+u*b*((d-d₁)+(e-e₁)))
    (hcross : ∑ z ∈ T, g z*(b-g z) ≤ (d-d₁)*e₁+(e-e₁)*d₁)
    (hmove : ∑ z ∈ T, (b-g z)^2 ≤ 2*(d₁*e₁-s^2*d*e)) :
    (T.card:ℚ)*b^2 ≤ d*e*(K-(K-2)*v-2*s^2)+b*(d+e) := by
  have hid : u*((T.card:ℚ)*b^2) =
        (∑ z ∈ T, g z*(g z-(1-u)*b)) +
        (1+u)*(∑ z ∈ T, g z*(b-g z)) +
        u*(∑ z ∈ T, (b-g z)^2) := by
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    calc
      _ = ∑ _z ∈ T, u*b^2 := by rw [sum_const,nsmul_eq_mul];ring
      _ = _ := by apply sum_congr rfl;intro z _;ring
  apply le_of_mul_le_mul_left _ hu
  have hmix := mul_le_mul_of_nonneg_left ht (show 0 ≤ 1-u by linarith)
  have hskip : 0 ≤ u*b*(d₁+e₁) := by positivity
  have hprod' := congrArg (fun a : ℚ => a*(d*e*(1-v))) hr
  have hw := mul_le_mul_of_nonneg_left hcross (show 0 ≤ 1+u by positivity)
  have hv := mul_le_mul_of_nonneg_left hmove hu.le
  linarith only [hid,hscore,hv,hw,hmix,hskip,hprod']

theorem score (hk : 89/10 ≤ K) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hpeak : c < 1) (hratio : (1-c)*K=2)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hd₁ : 0 ≤ d₁) (he₁ : 0 ≤ e₁)
    (hb : 0 ≤ b) (hprod : s^2*d*e ≤ d₁*e₁)
    (hscore : ∑ z ∈ T, g z*(g z-c*b) ≤
      2*(d-d₁)*(e-e₁)+(1-c)*b*((d-d₁)+(e-e₁)))
    (hcross : ∑ z ∈ T, g z*(b-g z) ≤ (d-d₁)*e₁+(e-e₁)*d₁)
    (hmove : ∑ z ∈ T, (b-g z)^2 ≤ 2*(d₁*e₁-s^2*d*e)) :
    (T.card:ℚ)*b^2 ≤ d*e*(1-s)*(K+(1127/1000)*s)+3*b*(d+e) := by
  have hu : 0 < 1-c := sub_pos.mpr hpeak
  have hl : 1-c ≤ 1/4 := by
    linarith only [hratio,mul_le_mul_of_nonneg_left hk hu.le]
  obtain ⟨v,hv₀,hv₁,hv,hsur⟩ := choose_threshold hk hs hs' hu hratio
  have htotal := mul_le_mul_of_nonneg_left hsur (mul_nonneg hd he)
  have hscore' : ∑ z ∈ T, g z*(g z-(1-(1-c))*b) ≤
      2*(d-d₁)*(e-e₁)+(1-c)*b*((d-d₁)+(e-e₁)) := by simpa only [sub_sub_cancel] using hscore
  rcases le_or_gt (2*v*d*e) (d₁*e+e₁*d) with ht|ht
  · exact (far hd₁ he₁ hb hu hl hratio ht hscore' hcross hmove).trans
      (by linarith only [htotal,show 0 ≤ b*(d+e) by positivity])
  exact (near hd he hd₁ he₁ hb hu hl hratio hs hv hv₀ hv₁ hprod ht hscore' hmove).trans
    (by linarith only [htotal])

end Second
end

namespace Third
variable {s x y : ℚ}

/-- The coefficient obtained with a one-third truncation penalty. -/
def factor (s : ℚ) : ℚ := (1-s)*(89/10-26/5*s-21/10*s^2+43/10*s^3-6/5*s^4)
/-- The variable pivot lowers the common price across all intermediate angles. -/
theorem factor_nonneg (hs : 0 ≤ s) (ht : s ≤ 1) : 0 ≤ factor s := by
  have he : factor s = 89/10*s^0*(1-s)^5 + 152/5*s^1*(1-s)^4 +
      357/10*s^2*(1-s)^3 + 201/10*s^3*(1-s)^2 +
      47/10*s^4*(1-s)^1 := by
    unfold factor
    ring
  rw [he]
  have hw := sub_nonneg.mpr ht
  positivity
private def pivot (s : ℚ) := s+(120+200*s+30*s^2-49*s^3)/1000*s*(1-s)
private def far (x s : ℚ) := 89/10*(1-x)^2 + 5*x*(1-x) + 2*(x^2-s^2)
private def near (x s : ℚ) := 2640*s*(89/10)*(1-x)^2 + (20000-7920*s)*(x^2-s^2)
private def scale (s : ℚ) := 2640*s-1089*s^2

private theorem pivot_bounds (hs : 0 ≤ s) (ht : s ≤ 1) :
    s ≤ pivot s ∧ pivot s ≤ 1 := by
  have hw := sub_nonneg.mpr ht
  have hp : 0 ≤ (120+200*s+30*s^2-49*s^3)/1000 := by
    rw [show (120+200*s+30*s^2-49*s^3)/1000 = 3/25*s^0*(1-s)^3 + 14/25*s^1*(1-s)^2 +
      79/100*s^2*(1-s)^1 + 301/1000*s^3*(1-s)^0 by ring]
    positivity
  have hp' : 0 ≤ 1-(120+200*s+30*s^2-49*s^3)/1000 := by
    rw [show 1-(120+200*s+30*s^2-49*s^3)/1000 = 22/25*s^0*(1-s)^3 + 61/25*s^1*(1-s)^2 +
      221/100*s^2*(1-s)^1 + 699/1000*s^3*(1-s)^0 by ring]
    positivity
  unfold pivot
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  · have hu := mul_le_mul (sub_nonneg.mp hp') ht hs (show (0:ℚ) ≤ 1 by norm_num)
    linarith only [mul_le_mul_of_nonneg_right hu hw]

private theorem far_pivot (hs : 0 ≤ s) (ht : s ≤ 1) :
    far (pivot s) s ≤ factor s := by
  have h : factor s - far (pivot s) s =
      59/250*s^1*(1-s)^9 + 2647/3125*s^2*(1-s)^8 +
      4522/3125*s^3*(1-s)^7 + 12087/6250*s^4*(1-s)^6 +
      30401/15625*s^5*(1-s)^5 + 532801/500000*s^6*(1-s)^4 +
      121639/500000*s^7*(1-s)^3 + 122541/10000000*s^8*(1-s)^2 +
      1/1000*s^9*(1-s)^1 := by
    unfold factor far pivot
    ring
  apply sub_nonneg.mp
  rw [h]
  have := sub_nonneg.mpr ht
  positivity

private theorem near_pivot (hs : 0 ≤ s) (ht : s ≤ 1) :
    near (pivot s) s ≤ scale s * factor s := by
  have h : scale s * factor s - near (pivot s) s =
      31347/50*s^2*(1-s)^12 + 4723757/1250*s^3*(1-s)^11 +
      6512039/625*s^4*(1-s)^10 + 23733753/1250*s^5*(1-s)^9 +
      85426693/3125*s^6*(1-s)^8 + 193579251/6250*s^7*(1-s)^7 +
      153278809/6250*s^8*(1-s)^6 + 1476569173/125000*s^9*(1-s)^5 +
      350727939/125000*s^10*(1-s)^4 + 18655799/125000*s^11*(1-s)^3 +
      606353/125000*s^12*(1-s)^2 + 877/50*s^13*(1-s)^1 := by
    unfold scale factor near pivot
    ring
  apply sub_nonneg.mp
  rw [h]
  have := sub_nonneg.mpr ht
  positivity

private theorem near_left (hs : 0 ≤ s) (ht : s ≤ 1) :
    near s s ≤ scale s * factor s := by
  have h : scale s * factor s - near s s =
      759/10*s^2*(1-s)^5 + 2112/5*s^3*(1-s)^4 +
      144507/10*s^4*(1-s)^3 + 200871/10*s^5*(1-s)^2 +
      72897/10*s^6*(1-s)^1 := by
    unfold scale factor near
    ring
  apply sub_nonneg.mp
  rw [h]
  have := sub_nonneg.mpr ht
  positivity

private theorem curve_bound (hs : 0 ≤ s) (ht : s ≤ 1) (hx : s ≤ x) (hy : x ≤ 1) :
    far x s ≤ factor s ∨ near x s ≤ scale s * factor s := by
  rcases le_or_gt (pivot s) x with h|h
  · left
    refine le_trans ?_ (far_pivot hs ht)
    have hv := (pivot_bounds hs ht).2
    unfold far
    linarith only [h, mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ 2-x-pivot s by linarith)]
  right
  have hl := near_left hs ht
  have hr := near_pivot hs ht
  apply le_of_mul_le_mul_left _ (sub_pos.mpr (hx.trans_lt h))
  have h₁ := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr h.le)
  have h₂ := mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hx)
  have hp := mul_nonneg (mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr hx))
    (mul_nonneg (sub_nonneg.mpr (hx.trans h.le))
      (show 0 ≤ 2640*s*(89/10)+(20000-7920*s) by linarith))
  unfold near at *
  linarith only [h₁,h₂,hp]

variable {d e d₁ e₁ b : ℚ} {ι : Type*} {T : Finset ι} {g : ι → ℚ}

private theorem fractions (hd : 0 ≤ d) (he : 0 ≤ e) (hd₁ : 0 ≤ d₁) (he₁ : 0 ≤ e₁)
    (hle : d₁ ≤ d) (hle' : e₁ ≤ e) (hs : 0 ≤ s) (hprod : s^2*d*e < d₁*e₁) :
    ∃ x : ℚ, s ≤ x ∧ x ≤ 1 ∧ 2*x*(d*e) = d₁*e+e₁*d ∧ d₁*e₁ ≤ x^2*(d*e) := by
  have hp : 0 < d₁*e₁ := lt_of_le_of_lt (by positivity) hprod
  have hde := mul_le_mul hle hle' he₁ hd
  have hd' := hp.trans_le hde
  let x := (d₁*e+e₁*d)/(2*(d*e))
  have hx : 2*x*(d*e) = d₁*e+e₁*d := by
    rw [mul_right_comm, show 2*(d*e)*x = d₁*e+e₁*d from
      mul_div_cancel₀ _ (by positivity)]
  have hu : d₁*e₁ ≤ x^2*(d*e) := by
    apply le_of_mul_le_mul_right _ hd'
    linarith only [sq_nonneg (d₁*e-e₁*d), congrArg (fun r : ℚ => r^2) hx]
  refine ⟨x,?_,?_,hx,hu⟩
  · have hsq : s^2 ≤ x^2 := le_of_mul_le_mul_right
      (by linarith only [hprod,hu] : s^2*(d*e) ≤ x^2*(d*e)) hd'
    have hx0 : 0 ≤ x := by unfold x; positivity
    exact le_of_sq_le_sq hsq hx0
  · apply le_of_mul_le_mul_right _ hd'
    linarith only [hx,mul_le_mul_of_nonneg_right hle he,
      mul_le_mul_of_nonneg_right hle' hd]

/-- The same fixed factor is tested against the cross term and the squared
residual order. The second test only charges the squared residual. -/
theorem score (hs : 0 < s) (ht : s ≤ 1) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hd₁ : 0 ≤ d₁) (he₁ : 0 ≤ e₁) (hle : d₁ ≤ d) (hle' : e₁ ≤ e)
    (hb : 0 ≤ b) (hprod : s^2*d*e < d₁*e₁)
    (hscore : ∑ z ∈ T, g z*(g z-1/3*b) ≤
        89/15*(d-d₁)*(e-e₁) + 2/3*b*((d-d₁)+(e-e₁)))
    (hcross : ∑ z ∈ T, g z*(b-g z) ≤ (d-d₁)*e₁+(e-e₁)*d₁)
    (hmove : ∑ z ∈ T, (b-g z)^2 ≤ 2*(d₁*e₁-s^2*d*e)) :
    (T.card:ℚ)*b^2 ≤ d*e*factor s+3*b*(d+e) := by
  obtain ⟨x,hx,hy,hx₁,hx₂⟩ := fractions hd he hd₁ he₁ hle hle' hs.le hprod
  have ha : 0 ≤ d*e := mul_nonneg hd he
  have hz : 0 ≤ b*(d+e) := by positivity
  have hz' : 0 ≤ b*(d₁+e₁) := by positivity
  rcases curve_bound hs.le ht hx hy with h|h
  · have hmix : (T.card:ℚ)*b^2 =
        3/2*(∑ z ∈ T, g z*(g z-1/3*b)) +
        5/2*(∑ z ∈ T, g z*(b-g z)) + ∑ z ∈ T, (b-g z)^2 := by
      rw [← nsmul_eq_mul,← sum_const,Finset.mul_sum,Finset.mul_sum,
        ← sum_add_distrib,← sum_add_distrib]
      exact sum_congr rfl (fun i _ => by ring)
    have ht' := mul_le_mul_of_nonneg_left h ha
    unfold far at ht'
    linarith only [hmix,hscore,hcross,hmove,hx₁,hx₂,ht',hz,hz']
  · have hmix : scale s * ((T.card:ℚ)*b^2) ≤
        3960*s*(∑ z ∈ T, g z*(g z-1/3*b)) +
        (10000-3960*s)*(∑ z ∈ T, (b-g z)^2) := by
      rw [← nsmul_eq_mul,← sum_const,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,
        ← sum_add_distrib]
      apply sum_le_sum
      intro i hi
      unfold scale
      linarith only [sq_nonneg (100*(b-g i)-33*s*b)]
    have hp : 0 < scale s := by
      unfold scale
      nlinarith only [hs, mul_nonneg hs.le (sub_nonneg.mpr ht)]
    apply le_of_mul_le_mul_left _ hp
    have hg := mul_le_mul_of_nonneg_left hscore (show 0 ≤ 3960*s by positivity)
    have hm := mul_le_mul_of_nonneg_left hmove (show 0 ≤ 10000-3960*s by linarith)
    have hi := mul_le_mul_of_nonneg_left h ha
    have hf := mul_le_mul_of_nonneg_left hx₂
      (show 0 ≤ 2640*s*(89/10)+(20000-7920*s) by linarith)
    have hl : 2640*s ≤ 3*scale s := by
      unfold scale
      nlinarith only [hs,mul_nonneg hs.le (sub_nonneg.mpr ht)]
    have hu := mul_le_mul_of_nonneg_right hl hz
    unfold near at hi
    linarith only [hmix,hg,hm,congrArg (s * ·) hx₁,hf,hi,hu,mul_nonneg hs.le hz']

end Third


/-- Competing scalar estimates for a fixed and a moving factor. -/
def Test (d e b s K N : ℚ) : Prop :=
  d*e*(1-s)*(K+2*s)+b*(d+e) < N*b^2 ∨
  (89/10 ≤ K ∧ 0 ≤ s ∧ s ≤ 1 ∧
    d*e*(1-s)*(K+(1127/1000)*s)+3*b*(d+e) < N*b^2)

/-- For small relative depth a different multiplicity price is available. -/
def Enhanced (d e b s K N u : ℚ) : Prop :=
  Test d e b s K N ∨
  (u ≤ 17/250 ∧ 0 < s ∧ s ≤ 1 ∧ d*e*Third.factor s + 3*b*(d+e) < N*b^2)

section Joint
variable {ι : Type} {T : Finset ι} {d e d₁ e₁ c K s b : ℚ}
variable {g r : ι → ℚ}

private theorem mixed_degree
    (hd : 0 ≤ d) (he : 0 ≤ e) (hd₁ : 0 ≤ d₁) (he₁ : 0 ≤ e₁)
    (h : s^2*d*e ≤ d₁*e₁) : 2*s*d*e ≤ d₁*e+e₁*d := by
  have h₁ := mul_le_mul_of_nonneg_right h (mul_nonneg hd he)
  have h₂ : (2*s*d*e)^2 ≤ (d₁*e+e₁*d)^2 := by
    linarith only [h₁,sq_nonneg (d₁*e-e₁*d)]
  exact le_of_sq_le_sq h₂ (by positivity)

private theorem score_moving
    (hbase : 0 ≤ c) (hpeak : c < 1) (hratio : (1-c)*K=2)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hd₁ : 0 ≤ d₁) (he₁ : 0 ≤ e₁)
    (hb : 0 ≤ b) (hprod : s^2*d*e ≤ d₁*e₁)
    (hscore : ∑ z ∈ T, g z*(g z-c*b) ≤
      2*(d-d₁)*(e-e₁)+(1-c)*b*((d-d₁)+(e-e₁)))
    (hcross : ∑ z ∈ T, g z*(b-g z) ≤ (d-d₁)*e₁+(e-e₁)*d₁)
    (hmove : ∑ z ∈ T, (b-g z)^2 ≤ 2*(d₁*e₁-s^2*d*e)) :
    (T.card:ℚ)*b^2 ≤ d*e*(1-s)*(K+2*s)+b*(d+e) := by
  have hpos : 0 < 1-c := by linarith only [hpeak]
  have hid :
      (1-c)*((T.card:ℚ)*b^2) =
        (∑ z ∈ T, g z*(g z-c*b)) +
        (2-c)*(∑ z ∈ T, g z*(b-g z)) +
        (1-c)*(∑ z ∈ T, (b-g z)^2) := by
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    calc
      _ = ∑ _z ∈ T, (1-c)*b^2 := by rw [sum_const,nsmul_eq_mul];ring
      _ = _ := by apply sum_congr rfl;intro z _;ring
  apply le_of_mul_le_mul_left _ hpos
  have hmix := mul_le_mul_of_nonneg_left (mixed_degree hd he hd₁ he₁ hprod) hbase
  have hskip := mul_nonneg (mul_nonneg hpos.le hb) (add_nonneg hd₁ he₁)
  have hprod' := congrArg (fun a : ℚ => a*(d*e*(1-s))) hratio
  have hw := mul_le_mul_of_nonneg_left hcross (show 0 ≤ 2-c by linarith only [hpeak])
  have hv := mul_le_mul_of_nonneg_left hmove hpos.le
  linarith only [hid,hscore,hv,hw,hmix,hskip,hprod']

/-- The degree discount on the fixed factor is itself forced by the rank.
This avoids using the worst value of the scalar price at every rank. -/
theorem joint_bound {rank u : ℚ}
    (hd : 0 ≤ d) (he : 0 ≤ e) (hd₁ : 0 ≤ d₁) (he₁ : 0 ≤ e₁)
    (hle : d₁ ≤ d) (hle' : e₁ ≤ e) (hb : 0 ≤ b)
    (hbase : 0 ≤ c) (hpeak : c < 1) (hratio : (1-c)*K=2)
    (hord : ∀ z ∈ T, 0 ≤ g z ∧ g z ≤ b ∧ b ≤ g z + r z)
    (hscore : d-d₁ ≤ (1-s^2)*d →
      ∑ z ∈ T, g z*(g z-c*b) ≤ 2*(d-d₁)*(e-e₁)+(1-c)*b*((d-d₁)+(e-e₁)))
    (hcross : ∑ z ∈ T, g z*r z ≤ (d-d₁)*e₁+(e-e₁)*d₁)
    (hvolume : 2*rank + ∑ z ∈ T, (r z)^2 ≤ 2*d₁*e₁+2*(d₁+e₁+1))
    (hthird : u ≤ 17/250 → d-d₁ ≤ (1-s^2)*d →
      ∑ z ∈ T, g z*(g z-1/3*b) ≤
        89/15*(d-d₁)*(e-e₁)+2/3*b*((d-d₁)+(e-e₁)))
    (hcut : Enhanced d e b s K T.card u) :
    rank ≤ d+e+1+s^2*d*e := by
  by_contra! h
  have hn : 0 ≤ ∑ z ∈ T, (r z)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have hlarge : s^2*d*e < d₁*e₁ := by linarith only [h,hvolume,hle,hle',hn]
  have hepos : 0 < e := by
    by_contra! hz
    have : e = 0 := le_antisymm hz he
    have hu : e₁ = 0 := le_antisymm (hle'.trans hz) he₁
    rw [this,hu,mul_zero,mul_zero] at hlarge
    exact lt_irrefl _ hlarge
  have hsmall : d-d₁ ≤ (1-s^2)*d := by
    have haux := mul_le_mul_of_nonneg_left hle' hd₁
    have hd' : s^2*d ≤ d₁ := le_of_mul_le_mul_right (hlarge.le.trans haux) hepos
    linarith only [hd']
  have hcross' : ∑ z ∈ T, g z*(b-g z) ≤ (d-d₁)*e₁+(e-e₁)*d₁ := by
    refine le_trans (sum_le_sum ?_) hcross
    intro z hz
    obtain ⟨hg,_,hr⟩ := hord z hz
    exact mul_le_mul_of_nonneg_left (by linarith only [hr]) hg
  have hmove : ∑ z ∈ T, (b-g z)^2 ≤ 2*(d₁*e₁-s^2*d*e) := by
    have hm : ∑ z ∈ T, (b-g z)^2 ≤ ∑ z ∈ T, (r z)^2 := by
      apply sum_le_sum
      intro z hz
      obtain ⟨_,hg,hr⟩ := hord z hz
      exact pow_le_pow_left₀ (sub_nonneg.mpr hg) (by linarith only [hr]) _
    linarith only [hm,hvolume,hle,hle',h]
  rcases hcut with (hcut|⟨hk,hs,hs',hcut⟩)|⟨hu,hs,ht,hcut⟩
  · exact hcut.not_ge (score_moving hbase hpeak hratio hd he hd₁ he₁ hb hlarge.le
      (hscore hsmall) hcross' hmove)
  · exact hcut.not_ge (Second.score hk hs hs' hpeak hratio hd he hd₁ he₁ hb hlarge.le
      (hscore hsmall) hcross' hmove)
  exact hcut.not_ge (Third.score hs ht hd he hd₁ he₁ hle hle' hb hlarge
    (hthird hu hsmall) hcross' hmove)
end Joint

section Restrictions
open MvPolynomial
variable {k : Type} [Field k]
local notation "R" => MvPolynomial (Fin 2) k
local notation "E" => Fin 2 →₀ ℕ

/-- Test restriction to a prime component by requiring extra zeros. -/
private theorem cut_rank (U W : Submodule k R) [Module.Finite k U] [Module.Finite k W]
    (p : R) (C : ℚ) (hc : 0 ≤ C)
    (hh : ∀ q ∈ U, p ∣ q → q ∈ W.map (LinearMap.mulLeft k p))
    (he : ∀ a : ℕ, ∃ ψ : R →ₗ[k] (Fin a → k),
      ∀ q ∈ U, ψ q = 0 → ¬ p ∣ q → (a:ℚ)+1 ≤ C) :
    (finrank k U:ℚ) ≤ finrank k W + C := by
  let a := ⌊C⌋₊
  obtain ⟨ψ,hψ⟩ := he a
  let φ := ψ.comp U.subtype
  have hker : (LinearMap.ker φ).map U.subtype ≤ W.map (LinearMap.mulLeft k p) := by
    rintro _ ⟨q,hq,rfl⟩
    refine hh q q.property ?_
    by_contra hn
    exact (Nat.lt_floor_add_one C).not_ge (hψ q q.property (LinearMap.mem_ker.mp hq) hn)
  have hk := (Submodule.finrank_mono hker).trans (Submodule.finrank_map_le _ _)
  rw [Submodule.finrank_map_subtype_eq] at hk
  have hr : finrank k (LinearMap.range φ) ≤ a := by
    simpa using (LinearMap.range φ).finrank_le
  have hu : finrank k U ≤ finrank k W + a := by
    have := φ.finrank_range_add_finrank_ker
    omega
  have hu' : (finrank k U:ℚ) ≤ finrank k W + (a:ℚ) := by exact_mod_cast hu
  exact hu'.trans (add_le_add_right (Nat.floor_le hc) _)

private def after (U : Submodule k R) (p : R) := U.comap (LinearMap.mulLeft k p)

private theorem after_finite (U : Submodule k R) [Module.Finite k U] {p : R} (hp : p ≠ 0) :
    Module.Finite k (after U p) := by
  let f : after U p →ₗ[k] U := ((LinearMap.mulLeft k p).comp (after U p).subtype).codRestrict U
    (fun x => x.property)
  apply Module.Finite.of_injective f
  intro x y h
  exact Subtype.ext (mul_left_cancel₀ hp (congrArg Subtype.val h : p*x.val = p*y.val))

private theorem after_cut (U : Submodule k R) (f p q : R)
    (hq : q ∈ after U f) (hd : p ∣ q) :
    q ∈ (after U (f*p)).map (LinearMap.mulLeft k p) := by
  obtain ⟨g,rfl⟩ := hd
  refine ⟨g,?_,rfl⟩
  change f * p * g ∈ U
  rw [mul_assoc]
  exact hq

/-- Add the individual restriction bounds, including repeated prime factors. -/
private theorem charge_factors (U : Submodule k R) [Module.Finite k U]
    {H : R} (hn : H ≠ 0) (price : R → ℚ)
    (hunit : ∀ p, IsUnit p → price p = 0)
    (hprod : ∀ f g, f ≠ 0 → g ≠ 0 → price (f*g) = price f + price g)
    (hcut : ∀ f p : R, Prime p → f*p ∣ H →
      (finrank k (after U f):ℚ) ≤ finrank k (after U (f*p)) + price p) :
    (finrank k U:ℚ) ≤ finrank k (after U H) + price H := by
  have step (q : R) : ∀ f : R, f*q ∣ H →
      (finrank k (after U f):ℚ) ≤ finrank k (after U (f*q)) + price q := by
    induction q using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ =>
      intro f hd
      rw [mul_zero,zero_dvd_iff] at hd
      contradiction
    | h₂ q hq =>
      intro f hd
      have nz : f*q ≠ 0 := ne_zero_of_dvd_ne_zero hn hd
      letI := after_finite U (left_ne_zero_of_mul nz)
      letI := after_finite U nz
      rw [hunit q hq,add_zero]
      apply Nat.cast_le.mpr
      have hle : after U f ≤ (after U (f*q)).map (LinearMap.mulLeft k q) :=
        fun x hx => after_cut _ _ _ _ hx hq.dvd
      exact (Submodule.finrank_mono hle).trans (Submodule.finrank_map_le _ _)
    | h₃ q p hq hp ih =>
      intro f hd
      rw [← mul_assoc] at hd
      have hh := hcut f p hp (dvd_trans (dvd_mul_right _ _) hd)
      rw [← mul_assoc,hprod p q hp.ne_zero hq]
      linarith only [hh,ih (f*p) hd]
  have hu : after U 1 = U := by
    ext x
    change 1*x ∈ U ↔ x ∈ U
    rw [one_mul]
  have h := step H 1 (by simp)
  rw [hu,one_mul] at h
  exact h

variable {ι : Type} (T : Finset ι) (ν : ι → MvPolynomial (Fin 2) k → ℕ)

private def dx (p : R) : ℚ := degreeOf 0 p
private def dy (p : R) : ℚ := degreeOf 1 p
private def pairing (p q : R) : ℚ := dx p * dy q + dy p * dx q
private def base (p q : R) : ℚ := ∑ i ∈ T, (ν i p:ℚ)*ν i q

/-- The off-grid intersection inequality is the only curve estimate used for
the moving part. The map tests at N further points on the prime curve. -/
def OffGrid (H : R) : Prop :=
  ∀ p : R, Prime p → p ∣ H → ∀ N : ℕ, ∃ ψ : R →ₗ[k] (Fin N → k),
    ∀ q : R, ψ q = 0 → ¬ p ∣ q → (N:ℚ) + base T ν p q ≤ pairing p q

private theorem dx_mul {p q : R} (hp : p ≠ 0) (hq : q ≠ 0) :
    dx (p*q) = dx p + dx q := by
  simp [dx,degreeOf_mul_eq hp hq]

private theorem dy_mul {p q : R} (hp : p ≠ 0) (hq : q ≠ 0) :
    dy (p*q) = dy p + dy q := by
  simp [dy,degreeOf_mul_eq hp hq]

private def cost (H : R) (n t : ℕ) (p : R) :=
  (n:ℚ)*(pairing p H - base T ν p H) + t*(dx p+dy p)+base T ν p H

private theorem positive_length {p : R} (hp : Prime p) : 1 ≤ dx p + dy p := by
  have hx : 1 ≤ degreeOf 0 p + degreeOf 1 p := by
    by_contra! h
    let m : MonomialOrder (Fin 2) := MonomialOrder.lex
    have hd : m.degree p = 0 := by
      apply Finsupp.ext
      intro i
      have hh : m.degree p i ≤ degreeOf i p :=
        degreeOf_le_iff.mp le_rfl _ ((m.degree_mem_support_iff p).mpr hp.ne_zero)
      rw [Finsupp.zero_apply]
      fin_cases i <;> norm_num at hh ⊢ <;> omega
    apply hp.not_isUnit
    have hc : IsUnit (m.leadingCoeff p) := isUnit_iff_ne_zero.mpr
      (m.leadingCoeff_ne_zero_iff.mpr hp.ne_zero)
    rw [m.eq_C_of_degree_eq_zero hd]
    exact hc.map C
  unfold dx dy
  exact_mod_cast hx

/-- Orders of vanishing are additive on products of nonzero polynomials.
An order condition is a linear subspace, with zero included at all orders. -/
structure Orders : Prop where
  prod : ∀ i ∈ T, ∀ f g : R, f ≠ 0 → g ≠ 0 → ν i (f*g) = ν i f + ν i g
  sub : ∀ i ∈ T, ∀ n : ℕ, ∃ U : Submodule k R, ∀ f : R, f ∈ U ↔ f = 0 ∨ n ≤ ν i f

variable {T ν}

private theorem inner_add (a : Orders (k:=k) T ν) {f g : R} (hf : f ≠ 0) (hg : g ≠ 0) (H : R) :
    base T ν (f*g) H = base T ν f H + base T ν g H := by
  unfold base
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [a.prod i hi _ _ hf hg,Nat.cast_add,add_mul]

private theorem cost_add (a : Orders (k:=k) T ν) {f g : R} (hf : f ≠ 0) (hg : g ≠ 0)
    (H : R) (n t : ℕ) :
    cost T ν H n t (f*g) = cost T ν H n t f + cost T ν H n t g := by
  unfold cost pairing
  rw [inner_add a hf hg,dx_mul hf hg,dy_mul hf hg]
  ring

private theorem cost_unit (a : Orders (k:=k) T ν) {p : R} (hp : IsUnit p) (H : R) (n t : ℕ) :
    cost T ν H n t p = 0 := by
  obtain ⟨q,hq⟩ := (hp.dvd : p ∣ (1:R))
  have hq0 : q ≠ 0 := right_ne_zero_of_mul (hq ▸ (one_ne_zero : (1:R) ≠ 0) : p*q ≠ 0)
  have h₀ := dx_mul hp.ne_zero hq0
  have h₁ := dy_mul hp.ne_zero hq0
  rw [← hq] at h₀ h₁
  have hx : dx p = 0 := by
    have ho : dx (1:R) = 0 := by simp [dx]
    linarith only [h₀,ho,show 0 ≤ dx q by unfold dx;positivity,show 0 ≤ dx p by unfold dx;positivity]
  have hy : dy p = 0 := by
    have ho : dy (1:R) = 0 := by simp [dy]
    linarith only [h₁,ho,show 0 ≤ dy q by unfold dy;positivity,show 0 ≤ dy p by unfold dy;positivity]
  have hz : base T ν p H = 0 := by
    apply sum_eq_zero
    intro i hi
    have hn := a.prod i hi 1 1 one_ne_zero one_ne_zero
    rw [one_mul] at hn
    have hm := a.prod i hi _ _ hp.ne_zero hq0
    rw [← hq] at hm
    rw [show ν i p = 0 by omega,Nat.cast_zero,zero_mul]
  simp [cost,pairing,hx,hy,hz]

private def meets (T : Finset ι) (ν : ι → MvPolynomial (Fin 2) k → ℕ) (H : R) (n t : ℕ) (q : R) :=
  dx q ≤ (n:ℚ)*dx H + ((t:ℚ)-1) ∧ dy q ≤ (n:ℚ)*dy H + ((t:ℚ)-1) ∧
    ∀ i ∈ T, n*ν i H ≤ ν i q

private theorem restricted_pairing (a : Orders (k:=k) T ν) {f p q H : R} {n t : ℕ}
    (hf : f ≠ 0) (hq : q ≠ 0) (hdiv : f ∣ H) (hn : H ≠ 0)
    (hb : meets T ν H n t (f*q)) :
    pairing p q - base T ν p q + (dx p + dy p) ≤ cost T ν H n t p := by
  obtain ⟨c,hc⟩ := hdiv
  have hc0 : c ≠ 0 := right_ne_zero_of_mul (hc ▸ hn : f*c ≠ 0)
  obtain ⟨hd,he,ho⟩ := hb
  rw [dx_mul hf hq] at hd
  rw [dy_mul hf hq] at he
  have hsum : (n:ℚ)*base T ν p H ≤ base T ν p q + base T ν p H := by
    unfold base
    rw [mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    have hm := ho i hi
    rw [a.prod i hi f q hf hq] at hm
    have hr : ν i H = ν i f + ν i c := by rw [hc]; exact a.prod i hi _ _ hf hc0
    have hv : (n:ℚ)*ν i H ≤ (ν i q:ℚ)+ν i H :=
      by exact_mod_cast (show n*ν i H ≤ ν i q+ν i H by omega)
    linarith only [mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α:=ℚ) (ν i p))]
  have hd' : dx q ≤ n*dx H + ((t:ℚ)-1) := (le_add_of_nonneg_left
    (show 0 ≤ dx f by unfold dx; positivity)).trans hd
  have he' : dy q ≤ n*dy H + ((t:ℚ)-1) := (le_add_of_nonneg_left
    (show 0 ≤ dy f by unfold dy; positivity)).trans he
  unfold cost pairing
  linarith only [hsum,mul_le_mul_of_nonneg_left hd' (show 0 ≤ dy p by unfold dy; positivity),
    mul_le_mul_of_nonneg_left he' (show 0 ≤ dx p by unfold dx; positivity)]

private theorem cost_nonneg {p H : R} (n t : ℕ) (h : base T ν p H ≤ pairing p H) :
    0 ≤ cost T ν H n t p := by
  have hn : 0 ≤ base T ν p H := sum_nonneg fun _ _ => by positivity
  have hx : 0 ≤ dx p := Nat.cast_nonneg _
  have hy : 0 ≤ dy p := Nat.cast_nonneg _
  unfold cost
  exact add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr h))
    (mul_nonneg (Nat.cast_nonneg _) (add_nonneg hx hy))) hn

private theorem bill_step (a : Orders (k:=k) T ν) {H : R} (hn : H ≠ 0) (he : OffGrid T ν H)
    (hm : ∀ p, Prime p → p ∣ H → base T ν p H ≤ pairing p H)
    {n t : ℕ} (U : Submodule k R) [Module.Finite k U]
    (h : ∀ q ∈ U, q ≠ 0 → meets T ν H n t q) :
    (finrank k U:ℚ) ≤ finrank k (after U H) + cost T ν H n t H := by
  refine charge_factors U hn _ (fun p hp => cost_unit a hp H n t)
    (fun f g hf hg => cost_add a hf hg H n t) ?_
  intro f p hp hd
  have hd' := dvd_trans (dvd_mul_left p f) hd
  have hf' := dvd_trans (dvd_mul_right f p) hd
  have hn' := ne_zero_of_dvd_ne_zero hn hd
  have hf := left_ne_zero_of_mul hn'
  letI := after_finite U hn'
  letI := after_finite U hf
  refine cut_rank _ _ p _ (cost_nonneg _ _ (hm p hp hd')) (after_cut U f p) ?_
  intro N
  obtain ⟨ψ,hψ⟩ := he p hp hd' N
  refine ⟨ψ,?_⟩
  intro q hq hz hz'
  have hq0 : q ≠ 0 := fun e => hz' (e.symm ▸ dvd_zero p)
  have hc := restricted_pairing (p := p) a hf hq0 hf' hn (h _ hq (mul_ne_zero hf hq0))
  linarith only [hψ q hz hz',hc,positive_length hp]

private def boxSet (w : Fin 2 → ℕ) := {a : E | ∀ l, a l ≤ w l}
private def box (k : Type) [Field k] (w : Fin 2 → ℕ) :=
  restrictSupport k (boxSet w)

private def boxEquiv (w : Fin 2 → ℕ) : boxSet w ≃ (∀ l, Fin (w l + 1)) where
  toFun := fun x i => ⟨x.val i,Nat.lt_succ_iff.mpr (x.property i)⟩
  invFun := fun f => ⟨Finsupp.equivFunOnFinite.symm (fun i => (f i).val),
    fun i => Nat.le_of_lt_succ (f i).isLt⟩
  left_inv := fun x => Subtype.ext (by ext; rfl)
  right_inv := fun f => by ext; rfl

private theorem box_size (w : Fin 2 → ℕ) :
    Module.Finite k (box k w) ∧ finrank k (box k w) = (w 0+1)*(w 1+1) := by
  letI := Fintype.ofEquiv _ (boxEquiv w).symm
  refine ⟨Module.Finite.of_basis (basisRestrictSupport k _),?_⟩
  rw [box,finrank_eq_card_basis (basisRestrictSupport k _),Fintype.card_congr (boxEquiv w)]
  simp [Fintype.card_pi,Fin.prod_univ_two]

private theorem box_mem {w : Fin 2 → ℕ} {q : R} :
    q ∈ box k w ↔ ∀ i, degreeOf i q ≤ w i := by
  rw [box,mem_restrictSupport_iff]
  constructor
  · exact fun h i => degreeOf_le_iff.mpr (fun z hz => h hz i)
  · exact fun h z hz i => degreeOf_le_iff.mp (h i) z hz

private theorem ord_pow (a : Orders (k:=k) T ν) {i : ι} (hi : i ∈ T) {q : R} (hq : q ≠ 0) (n : ℕ) :
    ν i (q^n) = n * ν i q := by
  induction n with
  | zero =>
    have := a.prod i hi 1 1 one_ne_zero one_ne_zero
    rw [one_mul] at this
    rw [pow_zero,zero_mul]
    omega
  | succ n ih =>
    rw [pow_succ,a.prod i hi _ _ (pow_ne_zero _ hq) hq,ih,Nat.succ_mul]

private theorem mobile_base (a : Orders (k:=k) T ν) {H : R}
    (hm : OffGrid T ν H) {V : Submodule k R}
    (hfree : ∀ p : R, Prime p → p ∣ H → ∃ f ∈ V, ¬ p ∣ f)
    (hdeg : ∀ f ∈ V, ∀ i, degreeOf i f ≤ degreeOf i H)
    (hord : ∀ f ∈ V, f ≠ 0 → ∀ i ∈ T, ν i H ≤ ν i f)
    (p : R) (hp : Prime p) (hd : p ∣ H) : base T ν p H ≤ pairing p H := by
  obtain ⟨f,hf,hn⟩ := hfree p hp hd
  obtain ⟨ψ,hψ⟩ := hm p hp hd 0
  have he := hψ f (by ext i; exact Fin.elim0 i) hn
  rw [Nat.cast_zero,zero_add] at he
  have hf₀ : f ≠ 0 := by rintro rfl; exact hn (dvd_zero _)
  refine le_trans ?_ (he.trans ?_)
  · apply sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hord f hf hf₀ _ hi)) (Nat.cast_nonneg _)
  · exact add_le_add
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hdeg f hf 1)) (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hdeg f hf 0)) (Nat.cast_nonneg _))

private theorem after_le (a : Orders (k:=k) T ν) {H : R} (hn : H ≠ 0)
    (W : T → ℕ → Submodule k R)
    (hw : ∀ i j q, q ∈ W i j ↔ q = 0 ∨ j ≤ ν i.val q)
    (t n : ℕ) (U : ℕ → Submodule k R)
    (hu : ∀ n q, q ∈ U n ↔
      (∀ i, degreeOf i q ≤ n * degreeOf i H + (t-1)) ∧
      (∀ i : T, q ∈ W i (n * ν i.val H))) :
    after (U (n+1)) H ≤ U n := by
  intro q hq
  by_cases hz : q = 0
  · rw [hz];exact Submodule.zero_mem _
  obtain ⟨hd,ho⟩ := (hu (n+1) (H*q)).mp hq
  refine (hu n q).mpr ⟨?_,?_⟩
  · intro i
    have hh := hd i
    rw [degreeOf_mul_eq hn hz,Nat.succ_mul] at hh
    omega
  · intro i
    have hh := ((hw _ _ _).mp (ho i)).resolve_left (mul_ne_zero hn hz)
    rw [a.prod i.val i.property H q hn hz,Nat.succ_mul] at hh
    exact (hw _ _ _).mpr (Or.inr (by omega))

/-- The moving linear system has no fixed curve. H attains the maximum
degrees and the minimum orders, simultaneously at the marked points. -/
theorem volume (V : Submodule k R) [Module.Finite k V]
    (a : Orders (k:=k) T ν) {H : R} (hn : H ≠ 0) (hm : OffGrid T ν H)
    (hfree : ∀ p : R, Prime p → p ∣ H → ∃ f ∈ V, ¬ p ∣ f)
    (hdeg : ∀ f ∈ V, ∀ i, degreeOf i f ≤ degreeOf i H)
    (hord : ∀ f ∈ V, f ≠ 0 → ∀ i ∈ T, ν i H ≤ ν i f) :
    2*(finrank k V:ℚ) + (∑ i ∈ T, (ν i H:ℚ)^2) ≤
      2*(degreeOf 0 H:ℚ)*degreeOf 1 H+2*((degreeOf 0 H:ℚ)+degreeOf 1 H+1) := by
  classical
  have hs : (∑ i ∈ T, (ν i H:ℚ)^2) = base T ν H H := by simp [base,sq]
  rw [hs]
  refine moving_volume (d:=dx H) (e:=dy H) (H:=base T ν H H) ?_
  intro t ht
  choose W hw using (fun i : T => fun n => a.sub i.val i.property n)
  let w := fun (n : ℕ) (i : Fin 2) => n * degreeOf i H + (t-1)
  let U := fun n => box k (w n) ⊓ ⨅ i : T, W i (n*ν i.val H)
  have hu (n : ℕ) (q : R) : q ∈ U n ↔
      (∀ i, degreeOf i q ≤ n * degreeOf i H + (t-1)) ∧
      (∀ i : T, q ∈ W i (n * ν i.val H)) := by
    unfold U
    rw [Submodule.mem_inf,box_mem,Submodule.mem_iInf]
  have sub (n : ℕ) : U n ≤ box k (w n) := inf_le_left
  have finite (n : ℕ) : Module.Finite k (U n) := by
    letI := (box_size (k:=k) (w n)).1
    exact Submodule.finiteDimensional_of_le (sub n)
  refine ⟨U,finite,?_,?_,?_⟩
  · intro f hf l hl
    by_cases hz : f = 0
    · rw [hz,zero_pow ht.ne',zero_mul]
      exact Submodule.zero_mem _
    refine (hu _ _).mpr ⟨?_,?_⟩
    · intro i
      have hm' : monomial l (1:k) ≠ 0 := by simp
      rw [degreeOf_mul_eq (pow_ne_zero _ hz) hm',degreeOf_monomial_eq _ _ one_ne_zero,
        degreeOf_pow_eq _ _ _ hz]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (hdeg f hf i)) (Nat.le_sub_one_of_lt (hl i))
    · intro i
      have hm' : monomial l (1:k) ≠ 0 := by simp
      apply (hw _ _ _).mpr
      right
      rw [a.prod i.val i.property _ _ (pow_ne_zero _ hz) hm',ord_pow a i.property hz]
      exact (Nat.mul_le_mul_left _ (hord f hf hz i.val i.property)).trans (Nat.le_add_right ..)
  · obtain ⟨hfin,hsize⟩ := box_size (k:=k) (w 0)
    letI := hfin
    have hu0 := (Submodule.finrank_mono (sub 0)).trans_eq hsize
    simp only [w,zero_mul,zero_add,Nat.sub_add_cancel ht] at hu0
    rw [sq]
    exact_mod_cast hu0
  · intro n
    letI := finite n
    letI := finite (n+1)
    have hstep := bill_step (n:=n+1) (t:=t) a hn hm
      (mobile_base a hm hfree hdeg hord) (U (n+1)) (by
        intro q hq hq0
        obtain ⟨hd,ho⟩ := (hu _ _).mp hq
        refine ⟨?_,?_,?_⟩
        · have h0 := Nat.cast_le (α:=ℚ) |>.mpr (hd 0)
          rw [Nat.cast_add,Nat.cast_sub ht] at h0
          unfold dx
          push_cast at h0 ⊢
          linarith only [h0]
        · have h1 := Nat.cast_le (α:=ℚ) |>.mpr (hd 1)
          rw [Nat.cast_add,Nat.cast_sub ht] at h1
          unfold dy
          push_cast at h1 ⊢
          linarith only [h1]
        · exact fun i hi => ((hw _ _ _).mp (ho ⟨i,hi⟩)).resolve_left hq0)
    have hu' : (finrank k (after (U (n+1)) H):ℚ) ≤ finrank k (U n) :=
      Nat.cast_le.mpr (Submodule.finrank_mono (after_le a hn W hw t n U hu))
    unfold cost pairing at hstep
    push_cast at hstep
    linarith only [hstep,hu']
end Restrictions

section ExtraPoints
open MvPolynomial
variable {k : Type} [Field k] [IsAlgClosed k]
local notation "R" => MvPolynomial (Fin 2) k
local notation "Point" => Fin 2 → k

private theorem infinite_curve {p : R} (hp : Prime p) :
    (zeroLocus k (Ideal.span {p})).Infinite := by
  classical
  have hj : ∃ j : Fin 2, 0 < degreeOf j p := by
    have hl := positive_length hp
    by_contra! h
    have h₀ := Nat.eq_zero_of_le_zero (h 0)
    have h₁ := Nat.eq_zero_of_le_zero (h 1)
    norm_num [dx,dy,h₀,h₁] at hl
  obtain ⟨j,hj⟩ := hj
  obtain ⟨i,hi⟩ := exists_ne j
  intro hfin
  let S := hfin.toFinset
  let q : Point → R := fun x => X i - C (x i)
  have hn (x : Point) : q x ≠ 0 := by
    intro h
    have he := congrArg (degreeOf i) (sub_eq_zero.mp h : (X i:R) = C (x i))
    simp [degreeOf_C] at he
  let F := ∏ x ∈ S, q x
  have hf : F ≠ 0 := prod_ne_zero_iff.mpr (fun x _ => hn x)
  have hf₀ : F ∈ vanishingIdeal k (zeroLocus k (Ideal.span {p})) := by
    apply mem_vanishingIdeal_iff.mpr
    intro x hx
    unfold F
    rw [map_prod]
    exact prod_eq_zero (show x ∈ S by simpa [S] using hx) (by simp [q])
  have hpr := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  rw [vanishingIdeal_zeroLocus_eq_radical,hpr.radical,Ideal.mem_span_singleton] at hf₀
  have hv : degreeOf j F = 0 := by
    unfold F
    apply Nat.eq_zero_of_le_zero
    refine (degreeOf_prod_le _ _ _).trans ?_
    have he (x : Point) : degreeOf j (q x) = 0 := by
      apply Nat.eq_zero_of_le_zero
      refine (degreeOf_sub_le _ _ _).trans ?_
      simp [degreeOf_C,degreeOf_X_of_ne (Ne.symm hi)]
    simp [he]
  obtain ⟨g,hg⟩ := hf₀
  have hg₀ : g ≠ 0 := right_ne_zero_of_mul (by rw [← hg];exact hf : p*g ≠ 0)
  rw [hg,degreeOf_mul_eq hp.ne_zero hg₀] at hv
  omega

/-- Allow all finite sets of points in the bidegree intersection inequality.
Only the original set T has to satisfy a point price. -/
theorem off_grid {ν : Point → R → ℕ} (T : Finset Point) (H : R)
    (hv : ∀ x f, f ≠ 0 → aeval x f = 0 → 1 ≤ ν x f)
    (hc : ∀ (p q : R), Prime p → ¬ p ∣ q → ∀ S : Finset Point,
      ∑ x ∈ S, (ν x p:ℚ)*ν x q ≤
        (degreeOf 0 p:ℚ)*degreeOf 1 q+(degreeOf 1 p:ℚ)*degreeOf 0 q) :
    OffGrid T ν H := by
  classical
  intro p hp _ N
  obtain ⟨A,ha,hN⟩ := ((infinite_curve hp).sdiff T.finite_toSet).exists_subset_card_eq N
  let j : A ≃ Fin N := Fintype.equivFinOfCardEq (by simpa using hN)
  let ψ : R →ₗ[k] (Fin N → k) :=
    LinearMap.pi fun i => (aeval (j.symm i).val : R →ₐ[k] k).toLinearMap
  refine ⟨ψ,?_⟩
  intro q hq hn
  have hdis : Disjoint A T :=
    disjoint_left.mpr fun x hx => (ha hx).2
  have ht := hc p q hp hn (A ∪ T)
  rw [sum_union hdis] at ht
  refine le_trans (add_le_add_left ?_ _) ht
  calc
    (N:ℚ) = ∑ _x ∈ A, (1:ℚ) := by simp [hN]
    _ ≤ _ := by
      apply sum_le_sum
      intro x hx
      have h₀ := (ha hx).1 p (Ideal.subset_span (Set.mem_singleton p))
      have h₁ : aeval x q = 0 := by
        have hh : aeval (j.symm (j ⟨x,hx⟩)).val q = 0 := congrFun hq (j ⟨x,hx⟩)
        simpa using hh
      have hq₀ : q ≠ 0 := by rintro rfl;exact hn (dvd_zero _)
      have h₂ : (1:ℚ) ≤ ν x p := by exact_mod_cast hv x p hp.ne_zero h₀
      have h₃ : (1:ℚ) ≤ ν x q := by exact_mod_cast hv x q hq₀ h₁
      exact one_le_mul_of_one_le_of_one_le h₂ h₃
end ExtraPoints

section RemoveFixedPart
open MvPolynomial
variable {k : Type} [Field k]
local notation "R" => MvPolynomial (Fin 2) k
local notation "E" => Fin 2 →₀ ℕ
variable {ι : Type} {T : Finset ι} {ν : ι → MvPolynomial (Fin 2) k → ℕ}

private theorem greatest {A : Type} (P : A → Prop) (f : A → ℕ)
    (hne : ∃ x, P x) (b : ℕ) (hb : ∀ x, P x → f x ≤ b) :
    ∃ x, P x ∧ ∀ y, P y → f y ≤ f x := by
  classical
  let s := (range (b+1)).filter fun n => ∃ x, P x ∧ f x = n
  have mem (x) (h : P x) : f x ∈ s :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hb _ h)),x,h,rfl⟩
  obtain ⟨x,hx⟩ := hne
  have hs : s.Nonempty := ⟨_,mem x hx⟩
  obtain ⟨z,hz,h⟩ := (mem_filter.mp (max'_mem s hs)).2
  exact ⟨z,hz,fun y hy => h.symm ▸ (le_max' s _ (mem y hy))⟩

private theorem prime_cover (g : R) (hg : g ≠ 0) :
    ∃ D : Finset R, (∀ p ∈ D, Prime p) ∧
      ∀ f : R, (∀ p ∈ D, ¬ p ∣ f) → IsRelPrime g f := by
  classical
  induction g using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => contradiction
  | h₂ g hu =>
    refine ⟨∅,by simp,fun f _ a h _ => ?_⟩
    exact isUnit_of_dvd_unit h hu
  | h₃ g p hg₀ hp ih =>
    obtain ⟨D,hD,hc⟩ := ih hg₀
    refine ⟨insert p D,?_,?_⟩
    · intro q hq
      rcases mem_insert.mp hq with rfl|h
      · exact hp
      exact hD _ h
    · intro f h
      exact (hp.irreducible.isRelPrime_iff_not_dvd.mpr (h p (mem_insert_self ..))).mul_left
        (hc _ (fun q hq => h q (mem_insert_of_mem hq)))

private theorem fixed_factor (V : Submodule k R) (hne : ∃ f ∈ V, f ≠ 0) :
    ∃ G : R, G ≠ 0 ∧ (∀ f ∈ V, G ∣ f) ∧
      ∀ p : R, Prime p → ∃ q ∈ after V G, ¬ p ∣ q := by
  obtain ⟨f,hf,hf₀⟩ := hne
  let P : R → Prop := fun g => g ≠ 0 ∧ ∀ x ∈ V, g ∣ x
  let w : R → ℕ := fun g => degreeOf 0 g + degreeOf 1 g
  have hb (g) (hg : P g) : w g ≤ w f := by
    obtain ⟨x,hx⟩ := hg.2 _ hf
    have hx₀ : x ≠ 0 := right_ne_zero_of_mul (show g*x ≠ 0 by rw [← hx];exact hf₀)
    unfold w
    rw [hx,degreeOf_mul_eq hg.1 hx₀,degreeOf_mul_eq hg.1 hx₀]
    omega
  obtain ⟨G,hG,hmax⟩ := greatest P w ⟨1,one_ne_zero,fun x _ => one_dvd _⟩ (w f) hb
  refine ⟨G,hG.1,hG.2,?_⟩
  intro p hp
  by_contra! hall
  have hdiv : P (G*p) := by
    refine ⟨mul_ne_zero hG.1 hp.ne_zero,?_⟩
    intro x hx
    obtain ⟨q,rfl⟩ := hG.2 x hx
    exact mul_dvd_mul_left _ (hall q hx)
  have hm := hmax _ hdiv
  unfold w at hm
  rw [degreeOf_mul_eq hG.1 hp.ne_zero,degreeOf_mul_eq hG.1 hp.ne_zero] at hm
  have hpos : 1 ≤ degreeOf 0 p + degreeOf 1 p := by
    have h := positive_length hp
    unfold dx dy at h
    exact_mod_cast h
  omega

private theorem regular_member [Infinite k] (a : Orders (k:=k) T ν)
    (V : Submodule k R) (hne : ∃ f ∈ V, f ≠ 0)
    (hfree : ∀ p : R, Prime p → ∃ q ∈ V, ¬ p ∣ q)
    (bound : Fin 2 → ℕ) (hb : ∀ f ∈ V, ∀ i, degreeOf i f ≤ bound i)
    {G : R} (hg : G ≠ 0) :
    ∃ H ∈ V, H ≠ 0 ∧ IsRelPrime G H ∧
      (∀ f ∈ V, ∀ i, degreeOf i f ≤ degreeOf i H) ∧
      (∀ f ∈ V, f ≠ 0 → ∀ i ∈ T, ν i H ≤ ν i f) := by
  classical
  obtain ⟨D,hD,hcop⟩ := prime_cover G hg
  obtain ⟨f,hf,hf₀⟩ := hne
  have slope (i : Fin 2) : ∃ U : Submodule k R, ¬ V ≤ U ∧
      ∀ g : R, g ∉ U → ∀ x ∈ V, degreeOf i x ≤ degreeOf i g := by
    obtain ⟨q,hq,hmax⟩ := greatest (fun q => q ∈ V ∧ q ≠ 0)
      (degreeOf i) ⟨f,hf,hf₀⟩ (bound i) (fun g hg => hb g hg.1 i)
    let U := restrictSupport k {m : E | m i < degreeOf i q}
    refine ⟨U,?_,?_⟩
    · intro h
      have hu := (mem_restrictSupport_iff k).mp (h hq.1)
      obtain ⟨m,hm,hdeg⟩ := Finset.exists_mem_eq_sup _ ((support_nonempty).mpr hq.2)
        (fun m => m i)
      have hs : m i < degreeOf i q := hu hm
      rw [degreeOf_eq_sup,hdeg] at hs
      exact lt_irrefl _ hs
    · intro g hg x hx
      by_cases hz : x = 0
      · simp [hz]
      refine le_trans (hmax x ⟨hx,hz⟩) ?_
      by_contra! h
      apply hg
      exact (mem_restrictSupport_iff k).mpr (fun m hm =>
        (degreeOf_le_iff.mp (le_refl (degreeOf i g)) m hm).trans_lt h)
  have avoid (p : D) : ∃ U : Submodule k R, ¬ V ≤ U ∧ ∀ g : R, g ∉ U → ¬ p.val ∣ g := by
    let U := (Ideal.span {p.val} : Ideal R).restrictScalars k
    refine ⟨U,?_,fun g hn h => hn (Ideal.mem_span_singleton.mpr h)⟩
    obtain ⟨q,hq,hn⟩ := hfree p.val (hD p.val p.property)
    exact fun h => hn (Ideal.mem_span_singleton.mp (h hq))
  have orders (i : T) : ∃ U : Submodule k R, ¬ V ≤ U ∧
      ∀ g ∈ V, g ∉ U → ∀ x ∈ V, x ≠ 0 → ν i.val g ≤ ν i.val x := by
    have h : ∃ n, ∃ q ∈ V, q ≠ 0 ∧ ν i.val q = n := ⟨_,f,hf,hf₀,rfl⟩
    obtain ⟨q,hq,hn,he⟩ := Nat.find_spec h
    obtain ⟨U,hu⟩ := a.sub _ i.property (Nat.find h + 1)
    refine ⟨U,?_,?_⟩
    · intro h'
      have := ((hu _).mp (h' hq)).resolve_left hn
      omega
    · intro g _ hn' x hx hx₀
      have hg : ν i.val g ≤ Nat.find h := by
        by_contra! ha
        exact hn' ((hu _).mpr (Or.inr ha))
      exact hg.trans (Nat.find_min' h ⟨x,hx,hx₀,rfl⟩)
  choose U hU hu using slope
  choose J hJ hj using avoid
  choose L hL hl using orders
  let A : Fin 2 ⊕ (↥D ⊕ ↥T) → Submodule k R := Sum.elim U (Sum.elim J L)
  have hA : ∀ i, ¬ V ≤ A i := by
    rintro (i|i|i)
    · exact hU i
    · exact hJ i
    · exact hL i
  have hbad (i) : (A i).comap V.subtype ≠ ⊤ := by
    intro h
    apply hA i
    intro g hg
    exact (show (⟨g,hg⟩ : V) ∈ (A i).comap V.subtype by rw [h];exact Submodule.mem_top)
  obtain ⟨g,hg'⟩ := Submodule.exists_forall_notMem_of_forall_ne_top _ hbad
  have hdeg (i) : g.val ∉ U i := hg' (.inl i)
  have hgn : g.val ≠ 0 := fun h => hdeg 0 (h.symm ▸ (U 0).zero_mem)
  refine ⟨g.val,g.property,hgn,hcop g.val ?_,fun x hx i => hu i g.val (hdeg i) x hx,?_⟩
  · exact fun p hp => hj ⟨p,hp⟩ _ (hg' (.inr (.inl ⟨p,hp⟩)))
  · exact fun x hx hx₀ i hi => hl ⟨i,hi⟩ _ g.property (hg' (.inr (.inr ⟨i,hi⟩))) _ hx hx₀
end RemoveFixedPart

section Interpolation
open MvPolynomial
variable {k : Type} [Field k] [IsAlgClosed k]
local notation "R" => MvPolynomial (Fin 2) k
local notation "Point" => Fin 2 → k

/-- Multiplicity intersection on arbitrary finite sets and the scalar
point price at the specified marked set imply a simultaneous dimension bound.
The supplied score is needed only for the reduced depth (1-s²)d. -/
theorem interpolate {ν : Point → R → ℕ} {T : Finset Point}
    (a : Orders (k:=k) T ν)
    (hv : ∀ x f, f ≠ 0 → aeval x f = 0 → 1 ≤ ν x f)
    (hc : ∀ (p q : R), p ≠ 0 → q ≠ 0 → IsRelPrime p q → ∀ S : Finset Point,
      ∑ x ∈ S, (ν x p:ℚ)*ν x q ≤
        (degreeOf 0 p:ℚ)*degreeOf 1 q+(degreeOf 1 p:ℚ)*degreeOf 0 q)
    {d e b : ℕ} {s c K u : ℚ} (hbase : 0 ≤ c) (hpeak : c < 1)
    (hratio : (1-c)*K=2)
    (hprice : ∀ G : R, G ≠ 0 → (degreeOf 1 G:ℚ) ≤ (1-s^2)*d →
      ∑ x ∈ T, min (b:ℚ) (ν x G) * (min (b:ℚ) (ν x G) - c*b) ≤
        2*(degreeOf 0 G:ℚ)*degreeOf 1 G + (1-c)*b*((degreeOf 0 G:ℚ)+degreeOf 1 G))
    (hthird : u ≤ 17/250 → ∀ G : R, G ≠ 0 → (degreeOf 1 G:ℚ) ≤ (1-s^2)*d →
      ∑ x ∈ T, min (b:ℚ) (ν x G) * (min (b:ℚ) (ν x G) - 1/3*b) ≤
        89/15*(degreeOf 0 G:ℚ)*degreeOf 1 G + 2/3*b*((degreeOf 0 G:ℚ)+degreeOf 1 G))
    (hcut : Enhanced d e b s K T.card u)
    (V : Submodule k R) [Module.Finite k V]
    (hdeg : ∀ f ∈ V, degreeOf 0 f ≤ e ∧ degreeOf 1 f ≤ d)
    (hord : ∀ f ∈ V, f ≠ 0 → ∀ i ∈ T, b ≤ ν i f) :
    (finrank k V:ℚ) ≤ (d:ℚ)+e+1+s^2*d*e := by
  classical
  by_cases hne : ∃ f ∈ V, f ≠ 0
  case neg =>
    have hz : V = ⊥ := by
      apply eq_bot_iff.mpr
      intro x hx
      have hh : x = 0 := by by_contra he;exact hne ⟨x,hx,he⟩
      rw [hh]
      exact Submodule.zero_mem _
    rw [hz,finrank_bot,Nat.cast_zero]
    positivity
  obtain ⟨G,hg,hdiv,hfree⟩ := fixed_factor V hne
  let W := after V G
  letI : Module.Finite k W := after_finite V hg
  have hne' : ∃ f ∈ W, f ≠ 0 := by
    obtain ⟨f,hf,hf₀⟩ := hne
    obtain ⟨g,rfl⟩ := hdiv _ hf
    exact ⟨g,hf,right_ne_zero_of_mul hf₀⟩
  have hw (f) (hf : f ∈ W) (i : Fin 2) : degreeOf i f ≤ ![e,d] i := by
    by_cases h : f = 0
    · simp [h]
    have hu : degreeOf i (G*f) ≤ ![e,d] i := by
      obtain ⟨hl,hr⟩ := hdeg (G*f) hf
      fin_cases i
      · exact hl
      · exact hr
    rw [degreeOf_mul_eq hg h] at hu
    exact (Nat.le_add_left ..).trans hu
  obtain ⟨H,hH,hn,hcop,hd,ho⟩ := regular_member a W hne' hfree _ hw hg
  have ht := hdeg (G*H) hH
  rw [degreeOf_mul_eq hg hn,degreeOf_mul_eq hg hn] at ht
  have h₀ : dx G + dx H ≤ (e:ℚ) := by unfold dx;exact_mod_cast ht.1
  have h₁ : dy G + dy H ≤ (d:ℚ) := by unfold dy;exact_mod_cast ht.2
  have hx : dx G ≤ (e:ℚ)-dx H := by linarith only [h₀]
  have hy : dy G ≤ (d:ℚ)-dy H := by linarith only [h₁]
  have hx₀ : 0 ≤ dx G := Nat.cast_nonneg _
  have hy₀ : 0 ≤ dy G := Nat.cast_nonneg _
  have hx₁ : 0 ≤ dx H := Nat.cast_nonneg _
  have hy₁ : 0 ≤ dy H := Nat.cast_nonneg _
  have hx' := hx₀.trans hx
  have hy' := hy₀.trans hy
  have hor : OffGrid T ν H :=
    off_grid T H hv (fun p q hp hq S => hc p q hp.ne_zero
      (by rintro rfl;exact hq (dvd_zero _)) (hp.irreducible.isRelPrime_iff_not_dvd.mpr hq) S)
  have hvol := volume W a hn hor (fun p hp _ => hfree p hp) hd ho
  have hsub : V ≤ W.map (LinearMap.mulLeft k G) := by
    intro f hf
    obtain ⟨g,rfl⟩ := hdiv _ hf
    exact ⟨g,hf,rfl⟩
  have hrank : (finrank k V:ℚ) ≤ finrank k W := Nat.cast_le.mpr
    ((Submodule.finrank_mono hsub).trans (Submodule.finrank_map_le _ _))
  let g : Point → ℚ := fun i => min (b:ℚ) (ν i G)
  let r : Point → ℚ := fun i => ν i H
  refine joint_bound (T:=T) (d₁:=dy H) (e₁:=dx H) (g:=g) (r:=r)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) hy₁ hx₁ (sub_nonneg.mp hy') (sub_nonneg.mp hx')
    (Nat.cast_nonneg _) hbase hpeak hratio ?_ ?_ ?_ ?_ ?_ hcut
  · intro i hi
    have h := hord (G*H) hH (mul_ne_zero hg hn) i hi
    rw [a.prod i hi _ _ hg hn] at h
    refine ⟨le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _),min_le_left ..,?_⟩
    change (b:ℚ) ≤ min (b:ℚ) (ν i G)+(ν i H:ℚ)
    rw [← min_add_add_right]
    exact le_min (le_add_of_nonneg_right (Nat.cast_nonneg _)) (by exact_mod_cast h)
  · intro h
    refine (hprice G hg (hy.trans h)).trans ?_
    change 2*dx G*dy G+(1-c)*b*(dx G+dy G) ≤ _
    have hm := mul_le_mul hx hy hy₀ hx'
    have hs := mul_le_mul_of_nonneg_left (add_le_add hx hy)
      (show 0 ≤ (1-c)*(b:ℚ) from mul_nonneg (sub_nonneg.mpr hpeak.le) (Nat.cast_nonneg _))
    linarith only [hm,hs]
  · have hc' : (∑ i ∈ T, g i*r i) ≤ dx G * dy H + dy G * dx H := by
      refine le_trans (sum_le_sum ?_) (hc G H hg hn hcop T)
      intro i _
      exact mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)
    linarith only [hc',mul_le_mul_of_nonneg_right hx hy₁,mul_le_mul_of_nonneg_right hy hx₁]
  · change 2*(finrank k W:ℚ) + (∑ i ∈ T, (r i)^2) ≤
      2*dx H*dy H+2*(dx H+dy H+1) at hvol
    linarith only [hrank,hvol]
  · intro hu h
    refine (hthird hu G hg (hy.trans h)).trans ?_
    change 89/15*dx G*dy G+2/3*b*(dx G+dy G) ≤ _
    have hm := mul_le_mul hx hy hy₀ hx'
    have hs := mul_le_mul_of_nonneg_left (add_le_add hx hy)
      (show 0 ≤ 2/3*(b:ℚ) by positivity)
    linarith only [hm,hs]
end Interpolation

namespace Graph
open Polynomial

section Coefficients
variable {R : Type} [CommRing R] [IsDomain R]
local notation "F" => FractionRing R
local notation "ι" => algebraMap R F
variable {D N : R} {P : R[X]} {j δ : ℕ}

def clear (D N : R) (δ : ℕ) (Q : R[X]) : R :=
  ∑ i ∈ range (δ+1), Q.coeff i * N^i * D^(δ-i)

theorem clear_map (hD : D ≠ 0) (hP : P.natDegree ≤ δ) :
    ι (clear D N δ P) = ι D ^ δ * (P.map ι).eval (ι N / ι D) := by
  have hd : ι D ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr hD
  have ht := natDegree_map_le (f:=ι) (p:=P)
  rw [eval_eq_sum_range' (show (P.map ι).natDegree < δ+1 by omega),Finset.mul_sum,clear,map_sum]
  refine sum_congr rfl ?_
  intro i hi
  have hi' := mem_range.mp hi
  rw [map_mul,map_mul,map_pow,map_pow,coeff_map,div_pow,← mul_div_assoc,← mul_div_assoc,
    eq_div_iff (pow_ne_zero i hd)]
  rw [mul_assoc,← pow_add,Nat.sub_add_cancel (by omega)]
  ring

theorem primitive [IsGCDMonoid R] (h : IsRelPrime D N) (j : ℕ) :
    ((C D * X - C N)^j).IsPrimitive := by
  have h₁ : (C D * X - C N).IsPrimitive := by
    intro a ha
    have h' := (C_dvd_iff_dvd_coeff _ _).mp ha
    exact h (by simpa [coeff_mul_X] using h' 1) (by simpa using h' 0)
  let : NormalizedGCDMonoid R := Nonempty.some inferInstance
  induction j with
  | zero => rw [pow_zero]; exact isPrimitive_one
  | succ j ih => rw [pow_succ]; exact ih.mul h₁

/-- Successive Taylor kernels at the reduced rational graph are cut out by
powers of the same primitive linear form over the polynomial ring. -/
theorem factor [IsGCDMonoid R] (hD : D ≠ 0) (hc : IsRelPrime D N)
    (h : ∀ i < j, (taylor (ι N / ι D) (P.map ι)).coeff i = 0) :
    (C D * X - C N)^j ∣ P := by
  have hd : ι D ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr hD
  let v := ι N / ι D
  obtain ⟨A,hA⟩ := X_pow_dvd_iff.mpr h
  have hv : ι D * v = ι N := mul_div_cancel₀ _ hd
  apply (primitive hc j).dvd_of_fraction_map_dvd_fraction_map (K:=F)
  have hlin : (C D * X - C N).map ι = C (ι D) * (X - C v) := by
    rw [Polynomial.map_sub,Polynomial.map_mul,map_C,map_X,map_C,mul_sub,← map_mul,hv]
  rw [Polynomial.map_pow,hlin,mul_pow]
  refine ⟨(C ((ι D)⁻¹))^j * taylor (-v) A,?_⟩
  have he := congrArg (taylor (-v)) hA
  change taylor (-v) (taylor v (P.map ι)) = _ at he
  rw [taylor_taylor,neg_add_cancel,taylor_zero,taylor_mul,taylor_X_pow,map_neg,← sub_eq_add_neg] at he
  have hu : (C (ι D))^j * (C ((ι D)⁻¹))^j = (1:F[X]) := by
    rw [← mul_pow,← map_mul,mul_inv_cancel₀ hd,map_one,one_pow]
  rw [mul_mul_mul_comm,hu,one_mul]
  exact he

/-- After clearing the common denominator to order δ, the leading Taylor
coefficient is still divisible by the j-th power of that denominator. -/
theorem cancellation [IsGCDMonoid R] (hD : D ≠ 0) (hc : IsRelPrime D N)
    (hP : P.natDegree ≤ j+δ)
    (h : ∀ i < j, (taylor (ι N / ι D) (P.map ι)).coeff i = 0) :
    D^j ∣ clear D N δ (hasseDeriv j P) := by
  have hd : ι D ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr hD
  let v := ι N / ι D
  have hv : ι D * v = ι N := mul_div_cancel₀ _ hd
  obtain ⟨A,hA⟩ := factor hD hc h
  have ha : A.natDegree ≤ δ := by
    by_cases ha : A = 0
    · simp [ha]
    have hn : (C D * X - C N).natDegree = 1 := by
      rw [natDegree_sub_eq_left_of_natDegree_lt,natDegree_C_mul_X D hD]
      rw [natDegree_C_mul_X D hD,natDegree_C]; decide
    have hl : (C D * X - C N) ≠ 0 := fun h => by simp [h] at hn
    rw [hA,natDegree_mul (pow_ne_zero _ hl) ha,natDegree_pow,hn] at hP
    omega
  have hder : (hasseDeriv j P).natDegree ≤ δ :=
    (natDegree_hasseDeriv_le _ _).trans (by omega)
  refine ⟨clear D N δ A,?_⟩
  apply IsFractionRing.injective R F
  have hlin : taylor v ((C D * X - C N).map ι) = X * C (ι D) := by
    rw [Polynomial.map_sub,Polynomial.map_mul,map_C,map_X,map_C,map_sub,taylor_mul,
        taylor_C,taylor_C,taylor_X,mul_add,← map_mul,hv,add_sub_cancel_right,mul_comm]
  have hm : (hasseDeriv j P).map ι = hasseDeriv j (P.map ι) := by
    ext i
    simp [hasseDeriv_coeff]
  rw [clear_map hD hder,hm,← taylor_coeff,map_mul,map_pow,clear_map hD ha]
  change ι D ^ δ * (taylor v (P.map ι)).coeff j = _
  rw [hA,Polynomial.map_mul,Polynomial.map_pow,taylor_mul,taylor_pow,hlin,mul_pow,mul_assoc,
    coeff_X_pow_mul',if_pos le_rfl,Nat.sub_self,← map_pow (C : F →+* F[X]) (ι D) j,coeff_C_mul,taylor_coeff_zero]
  unfold v
  ring

end Coefficients

section Degrees
open MvPolynomial (degreeOf degreeOf_pow_le degreeOf_mul_le degreeOf_sum_le)
variable {σ k : Type} [Field k]
local notation "A" => MvPolynomial σ k
variable {D N Q : MvPolynomial σ k} {P : Polynomial (MvPolynomial σ k)} {j δ : ℕ}

private theorem degree_clear (x : σ) {u B : ℕ}
    (hN : degreeOf x N ≤ degreeOf x D + u)
    (hp : ∀ i ≤ δ, P.coeff (i+j) ≠ 0 → degreeOf x (P.coeff (i+j)) + (i+j)*u ≤ B) :
    degreeOf x (clear D N δ (hasseDeriv j P)) ≤ B-j*u+δ*degreeOf x D := by
  refine (degreeOf_sum_le x _ _).trans (Finset.sup_le ?_)
  intro i hi
  have hi' : i ≤ δ := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [hasseDeriv_coeff]
  by_cases h : P.coeff (i+j) = 0
  · simp [h]
  have ha : degreeOf x (((i+j).choose j):A) = 0 := by
    rw [← map_natCast (MvPolynomial.C : k →+* A),MvPolynomial.degreeOf_C]
  refine (degreeOf_mul_le x _ _).trans ((Nat.add_le_add
    ((degreeOf_mul_le x _ _).trans (Nat.add_le_add
      (degreeOf_mul_le x _ _) ((degreeOf_pow_le _ _ _).trans (Nat.mul_le_mul_left i hN))))
    (degreeOf_pow_le _ _ _)).trans ?_)
  have hm := hp i hi' h
  rw [Nat.add_mul] at hm
  rw [ha,Nat.mul_add,Nat.sub_mul]
  have he := Nat.mul_le_mul_right (degreeOf x D) hi'
  omega

/-- The quotient of the cleared j-th coefficient saves j times the degree
of the reduced denominator in every variable, up to its full contribution. -/
theorem degree_quotient (hD : D ≠ 0) (hQ : clear D N δ (hasseDeriv j P) = D^j * Q)
    (x : σ) {u B w : ℕ} (hw : degreeOf x D ≤ w)
    (hN : degreeOf x N ≤ degreeOf x D + u)
    (hp : ∀ i ≤ δ, P.coeff (i+j) ≠ 0 → degreeOf x (P.coeff (i+j)) + (i+j)*u ≤ B) :
    degreeOf x Q ≤ B-j*u+(δ-j)*w := by
  by_cases h : Q = 0
  · simp [h]
  have hh := degree_clear x hN hp
  rw [hQ,MvPolynomial.degreeOf_mul_eq (pow_ne_zero _ hD) h,
    MvPolynomial.degreeOf_pow_eq _ _ _ hD] at hh
  have hu := Nat.mul_le_mul_left (δ-j) hw
  rw [Nat.sub_mul] at hu
  omega

end Degrees

section Projection
variable {R k V : Type} [Field k] [CommRing R] [IsDomain R] [IsGCDMonoid R] [Algebra k R]
variable [AddCommGroup V] [Module k V]
local notation "F" => FractionRing R
local notation "ι" => algebraMap R F
variable {D N : R} {j δ : ℕ}

def jet (D N : R) (i : ℕ) (P : R[X]) : F :=
  (taylor (ι N / ι D) (P.map ι)).coeff i

theorem clear_eq (hD : D ≠ 0) {P : R[X]} (hP : P.natDegree ≤ j+δ) :
    ι (clear D N δ (hasseDeriv j P)) = ι D ^ δ * jet D N j P := by
  have hm : (hasseDeriv j P).map ι = hasseDeriv j (P.map ι) := by
    ext i
    simp [hasseDeriv_coeff]
  rw [clear_map hD ((natDegree_hasseDeriv_le _ _).trans (by omega)),hm,jet,taylor_coeff]

/-- The first surviving Taylor coefficient has a linear representative over
the original ring. Its kernel is precisely the next step of the filtration. -/
theorem project (hD : D ≠ 0) (hc : IsRelPrime D N) (P : V →ₗ[k] R[X])
    (hp : ∀ z, (P z).natDegree ≤ j+δ)
    (hj : ∀ z, ∀ i < j, jet D N i (P z) = 0) :
    ∃ Q : V →ₗ[k] R, (∀ z, clear D N δ (hasseDeriv j (P z)) = D^j * Q z) ∧
      (∀ z, Q z = 0 ↔ ∀ i < j+1, jet D N i (P z) = 0) := by
  choose q hq using fun z => (show ∃ a : R, clear D N δ (hasseDeriv j (P z)) = D^j * a from
    cancellation hD hc (hp z) (hj z))
  have hadd (z w : V) : q (z+w) = q z + q w := by
    apply mul_left_cancel₀ (pow_ne_zero j hD)
    rw [mul_add,← hq,← hq,← hq]
    simp only [map_add,clear,coeff_add,add_mul,sum_add_distrib]
  have hsmul (c : k) (z : V) : q (c • z) = c • q z := by
    apply mul_left_cancel₀ (pow_ne_zero j hD)
    rw [← hq,mul_smul_comm,← hq,map_smul,LinearMap.map_smul_of_tower]
    simp only [clear,Polynomial.coeff_smul,smul_mul_assoc,Finset.smul_sum]
  refine ⟨⟨⟨q,hadd⟩,hsmul⟩,hq,?_⟩
  intro z
  change q z = 0 ↔ _
  have hd : ι D ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr hD
  have he := clear_eq (N:=N) hD (hp z)
  rw [hq,map_mul,map_pow] at he
  constructor
  · intro h i hi
    obtain hi|rfl := Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi)
    · exact hj z i hi
    rw [h,map_zero,mul_zero] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ hd)
  · intro h
    rw [h _ (Nat.lt_succ_self _),mul_zero] at he
    exact (map_eq_zero_iff _ (IsFractionRing.injective R F)).mp
      ((mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hd))
end Projection

section Dimension
open MvPolynomial (degreeOf)
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V] [Module.Finite k V]
local notation "A" => MvPolynomial (Fin 3) k
local notation "B" => MvPolynomial (Fin 2) k

/-- After restricting to a rational graph, project the j-th jet to its
cleared coefficient and then substitute the second tag. The lost dimension
is bounded by the price for a single *simultaneous* bivariate system. -/
theorem layer {D N : MvPolynomial (Fin 3) k} {j δ p : ℕ}
    (hD : D ≠ 0) (hc : IsRelPrime D N)
    (P : V →ₗ[k] Polynomial A) (W : Submodule k V)
    (hp : ∀ z, (P z).natDegree ≤ j+δ) (hj : ∀ z, ∀ i < j, jet D N i (P z) = 0)
    (hW : ∀ z, z ∈ W ↔ ∀ i < j+1, jet D N i (P z) = 0)
    (u b w r : Fin 3 → ℕ) (hd : ∀ x, degreeOf x D ≤ w x)
    (hn : ∀ x, degreeOf x N ≤ degreeOf x D + u x)
    (hb : ∀ z x, ∀ i ≤ δ, (P z).coeff (i+j) ≠ 0 →
      degreeOf x ((P z).coeff (i+j)) + (i+j)*u x ≤ b x)
    (hr : ∀ x, b x-j*u x+(δ-j)*w x ≤ r x) (ha : r 1 < p)
    (φ : A →ₐ[k] B) (hφ : ∀ f : A, f ≠ 0 → degreeOf 1 f < p →
      φ f ≠ 0 ∧ degreeOf 0 (φ f) ≤ degreeOf 1 f+p*degreeOf 2 f ∧
        degreeOf 1 (φ f) ≤ degreeOf 0 f)
    (Valid : B → Prop) (hval : ∀ z f, clear D N δ (hasseDeriv j (P z)) = D^j * f → Valid (φ f))
    {L : ℚ} (hprice : ∀ (U : Submodule k B) [Module.Finite k U],
        (∀ f ∈ U, degreeOf 0 f ≤ r 1+p*r 2 ∧ degreeOf 1 f ≤ r 0) →
        (∀ f ∈ U, Valid f) → (finrank k U:ℚ) ≤ L) :
    (finrank k V:ℚ) ≤ finrank k W + L := by
  obtain ⟨Q,hQ,hker⟩ := project hD hc P hp hj
  let ψ := φ.toLinearMap.comp Q
  have hdeg (z : V) (x : Fin 3) : degreeOf x (Q z) ≤ r x :=
    (degree_quotient hD (hQ z) x (hd x) (hn x) (hb z x)).trans (hr x)
  have hnull : LinearMap.ker ψ = W := by
    ext z
    rw [hW,← hker]
    change φ (Q z) = 0 ↔ Q z = 0
    refine ⟨fun h => by_contra fun hn' => (hφ _ hn' ((hdeg z 1).trans_lt ha)).1 h,?_⟩
    intro h
    rw [h,map_zero]
  have hb' : (finrank k (LinearMap.range ψ):ℚ) ≤ L := by
    apply hprice
    · rintro _ ⟨z,rfl⟩
      change degreeOf 0 (φ (Q z)) ≤ _ ∧ degreeOf 1 (φ (Q z)) ≤ _
      by_cases h : Q z = 0
      · simp [h]
      obtain ⟨_,he,hf⟩ := hφ _ h ((hdeg z 1).trans_lt ha)
      exact ⟨he.trans (Nat.add_le_add (hdeg z 1) (Nat.mul_le_mul_left _ (hdeg z 2))),
        hf.trans (hdeg z 0)⟩
    · rintro _ ⟨z,rfl⟩
      exact hval z _ (hQ z)
  have he := ψ.finrank_range_add_finrank_ker
  rw [hnull] at he
  rw [← he,Nat.cast_add,add_comm]
  exact add_le_add_right hb' _
end Dimension

section Scaled
variable {L : Type} [Field L]

private theorem scaled_taylor {m v G : L} (hv : v * m = G)
    (Q : L[X]) (j : ℕ) :
    (taylor m (((X-C G)^j * Q).comp (C v * X))).coeff j = v^j * Q.eval G := by
  have ht : taylor m (C v * X - C G) = X * C v := by
    rw [map_sub,taylor_mul,taylor_C,taylor_X,taylor_C,mul_add,
      ← map_mul,hv,add_sub_cancel_right,mul_comm]
  rw [mul_comp,pow_comp,sub_comp,X_comp,C_comp,taylor_mul,taylor_pow,ht,mul_pow,mul_assoc,
    coeff_X_pow_mul',if_pos le_rfl,Nat.sub_self,← map_pow (C : L →+* L[X]) v j,coeff_C_mul,
    taylor_coeff_zero,eval_comp,eval_mul,eval_C,eval_X,hv]

variable {R : Type} [CommRing R] [IsDomain R]
local notation "F" => FractionRing R
local notation "ι" => algebraMap R F

/-- Scaling the vertical variable by the square of the leading coefficient
and then clearing the reduced root gives a polynomial multiple of the
geometric Taylor coefficient. -/
theorem scaled_clear [IsGCDMonoid R] {D N l : R} {P : R[X]} {j δ w : ℕ}
    (hD : D ≠ 0) (hl : l ≠ 0) (hP : P.natDegree ≤ j+δ) (hw : 2*j ≤ w)
    (φ : F →+* L) {G : L} {Q : L[X]}
    (hg : (φ (ι l)^2)⁻¹ * φ (ι N / ι D) = G)
    (hc : (P.map ι).map φ =
      C (φ (ι l)^w) * (((X-C G)^j * Q).comp (C ((φ (ι l)^2)⁻¹) * X))) :
    φ (ι (clear D N δ (hasseDeriv j P))) =
      φ (ι (D^δ * l^(w-2*j))) * Q.eval G := by
  have hn : φ (ι l) ≠ 0 :=
    (map_ne_zero_iff _ φ.injective).mpr ((map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr hl)
  have he : φ (ι l)^w * ((φ (ι l)^2)⁻¹)^j = φ (ι l)^(w-2*j) := by
    rw [inv_pow,← pow_mul,← div_eq_mul_inv,div_eq_iff (pow_ne_zero _ hn),← pow_add,
      Nat.sub_add_cancel hw]
  rw [clear_eq hD hP,jet,map_mul,← coeff_map,map_taylor,hc,taylor_mul,taylor_C,coeff_C_mul,
    scaled_taylor hg,← mul_assoc (φ (ι l)^w),he]
  simp only [map_mul,map_pow]
  ring
end Scaled

section Filtration
variable {k R V : Type} [Field k] [CommRing R] [IsDomain R] [IsGCDMonoid R] [Algebra k R]
variable [AddCommGroup V] [Module k V] [Module.Finite k V]
local notation "F" => FractionRing R
local notation "ι" => algebraMap R F

private theorem finish_jet {h : ℕ} {P : R[X]} {D N : R}
    (hd : P.natDegree ≤ h) (hz : ∀ i < h+1, jet D N i P = 0) : P = 0 := by
  have hzero : taylor (ι N / ι D) (P.map ι) = 0 := by
    ext i
    rw [coeff_zero]
    by_cases hi : i < h+1
    · exact hz i hi
    apply coeff_eq_zero_of_natDegree_lt
    rw [natDegree_taylor]
    exact (natDegree_map_le.trans hd).trans_lt (by omega)
  exact (Polynomial.map_eq_zero_iff (IsFractionRing.injective R F)).mp
    ((taylor_eq_zero _ _).mp hzero)

/-- Summing the bounds for the successive kernels does not charge the
ambient system again. Only the dimension of its polynomial image enters. -/
theorem filtered {D N : R} (hD : D ≠ 0) (hc : IsRelPrime D N)
    (P : V →ₗ[k] R[X]) {h : ℕ} (hd : ∀ z, (P z).natDegree ≤ h)
    (L : ℕ → ℚ) (step : ∀ j ≤ h, ∀ (U : Type) [AddCommGroup U] [Module k U] [Module.Finite k U]
      (G : U →ₗ[k] R[X]), (∀ z, G z ∈ LinearMap.range P) →
      (∀ z, ∀ i < j, jet D N i (G z) = 0) →
      ∀ (W : Submodule k U), (∀ z, z ∈ W ↔ ∀ i < j+1, jet D N i (G z) = 0) →
      (finrank k U:ℚ) ≤ finrank k W + L j) :
    (finrank k (LinearMap.range P):ℚ) ≤ ∑ j ∈ range (h+1), L j := by
  have go (a : ℕ) : ∀ j, j+a = h+1 →
      ∀ (U : Type) [AddCommGroup U] [Module k U] [Module.Finite k U]
        (G : U →ₗ[k] R[X]), Function.Injective G →
        (∀ z, G z ∈ LinearMap.range P) → (∀ z, ∀ i < j, jet D N i (G z) = 0) →
        (finrank k U:ℚ) ≤ ∑ i ∈ range a, L (h-i) := by
    induction a with
    | zero =>
      intro j hj U _ _ _ G hi hp hz
      have he (z : U) : G z = 0 := by
        obtain ⟨y,hy⟩ := hp z
        apply finish_jet (h:=h) (D:=D) (N:=N) (by rw [←hy];exact hd y)
        exact fun i hi => hz z i (by omega)
      letI : Subsingleton U := ⟨fun z w => hi ((he z).trans (he w).symm)⟩
      simp [Module.finrank_zero_of_subsingleton]
    | succ a ih =>
      intro j hj U _ _ _ G hi hp hz
      have he (z : U) : (G z).natDegree ≤ j+a := by
        obtain ⟨y,hy⟩ := hp z
        rw [←hy]
        exact (hd y).trans (by omega)
      obtain ⟨Q,_,hk⟩ := project hD hc G he hz
      let W := LinearMap.ker Q
      have hw : ∀ z, z ∈ W ↔ ∀ i < j+1, jet D N i (G z) = 0 := hk
      have ht := step j (by omega) U G hp hz W hw
      rw [sum_range_succ,show h-a=j by omega]
      refine ht.trans (add_le_add_left ?_ _)
      exact ih (j+1) (by omega) W (G.comp W.subtype) (hi.comp W.subtype_injective)
        (fun z => hp z.val) (fun z => (hw _).mp z.property)
  rw [← Finset.sum_range_reflect]
  simp only [Nat.add_sub_cancel]
  exact go (h+1) 0 (by omega) _ (LinearMap.range P).subtype
    (LinearMap.range P).subtype_injective (fun z => z.property) (fun _ _ h => by omega)
end Filtration

end Graph
end JetVolume7111
end
