import ProximityPrize.SubmissionLower.Arc009
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

set_option linter.all false
set_option Elab.async false

section UnitArc010
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.

section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/- AsterInterpolate71 -/
section
/-! Finite exceptional sets do not affect coefficient extraction over an infinite field. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Matrix Polynomial Finset Koala73.Geometry
open scoped Classical

variable {E F σ : Type} [Field E] [Field F] {D : MvPolynomial σ E}
  {P Q : Polynomial (MvPolynomial σ E)} {V W A B : Polynomial F}
  {d x k a b m n t r c s : ℕ} {w : σ → ℕ}
  {φ : MvPolynomial σ E →+* F} {ρ : E →+* F}
  {e : (Fin m ⊕ Fin k) ≃ Col a b}

theorem vander_eval (ρ : E →+* F) (u : Fin k → E) (h : A.natDegree < k) :
    (vandermonde u).map ρ *ᵥ toFn k A = fun i => eval (ρ (u i)) A := by
  funext i
  have he := functional_sum (leval (ρ (u i))) 1 (toFn k A)
  rw [ofFn_comp_toFn_eq_id_of_natDegree_lt h,one_mul] at he
  refine Eq.trans ?_ he
  unfold mulVec dotProduct
  refine sum_congr rfl fun j _ => ?_
  change ρ (u i ^ j.val) * _ = eval _ _ * _
  rw [one_mul,eval_X_pow,map_pow]

theorem Fits.coeff_of_eval [Infinite E] (hc : ∀ y, φ (MvPolynomial.C y) = ρ y)
    (S : Set E) (hS : S.Finite) (v : F) (w : σ → ℕ) (m : ℕ)
    (h : ∀ z ∉ S, Fits φ w m (v * eval (ρ z) A)) (l : ℕ) :
    Fits φ w m (v * A.coeff l) := by
  let k := A.natDegree+1
  let e := hS.infinite_compl.natEmbedding _
  let u := fun i : Fin k => (e i.val).val
  have hu : Function.Injective u :=
    fun _ _ h => Fin.ext (e.injective (Subtype.ext h))
  have hv := nonsing_inv_mul (vandermonde u)
    (isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr hu))
  have hI := congrArg (fun M : Matrix (Fin k) (Fin k) E => M.map ρ) hv
  rw [Matrix.map_mul,Matrix.map_one] at hI <;> try simp
  have he : ((vandermonde u)⁻¹).map ρ *ᵥ (fun i => eval (ρ (u i)) A) = toFn k A := by
    rw [←vander_eval ρ u (show A.natDegree < k from Nat.lt_succ_self _),
      mulVec_mulVec,hI,one_mulVec]
  by_cases hl : l < k
  · change Fits φ w m (v * toFn k A ⟨l,hl⟩)
    rw [←he,mulVec,dotProduct,mul_sum]
    refine Fits.sum fun i _ => ?_
    rw [Matrix.map_apply,mul_left_comm]
    exact (h (u i) (e i.val).property).scal hc _
  rw [coeff_eq_zero_of_natDegree_lt (by unfold k at hl;omega),mul_zero]
  exact Fits.zero

end Aster71
end
end

/- AsterBlock71 -/
section
/-! Independent extraction across all columns gives one multiplier for all degree-k products. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Matrix Polynomial Finset Koala73.Geometry
open scoped Classical

variable {E F σ : Type} [Field E] [Field F] {D : MvPolynomial σ E}
  {P Q : Polynomial (MvPolynomial σ E)} {V W A B : Polynomial F}
  {d x k a b m n t r c s : ℕ} {w : σ → ℕ}
  {φ : MvPolynomial σ E →+* F} {ρ : E →+* F}
  {e : (Fin m ⊕ Fin k) ≃ Col a b}

theorem Fits.prod_coeff [Infinite E] (hc : ∀ y, φ (MvPolynomial.C y) = ρ y)
    (p : Fin k → Polynomial F) (v : F)
    (h : ∀ u : Fin k → E, Function.Injective u →
      Fits φ w m (v * ∏ i,eval (ρ (u i)) (p i))) (l : Fin k → ℕ) :
    Fits φ w m (v * ∏ i,(p i).coeff (l i)) := by
  let g := fun (s : Finset (Fin k)) (u : Fin k → E) (i : Fin k) =>
    if i ∈ s then (p i).coeff (l i) else eval (ρ (u i)) (p i)
  have hS (s : Finset (Fin k)) (u : Fin k → E) (hu : ∀ i ∉ s, ∀ j ∉ s, u i = u j → i=j) :
      Fits φ w m (v * ∏ i,g s u i) := by
    induction s using Finset.induction_on generalizing u with
    | empty =>
      simpa [g] using h u (fun i j hh => hu i (by simp) j (by simp) hh)
    | @insert i s hi ih =>
      rw [←prod_erase_mul _ _ (mem_univ i),←mul_assoc,show g (insert i s) u i = _ from
        if_pos (mem_insert_self i s)]
      refine Fits.coeff_of_eval hc (Set.range u) (Set.finite_range _) _ _ _ ?_ _
      intro z hz
      let u' := Function.update u i z
      have hu' : ∀ a ∉ s, ∀ b ∉ s, u' a = u' b → a=b := by
        intro a ha b hb he
        by_cases ha' : a=i
        · subst a
          by_contra hb'
          simp only [u',Function.update_self,Function.update_of_ne (Ne.symm hb')] at he
          exact hz ⟨b,he.symm⟩
        by_cases hb' : b=i
        · subst b
          simp only [u',Function.update_self,Function.update_of_ne ha'] at he
          exact (hz ⟨a,he⟩).elim
        apply hu a (by simp [ha,ha']) b (by simp [hb,hb'])
        simpa [u',ha',hb'] using he
      have hv := ih u' hu'
      have he : (∏ j ∈ univ.erase i, g s u' j) =
          ∏ j ∈ univ.erase i, g (insert i s) u j := by
        apply prod_congr rfl
        intro j hj
        simp [g,u',(mem_erase.mp hj).1]
      rw [←prod_erase_mul _ _ (mem_univ i),he,←mul_assoc] at hv
      simpa only [g,u',if_neg hi,Function.update_self] using hv
  simpa [g] using hS univ (fun _ => 0) (by simp)

theorem Common.block [Infinite E] (H : Common φ ρ e D P Q A B)
    (h : Budget w c s n P Q) (hD : WeightCap w c D)
    (ha : a=x+d+k) (hb : b+d=x+k) (hm : m=2*x+k) (hd : d ≤ x) (hn : m ≤ n) :
    ∃ v : F, v ≠ 0 ∧ ∀ (y : Fin k → Bool) (l : Fin k → ℕ),
      Fits φ w (tariff d x k (x+d)*c+m*s)
        (v * ∏ i,(if y i then A else B).coeff (l i)) := by
  refine ⟨(((φ D)^baseWeight a b)⁻¹ * (φ D)^tailWeight (x+d) k * H.c),
    mul_ne_zero (mul_ne_zero (inv_ne_zero (pow_ne_zero _ H.unit))
      (pow_ne_zero _ H.unit)) H.ne,fun y l => ?_⟩
  exact Fits.prod_coeff H.coeff (fun i => if y i then A else B) _
    (fun u hu => H.evals h hD ha hb hm hd hn u hu y) l

end Aster71
end
end

/- AsterTangent71 -/
section
/-! Effective tests for invariance of a surface on a regular branch. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical

local notation "Coord" => Fin 4
variable {E : Type} [Field E] {n p : ℕ}
  {P : Ideal (MvPolynomial Coord E)} {H F Q : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

theorem Still.divide {R : Type} [CommRing R] {P : Ideal R} {D : Derivation ℤ R R}
    {f g : R} (hp : P.IsPrime) (h : Still D P n (f*g)) (hg : g ∉ P) :
    Still D P n f := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have hh : Still D P i f := fun j hj => ih j hj (hj.trans hi)
    have h₁ := P.sub_mem (h i hi) (hh.leading g)
    rw [sub_sub_cancel] at h₁
    exact (hp.mem_or_mem h₁).resolve_right hg

open UniqueFactorizationMonoid in
theorem prime_at {R : Type} [CommRing R] [UniqueFactorizationMonoid R]
    {P : Ideal R} (hp : P.IsPrime) {f : R} (hf : f ∈ P) (hne : f ≠ 0) :
    ∃ g ∈ P, Prime g ∧ g ∣ f := by
  have ha : (factors f).prod ∈ P := by
    obtain ⟨u : Rˣ, hu : (factors f).prod * u = f⟩ := factors_prod hne
    rwa [← hu, Ideal.mul_unit_mem_iff_mem _ u.isUnit] at hf
  obtain ⟨q,h₁,h₂⟩ := (hp.multiset_prod_mem_iff_exists_mem _).mp ha
  exact ⟨q,h₂,prime_of_factor _ h₁,dvd_of_mem_factors h₁⟩

theorem regular_factor (hp : P.IsPrime) (h : H ∈ P)
    (h' : pderiv 3 H ∉ P) (he : Still D P n H) :
    ∃ Q ∈ P, Prime Q ∧ Q ∣ H ∧ pderiv 3 Q ∉ P ∧ Still D P n Q := by
  have hz : H ≠ 0 := by rintro rfl; exact h' (by simp)
  obtain ⟨Q,hQ,hq,g,rfl⟩ := prime_at hp h hz
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul] at h'
  have he' : g*pderiv 3 Q ∉ P := fun hm => h' (P.add_mem (Ideal.mul_mem_right _ _ hQ) hm)
  exact ⟨Q,hQ,hq,dvd_mul_right _ _,fun hm => he' (Ideal.mul_mem_left _ _ hm),
    Still.divide hp he (fun hg => he' (Ideal.mul_mem_right _ _ hg))⟩

def ordinary (E σ : Type) [Field E] : Embedding E σ σ where
  tile := AlgHom.id _ _
  slot := id
  unit := fun _ => rfl

theorem ordinary_coeff {σ : Type} [Finite σ] {I : Ideal (MvPolynomial σ E)}
    (hd : dim I = n) :
    affineDegree I = n.factorial * coeff (ordinary E σ) I n := by
  have h : (ordinary E σ).pull I = I := rfl
  rw [affineDegree,Polynomial.leadingCoeff,
    show (affineHilbertPolynomial I).natDegree = n from hd,coeff,h]

theorem Tangent.test [CharP E p] (hp : P.IsPrime) (hd : dim P = 2)
    (hq : Prime Q) (hf : F ∉ Ideal.span {Q})
    (h₁ : Still D P n Q) (h₂ : Still D P n F)
    (hn : n < p) (hc : (Q.totalDegree:ℚ)*F.totalDegree < n*affineDegree P) :
    Tangent D P := by
  let I := Ideal.span {Q}
  have hI := Ideal.isPrime_span_singleton_of_prime hq
  have hi : dim I = 3 := by
    have he := natDegree_affineHilbertPolynomial_span_singleton_add_one hq.ne_zero hI.ne_top
    rw [Nat.card_eq_fintype_card,Fintype.card_fin] at he
    exact Nat.succ.inj he
  have he : dim (I ⊔ Ideal.span {F}) ≤ 2 := (cut_drop hI hf).trans_eq (by rw [hi])
  have h := coeff_principal (B:=ordinary E Coord) hI hi hf
    (show (ordinary E Coord).lifts F F.totalDegree from ⟨F,le_rfl,rfl⟩)
  have he' : I ⊔ Ideal.span {F} ≤ Still.ideal D P n :=
    sup_le ((Ideal.span_singleton_le_iff_mem _).mpr h₁) ((Ideal.span_singleton_le_iff_mem _).mpr h₂)
  apply Tangent.of_budget (B:=ordinary E Coord) hp hn he he'
  apply lt_of_le_of_lt h
  rw [←affineDegree_span_singleton hq.ne_zero,ordinary_coeff hi,ordinary_coeff hd] at hc
  norm_num [Nat.factorial] at hc ⊢
  linarith only [hc]

end Aster71
end
end

/- AsterPreserve71 -/
section
/-! Keeping a transverse derivative at any prescribed order near each
sample point. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical

local notation "Coord" => Fin 4
variable {E : Type} [Field E] {n p : ℕ}
  {P : Ideal (MvPolynomial Coord E)} {H F Q : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

namespace Tangent

section
variable {R : Type} [CommRing R] {δ : Derivation ℤ R R} {I J : Ideal R}

theorem multiply (h : Tangent δ I) (h' : Tangent δ J) : Tangent δ (I*J) := by
  intro x hx
  refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) (fun a b ha hb => ?_)
  · rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,mul_comm b]
    exact (I*J).add_mem (Ideal.mul_mem_mul ha (h' _ hb)) (Ideal.mul_mem_mul (h _ ha) hb)
  rw [map_add]
  exact (I*J).add_mem ha hb

theorem power (h : Tangent δ I) (n : ℕ) : Tangent δ (I^n) := by
  induction n with
  | zero => intro _ _;simp
  | succ n ih => rw [pow_succ];exact ih.multiply h

theorem principal {Q : R} (h : δ Q ∈ Ideal.span {Q}) : Tangent δ (Ideal.span {Q}) := by
  intro f hf
  obtain ⟨g,rfl⟩ := Ideal.mem_span_singleton.mp hf
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self Q))
    (Ideal.mul_mem_left _ _ h)

theorem inside (h : Tangent δ I) (hI : I ≤ J) {f : R} (hf : f ∈ I) (n : ℕ) :
    Still δ J n f := fun i hi => hI (h.still hf n i hi)

end

theorem thickened {σ : Type} [Fintype σ] {d : Derivation ℤ E E}
    {x : σ → E} {V : σ → MvPolynomial σ E} {A : MvPolynomial σ E}
    (hv : ∀ i, eval x (V i) = eval x A * d (x i)) (n : ℕ) :
    Tangent (dr d A V) (thick x n) := by
  rw [thick_eq_pow]
  apply Tangent.power
  intro Q hQ
  rw [thick_one,aeval_eq_eval] at hQ ⊢
  rw [dr_eval _ _ _ _ hv,hQ,map_zero,mul_zero]

theorem low [CharP E p] [Infinite E] (hp : P.IsPrime) (hd : dim P = 2)
    (hq : Prime Q) (h : Q ∈ P) (h' : pderiv 3 Q ∉ P)
    (h₁ : Still D P n Q) (hn : n < p) (hl : Q.totalDegree < n)
    (h₂ : ∀ F ∈ P, (F.totalDegree:ℚ) ≤ affineDegree P → Still D P n F) :
    Tangent D P := by
  obtain ⟨F,hf,hf₀,hf₁,hf₂⟩ := Projection.projected_equation hp hd h h'
  have hq' := Projection.independent hf₀ hf₁
    (show pderiv 3 Q ≠ 0 by rintro he; exact h' (he.symm ▸ P.zero_mem))
  refine Tangent.test hp hd hq hq' h₁ (h₂ F hf hf₂) hn ?_
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hf₂ (by positivity))
    (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hl) (affineDegree_pos hp.ne_top))

end Tangent
end Aster71
end
end

/- AsterHeavy71 -/
section
/-! Heavy surfaces force differential invariance. Costs are recorded
in units of the two speed caps s and v, with l units to an affine tile. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical

variable {E σ J : Type} [Field E] [Fintype σ] {s v l k n p t : ℕ}
  {P : Ideal (MvPolynomial σ E)} {H F g : MvPolynomial σ E}
  {T : Finset J} {u : J → σ → E} {B : Box σ} {c : ℚ} {r : ℕ}
  {D : Derivation ℤ (MvPolynomial σ E) (MvPolynomial σ E)}

structure Tariff (B : Box σ) (s v : ℕ) (g : MvPolynomial σ E) (k : ℕ) : Prop where
  first : WeightCap B.S (k*s) g
  second : WeightCap B.T (k*v) g

omit [Fintype σ] in
theorem Tariff.mono (h : Tariff B s v g k) (hn : k ≤ n) : Tariff B s v g n :=
  ⟨h.first.mono (Nat.mul_le_mul_right _ hn),h.second.mono (Nat.mul_le_mul_right _ hn)⟩

theorem Tariff.allowed (h : Tariff B s v g k) (hl : 0 < l)
    (ha : l*s ≤ B.a) (hb : l*v ≤ B.b) :
    Allowed (B.chart E) g ((k:ℚ)/l) :=
  ⟨l,k,hl,B.power h.first h.second ha hb,by rw [mul_div_cancel₀ _ (by positivity)]⟩

theorem weight_ordinary {W : σ → ℕ} (hw : ∀ i, W i ≤ k) (g : MvPolynomial σ E) :
    WeightCap W (g.totalDegree*k) g := by
  have he := (WeightCap.of_total (le_refl g.totalDegree)).scale k
  rw [mul_comm]
  exact he.decrease W (by simpa using hw)

structure Heavy (B : Box σ) (P : Ideal (MvPolynomial σ E)) (T : Finset J) (u : J → σ → E)
    (s v l : ℕ) (c : ℚ) (r : ℕ) : Prop where
  prime : P.IsPrime
  dim_eq : dim P = 2
  sites : ∀ z ∈ T, u z ∈ zeroLocus E P
  scale : 0 < l
  left : l*s ≤ B.a
  right : l*v ≤ B.b
  pos : 0 ≤ c
  curves : RateCap (B.chart E) P T u (fun _ => 1) 1 c
  excess : ¬ Cap (load P T u (fun _ => 1)) 2
    (c*((r:ℚ)/l)*coeff (B.chart E) P 2)

namespace Heavy

variable (h : Heavy B P T u s v l c r)
include h

theorem contains (hg : Tariff B s v g k)
    (ht : 0 < t) (hk : k ≤ t*r) (hv : ∀ z ∈ T, g ∈ thick (u z) t) :
    g ∈ P := by
  by_contra hm
  apply h.excess
  refine h.curves.uniform (d:=2) h.pos (by decide) le_rfl h.prime h.dim_eq hm
    (hg.allowed h.scale h.left h.right) (fun z hz => Ideal.mem_sup_right (hv z hz)) ht ?_
  rw [mul_left_comm (t:ℚ) c,←mul_div_assoc (t:ℚ),←Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Nat.cast_le.mpr hk)
    (by positivity)) h.pos

theorem still (hg : Tariff B s v g k)
    (ht : 0 < t) (hk : k+n ≤ t*r) (hv : ∀ z ∈ T, g ∈ thick (u z) t)
    (hd : ∀ z ∈ T, Tangent D (thick (u z) t))
    (hstep : ∀ {a f}, Tariff B s v f a → Tariff B s v (D f) (a+1)) :
    Still D P n g := by
  intro i hi
  have hi' : Tariff B s v (D^[i] g) (k+i) := by
    clear hi
    induction i with
    | zero => exact hg
    | succ i ih => rw [Function.iterate_succ_apply'];exact hstep ih
  exact h.contains hi' ht (by omega) (fun z hz => (hd z hz).still (hv z hz) n i hi)

end Heavy
end Aster71
end
end

/- AsterScalarTest71 -/
section
/-! Uniform invariance threshold for the scalar chart. For small ordinary
degree a projected equation is used. At larger degree the independent
short interpolation equation leaves at most 17000 relevant derivatives. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical

local notation "Coord" => Fin 4
variable {E : Type} [Field E] {n p : ℕ}
  {P : Ideal (MvPolynomial Coord E)} {H F Q : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {B : Box Coord} {s v l r : ℕ} {c : ℚ} {J : Type}
  {T : Finset J} {u : J → Coord → E}

structure Controlled (B : Box Coord) (D : Derivation ℤ (MvPolynomial Coord E)
    (MvPolynomial Coord E)) (T : Finset J) (u : J → Coord → E) (s v : ℕ) : Prop where
  deriv : ∀ {a f}, Tariff B s v f a → Tariff B s v (D f) (a+1)
  samples : ∀ z ∈ T, Tangent D (thick (u z) 1)

theorem Speeds.ordinary_charge (h : Speeds B l s v) (F : MvPolynomial Coord E) :
    Tariff B s v F (3*F.totalDegree) := by
  have hs := h.ordinary
  have hv := h.index
  constructor
  · rw [h.first,mul_comm 3,mul_assoc]
    exact weight_ordinary (by intro i;omega) _
  rw [h.second,mul_comm 3,mul_assoc]
  exact weight_ordinary (by intro i;omega) _

theorem Heavy.impose (h : Heavy B P T u s v l c r) (hs : Speeds B l s v)
    (hc : Controlled B D T u s v) (hf : ∀ z ∈ T, eval (u z) F = 0)
    (hn : 3*F.totalDegree+n ≤ r) : Still D P n F := by
  exact h.still (hs.ordinary_charge F) (t:=1) (by decide) (by simpa using hn)
    (fun z hz => thick_one.mpr (by rw [aeval_eq_eval];exact hf z hz))
    hc.samples hc.deriv

theorem Heavy.scalar_tangent [CharP E p] [Infinite E]
    (h : Heavy B P T u s v l c r) (hs : Speeds B l s v) (hc : Controlled B D T u s v)
    (hp : 17000 < p) (hr : 49584 ≤ r)
    (hH : H ∈ P) (hH' : pderiv 3 H ∉ P) (hb : H.totalDegree ≤ 275)
    (hD : D H ∈ Ideal.span {H})
    (haux : ∀ Q ∈ P, Prime Q → Q ∣ H → pderiv 3 Q ∉ P →
      ∃ F, F ∉ Ideal.span {Q} ∧ F.totalDegree ≤ 7652 ∧ ∀ z ∈ T, eval (u z) F = 0) :
    Tangent D P := by
  have ht := (Tangent.principal hD).inside ((Ideal.span_singleton_le_iff_mem _).mpr hH)
    (Ideal.mem_span_singleton_self H) 17000
  obtain ⟨Q,hq,hq',hd,hq₁,hq₂⟩ := regular_factor h.prime hH hH' ht
  have h₀ : H ≠ 0 := by rintro rfl; exact hH' (by simp)
  have hb' := (totalDegree_le_of_dvd_of_isDomain hd h₀).trans hb
  by_cases he : affineDegree P ≤ 125
  · apply Tangent.low h.prime h.dim_eq hq' hq hq₁ hq₂ hp (by omega)
    intro F hf hf'
    have hl : F.totalDegree ≤ 125 := by exact_mod_cast hf'.trans he
    exact h.impose hs hc (fun z hz => by rw [←aeval_eq_eval]; exact h.sites z hz F hf) (by omega)
  obtain ⟨F,hf,hf',hfv⟩ := haux Q hq hq' hd hq₁
  have t := h.impose hs hc hfv (n:=17000) (by omega)
  apply Tangent.test h.prime h.dim_eq hq' hf hq₂ t hp
  have h₁ : (Q.totalDegree:ℚ) ≤ 275 := by exact_mod_cast hb'
  have h₂ : (F.totalDegree:ℚ) ≤ 7652 := by exact_mod_cast hf'
  have h₃ := mul_le_mul h₁ h₂ (by positivity) (by positivity)
  norm_num
  linarith only [h₃,he]

end Aster71
end
end

/- AsterProlong71 -/
section
/-! Restoring the last jet after descending through a singular leading
coefficient. Each prolongation either gives a cheap proper cut or replaces
the equation with one that is linear in the next derivative. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical

local notation "Coord" => Fin 4
variable {E : Type} [Field E] {d : Derivation ℤ E E}
  {n b s v l w p : ℕ} {Q : MvPolynomial Coord E} {x : Coord → E} {i : Coord}
  {f : Family} {ι : K →+* E} {u : E} {j : K → Coord → E}
  {T S : Finset K} {B : Box Coord} {r : Rate} {basis : f.Basis}
  {P : Ideal (MvPolynomial Coord E)}

inductive Derived (d : Derivation ℤ E E) (H : MvPolynomial Coord E) :
    MvPolynomial Coord E → Prop
  | base : Derived d H H
  | pd {F} (h : Derived d H F) (a : Coord) : Derived d H (pderiv a F)
  | up {F} (h : Derived d H F) (a : Coord) : Derived d H (dr d 1 (after a) F)

variable {a : Coord}

theorem follows (h : i.val+1 = a.val) : i < a := by omega

theorem active.weaken (h : active Q i) (ha : i ≤ a) : active Q a :=
  fun _ hj => (h _ hj).trans ha

theorem active.shifted (h : active Q i) : active (dr d 1 (after i) Q) i :=
  kept_iff.mp (dr_cap d _ _ WeightCap.one (mask_after i) (kept_iff.mpr h))

theorem active.silent (h : active Q i) (ha : i < a) : pderiv a Q = 0 :=
  pderiv_eq_zero_of_notMem_vars fun hv => (h _ hv).not_gt ha

theorem next_after (h : i.val+1 = a.val) (k : Coord) :
    (after a k : MvPolynomial Coord E) =
      after i k + if k = i then MvPolynomial.X a else 0 := by
  by_cases hk : k = i
  · subst k
    have h' : (⟨i.val+1,by omega⟩ : Coord) = a := Fin.ext h
    simp [after,follows h,h']
  unfold after
  rw [ite_eq_right hk,add_zero]
  split_ifs <;> first | rfl | omega

theorem prolong (d : Derivation ℤ E E) (Q : MvPolynomial Coord E)
    (h : i.val+1 = a.val) :
    dr d 1 (after a) Q = dr d 1 (after i) Q + MvPolynomial.X a * pderiv i Q := by
  rw [dr_apply,dr_apply]
  simp only [next_after h,add_mul,ite_mul,zero_mul,sum_add_distrib,
    sum_ite_eq',mem_univ,ite_true,add_assoc]

theorem prolong_pd (d : Derivation ℤ E E) (h : active Q i) (ha : i.val+1 = a.val) :
    pderiv a (dr d 1 (after a) Q) = pderiv i Q := by
  have h₁ := (active.shifted (d:=d) h).silent (follows ha)
  have h₂ := (active_pd (j:=i) h).silent (follows ha)
  rw [prolong _ _ ha,map_add,h₁,Derivation.leibniz,h₂]
  simp [pderiv_X]

theorem prolong_value (h : active Q i) (ha : i < a) (hx : Aligned d x a)
    (hQ : eval x Q = 0) : eval x (dr d 1 (after a) Q) = 0 := by
  have hh := h.weaken ha.le
  have he := Implicit.correction d (after a) Q a (freeze a x) hx.trimmed
    ((kept_value (kept_iff.mpr hh) x).trans hQ)
  rw [kept_value (kept_iff.mpr hh.shifted),h.silent ha,map_zero,mul_zero] at he
  exact he

theorem Law.next (h : Law Q i b w) (ha : i < a) :
    Law (dr d 1 (after a) Q) a b (w+1) :=
  ⟨total_of_cap (dr_cap _ _ _ WeightCap.one (after_one a)
    (WeightCap.of_total h.ordinary)),
    dr_cap _ _ _ (WeightCap.one.mono (by decide)) (after_index a) h.index,
    (h.upper.weaken ha.le).shifted⟩

end Aster71
end
end

/- AsterFull71 -/
section
/-! Reaching a law with nonvanishing separant for every heavy surface
over the original equation. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical

local notation "Coord" => Fin 4
variable {E : Type} [Field E] {d : Derivation ℤ E E}
  {n b s v l w p : ℕ} {Q : MvPolynomial Coord E} {x : Coord → E} {i : Coord}
  {f : Family} {ι : K →+* E} {u : E} {j : K → Coord → E}
  {T S : Finset K} {B : Box Coord} {r : Rate} {basis : f.Basis}
  {P : Ideal (MvPolynomial Coord E)}

variable {R : MvPolynomial Coord E} {c : ℚ} {m : ℕ}

theorem Law.trace [CharP E p] (h : Law Q i b w) (hi : i ∈ Q.vars)
    (hder : Derived d R Q) (hp : b < p) (hP : P ≠ ⊤) (hq : Q ∈ P) :
    ∃ F k a, Law F k b a ∧ k ≤ i ∧ a-k.val ≤ w-i.val ∧ Derived d R F ∧ F ∈ P ∧ pderiv k F ∉ P := by
  induction b using Nat.strong_induction_on generalizing Q i w with
  | ind b ih =>
    by_cases hd : pderiv i Q ∈ P
    · have hz := active_partial (h.ordinary.trans_lt hp) hi
      have hv := has_variable hP hd hz
      let k := (pderiv i Q).vars.max' hv
      have hk : k ∈ (pderiv i Q).vars := max'_mem _ _
      have hl : Law (pderiv i Q) k (b-1) (w-i.val) :=
        ⟨total_of_cap ((WeightCap.of_total h.ordinary).pd i),h.index.pd i,
          fun _ ha => le_max' _ _ ha⟩
      have hb : 0 < b := by
        have hi' : Q.degreeOf i ≠ 0 := mem_vars_iff_degreeOf_ne_zero.mp hi
        exact (Nat.pos_of_ne_zero hi').trans_le ((degreeOf_le_totalDegree Q _).trans h.ordinary)
      obtain ⟨F,m,t,hf,hm,ht,hf',h₁,h₂⟩ := ih (b-1) (by omega) hl hk (hder.pd i) (by omega) hd
      exact ⟨F,m,t,⟨hf.ordinary.trans (by omega),hf.index,hf.upper⟩,
        hm.trans (active_pd h.upper _ hk),ht.trans (Nat.sub_le _ _),hf',h₁,h₂⟩
    exact ⟨Q,i,w,h,le_rfl,le_rfl,hder,hq,hd⟩

theorem Heavy.prolonged
    (h : Heavy B P T j s v l c m) (hc : Speeds B l s v)
    (hx : ∀ z ∈ T, Aligned d (j z) 3) (hb : 3*b ≤ m) (hQ : Law Q i b w)
    (hder : Derived d R Q) (hq : Q ∈ P) (h₁ : pderiv i Q ∉ P) :
    ∃ F a, Law F 3 b a ∧ a-3 ≤ w-i.val ∧ Derived d R F ∧ F ∈ P ∧ pderiv 3 F ∉ P := by
  generalize he : 3-i.val = k
  induction k using Nat.strong_induction_on generalizing i w Q with
  | ind k ih =>
    by_cases hi : i = 3
    · subst i
      exact ⟨Q,w,hQ,le_rfl,hder,hq,h₁⟩
    let a : Coord := ⟨i.val+1,by omega⟩
    have ha : i.val+1 = a.val := rfl
    let F := dr d 1 (after a) Q
    have hF : Law F a b (w+1) := hQ.next (follows ha)
    have hf : F ∈ P := by
      apply h.contains (hc.ordinary_charge F) (t:=1) (by decide)
        (by have := hF.ordinary;omega)
      intro z hz
      rw [thick_one,aeval_eq_eval]
      exact prolong_value hQ.upper (follows ha) ((hx z hz).sub (by omega))
        (by rw [←aeval_eq_eval]; exact h.sites z hz Q hq)
    have hf' : pderiv a F ∉ P := by
      unfold F
      rwa [prolong_pd d hQ.upper ha]
    obtain ⟨G,t,hg,h₂,h₃,h₄,h₅⟩ :=
      ih (3-a.val) (by omega) hF (hder.up a) hf hf' rfl
    exact ⟨G,t,hg,by omega,h₃,h₄,h₅⟩

theorem Heavy.full [CharP E p]
    (h : Heavy B P T j s v l c m) (hc : Speeds B l s v)
    (hx : ∀ z ∈ T, Aligned d (j z) 3) (hb : 3*b ≤ m) (hQ : Law Q 3 b w)
    (hi : 3 ∈ Q.vars) (hp : b < p) (hq : Q ∈ P) :
    ∃ F a, Law F 3 b a ∧ a-3 ≤ w-3 ∧ Derived d Q F ∧ F ∈ P ∧ pderiv 3 F ∉ P := by
  obtain ⟨F,k,t,hF,_,h₁,h₂,h₃,h₄⟩ :=
    hQ.trace hi (Derived.base (d:=d) (H:=Q)) hp h.prime.ne_top hq
  obtain ⟨G,a,hG,h₅,h₆,h₇,h₈⟩ := h.prolonged hc hx hb hF h₂ h₃ h₄
  exact ⟨G,a,hG,h₅.trans h₁,h₆,h₇,h₈⟩

end Aster71
end
end

/- AsterDriven71 -/
section
/-! The implicit motion on a full regular branch controls weighted
orders, both speeds, and the distinguished equation itself. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical

local notation "Coord" => Fin 4
variable {E : Type} [Field E] {d : Derivation ℤ E E}
  {n b s v l w p : ℕ} {Q : MvPolynomial Coord E} {x : Coord → E} {i : Coord}
  {f : Family} {ι : K →+* E} {u : E} {j : K → Coord → E}
  {T S : Finset K} {B : Box Coord} {r : Rate} {basis : f.Basis}
  {P : Ideal (MvPolynomial Coord E)}

variable {M : Motion E Coord} {R : MvPolynomial Coord E} {c : ℚ} {m : ℕ}

def Motion.differential (M : Motion E Coord) (d : Derivation ℤ E E) := dr d M.D M.v

theorem Motion.Small.growth {W : Coord → ℕ} {k : ℕ} (h : M.Small W s)
    (hQ : WeightCap W (k*s) Q) :
    WeightCap W ((k+1)*s) (M.differential d Q) := by
  rw [Nat.succ_mul]
  exact dr_cap _ _ _ h.denom h.velocity hQ

theorem Motion.controlled (h₁ : M.Small B.S s) (h₂ : M.Small B.T v)
    (h : ∀ z ∈ T, M.Regular d (j z)) : Controlled B (M.differential d) T j s v :=
  ⟨fun {_ _} hf => ⟨h₁.growth hf.first,h₂.growth hf.second⟩,
    fun z hz => Tangent.thickened (h z hz).velocity 1⟩

theorem freeze_full (x : Coord → E) : freeze 3 x = x := by
  funext k
  rw [freeze,ite_eq_left (by omega)]

def scalarMotion (d : Derivation ℤ E E) (Q : MvPolynomial Coord E) :=
  Implicit.motion d (after 3) Q 3 0

theorem scalar_fixed (d : Derivation ℤ E E) (Q : MvPolynomial Coord E) :
    (scalarMotion d Q).differential d Q = 0 := by
  have h := Implicit.delta_Q d (after 3) Q 3
  rw [Implicit.delta,dr_apply] at h
  unfold scalarMotion Motion.differential
  rw [dr_apply]
  simp only [Implicit.motion,mul_assoc]
  rw [←mul_sum,←mul_add,h,mul_zero]

theorem Aligned.full_regular (ha : Aligned d x 3)
    (hQ : eval x Q = 0) (hA : eval x (pderiv 3 Q) ≠ 0) :
    (scalarMotion d Q).Regular d x :=
  by simpa only [freeze_full,scalarMotion] using ha.regular (fun _ _ => by omega) hQ hA

theorem Law.controlled (hQ : Law Q 3 b w) (hc : Speeds B l s v)
    (hb : 2*(b-1) ≤ s) (hw : 2*(w-3)+1 ≤ v)
    (hx : ∀ z ∈ T, Aligned d (j z) 3)
    (hq : ∀ z ∈ T, eval (j z) Q = 0)
    (ha : ∀ z ∈ T, eval (j z) (pderiv 3 Q) ≠ 0) :
    Controlled B ((scalarMotion d Q).differential d) T j s v :=
  Motion.controlled (by rw [hc.first];exact hQ.first hc.ordinary hb)
    (by rw [hc.second];exact hQ.second hw)
    (fun z hz => (hx z hz).full_regular (hq z hz) (ha z hz))

theorem Heavy.implies_tangent [CharP E p] [Infinite E]
    (h : Heavy B P T j s v l c m) (hs : Speeds B l s v) (hp : 17000 < p)
    (hr : 49584 ≤ m)
    (hQ : Law Q 3 b w) (hb : 2*(b-1) ≤ s) (hw : 2*(w-3)+1 ≤ v)
    (hx : ∀ z ∈ T, Aligned d (j z) 3)
    (ha : ∀ z ∈ T, eval (j z) (pderiv 3 Q) ≠ 0)
    (hH : Q ∈ P) (hH' : pderiv 3 Q ∉ P) (bmax : b ≤ 275)
    (hR : R ∈ P) (hR' : Prime R) (hR'' : R.totalDegree ≤ 275)
    (haux : ∃ F, F ∉ Ideal.span {R} ∧ F.totalDegree ≤ 7652 ∧
      ∀ z ∈ T, eval (j z) F = 0) :
    Tangent ((scalarMotion d Q).differential d) P := by
  have hv (z : K) (hz : z ∈ T) : eval (j z) Q = 0 := by
    rw [←aeval_eq_eval];exact h.sites z hz Q hH
  refine h.scalar_tangent hs (hQ.controlled hs hb hw hx hv ha) hp hr hH hH'
    (hQ.ordinary.trans bmax) (by rw [scalar_fixed]; exact Ideal.zero_mem _) ?_
  intro F _ hF _ _
  by_cases hd : F ∣ R
  · obtain ⟨L,hL,hL',hs⟩ := haux
    have hd' : R ∣ F := (hF.irreducible.associated_of_dvd hR'.irreducible hd).symm.dvd
    exact ⟨L,fun he => hL (Ideal.mem_span_singleton.mpr (hd'.trans
      (Ideal.mem_span_singleton.mp he))),hL',hs⟩
  exact ⟨R,fun he => hd (Ideal.mem_span_singleton.mp he),hR''.trans (by decide),
    fun z hz => by rw [←aeval_eq_eval];exact h.sites z hz R hR⟩

end Aster71
end
end

/- AsterCheck71 -/
section
/-! The shifted determinant vanishes on every surface above its target
price. On the regular graph there is margin for two million derivatives. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical

local notation "Coord" => Fin 4
variable {E : Type} [Field E] {d : Derivation ℤ E E}
  {n b s v l w p : ℕ} {Q : MvPolynomial Coord E} {x : Coord → E} {i : Coord}
  {f : Family} {ι : K →+* E} {u : E} {j : K → Coord → E}
  {T S : Finset K} {B : Box Coord} {r : Rate} {basis : f.Basis}
  {P : Ideal (MvPolynomial Coord E)}

variable {M : Motion E Coord} {c : ℚ}

def Motion.check (M : Motion E Coord) (d : Derivation ℤ E E)
    {f : Family} (basis : f.Basis) (ι : K →+* E) (u : E) (n y : ℕ) :=
  (square (basis.sourceL ι u M.D (M.flow d) n) (basis.sourceR ι u M.D (M.flow d) n)
    (y+basis.d) (y-basis.d)).det

theorem Motion.Small.check {W : Coord → ℕ} (h : M.Small W s) (d : Derivation ℤ E E)
    (basis : f.Basis) (ι : K →+* E) (u : E) {y : ℕ}
    (hy : basis.d ≤ y) (hn : 2*y ≤ n) :
    WeightCap W ((y*y+2*y-basis.d*basis.d)*s) (M.check d basis ι u n y) := by
  have hh := (basis.source_budget (G:=M.flow d) (n:=n) ι u h.denom
    (fun _ _ => h.flow d _)).square hy hn
  have he : y*y + 2*y - basis.d*basis.d = y*y - basis.d*basis.d + 2*y := by
    have := Nat.mul_le_mul hy hy
    omega
  rw [he,add_mul]
  exact hh

theorem JetData.check (h : JetData f ι u d j T i n)
    (hm : ∀ z ∈ T, M.Regular d (j z)) (h₀ : M.value = 0)
    (basis : f.Basis) {y δ : ℕ} (hδ : 18808=δ) (hy : δ ≤ y) (hn : 2*y ≤ n) :
    ∀ z ∈ T, M.check d basis ι u n y ∈ thick (j z) (y-δ) := by
  intro z hz
  have hc : ∀ a ∈ T, j a M.value = (translate ι u (f.g a)).coeff 0 :=
    by rw [h₀];exact h.init
  have hh := M.sample_stream hm hc h.constant h.unit h.char z hz
  exact (basis.source_sample ι u z (hm _ hz).unit hh).square (h.inside hz) hδ hy hn

theorem Heavy.singular (h : Heavy B P T j s v l c r.surface)
    (hr : r.Valid basis.d) (hn : 2*r.x ≤ n)
    (hJ : JetData f ι u d j T i n)
    (hm : ∀ z ∈ T, M.Regular d (j z)) (h₀ : M.value = 0)
    (hs : M.Small B.S s) (hv : M.Small B.T v) :
    M.check d basis ι u n r.x ∈ P := by
  obtain ⟨hd,hx,_⟩ := hr.bounds
  have h' : basis.d ≤ r.x := hd.trans (le_trans (by decide) hx)
  have hfee : Tariff B s v (M.check d basis ι u n r.x) (r.wt basis.d) :=
    ⟨hs.check _ _ _ _ h' hn,hv.check _ _ _ _ h' hn⟩
  have ht := hr.charges.1
  have hw : 18808 < r.x := by omega
  generalize hδ : (18808:ℕ) = δ at hw ht
  exact h.contains hfee (t:=r.x-δ) (by omega)
    (ht.le.trans_eq (mul_comm _ _)) (hJ.check hm h₀ basis hδ hw.le hn)

theorem Heavy.singular_graph (h : Heavy B P T j s v l c r.graph)
    (hr : r.Valid basis.d) (hn : 2*r.x ≤ n)
    (hJ : JetData f ι u d j T i n)
    (hm : ∀ z ∈ T, M.Regular d (j z)) (h₀ : M.value = 0)
    (hs : M.Small B.S s) (hv : M.Small B.T v) :
    Still (M.differential d) P 1600000 (M.check d basis ι u n r.x) := by
  obtain ⟨hd,hx,_⟩ := hr.bounds
  have h' : basis.d ≤ r.x := hd.trans (le_trans (by decide) hx)
  have hfee : Tariff B s v (M.check d basis ι u n r.x) (r.wt basis.d) :=
    ⟨hs.check _ _ _ _ h' hn,hv.check _ _ _ _ h' hn⟩
  have ht := hr.charges.2.1
  have hw : 18808 < r.x := by omega
  generalize hδ : (18808:ℕ) = δ at hw ht
  exact h.still hfee (t:=r.x-δ) (by omega)
    (by rw [mul_comm _ r.graph];omega)
    (hJ.check hm h₀ basis hδ hw.le hn)
    (fun z hz => Tangent.thickened (hm z hz).velocity _) (Motion.controlled hs hv hm).deriv

end Aster71
end
end

/- AsterInvariant71 -/
section
/-! Reduction of the strong surface estimate to the singular determinant
on an invariant surface. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical

local notation "Coord" => Fin 4
variable {E : Type} [Field E] {d : Derivation ℤ E E}
  {n b s v l w p : ℕ} {Q : MvPolynomial Coord E} {x : Coord → E} {i : Coord}
  {f : Family} {ι : K →+* E} {u : E} {j : K → Coord → E}
  {T S : Finset K} {B : Box Coord} {r : Rate} {basis : f.Basis}
  {P : Ideal (MvPolynomial Coord E)}

variable {R : MvPolynomial Coord E} {c : ℚ}

structure Invariant (P : Ideal (MvPolynomial Coord E)) (S : Finset K)
    (basis : f.Basis) (ι : K →+* E) (u : E) (d : Derivation ℤ E E)
    (j : K → Coord → E) (n : ℕ) (r : Rate) (B : Box Coord) (l s v : ℕ)
    (Q : MvPolynomial Coord E) : Prop where
  heavy : Heavy B P S j s v l ((r.c+1:ℚ)/l) r.surface
  jets : JetData f ι u d j S 3 n
  law : Q ∈ P
  sep : pderiv 3 Q ∉ P
  regular : ∀ z ∈ S, (scalarMotion d Q).Regular d (j z)
  speed₁ : (scalarMotion d Q).Small B.S s
  speed₂ : (scalarMotion d Q).Small B.T v
  tangent : Tangent ((scalarMotion d Q).differential d) P
  singular : (scalarMotion d Q).check d basis ι u n r.x ∈ P

theorem JetData.toInvariant [CharP E p] [Infinite E]
    (h : JetData f ι u d j T 3 n) (hs : Speeds B l s v)
    (hr : r.Valid basis.d) (hn : 2*r.x ≤ n) (hp : 17000 < p)
    (hQ : Law Q 3 b w) (hb : 2*(b-1) ≤ s) (hw : 2*(w-3)+1 ≤ v)
    (ha : ∀ z ∈ T, eval (j z) (pderiv 3 Q) ≠ 0)
    (hH : Q ∈ P) (hH' : pderiv 3 Q ∉ P) (bmax : b ≤ 275)
    (hR : R ∈ P) (hR' : Prime R) (hR'' : R.totalDegree ≤ 275)
    (haux : ∃ F, F ∉ Ideal.span {R} ∧ F.totalDegree ≤ 7652 ∧
      ∀ z ∈ T, eval (j z) F = 0)
    (ht : Heavy B P T j s v l ((r.c+1:ℚ)/l) r.surface) :
    Invariant P T basis ι u d j n r B l s v Q := by
  have h₁ : (scalarMotion d Q).Small B.S s := by rw [hs.first];exact hQ.first hs.ordinary hb
  have h₂ : (scalarMotion d Q).Small B.T v := by rw [hs.second];exact hQ.second hw
  have hv (z : K) (hz : z ∈ T) : (scalarMotion d Q).Regular d (j z) :=
    (h.aligned z hz).full_regular (by rw [←aeval_eq_eval];exact ht.sites z hz Q hH) (ha z hz)
  exact ⟨ht,h,hH,hH',hv,h₁,h₂,ht.implies_tangent hs hp hr.bounds.2.2.2.2.2.1
    hQ hb hw h.aligned ha hH hH' bmax hR hR' hR'' haux,
    ht.singular hr hn h hv rfl h₁ h₂⟩

end Aster71
end
end

/- AsterThreshold71 -/
section
/-! Numerical endpoint after discarding the zero separant. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical

local notation "Coord" => Fin 4
variable {E : Type} [Field E] {d : Derivation ℤ E E}
  {n b s v l w p : ℕ} {Q : MvPolynomial Coord E} {x : Coord → E} {i : Coord}
  {f : Family} {ι : K →+* E} {u : E} {j : K → Coord → E}
  {T S : Finset K} {B : Box Coord} {r : Rate} {basis : f.Basis}
  {P : Ideal (MvPolynomial Coord E)}

theorem Rate.Valid.scalar_end {m : ℕ} (h : r.Valid m) :
    ((r.c+1:ℚ)/l)*(r.surface/l) + ((r.c+1:ℚ)/l)*(1/l) ≤
      7718000000/(l:ℚ)^2 := by
  rw [div_mul_div_comm,div_mul_div_comm,←add_div,pow_two]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hh := h.charges.2.2.1
  have hk := h.tight
  have ht : (r.c+1)*r.surface + (r.c+1)*1 ≤ 7718000000 := by omega
  exact_mod_cast ht

theorem Rate.Valid.scalar_direct {m : ℕ} (h : r.Valid m) :
    ((r.c+1:ℚ)/l)*(r.surface/l) ≤ 7718000000/(l:ℚ)^2 :=
  by
    have hk : 0 ≤ ((r.c+1:ℚ)/l)*(1/l) := by positivity
    exact (le_add_of_nonneg_right hk).trans h.scalar_end

end Aster71
end
end

/- AsterStrong71 -/
section
/-! A conditional surface estimate with only the regular invariant
determinant obstruction remaining. The auxiliary equation can have any
degree up to the stated physical cap. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical

local notation "Coord" => Fin 4
variable {E : Type} [Field E] {d : Derivation ℤ E E}
  {n b s v l w p : ℕ} {Q : MvPolynomial Coord E} {x : Coord → E} {i : Coord}
  {f : Family} {ι : K →+* E} {u : E} {j : K → Coord → E}
  {T S : Finset K} {B : Box Coord} {r : Rate} {basis : f.Basis}
  {P : Ideal (MvPolynomial Coord E)}

theorem JetData.strong [CharP E p] [Infinite E]
    (h : JetData f ι u d j T 3 n) (hs : Speeds B l s v)
    (hr : r.Valid basis.d) (hn : 2*r.x ≤ n) (hn' : 2*r.beta ≤ n)
    (hl : l ≤ r.c) (hp : 17000 < p)
    (hQ : Law Q 3 b w) (hb : 2*(b-1) ≤ s) (hw : 2*(w-3)+1 ≤ v)
    (hi : 3 ∈ Q.vars) (bmax : b ≤ 275) (hq : Prime Q)
    (haux : ∃ F, F ∉ Ideal.span {Q} ∧ F.totalDegree ≤ 7652 ∧ ∀ z ∈ T, eval (j z) F = 0)
    (hex : ∀ P, Q ∈ P → ∀ S ⊆ T, ∀ F, Derived d Q F →
      Invariant P S basis ι u d j n r B l s v F → False) :
    RateCap (B.chart E) (Ideal.span {Q}) T j (fun _ => 1) 2 (7718000000/(l:ℚ)^2) := by
  intro P hP hprime hdim
  let U := incident P T j
  let C := (r.c+1:ℚ)/l
  let A := C*((r.surface:ℚ)/l)
  let M := coeff (B.chart E) P 2
  have hm : 0 ≤ M := coeff_nonneg hdim.le
  have hC : 0 ≤ C := by unfold C;positivity
  have hU : U ⊆ T := incident_sub
  have hv (z : K) (hz : z ∈ U) : j z ∈ zeroLocus E P := (mem_incident.mp hz).2
  have hj := h.sub hU (le_refl 3)
  have hc := ((hj.curve hQ hi (by omega : b<p) hs hb hw hr hn' hl).restrict hP)
  have hbase := hP (Ideal.mem_span_singleton_self Q)
  rw [←load_incident]
  by_cases hh : Cap (load P U j (fun _ => 1)) 2 (A*M)
  · exact cap_mono hh (fun _ => le_rfl) (mul_le_mul_of_nonneg_right hr.scalar_direct hm)
  have he : Heavy B P U j s v l C r.surface :=
    ⟨hprime,hdim,hv,hs.pos,hs.horizontal,hs.vertical,hC,hc,hh⟩
  have hR : 49584 ≤ r.surface := hr.bounds.2.2.2.2.2.1
  obtain ⟨F,a,hf,hf',hder,hmem,hunk⟩ :=
    he.full hs hj.aligned (by omega) hQ hi (by omega : b<p) hbase
  let S := U.filter (fun z => eval (j z) (pderiv 3 F) ≠ 0)
  have hS : S ⊆ U := filter_subset _ _
  have hwt : 2*(a-3)+1 ≤ v := by omega
  have ha : Cap (load P S j (fun _ => 1)) 2 (A*M) := by
    by_contra h'
    have he' : Heavy B P S j s v l C r.surface :=
      ⟨hprime,hdim,fun z hz => hv z (hS hz),hs.pos,hs.horizontal,hs.vertical,
        hC,hc.sub hS,h'⟩
    obtain ⟨G,hg,hg',hg''⟩ := haux
    apply hex P hbase S (Subset.trans hS hU) F hder
    exact (hj.sub hS (le_refl 3)).toInvariant hs hr hn hp hf hb hwt
      (fun z hz => (mem_filter.mp hz).2) hmem hunk bmax hbase hq (hQ.ordinary.trans bmax)
      ⟨G,hg,hg',fun z hz => hg'' z (hU (hS hz))⟩ he'
  have ht := hc.discard (d:=2) hC (by decide) le_rfl hprime hdim hunk
    (hf.allowed hs hb hwt) (a:=A) ha
  exact cap_mono ht (fun _ => le_rfl) (mul_le_mul_of_nonneg_right hr.scalar_end hm)

end Aster71
end
end

/- AsterOrbit71 -/
section
/-! The coordinate field of an invariant component inherits a derivation.
Its translated stream satisfies the full coefficient recurrence, as soon
as the velocity denominator has its prescribed derivative. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical

variable {E F : Type} [Field E] [Field F] {d : Derivation ℤ E E}
  {φ : MvPolynomial (Fin 4) E →+* F} {δ : Derivation ℤ F F} {M : Motion E (Fin 4)}
  {n a b k x : ℕ} {u : E} {ι : K →+* E}

structure Orbit (φ : MvPolynomial (Fin 4) E →+* F) (M : Motion E (Fin 4))
    (d : Derivation ℤ E E) (δ : Derivation ℤ F F) : Prop where
  coeff : ∀ P, φ (M.differential d P) = φ M.D * δ (φ P)
  denom : φ M.D ≠ 0
  rate : φ M.R = δ (φ M.D)

namespace Orbit

theorem exists_orbit (h : Fractions φ) (ht : Tangent (M.differential d) (RingHom.ker φ))
    (hu : φ M.D ≠ 0) (hr : φ (M.differential d M.D) = φ M.D * φ M.R) :
    ∃ δ, Orbit φ M d δ := by
  obtain ⟨D,hD⟩ := h.extend ht
  let δ : Derivation ℤ F F := (φ M.D)⁻¹ • D
  have he (P : MvPolynomial (Fin 4) E) : φ (M.differential d P) = φ M.D * δ (φ P) := by
    change _ = φ M.D * ((φ M.D)⁻¹ * D (φ P))
    rw [←mul_assoc,mul_inv_cancel₀ hu,one_mul,hD]
  exact ⟨δ,he,hu,mul_left_cancel₀ hu (hr.symm.trans (he _))⟩

theorem base (h : Orbit φ M d δ) (c : E) :
    δ (φ (C c)) = φ (C (d c)) := by
  apply mul_left_cancel₀ h.denom
  rw [←h.coeff,Motion.differential,dr_C,map_mul]

theorem recurrence_aux (δ : Derivation ℤ F F) (a z y : F) (i : ℕ)
    (ha : a ≠ 0)
    (h : a^(i+1)*y = (i+1:F)⁻¹ * (a*δ (a^i*z) - (i:F)*(δ a*(a^i*z))))
    (hi : (i+1:F) ≠ 0) :
    δ z = (i+1:F)*y := by
  have h₀ := advance δ a z (δ z/(i+1:F)) i hi (by rw [mul_div_cancel₀ _ hi])
  rw [mul_assoc (i:F)] at h₀
  have he := mul_left_cancel₀ (pow_ne_zero (i+1) ha) (h.trans h₀)
  rw [he,mul_div_cancel₀ _ hi]

theorem horizontal (h : Orbit φ M d δ) (hc : ∀ i, i+1 < n → (i+1:E) ≠ 0) :
    Horizontal δ (n-1) (unwind φ M.D (M.flow d) n) := by
  rw [Horizontal.recurrence]
  intro i hi
  have hi' : i+1 < n := by omega
  have hi₀ : (i+1:F) ≠ 0 := by
    have he := (map_ne_zero_iff (φ.comp MvPolynomial.C)
      (RingHom.injective _)).mpr (hc i hi')
    simpa using he
  apply recurrence_aux _ (φ M.D) _ _ _ h.denom _ hi₀
  have hh := unwind_coeff h.denom (M.flow d) _ hi'
  rw [Motion.flow,Motion.step,←Motion.differential,map_mul,map_sub,map_mul,map_mul,h.coeff,
    h.rate,unwind_coeff h.denom _ i (by omega : i<n)] at hh
  have he : φ (C (i+1:E)⁻¹) = (i+1:F)⁻¹ := by
    change (φ.comp C) _ = _
    rw [map_inv₀,map_add,map_natCast,map_one]
  rw [he] at hh
  simpa only [map_natCast,map_add,map_one] using hh.symm

end Orbit
end Aster71
end
end

/- AsterContinuation71 -/
section
/-! A short singular interpolation window on an invariant component
continues all the way through any Taylor prefix below the characteristic. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial
open scoped Classical

variable {E F : Type} [Field E] [Field F] {d : Derivation ℤ E E}
  {a b k m n x : ℕ} {A B P Q V W : Polynomial E}

theorem continuation
    (hc : ∀ i < n, (i+1:E) ≠ 0)
    (hv : ¬ Polynomial.X ∣ V) (hw : ¬ Polynomial.X ∣ W)
    (h₁ : Horizontal d n V) (h₂ : Horizontal d n W)
    (hx : k < x) (hn : 2*x ≤ n+1)
    (hs : (square V W (x+k) (x-k)).det = 0) :
    ∃ y, k ≤ y ∧ y < x ∧ ∃ q : Primitive V W k y (n+1),
      sweep d q.A = 0 ∧ sweep d q.B = 0 := by
  obtain ⟨A,B,ha⟩ := approx_of_singular hx hs
  obtain ⟨y,hy,hxy,⟨p⟩⟩ := square_primitive ha hv hw
  have hd : 2*y+1 ≤ n := by omega
  obtain ⟨q,hA,hB⟩ := p.normalized hv (h₁.mono hd) (h₂.mono hd)
  have H := (h₁.mul (Horizontal.of_zero hA)).add (h₂.mul (Horizontal.of_zero hB))
  have hcontact := H.extend_order (X_pow_dvd_iff.mp q.contact 0 (by omega)) hc
  exact ⟨y,hy,hxy,⟨q.A,q.B,q.nonzeroA,q.nonzeroB,q.gcd,
    q.capA,q.capB,q.full,hcontact⟩,hA,hB⟩

theorem continue_n (hn : 2*x ≤ n) (hc : ∀ i, i+1 < n → (i+1:E) ≠ 0)
    (hv : ¬ Polynomial.X ∣ V) (hw : ¬ Polynomial.X ∣ W)
    (h₁ : Horizontal d (n-1) V) (h₂ : Horizontal d (n-1) W)
    (hx : k < x) (hs : (square V W (x+k) (x-k)).det = 0) :
    ∃ y, k ≤ y ∧ y < x ∧ ∃ q : Primitive V W k y n,
      sweep d q.A = 0 ∧ sweep d q.B = 0 := by
  have hh := continuation (n:=n-1) (fun i hi => hc i (by omega)) hv hw h₁ h₂ hx (by omega) hs
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hh

end Aster71
end
end

/- AsterPair71 -/
section
/-! The reconstructed pair over the differential field of a prime. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical

variable {E F : Type} [Field E] [Field F] {d : Derivation ℤ E E}
  {φ : MvPolynomial (Fin 4) E →+* F} {δ : Derivation ℤ F F} {M : Motion E (Fin 4)}
  {n a b k x : ℕ} {u : E} {ι : K →+* E}

variable {f : Family} {b : f.Basis}

def baseMap (φ : MvPolynomial (Fin 4) E →+* F) : E →+* F :=
  φ.comp MvPolynomial.C

def row (φ : MvPolynomial (Fin 4) E →+* F) (ι : K →+* E) (u : E)
    (G : Polynomial F) (P Q : Polynomial K) :=
  (translate ι u P).map (baseMap φ) - (translate ι u Q).map (baseMap φ)*G

abbrev ProjectivePair (φ : MvPolynomial (Fin 4) E →+* F) (b : f.Basis)
    (ι : K →+* E) (u : E) (G : Polynomial F) (x n : ℕ) :=
  Primitive (row φ ι u G b.P b.Q) (row φ ι u G b.R b.S) b.d x n

namespace Orbit
variable (h : Orbit φ M d δ)
include h

theorem translate_fixed (hc : ∀ a, d (ι a) = 0) (hu : d u = 1) (P : Polynomial K) :
    sweep δ ((translate ι u P).map (baseMap φ)) = 0 := by
  have hρ (a : E) : δ (baseMap φ a) = baseMap φ (d a) := h.base a
  ext i
  rw [sweep_coeff,coeff_map,coeff_map,hρ,translated_derivative hc hu,
    map_mul,map_add,map_natCast,map_one,sub_self,coeff_zero]

theorem horizontal_row (hc : ∀ a, d (ι a) = 0) (hu : d u = 1)
    (hchar : ∀ i, i+1 < n → (i+1:E) ≠ 0) (P Q : Polynomial K) :
    Horizontal δ (n-1) (row φ ι u (unwind φ M.D (M.flow d) n) P Q) :=
  (Horizontal.of_zero (n:=n-1) (h.translate_fixed hc hu P)).sub
    ((Horizontal.of_zero (n:=n-1) (h.translate_fixed hc hu Q)).mul (h.horizontal hchar))

theorem pair (hc : ∀ a, d (ι a) = 0) (hu : d u = 1)
    (hchar : ∀ i, i+1 < n → (i+1:E) ≠ 0)
    (hf : ∀ i, nodeAt ι u i ≠ 0)
    (hm : ∀ c, φ (MvPolynomial.X M.value) ≠ baseMap φ c)
    (hx : b.d < x) (hn : 2*x ≤ n) (hs : φ (M.check d b ι u n x) = 0) :
    ∃ y, b.d ≤ y ∧ y < x ∧
      ∃ q : ProjectivePair φ b ι u (unwind φ M.D (M.flow d) n) y n,
        sweep δ q.A = 0 ∧ sweep δ q.B = 0 := by
  have hh := b.source_generic ι u hf (φ:=φ) (ρ:=baseMap φ) (G:=M.flow d)
    (fun _ => rfl) h.denom (by rw [Motion.flow];exact hm) (by omega : 0<n)
  have hv := (hh.presents.square_zero (by omega : x+b.d+(x-b.d) ≤ n)).mp hs
  have hc' (i : ℕ) (hi : i+1 < n) : (i+1:F) ≠ 0 := by
    simpa only [map_add,map_natCast,map_one] using
      (map_ne_zero_iff (baseMap φ) (baseMap φ).injective).mpr (hchar i hi)
  have hm₁ := h.horizontal_row hc hu hchar b.P b.Q
  have hm₂ := h.horizontal_row hc hu hchar b.R b.S
  exact continue_n (d:=δ) (E:=F) (k:=b.d) (x:=x) hn hc' hh.liveL hh.liveR hm₁ hm₂ hx hv

end Orbit
end Aster71
end
end

/- AsterRecon71 -/
section
/-! Applying the reconstructed pair to a moving scalar surface. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical

local notation "Coord" => Fin 4
variable {E : Type} [Field E] {d : Derivation ℤ E E}
  {n b s v l w p : ℕ} {Q : MvPolynomial Coord E} {x : Coord → E} {i : Coord}
  {f : Family} {ι : K →+* E} {u : E} {j : K → Coord → E}
  {T S : Finset K} {B : Box Coord} {r : Rate} {basis : f.Basis}
  {P : Ideal (MvPolynomial Coord E)}

variable {F : Type} [Field F] {φ : MvPolynomial Coord E →+* F} {c : ℚ} {m : ℕ}

theorem Heavy.moving (h : Heavy B (RingHom.ker φ) T j s v l c m)
    (h₁ : 1 ≤ c*((m:ℚ)/l)) (hi : Set.InjOn (fun z => j z 0) (T : Set K)) :
    ∀ a, φ (MvPolynomial.X 0) ≠ baseMap φ a := by
  intro a ha
  have hx : MvPolynomial.X 0 - C a ∈ RingHom.ker φ := by
    rw [RingHom.mem_ker,map_sub]
    exact sub_eq_zero.mpr ha
  have he (z : K) (hz : z ∈ T) : j z 0 = a := by
    have h' := h.sites z hz _ hx
    rwa [aeval_eq_eval,eval_sub,eval_X,eval_C,sub_eq_zero] at h'
  have ht : T.card ≤ 1 := card_le_one.mpr fun z hz y hy => hi hz hy
    ((he z hz).trans (he y hy).symm)
  exact h.excess (load_unit h.dim_eq (le_trans (by exact_mod_cast ht) h₁))

theorem scalar_rate (d : Derivation ℤ E E) (Q : MvPolynomial Coord E) :
    (scalarMotion d Q).differential d (scalarMotion d Q).D =
      (scalarMotion d Q).D * (scalarMotion d Q).R := by
  have he (P : MvPolynomial Coord E) :
      (scalarMotion d Q).differential d P =
        pderiv 3 Q * (Implicit.delta d (after 3) Q 3 P) := by
    unfold scalarMotion Motion.differential Implicit.delta
    rw [dr_apply,dr_apply]
    simp only [Implicit.motion,mul_add,mul_sum,mul_assoc]
  rw [he]
  simp only [scalarMotion,Implicit.motion,Derivation.leibniz,smul_eq_mul]
  ring

structure Reconstruction (φ : MvPolynomial Coord E →+* F) (basis : f.Basis)
    (ι : K →+* E) (u : E) (M : Motion E Coord) (d : Derivation ℤ E E)
    (n x : ℕ) where
  deriv : Derivation ℤ F F
  orbit : Orbit φ M d deriv
  moving : ∀ a, φ (MvPolynomial.X M.value) ≠ baseMap φ a
  clear : Fractions φ
  size : ℕ
  lower : basis.d ≤ size
  upper : size < x
  pair : ProjectivePair φ basis ι u (unwind φ M.D (M.flow d) n) size n
  left : sweep deriv pair.A = 0
  right : sweep deriv pair.B = 0

theorem Invariant.reconstruct (h : Invariant P T basis ι u d j n r B l s v Q)
    (hr : r.Valid basis.d) (hn : 2*r.x ≤ n) (hl : l ≤ r.c) (ht : l ≤ r.surface) :
    ∃ (F : Type) (_ : Field F) (φ : MvPolynomial Coord E →+* F), P = RingHom.ker φ ∧
      Nonempty (Reconstruction φ basis ι u (scalarMotion d Q) d n r.x) := by
  obtain ⟨F,inst,φ,rfl,hh⟩ := fraction_point P h.heavy.prime
  have hD : φ (scalarMotion d Q).D ≠ 0 := by
    have h₀ : φ (pderiv 3 Q) ≠ 0 := h.sep
    simpa only [scalarMotion,Implicit.motion,map_mul,mul_ne_zero_iff,and_self] using h₀
  obtain ⟨δ,hδ⟩ := Orbit.exists_orbit hh h.tangent hD (by rw [scalar_rate,map_mul])
  have hl' := h.heavy.scale
  have h₁ : 1 ≤ (r.c+1:ℚ)/l := by
    rw [le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast (show l ≤ r.c+1 by omega)
  have h₂ : 1 ≤ (r.surface:ℚ)/l := by rw [le_div_iff₀ (by positivity),one_mul];exact_mod_cast ht
  have hm := h.heavy.moving (one_le_mul_of_one_le_of_one_le h₁ h₂) h.jets.values
  obtain ⟨hd,hx,_⟩ := hr.bounds
  obtain ⟨y,hy,hy',q,hq,hq'⟩ := hδ.pair (b:=basis) h.jets.constant h.jets.unit
    h.jets.char h.jets.fresh hm (by omega : basis.d < r.x) hn (RingHom.mem_ker.mp h.singular)
  exact ⟨F,inst,φ,rfl,⟨⟨δ,hδ,hm,hh,y,hy,hy',q,hq,hq'⟩⟩⟩

end Aster71
end
end

/- AsterBack71 -/
section
/-! Normalization at infinity and translation back to the independent physical variable. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Matrix Polynomial Finset Koala73.Geometry
open scoped Classical

variable {E F σ : Type} [Field E] [Field F] {D : MvPolynomial σ E}
  {P Q : Polynomial (MvPolynomial σ E)} {V W A B : Polynomial F}
  {d x k a b m n t r c s : ℕ} {w : σ → ℕ}
  {φ : MvPolynomial σ E →+* F} {ρ : E →+* F}
  {e : (Fin m ⊕ Fin k) ≃ Col a b}

def back (ρ : E →+* F) (u : E) (z : F) (A : Polynomial F) :=
  C z * taylor (-(ρ u)) A

theorem back_eval (u y : E) (z : F) :
    eval (ρ y) (back ρ u z A) = z * eval (ρ (y-u)) A := by
  rw [back,eval_mul,eval_C,taylor_eval,map_sub,sub_eq_add_neg]

theorem back_degree (ρ : E →+* F) (u : E) {z : F} (hz : z ≠ 0) (A : Polynomial F) :
    (back ρ u z A).natDegree = A.natDegree := by
  rw [back,natDegree_C_mul hz,natDegree_taylor]

theorem back_fixed {δ : Derivation ℤ F F} {u : E}
    (hu : δ (ρ u) = 1) (hA : sweep δ A = 0) {z : F} (hz : δ z = 0) :
    coeffDer δ (back ρ u z A) = 0 := by
  rw [back,Derivation.leibniz,sweep_back hu hA,coeffDer_C,hz,map_zero,smul_zero,smul_zero,zero_add]

theorem back_unit (ρ : E →+* F) (u : E) (hA : A ≠ 0) :
    (back ρ u A.leadingCoeff⁻¹ A).coeff A.natDegree = 1 := by
  rw [back,coeff_C_mul,coeff_taylor_natDegree,
    inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hA)]

theorem back_scale_fixed {δ : Derivation ℤ F F} {v : F}
    (hv : δ v = 1) (hA : sweep δ A = 0) : δ A.leadingCoeff⁻¹ = 0 := by
  have h := congrArg (fun p : Polynomial F => p.coeff A.natDegree) (sweep_back hv hA)
  rw [coeffDer_coeff,coeff_taylor_natDegree,coeff_zero] at h
  rw [Derivation.leibniz_inv,h]
  simp

theorem Common.back [Infinite E] (H : Common φ ρ e D P Q A B)
    (h : Budget w c s n P Q) (hD : WeightCap w c D)
    (ha : a=x+d+k) (hb : b+d=x+k) (hm : m=2*x+k) (hd : d ≤ x) (hn : m ≤ n)
    (u : E) {z : F} (hz : z ≠ 0) :
    ∃ v : F, v ≠ 0 ∧ ∀ (y : Fin k → Bool) (l : Fin k → ℕ),
      Fits φ w (tariff d x k (x+d)*c+m*s)
        (v * ∏ i,(if y i then Aster71.back ρ u z A else Aster71.back ρ u z B).coeff (l i)) := by
  let g := ((φ D)^baseWeight a b)⁻¹ * (φ D)^tailWeight (x+d) k * H.c
  have hg : g ≠ 0 := mul_ne_zero (mul_ne_zero (inv_ne_zero (pow_ne_zero _ H.unit))
      (pow_ne_zero _ H.unit)) H.ne
  refine ⟨g * (z^k)⁻¹,mul_ne_zero hg (inv_ne_zero (pow_ne_zero _ hz)),fun y l => ?_⟩
  refine Fits.prod_coeff H.coeff
    (fun i => if y i then Aster71.back ρ u z A else Aster71.back ρ u z B) _ ?_ l
  intro p hp
  have he (i : Fin k) :
      eval (ρ (p i)) (if y i then Aster71.back ρ u z A else Aster71.back ρ u z B) =
      z * eval (ρ (p i-u)) (if y i then A else B) := by
    cases hy : y i <;> exact back_eval _ _ _
  simp_rw [he]
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,mul_assoc g,
    inv_mul_cancel_left₀ (pow_ne_zero _ hz)]
  exact H.evals h hD ha hb hm hd hn (fun i => p i-u)
    (fun _ _ h => hp (sub_left_inj.mp h)) y

end Aster71
end
end

/- AsterBlockBound71 -/
section
/-! Block degree bound with the same constants for scalar and graph motions. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical

variable {E F : Type} [Field E] [Field F] {d : Derivation ℤ E E}
  {φ : MvPolynomial (Fin 4) E →+* F} {δ : Derivation ℤ F F} {M : Motion E (Fin 4)}
  {n a k x s : ℕ} {w : Fin 4 → ℕ} {r : Rate} {u : E} {ι : K →+* E}

variable {f : Family} {b : f.Basis}

theorem Rate.Valid.block (h : r.Valid a) (hk : k = 1000000)
    (hd : a ≤ x) (hx : x < r.x) (s : ℕ) :
    tariff a x k (x+a)*s+(2*x+k)*s ≤ k*(51000*s) := by
  rw [←add_mul,←mul_assoc]
  apply Nat.mul_le_mul_right
  obtain ⟨_,_,_,_,hh⟩ := h.charges
  have h1 := Nat.mul_le_mul hd hd
  have h2 := Nat.mul_le_mul hx.le hx.le
  unfold Rate.wt at hh
  unfold tariff
  rw [←hk] at hh
  have he : k*51000 = 51000000000 := by rw [hk]
  rw [he]
  have h3 := Nat.mul_le_mul_right k (Nat.add_le_add_right hx.le a)
  rw [mul_comm k (x+a)]
  rw [show r.x+a+2 = (r.x+a)+2 from rfl,add_mul] at hh
  omega

namespace Reconstruction
variable (h : Reconstruction φ b ι u M d n x)

def A := back (baseMap φ) u h.pair.A.leadingCoeff⁻¹ h.pair.A
def B := back (baseMap φ) u h.pair.A.leadingCoeff⁻¹ h.pair.B

include h in
theorem center (hu : d u = 1) : h.deriv (baseMap φ u) = 1 := by
  have he : h.deriv (baseMap φ u) = baseMap φ (d u) := h.orbit.base _
  rw [he,hu,map_one]

include h in
theorem fixed (hu : d u = 1) : coeffDer h.deriv h.A = 0 ∧ coeffDer h.deriv h.B = 0 :=
  let hf := back_scale_fixed (h.center hu) h.left
  ⟨back_fixed (h.center hu) h.left hf,back_fixed (h.center hu) h.right hf⟩

include h in
theorem normalized : h.A.coeff h.pair.A.natDegree = 1 :=
  back_unit _ _ h.pair.nonzeroA

theorem block_aux [Infinite E] (g : Reconstruction φ b ι u M d n r.x)
    (hr : r.Valid b.d) (hk : k = 1000000)
    (hf : ∀ i, nodeAt ι u i ≠ 0) (hn : 2*r.x+k ≤ n) (hs : M.Small w s) :
    ∃ v : F, v ≠ 0 ∧ ∀ (y : Fin k → Bool) (l : Fin k → ℕ),
      Fits φ w (k*(51000*s)) (v * ∏ i,(if y i then g.A else g.B).coeff (l i)) := by
  have hd := g.lower
  have hx := g.upper
  have hk' : 0 < k := by omega
  have hm : 2*g.size+k ≤ n := by omega
  let e : (Fin (2*g.size+k) ⊕ Fin k) ≃ Col (g.size+b.d+k) (g.size-b.d+k) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_sum,Fintype.card_sum]
                              simp only [Fintype.card_fin];omega)
  have hh := b.source_generic ι u hf (φ:=φ) (ρ:=baseMap φ) (G:=M.flow d)
    (fun _ => rfl) g.orbit.denom (by rw [Motion.flow];exact g.moving) (by omega : 0<n)
  let H := Classical.choice (g.pair.common hh.coeff hh.presents hh.liveL
    rfl (by omega) rfl hm hm hk' e)
  have hc := b.source_budget (G:=M.flow d) (n:=n) ι u hs.denom (fun _ _ => hs.flow d _)
  obtain ⟨v,hv,he⟩ := H.back hc hs.denom rfl (by omega) rfl hd hm u
    (inv_ne_zero (leadingCoeff_ne_zero.mpr g.pair.nonzeroA))
  refine ⟨v,hv,fun y l => ?_⟩
  obtain ⟨p,hp,he'⟩ := he y l
  exact ⟨p,hp.mono (hr.block hk hd hx _),he'⟩

end Reconstruction
end Aster71
end
end

end
end UnitArc010

section UnitSlateord7_4
-- SweepScalar
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical

local notation "Coord" => Fin 4
variable {E : Type} [Field E] {n p : ℕ}
  {P : Ideal (MvPolynomial Coord E)} {H F Q : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {B : Box Coord} {s v l r : ℕ} {c : ℚ} {J : Type}
  {T : Finset J} {u : J → Coord → E}
theorem Heavy.wide_scalar_tangent [CharP E p] [Infinite E]
    (h : Heavy B P T u s v l c r) (hs : Speeds B l s v) (hc : Controlled B D T u s v)
    (hp : 18300 < p) (hr : 49000 ≤ r)
    (hH : H ∈ P) (hH' : pderiv 3 H ∉ P) (hb : H.totalDegree ≤ 275)
    (hD : D H ∈ Ideal.span {H})
    (haux : ∀ Q ∈ P, Prime Q → Q ∣ H → pderiv 3 Q ∉ P →
      ∃ F, F ∉ Ideal.span {Q} ∧ F.totalDegree ≤ 7652 ∧ ∀ z ∈ T, eval (u z) F = 0) :
    Tangent D P := by
  have ht := (Tangent.principal hD).inside ((Ideal.span_singleton_le_iff_mem _).mpr hH)
    (Ideal.mem_span_singleton_self H) 18300
  obtain ⟨Q,hq,hq',hd,hq₁,hq₂⟩ := regular_factor h.prime hH hH' ht
  have h₀ : H ≠ 0 := by rintro rfl; exact hH' (by simp)
  have hb' := (totalDegree_le_of_dvd_of_isDomain hd h₀).trans hb
  by_cases he : affineDegree P ≤ 117
  · apply Tangent.low h.prime h.dim_eq hq' hq hq₁ hq₂ hp (by omega)
    intro F hf hf'
    have hl : F.totalDegree ≤ 117 := by exact_mod_cast hf'.trans he
    exact h.impose hs hc (fun z hz => by rw [←aeval_eq_eval]; exact h.sites z hz F hf) (by omega)
  obtain ⟨F,hf,hf',hfv⟩ := haux Q hq hq' hd hq₁
  have t := h.impose hs hc hfv (n:=18300) (by omega)
  apply Tangent.test h.prime h.dim_eq hq' hf hq₂ t hp
  have h₁ : (Q.totalDegree:ℚ) ≤ 275 := by exact_mod_cast hb'
  have h₂ : (F.totalDegree:ℚ) ≤ 7652 := by exact_mod_cast hf'
  have h₃ := mul_le_mul h₁ h₂ (by positivity) (by positivity)
  norm_num
  linarith only [h₃,he]

end Aster71
end

set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical

local notation "Coord" => Fin 4
variable {E : Type} [Field E] {d : Derivation ℤ E E}
  {n b s v l w p : ℕ} {Q : MvPolynomial Coord E} {x : Coord → E} {i : Coord}
  {f : Family} {ι : K →+* E} {u : E} {j : K → Coord → E}
  {T S : Finset K} {B : Box Coord} {r : Rate} {basis : f.Basis}
  {P : Ideal (MvPolynomial Coord E)}

variable {M : Motion E Coord} {R : MvPolynomial Coord E} {c : ℚ} {m : ℕ}

theorem Heavy.wide_implies_tangent [CharP E p] [Infinite E]
    (h : Heavy B P T j s v l c m) (hs : Speeds B l s v) (hp : 18300 < p)
    (hr : 49000 ≤ m)
    (hQ : Law Q 3 b w) (hb : 2*(b-1) ≤ s) (hw : 2*(w-3)+1 ≤ v)
    (hx : ∀ z ∈ T, Aligned d (j z) 3)
    (ha : ∀ z ∈ T, eval (j z) (pderiv 3 Q) ≠ 0)
    (hH : Q ∈ P) (hH' : pderiv 3 Q ∉ P) (bmax : b ≤ 275)
    (hR : R ∈ P) (hR' : Prime R) (hR'' : R.totalDegree ≤ 275)
    (haux : ∃ F, F ∉ Ideal.span {R} ∧ F.totalDegree ≤ 7652 ∧
      ∀ z ∈ T, eval (j z) F = 0) :
    Tangent ((scalarMotion d Q).differential d) P := by
  have hv (z : K) (hz : z ∈ T) : eval (j z) Q = 0 := by
    rw [←aeval_eq_eval];exact h.sites z hz Q hH
  refine h.wide_scalar_tangent hs (hQ.controlled hs hb hw hx hv ha) hp hr hH hH'
    (hQ.ordinary.trans bmax) (by rw [scalar_fixed]; exact Ideal.zero_mem _) ?_
  intro F _ hF _ _
  by_cases hd : F ∣ R
  · obtain ⟨L,hL,hL',hs⟩ := haux
    have hd' : R ∣ F := (hF.irreducible.associated_of_dvd hR'.irreducible hd).symm.dvd
    exact ⟨L,fun he => hL (Ideal.mem_span_singleton.mpr (hd'.trans
      (Ideal.mem_span_singleton.mp he))),hL',hs⟩
  exact ⟨R,fun he => hd (Ideal.mem_span_singleton.mp he),hR''.trans (by decide),
    fun z hz => by rw [←aeval_eq_eval];exact h.sites z hz R hR⟩

end Aster71
end
end UnitSlateord7_4
