import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Group.Pointwise.Set.Finite
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import ProximityPrize.SubmissionLower.FS16FastScalar08
set_option Elab.async false

/- RayReport -/
set_option linter.all false
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 13000
noncomputable section
namespace FS16Aster71.Biv
def evalMain (x m : ℕ) :=
  let q := Nat.div x 4
  match Nat.mod x 4 with
  | 0 => evalMain0 q m
  | 1 => evalMain1 q m
  | 2 => evalMain2 q m
  | 3 => evalMain3 q m
  | _ => quiet

theorem evalMain_eq (x m : ℕ) : evalMain x m = report 4 mainNet x m := by
  unfold evalMain report
  dsimp only
  rw [show Nat.mod x 4 = x % 4 from rfl]
  have h := Nat.mod_lt x (by decide : 0 < 4)
  generalize x%4 = i at *
  interval_cases i
  · exact evalMain0_eq _ _
  · exact evalMain1_eq _ _
  · exact evalMain2_eq _ _
  · exact evalMain3_eq _ _

def evalTail (x m : ℕ) :=
  let q := Nat.div x 6
  match Nat.mod x 6 with
  | 0 => evalTail0 q m
  | 1 => evalTail1 q m
  | 2 => evalTail2 q m
  | 3 => evalTail3 q m
  | 4 => evalTail4 q m
  | 5 => evalTail5 q m
  | _ => quiet

theorem evalTail_eq (x m : ℕ) : evalTail x m = report 6 tailNet x m := by
  unfold evalTail report
  dsimp only
  rw [show Nat.mod x 6 = x % 6 from rfl]
  have h := Nat.mod_lt x (by decide : 0 < 6)
  generalize x%6 = i at *
  interval_cases i
  · exact evalTail0_eq _ _
  · exact evalTail1_eq _ _
  · exact evalTail2_eq _ _
  · exact evalTail3_eq _ _
  · exact evalTail4_eq _ _
  · exact evalTail5_eq _ _

end FS16Aster71.Biv
end
end

/- Arc010 -/
set_option linter.all false
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.


set_option linter.all false
set_option Elab.async false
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
namespace FS16Aster71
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

end FS16Aster71
end
end

/- AsterBlock71 -/
section
/-! Independent extraction across all columns gives one multiplier for all degree-k products. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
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

end FS16Aster71
end
end

/- AsterTangent71 -/
section
/-! Effective tests for invariance of a surface on a regular branch. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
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

end FS16Aster71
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
namespace FS16Aster71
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
end FS16Aster71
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
namespace FS16Aster71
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
end FS16Aster71
end
end

/- AsterScalarTest71 -/
section
/-! Uniform invariance threshold for the scalar chart. For small ordinary
degree a projected equation is used. At larger degree the independent
short interpolation equation leaves at most 18700 relevant derivatives. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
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
    (hp : 18700 < p) (hr : 49584 ≤ r)
    (hH : H ∈ P) (hH' : pderiv 3 H ∉ P) (hb : H.totalDegree ≤ 251)
    (hD : D H ∈ Ideal.span {H})
    (haux : ∀ Q ∈ P, Prime Q → Q ∣ H → pderiv 3 Q ∉ P →
      ∃ F, F ∉ Ideal.span {Q} ∧ F.totalDegree ≤ 7652 ∧ ∀ z ∈ T, eval (u z) F = 0) :
    Tangent D P := by
  have ht := (Tangent.principal hD).inside ((Ideal.span_singleton_le_iff_mem _).mpr hH)
    (Ideal.mem_span_singleton_self H) 18700
  obtain ⟨Q,hq,hq',hd,hq₁,hq₂⟩ := regular_factor h.prime hH hH' ht
  have h₀ : H ≠ 0 := by rintro rfl; exact hH' (by simp)
  have hb' := (totalDegree_le_of_dvd_of_isDomain hd h₀).trans hb
  by_cases he : affineDegree P ≤ 107
  · apply Tangent.low h.prime h.dim_eq hq' hq hq₁ hq₂ hp (by omega)
    intro F hf hf'
    have hl : F.totalDegree ≤ 107 := by exact_mod_cast hf'.trans he
    exact h.impose hs hc (fun z hz => by rw [←aeval_eq_eval]; exact h.sites z hz F hf) (by omega)
  obtain ⟨F,hf,hf',hfv⟩ := haux Q hq hq' hd hq₁
  have t := h.impose hs hc hfv (n:=18700) (by omega)
  apply Tangent.test h.prime h.dim_eq hq' hf hq₂ t hp
  have h₁ : (Q.totalDegree:ℚ) ≤ 251 := by exact_mod_cast hb'
  have h₂ : (F.totalDegree:ℚ) ≤ 7652 := by exact_mod_cast hf'
  have h₃ := mul_le_mul h₁ h₂ (by positivity) (by positivity)
  norm_num
  linarith only [h₃,he]

end FS16Aster71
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
namespace FS16Aster71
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

end FS16Aster71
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
namespace FS16Aster71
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

end FS16Aster71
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
namespace FS16Aster71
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
    (h : Heavy B P T j s v l c m) (hs : Speeds B l s v) (hp : 18700 < p)
    (hr : 49584 ≤ m)
    (hQ : Law Q 3 b w) (hb : 2*(b-1) ≤ s) (hw : 2*(w-3)+1 ≤ v)
    (hx : ∀ z ∈ T, Aligned d (j z) 3)
    (ha : ∀ z ∈ T, eval (j z) (pderiv 3 Q) ≠ 0)
    (hH : Q ∈ P) (hH' : pderiv 3 Q ∉ P) (bmax : b ≤ 251)
    (hR : R ∈ P) (hR' : Prime R) (hR'' : R.totalDegree ≤ 251)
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

end FS16Aster71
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
namespace FS16Aster71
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
    (basis : f.Basis) {y δ : ℕ} (hδ : 18788=δ) (hy : δ ≤ y) (hn : 2*y ≤ n) :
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
  have hw : 18788 < r.x := by omega
  generalize hδ : (18788:ℕ) = δ at hw ht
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
  have hw : 18788 < r.x := by omega
  generalize hδ : (18788:ℕ) = δ at hw ht
  exact h.still hfee (t:=r.x-δ) (by omega)
    (by rw [mul_comm _ r.graph];omega)
    (hJ.check hm h₀ basis hδ hw.le hn)
    (fun z hz => Tangent.thickened (hm z hz).velocity _) (Motion.controlled hs hv hm).deriv

end FS16Aster71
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
namespace FS16Aster71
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
    (hr : r.Valid basis.d) (hn : 2*r.x ≤ n) (hp : 18700 < p)
    (hQ : Law Q 3 b w) (hb : 2*(b-1) ≤ s) (hw : 2*(w-3)+1 ≤ v)
    (ha : ∀ z ∈ T, eval (j z) (pderiv 3 Q) ≠ 0)
    (hH : Q ∈ P) (hH' : pderiv 3 Q ∉ P) (bmax : b ≤ 251)
    (hR : R ∈ P) (hR' : Prime R) (hR'' : R.totalDegree ≤ 251)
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

end FS16Aster71
end
end

/- AsterThreshold71 -/
section
/-! Numerical endpoint after discarding the zero separant. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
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
      7695000000/(l:ℚ)^2 := by
  rw [div_mul_div_comm,div_mul_div_comm,←add_div,pow_two]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hh := h.charges.2.2.1
  have hk := h.tight
  have ht : (r.c+1)*r.surface + (r.c+1)*1 ≤ 7695000000 := by omega
  exact_mod_cast ht

theorem Rate.Valid.scalar_direct {m : ℕ} (h : r.Valid m) :
    ((r.c+1:ℚ)/l)*(r.surface/l) ≤ 7695000000/(l:ℚ)^2 :=
  by
    have hk : 0 ≤ ((r.c+1:ℚ)/l)*(1/l) := by positivity
    exact (le_add_of_nonneg_right hk).trans h.scalar_end

end FS16Aster71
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
namespace FS16Aster71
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
    (hl : l ≤ r.c) (hp : 18700 < p)
    (hQ : Law Q 3 b w) (hb : 2*(b-1) ≤ s) (hw : 2*(w-3)+1 ≤ v)
    (hi : 3 ∈ Q.vars) (bmax : b ≤ 251) (hq : Prime Q)
    (haux : ∃ F, F ∉ Ideal.span {Q} ∧ F.totalDegree ≤ 7652 ∧ ∀ z ∈ T, eval (j z) F = 0)
    (hex : ∀ P, Q ∈ P → ∀ S ⊆ T, ∀ F, Derived d Q F →
      Invariant P S basis ι u d j n r B l s v F → False) :
    RateCap (B.chart E) (Ideal.span {Q}) T j (fun _ => 1) 2 (7695000000/(l:ℚ)^2) := by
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

end FS16Aster71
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
namespace FS16Aster71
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
end FS16Aster71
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
namespace FS16Aster71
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

end FS16Aster71
end
end

/- AsterPair71 -/
section
/-! The reconstructed pair over the differential field of a prime. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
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
end FS16Aster71
end
end

/- AsterRecon71 -/
section
/-! Applying the reconstructed pair to a moving scalar surface. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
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

end FS16Aster71
end
end

/- AsterBack71 -/
section
/-! Normalization at infinity and translation back to the independent physical variable. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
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
        (v * ∏ i,(if y i then FS16Aster71.back ρ u z A else FS16Aster71.back ρ u z B).coeff (l i)) := by
  let g := ((φ D)^baseWeight a b)⁻¹ * (φ D)^tailWeight (x+d) k * H.c
  have hg : g ≠ 0 := mul_ne_zero (mul_ne_zero (inv_ne_zero (pow_ne_zero _ H.unit))
      (pow_ne_zero _ H.unit)) H.ne
  refine ⟨g * (z^k)⁻¹,mul_ne_zero hg (inv_ne_zero (pow_ne_zero _ hz)),fun y l => ?_⟩
  refine Fits.prod_coeff H.coeff
    (fun i => if y i then FS16Aster71.back ρ u z A else FS16Aster71.back ρ u z B) _ ?_ l
  intro p hp
  have he (i : Fin k) :
      eval (ρ (p i)) (if y i then FS16Aster71.back ρ u z A else FS16Aster71.back ρ u z B) =
      z * eval (ρ (p i-u)) (if y i then A else B) := by
    cases hy : y i <;> exact back_eval _ _ _
  simp_rw [he]
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,mul_assoc g,
    inv_mul_cancel_left₀ (pow_ne_zero _ hz)]
  exact H.evals h hD ha hb hm hd hn (fun i => p i-u)
    (fun _ _ h => hp (sub_left_inj.mp h)) y

end FS16Aster71
end
end

/- AsterBlockBound71 -/
section
/-! Block degree bound with the same constants for scalar and graph motions. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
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
end FS16Aster71
end
end

end
end

/- Arc011 -/
set_option linter.all false
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.



set_option linter.all false
set_option Elab.async false
section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/- AsterOrigin71 -/
section
/-! Passing from the shifted primitive pair to normalized rational data. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open Polynomial Finset ProximityPrize.Benchmark Koala73.Geometry Koala73.Protocol
open scoped Classical

variable {E F : Type} [Field E] [Field F] {d : Derivation ℤ E E}
  {φ : MvPolynomial (Fin 4) E →+* F} {δ : Derivation ℤ F F} {M : Motion E (Fin 4)}
  {n a k x s : ℕ} {w : Fin 4 → ℕ} {r : Rate} {u : E} {ι : K →+* E}

variable {f : Family} {b : f.Basis}

variable {χ : K →+* F} {z v : F} {P Q A B : Polynomial F}

theorem shifted_value (ρ : E →+* F) (ι : K →+* E) (u : E) (P : Polynomial K) :
    eval 0 ((translate ι u P).map ρ) = eval (ρ u) (P.map (ρ.comp ι)) := by
  rw [translate,map_taylor,taylor_eval,zero_add,Polynomial.map_map]

theorem back_value (ρ : E →+* F) (u : E) (z : F) (P : Polynomial F) :
    eval (ρ u) (back ρ u z P) = z*eval 0 P := by
  rw [back_eval,sub_self,map_zero]

theorem back_coprime (h : IsCoprime P Q) (ρ : E →+* F) (u : E) (hz : z ≠ 0) :
    IsCoprime (back ρ u z P) (back ρ u z Q) := by
  obtain ⟨x,y,he⟩ := h.map (taylorAlgHom (-(ρ u))).toRingHom
  change x*taylor _ P + y*taylor _ Q = 1 at he
  refine ⟨C z⁻¹*x,C z⁻¹*y,?_⟩
  rw [back,back,mul_mul_mul_comm,mul_mul_mul_comm (C z⁻¹) y,
    ←map_mul,inv_mul_cancel₀ hz,map_one,one_mul,one_mul,he]

theorem back_ne (ρ : E →+* F) (u : E) (hz : z ≠ 0) (hp : P ≠ 0) :
    back ρ u z P ≠ 0 :=
  mul_ne_zero (C_ne_zero.mpr hz)
    ((map_ne_zero_iff (taylorAlgHom (-(ρ u))) (taylorEquiv (-(ρ u))).injective).mpr hp)

theorem mix_unit (b : f.Basis) (h : IsCoprime A B)
    (hf : ∀ i, χ (P1.node i) ≠ v)
    (hv : eval v (b.mixP χ A B) = z*eval v (b.mixQ χ A B)) :
    eval v (b.mixQ χ A B) ≠ 0 := by
  have hh : eval v (b.P.map χ) * eval v (b.S.map χ) -
      eval v (b.Q.map χ) * eval v (b.R.map χ) ≠ 0 := by
    rw [←eval_mul,←eval_mul,←eval_sub,←Polynomial.map_mul,←Polynomial.map_mul,
      ←Polynomial.map_sub,b.det,locator,Polynomial.map_prod,eval_prod]
    exact prod_ne_zero_iff.mpr fun i _ => by
      rw [Polynomial.map_sub,map_X,map_C,eval_sub,eval_X,eval_C]
      exact sub_ne_zero.mpr (hf i).symm
  intro hq
  rw [hq,mul_zero] at hv
  simp only [Duo.mixP,Duo.mixQ,eval_add,eval_mul] at hv hq
  have ha : eval v A = 0 := by
    apply mul_left_cancel₀ hh
    rw [mul_zero]
    linear_combination eval v (b.S.map χ) * hv - eval v (b.R.map χ) * hq
  have hb : eval v B = 0 := by
    apply mul_left_cancel₀ hh
    rw [mul_zero]
    linear_combination eval v (b.P.map χ) * hq - eval v (b.Q.map χ) * hv
  obtain ⟨x,y,he⟩ := h
  have he' := congrArg (eval v) he
  rw [eval_add,eval_mul,eval_mul,ha,hb,mul_zero,mul_zero,zero_add,eval_one] at he'
  exact zero_ne_one he'

end FS16Aster71
end
end

/- AsterOriginValue71 -/
section
/-! The normalized pair satisfies the value equation; its denominator is a unit at the center. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open Polynomial Finset ProximityPrize.Benchmark Koala73.Geometry Koala73.Protocol
open scoped Classical

variable {E F : Type} [Field E] [Field F] {d : Derivation ℤ E E}
  {φ : MvPolynomial (Fin 4) E →+* F} {δ : Derivation ℤ F F} {M : Motion E (Fin 4)}
  {n a k x s : ℕ} {w : Fin 4 → ℕ} {r : Rate} {u : E} {ι : K →+* E}

variable {f : Family} {b : f.Basis}

variable {χ : K →+* F} {z v : F} {P Q A B : Polynomial F}

namespace Reconstruction
variable (h : Reconstruction φ b ι u M d n x)

def num := b.mixP ((baseMap φ).comp ι) h.A h.B
def den := b.mixQ ((baseMap φ).comp ι) h.A h.B

theorem normalizer : h.pair.A.leadingCoeff⁻¹ ≠ 0 :=
  inv_ne_zero (leadingCoeff_ne_zero.mpr h.pair.nonzeroA)

theorem coprime : IsCoprime h.A h.B :=
  back_coprime h.pair.gcd _ _ h.normalizer

theorem neA : h.A ≠ 0 := back_ne _ _ h.normalizer h.pair.nonzeroA

theorem neB : h.B ≠ 0 := back_ne _ _ h.normalizer h.pair.nonzeroB

theorem value (hf : ∀ i, nodeAt ι u i ≠ 0) (hn : 0 < n) :
    eval (baseMap φ u) h.num = φ (MvPolynomial.X M.value)*eval (baseMap φ u) h.den := by
  have hh := b.source_generic ι u hf (φ:=φ)
    (ρ:=baseMap φ) (G:=M.flow d) (fun _ => rfl) h.orbit.denom
    (by rw [Motion.flow];exact h.moving) hn
  obtain ⟨G,hG⟩ := h.pair.contact
  have hc := congrArg (eval (0:F)) hG
  unfold row at hc
  rw [eval_add,eval_mul,eval_mul,eval_mul,eval_pow,eval_X,zero_pow hn.ne',zero_mul,
    hh.left,hh.right] at hc
  change (eval 0 ((translate ι u b.P).map (baseMap φ)) -
    φ (MvPolynomial.X M.value)*eval 0 ((translate ι u b.Q).map (baseMap φ))) * eval 0 h.pair.A +
    (eval 0 ((translate ι u b.R).map (baseMap φ)) -
    φ (MvPolynomial.X M.value)*eval 0 ((translate ι u b.S).map (baseMap φ))) * eval 0 h.pair.B = 0 at hc
  simp only [shifted_value] at hc
  simp only [num,den,Duo.mixP,Duo.mixQ,eval_add,eval_mul,A,B,back_value]
  linear_combination h.pair.A.leadingCoeff⁻¹ * hc

theorem unit (hf : ∀ i, nodeAt ι u i ≠ 0) (hn : 0 < n) :
    eval (baseMap φ u) h.den ≠ 0 := by
  apply mix_unit _ h.coprime _ (h.value hf hn)
  intro i he
  apply hf i
  exact sub_eq_zero.mpr ((baseMap φ).injective he)

theorem constMap (hc : ∀ a,d (ι a) = 0) :
    ∀ a,h.deriv (((baseMap φ).comp ι) a) = 0 := by
  intro a
  have he : h.deriv (baseMap φ (ι a)) = baseMap φ (d (ι a)) := h.orbit.base _
  rw [RingHom.comp_apply,he,hc,map_zero]

theorem constants (hc : ∀ a,d (ι a) = 0) (hu : d u = 1) :
    coeffDer h.deriv h.num = 0 ∧ coeffDer h.deriv h.den = 0 := by
  obtain ⟨ha,hb⟩ := h.fixed hu
  constructor <;> simp only [num,den,Duo.mixP,Duo.mixQ,map_add,Derivation.leibniz,ha,hb,
    coeffDer_map _ (h.constMap hc),smul_zero,zero_add]

end Reconstruction
end FS16Aster71
end
end

/- AsterPhysical71 -/
section
/-! Bounds on the normalized physical polynomials, before clearing the jet denominators. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open Polynomial Finset ProximityPrize.Benchmark Koala73.Geometry Koala73.Protocol
open scoped Classical

variable {E F : Type} [Field E] [Field F] {d : Derivation ℤ E E}
  {φ : MvPolynomial (Fin 4) E →+* F} {δ : Derivation ℤ F F} {M : Motion E (Fin 4)}
  {n a k x s : ℕ} {w : Fin 4 → ℕ} {r : Rate} {u : E} {ι : K →+* E}

variable {f : Family} {b : f.Basis}

variable {χ : K →+* F} {z v : F} {P Q A B : Polynomial F}

structure Physical (δ : Derivation ℤ F F) (v z : F) (P Q : Polynomial F) : Prop where
  deriv : δ v = 1
  left : coeffDer δ P = 0
  right : coeffDer δ Q = 0
  live : eval v Q ≠ 0
  value : eval v P = z * eval v Q
  num : P.natDegree ≤ 234368
  den : Q.natDegree ≤ 102332

namespace Reconstruction
variable (h : Reconstruction φ b ι u M d n x)

theorem pair_deg :
    h.A.natDegree = h.pair.A.natDegree ∧ h.B.natDegree = h.pair.B.natDegree :=
  ⟨back_degree _ _ h.normalizer _,back_degree _ _ h.normalizer _⟩

theorem fit (hx : x ≤ 37236) : Fit 132062 234368 h.num h.den := by
  let g := b.lift ((baseMap φ).comp ι)
  apply g.fitL.combine g.fitR h.A h.B
  · change b.a + h.A.natDegree ≤ _
    rw [h.pair_deg.1]
    have := b.leftSize
    have := h.pair.capA
    have := h.upper
    omega
  · change b.b + h.B.natDegree ≤ _
    rw [h.pair_deg.2]
    have := b.rightSize
    have := h.pair.capB
    have := h.upper
    omega

theorem physical (hc : ∀ a,d (ι a) = 0) (hu : d u = 1)
    (hf : ∀ i, nodeAt ι u i ≠ 0) (hn : 0 < n) (hx : x ≤ 37236) :
    Physical h.deriv (baseMap φ u) (φ (MvPolynomial.X M.value)) h.num h.den := by
  obtain ⟨ha,hb⟩ := h.constants hc hu
  have hq := h.unit hf hn
  have hz : h.den ≠ 0 := fun he => hq (by rw [he,eval_zero])
  have hh := (h.fit hx).den.resolve_left hz
  exact ⟨h.center hu,ha,hb,hq,h.value hf hn,(h.fit hx).num,by omega⟩

end Reconstruction
end FS16Aster71
end
end

/- AsterRawJet71 -/
section
/-! Denominator powers for the ordinary derivatives of the rational trajectory. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open Polynomial Finset ProximityPrize.Benchmark Koala73.Geometry Koala73.Protocol
open scoped Classical

variable {E F : Type} [Field E] [Field F] {d : Derivation ℤ E E}
  {φ : MvPolynomial (Fin 4) E →+* F} {δ : Derivation ℤ F F} {M : Motion E (Fin 4)}
  {n a k x s : ℕ} {w : Fin 4 → ℕ} {r : Rate} {u : E} {ι : K →+* E}

variable {f : Family} {b : f.Basis}

variable {χ : K →+* F} {z v : F} {P Q A B : Polynomial F}

variable {i j : ℕ}

def rawJet (P Q : Polynomial F) : ℕ → Polynomial F
  | 0 => P
  | i+1 => Q * derivative (rawJet P Q i) - C (i+1:F) * derivative Q * rawJet P Q i

theorem const_derivative (h : coeffDer δ P = 0) :
    coeffDer δ (derivative P) = 0 := by
  ext i
  have h' : δ (P.coeff (i+1)) = 0 := by rw [←coeffDer_coeff,h,coeff_zero]
  rw [coeffDer_coeff,coeff_derivative,Derivation.leibniz,h']
  simp

theorem const_eval (hv : δ v = 1) (h : coeffDer δ P = 0) :
    δ (eval v P) = eval v (derivative P) := by
  have hh := congrArg (fun q : Polynomial F => q.coeff 0) (translate_sweep hv P)
  rw [sweep_coeff,taylor_coeff_zero,Nat.cast_zero,zero_add,one_mul,
    taylor_coeff_one,h] at hh
  simpa using sub_eq_zero.mp (show δ (eval v P) - eval v (derivative P) = 0 by simpa using hh)

theorem rawJet_fixed (hP : coeffDer δ P = 0) (hQ : coeffDer δ Q = 0) (i : ℕ) :
    coeffDer δ (rawJet P Q i) = 0 := by
  induction i with
  | zero => exact hP
  | succ i ih =>
    rw [rawJet,map_sub,Derivation.leibniz,Derivation.leibniz,Derivation.leibniz,
      hQ,const_derivative ih,ih,const_derivative hQ,coeffDer_C]
    simp

theorem rawJet_degree (hp : P.natDegree ≤ 234368) (hq : Q.natDegree ≤ 102332)
    (i : ℕ) : (rawJet P Q i).natDegree ≤ 132080 + (i+1)*102332 := by
  induction i with
  | zero => exact hp.trans (by decide)
  | succ i ih =>
    rw [rawJet,Nat.succ_mul]
    apply (natDegree_sub_le ..).trans
    have hd := natDegree_derivative_le (rawJet P Q i)
    have he := natDegree_derivative_le Q
    apply max_le
    · exact (natDegree_mul_le ..).trans (by omega)
    · exact (natDegree_mul_le ..).trans ((Nat.add_le_add_right (natDegree_C_mul_le ..) _).trans
        (by omega))

theorem rawJet_value (h : Physical δ v z P Q) (i : ℕ) :
    eval v (rawJet P Q i) = (δ^[i] z) * (eval v Q)^(i+1) := by
  induction i with
  | zero => rw [rawJet,pow_one,Function.iterate_zero_apply,h.value]
  | succ i ih =>
    have he := congrArg δ ih
    rw [const_eval h.deriv (rawJet_fixed h.left h.right i),Derivation.leibniz,
      Derivation.leibniz_pow,const_eval h.deriv h.right,smul_eq_mul,nsmul_eq_mul,
      smul_eq_mul,smul_eq_mul,Nat.succ_sub_one] at he
    rw [rawJet,eval_sub,eval_mul,eval_mul,eval_mul,eval_C,he,ih,Function.iterate_succ_apply']
    push_cast
    ring

end FS16Aster71
end
end

/- AsterFreshJet71 -/
section
/-! Rational jets at the independent center. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open Polynomial Finset
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ} {x y : F}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F} {a b : H}
  {σ : Type} {φ : MvPolynomial σ E →+* F} {ψ : MvPolynomial σ E →+* H}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

def newJet (H : Type) [Field H] [Algebra (Polynomial F) H]
    (P Q : Polynomial F) (i : ℕ) :=
  algebraMap (Polynomial F) H (rawJet P Q i) / algebraMap (Polynomial F) H Q ^ (i+1)

theorem rawJet_map (ρ : F →+* H) (P Q : Polynomial F) (i : ℕ) :
    (rawJet P Q i).map ρ = rawJet (P.map ρ) (Q.map ρ) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [rawJet,rawJet,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_mul,
      Polynomial.map_mul,map_C,map_add,map_one,map_natCast,←derivative_map,←derivative_map,ih]

theorem fresh_eval (P : Polynomial F) :
    eval (κ Polynomial.X) (P.map (lifted H)) = κ P := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.map_add,eval_add,hp,hq,map_add]
  | monomial n a =>
    rw [←C_mul_X_pow_eq_monomial,Polynomial.map_mul,map_C,Polynomial.map_pow,
      map_X,eval_mul,eval_C,eval_X_pow,map_mul,map_pow]
    rfl

theorem Physical.new_live (h : Physical δ₀ v x P Q) : κ Q ≠ 0 :=
  (map_ne_zero_iff κ (IsFractionRing.injective ..)).mpr fun he =>
    h.live (by rw [he,eval_zero])

theorem Physical.fresh_trajectory (h : Physical δ₀ v x P Q) (hd : NaturalDeriv F δ) :
    Physical δ (κ Polynomial.X) (κ P / κ Q) (P.map (lifted H)) (Q.map (lifted H)) := by
  refine ⟨hd.var,coeffDer_map _ hd.constant _,coeffDer_map _ hd.constant _,
    ?_,?_,(natDegree_map_le ..).trans h.num,(natDegree_map_le ..).trans h.den⟩
  · rw [fresh_eval]
    exact h.new_live
  · rw [fresh_eval,fresh_eval,div_mul_cancel₀ _ h.new_live]

theorem Physical.new_value (h : Physical δ₀ v x P Q) (hd : NaturalDeriv F δ) (i : ℕ) :
    newJet H P Q i = δ^[i] (κ P / κ Q) := by
  have hh := rawJet_value (h.fresh_trajectory hd) i
  rw [←rawJet_map,fresh_eval,fresh_eval] at hh
  exact (div_eq_iff (pow_ne_zero _ h.new_live)).mpr hh

theorem Physical.same_jet (h : Physical δ₀ v x P Q) (i : ℕ) :
    Same v (δ₀^[i] x) (newJet H P Q i) := by
  refine ⟨rawJet P Q i,Q^(i+1),?_,?_,?_⟩
  · rw [eval_pow]
    exact pow_ne_zero _ h.live
  · rw [eval_pow]
    exact rawJet_value h i
  · rw [newJet,map_pow,div_mul_cancel₀ _ (pow_ne_zero _ h.new_live)]

end FS16Aster71
end
end

/- AsterClearing71 -/
section
/-! Clearing powers of the rational denominator tracks physical height independently of jet index. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open Polynomial Finset
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ} {x y : F}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F} {a b : H}
  {σ : Type} {φ : MvPolynomial σ E →+* F} {ψ : MvPolynomial σ E →+* H}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

variable {l t : ℕ}

def Cleared (δ₀ : Derivation ℤ F F) (v : F) (Q : Polynomial F) (n g : ℕ)
    (x : F) (a : H) :=
  ∃ R : Polynomial F, coeffDer δ₀ R = 0 ∧ R.natDegree ≤ g+n*102332 ∧
    eval v R = x*(eval v Q)^n ∧ κ R = a*(κ Q)^n

namespace Cleared

theorem mono (h : Cleared δ₀ v Q n i x a) (hi : i ≤ j) :
    Cleared δ₀ v Q n j x a := by
  obtain ⟨R,hR,hg,hx,ha⟩ := h
  exact ⟨R,hR,by omega,hx,ha⟩

theorem one : Cleared δ₀ v Q 0 0 1 (1:H) := ⟨1,by simp,by simp,by simp,by simp⟩

theorem zero : Cleared δ₀ v Q n i 0 (0:H) := ⟨0,by simp,by simp,by simp,by simp⟩

theorem mul (h : Cleared δ₀ v Q n i x a) (g : Cleared δ₀ v Q m j y b) :
    Cleared δ₀ v Q (n+m) (i+j) (x*y) (a*b) := by
  obtain ⟨R,hR,hg,hx,ha⟩ := h
  obtain ⟨S,hS,hs,hy,hb⟩ := g
  refine ⟨R*S,by rw [Derivation.leibniz,hR,hS,smul_zero,smul_zero,zero_add],
    (natDegree_mul_le ..).trans (by rw [add_mul];omega),?_,?_⟩
  · rw [eval_mul,hx,hy,pow_add,mul_mul_mul_comm]
  · rw [map_mul,ha,hb,pow_add,mul_mul_mul_comm]

theorem add (h : Cleared δ₀ v Q n i x a) (g : Cleared δ₀ v Q n i y b) :
    Cleared δ₀ v Q n i (x+y) (a+b) := by
  obtain ⟨R,hR,hg,hx,ha⟩ := h
  obtain ⟨S,hS,hs,hy,hb⟩ := g
  refine ⟨R+S,by rw [map_add,hR,hS,zero_add],natDegree_add_le_of_degree_le hg hs,?_,?_⟩
  · rw [eval_add,hx,hy,add_mul]
  · rw [map_add,ha,hb,add_mul]

theorem pad (h : Cleared δ₀ v Q n i x a) (hn : n ≤ m)
    (hQ : coeffDer δ₀ Q = 0) (hd : Q.natDegree ≤ 102332) :
    Cleared δ₀ v Q m i x a := by
  have hu : Cleared δ₀ v Q 1 0 1 (1:H) := ⟨Q,hQ,by omega,by simp,by simp⟩
  induction hn with
  | refl => exact h
  | step _ ih => simpa using ih.mul hu

theorem pow (h : Cleared δ₀ v Q n i x a) (l : ℕ) :
    Cleared δ₀ v Q (l*n) (l*i) (x^l) (a^l) := by
  induction l with
  | zero => rw [zero_mul,zero_mul,pow_zero,pow_zero];exact one
  | succ l ih => rw [Nat.succ_mul,Nat.succ_mul,pow_succ,pow_succ];exact ih.mul h

theorem prod {s : Finset σ} {X₀ : σ → F} {X₁ : σ → H} {r g : σ → ℕ}
    (h : ∀ i ∈ s,Cleared δ₀ v Q (r i) (g i) (X₀ i) (X₁ i)) :
    Cleared δ₀ v Q (∑ i ∈ s,r i) (∑ i ∈ s,g i) (∏ i ∈ s,X₀ i) (∏ i ∈ s,X₁ i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (one (δ₀:=δ₀) (v:=v) (Q:=Q) (H:=H))
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi,prod_insert hi,prod_insert hi]
    exact (h _ (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

theorem sum {s : Finset σ} {X₀ : σ → F} {X₁ : σ → H}
    (h : ∀ i ∈ s,Cleared δ₀ v Q n j (X₀ i) (X₁ i)) :
    Cleared δ₀ v Q n j (∑ i ∈ s,X₀ i) (∑ i ∈ s,X₁ i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty];exact zero
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h _ (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

end Cleared
end FS16Aster71
end
end

/- AsterClearTerms71 -/
section
/-! Clearing a whole physical law term by term. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open Polynomial Finset Koala73.Geometry
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ} {x y : F}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F} {a b : H}
  {σ : Type} {φ : MvPolynomial σ E →+* F} {ψ : MvPolynomial σ E →+* H}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

variable {r : σ → ℕ} {N g : ℕ}

theorem Physical.jet_cleared (h : Physical δ₀ v x P Q) (i : ℕ) :
    Cleared δ₀ v Q (i+1) 132080 (δ₀^[i] x) (newJet H P Q i) :=
  ⟨rawJet P Q i,rawJet_fixed h.left h.right _,rawJet_degree h.num h.den _,
    rawJet_value h _,(div_mul_cancel₀ _ (pow_ne_zero _ h.new_live)).symm⟩

theorem Cleared.continue_value (h : Cleared δ₀ v Q N g x a)
    (hv : δ₀ v = 1) (hq : Q ≠ 0) (hn : ∀ i < g+N*102332,(i+1:F) ≠ 0)
    (hx : x = 0) : a = 0 := by
  obtain ⟨R,hR,hd,he,ha⟩ := h
  rw [hx,zero_mul] at he
  rw [const_zero hv hR (fun i hi => hn i (hi.trans_le hd)) he,map_zero] at ha
  exact (mul_eq_zero.mp ha.symm).resolve_right
    (pow_ne_zero _ ((map_ne_zero_iff κ (IsFractionRing.injective ..)).mpr hq))

theorem clear_product [Fintype σ]
    (hc : ∀ j,Cleared δ₀ v Q (r j+1) 132080
      (φ (MvPolynomial.X j)) (ψ (MvPolynomial.X j))) (a : σ →₀ ℕ) :
    Cleared δ₀ v Q (a.degree+Finsupp.weight r a) (132080*a.degree)
      (φ (∏ j,MvPolynomial.X j ^ a j)) (ψ (∏ j,MvPolynomial.X j ^ a j)) := by
  rw [map_prod,map_prod]
  simp_rw [map_pow]
  have h := Cleared.prod (s:=univ) (fun j _ => (hc j).pow (a j))
  have he : a.degree = ∑ j,a j := by
    rw [Finsupp.degree_eq_weight_one,Finsupp.weight_eq_sum]
    simp
  rw [Finsupp.weight_eq_sum,he]
  simp only [mul_add,mul_one,sum_add_distrib,←sum_mul] at h
  rw [add_comm,mul_comm 132080]
  exact h

def Height (t g : ℕ) (R : MvPolynomial σ (Polynomial k)) :=
  ∀ a ∈ R.support, (R.coeff a).natDegree+t*a.degree ≤ g

def Sheet (r : σ → ℕ) (N g : ℕ) (R : MvPolynomial σ (Polynomial k)) :=
  Height 132080 g R ∧ ∀ a ∈ R.support, a.degree+Finsupp.weight r a ≤ N

theorem clear_terms [Fintype σ] {R : MvPolynomial σ (Polynomial k)}
    (hc : ∀ p : Polynomial k,Cleared δ₀ v Q 0 p.natDegree
      (φ (MvPolynomial.C (ν p))) (ψ (MvPolynomial.C (ν p))))
    (hv : ∀ j,Cleared δ₀ v Q (r j+1) 132080
      (φ (MvPolynomial.X j)) (ψ (MvPolynomial.X j)))
    (hQ : coeffDer δ₀ Q = 0) (hd : Q.natDegree ≤ 102332)
    (h : Sheet r N g R) :
    Cleared δ₀ v Q N g (φ (MvPolynomial.map ν R)) (ψ (MvPolynomial.map ν R)) := by
  rw [MvPolynomial.as_sum R,map_sum,map_sum,map_sum]
  refine Cleared.sum fun a ha => ?_
  rw [MvPolynomial.map_monomial,MvPolynomial.monomial_eq,Finsupp.prod_fintype _ _ (by simp),
    map_mul,map_mul]
  have he := (hc (R.coeff a)).mul (clear_product hv a)
  rw [zero_add] at he
  exact (he.mono (h.1 a ha)).pad (h.2 a ha) hQ hd

end FS16Aster71
end
end

/- AsterNewPoint71 -/
section
/-! A fresh rational point specializes to the original jet, and every short
physical equation at the original jet holds at the fresh point. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ} {x y : F}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s : ℕ}

def newPoint (E H : Type) [Field E] [Field H] [Algebra (Polynomial F) H] [Algebra E H]
    (P Q : Polynomial F) : MvPolynomial Coord E →ₐ[E] H :=
  MvPolynomial.aeval (fun i : Coord => newJet H P Q i)

structure OldPoint (k : Type) [Field k] [Algebra k F] [Algebra (Polynomial k) E]
    (φ : MvPolynomial Coord E →+* F) (δ₀ : Derivation ℤ F F) (P Q : Polynomial F) : Prop where
  old : Physical δ₀ (baseMap φ (algebraMap (Polynomial k) E Polynomial.X))
    (φ (MvPolynomial.X 0)) P Q
  scale : ∀ a : k, baseMap φ (lifted E a) = algebraMap k F a
  fixed : ∀ a : k, δ₀ (algebraMap k F a) = 0
  jets : ∀ i : Coord, φ (MvPolynomial.X i) = δ₀^[i.val] (φ (MvPolynomial.X 0))

variable [Algebra E H] [Algebra k F]
variable (h : OldPoint k φ δ₀ P Q) (hf : Fresh k F E H)

theorem newPoint_var (P Q : Polynomial F) (i : Coord) :
    newPoint E H P Q (MvPolynomial.X i) = newJet H P Q i := by
  rw [newPoint,MvPolynomial.aeval_X]

include h hf in
theorem OldPoint.specialize :
    RingHom.ker (newPoint E H P Q).toRingHom ≤ RingHom.ker φ := by
  refine same_prime (v:=baseMap φ (ν Polynomial.X)) (fun a => ?_) (fun i => ?_)
  · change Same _ _ (newPoint E H P Q (MvPolynomial.C a))
    rw [show newPoint E H P Q (MvPolynomial.C a) = algebraMap E H a from
      (newPoint E H P Q).commutes _]
    exact hf.same (baseMap φ) h.scale a
  · change Same _ _ (newPoint E H P Q (MvPolynomial.X i))
    rw [h.jets i,newPoint_var]
    exact h.old.same_jet i

include h hf in
theorem OldPoint.lift (R : MvPolynomial Coord (Polynomial k))
    (hR : Sheet Fin.val N g R) (hs : φ (MvPolynomial.map ν R) = 0)
    (hn : ∀ i < g+N*102332,(i+1:F) ≠ 0) :
    newPoint E H P Q (MvPolynomial.map ν R) = 0 := by
  have hq : Q ≠ 0 := fun hh => h.old.live (by rw [hh,eval_zero])
  refine Cleared.continue_value (clear_terms (φ:=φ)
    (ψ:=(newPoint E H P Q).toRingHom) ?_ ?_ h.old.right h.old.den hR)
    h.old.deriv hq hn hs
  · intro p
    refine ⟨p.map (algebraMap k F),coeffDer_map _ h.fixed _,?_,?_,?_⟩
    · exact (natDegree_map_le ..).trans (by omega)
    · rw [pow_zero,mul_one,same_map (baseMap φ) h.scale]
      rfl
    · rw [pow_zero,mul_one,←hf]
      exact ((newPoint E H P Q).commutes _).symm
  · intro j
    change Cleared _ _ _ _ _ _ (newPoint E H P Q (MvPolynomial.X j))
    rw [h.jets j,newPoint_var]
    exact h.old.jet_cleared _

end FS16Aster71
end
end

/- AsterJetOrbit71 -/
section
/-! On a regular hypersurface the lower three velocity equations determine
the remaining differential equation. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ} {x y : F}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s : ℕ}

variable {R : MvPolynomial Coord E}

theorem scalar_next (d : Derivation ℤ E E) (R : MvPolynomial Coord E)
    (i : Coord) (hi : i < 3) :
    (scalarMotion d R).v i = (scalarMotion d R).D * MvPolynomial.X ⟨i.val+1,by omega⟩ := by
  simp only [scalarMotion,Implicit.motion,Implicit.W,ite_eq_right hi.ne,sub_zero,after,
    dite_eq_left hi,mul_assoc]

theorem Orbit.lower (h : Orbit φ (scalarMotion d R) d δ₀) :
    ∀ i : Coord,φ (MvPolynomial.X i) = δ₀^[i.val] (φ (MvPolynomial.X 0)) := by
  have he (i : Coord) (hi : i < 3) :
      φ (MvPolynomial.X ⟨i.val+1,by omega⟩) = δ₀ (φ (MvPolynomial.X i)) := by
    have hh := h.coeff (MvPolynomial.X i)
    rw [Motion.differential,dr_X,scalar_next _ _ i hi,map_mul] at hh
    exact mul_left_cancel₀ h.denom hh
  intro i
  fin_cases i
  · rfl
  · exact he 0 (by decide)
  · exact (he 1 (by decide)).trans (congrArg δ₀ (he 0 (by decide)))
  · exact (he 2 (by decide)).trans (congrArg δ₀
      ((he 1 (by decide)).trans (congrArg δ₀ (he 0 (by decide)))))

theorem last_velocity (hd : ∀ c,δ (ψ (C c)) = ψ (C (d c)))
    (hv : ∀ i : Coord, i < 3 → ψ (M.v i) = ψ M.D * δ (ψ (MvPolynomial.X i)))
    (R : MvPolynomial Coord E) :
    ψ (M.differential d R) - ψ M.D*δ (ψ R) =
      (ψ (M.v 3) - ψ M.D*δ (ψ (MvPolynomial.X 3)))*ψ (pderiv 3 R) := by
  induction R using MvPolynomial.induction_on with
  | C c => rw [Motion.differential,dr_C,map_mul,hd,pderiv_C,map_zero,mul_zero,sub_self]
  | add p q hp hq =>
    simp only [map_add]
    linear_combination hp + hq
  | mul_X p i hp =>
    have hi : ψ (M.differential d (MvPolynomial.X i)) - ψ M.D*δ (ψ (MvPolynomial.X i)) =
        (ψ (M.v 3) - ψ M.D*δ (ψ (MvPolynomial.X 3)))*ψ (pderiv 3 (MvPolynomial.X i)) := by
      rw [Motion.differential,dr_X]
      by_cases he : i=3
      · subst i; rw [pderiv_X_self,map_one,mul_one]
      rw [pderiv_X_of_ne he,map_zero,mul_zero,hv i (by omega),sub_self]
    simp only [Derivation.leibniz,smul_eq_mul,map_add,map_mul]
    linear_combination ψ p * hi + ψ (MvPolynomial.X i) * hp

theorem orbit_last (hd : ∀ c,δ (ψ (C c)) = ψ (C (d c)))
    (hv : ∀ i : Coord, i < 3 → ψ (M.v i) = ψ M.D * δ (ψ (MvPolynomial.X i)))
    (hq : ψ R = 0) (hp : ψ (pderiv 3 R) ≠ 0) (hM : M.differential d R = 0)
    (hD : ψ M.D ≠ 0) (hr : M.differential d M.D = M.D*M.R) : Orbit ψ M d δ := by
  have hh := last_velocity hd hv R
  rw [hq,hM,map_zero,map_zero,mul_zero,sub_zero] at hh
  have he := (mul_eq_zero.mp hh.symm).resolve_right hp
  have h (p : MvPolynomial Coord E) := last_velocity hd hv p
  have ha (p : MvPolynomial Coord E) : ψ (M.differential d p) = ψ M.D * δ (ψ p) := by
    apply sub_eq_zero.mp
    rw [h,he,zero_mul]
  refine ⟨ha,hD,mul_left_cancel₀ hD ?_⟩
  rw [←ha,hr,map_mul]

end FS16Aster71
end
end

/- AsterNewOrbit71 -/
section
/-! Scalar jet motions on independent centers. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ} {x y : F}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s : ℕ}

variable {R : MvPolynomial Coord E}

variable [Algebra k F] [Algebra E H]

theorem OldPoint.orbit (h : OldPoint k φ δ₀ P Q)
    (hf : Fresh k F E H) (he : NaturalDeriv k d) (hd : NaturalDeriv F δ)
    (hR : newPoint E H P Q R = 0) (hs : φ (pderiv 3 R) ≠ 0) :
    Orbit (newPoint E H P Q).toRingHom (scalarMotion d R) d δ := by
  let g := newPoint E H P Q
  have hp : g (pderiv 3 R) ≠ 0 := fun h' => hs (h.specialize hf h')
  have hD : g (scalarMotion d R).D ≠ 0 := by
    change g (pderiv 3 R*pderiv 3 R) ≠ 0
    rw [map_mul]
    exact mul_ne_zero hp hp
  refine orbit_last ?_ ?_ hR hp (scalar_fixed ..) hD (scalar_rate ..)
  · intro c
    change δ (g (C c)) = g (C (d c))
    have hc (a : E) : g (C a) = algebraMap E H a := g.commutes a
    rw [hc,hc,hf.deriv he hd]
  · intro i hi
    change g ((scalarMotion d R).v i) = g (scalarMotion d R).D*δ (g (MvPolynomial.X i))
    rw [scalar_next _ _ i hi,map_mul]
    congr 1
    unfold g
    rw [newPoint_var,newPoint_var,h.old.new_value hd,h.old.new_value hd]
    exact Function.iterate_succ_apply' _ _ _

theorem Reconstruction.old (h : Reconstruction φ b ι (ν Polynomial.X)
    (scalarMotion d R) d n s) (he : NaturalDeriv k d)
    (hc : ∀ c : k,baseMap φ (lifted E c) = algebraMap k F c)
    (hc' : ∀ a,d (ι a) = 0) (hf : ∀ i,nodeAt ι (ν Polynomial.X) i ≠ 0)
    (hn : 0 < n) (hs : s ≤ 37236) :
    OldPoint k φ h.deriv h.num h.den := by
  refine ⟨h.physical hc' he.var hf hn hs,hc,?_,h.orbit.lower⟩
  intro c
  have hd : h.deriv (baseMap φ (lifted E c)) =
      baseMap φ (d (lifted E c)) := h.orbit.base _
  rw [←hc,hd,he.constant,map_zero]

end FS16Aster71
end
end

/- AsterStaticPair71 -/
section
/-! A normalized polynomial pair at an arbitrary independent center. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

structure FixedPair (δ : Derivation ℤ H H) (b : f.Basis) (A B : Polynomial H) (y : ℕ) : Prop where
  neA : A ≠ 0
  neB : B ≠ 0
  coprime : IsCoprime A B
  capA : A.natDegree ≤ y+b.d
  capB : B.natDegree+b.d ≤ y
  full : A.natDegree = y+b.d ∨ B.natDegree+b.d = y
  left : coeffDer δ A = 0
  right : coeffDer δ B = 0

theorem Reconstruction.mapped_pair (h : Reconstruction φ b ι u M d n s)
    (hd : NaturalDeriv F δ) :
    FixedPair δ b (h.A.map (lifted H)) (h.B.map (lifted H)) h.size := by
  let ρ : Polynomial F →+* Polynomial H := mapRingHom (lifted H)
  have ha : (h.A.map (lifted H)).natDegree = h.pair.A.natDegree :=
    (natDegree_map_eq_of_injective (lifted H (F:=F)).injective h.A).trans h.pair_deg.1
  have hb : (h.B.map (lifted H)).natDegree = h.pair.B.natDegree :=
    (natDegree_map_eq_of_injective (lifted H (F:=F)).injective h.B).trans h.pair_deg.2
  exact ⟨(Polynomial.map_ne_zero h.neA), (Polynomial.map_ne_zero h.neB),
    h.coprime.map ρ,ha.trans_le h.pair.capA,by rw [hb];exact h.pair.capB,
    by rw [ha,hb];exact h.pair.full,
    coeffDer_map _ hd.constant _,coeffDer_map _ hd.constant _⟩

theorem FixedPair.candidate (h : FixedPair δ b A B y)
    (r : Orbit ψ M d δ)
    (hc : ∀ a, d (ι a) = 0) (hu : d u = 1)
    (hchar : ∀ i, i+1 < n → (i+1:E) ≠ 0)
    (hf : ∀ i,nodeAt ι u i ≠ 0)
    (hm : ∀ a, ψ (MvPolynomial.X M.value) ≠ baseMap ψ a)
    (hn : 0 < n)
    (he : eval (baseMap ψ u) (b.mixP ((baseMap ψ).comp ι) A B) =
      ψ (MvPolynomial.X M.value)*eval (baseMap ψ u) (b.mixQ ((baseMap ψ).comp ι) A B)) :
    ∃ p : ProjectivePair ψ b ι u (unwind ψ M.D (M.flow d) n) y n,
      p.A = taylor (baseMap ψ u) A ∧ p.B = taylor (baseMap ψ u) B := by
  let T := taylorAlgHom (baseMap ψ u)
  have hd : δ (baseMap ψ u) = 1 := by
    have h' : δ (baseMap ψ u) = baseMap ψ (d u) := r.base _
    rw [h',hu,map_one]
  have hi : Function.Injective T := (taylorEquiv _).injective
  have hT (P : Polynomial H) : (T P).natDegree = P.natDegree := natDegree_taylor ..
  refine ⟨⟨T A,T B,(map_ne_zero_iff _ hi).mpr h.neA,(map_ne_zero_iff _ hi).mpr h.neB,
    h.coprime.map T.toRingHom,(hT _).trans_le h.capA,
    by rw [hT];exact h.capB,by rw [hT,hT];exact h.full,?_⟩,rfl,rfl⟩
  have horizontal (P : Polynomial H) (hP : coeffDer δ P = 0) :
      Horizontal δ (n-1) (T P) := by
    apply Horizontal.of_zero
    change sweep δ (taylor _ P) = 0
    rw [translate_sweep hd,hP,map_zero]
  have hh := ((r.horizontal_row hc hu hchar b.P b.Q).mul (horizontal _ h.left)).add
    ((r.horizontal_row hc hu hchar b.R b.S).mul (horizontal _ h.right))
  have hl : ∀ i < n-1,(i+1:H) ≠ 0 := by
    intro i hi
    simpa only [map_add,map_natCast,map_one] using
      (map_ne_zero_iff (baseMap ψ) (baseMap ψ).injective).mpr (hchar i (by omega))
  have h₀ := b.source_generic ι u hf (φ:=ψ) (ρ:=baseMap ψ) (G:=M.flow d)
    (fun _ => rfl) r.denom (by rw [Motion.flow];exact hm) hn
  have hc' := hh.extend_order
  rw [Nat.sub_add_cancel hn] at hc'
  refine hc' ?_ hl
  unfold row
  rw [coeff_zero_eq_eval_zero,eval_add,eval_mul,eval_mul,h₀.left,h₀.right]
  have ht (P : Polynomial H) : eval 0 (T P) = eval (baseMap ψ u) P := by
    change eval _ (taylor _ _) = _
    rw [taylor_eval,zero_add]
  have hP : eval 0 ((b.shift ι u).P.map (baseMap ψ)) =
      eval (baseMap ψ u) (b.P.map ((baseMap ψ).comp ι)) := shifted_value (baseMap ψ) ι u b.P
  have hQ : eval 0 ((b.shift ι u).Q.map (baseMap ψ)) =
      eval (baseMap ψ u) (b.Q.map ((baseMap ψ).comp ι)) := shifted_value (baseMap ψ) ι u b.Q
  have hR : eval 0 ((b.shift ι u).R.map (baseMap ψ)) =
      eval (baseMap ψ u) (b.R.map ((baseMap ψ).comp ι)) := shifted_value (baseMap ψ) ι u b.R
  have hS : eval 0 ((b.shift ι u).S.map (baseMap ψ)) =
      eval (baseMap ψ u) (b.S.map ((baseMap ψ).comp ι)) := shifted_value (baseMap ψ) ι u b.S
  simp only [ht,Motion.flow,hP,hQ,hR,hS]
  simp only [Duo.mixP,Duo.mixQ,eval_add,eval_mul] at he
  linear_combination he

end FS16Aster71
end
end

/- AsterContinued71 -/
section
/-! A fixed rational trajectory has the block coefficient bound at the fresh center. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

structure Continued (ψ : MvPolynomial Coord E →+* H) (b : f.Basis)
    (ι : K →+* E) (u : E) (M : Motion E Coord) (d : Derivation ℤ E E)
    (A B : Polynomial H) (y n : ℕ) : Prop where
  denom : ψ M.D ≠ 0
  moving : ∀ a, ψ (MvPolynomial.X M.value) ≠ baseMap ψ a
  fresh : ∀ i,nodeAt ι u i ≠ 0
  pair : ∃ p : ProjectivePair ψ b ι u (unwind ψ M.D (M.flow d) n) y n,
      p.A = taylor (baseMap ψ u) A ∧ p.B = taylor (baseMap ψ u) B

theorem Continued.block [Infinite E] (g : Continued ψ b ι u M d A B y n)
    (hr : r.Valid b.d) (hk : l = 1000000)
    (hx : y < r.x) (hn : 2*r.x+l ≤ n) (hs : M.Small W s) :
    ∃ v : H, v ≠ 0 ∧ ∀ (a : Fin l → Bool) (j : Fin l → ℕ),
      Fits ψ W (l*(51000*s)) (v * ∏ i,(if a i then A else B).coeff (j i)) := by
  obtain ⟨p,hA,hB⟩ := g.pair
  have hd : b.d ≤ y := (Nat.le_add_left ..).trans p.capB
  have hk' : 0 < l := by omega
  have hm : 2*y+l ≤ n := by omega
  let e : (Fin (2*y+l) ⊕ Fin l) ≃ Col (y+b.d+l) (y-b.d+l) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_sum,Fintype.card_sum]
                              simp only [Fintype.card_fin];omega)
  have hh := b.source_generic ι u g.fresh (φ:=ψ) (ρ:=baseMap ψ) (G:=M.flow d)
    (fun _ => rfl) g.denom (by rw [Motion.flow];exact g.moving) (by omega : 0<n)
  let J := Classical.choice (p.common hh.coeff hh.presents hh.liveL
    rfl (by omega) rfl hm hm hk' e)
  have hc := b.source_budget (G:=M.flow d) (n:=n) ι u hs.denom (fun _ _ => hs.flow d _)
  obtain ⟨v,hv,he⟩ := J.back hc hs.denom rfl (by omega) rfl hd hm u one_ne_zero
  refine ⟨v,hv,fun a j => ?_⟩
  obtain ⟨Q,hQ,hq⟩ := he a j
  simp only [hA,hB,back,taylor_taylor,neg_add_cancel,taylor_zero,map_one,one_mul] at hq
  exact ⟨Q,hQ.mono (hr.block hk hd hx _),hq⟩

end FS16Aster71
end
end

/- AsterContinueCheck71 -/
section
/-! A rational trajectory keeps the shifted determinant singular at the fresh center. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

theorem Primitive.singular {V W : Polynomial H} (p : Primitive V W t y n)
    (hy : y < s) (hn : 2*s ≤ n) :
    (square V W (s+t) (s-t)).det = 0 := by
  have hb := p.capB
  let v := Sum.elim (toFn (s+t) p.A) (toFn (s-t) p.B)
  have ha : leftPoly v = p.A :=
    ofFn_comp_toFn_eq_id_of_natDegree_lt (p.capA.trans_lt (Nat.add_lt_add_right hy _))
  have hh : rightPoly v = p.B :=
    ofFn_comp_toFn_eq_id_of_natDegree_lt (by omega : p.B.natDegree < s-t)
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨v,?_,?_⟩
  · intro hv
    rw [hv] at ha
    exact p.nonzeroA (by simpa [leftPoly] using ha.symm)
  rw [square_kernel,ha,hh]
  exact dvd_trans (pow_dvd_pow _ (by omega)) p.contact

theorem Continued.singular (g : Continued ψ b ι u M d A B y n)
    (hy : y < s) (hn : 2*s ≤ n) :
    ψ (M.check d b ι u n s) = 0 := by
  obtain ⟨p,hA,hB⟩ := g.pair
  have hd := p.capB
  have hh := b.source_generic ι u g.fresh (φ:=ψ) (ρ:=baseMap ψ) (G:=M.flow d)
    (fun _ => rfl) g.denom (by rw [Motion.flow];exact g.moving) (by omega : 0<n)
  exact (hh.presents.square_zero (by omega : s+b.d+(s-b.d) ≤ n)).mpr (p.singular hy hn)

end FS16Aster71
end
end

/- AsterTransport71 -/
section
/-! Transport of the rational trajectory without field extensions of the old prime. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable [Algebra E H] [Algebra k F]
  {θ : MvPolynomial Coord E →ₐ[E] H} {κ₀ : K →+* k}

theorem base_is (θ : MvPolynomial Coord E →ₐ[E] H) :
    baseMap θ.toRingHom = algebraMap E H := RingHom.ext fun x => θ.commutes x

theorem Fresh.const_map (h : Fresh k F E H)
    (hc : ∀ c : k,baseMap φ (lifted E c) = algebraMap k F c)
    (hi : ι = (lifted E).comp κ₀) :
    (algebraMap E H).comp ι = (lifted H).comp ((baseMap φ).comp ι) := by
  subst ι
  ext a
  change algebraMap E H (ν (C (κ₀ a))) = lifted H (baseMap φ (lifted E (κ₀ a)))
  rw [hc,h,map_C];rfl

theorem Fresh.mix (h : Fresh k F E H) (ρ : E →+* F)
    (hi : (algebraMap E H).comp ι = (lifted H).comp (ρ.comp ι))
    (R S : Polynomial K) (A B : Polynomial F) :
    eval (algebraMap E H (ν Polynomial.X))
      (R.map ((algebraMap E H).comp ι) * A.map (lifted H) +
       S.map ((algebraMap E H).comp ι) * B.map (lifted H)) =
      κ (R.map (ρ.comp ι)*A + S.map (ρ.comp ι)*B) := by
  rw [h,map_X,hi]
  conv_rhs => rw [←fresh_eval]
  simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_map]

theorem Reconstruction.fresh_value
    (g : Reconstruction φ b ι (ν Polynomial.X) M d n s)
    (h : Fresh k F E H)
    (hc : ∀ c : k,baseMap φ (lifted E c) = algebraMap k F c)
    (hi : ι = (lifted E).comp κ₀)
    (hQ : κ g.den ≠ 0)
    (hθ : θ (MvPolynomial.X M.value) = κ g.num / κ g.den) :
    eval (baseMap θ.toRingHom (ν Polynomial.X))
      (b.mixP ((baseMap θ.toRingHom).comp ι) (g.A.map (lifted H)) (g.B.map (lifted H))) =
    θ.toRingHom (MvPolynomial.X M.value) *
      eval (baseMap θ.toRingHom (ν Polynomial.X))
      (b.mixQ ((baseMap θ.toRingHom).comp ι) (g.A.map (lifted H)) (g.B.map (lifted H))) := by
  rw [base_is,Duo.mixP,Duo.mixQ,h.mix _ (h.const_map hc hi),h.mix _ (h.const_map hc hi)]
  exact (div_mul_cancel₀ _ hQ).symm.trans (congrArg (· * κ g.den) hθ.symm)

theorem Reconstruction.continued
    (g : Reconstruction φ b ι (ν Polynomial.X) M d n s)
    (h : Fresh k F E H)
    (hc : ∀ c : k,baseMap φ (lifted E c) = algebraMap k F c)
    (hi : ι = (lifted E).comp κ₀)
    (he : NaturalDeriv k d) (hd : NaturalDeriv F δ)
    (hf : ∀ i,nodeAt ι (ν Polynomial.X) i ≠ 0) (hn : 0 < n)
    (hchar : ∀ i,i+1 < n → (i+1:E) ≠ 0)
    (hor : Orbit θ.toRingHom M d δ)
    (hker : RingHom.ker θ.toRingHom ≤ RingHom.ker φ)
    (hθ : θ (MvPolynomial.X M.value) = κ g.num / κ g.den) :
    Continued θ.toRingHom b ι (ν Polynomial.X) M d
      (g.A.map (lifted H)) (g.B.map (lifted H)) g.size n := by
  have hm (a : E) : θ.toRingHom (MvPolynomial.X M.value) ≠ baseMap θ.toRingHom a := by
    intro hh
    apply g.moving a
    have hr : MvPolynomial.X M.value-MvPolynomial.C a ∈ RingHom.ker θ.toRingHom := by
      rw [RingHom.mem_ker,map_sub]
      exact sub_eq_zero.mpr hh
    have hh' := RingHom.mem_ker.mp (hker hr)
    rw [map_sub] at hh'
    exact sub_eq_zero.mp hh'
  have hQ : κ g.den ≠ 0 :=
    (map_ne_zero_iff κ (IsFractionRing.injective ..)).mpr fun h' =>
      g.unit hf hn (by rw [h',eval_zero])
  have hι (a : K) : d (ι a) = 0 := by rw [hi,RingHom.comp_apply,he.constant]
  exact ⟨hor.denom,hm,hf,(g.mapped_pair hd).candidate hor hι he.var hchar hf hm hn
    (g.fresh_value h hc hi hQ hθ)⟩

end FS16Aster71
end
end

/- AsterStretch71 -/
section
/-! Scalar extension to the rational functions of an independent indeterminate. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open Polynomial Finset Module
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F] [Algebra E F] {s : Set F}
  {V : Submodule E F} {n m i j : ℕ} {x y : F}

variable {L H : Type} [Field L] [Field H] [Algebra (Polynomial E) L]
  [IsFractionRing (Polynomial E) L] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] [Algebra L H] {I J : Type}

local notation "ν" => algebraMap (Polynomial E) L
local notation "κ" => algebraMap (Polynomial F) H
local notation "λ₀" => algebraMap L H

namespace Fresh
variable (h : Fresh E F L H)

include h in
theorem scalar (a : E) : lifted H (algebraMap E F a) = λ₀ (ν (C a)) := by
  rw [h,map_C]
  rfl

include h in
theorem span (s : Set F) :
    stretch L H (Submodule.span E s) = Submodule.span L (lifted H '' s) := by
  apply le_antisymm
  · rw [stretch,Submodule.span_le]
    rintro _ ⟨x,hx,rfl⟩
    change x ∈ Submodule.span E s at hx
    change lifted H x ∈ Submodule.span L (lifted H '' s)
    induction hx using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span ⟨y,hy,rfl⟩
    | zero => rw [map_zero];exact zero_mem _
    | add _ _ _ _ hu hv => rw [map_add];exact add_mem hu hv
    | smul r y _ hy =>
      rw [Algebra.smul_def,map_mul,h.scalar,←Algebra.smul_def]
      exact Submodule.smul_mem _ _ hy
  · exact Submodule.span_mono (Set.image_mono (Submodule.subset_span (R:=E)))

include h in
theorem power (s : Set F) (n : ℕ) :
    stretch L H ((Submodule.span E s)^n) = (Submodule.span L (lifted H '' s))^n := by
  rw [Submodule.span_pow,Submodule.span_pow,h.span,Set.image_pow]

theorem basis [FiniteDimensional E V] :
    ∃ v : Fin (finrank E V) → F, LinearIndependent E v ∧
      Submodule.span E (Set.range v) = V := by
  let b := Module.finBasis E V
  refine ⟨V.subtype ∘ b,b.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr V.subtype_injective),?_⟩
  rw [Set.range_comp,←Submodule.map_span,b.span_eq,Submodule.map_subtype_top]

include h in
theorem rank [FiniteDimensional E V] :
    finrank L (stretch L H V) = finrank E V := by
  obtain ⟨v,hv,he⟩ := basis (V:=V)
  conv_lhs => rw [←he,h.span,←Set.range_comp,finrank_span_eq_card (h.independent hv),Fintype.card_fin]

include h in
theorem finite [FiniteDimensional E V] : FiniteDimensional L (stretch L H V) := by
  obtain ⟨v,hv,he⟩ := basis (V:=V)
  rw [←he,h.span]
  exact FiniteDimensional.span_of_finite L ((Set.finite_range v).image _)

end Fresh
end FS16Aster71
end
end

/- AsterFreshClear71 -/
section
/-! Simultaneous denominator removal for a finite family from the extended space. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open Polynomial Finset Module
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F] [Algebra E F] {s : Set F}
  {V : Submodule E F} {n m i j : ℕ} {x y : F}

variable {L H : Type} [Field L] [Field H] [Algebra (Polynomial E) L]
  [IsFractionRing (Polynomial E) L] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] [Algebra L H] {I J : Type}

local notation "ν" => algebraMap (Polynomial E) L
local notation "κ" => algebraMap (Polynomial F) H
local notation "λ₀" => algebraMap L H

namespace Fresh
variable (h : Fresh E F L H)

include h in
theorem clear [Finite I] [FiniteDimensional E V] {v : I → H}
    (hv : ∀ i,v i ∈ stretch L H V) :
    ∃ d : L, d ≠ 0 ∧ ∃ p : I → Polynomial F,
      (∀ i l,(p i).coeff l ∈ V) ∧ (∀ i,κ (p i) = λ₀ d * v i) := by
  obtain ⟨w,hw,he⟩ := basis (V:=V)
  have h' (i : I) := (Submodule.mem_span_range_iff_exists_fun L).mp
    (show v i ∈ Submodule.span L (Set.range (lifted H ∘ w)) by
      rw [Set.range_comp,←h.span,he];exact hv i)
  choose c hc using h'
  obtain ⟨d,hd,p,hp⟩ := clear_scalar (E:=E) (Function.uncurry c)
  refine ⟨ν d,hd,fun i => ∑ j, (p (i,j)).map (algebraMap E F)*C (w j),
    fun i l => ?_,fun i => ?_⟩
  · rw [finsetSum_coeff]
    refine V.sum_mem fun j _ => ?_
    rw [coeff_mul_C,coeff_map,←Algebra.smul_def]
    exact V.smul_mem _ (by rw [←he];exact Submodule.subset_span ⟨_,rfl⟩)
  · rw [map_sum,←hc i,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_mul,←h,hp,map_mul,mul_assoc,Algebra.smul_def]
    rfl

include h in
theorem polynomial_mem {p : Polynomial F} (hp : ∀ i,p.coeff i ∈ V) :
    κ p ∈ stretch L H V := by
  have hX : κ Polynomial.X = λ₀ (ν Polynomial.X) := by rw [h,map_X]
  rw [p.as_sum_range,map_sum]
  apply Submodule.sum_mem
  intro i hi
  rw [←C_mul_X_pow_eq_monomial,map_mul,map_pow,hX,←map_pow,mul_comm,←Algebra.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,hp i,rfl⟩)

end Fresh
end FS16Aster71
end
end

/- AsterFiberBound71 -/
section
/-! Any relation among powers of the fixed rational value has leading
coefficient in the preceding layer times its denominator. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open Polynomial Finset Module
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F] [Algebra E F] {s : Set F}
  {V : Submodule E F} {n m i j : ℕ} {x y : F}

variable {L H : Type} [Field L] [Field H] [Algebra (Polynomial E) L]
  [IsFractionRing (Polynomial E) L] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] [Algebra L H] {I J : Type}

local notation "ν" => algebraMap (Polynomial E) L
local notation "κ" => algebraMap (Polynomial F) H
local notation "λ₀" => algebraMap L H

namespace Fresh
variable (h : Fresh E F L H)

variable {A B : Polynomial F} {u : H}

theorem table_finite (E : Type) [Field E] [Algebra E F]
    (A B : Polynomial F) (n : ℕ) : FiniteDimensional E ↥((tableSpace E A B)^n : Submodule E F) := by
  rw [tableSpace,Submodule.span_pow]
  refine FiniteDimensional.span_of_finite E ?_
  induction n with
  | zero => rw [pow_zero];exact Set.finite_singleton _
  | succ n ih => rw [pow_succ];exact ih.mul (finite_entries A B)

include h in
theorem leading (h1 : 1 ∈ tableSpace E A B) (hab : IsCoprime A B) (hb : B ≠ 0)
    (hu : κ B*u = κ A) :
    ∃ l : ℕ, ∀ n ≥ l, ∀ m : ℕ, ∀ v : ℕ → H,
      (∀ i ≤ m,v i ∈ stretch L H ((tableSpace E A B)^(n+1))) →
      (∑ i ∈ range (m+1),v i*u^i) = 0 →
      ∃ z ∈ stretch L H ((tableSpace E A B)^n), v m = κ B * z := by
  obtain ⟨l,hl⟩ := fiber_divide h1
  refine ⟨l,fun n hn m v hv he => ?_⟩
  letI := table_finite E A B (n+1)
  obtain ⟨d,hd,p,hp,hp'⟩ := h.clear (v:=fun i : Fin (m+1) => v i)
    (fun i => hv i (Nat.lt_succ_iff.mp i.isLt))
  let P := ofFn (m+1) p
  have hm : P.natDegree < m+1 := ofFn_natDegree_lt (by omega) _
  have hv' : P.eval₂ κ u = 0 := by
    rw [eval₂_eq_sum_range' _ hm]
    have hs := congrArg (fun x => λ₀ d * x) he
    simp only [mul_sum,mul_zero] at hs
    refine Eq.trans (sum_congr rfl fun i hi => ?_) hs
    rw [show P.coeff i = p ⟨i,mem_range.mp hi⟩ from ofFn_coeff_eq_val_of_lt p _,
      hp',mul_assoc]
  have hc (i j : ℕ) : (P.coeff i).coeff j ∈ (tableSpace E A B)^(n+1) := by
    by_cases hi : i < m+1
    · rw [show P.coeff i = p ⟨i,hi⟩ from ofFn_coeff_eq_val_of_lt p _]
      exact hp _ _
    rw [coeff_eq_zero_of_natDegree_lt (hm.trans_le (not_lt.mp hi)),coeff_zero]
    exact zero_mem _
  obtain ⟨Q,hQ⟩ := line_factor hab hb hu hv'
  rw [hQ] at hc hm
  obtain ⟨R,hR,hr⟩ := line_lead hb (Nat.lt_succ_iff.mp hm) (hl _ hn _ hc)
  rw [←hQ,show P.coeff m = p ⟨m,Nat.lt_succ_self m⟩ from ofFn_coeff_eq_val_of_lt p _] at hr
  have hs : κ (p ⟨m,Nat.lt_succ_self m⟩) = λ₀ d*v m := hp' _
  rw [hr,map_mul] at hs
  refine ⟨d⁻¹ • κ R,Submodule.smul_mem _ _ (h.polynomial_mem hR),?_⟩
  rw [Algebra.smul_def,map_inv₀,mul_left_comm,hs,
    inv_mul_cancel_left₀ ((map_ne_zero_iff λ₀ λ₀.injective).mpr hd)]

end Fresh
end FS16Aster71
end
end

/- AsterRun71 -/
section
/-! Dimension estimates for consecutive powers of a field element. -/
set_option maxHeartbeats 150000
set_option maxRecDepth 1500
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open Polynomial Finset Module
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F] [Algebra E F] {s : Set F}
  {V W : Submodule E F} {n m i j : ℕ} {x y : F}

variable {u : F}

def boost (x : F) (V : Submodule E F) : Submodule E F :=
  V.map (LinearMap.mul E F x)

theorem boost_iff : y ∈ boost x V ↔ ∃ z ∈ V, x*z = y := Iff.rfl

theorem boost_mem (x : F) (hy : y ∈ V) : x*y ∈ boost x V := boost_iff.mpr ⟨y,hy,rfl⟩

instance boost_finite [FiniteDimensional E V] : FiniteDimensional E (boost x V) := by
  unfold boost
  infer_instance

theorem boost_rank (hx : x ≠ 0) (V : Submodule E F) :
    finrank E (boost x V) = finrank E V := by
  exact (Submodule.equivMapOfInjective (LinearMap.mul E F x) (fun _ _ h => mul_left_cancel₀ hx h) V).finrank_eq.symm

theorem boost_le [FiniteDimensional E V] (x : F) :
    finrank E (boost x V) ≤ finrank E V := by
  by_cases hx : x = 0
  · have hb : boost x V = ⊥ := by simp [boost,hx]
    rw [hb,finrank_bot]
    exact Nat.zero_le _
  exact le_of_eq (boost_rank hx V)

def runSpace (u : F) (V : Submodule E F) : ℕ → Submodule E F
  | 0 => ⊥
  | n+1 => runSpace u V n ⊔ boost (u^n) V

instance runSpace_finite [FiniteDimensional E V] : FiniteDimensional E (runSpace u V n) := by
  induction n with
  | zero => rw [runSpace];infer_instance
  | succ n ih => rw [runSpace];infer_instance

theorem runSpace_mono (u : F) (V : Submodule E F) : Monotone (runSpace u V) :=
  monotone_nat_of_le_succ fun i => by rw [runSpace];exact le_sup_left

theorem runSpace_term (hy : y ∈ V) (hi : i < n) : u^i*y ∈ runSpace u V n :=
  runSpace_mono u V hi (show u^i*y ∈ runSpace u V (i+1) by
    rw [runSpace];exact Submodule.mem_sup_right (boost_mem _ hy))

theorem runSpace_base (u : F) (hy : y ∈ V) (hn : 0 < n) : y ∈ runSpace u V n := by
  simpa using runSpace_term (u:=u) hy hn

theorem runSpace_sum (hx : x ∈ runSpace u V n) :
    ∃ v : ℕ → F, (∀ i,v i ∈ V) ∧ ∑ i ∈ range n,v i*u^i = x := by
  induction n generalizing x with
  | zero =>
    rw [runSpace,Submodule.mem_bot] at hx
    exact ⟨fun _ => 0,fun _ => zero_mem _,by simp [hx]⟩
  | succ n ih =>
    rw [runSpace] at hx
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨c,hc,rfl⟩ := boost_iff.mp hb
    obtain ⟨v,hv,he⟩ := ih ha
    refine ⟨fun i => if i=n then c else v i, fun i => by dsimp only;split_ifs;exact hc;exact hv _,?_⟩
    dsimp only
    rw [sum_range_succ,ite_eq_left rfl,mul_comm c,←he]
    congr 1
    exact sum_congr rfl fun i hi => by rw [ite_eq_right (mem_range.mp hi).ne]

end FS16Aster71
end
end

/- AsterRamp71 -/
section
/-! The leading layer bound implies a lower growth rate for every finite run. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open Polynomial Finset Module
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F] [Algebra E F] {s : Set F}
  {V W : Submodule E F} {n m i j : ℕ} {x y : F}

variable {u : F}

variable {b : F}

def Leading (u b : F) (V W : Submodule E F) :=
  ∀ m : ℕ, ∀ v : ℕ → F, (∀ i ≤ m,v i ∈ V) →
    (∑ i ∈ range (m+1),v i*u^i) = 0 → ∃ z ∈ W,v m = b * z

theorem Leading.inter (h : Leading u b V W) (n : ℕ) :
    runSpace u V n ⊓ boost (u^n) V ≤ boost (u^n*b) W := by
  intro x hx
  obtain ⟨v,hv,he⟩ := runSpace_sum hx.1
  obtain ⟨y,hy,rfl⟩ := boost_iff.mp hx.2
  have hzero : (∑ i ∈ range (n+1),(if i=n then y else -v i)*u^i) = 0 := by
    rw [sum_range_succ,ite_eq_left rfl,mul_comm y]
    have hh : (∑ i ∈ range n,(if i=n then y else -v i)*u^i) =
        -∑ i ∈ range n,v i*u^i := by
      rw [←sum_neg_distrib]
      exact sum_congr rfl fun i hi => by rw [ite_eq_right (mem_range.mp hi).ne,neg_mul]
    rw [hh,he,neg_add_cancel]
  obtain ⟨z,hz,hz'⟩ := h n (fun i => if i=n then y else -v i) (fun i _ => by split_ifs;exact hy;exact neg_mem (hv _)) hzero
  rw [ite_eq_left rfl] at hz'
  exact boost_iff.mpr ⟨z,hz,by rw [hz',mul_assoc]⟩

theorem Leading.rank [FiniteDimensional E V] [FiniteDimensional E W]
    (h : Leading u b V W) (hu : u ≠ 0) (n : ℕ) :
    n*finrank E V ≤ finrank E (runSpace u V n) + n*finrank E W := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hr := Submodule.finrank_sup_add_finrank_inf_eq (runSpace u V n) (boost (u^n) V)
    have hi := (Submodule.finrank_mono (h.inter n)).trans (boost_le _)
    rw [boost_rank (pow_ne_zero _ hu)] at hr
    rw [runSpace,Nat.succ_mul,Nat.succ_mul]
    omega

end FS16Aster71
end
end

end
end
