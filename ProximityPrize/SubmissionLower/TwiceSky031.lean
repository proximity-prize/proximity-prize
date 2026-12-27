-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.TwiceSky023
import ProximityPrize.SubmissionLower.TwiceSky029
set_option linter.all false
set_option Elab.async false

namespace Twice
set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasPart71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
noncomputable section
namespace Atlas71.Multi
open Module Finset MvPolynomial Koala73.Geometry Filter
open scoped Classical
variable {σ k : Type} [Field k] [Fintype σ]
local notation "R" => MvPolynomial σ k
local notation "M" => idealOfVars σ k
variable {I J : Ideal (MvPolynomial σ k)} {f : MvPolynomial σ k} {m n : ℕ}
variable {i : σ} {w : σ → ℕ} {a b : ℕ} {g : MvPolynomial σ k} {d : σ →₀ ℕ}
def partAt (i : σ) (a b : ℕ) (f : R) : R :=
  AddMonoidAlgebra.ofCoeff (Finsupp.filter (fun d => d i % b = 0)
    (Finsupp.comapDomain (fun d => d + Finsupp.single i a) f.coeff
      (fun _ _ _ _ h => add_right_cancel h)))
theorem partAt_coeff (i : σ) (a b : ℕ) (f : R) (d : σ →₀ ℕ) :
    (partAt i a b f).coeff d =
      if d i % b = 0 then f.coeff (d+Finsupp.single i a) else 0 := by
  simp only [partAt,AddMonoidAlgebra.coeff_ofCoeff,Finsupp.filter_apply]
  rfl
theorem partAt_add (i : σ) (a b : ℕ) (f g : R) :
    partAt i a b (f+g) = partAt i a b f + partAt i a b g := by
  ext d
  simp only [partAt_coeff,AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
  split <;> simp
def partLinear (i : σ) (a b : ℕ) : R →ₗ[k] R where
  toFun := partAt i a b
  map_add' := partAt_add i a b
  map_smul' := by
    intro c f
    ext d
    simp only [RingHom.id_apply,partAt_coeff,MvPolynomial.coeff_smul]
    split <;> simp
theorem partAt_zero (i : σ) (a b : ℕ) : partAt i a b (0:R) = 0 :=
  map_zero (partLinear i a b)
theorem partAt_take (hd : d i % b = 0) (a : ℕ) (x : k) :
    partAt i a b (monomial (d + Finsupp.single i a) x) = monomial d x := by
  ext u
  rw [partAt_coeff,coeff_monomial,coeff_monomial]
  simp only [add_left_inj]
  by_cases hu : d = u
  · subst u;simp [hd]
  · simp [hu,Ne.symm hu]
theorem partAt_skip (ha : a < b) (hd : d i % b ≠ a) (x : k) :
    partAt i a b (monomial d x) = 0 := by
  ext u
  rw [partAt_coeff,coeff_monomial,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply]
  split
  next hu =>
    split
    · next he =>
      subst d
      rw [Finsupp.add_apply,Finsupp.single_eq_same,Nat.add_mod,hu,zero_add,
        Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt ha] at hd
      contradiction
    · rfl
  next => rfl
theorem partAt_mul (ha : a < w i) (f g : R) :
    partAt i a (w i) (spread w k f * g) = spread w k f * partAt i a (w i) g := by
  induction f using MvPolynomial.induction_on' with
  | add f h hf hh => rw [map_add,add_mul,partAt_add,hf,hh,add_mul]
  | monomial u x =>
    rw [spread_monomial]
    induction g using MvPolynomial.induction_on' with
    | add f h hf hh => rw [mul_add,partAt_add,hf,hh,partAt_add,mul_add]
    | monomial d y =>
      have he (v : σ →₀ ℕ) : (grow w u+v) i % w i = v i % w i := by
        rw [Finsupp.add_apply,grow_apply,mul_comm (u i),Nat.mul_add_mod]
      by_cases h : d i % w i = a
      · have hm : Finsupp.single i a ≤ d :=
          Finsupp.single_le_iff.mpr (h.ge.trans (Nat.mod_le _ _))
        let v := d - Finsupp.single i a
        have hv : v i % w i = 0 := by
          have hh : d i - a = w i * (d i / w i) := by
            have := Nat.mod_add_div (d i) (w i);omega
          rw [show v i = d i - a by simp [v],hh,Nat.mul_mod_right]
        conv => lhs;rw [← tsub_add_cancel_of_le hm]
        conv => rhs;rw [← tsub_add_cancel_of_le hm]
        rw [monomial_mul_monomial,← add_assoc,partAt_take ((he v).trans hv),
          partAt_take hv,monomial_mul_monomial]
      rw [monomial_mul_monomial,partAt_skip ha (by rwa [he]),partAt_skip ha h,mul_zero]
theorem partAt_mem (ha : a < w i) (hf : f ∈ I.map (spread w k)) :
    partAt i a (w i) f ∈ I.map (spread w k) := by
  let Q := I.map (spread w k)
  suffices ∀ g, partAt i a (w i) (g*f) ∈ Q by simpa [Q] using this 1
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨x,hx,rfl⟩ := hf
    intro g
    rw [mul_comm,partAt_mul ha]
    exact Q.mul_mem_right _ (Ideal.mem_map_of_mem _ hx)
  | zero => intro g;rw [mul_zero,partAt_zero];exact Q.zero_mem
  | add x y _ _ hx hy =>
    intro g
    rw [mul_add,partAt_add];exact Q.add_mem (hx g) (hy g)
  | smul r x _ h =>
    intro g
    rw [smul_eq_mul,← mul_assoc];exact h _
theorem partAt_pow (hf : f ∈ M^(n+a)) : partAt i a b f ∈ M^n := by
  apply (mem_pow_idealOfVars_iff' _ _).mpr
  intro d hd
  rw [partAt_coeff]
  split
  · exact (mem_pow_idealOfVars_iff' _ _).mp hf _ (by rw [map_add,Finsupp.degree_single];omega)
  rfl
theorem partAt_hom (i : σ) (a b n : ℕ) (f : R) :
    partAt i a b (homogeneousComponent (n+a) f) =
      homogeneousComponent n (partAt i a b f) := by
  ext d
  rw [partAt_coeff,coeff_homogeneousComponent,coeff_homogeneousComponent,partAt_coeff,
    map_add,Finsupp.degree_single]
  simp only [add_left_inj]
  split_ifs <;> simp_all
theorem partAt_tangent (ha : a < w i) (hf : f ∈ tangent (I.map (spread w k))) :
    partAt i a (w i) f ∈ tangent (I.map (spread w k)) := by
  intro n
  have h : homogeneousComponent (n+a) f ∈ I.map (spread w k) ⊔ M^(n+a+1) := hf _
  rw [← partAt_hom]
  obtain ⟨x,hx,y,hy,he⟩ := Submodule.mem_sup.mp h
  rw [← he,partAt_add]
  exact Submodule.add_mem_sup (partAt_mem ha hx) (partAt_pow (by rwa [show n+1+a=n+a+1 by omega]))
end Atlas71.Multi
end
end

/- AtlasCoords71 -/
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
noncomputable section
namespace Atlas71.Multi
open Module Finset MvPolynomial Koala73.Geometry Filter
open scoped Classical
variable {σ k : Type} [Field k] [Finite σ]
local notation "Poly" => MvPolynomial σ k
local notation "M" => idealOfVars σ k
variable {I J : Ideal (MvPolynomial σ k)} {f : MvPolynomial σ k} {m n : ℕ}
open Algebra
open scoped nonZeroDivisors
theorem large_prime (h : I ≠ ⊤) :
    ∃ P : Ideal Poly, P.IsPrime ∧ I ≤ P ∧ dim P = dim I := by
  haveI : Nontrivial (Poly ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr h
  obtain ⟨d,g,hg,hfin⟩ := exists_finite_inj_algHom_of_fg k (Poly ⧸ I)
  have hd : dim I = d := by
    simpa [dim,Nat.card_fin] using
      natDegree_affineHilbertPolynomial_eq_card_of_finite_of_injective g hfin hg
  let U := (MvPolynomial (Fin d) k)⁰.map g
  have hud : Disjoint (↑(⊥ : Ideal (Poly ⧸ I)) : Set (Poly ⧸ I)) ↑U := by
    apply Set.disjoint_left.mpr
    rintro _ hx ⟨y,hy,rfl⟩
    exact mem_nonZeroDivisors_iff_ne_zero.mp hy ((map_eq_zero_iff g hg).mp hx)
  obtain ⟨Q,hq,_,hQ⟩ := Ideal.exists_le_prime_disjoint ⊥ U hud
  let P := Q.comap (Ideal.Quotient.mkₐ k I)
  have hP : P.IsPrime := hq.comap _
  have he : I ≤ P := fun x hx =>
    show Ideal.Quotient.mk I x ∈ Q from (Ideal.Quotient.eq_zero_iff_mem.mpr hx).symm ▸ Q.zero_mem
  let ψ := (Ideal.Quotient.mkₐ k Q).comp g
  have hψ : Function.Injective ψ := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    by_contra hz
    exact Set.disjoint_left.mp hQ (show g x ∈ Q from Ideal.Quotient.eq_zero_iff_mem.mp hx)
      ⟨x,mem_nonZeroDivisors_iff_ne_zero.mpr hz,rfl⟩
  let φ := (Ideal.Quotient.mkₐ k Q).comp (Ideal.Quotient.mkₐ k I)
  have hs : Function.Surjective φ := Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
  let ξ := Ideal.Quotient.liftₐ P φ (fun _ hx => Ideal.Quotient.eq_zero_iff_mem.mpr hx)
  have hξ : Function.Surjective ξ := by
    intro x
    obtain ⟨y,rfl⟩ := hs x
    exact ⟨Ideal.Quotient.mk P y,rfl⟩
  have ht₁ := trdeg_le_of_injective (R:=k) (A:=MvPolynomial (Fin d) k) (A':=(Poly ⧸ I) ⧸ Q) ψ hψ
  have ht₂ := trdeg_le_of_surjective (R:=k) (A:=Poly ⧸ P) (A':=(Poly ⧸ I) ⧸ Q) ξ hξ
  have ht := ht₁.trans ht₂
  rw [quotient_dimension hP] at ht
  exact ⟨P,hP,he,le_antisymm (dim_anti he) (by rw [hd];simpa [Cardinal.mk_fin] using ht)⟩
theorem independent_vars (hp : I.IsPrime) (hn : dim I = n) :
    ∃ v : Fin n → σ, Function.Injective v ∧
      Function.Injective ((Ideal.Quotient.mkₐ k I).comp (rename v)) := by
  let q := Ideal.Quotient.mkₐ k I
  let x : σ → Poly ⧸ I := fun i => q («X» i)
  let U := Algebra.adjoin k (Set.range x)
  have hu : ∀ z : Poly ⧸ I, z ∈ U := by
    intro z
    obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective z
    change q f ∈ U
    induction f using MvPolynomial.induction_on with
    | C a => exact U.algebraMap_mem a
    | add f g hf hg => rw [map_add];exact U.add_mem hf hg
    | mul_X f i hf =>
      rw [map_mul];exact U.mul_mem hf (Algebra.subset_adjoin ⟨i,rfl⟩)
  haveI : Algebra.IsAlgebraic U (Poly ⧸ I) := by
    constructor
    intro z
    exact (show IsIntegral U (algebraMap U (Poly ⧸ I) ⟨z,hu z⟩) from isIntegral_algebraMap).isAlgebraic
  obtain ⟨s,hs,hb⟩ := exists_isTranscendenceBasis_subset (R:=k) (Set.range x)
  have hc := hb.cardinalMk_eq_trdeg
  rw [quotient_dimension hp,hn] at hc
  let e : Fin n ≃ s := Classical.choice (Cardinal.eq.mp (by rw [Cardinal.mk_fin,hc]))
  choose v hv using fun i => show ∃ j, x j = (e i).val from hs (e i).property
  have h : AlgebraicIndependent k (x ∘ v) := by
    rw [show x ∘ v = (fun u : s => u.val) ∘ e by funext i;exact hv i]
    exact hb.1.comp e e.injective
  refine ⟨v,h.injective.of_comp,?_⟩
  have he : q.comp (rename v) = aeval (x ∘ v) := by ext i;simp [x]
  rw [show Ideal.Quotient.mkₐ k I = q from rfl,he]
  exact algebraicIndependent_iff_injective_aeval.mp h
end Atlas71.Multi
end
end

/- AtlasTags71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
noncomputable section
namespace Atlas71.Multi
open Module Finset MvPolynomial Koala73.Geometry Filter
open scoped Classical
variable {σ k : Type} [Field k] [Fintype σ]
local notation "R" => MvPolynomial σ k
local notation "M" => idealOfVars σ k
variable {I J : Ideal (MvPolynomial σ k)} {f : MvPolynomial σ k} {m n : ℕ}
variable {i : σ} {w : σ → ℕ} {a b : ℕ} {g : MvPolynomial σ k} {d : σ →₀ ℕ}
variable {v : Fin n → σ} {j : σ}
theorem partAt_extract (hf : i ∉ f.vars) (u a : Fin b) :
    partAt i a b (f * MvPolynomial.X i ^ (u:ℕ)) = if u = a then f else 0 := by
  change partLinear i a b _ = _
  rw [as_sum f,Finset.sum_mul,map_sum]
  by_cases he : u = a
  · subst u
    rw [if_pos rfl]
    refine sum_congr rfl fun d hd => ?_
    rw [← monomial_add_single]
    exact partAt_take (by rw [mem_support_notMem_vars_zero hd hf,Nat.zero_mod]) _ _
  rw [if_neg he]
  refine sum_eq_zero fun d hd => ?_
  rw [← monomial_add_single]
  apply partAt_skip a.isLt
  simp only [Finsupp.add_apply,mem_support_notMem_vars_zero hd hf,zero_add,Finsupp.single_eq_same,
    Nat.mod_eq_of_lt u.isLt]
  exact fun h => he (Fin.ext h)
theorem no_var (h : ∀ t, v t ≠ i) (f : MvPolynomial (Fin n) k) :
    i ∉ (rename v f).vars := by
  intro he
  obtain ⟨t,_,ht⟩ := mem_vars_rename _ _ he
  exact h _ ht
theorem partAt_independent (he : i ≠ j) (hi : ∀ t, v t ≠ i) (hj : ∀ t, v t ≠ j)
    (hq : Function.Injective ((Ideal.Quotient.mkₐ k (tangent (I.map (spread w k)))).comp (rename v)))
    (z : Fin (w i) × Fin (w j) → MvPolynomial (Fin n) k)
    (hz : (∑ u, rename v (z u) * MvPolynomial.X j ^ (u.2:ℕ) * MvPolynomial.X i ^ (u.1:ℕ)) ∈
      tangent (I.map (spread w k))) : ∀ u, z u = 0 := by
  intro a
  have ht := partAt_tangent a.1.isLt hz
  have ht' := partAt_tangent a.2.isLt ht
  change partLinear j a.2 (w j) (partLinear i a.1 (w i) _) ∈ _ at ht'
  rw [map_sum,map_sum] at ht'
  have hf (u : Fin (w i) × Fin (w j)) :
      i ∉ (rename v (z u) * MvPolynomial.X j ^ (u.2:ℕ)).vars := by
    rw [mem_vars_iff_degreeOf_ne_zero,degreeOf_mul_X_pow_of_ne _ he,
      ← mem_vars_iff_degreeOf_ne_zero]
    exact no_var hi _
  have hh (u : Fin (w i) × Fin (w j)) :
      partLinear j a.2 (w j) (partLinear i a.1 (w i)
        (rename v (z u) * MvPolynomial.X j ^ (u.2:ℕ) * MvPolynomial.X i ^ (u.1:ℕ))) =
      if u = a then rename v (z u) else 0 := by
    change partAt j _ _ (partAt i _ _ _) = _
    rw [partAt_extract (hf u)]
    by_cases h : u.1 = a.1
    · rw [if_pos h,partAt_extract (no_var hj _)]
      simp only [Prod.ext_iff,h,true_and]
    rw [if_neg h,partAt_zero,if_neg (fun h' => h (congrArg Prod.fst h'))]
  simp only [hh,sum_ite_eq',mem_univ,ite_true] at ht'
  exact (map_eq_zero_iff _ hq).mp (Ideal.Quotient.eq_zero_iff_mem.mpr ht')
def tagSpace (v : Fin n → σ) (i j : σ) (w : σ → ℕ) (k : Type) [Field k] (m : ℕ) :
    (Fin (w i) × Fin (w j) → restrictTotalDegree (Fin n) k m) →ₗ[k] MvPolynomial σ k where
  toFun z := ∑ u, rename v (z u).val * MvPolynomial.X j ^ (u.2:ℕ) * MvPolynomial.X i ^ (u.1:ℕ)
  map_add' := by
    intro z r
    simp only [Pi.add_apply,Submodule.coe_add,map_add,add_mul,sum_add_distrib]
  map_smul' := by
    intro c z
    simp only [Pi.smul_apply,SetLike.val_smul,map_smul,smul_mul_assoc,Finset.smul_sum,RingHom.id_apply]
theorem tag_rank (he : i ≠ j) (hi : ∀ t, v t ≠ i) (hj : ∀ t, v t ≠ j)
    (hq : Function.Injective ((Ideal.Quotient.mkₐ k (tangent (I.map (spread w k)))).comp (rename v)))
    (m : ℕ) :
    w i * w j * affineHilbertFunction (⊥ : Ideal (MvPolynomial (Fin n) k)) m ≤
      affineHilbertFunction (tangent (I.map (spread w k))) (m+(w i+w j)) := by
  let J := tangent (I.map (spread w k))
  let F := (Ideal.Quotient.mkₐ k J).toLinearMap.comp (tagSpace v i j w k m)
  have ht : Function.Injective F := by
    apply (injective_iff_map_eq_zero F).mpr
    intro z hz
    have hh := partAt_independent he hi hj hq (fun u => (z u).val)
      (Ideal.Quotient.eq_zero_iff_mem.mp hz)
    exact funext fun u => Subtype.ext (hh u)
  have hl : LinearMap.range F ≤ quotientDegreeLE J (m+(w i+w j)) := by
    rintro _ ⟨z,rfl⟩
    apply mk_mem_quotientDegreeLE
    apply totalDegree_finsetSum_le
    intro u _
    refine (totalDegree_mul _ _).trans ?_
    refine (add_le_add (totalDegree_mul _ _) le_rfl).trans ?_
    rw [totalDegree_X_pow,totalDegree_X_pow]
    have h0 := (z u).property
    rw [mem_restrictTotalDegree] at h0
    have hh := (totalDegree_rename_le v (z u).val).trans h0
    omega
  have hh := Submodule.finrank_mono hl
  rw [LinearMap.finrank_range_of_inj ht,Module.finrank_pi_fintype,sum_const,card_univ,smul_eq_mul,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_fin] at hh
  refine (Nat.mul_le_mul_left _ ?_).trans hh
  exact Submodule.finrank_map_le _ _
end Atlas71.Multi
end
end

/- AtlasTagCost71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
noncomputable section
namespace Atlas71.Multi
open Module Finset MvPolynomial Koala73.Geometry Filter
open scoped Classical
variable {σ k : Type} [Field k] [Fintype σ]
local notation "R" => MvPolynomial σ k
local notation "M" => idealOfVars σ k
variable {I J : Ideal (MvPolynomial σ k)} {f : MvPolynomial σ k} {m n : ℕ}
variable {i : σ} {w : σ → ℕ} {a b : ℕ} {g : MvPolynomial σ k} {d : σ →₀ ℕ}
variable {v : Fin n → σ} {j : σ}
theorem lower_cost (I : Ideal R) (hI : dim I ≤ n) (a b : ℕ)
    (h : ∀ m, b * affineHilbertFunction (⊥ : Ideal (MvPolynomial (Fin n) k)) m ≤
      affineHilbertFunction I (m+a)) : (b:ℚ) ≤ cost I n := by
  let J := (⊥ : Ideal (MvPolynomial (Fin n) k))
  let P := Polynomial.C (b:ℚ) * affineHilbertPolynomial J
  let Q := Polynomial.taylor (a:ℚ) (affineHilbertPolynomial I)
  have hj : dim J = n := (dim_zero_ideal _ _).trans (Fintype.card_fin _)
  have hp : P.natDegree ≤ n := (Polynomial.natDegree_C_mul_le _ _).trans hj.le
  have hq : Q.natDegree ≤ n := by unfold Q;rw [Polynomial.natDegree_taylor];exact hI
  have ht : ∀ᶠ m : ℕ in atTop, P.eval (m:ℚ) ≤ Q.eval (m:ℚ) := by
    obtain ⟨s,hs⟩ := eventually_atTop.mp (eventually_eval_affineHilbertPolynomial I)
    filter_upwards [eventually_eval_affineHilbertPolynomial J,eventually_ge_atTop s] with m hm hn
    unfold P Q
    rw [Polynomial.eval_mul,Polynomial.eval_C,hm,Polynomial.taylor_eval,← Nat.cast_add,hs _ (by omega)]
    exact_mod_cast h m
  have hc := Polynomial.coeff_le_of_natDegree_le_of_eventually_eval_natCast_le hp hq ht
  unfold P Q at hc
  rw [Polynomial.coeff_taylor_of_natDegree_le _ hI, Polynomial.coeff_C_mul] at hc
  have he : cost J n = 1 := by
    have hh := cost_at_dim J
    rw [hj] at hh
    exact hh.trans affineDegree_bot
  have hh := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α:=ℚ) n.factorial)
  rw [mul_left_comm] at hh
  unfold cost at he ⊢
  rwa [he,mul_one] at hh
theorem tag_cost (he : i ≠ j) (hi : ∀ t, v t ≠ i) (hj : ∀ t, v t ≠ j)
    (hd : dim (tangent (I.map (spread w k))) = n)
    (hq : Function.Injective ((Ideal.Quotient.mkₐ k (tangent (I.map (spread w k)))).comp (rename v))) :
    ((w i*w j:ℕ):ℚ) ≤ localCost (I.map (spread w k)) n :=
  lower_cost _ hd.le _ _ (tag_rank he hi hj hq)
end Atlas71.Multi
end
end

/- AtlasMissing71 -/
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
variable  {n b r : ℕ}
variable {c p : ℕ} {u : Finset σ}
variable {i j : σ}
variable {v : Fin n → σ}
omit [Fintype σ] in
theorem branch_vars (δ : A →ₐ[K] L) (w : σ → ℕ) (v : Fin n → σ)
    (f : MvPolynomial (Fin n) K) :
    branch δ w (rename v f) =
      rename v (branch (δ.comp (rename v)) (w ∘ v) f) := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [rename_C,branch_C,branch_C,rename_C]
  | add f g hf hg => rw [map_add,map_add,hf,hg,map_add,map_add]
  | mul_X f i hf =>
    rw [map_mul,map_mul,hf,rename_X,branch_X,map_mul,map_mul,branch_X,map_add,map_pow,
      rename_C,rename_X,AlgHom.comp_apply,rename_X];rfl
theorem branch_lead (δ : A →ₐ[K] L) (hw : ∀ i, 0 < w i) (hf : f ≠ 0) (hi : f ∈ I) :
    ∃ a : ℕ, homogeneousComponent a (branch δ w f) ∈ tangent (I.map (branch δ w)) ∧
      homogeneousComponent a (branch δ w f) ≠ 0 := by
  let d := orderAt δ w f
  have he := (branch_cost (δ:=δ) (t:=d) hw hf).mpr le_rfl
  rw [thick_at_zero] at he
  have hx := symbol_lift he
  refine ⟨d,front_symbol ?_,?_⟩
  · have hy := (I.map (branch δ w) ⊔ idealOfVars σ L ^ (d+1)).sub_mem
      (Ideal.mem_sup_left (Ideal.mem_map_of_mem (branch δ w) hi)) (Ideal.mem_sup_right hx)
    simpa using hy
  · intro h
    rw [h,sub_zero,← thick_at_zero,branch_cost hw hf] at hx
    exact (Nat.not_succ_le_self d) hx
theorem branch_indep (hw : ∀ i, 0 < w i) (hv : Function.Injective v)
    (h : Function.Injective ((Ideal.Quotient.mkₐ L (tangent (I.map (branch δ w)))).comp (rename v))) :
    Function.Injective ((Ideal.Quotient.mkₐ K I).comp (rename v)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro g hg
  have hh : rename v g ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hg
  by_contra hn
  obtain ⟨a,ha,hn'⟩ := branch_lead δ hw ((map_ne_zero_iff _ (rename_injective v hv)).mpr hn) hh
  rw [branch_vars,← rename_homogeneousComponent] at ha hn'
  have hz := (injective_iff_map_eq_zero _).mp h _ (Ideal.Quotient.eq_zero_iff_mem.mpr ha)
  exact hn' (by rw [hz,map_zero])
def NormalFloor (I : Ideal A) (w : σ → ℕ) (n b : ℕ) :=
  ∀ v : Fin n → σ, Function.Injective v →
    Function.Injective ((Ideal.Quotient.mkₐ K I).comp (rename v)) →
      ∃ i j, i ≠ j ∧ (∀ a, v a ≠ i) ∧ (∀ a, v a ≠ j) ∧ b ≤ w i * w j
theorem NormalFloor.bound [IsAlgClosed K] (hw : ∀ i, 0 < w i) (hp : I.IsPrime)
    (hi : I ≤ RingHom.ker δ) (hd : dim I = n) (hn : 0 < n)
    (hs : dim (tangent (I.map (branch δ w))) ≤ n) (h : NormalFloor I w n b) :
    (b:ℚ) ≤ localCost (I.map (branch δ w)) n := by
  have he := le_antisymm hs (hd.ge.trans (weighted_dim hw hp hi))
  have ht : tangent (I.map (branch δ w)) ≠ ⊤ := by
    intro hx
    rw [hx,dim,affineHilbertPolynomial_top,Polynomial.natDegree_zero] at he
    omega
  obtain ⟨P,hp',hP,hk⟩ := large_prime ht
  obtain ⟨v,hv,hq⟩ := independent_vars hp' (hk.trans he)
  have hv' : Function.Injective ((Ideal.Quotient.mkₐ L (tangent (I.map (branch δ w)))).comp
      (rename v)) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro g hg
    exact (injective_iff_map_eq_zero _).mp hq g (Ideal.Quotient.eq_zero_iff_mem.mpr
      (hP (Ideal.Quotient.eq_zero_iff_mem.mp hg)))
  obtain ⟨i,j,hij,hi',hj',he'⟩ := h v hv (branch_indep hw hv hv')
  rw [weighted_image] at he hv' ⊢
  exact (Nat.cast_le.mpr he').trans (tag_cost hij hi' hj' he hv')
theorem fresh_slot (v : Fin n → σ) (hn : n < Fintype.card σ) :
    ∃ i, ∀ a, v a ≠ i := by
  by_contra! h
  exact hn.not_ge (by simpa using Fintype.card_le_of_surjective v h)
theorem fresh_second (v : Fin n → σ) (hn : n + 2 ≤ Fintype.card σ) (i : σ) :
    ∃ j, i ≠ j ∧ ∀ a, v a ≠ j := by
  obtain ⟨j,hj⟩ := fresh_slot (Fin.cons i v) (by omega)
  exact ⟨j,by simpa using hj 0,fun a => by simpa using hj a.succ⟩
theorem NormalFloor.base (I : Ideal A) (hw : ∀ j, c ≤ w j)
    (hn : n + 2 ≤ Fintype.card σ) : NormalFloor I w n (c*c) := by
  intro v _ _
  obtain ⟨i,hi⟩ := fresh_slot v (by omega)
  obtain ⟨j,hij,hj⟩ := fresh_second v hn i
  exact ⟨i,j,hij,hi,hj,Nat.mul_le_mul (hw i) (hw j)⟩
theorem NormalFloor.relation (hw : ∀ j, c ≤ w j)
    (hn : n + 2 ≤ Fintype.card σ) {l : Type} {s : l → σ}
    (hs : Function.Injective s) (hh : ∀ i, b ≤ w (s i))
    (hr : I.comap (rename s : MvPolynomial l K →ₐ[K] A) ≠ ⊥) :
    NormalFloor I w n (b*c) := by
  intro v _ hv
  have ht : ∃ t, ∀ a, v a ≠ s t := by
    by_contra! h
    choose y hy using h
    have he : v ∘ y = s := funext hy
    obtain ⟨f,hf,h₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hr
    have h₁ : rename v (rename y f) ∈ I := by rw [rename_rename,he];exact hf
    have h₂ := (injective_iff_map_eq_zero _).mp hv _ (Ideal.Quotient.eq_zero_iff_mem.mpr h₁)
    have hy' : Function.Injective y := Function.Injective.of_comp
      (show Function.Injective (v ∘ y) from he.symm ▸ hs)
    exact h₀ ((injective_iff_map_eq_zero _).mp (rename_injective y hy') f h₂)
  obtain ⟨t,ht⟩ := ht
  obtain ⟨j,hij,hj⟩ := fresh_second v hn (s t)
  exact ⟨s t,j,hij,ht,hj,Nat.mul_le_mul (hh t) (hw j)⟩
end Atlas71.Multi
end
end

/- AtlasLedger71 -/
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
variable [Finite τ] {n b r : ℕ}
variable {c p : ℕ} {u : Finset σ}
def Accounts (Q : Probe N π J n b) (r : ℕ) :=
  ∀ P : Ideal B, P.IsPrime → P ≤ J → dim (P.comap π) = dim P + r → 0 < dim P + r →
    ∀ a, NormalFloor (P.comap π) N.w (dim P + r) a → (a:ℚ) ≤ Q.T.mass (dim P) P
theorem get_exact_probe [IsAlgClosed K] [Fact p.Prime] [CharP K p]
    (hπ : Restriction π) (hj : J.IsPrime) (ha : N.Valid p)
    (hs : letI := hj.comap π; Solves (geomPoint (J.comap π)) N.w u)
    (hb : ∀ i ∈ u, N.w i ≤ c) (hd : dim (J.comap π) ≤ u.card)
    (hn : dim J+r = dim (J.comap π)) (hn' : Fintype.card σ = n+r)
    (hm : normalProduct N.w u * c ^ (u.card - dim (J.comap π)) ≤ b) :
    ∃ Q : Probe N π J n b, Accounts Q r := by
  letI := hj.comap π
  let δ := geomPoint (J.comap π)
  have he : RingHom.ker δ = J.comap π := ker_geomPoint _
  have hc := hπ.chart N.bound hj he
  obtain ⟨v,hv,hvd,hvb⟩ := Solves.complete p hs N.bound hb (by rw [ker_geomPoint];exact hd)
  have hu := hv.limit N.bound
  rw [ker_geomPoint] at hvd hvb
  rw [ker_geomPoint,hvd,← hn] at hu
  obtain ⟨h₁,h₂⟩ := local_cmp _ hu
  have hx : dim (tangent (chartIdeal π.toRingHom (branch δ N.w) J)) ≤ dim J+r := h₁
  letI := through_char K (FractionRing (A ⧸ J.comap π)) p
  refine ⟨⟨hc.test hj r hx,rfl,test_initial hc hj hx hπ.1 hn',?_,?_,?_,?_,?_⟩,?_⟩
  · rw [test_formula]; exact h₂.trans (Nat.cast_le.mpr (hvb.trans hm))
  · intro f hf
    rw [van_eq N (hj.comap π)]
    exact chart_direct π.toRingHom ((branch_cost N.bound hf).mpr le_rfl)
  · intro x t h ht
    exact chart_above hc hj h ht
  · intro t ht x hx'
    have hh := N.branch_hull hc ha ht (Ideal.subset_span hx')
    rw [he] at hh
    exact hh
  · intro t ht x y f he' hf g hg
    rw [van_eq N (hj.comap π)]
    have hh := N.branch_discount hπ hc ha ht hf he' (Ideal.subset_span hg)
    rw [he] at hh
    exact hh
  · intro P hp h' hd' hh a ha
    have hs' : dim (tangent (chartIdeal π.toRingHom (branch δ N.w) P)) ≤ dim P+r :=
      (hc.test hj r hx).dimension P
    exact NormalFloor.bound (δ:=δ) N.bound (hp.comap π) (by rw [he];exact Ideal.comap_mono h')
      hd' hh hs' ha
end Atlas71.Multi
end
end

/- AtlasWeigh71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical
open _root_.Atlas71.Physical
open Atlas71.Multi Koala73.Geometry MvPolynomial Finset
open Iris71.Geo
open scoped Classical
variable {h a b G C n r d l : ℕ} {N : Net Ω (Fin 5)} {P : Ideal R}
variable {τ F : Type} [Field F] [Algebra Ω F] [Finite τ]
variable {π : R →ₐ[Ω] MvPolynomial τ F} {J : Ideal (MvPolynomial τ F)}
variable {axis : Bool}
structure Weigh (N : Net Ω (Fin 5)) (G C : ℕ) : Prop where
  valid : N.Valid p7000
  high : ∀ i, N.w i ≤ G
  low : ∀ i, C ≤ N.w i
  jet : ∀ j, N.w (xSlot slots j) = G
  first : N.w 3 = C
  second : N.w 4 = C
theorem Scale.weigh (s : Scale h a b) (g w t) :
    Weigh (s.net g w t) (3*(h-19)*a) (3*(h-19)*b) := by
  refine ⟨s.valid,?_,s.le,?_,rfl,rfl⟩
  · intro i
    change weights h a b i ≤ _
    fin_cases i <;> simp [weights,loadWeights] <;> exact Nat.mul_le_mul_left _ s.heavy.le
  · intro i; fin_cases i <;> rfl
def normal2 (axis : Bool) (G C : ℕ) := if axis then C*C else G*C
theorem Weigh.pos (q : Weigh N G C) : 0 < C := q.first ▸ N.bound 3
theorem Weigh.floor (q : Weigh N G C) (hp : Parent P axis) :
    NormalFloor P N.w 3 (normal2 axis G C) := by
  cases axis with
  | true => exact NormalFloor.base _ q.low (by decide)
  | false =>
    apply NormalFloor.relation (s:=xSlot slots) q.low (by decide)
      (fun _ _ h => Sum.inl.inj (slots.injective h)) (fun i => (q.jet i).ge)
    intro he
    have hj : dim (jetIdeal P) = 2 := hp.jets
    rw [jetIdeal,he,dim_zero_ideal,Fintype.card_fin] at hj
    omega
section
variable {σ K L : Type} [Field K] [Field L] [Algebra K L] [Fintype σ] [deq : DecidableEq σ]
variable {i j : σ} {w : σ → ℕ} {u : Finset σ}
variable {f g : MvPolynomial σ K} {δ : MvPolynomial σ K →ₐ[K] L}
theorem exp_erase (w : σ → ℕ) (hi : i ∈ u) :
    normalProduct w (u.erase i) = normalProduct w u * w i := by
  have he : deq = (fun _ _ => Classical.propDecidable _) := Subsingleton.elim _ _
  rw [he];exact normalProduct_erase w hi
theorem exp_one (hw : ∀ i, 0 < w i)
    (hf : f ∈ RingHom.ker δ) (h₁ : pderiv i f ∉ RingHom.ker δ) :
    Solves δ w (univ.erase i) := by
  have he : deq = (fun _ _ => Classical.propDecidable _) := Subsingleton.elim _ _
  rw [he];exact solves_one hw hf h₁
theorem exp_two (hw : ∀ i, 0 < w i) (hf : f ∈ RingHom.ker δ) (hg : g ∈ RingHom.ker δ)
    (hne : i ≠ j) (hdet : pderiv i f * pderiv j g - pderiv j f * pderiv i g ∉ RingHom.ker δ) :
    Solves δ w ((univ.erase i).erase j) := by
  have he : deq = (fun _ _ => Classical.propDecidable _) := Subsingleton.elim _ _
  rw [he];exact solves_two hw hf hg hne hdet
end
def jetPlaces : Finset (Fin 5) := (univ.erase 3).erase 4
theorem Weigh.solves (q : Weigh N G C) (hp : P.IsPrime) (h : TwoLight P) :
    letI := hp; Solves (geomPoint P) N.w jetPlaces := by
  let := hp
  obtain ⟨f,hf,g,hg,hfg⟩ := h
  exact exp_two (δ:=geomPoint P) (i:=3) (j:=4) (f:=f) (g:=g) N.bound (by rw [ker_geomPoint];exact hf)
    (by rw [ker_geomPoint];exact hg) (by norm_num) (by rw [ker_geomPoint];exact hfg)
theorem Weigh.outside (q : Weigh N G C) : ∀ k ∉ jetPlaces, N.w k ≤ C := by
  intro k hk
  fin_cases k <;> first | exact q.first.le | exact q.second.le | exact False.elim (hk (by simp [jetPlaces]))
theorem Weigh.two (q : Weigh N G C) (hπ : Restriction π) (hj : J.IsPrime)
    (h : TwoLight (J.comap π)) (hd : dim (J.comap π) ≤ 3)
    (hn : dim J+r = dim (J.comap π)) (hn' : 5 = n+r) :
    ∃ Q : Probe N π J n (C*C*G^(3-dim (J.comap π))), Accounts Q r := by
  have hc : jetPlaces.card = 3 := by simp [jetPlaces]
  apply get_exact_probe hπ hj q.valid (q.solves (hj.comap π) h) (fun i _ => q.high i)
    (hd.trans hc.ge) hn ((Fintype.card_fin _).trans hn')
  rw [hc,jetPlaces]
  erw [exp_erase N.w (show (4:Fin 5) ∈ univ.erase 3 by simp),
    exp_erase N.w (mem_univ (3:Fin 5))]
  rw [q.first,q.second,show normalProduct N.w univ = 1 by simp [normalProduct],one_mul]
theorem Weigh.one (q : Weigh N G C) (hπ : Restriction π) (hj : J.IsPrime)
    (h : OneLight (J.comap π)) (hd : dim (J.comap π) = 3)
    (hn : dim J+r = dim (J.comap π)) (hn' : 5 = n+r) :
    ∃ Q : Probe N π J n (G*C), Accounts Q r := by
  obtain ⟨f,hf,hg⟩ := h
  obtain ⟨i,hi,hw⟩ : ∃ i, pderiv i f ∉ J.comap π ∧ N.w i = C := by
    rcases hg with ht|ht
    · exact ⟨3,ht,q.first⟩
    · exact ⟨4,ht,q.second⟩
  have he : (univ.erase i).card = 4 := by simp
  refine get_exact_probe (u:=univ.erase i) hπ hj q.valid ?_ (fun j _ => q.high j)
    (by omega) hn ((Fintype.card_fin _).trans hn') ?_
  · let := hj.comap π
    apply exp_one (f:=f) N.bound
    · rwa [ker_geomPoint]
    · rwa [ker_geomPoint]
  · erw [exp_erase N.w (mem_univ i)]
    rw [he,hd,hw,show normalProduct N.w univ = 1 by simp [normalProduct],one_mul,
      show 4-3=1 by decide,pow_one,mul_comm]
theorem Weigh.parent (q : Weigh N G C) (hπ : Restriction π)
    (hj : J.IsPrime) (hp : Parent (J.comap π) axis)
    (hn : dim J+r = dim (J.comap π)) (hn' : 5 = n+r) :
    ∃ Q : Probe N π J n (normal2 axis G C), Accounts Q r := by
  cases axis with
  | false => exact q.one hπ hj hp.light hp.size hn hn'
  | true =>
    have hu := q.two hπ hj hp.light hp.size.le hn hn'
    rw [hp.size,Nat.sub_self,pow_zero,mul_one] at hu
    exact hu
end Atlas71.Physical
end
end

/- AtlasIsle71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
variable {σ K L : Type} [Field K] [Field L] [Algebra K L]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial σ L
variable {w : σ → ℕ} {s t n b p q : ℕ} {x : σ → K}
variable {f g : MvPolynomial σ K} {d a : σ →₀ ℕ}
variable {I : Ideal (MvPolynomial σ K)} {δ : MvPolynomial σ K →ₐ[K] L}
variable {u v : Finset σ} {i : σ}
def stays (u : Finset σ) (q : ℕ) (d : σ →₀ ℕ) := ∀ i ∈ u, q ∣ d i
def isle (u : Finset σ) (q : ℕ) : A →ₗ[K] A where
  toFun f := AddMonoidAlgebra.ofCoeff (Finsupp.filter (stays u q) f.coeff)
  map_add' f g := by
    ext d
    simp only [Finsupp.filter_apply,
      AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
    split <;> simp
  map_smul' c f := by
    ext d
    simp only [RingHom.id_apply,Finsupp.filter_apply,
      AddMonoidAlgebra.coeff_smul,Finsupp.smul_apply]
    split <;> simp
theorem isle_coeff (u : Finset σ) (q : ℕ) (f : A) (d : σ →₀ ℕ) :
    (isle u q f).coeff d = if stays u q d then f.coeff d else 0 := by
  simp [isle,Finsupp.filter_apply]
theorem isle_monomial (u : Finset σ) (q : ℕ) (d : σ →₀ ℕ) (c : K) :
    isle u q (monomial d c) = if stays u q d then monomial d c else 0 := by
  ext a
  rw [isle_coeff]
  by_cases h : d = a
  · subst a;split <;> simp
  · split_ifs <;> simp [coeff_monomial,h]
theorem isle_fix (h : ∀ d ∈ f.support, stays u q d) : isle u q f = f := by
  ext d;rw [isle_coeff]
  split
  · rfl
  next hd => exact (not_ne_iff.mp (mt mem_support_iff.mpr (mt (h d) hd))).symm
theorem isle_mem (h : d ∈ (isle u q f).support) : d ∈ f.support ∧ stays u q d := by
  rw [mem_support_iff,isle_coeff] at h
  split at h
  next hy => exact ⟨mem_support_iff.mpr h,hy⟩
  contradiction
theorem isle_sub (h : v ⊆ u) (hd : b ∣ q) (f : A) :
    isle u q (isle v b f) = isle u q f := by
  ext d;rw [isle_coeff,isle_coeff,isle_coeff]
  by_cases he : stays u q d
  · have hh : stays v b d := fun j hj => hd.trans (he _ (h hj))
    simp [he,hh]
  simp [he]
theorem isle_swap (u v : Finset σ) (q b : ℕ) (f : A) :
    isle u q (isle v b f) = isle v b (isle u q f) := by
  ext d;simp only [isle_coeff];split_ifs <;> rfl
theorem isle_join (u v : Finset σ) (q : ℕ) (f : A) :
    isle (u ∪ v) q f = isle u q (isle v q f) := by
  ext d;simp only [isle_coeff]
  have he : stays (u ∪ v) q d ↔ stays u q d ∧ stays v q d := by simp [stays];grind
  rw [he];split_ifs <;> tauto
omit [Algebra K L] in
theorem isle_map (φ : K →+* L) (u : Finset σ) (q : ℕ) (f : A) :
    isle u q (MvPolynomial.map φ f) = MvPolynomial.map φ (isle u q f) := by
  ext d;rw [isle_coeff,coeff_map,coeff_map,isle_coeff]
  split <;> simp
theorem isle_mul (h : stays u q a) (c : K) (f : A) :
    isle u q (monomial a c * f) = monomial a c * isle u q f := by
  induction f using MvPolynomial.induction_on' with
  | add f g hf hg => rw [mul_add,map_add,hf,hg,map_add,mul_add]
  | monomial d y =>
    have he : stays u q (a+d) ↔ stays u q d := by
      simp only [stays,Finsupp.add_apply]
      exact forall_congr' fun j => forall_congr' fun hj => ⟨fun ho => by simpa using Nat.dvd_sub ho (h _ hj),fun ho => Nat.dvd_add (h _ hj) ho⟩
    rw [monomial_mul_monomial,isle_monomial,isle_monomial,he]
    split <;> simp [monomial_mul_monomial]
theorem isle_C (u : Finset σ) (q : ℕ) (c : K) (f : A) :
    isle u q (C c * f) = C c * isle u q f := isle_mul (a:=0) (by simp [stays]) c f
theorem isle_pow (hp : 0 < p) [Fact p.Prime] [CharP K p]
    (u : Finset σ) (q : ℕ) (f : A) :
    isle u (p*q) (f^p) = (isle u q f)^p := by
  induction f using MvPolynomial.induction_on' with
  | add f g hf hg => rw [add_pow_char,map_add,hf,hg,map_add,add_pow_char]
  | monomial d c =>
    have he : stays u (p*q) (p • d) ↔ stays u q d := by
      simp [stays,Finsupp.smul_apply,smul_eq_mul,mul_dvd_mul_iff_left hp.ne']
    rw [monomial_pow,isle_monomial,isle_monomial,he]
    split <;> simp [monomial_pow,zero_pow hp.ne']
end Atlas71.Multi
end
end

/- AtlasReturn71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
variable {σ K L : Type} [Field K] [Field L] [Algebra K L]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial σ L
variable {w : σ → ℕ} {s t n b p q : ℕ} {x : σ → K}
variable {f g : MvPolynomial σ K} {d a : σ →₀ ℕ}
variable {I : Ideal (MvPolynomial σ K)} {δ : MvPolynomial σ K →ₐ[K] L}
variable {u v : Finset σ} {i : σ}
theorem isle_step (h : stays u q (Finsupp.single i b)) (f : A) :
    isle u q («X» i ^ b * f) = «X» i ^ b * isle u q f := by
  rw [ X_pow_eq_monomial,isle_mul h]
theorem isle_upper [Fact p.Prime] [CharP K p]
    (x : σ → K) (u : Finset σ) (n : ℕ) (i : σ) (f : A) :
    let b := if i ∈ u then p^n else 1
    isle u (p^n) ((around (-x) («X» i))^b * f) = (around (-x) («X» i))^b * isle u (p^n) f := by
  simp only [around,aeval_X,Pi.neg_apply]
  split
  next h =>
    have hs : stays u (p^n) (Finsupp.single i (p^n)) := by
      intro j _
      by_cases hh : i = j
      · subst j;simp
      simp [hh]
    rw [add_pow_char_pow,← map_pow,add_mul,map_add,isle_C,isle_step hs,add_mul]
  next h =>
    have hs : stays u (p^n) (Finsupp.single i 1) := by
      intro j hj
      have hh : i ≠ j := by rintro rfl; contradiction
      simp [hh]
    have he := isle_step hs f
    rw [pow_one] at he
    rw [pow_one,add_mul,map_add,isle_C,he,add_mul]
theorem isle_upper_mono [Fact p.Prime] [CharP K p] (x : σ → K) (c : K)
    (hi : (if i ∈ u then p^n else 1) ≤ d i) :
    aeval x (isle u (p^n) (around (-x) (monomial d c))) = 0 := by
  let b := if i ∈ u then p^n else 1
  have hp : 0 < b := by
    dsimp [b];split;exact pow_pos (Fact.out : Nat.Prime p).pos _;exact Nat.zero_lt_one
  have hd : Finsupp.single i b ≤ d := Finsupp.single_le_iff.mpr hi
  have he : monomial d c = «X» i^b*monomial (d - Finsupp.single i b) c := by
    rw [ X_pow_eq_monomial,monomial_mul_monomial,add_tsub_cancel_of_le hd,one_mul]
  rw [he,map_mul,map_pow,isle_upper x u n i,map_mul,map_pow]
  have hv : aeval x (around (-x) («X» i)) = 0 := by simp [around]
  rw [hv,zero_pow hp.ne',zero_mul]
variable [Fintype σ]
theorem breaks_bound (h : (q-1) * ∑ i ∈ v, w i < Finsupp.weight w d) :
    ∃ i, (if i ∈ v then q else 1) ≤ d i := by
  by_contra! hn
  rw [Finsupp.weight_apply,Finsupp.sum_fintype d _ (by simp)] at h
  apply h.not_ge
  rw [Finset.mul_sum]
  calc
    _ = ∑ j ∈ v, d j * w j := by
      symm
      apply sum_subset (subset_univ _)
      intro i _ hi
      have hu := hn i
      simp [hi] at hu
      simp [hu]
    _ ≤ _ := sum_le_sum fun i hi => Nat.mul_le_mul_right _ (by have := hn i;rw [ite_eq_left hi] at this;omega)
theorem WOrd.isle_zero [Fact p.Prime] [CharP K p] (h : WOrd w x f t)
    (hl : (p^n-1) * ∑ i ∈ v, w i < t) :
    aeval x (isle v (p^n) f) = 0 := by
  have he : around (-x) (around x f) = f := by simpa using around_around (-x) f
  rw [← he]
  rw [as_sum (around x f),map_sum,map_sum,map_sum]
  apply sum_eq_zero
  intro d hd
  obtain ⟨i,hi⟩ := breaks_bound (hl.trans_le (h d hd))
  exact isle_upper_mono x _ hi
theorem isle_high [Fact p.Prime] [CharP K p]
    (h : WOrd w (atImage δ) (original L f) t)
    (hl : (p^n-1) * ∑ i ∈ v, w i < t) :
    isle v (p^n) f ∈ RingHom.ker δ := by
  let : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have hh := WOrd.isle_zero h hl
  unfold original at hh
  rw [isle_map] at hh
  exact (image_eval δ _).symm.trans hh
end Atlas71.Multi
end
end

/- AtlasScrub71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
variable {σ K L : Type} [Field K] [Field L] [Algebra K L]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial σ L
variable {w : σ → ℕ} {s t n b p q : ℕ} {x : σ → K}
variable {f g : MvPolynomial σ K} {d a : σ →₀ ℕ}
variable {I : Ideal (MvPolynomial σ K)} {δ : MvPolynomial σ K →ₐ[K] L}
variable {u v : Finset σ} {i : σ}
def scrub (i : σ) (f : A) : ℕ → A
| 0 => f
| n+1 => MvPolynomial.X i * pderiv i (scrub i f n)
theorem scrub_coeff (i : σ) (f : A) (n : ℕ) (d : σ →₀ ℕ) :
    (scrub i f n).coeff d = f.coeff d * (d i : K)^n := by
  induction n with
  | zero => simp [scrub]
  | succ n ih => rw [scrub,x_partial,ih,pow_succ,mul_assoc]
theorem scrub_keep (h : ∀ d ∈ f.support, stays v p d) (i : σ) (n : ℕ) :
    ∀ d ∈ (scrub i f n).support, stays v p d := by
  intro d hd
  rw [mem_support_iff,scrub_coeff] at hd
  exact h _ (mem_support_iff.mpr (left_ne_zero_of_mul hd))
theorem scrub_isle [Fact p.Prime] [CharP K p] (i : σ) (f : A) :
    isle {i} p f = f - scrub i f (p-1) := by
  ext d
  rw [isle_coeff,coeff_sub,scrub_coeff]
  simp only [stays,mem_singleton,forall_eq]
  have hp := (Fact.out : Nat.Prime p)
  split
  next h =>
    rw [(CharP.cast_eq_zero_iff K p _).mpr h,zero_pow (show p-1 ≠ 0 by have := hp.one_lt;omega),mul_zero,sub_zero]
  next h =>
    have hc := mt (CharP.cast_eq_zero_iff K p _).mp h
    have he : (d i : K)^(p-1) = 1 := by
      apply mul_right_cancel₀ hc
      rw [← pow_succ,Nat.sub_add_cancel hp.pos,one_mul,← frobenius_def,map_natCast]
    rw [he,mul_one,sub_self]
theorem stays_diff [CharP K p] (h : ∀ d ∈ f.support, stays v p d) (hi : i ∈ v) :
    pderiv i f = 0 := by
  have he : MvPolynomial.X i * pderiv i f = 0 := by
    ext d
    rw [x_partial]
    by_cases hd : d ∈ f.support
    · simp [(CharP.cast_eq_zero_iff K p _).mpr (h d hd i hi)]
    simp [not_ne_iff.mp (mt mem_support_iff.mpr hd)]
  exact (mul_eq_zero.mp he).resolve_left (X_ne_zero _)
variable [Fintype σ] [IsAlgClosed K]
variable [Fact p.Prime] [CharP K p]
omit [Fact p.Prime] in
theorem Solves.scrub_mem (hw : ∀ j, 0 < w j) (h : Solves δ w u)
    (hd : u.card = dim (RingHom.ker δ)) (hf : f ∈ RingHom.ker δ)
    (hs : ∀ d ∈ f.support, stays uᶜ p d) (i : σ) (n : ℕ) :
    scrub i f n ∈ RingHom.ker δ := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    exact Ideal.mul_mem_left _ _ (h.rigid hw hd ih
      (fun j hj => by rw [stays_diff (scrub_keep hs i n) (mem_compl.mpr hj)];exact Ideal.zero_mem _) i)
theorem Solves.isle_mem (hw : ∀ j, 0 < w j) (h : Solves δ w u)
    (hd : u.card = dim (RingHom.ker δ)) (hf : f ∈ RingHom.ker δ)
    (hs : ∀ d ∈ f.support, stays uᶜ p d) (v : Finset σ) :
    isle v p f ∈ RingHom.ker δ := by
  induction v using Finset.induction_on with
  | empty =>
    rw [isle_fix (by simp [stays])]
    exact hf
  | @insert i v hi ih =>
    rw [← singleton_union,isle_join,scrub_isle]
    exact Ideal.sub_mem _ ih (h.scrub_mem hw hd ih
      (fun d hd => hs d (Atlas71.Multi.isle_mem hd).1) i (p-1) (p:=p))
theorem Solves.isle_all (hw : ∀ j, 0 < w j) (h : Solves δ w u)
    (hd : u.card = dim (RingHom.ker δ)) (hf : isle uᶜ (p^n) f ∈ RingHom.ker δ) :
    isle univ (p^n) f ∈ RingHom.ker δ := by
  induction n generalizing f with
  | zero =>
    rw [pow_zero,isle_fix (by simp [stays])] at hf ⊢
    exact hf
  | succ n ih =>
    rw [pow_succ'] at hf ⊢
    let g := isle univ p (isle uᶜ (p*p^n) f)
    have hs : ∀ d ∈ (isle uᶜ (p*p^n) f).support, stays uᶜ p d :=
      fun d hd j hj => dvd_trans (dvd_mul_right _ _) ((Atlas71.Multi.isle_mem hd).2 j hj)
    have hg : g ∈ RingHom.ker δ := h.isle_mem hw hd hf hs univ
    obtain ⟨z,hz⟩ := extract_power (p:=p) (f:=g) (fun i =>
      stays_diff (fun _ hd => (Atlas71.Multi.isle_mem hd).2) (mem_univ i))
    have h₁ : isle uᶜ (p*p^n) (z^p) = g := by
      rw [hz]
      apply isle_fix
      exact fun d hd => (Atlas71.Multi.isle_mem (Atlas71.Multi.isle_mem hd).1).2
    have he : isle univ (p*p^n) (z^p) = isle univ (p*p^n) f := by
      rw [hz]
      dsimp [g]
      rw [isle_sub (le_refl _) (dvd_mul_right _ _),isle_sub (subset_univ _) (dvd_refl _)]
    rw [isle_pow (Fact.out : Nat.Prime p).pos] at h₁
    have hu := ih (f:=z) ((RingHom.ker_isPrime δ).mem_of_pow_mem p (h₁.symm ▸ hg))
    rw [← he,isle_pow (Fact.out : Nat.Prime p).pos]
    exact Ideal.pow_mem_of_mem _ hu _ (Fact.out : Nat.Prime p).pos
end Atlas71.Multi
end
end

/- AtlasPin71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
variable {σ K L : Type} [Field K] [Field L] [Algebra K L]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial σ L
variable {w : σ → ℕ} {s t n b p q : ℕ} {x : σ → K}
variable {f g : MvPolynomial σ K} {d a : σ →₀ ℕ}
variable {I : Ideal (MvPolynomial σ K)} {δ : MvPolynomial σ K →ₐ[K] L}
variable {u v : Finset σ} {i : σ}
variable [Finite σ] {J : Ideal (MvPolynomial σ K)}
theorem pin_pow (hp : J.IsPrime) (hd : dim J = 0)
    (h : ∀ P : Ideal A, P.IsPrime → I ≤ P → P ≤ J → J ≤ P) :
    ∃ m : ℕ, 0 < m ∧ ∀ t : ℕ, J^m ≤ I ⊔ J^t := by
  induction I using WellFounded.induction (wellFounded_gt (α:=Ideal A)) with
  | h I ih =>
    by_cases hl : I ≤ J
    · by_cases hi : I.IsPrime
      · exact ⟨1,by decide,fun _ => by rw [pow_one];exact le_sup_of_le_left (h I hi le_rfl hl)⟩
      obtain ⟨g,hg,hf⟩ := split_ideal (ne_top_of_le_ne_top hp.ne_top hl) hi
      obtain ⟨a,ha,hu⟩ := ih _ hg (fun P hp hv => h P hp (hg.le.trans hv))
      obtain ⟨b,hb,hv⟩ := ih _ hf (fun P hp hw => h P hp (hf.le.trans hw))
      refine ⟨a+b,by omega,fun t => ?_⟩
      rw [pow_add]
      apply le_trans (mul_le_mul' (hu t) (hv t))
      rw [Ideal.sup_mul,Ideal.mul_sup,Ideal.sup_mul]
      refine sup_le (sup_le (sup_le (Ideal.mul_le_left.trans le_sup_left)
        (le_sup_of_le_left ?_)) (Ideal.mul_le_right.trans le_sup_right)) (Ideal.mul_le_left.trans le_sup_right)
      apply Ideal.span_singleton_mul_le_iff.mpr
      exact fun z hz => (mul_comm g z).symm ▸ Submodule.mem_colon_singleton.mp hz
    · have he : I ⊔ J = ⊤ := by
        by_contra ht
        have he := dim_strict hp (lt_of_le_not_ge le_sup_right (fun hh => hl (le_trans le_sup_left hh))) ht
        omega
      exact ⟨1,by decide,fun _ => by rw [Ideal.sup_pow_eq_top he];exact le_top⟩
theorem pin_finite (hd : dim J = 0) (n : ℕ) :
    Module.Finite K (A ⧸ (J^n)) := by
  let : Module.Finite K (A ⧸ J) := moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero hd
  let : Algebra.IsIntegral K (A ⧸ J) := Algebra.IsIntegral.of_finite K _
  apply Algebra.finite_iff_isIntegral_and_finiteType.mpr
  refine ⟨⟨fun x => ?_⟩,inferInstance⟩
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨P,hm,he⟩ := Algebra.IsIntegral.isIntegral (R:=K) (Ideal.Quotient.mkₐ K J y)
  change Polynomial.aeval (Ideal.Quotient.mkₐ K J y) P = 0 at he
  rw [Polynomial.aeval_algHom_apply,Ideal.Quotient.mkₐ_eq_mk,Ideal.Quotient.eq_zero_iff_mem] at he
  refine ⟨P^n,hm.pow _,?_⟩
  change Polynomial.aeval (Ideal.Quotient.mkₐ K (J^n) y) (P^n) = 0
  rw [Polynomial.aeval_algHom_apply,map_pow,Ideal.Quotient.mkₐ_eq_mk,Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.pow_mem_pow he _
omit [Finite σ] in
theorem pin_bound [Module.Finite K (A ⧸ I)] (α β : (σ →₀ ℕ) → ℕ) :
    ∃ m : ℕ, ∀ f : A, ∃ g : A, f-g ∈ I ∧ wt α g ≤ m ∧ wt β g ≤ m := by
  let φ := (Ideal.Quotient.mkₐ K I).toLinearMap
  obtain ⟨l,hl⟩ := LinearMap.exists_rightInverse_of_surjective φ
    (LinearMap.range_eq_top.mpr (show Function.Surjective φ from Ideal.Quotient.mk_surjective))
  obtain ⟨a,_,ha⟩ := wt_max (LinearMap.range l) α
  obtain ⟨b,_,hb⟩ := wt_max (LinearMap.range l) β
  refine ⟨max (wt α a) (wt β b),fun f => ⟨l (φ f),?_,(ha _ ⟨_,rfl⟩).trans (le_max_left _ _),
    (hb _ ⟨_,rfl⟩).trans (le_max_right _ _)⟩⟩
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change φ (f - _) = 0
  rw [map_sub,← LinearMap.comp_apply,hl,LinearMap.id_apply,sub_self]
end Atlas71.Multi
end
end

/- AtlasExtend71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
variable {σ K L : Type} [Field K] [Field L] [Algebra K L]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial σ L
variable {w : σ → ℕ} {s t n b p q : ℕ} {x : σ → K}
variable {f g : MvPolynomial σ K} {d a : σ →₀ ℕ}
variable {I : Ideal (MvPolynomial σ K)} {δ : MvPolynomial σ K →ₐ[K] L}
variable {u v : Finset σ} {i : σ}
variable {J H : Ideal (MvPolynomial σ K)} {α β : (σ →₀ ℕ) → ℕ} {D W k m : ℕ}
theorem wt_sum (hf : wt α f ≤ n) (hg : wt α g ≤ n) : wt α (f+g) ≤ n := by
  unfold wt at *
  rw [Finset.sup_le_iff] at hf hg ⊢
  intro d hd
  rcases mem_union.mp (support_add hd) with h|h
  · exact hf d h
  exact hg d h
theorem wt_product (h : ∀ a b, α (a+b) = α a + α b) (hf : wt α f ≤ n) (hg : wt α g ≤ m) :
    wt α (f*g) ≤ n+m := by
  unfold wt at *
  rw [Finset.sup_le_iff] at hf hg ⊢
  intro d hd
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp (support_mul _ _ hd)
  rw [h];exact Nat.add_le_add (hf _ ha) (hg _ hb)
def covered (α β : (σ →₀ ℕ) → ℕ) (D W : ℕ) (I : Ideal A) (f : A) :=
  ∃ g : A, f-g ∈ I ∧ wt α g ≤ D ∧ wt β g ≤ W
theorem covered.free (h : f ∈ I) : covered α β D W I f := ⟨0,by simpa,by simp [wt],by simp [wt]⟩
theorem covered.add (h : covered α β D W I f) (h' : covered α β D W I g) :
    covered α β D W I (f+g) := by
  obtain ⟨x,hx,h₁,h₂⟩ := h
  obtain ⟨y,hy,h₃,h₄⟩ := h'
  exact ⟨x+y,by rw [add_sub_add_comm];exact I.add_mem hx hy,wt_sum h₁ h₃,wt_sum h₂ h₄⟩
variable {S : Set (MvPolynomial σ K)}
theorem covered.step (ha : ∀ a b, α (a+b) = α a + α b) (hb : ∀ a b, β (a+b) = β a + β b)
    (hs : ∀ f ∈ S, wt α f ≤ D ∧ wt β f ≤ W)
    (h : ∀ g : A, covered α β n m (I ⊔ H) g) (hf : f ∈ Ideal.span S) :
    ∀ a : A, covered α β (D+n) (W+m) (Ideal.span S * I ⊔ H) (a*f) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    intro a
    obtain ⟨g,hg,h₁,h₂⟩ := h a
    obtain ⟨x,hx,y,hy,he⟩ := Submodule.mem_sup.mp hg
    refine ⟨f*g,?_,wt_product ha (hs f hf).1 h₁,wt_product hb (hs f hf).2 h₂⟩
    rw [mul_comm a,← mul_sub,← he,mul_add]
    exact Submodule.add_mem_sup (Ideal.mul_mem_mul (Ideal.subset_span hf) hx) (H.mul_mem_left _ hy)
  | zero => intro a;rw [mul_zero];exact covered.free (Ideal.zero_mem _)
  | add f g _ _ hf hg =>
    intro a
    rw [mul_add];exact (hf a).add (hg a)
  | smul a f _ hf =>
    intro b
    rw [smul_eq_mul,← mul_assoc];exact hf _
theorem lift_pin [Finite σ] (ha : ∀ a b, α (a+b) = α a + α b)
    (hb : ∀ a b, β (a+b) = β a + β b)
    (hs : ∀ f ∈ S, wt α f ≤ D ∧ wt β f ≤ W)
    (hp : J.IsPrime) (hd : dim J = 0) (h : ∀ P : Ideal A, P.IsPrime → Ideal.span S ≤ P → P ≤ J → J ≤ P) :
    ∃ m : ℕ, ∀ k n : ℕ, ∀ f : A,
      covered α β (k*D+m) (k*W+m) ((Ideal.span S)^k ⊔ J^n) f := by
  obtain ⟨t,_,ht⟩ := pin_pow hp hd h
  let := pin_finite hd t
  obtain ⟨m,hm⟩ := pin_bound (I:=J^t) α β
  refine ⟨m,?_⟩
  intro k n
  induction k with
  | zero =>
    intro f
    apply covered.free
    simp
  | succ k ih =>
    intro f
    obtain ⟨g,hg,h₁,h₂⟩ := hm f
    obtain ⟨x,hx,y,hy,he⟩ := Submodule.mem_sup.mp (ht n hg)
    have hx' := covered.step (I:=(Ideal.span S)^k) (H:=J^n) ha hb hs ih hx 1
    rw [one_mul,← pow_succ',show D+(k*D+m) = (k+1)*D+m by ring,show W+(k*W+m)=(k+1)*W+m by ring] at hx'
    have hg' : covered α β ((k+1)*D+m) ((k+1)*W+m) ((Ideal.span S)^(k+1) ⊔ J^n) g :=
      ⟨g,by simp,by omega,by omega⟩
    rw [show f = x+y+g by rw [he,sub_add_cancel]]
    exact (hx'.add (covered.free (Ideal.mem_sup_right hy))).add hg'
end Atlas71.Multi
end
end

/- AtlasBundle71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
variable {σ K L : Type} [Field K] [Field L] [Algebra K L]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial σ L
variable {w : σ → ℕ} {s t n b p q : ℕ} {x : σ → K}
variable {f g : MvPolynomial σ K} {d a : σ →₀ ℕ}
variable {I : Ideal (MvPolynomial σ K)} {δ : MvPolynomial σ K →ₐ[K] L}
variable {u v : Finset σ} {i : σ}
variable {J H : Ideal (MvPolynomial σ K)} {α β : (σ →₀ ℕ) → ℕ} {D W k m : ℕ}
variable [Fintype σ]
theorem root_isle [IsAlgClosed K] [Fact p.Prime] [CharP K p]
    (n : ℕ) (f : A) : ∃ z : A, z^(p^n) = isle univ (p^n) f := by
  let q := p^n
  have hq : 0 < q := pow_pos (Fact.out : Nat.Prime p).pos _
  induction f using MvPolynomial.induction_on' with
  | add f g hf hg =>
    obtain ⟨x,hx⟩ := hf
    obtain ⟨y,hy⟩ := hg
    exact ⟨x+y,by rw [add_pow_char_pow,hx,hy,map_add]⟩
  | monomial d c =>
    rw [isle_monomial]
    split
    next h =>
      obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq c hq
      let a : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j => d j / q
      have ha : q • a = d := by
        ext i
        rw [Finsupp.smul_apply,smul_eq_mul];exact Nat.mul_div_cancel' (h i (mem_univ i))
      exact ⟨monomial a x,by rw [monomial_pow,show p^n = q from rfl,ha,hx]⟩
    exact ⟨0,zero_pow hq.ne'⟩
theorem isle_root [Fact p.Prime] [CharP K p] (n : ℕ) (f : A) :
    isle univ (p^n) (f^(p^n)) = f^(p^n) := by
  induction n with
  | zero => rw [pow_zero,isle_fix (by simp [stays])]
  | succ n ih =>
    have he := isle_pow (Fact.out : Nat.Prime p).pos univ (p^n) (f^(p^n))
    rw [ih,← pow_mul,← pow_succ,← pow_succ'] at he
    exact he
theorem wt_isle_le (hf : wt α f < q*(D+1)) (ha : ∀ a b, α (a+b) = α a + α b)
    (h : g^q = isle univ q f) : wt α g ≤ D := by
  by_cases hg : g = 0
  · simp [hg,wt]
  have hv : wt α (isle univ q f) ≤ wt α f := by
    exact Finset.sup_le (fun d hd => Finset.le_sup (f:=α) (isle_mem hd).1)
  rw [← h,wt_pow ha hg] at hv
  exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left (hv.trans_lt hf))
theorem Solves.extract [IsAlgClosed K] [Fact p.Prime] [CharP K p]
    (hw : ∀ j, 0 < w j) (h : Solves δ w u)
    (hd : u.card = dim (RingHom.ker δ))
    (ha : ∀ a b, α (a+b) = α a + α b) (hb : ∀ a b, β (a+b) = β a + β b)
    (hf : WOrd w (atImage δ) (original L (f^(p^n)-g)) t)
    (hl : (p^n-1) * ∑ i ∈ uᶜ, w i < t)
    (hα : wt α g < p^n*(D+1)) (hβ : wt β g < p^n*(W+1)) :
    covered α β D W (RingHom.ker δ) f := by
  obtain ⟨z,hz⟩ := root_isle (p:=p) n g
  refine ⟨z,?_,wt_isle_le hα ha hz,wt_isle_le hβ hb hz⟩
  have hh := h.isle_all hw hd (isle_high hf hl)
  rw [map_sub,isle_root,← hz,← sub_pow_char_pow] at hh
  exact (RingHom.ker_isPrime δ).mem_of_pow_mem _ hh
end Atlas71.Multi
end
end

/- AtlasBridgeOrder71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
variable {σ K L : Type} [Field K] [Field L] [Algebra K L]
local notation "A" => MvPolynomial σ K
local notation "Gm" => MvPolynomial σ L
variable {w : σ → ℕ} {s t n b p q : ℕ} {x : σ → K}
variable {f g : MvPolynomial σ K} {d a : σ →₀ ℕ}
variable {I : Ideal (MvPolynomial σ K)} {δ : MvPolynomial σ K →ₐ[K] L}
variable {u v : Finset σ} {i : σ}
variable {J H : Ideal (MvPolynomial σ K)} {α β : (σ →₀ ℕ) → ℕ} {D W k m : ℕ}
variable {τ F : Type} [Field F] [Algebra K F]
local notation "B" => MvPolynomial τ F
variable {π : MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable {P Q : Ideal (MvPolynomial τ F)}
variable {ρ : MvPolynomial σ K →+* MvPolynomial σ L}
variable {y z : MvPolynomial τ F}
theorem order_product (hc : ChartAt π.toRingHom ρ P) (s t : ℕ) :
    orderIdeal π.toRingHom ρ hc s * orderIdeal π.toRingHom ρ hc t ≤
    orderIdeal π.toRingHom ρ hc (s+t) := by
  apply Ideal.mul_le.mpr
  rintro x ⟨a,b,⟨ha,hb⟩,hx⟩ y ⟨c,d,⟨hc',hd⟩,hy⟩
  refine ⟨a*c,b*d,⟨?_,rep_mul hb hd⟩,?_⟩
  · rw [map_mul,ha,hc',map_mul];ring
  rw [thick_at_zero] at hx hy ⊢
  rw [map_mul,pow_add]
  exact Ideal.mul_mem_mul hx hy
theorem order_power (hc : ChartAt π.toRingHom ρ P)
    (h : Q ≤ orderIdeal π.toRingHom ρ hc t) (k : ℕ) :
    Q^k ≤ orderIdeal π.toRingHom ρ hc (k*t) := by
  induction k with
  | zero =>
    intro x _
    obtain ⟨a,b,hb⟩ := hc.cover x
    exact ⟨a,b,hb,by rw [zero_mul,thick_at_zero,pow_zero,Ideal.one_eq_top];trivial⟩
  | succ k ih =>
    rw [Nat.succ_mul,pow_succ]
    exact le_trans (mul_le_mul' ih h) (order_product hc _ _)
theorem order_depth (hc : ChartAt π.toRingHom ρ P) (k : ℕ) :
    P^k ≤ orderIdeal π.toRingHom ρ hc k := by
  suffices P ≤ orderIdeal π.toRingHom ρ hc 1 by simpa using order_power hc this k
  intro x hx
  obtain ⟨a,b,hb⟩ := hc.cover x
  exact ⟨a,b,hb,(hc.atPoint _).mp (by rw [hb.1];exact P.mul_mem_right _ hx)⟩
variable [Fintype σ]
theorem order_back (hπ : Restriction π) (hw : ∀ i, 0 < w i)
    (hc : ChartAt π.toRingHom (branch δ w) P)
    (h : π f ∈ orderIdeal π.toRingHom (branch δ w) hc t) :
    WOrd w (atImage δ) (original L f) t := by
  by_cases hf : f = 0
  · rw [hf,map_zero];exact WOrd.zero _ _ _
  obtain ⟨a,b,⟨ha,hb⟩,hh⟩ := h
  have he : a = f*b := hπ.1 (by rw [map_mul];exact ha)
  have hu := (branch_first hw).not.mp hb
  have hv : b ≠ 0 := by rintro rfl;exact hu (map_zero _)
  rw [he,branch_cost hw (mul_ne_zero hf hv),orderAt_mul _ _ hf hv,orderAt_off w hu,add_zero] at hh
  exact (orderAt_iff hf).mp hh
variable {N : Net K σ}
theorem Net.order_image (N : Net K σ) [CharP L p] (hc : ChartAt π.toRingHom (branch δ N.w) P)
    (hv : N.Valid p) (ht : t ≤ N.T) :
    Ideal.span (π '' (N.V t : Set A)) ≤ orderIdeal π.toRingHom (branch δ N.w) hc
      (t-N.top (RingHom.ker δ)) := by
  apply Ideal.span_le.mpr
  rintro _ ⟨x,hx,rfl⟩
  exact chart_direct π.toRingHom ((branch_thick N.bound).mpr (N.order δ hv ht hx))
omit [Fintype σ] in
theorem Restriction.eq_le (hπ : Restriction π) (h : P.comap π ≤ Q.comap π) : P ≤ Q := by
  intro x hx
  obtain ⟨a,b,he,hu⟩ := hπ.2 x
  apply (Ideal.unit_mul_mem_iff_mem _ hu).mp
  rw [mul_comm,← he]
  exact h (show π a ∈ P from he.symm ▸ P.mul_mem_right _ hx)
theorem Net.pinned (N : Net K σ) (hπ : Restriction π)
    (hi : ∀ M : Ideal A, M.IsPrime → M < P.comap π → t ≤ N.top M)
    (Q : Ideal B) (hq : Q.IsPrime) (hx : Ideal.span (π '' (N.V t : Set A)) ≤ Q)
    (hy : Q ≤ P) : P ≤ Q := by
  apply hπ.eq_le
  by_contra hn
  have hh := hi _ (hq.comap π) (lt_of_le_not_ge (Ideal.comap_mono hy) hn)
  obtain ⟨x,hx',hh'⟩ := N.witness hq hh
  exact hh' (hx (Ideal.subset_span ⟨_,hx',rfl⟩))
end Atlas71.Multi
end
end
end Twice
