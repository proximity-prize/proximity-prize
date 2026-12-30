import ProximityPrize.SubmissionLower.Sky022
import ProximityPrize.SubmissionLower.LegacyPart181
import ProximityPrize.SubmissionLower.Sky030
import ProximityPrize.SubmissionLower.Sky001

set_option linter.all false
set_option Elab.async false

section UnitSky031
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option autoImplicit false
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
    Weigh (s.net g w t) (3*h*a) (3*h*b) := by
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
end UnitSky031

section UnitSky032
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasPaneWeight71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
def multiplier (axis : Bool) (E : ℚ) : ℚ := if axis then E else 1
structure ScaleEq (G C : ℕ) (E : ℚ) : Prop where
  pos : 0 < C
  large : 0 < E
  ratio : (G:ℚ) = E*C
theorem ScaleEq.fac (hs : ScaleEq G C E) : 0 < Atlas71.Physical.factor C :=
  mul_pos (Nat.cast_pos.mpr hs.pos) (by norm_num)
theorem ScaleEq.mass (hs : ScaleEq G C E) (axis : Bool) :
    multiplier axis E * (normal2 axis G C:ℚ) = E*C^2 := by
  cases axis <;> simp [multiplier,normal2,hs.ratio,pow_two,mul_assoc]
theorem ScaleEq.norm (hs : ScaleEq G C E) (axis : Bool) (m x : ℚ) :
    multiplier axis E*x/(E*Dual.V) * m / (Atlas71.Physical.factor C)^2 * normal2 axis G C =
      x * m / (Dual.V*88024^2) := by
  have hc : (0:ℚ) < C := Nat.cast_pos.mpr hs.pos
  have := hs.large
  calc
    _ = multiplier axis E * (normal2 axis G C:ℚ) * x * m / (E*Dual.V*(Atlas71.Physical.factor C)^2) := by ring
    _ = _ := by rw [hs.mass,Atlas71.Physical.factor];field_simp
theorem base_mass : (spaceMass 3 (rest orderBoth limits):ℚ) = Dual.V * 88024^3 := by
  norm_num [spaceMass,Dual.V,Nat.factorial]
theorem degree_jet (hs : ScaleEq G C E) (hp : Parent P axis) :
    multiplier axis E*degreeG P / (E*Dual.V) * (spaceMass 3 (rest orderBoth limits):ℚ) /
      (Atlas71.Physical.factor C)^2 * normal2 axis G C = deg (P.map (generic slots Ω)) baseBox := by
  rw [hs.norm,base_mass,degree_base hp,Dual.V]
  ring
theorem degreeG_nn (hp : Parent P axis) : 0 ≤ degreeG P :=
  div_nonneg (mixed_nonneg (seeds_proper.cons jet_good) hp.size.le) (by norm_num)
theorem mult_pos (he : 0 < E) (axis : Bool) : 0 < multiplier axis E := by
  cases axis <;> simp [multiplier,he]
namespace Pane
variable (p : Pane)
def surfQ (E : ℚ) (P : Ideal R) := (p.surf P + p.β*surfaceN P) / (4*p.β*Dual.V*E)
def lineQ (E : ℚ) (P : Ideal R) := p.count P / (4*p.β*Dual.V*E^2)
def actual (E : ℚ) (axis : Bool) (P : Ideal R) := multiplier axis E * p.H P
theorem actual_nn (he : 0 < E) (hp : Parent P axis) : 0 ≤ p.actual E axis P := by
  have hI : 0 ≤ p.I P := div_nonneg
    (mixed_nonneg ((repeat_pair jet_good p.gu).cons jet_good) hp.size.le) (by norm_num)
  exact mul_nonneg (mult_pos he axis).le (add_nonneg (div_nonneg (degreeG_nn hp) (by norm_num))
    (div_nonneg hI (mul_pos (by norm_num) p.β_pos).le))
theorem surf_nn (hp : Surface P) : 0 ≤ p.surf P :=
  div_nonneg (mixed_nonneg (repeat_pair jet_good p.gu) hp.size.le) (by norm_num)
theorem surfQ_nn (he : 0 < E) (hp : Surface P) : 0 ≤ p.surfQ E P := by
  have hn : 0 ≤ surfaceN P := mixed_nonneg seeds_proper hp.size.le
  have := p.β_pos
  have := Dual.V_pos
  exact div_nonneg (add_nonneg (p.surf_nn hp) (mul_nonneg p.β_pos.le hn)) (by positivity)
theorem lineQ_nn (he : 0 < E) (hp : Line P) : 0 ≤ p.lineQ E P := by
  have := p.β_pos
  have := Dual.V_pos
  exact div_nonneg (mixed_nonneg (l:=[p.u]) (by simpa [ProperList] using p.gu) hp.size.le) (by positivity)
theorem weight_parent (hs : ScaleEq G C E) (hp : Parent P axis) :
    p.actual E axis P / (E*Dual.V) * p.W / (Atlas71.Physical.factor C)^2 * normal2 axis G C =
      deg (p.image P) p.D := by
  rw [actual,hs.norm,p.W_expr,p.degree_H hp,Dual.V]
  ring
theorem weight_surf (hs : ScaleEq G C E) (hp : Surface P) :
    p.surfQ E P * p.W / (Atlas71.Physical.factor C)^3 * (C*C*G:ℕ) = deg (p.image P) p.D := by
  rw [surfQ,p.W_expr,p.degree_surf hp,Atlas71.Physical.factor]
  push_cast
  rw [hs.ratio]
  have hc : (0:ℚ) < C := Nat.cast_pos.mpr hs.pos
  have := hs.large
  have := p.β_pos
  have := Dual.V_pos
  field_simp
theorem weight_line (hs : ScaleEq G C E) (hp : Line P) :
    p.lineQ E P * p.W / (Atlas71.Physical.factor C)^4 * (C*C*G^2:ℕ) = deg (p.image P) p.D := by
  rw [lineQ,p.W_expr,p.degree_line hp,Atlas71.Physical.factor]
  push_cast
  rw [hs.ratio]
  have hc : (0:ℚ) < C := Nat.cast_pos.mpr hs.pos
  have := hs.large
  have := p.β_pos
  have := Dual.V_pos
  field_simp
end Pane
end Iris71.Geo
end
end

/- AtlasTicks71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
def age (N : Net Ω (Fin 5)) (C : ℕ) (P : Ideal R) := (N.top P:ℚ)/unitC C
def Over (N : Net Ω (Fin 5)) (C : ℕ) (P : Ideal R) (d : ℕ) (t : ℚ) : Prop :=
  ∀ J : Ideal R, J.IsPrime → J < P → dim J = d → t ≤ age N C J
def Early (N : Net Ω (Fin 5)) (C : ℕ) (P : Ideal R) (z s x : ℚ) :=
  age N C P ≤ x ∧ Over N C P 4 (z+s)
def Later (N : Net Ω (Fin 5)) (C : ℕ) (P : Ideal R) (k : ℕ) (z s b r : ℚ) :=
  age N C P ≤ baseTime z b k ∧ Over N C P 4 (z+s) ∧ Over N C P 3 (z+r) ∧ Over N C P 2 z
def Child (P : Ideal R) (k : ℕ) := (k = 0 ∧ Line P) ∨ (k = 1 ∧ Surface P)
theorem Child.prime (h : Child P k) : P.IsPrime := h.elim (fun hl => hl.2.prime) (fun hs => hs.2.prime)
theorem Child.size (h : Child P k) : dim P = k + 1 := by
  rcases h with ⟨rfl,hl⟩|⟨rfl,hs⟩
  · exact hl.size
  · exact hs.size
theorem Child.small (h : Child P k) : k ≤ 1 := by
  rcases h with ⟨rfl,hl⟩|⟨rfl,hs⟩ <;> decide
theorem Child.light (h : Child P k) : TwoLight P := h.elim (fun hl => hl.2.light) (fun hs => hs.2.light)
namespace Pane
variable (p : Pane) {M : Ideal (MvPolynomial (Fin 4) (Generic 1))}
theorem direct : Restriction p.π := restricted p.e Ω
theorem child_ind (h : Child P k) : independent p.e P :=
  h.elim (fun hl => p.line hl.2) (fun hs => p.ind hs.2.prime hs.2.seeds)
theorem shift (hm : M.IsPrime) : dim (M.comap p.π) = dim M + 1 := by
  have h := project_dimension (fraction_model Ω (Fin 1)) (generic_right p.e Ω)
    (fun i => ⟨p.e (.inl i),generic_left p.e Ω i⟩) hm (parameter_trdeg Ω (Fin 1))
  rw [Fintype.card_fin,Nat.add_comm] at h
  exact h
theorem compare (hp : P.IsPrime) (hi : independent p.e P) (hj : J.IsPrime)
    (hj' : independent p.e J) (h : p.image P ≤ p.image J) : P ≤ J := by
  have he := Ideal.comap_mono (f:=p.π) h
  rwa [p.center hp hi,p.center hj hj'] at he
theorem lift_strict (hp : P.IsPrime) (hi : independent p.e P) (h : M < p.image P) :
    M.comap p.π < P := by
  conv_rhs => rw [← p.center hp hi]
  exact lt_of_le_not_ge (Ideal.comap_mono h.le) (fun he => h.not_ge (p.direct.eq_le he))
theorem height_eq (hp : P.IsPrime) (hi : independent p.e P) :
    height N p.π (unitC C) (p.image P) = age N C P := by
  rw [height,p.center hp hi]; rfl
theorem depth_parent (hp : Parent P axis) (ht : Early N C P z s x)
    (a : ℚ) (hm : M.IsPrime) (h : M < p.image P) (hd : dim M < 4) :
    parentFloor a z s (dim M) ≤ height N p.π (unitC C) M := by
  have hl := p.lift_strict hp.prime (p.ind hp.prime hp.seeds) h
  have hh := dim_strict (hm.comap p.π) hl hp.prime.ne_top
  rw [hp.size,p.shift hm] at hh
  have he : dim M = 3 := by omega
  rw [he]
  exact ht.2 _ (hm.comap _) hl (by rw [p.shift hm,he])
theorem depth_child (hp : Child P k) (ht : Later N C P k z s b r)
    (a : ℚ) (hm : M.IsPrime) (h : M < p.image P) (hd : dim M < 4) :
    childFloor a z s r (dim M) ≤ height N p.π (unitC C) M := by
  have hl := p.lift_strict hp.prime (p.child_ind hp) h
  have hh := dim_strict (hm.comap p.π) hl hp.prime.ne_top
  rw [hp.size,p.shift hm] at hh
  have h₀ : 1 ≤ dim M := by omega
  interval_cases he : dim M
  · exact ht.2.2.2 _ (hm.comap _) hl (by rw [p.shift hm,he])
  · exact ht.2.2.1 _ (hm.comap _) hl (by rw [p.shift hm,he])
  · exact ht.2.1 _ (hm.comap _) hl (by rw [p.shift hm,he])
end Pane
end Iris71.Geo
end
end

/- AtlasPaneSites71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
namespace Pane
variable (p : Pane)
def cost (E : ℚ) (P : Ideal R) (k : ℕ) := if k = 0 then p.lineQ E P else p.surfQ E P
def scaleChild (G C k : ℕ) := C*C*G^(2-k)
theorem parent_probe (q : Weigh N G C) (hp : Parent P axis) :
    ∃ Q : Probe N p.π (p.image P) 4 (normal2 axis G C), Accounts Q 1 := by
  have hi := p.ind hp.prime hp.seeds
  apply q.parent p.direct (p.prime hp.prime hi) _ _ rfl
  · rw [p.center hp.prime hi]; exact hp
  · rw [p.center hp.prime hi]; exact p.dimension hp.prime hi
theorem child_probe (q : Weigh N G C) (hp : Child P k) :
    ∃ Q : Probe N p.π (p.image P) 4 (scaleChild G C k), Accounts Q 1 := by
  have hi := p.child_ind hp
  have hc := p.center hp.prime hi
  have h := q.two p.direct (p.prime hp.prime hi) (by rw [hc];exact hp.light)
    (by rw [hc,hp.size];have := hp.small;omega)
    (r:=1) (by rw [hc];exact p.dimension hp.prime hi) (n:=4) rfl
  rw [hc,hp.size,show 3-(k+1) = 2-k by omega] at h
  exact h
theorem child_nonneg (hs : 0 < E) (hp : Child P k) : 0 ≤ p.cost E P k := by
  rcases hp with ⟨rfl,h⟩|⟨rfl,h⟩
  · exact p.lineQ_nn hs h
  · exact p.surfQ_nn hs h
theorem weight_child (hs : ScaleEq G C E) (hp : Child P k) :
    p.cost E P k * p.W / (unitC C)^(4-k) * scaleChild G C k = deg (p.image P) p.D := by
  rcases hp with ⟨rfl,h⟩|⟨rfl,h⟩
  · exact p.weight_line hs h
  · rw [scaleChild,show 2-1=1 by decide,pow_one]
    exact p.weight_surf hs h
theorem site_parent (q : Weigh N G C) (hs : ScaleEq G C E) (hp : Parent P axis)
    (ht : Early N C P z s x) (a : ℚ) :
    Site N p.π p.D (unitC C) p.W 4 (p.image P) x (p.actual E axis P/(E*Dual.V)) 2
      (parentFloor a z s) := by
  have hi := p.ind hp.prime hp.seeds
  obtain ⟨Q,hQ⟩ := p.parent_probe q hp
  exact ⟨Nat.succ.inj ((p.dimension hp.prime hi).trans hp.size),
    div_nonneg (p.actual_nn hs.large hp) (mul_pos hs.large Dual.V_pos).le,
    ⟨_,⟨Q⟩,(p.weight_parent hs hp).le⟩,
    (p.height_eq hp.prime hi).le.trans ht.1,fun _ => p.depth_parent hp ht a⟩
theorem site_child (q : Weigh N G C) (hs : ScaleEq G C E) (hp : Child P k)
    (ht : Later N C P k z s b r) (a : ℚ) :
    Site N p.π p.D (unitC C) p.W 4 (p.image P) (baseTime z b k) (p.cost E P k) k
      (childFloor a z s r) := by
  have hi := p.child_ind hp
  obtain ⟨Q,hQ⟩ := p.child_probe q hp
  exact ⟨Nat.succ.inj ((p.dimension hp.prime hi).trans hp.size),p.child_nonneg hs.large hp,
    ⟨_,⟨Q⟩,(p.weight_child hs hp).le⟩,
    (p.height_eq hp.prime hi).le.trans ht.1,fun _ => p.depth_child hp ht a⟩
theorem parent_mass (q : Weigh N G C) (hp : Parent P axis) (hj : Child J k) (h : P ≤ J)
    {Q : Probe N p.π (p.image J) 4 l} (hq : Accounts Q 1) :
    (normal2 axis G C:ℚ) ≤ Q.T.mass 2 (p.image P) := by
  have hi := p.ind hp.prime hp.seeds
  have hc := p.center hp.prime hi
  have hd := Nat.succ.inj ((p.dimension hp.prime hi).trans hp.size)
  change dim (p.image P) = 2 at hd
  have hr := hq (p.image P) (p.prime hp.prime hi) (Ideal.map_mono h)
    (by rw [hc,hd,hp.size]) (by omega)
  rw [hc,hd] at hr
  exact hr _ (q.floor hp)
end Pane
end Iris71.Geo
end
end

/- AtlasFactors71 -/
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
variable {n b r : ℕ}
variable {c p : ℕ} {u : Finset σ}
variable [Fintype τ] [Infinite F] {κ : Type} [Fintype κ]
variable (E : (Fin 3 ⊕ κ) ≃ τ) {D : Submodule F (MvPolynomial τ F)}
theorem van_unit (N : Net K σ) (I : Ideal A) (hu : IsUnit f) : van N I f = 0 := by
  by_cases hp : I.IsPrime
  · exact Nat.eq_zero_of_not_pos fun hh =>
      hp.ne_top (Ideal.eq_top_of_isUnit_mem _ ((van_pos N hp hu.ne_zero).mp hh) hu)
  simp [van,hp]
theorem make_factors (N : Net K σ) (hp : Restriction π) (hD : Good D)
    (hd : dim (⊥ : Ideal B) ≤ n+1) (hf : f ≠ 0) :
    ∃ (k : ℕ) (q : ℕ → A), (∀ i < k, Prime (q i) ∧ q i ∣ f) ∧
      (∑ i ∈ range k, price E D n (π (q i))) ≤ price E D n (π f) ∧
      ∀ I, (∑ i ∈ range k, van N I (q i)) = van N I f := by
  induction f using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hf rfl).elim
  | h₂ a ha =>
    exact ⟨0,fun _ => 1,by simp,by rw [sum_range_zero];exact price_nonneg E hD hd _,
      fun I => by rw [sum_range_zero,van_unit _ _ ha]⟩
  | h₃ a p ha hpr ih =>
    obtain ⟨k,q,hq,hm,hv⟩ := ih ha
    let g := Function.update q k p
    have he : g k = p := Function.update_self _ _ _
    have hl {i : ℕ} (hi : i < k) : g i = q i := Function.update_of_ne hi.ne _ _
    refine ⟨k+1,g,?_,?_,?_⟩
    · intro i hi
      rcases Nat.lt_succ_iff.mp hi |>.eq_or_lt with rfl | hu
      · rw [he];exact ⟨hpr,dvd_mul_right _ _⟩
      rw [hl hu]
      exact ⟨(hq i hu).1,(hq i hu).2.trans (dvd_mul_left _ _)⟩
    · rw [sum_range_succ,he,map_mul,add_comm]
      refine (add_le_add le_rfl (le_trans (le_of_eq ?_) hm)).trans
        (price_add E D hD hd ((map_ne_zero_iff π hp.1).mpr hpr.ne_zero)
          ((map_ne_zero_iff π hp.1).mpr ha))
      exact sum_congr rfl fun i hi => by rw [hl (mem_range.mp hi)]
    intro I
    rw [sum_range_succ,he,van_mul _ _ hpr.ne_zero ha,add_comm,← hv I]
    congr 1
    exact sum_congr rfl fun i hi => by rw [hl (mem_range.mp hi)]
theorem price_dvd (hD : Good D) (hd : dim (⊥ : Ideal B) ≤ n+1) (hx : x ≠ 0) (hy : y ∣ x) :
    price E D n y ≤ price E D n x :=
  mixed_mono (ProperList.replicate hD n) (by simpa using hd) (envelope_good E _)
    (envelope_good E _) (envelope_dvd E hy hx)
theorem Restriction.clear (hp : Restriction π) (hx : x ≠ 0) :
    ∃ (f : A) (y : B), f ≠ 0 ∧ π f = x*y ∧ π f ∣ x := by
  obtain ⟨f,g,he,hg⟩ := hp.2 x
  refine ⟨f,π g,?_,he,?_⟩
  · exact (map_ne_zero_iff π hp.1).mp (by rw [he];exact mul_ne_zero hx hg.ne_zero)
  rw [he]
  exact (mul_dvd_mul_left x (hg.dvd : π g ∣ 1)).trans (by rw [mul_one])
end Atlas71.Multi
end
end

/- AtlasLayer71 -/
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
variable {n b r : ℕ}
variable {c p : ℕ} {u : Finset σ}
variable [Fintype τ] [Infinite F] {κ : Type} [Fintype κ]
variable {E : (Fin 3 ⊕ κ) ≃ τ} {D : Submodule F (MvPolynomial τ F)}
variable {ι : Type} {U : Finset ι} {J' : ι → Ideal (MvPolynomial τ F)}
variable {m : ι → ℕ} {W «Z» count : ι → ℚ} {C : ℕ} {P : Iris71.Motion}
variable {d : ℕ → ℕ} {R v : ℚ} {lim : κ → ℕ}
def orders (N : Net K σ) (π : A →ₐ[K] B) (J' : ι → Ideal B) (C : ℕ) (f : A) (i : ι) :=
  (van N ((J' i).comap π) f:ℚ) / C
def rate (E : (Fin 3 ⊕ κ) ≃ τ) (D : Submodule F B) (n : ℕ) (D₀ : ℕ) (x : B) :=
  normalized (price E D (n+1) x) D₀
theorem LayerData.profile
    (p : LayerData E lim (liftSystem F π (N.V t)) (n+2) R d)
    (hd : P.dim = n+2) (h : 0 < R) : Iris71.Profile P.dim R (ratio d 1) (ratio d 2) := by
  rw [hd]
  have he := P.good
  unfold Iris71.GoodDim at he
  rcases he with he|he
  · have hn : n = 1 := by omega
    subst n
    exact p.three.profile h
  · have hn : n = 2 := by omega
    subst n
    exact p.four.profile h
structure Targets (N : Net K σ) (π : A →ₐ[K] B) (J' : ι → Ideal B)
    (U : Finset ι) (P : Iris71.Motion) (n C : ℕ) (D : Submodule F B) (D₀ : ℕ)
    (W : ι → ℚ) (m : ι → ℕ) where
  direct : Restriction π
  positive : 0 < C
  size : P.dim = n+2
  probe : ∀ i, Probe N π (J' i) (n+2) (m i)
  dim_eq : ∀ i ∈ U, dim (J' i) = n
  distinct : Set.InjOn J' U
  nonneg : ∀ i ∈ U, 0 ≤ W i
  weight : ∀ i ∈ U, charge P.E P.V D₀ C (W i) * m i ≤ deg (J' i) D
theorem layer_motion (p : LayerData E lim (liftSystem F π (N.V t)) (n+2) R d)
    (hh : Targets N π J' U P n C (paddedBox E F lim) (d 0) W m)
    (hr : 0 < R) (ht : t ≤ N.T) (hv : v ≤ t / ((C:ℚ)*88024))
    (hz : ∀ i ∈ U, (N.top ((J' i).comap π):ℚ)/((C:ℚ)*88024) ≤ «Z» i)
    (hf : ∀ f : A, Prime f → (∀ x ∈ enlarge (liftSystem F π (N.V t)), π f ∣ x) →
      P.Factor U W count (orders N π J' C f) (rate E (paddedBox E F lim) n (d 0) (π f))) :
    P.Layer ℕ U W «Z» count R v := by
  let D := paddedBox E F lim
  have hD : Good D := p.stage.good
  have hd := p.stage.dim_le
  have h₀ : (0:ℚ) < d 0 := Nat.cast_pos.mpr (p.stage.positive 0 (by omega))
  have hc : (0:ℚ) < C := Nat.cast_pos.mpr hh.positive
  have hg : 0 < P.E := lt_trans zero_lt_one P.heavy
  have hV := P.volume
  have hi : IndexTwo D n := p.second
  obtain ⟨x,hx,hdiv,hprice,S,hS,hfee⟩ := separated E (m:=14448) (D:=88024) (by decide)
    p.stage p.pos p.sub hi
  obtain ⟨g,y,hg',he,hy⟩ := hh.direct.clear hx
  obtain ⟨k,q,hq,hm,ho⟩ := make_factors E N hh.direct hD hd hg'
  refine ⟨ratio d 1,ratio d 2,p.profile hh.size hr,range k,fun _ => 1/88024,
    fun i => rate E D n (d 0) (π (q i)),fun i => orders N π J' C (q i),?_,?_,?_⟩
  · intro i h
    obtain ⟨hq₁,hq₂⟩ := hq i (mem_range.mp h)
    exact ⟨by norm_num,hf _ hq₁ (fun a ha => (map_dvd π hq₂).trans (hy.trans (hdiv a ha)))⟩
  · have h := hm.trans (price_dvd E hD hd hx hy)
    exact price_normal (q:=fun i => price E D (n+1) (π (q i))) h₀
      ((add_le_add h le_rfl).trans hprice)
  · have h := paid_squares hD hh.dim_eq hh.distinct hh.probe
      (fun i h => charge_positive hg hV h₀ hc (hh.nonneg i h)) hh.weight hS ht hg' he
    exact square_normal hg hV h₀ hc hh.nonneg
      (fun i h => cost_le_normal hc (ho ((J' i).comap π)) hv (hz i h))
      (fun _ _ => le_max_left _ _) h hfee
end Atlas71.Multi
end
end

/- AtlasMoving71 -/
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
variable {n b r : ℕ}
variable {c p : ℕ} {u : Finset σ}
variable [Fintype τ] [Infinite F] {κ : Type} [Fintype κ]
variable {E : (Fin 3 ⊕ κ) ≃ τ} {D : Submodule F (MvPolynomial τ F)}
variable {ι : Type} {U : Finset ι} {J' : ι → Ideal (MvPolynomial τ F)}
variable {m : ι → ℕ} {W «Z» count : ι → ℚ} {C : ℕ} {P : Iris71.Motion}
variable {d : ℕ → ℕ} {R v : ℚ} {lim : κ → ℕ}
def Touch (N : Net K σ) (π : A →ₐ[K] B) (J : Ideal B) (C : ℕ) :=
  ∃ g ∈ J.comap π, ∃ j, N.w j = C ∧ pderiv j g ∉ J.comap π
theorem Targets.moving (p : ℕ) [IsAlgClosed K] [Fact p.Prime] [CharP K p]
    (h : Targets N π J' U P n C D (d 0) W m)
    (q : Stage D (enlarge (liftSystem F π (N.V t))) ⊥ (n+2) d) (hi : IndexTwo D n)
    (hd : Fintype.card σ = n + 2 + r)
    (hc : ∀ i ∈ U, dim ((J' i).comap π) = n+r)
    {j : σ} (hf : f ≠ 0) (hf' : pderiv j f ≠ 0) (hw : N.w j = C)
    (hy : NZ (Ideal.span {π f}) (π (pderiv j f)))
    (hx : π (pderiv j f) ∈ envelope E (π f))
    (hz : P.Y ≤ rate E D n (d 0) (π f))
    (hl : ∀ i ∈ U, orders N π J' C f i ≤ rate E D n (d 0) (π f) / P.Y ∨
      (Touch N π (J' i) C ∧ (m i:ℚ) = P.E * C * C)) :
    P.Factor U W count (orders N π J' C f) (rate E D n (d 0) (π f)) := by
  let B₀ := envelope E (π f)
  have hB : Good B₀ := envelope_good E _
  obtain ⟨S,hS,hs⟩ := pair_total q.good hB q.dim_le
    ((map_ne_zero_iff π h.direct.1).mpr hf) hy (envelope_self E _) hx
  have hm := hi _ hB
  have hv := q.dim_deg.2
  rw [deg,q.dim_deg.1] at hv
  rw [hv] at hm
  have hD : (0:ℚ) < d 0 := Nat.cast_pos.mpr (q.positive _ (Nat.zero_le _))
  have h₁ : (d 0:ℚ) * (∑ i ∈ U, copies S (J' i) * deg (J' i) D) ≤
      price E D (n+1) (π f) ^ 2 :=
    (mul_le_mul_of_nonneg_left ((copies_collect q.good h.distinct).trans hs) hD.le).trans hm
  refine Or.inr (Or.inl ⟨_,factor_normal
    (cost:=fun i => van N ((J' i).comap π) f)
    (b:=fun i => m i) (a:=fun i => copies S (J' i)) (val:=fun i => deg (J' i) D)
    (lt_trans zero_lt_one P.heavy) P.volume hD (Nat.cast_pos.mpr h.positive)
    h.weight (fun i _ => copies_nonneg _ _) h₁ hz ?_ ?_⟩)
  · intro i hq
    have ht := (h.probe i).pair h.direct (h.dim_eq _ hq) q.dim_le hS hf hf' hy
    rw [hw] at ht
    exact partial_cost ht
  · intro i hq
    rcases hl i hq with ha|⟨⟨g,hg,k,hk,hk'⟩,he⟩
    · exact Or.inl ha
    right
    have hh := light_pair (N:=N) (r:=r) p h.direct (h.probe i).prime
      (h.dim_eq i hq) q.dim_le hS hf hf' hy hg hk' (hk.trans hw.symm)
      (by rw [hc i hq,hd];omega) (by rw [hc i hq,h.dim_eq i hq])
    rw [hw] at hh
    rw [he]
    have hE := P.heavy
    refine (mul_le_mul_of_nonneg_left hh (mul_nonneg (zero_le_one.trans hE.le) (Nat.cast_nonneg _))).trans_eq ?_
    ring
end Atlas71.Multi
end
end

/- AtlasRateJet71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 11000
noncomputable section
namespace Atlas71.Multi
open MvPolynomial Finset Koala73.Geometry
open scoped Classical
variable {σ τ ι κ ν K : Type} [Field K] [Fintype σ] [Fintype τ] [Fintype κ] [Fintype ν] [Fintype ι]
variable {E : (Fin 3 ⊕ ι) ≃ σ} {F : (Fin 3 ⊕ κ) ≃ τ} {e : (τ ⊕ ν) ≃ σ}
variable {j : (κ ⊕ ν) ≃ ι} {A : ι → ℕ} {D w : ℕ}
variable {f : MvPolynomial σ K}
def staticFee (E : (Fin 3 ⊕ ι) ≃ σ) (f : MvPolynomial σ K) :=
  jetArea (wt (jetF E) f) (wt (idxF E) f)
theorem Aligned.jet_wt (h : Aligned E F e j) (f : MvPolynomial σ K) :
    wt (jetF F) (generic e K f) = wt (jetF E) f := by
  rw [wt_generic]
  simp only [jetF,keep_at,h.jet]
  rfl
theorem Aligned.idx_wt (h : Aligned E F e j) (f : MvPolynomial σ K) :
    wt (idxF F) (generic e K f) = wt (idxF E) f := by
  rw [wt_generic]
  simp only [idxF,keep_at,h.jet]
  rfl
theorem Aligned.seed_wt (h : Aligned E F e j) (f : MvPolynomial σ K) (i : κ) :
    wt (seedF F i) (generic e K f) = wt (seedF E (j (.inl i))) f := by
  rw [wt_generic]
  simp only [seedF,keep_at,h.seed]
  rfl
def faceRate (F : (Fin 3 ⊕ κ) ≃ τ) (e : (τ ⊕ ν) ≃ σ) (B : κ → ℕ)
    (f : MvPolynomial σ K) :=
  rate F (paddedBox F (Param K ν) B) (Fintype.card τ - 2)
    (spaceMass (Fintype.card τ) B) (generic e K f)
variable [Infinite K]
theorem Aligned.first_rate {F : (Fin 3 ⊕ Fin 0) ≃ τ} {j : (Fin 0 ⊕ ν) ≃ ι}
    (h : Aligned E F e j) (B : Fin 0 → ℕ) (hf : f ≠ 0) :
    faceRate F e B f = staticFee E f / spaceVolume := by
  letI : Infinite (Param K ν) := Infinite.of_injective (algebraMap K (Param K ν))
    (algebraMap K _).injective
  have ht : Fintype.card τ = 3 := by rw [← Fintype.card_congr F]; simp
  rw [faceRate,rate,ht,show 3-2+1=2 by decide,
    unit3 B ((map_ne_zero_iff _ (generic_injective e K)).mpr hf),h.jet_wt,h.idx_wt]
  rfl
theorem Aligned.other_rate {F : (Fin 3 ⊕ Fin 1) ≃ τ} {j : (Fin 1 ⊕ ν) ≃ ι}
    (h : Aligned E F e j) (B : Fin 1 → ℕ) (hf : f ≠ 0) :
    faceRate F e B f = 3/4 * (staticFee E f / spaceVolume) +
      (wt (seedF E (j (.inl 0))) f:ℚ)*88024 / (4*((B 0:ℚ)+1)) := by
  letI : Infinite (Param K ν) := Infinite.of_injective (algebraMap K (Param K ν))
    (algebraMap K _).injective
  have ht : Fintype.card τ = 4 := by rw [← Fintype.card_congr F]; simp
  rw [faceRate,rate,ht,show 4-2+1=3 by decide,
    unit4 B ((map_ne_zero_iff _ (generic_injective e K)).mpr hf),h.jet_wt,h.idx_wt,h.seed_wt]
  rfl
end Atlas71.Multi
end
end

/- AtlasSmallFactor71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
theorem wt_divisor {u : (Fin 5 →₀ ℕ) → ℕ} (hu : ∀ a b, u (a+b) = u a + u b)
    (hd : F ∣ H) (hn : H ≠ 0) : wt u F ≤ wt u H := by
  obtain ⟨g,rfl⟩ := hd
  unfold wt
  rw [sup_weight_mul_field u hu (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)]
  exact Nat.le_add_right _ _
theorem factorBox {m w : ℕ} {A₀ : Fin 2 → ℕ}
    (hd : F ∣ H) (hn : H ≠ 0) (hb : H ∈ boxSpace slots Ω m w A₀) :
    F ∈ boxSpace slots Ω m w A₀ := by
  rw [box_mem slots] at hb ⊢
  exact ⟨(wt_divisor (jetF_add slots) hd hn).trans hb.1,
    (wt_divisor (idxF_add slots) hd hn).trans hb.2.1,
    fun i => (wt_divisor (seedF_add slots i) hd hn).trans (hb.2.2 i)⟩
def SmallFactor (F : R) := F ∈ boxSpace slots Ω 88021 28892 limits
theorem small_var (h : SmallFactor F) (i : Fin 5) : degreeOf i F < p7000 := by
  obtain ⟨hx,_,hs⟩ := (box_mem slots).mp h
  have h₁ := hs 0
  have h₂ := hs 1
  rw [seed_wt] at h₁ h₂
  change degreeOf 3 F ≤ 3611999 at h₁
  change degreeOf 4 F ≤ 277199 at h₂
  apply Nat.lt_of_le_of_lt _ (show 3611999 < p7000 by decide)
  apply MvPolynomial.degreeOf_le_iff.mpr
  intro d hd
  have he := (Finset.le_sup (f:=jetF slots) hd).trans hx
  change d 0+d 1+d 2 ≤ 88021 at he
  have hv := MvPolynomial.degreeOf_le_iff.mp h₁ d hd
  have hw := MvPolynomial.degreeOf_le_iff.mp h₂ d hd
  fin_cases i
  · change d 0 ≤ _; omega
  · change d 1 ≤ _; omega
  · change d 2 ≤ _; omega
  · exact hv
  · exact hw.trans (by decide)
theorem small_deriv (h : SmallFactor F) (hi : degreeOf i₀ F ≠ 0) : pderiv i₀ F ≠ 0 := by
  apply MvPolynomial.pderiv_ne_zero_of_natCast_ne_zero
  rw [Ne,CharP.cast_eq_zero_iff Ω p7000]
  exact fun hd => (small_var h i₀).not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hi) hd)
theorem factor_deriv (h : SmallFactor F) (hp : Prime F) : ∃ i, pderiv i F ≠ 0 := by
  by_contra! hh
  have hzero : F.vars = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    exact small_deriv h (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hi) (hh i)
  have he := MvPolynomial.vars_eq_empty_iff_eq_C.mp hzero
  have hn : F.coeff 0 ≠ 0 := fun h => hp.ne_zero (by rw [he,h,map_zero])
  apply hp.not_unit
  rw [he]
  exact (isUnit_iff_ne_zero.mpr hn).map MvPolynomial.C
def Fixed (F : R) := degreeOf 3 F = 0 ∧ degreeOf 4 F = 0
theorem Fixed.deriv (h : Fixed F) (i : Fin 5) : Fixed (pderiv i F) :=
  ⟨Nat.eq_zero_of_le_zero ((deriv_degree 3 i F).trans h.1.le),
    Nat.eq_zero_of_le_zero ((deriv_degree 4 i F).trans h.2.le)⟩
theorem moving_deriv (q : Weigh N G C) (h : SmallFactor F) (hn : ¬ Fixed F) :
    ∃ i, pderiv i F ≠ 0 ∧ N.w i = C := by
  by_cases h₃ : degreeOf 3 F = 0
  · exact ⟨4,small_deriv h (fun h₄ => hn ⟨h₃,h₄⟩),q.second⟩
  exact ⟨3,small_deriv h h₃,q.first⟩
end Iris71.Geo
end
end

/- AtlasFixed71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
local notation "BaseJet" => MvPolynomial (Fin 3) Ω
local notation "embed" => (rename (xSlot slots) : MvPolynomial (Fin 3) Ω →ₐ[Ω] R)
theorem jet_inj : Function.Injective (xSlot slots) :=
  fun _ _ he => Sum.inl.inj (slots.injective he)
theorem Fixed.of_jet (h : Fixed F) : ∃ f : BaseJet, embed f = F := by
  apply MvPolynomial.exists_rename_eq_of_vars_subset_range _ _ jet_inj
  intro i hi
  have hh := MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hi
  fin_cases i
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact (hh h.1).elim
  · exact (hh h.2).elim
theorem fixed_jet (f : BaseJet) : Fixed (embed f) := by
  have he (i : Fin 5) (hi : ∀ j, xSlot slots j ≠ i) : degreeOf i (embed f) = 0 := by
    by_contra hn
    obtain ⟨j,_,h⟩ := MvPolynomial.mem_vars_rename _ _
      (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mpr hn)
    exact hi j h
  exact ⟨he 3 (by intro j;fin_cases j <;> decide),he 4 (by intro j;fin_cases j <;> decide)⟩
theorem jet_axis (hp : Parent P true) : jetIdeal P = ⊥ := by
  have hd : dim (jetIdeal P) = 3 := hp.jets
  exact (prime_eq_of_dim (show (⊥ : Ideal BaseJet).IsPrime from inferInstance)
    (hp.prime.comap embed).ne_top bot_le (by rw [dim_zero_ideal,Fintype.card_fin];exact hd.ge)).symm
theorem Fixed.linked (hf : Fixed F) (h₀ : F ≠ 0) (hp : Parent P axis)
    (hm : F ∈ P) : axis = false := by
  cases axis
  · rfl
  obtain ⟨f,rfl⟩ := hf.of_jet
  have he : f ∈ jetIdeal P := hm
  rw [jet_axis hp,Ideal.mem_bot] at he
  exact False.elim (h₀ (by rw [he,map_zero]))
theorem Fixed.dvd (hf : Fixed F) (hF : Prime F) (hp : Parent P axis)
    (hm : F ∈ P) (h : Fixed H) (hh : H ∈ P) : F ∣ H := by
  obtain rfl := hf.linked hF.ne_zero hp hm
  have hd : dim (jetIdeal P) = 2 := hp.jets
  obtain ⟨g,hg,he⟩ := prime_view hp.prime jet_inj
    (show dim (jetIdeal P) + 1 = Fintype.card (Fin 3) by rw [hd,Fintype.card_fin])
  have hx (y : R) (hy : Fixed y) (hi : y ∈ P) : embed g ∣ y := by
    obtain ⟨f,rfl⟩ := hy.of_jet
    have hf' : f ∈ P.comap embed := hi
    rw [he,Ideal.mem_span_singleton] at hf'
    exact map_dvd embed hf'
  exact ((hF.irreducible.dvd_iff.mp (hx F hf hm)).resolve_left hg.not_isUnit).dvd.trans (hx H h hh)
theorem Fixed.bound (q : Weigh N G C) (hf : Fixed F) (hF : Prime F)
    (hs : SmallFactor F) (hp : Parent P axis) : van N P F ≤ G := by
  by_contra! ht
  have hm := (van_pos N hp.prime hF.ne_zero).mp ((Nat.zero_le _).trans_lt ht)
  obtain ⟨i,hi⟩ := factor_deriv hs hF
  have hd := (van_pos N hp.prime hi).mp
    ((Nat.sub_pos_of_lt ((q.high i).trans_lt ht)).trans_le (van_partial N hp.prime hF.ne_zero hi))
  have hu := hf.dvd hF hp hm (hf.deriv i) hd
  exact (partial_smaller hi).not_ge (MvPolynomial.totalDegree_le_of_dvd_of_isDomain hu hi)
end Iris71.Geo
end
end

/- AtlasFixedJet71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open MvPolynomial (support_rename_of_injective)
variable {f : MvPolynomial (Fin 3) Ω}
variable {u v : Submodule Ω (MvPolynomial (Fin 3) Ω)}
abbrev JetRing := MvPolynomial (Fin 3) Ω
abbrev fromJet : JetRing →ₐ[Ω] R := rename (xSlot slots)
abbrev jetCarry := carry fromJet
structure JetLaw (P : Ideal R) (f : JetRing) (b a : ℕ) : Prop where
  prime : Prime (fromJet f)
  equation : jetIdeal P = Ideal.span {f}
  first : ∀ u v, Good u → Good v →
    mixed P [jetCarry u,jetCarry v,S] = b * mixed (jetIdeal P) [u,v]
  second : ∀ u v, Good u → Good v →
    mixed P [jetCarry u,jetCarry v,T] = a * mixed (jetIdeal P) [u,v]
theorem JetLaw.mem {m n : ℕ} (q : JetLaw P f m n) : fromJet f ∈ P := by
  change f ∈ jetIdeal P
  rw [q.equation];exact Ideal.mem_span_singleton_self _
theorem JetLaw.test {m n : ℕ} (q : JetLaw P f m n) (hp : Parent P false)
    (h : Fixed F) : F ∈ P ↔ fromJet f ∣ F := by
  exact ⟨(fixed_jet f).dvd q.prime hp q.mem h,fun hd => P.mem_of_dvd hd q.mem⟩
theorem mixed_fibre (hp : P.IsPrime) (hd : dim P = 3) (hi : dim (jetIdeal P) = 2)
    (hU : Good U) : ∃ b : ℕ, ∀ u v, Good u → Good v →
    mixed P [jetCarry u,jetCarry v,U] = b * mixed (jetIdeal P) [u,v] := by
  obtain ⟨b,hb⟩ := growth_projection hp fromJet (by change dim P ≤ dim (jetIdeal P)+1;rw [hd,hi]) hU
  refine ⟨b,fun u v hu hv => ?_⟩
  have hl : ProperList [u,v] :=
    ((show ProperList [] by simp [ProperList]).cons hv).cons hu
  have hx := hb _ hl (show dim (jetIdeal P) ≤ 2 from hi.le)
  have h₁ : Good (jetCarry u) := carry_good fromJet hu
  have h₂ : Good (jetCarry v) := carry_good fromJet hv
  rw [mixed_perm (I:=P) ((repeat_pair h₂ hU).cons h₁) hd.le
    (((List.Perm.swap U (jetCarry v) []).cons (jetCarry u)).trans
      (List.Perm.swap U (jetCarry u) [jetCarry v]))]
  exact hx
theorem jet_law (hp : Parent P false) : ∃ f b a, JetLaw P f b a := by
  have hd : dim (jetIdeal P) = 2 := hp.jets
  obtain ⟨f,hf,he⟩ := prime_view hp.prime jet_inj
    (show dim (jetIdeal P) + 1 = Fintype.card (Fin 3) by rw [hd,Fintype.card_fin])
  obtain ⟨b,hb⟩ := mixed_fibre hp.prime hp.size hd S_good
  obtain ⟨a,ha⟩ := mixed_fibre hp.prime hp.size hd T_good
  exact ⟨f,b,a,hf,he,hb,ha⟩
end Iris71.Geo
end
end

/- AtlasJetCarry71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open MvPolynomial (support_rename_of_injective)
variable {f : MvPolynomial (Fin 3) Ω}
variable {u v : Submodule Ω (MvPolynomial (Fin 3) Ω)}
abbrev jetBox : Submodule Ω JetRing := paddedBox threeSlots Ω (rest orderBoth limits)
theorem jet_weight (f : JetRing) : wt (jetF slots) (fromJet f) = wt (jetF threeSlots) f := by
  rw [fromJet,wt,support_rename_of_injective jet_inj,Finset.sup_image]
  apply Finset.sup_congr rfl
  intro a ha
  simp only [jetF,Function.comp_apply,Finsupp.mapDomain_apply_of_injective jet_inj]
  rfl
theorem jet_index_weight (f : JetRing) : wt (idxF slots) (fromJet f) = wt (idxF threeSlots) f := by
  rw [fromJet,wt,support_rename_of_injective jet_inj,Finset.sup_image]
  apply Finset.sup_congr rfl
  intro a ha
  simp only [idxF,Function.comp_apply,Finsupp.mapDomain_apply_of_injective jet_inj]
  rfl
theorem fromJet_mem (f : JetRing) (m w : ℕ) :
    fromJet f ∈ boxSpace slots Ω m w ![0,0] ↔
    f ∈ boxSpace threeSlots Ω m w (fun _ => 0) := by
  rw [box_mem slots,box_mem threeSlots,jet_weight,jet_index_weight]
  have hx : ∀ i : Fin 2, wt (seedF slots i) (fromJet f) ≤ ![0,0] i := by
    intro i
    rw [seed_wt]
    fin_cases i
    · exact (fixed_jet f).1.le
    · exact (fixed_jet f).2.le
  simp [hx]
theorem zero_seeds (h : F ∈ boxSpace slots Ω i j ![0,0]) : Fixed F := by
  have hs := ((box_mem slots).mp h).2.2
  have h₃ := hs 0
  have h₄ := hs 1
  rw [seed_wt] at h₃ h₄
  exact ⟨Nat.eq_zero_of_le_zero h₃,Nat.eq_zero_of_le_zero h₄⟩
theorem carry_box (m w : ℕ) : jetCarry (boxSpace threeSlots Ω m w (fun _ => 0)) =
    boxSpace slots Ω m w ![0,0] := by
  ext F
  constructor
  · rintro ⟨f,hf,rfl⟩
    exact (fromJet_mem f m w).mpr hf
  intro hF
  obtain ⟨f,rfl⟩ := (zero_seeds hF).of_jet
  exact ⟨f,(fromJet_mem f m w).mp hF,rfl⟩
theorem jet_box_eq : jetCarry jetBox = «Y» := by
  rw [«Y»,← carry_box]
  congr 1
  unfold jetBox paddedBox
  congr 1
  funext i
  exact Fin.elim0 i
end Iris71.Geo
end
end

/- AtlasFixedArea71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open MvPolynomial (support_rename_of_injective)
variable {f : MvPolynomial (Fin 3) Ω}
variable {u v : Submodule Ω (MvPolynomial (Fin 3) Ω)}
variable {m : ℕ}
theorem jet_box_good : Good jetBox := padded_good ..
theorem jet_area_eq (hf : f ≠ 0) :
    mixed (Ideal.span {f}) [jetBox,jetBox] = 88024^2 * staticFee slots (fromJet f) := by
  have hs : Sharp jetBox (envelope threeSlots f) f :=
    box_sharp threeSlots (D:=88024) (m:=14448) (by decide) _ hf
  have he : price threeSlots jetBox 2 f = mixed (Ideal.span {f}) [jetBox,jetBox] := by
    unfold price mixed
    rw [hs.symbol (n:=2) (padded_ample threeSlots Ω (rest orderBoth limits)) jet_box_good (envelope_good ..) (by rw [dim_zero_ideal];decide)]
    rfl
  rw [←he,staticFee,jet_weight,jet_index_weight]
  have hu := unit3 (E:=threeSlots) (rest orderBoth limits) hf
  rw [Multi.normalized,base_mass,Dual.V,spaceVolume] at hu
  unfold jetBox
  linarith only [hu]
theorem JetLaw.degreeI_eq (q : JetLaw P f m n) :
    degreeI P = (m:ℚ) * staticFee slots (fromJet f) := by
  have hf : f ≠ 0 := fun h => q.prime.ne_zero (by rw [h,map_zero])
  have h := q.first _ _ jet_box_good jet_box_good
  rw [jet_box_eq,q.equation,jet_area_eq hf] at h
  rw [degreeI,h]
  ring
theorem JetLaw.degreeJ_eq (q : JetLaw P f m n) :
    degreeJ P = (n:ℚ) * staticFee slots (fromJet f) := by
  have hf : f ≠ 0 := fun h => q.prime.ne_zero (by rw [h,map_zero])
  have h := q.second _ _ jet_box_good jet_box_good
  rw [jet_box_eq,q.equation,jet_area_eq hf] at h
  rw [degreeJ,h]
  ring
end Iris71.Geo
end
end

/- IrisGeoDirectFixed -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height MvPolynomial
variable {C Z₀ J : Ideal R} {F : R} {d : ℕ}
local notation "v" => MvPolynomial.X
abbrev PairRing := MvPolynomial (Fin 2) Ω
abbrev fromPair : PairRing →ₐ[Ω] R := rename pairVar
theorem pair_inj : Function.Injective pairVar := by intro i j;fin_cases i <;> fin_cases j <;> decide
theorem pair_excludes (f : PairRing) (i : Fin 5) (hi : 2 ≤ i) :
    degreeOf i (fromPair f) = 0 := by
  by_contra h
  obtain ⟨j,_,he⟩ := mem_vars_rename _ _ (mem_vars_iff_degreeOf_ne_zero.mpr h)
  subst i
  fin_cases j <;> revert hi <;> decide
theorem moving_full (q : PlaneLaw Z₀ F d) (hb : 1 ≤ planeB F) : PairFull Z₀ := by
  apply bot_unique
  intro f hf
  rw [Ideal.mem_bot]
  by_contra hn
  have h₁ := (q.test (fromPair f) (pair_excludes f 2 le_rfl)).mp hf
  have h₂ := var_dvd 4 h₁ ((map_ne_zero_iff _ (rename_injective _ pair_inj)).mpr hn)
  rw [pair_excludes f 4 (by decide)] at h₂
  exact (not_le_of_gt hb) h₂
theorem fixed_dimension (hp : C.IsPrime) (he : pEquation ∈ C) (hs : ¬ Nonconstant C 3) :
    dim (jetIdeal C) = dim C := by
  obtain ⟨c,hc⟩ := not_forall_not.mp hs
  obtain ⟨d,hd⟩ := not_forall_not.mp (graph_fourth he hs)
  let e : R →ₐ[Ω] JetRing := aeval ![v 0,v 1,v 2,MvPolynomial.C c,MvPolynomial.C d]
  let f := geomPoint C
  have hf (g : R) : g ∈ C ↔ f g = 0 := by
    rw [← RingHom.mem_ker]
    exact Iff.of_eq (congrArg (fun I => g ∈ I) (ker_geomPoint C).symm)
  have hh : (f.comp fromJet).comp e = f := by
    ext i
    unfold e
    rw [AlgHom.comp_apply,AlgHom.comp_apply,aeval_X]
    fin_cases i
    · exact congrArg f (rename_X _ _)
    · exact congrArg f (rename_X _ _)
    · exact congrArg f (rename_X _ _)
    · rw [hf,map_sub,sub_eq_zero] at hc
      exact (congrArg f (rename_C _ _)).trans hc.symm
    rw [hf,map_sub,sub_eq_zero] at hd
    exact (congrArg f (rename_C _ _)).trans hd.symm
  have heq : (jetIdeal C).comap e = C := by
    ext g
    change fromJet (e g) ∈ C ↔ _
    rw [hf,hf]
    exact iff_of_eq (congrArg (· = 0) (DFunLike.congr_fun hh g))
  have hv := dim_pullback e (hp.comap fromJet)
  rw [show (C.comap fromJet).comap e = C from heq] at hv
  exact (dim_pullback fromJet hp).antisymm hv
theorem pair_transfer (h : jetIdeal J = jetIdeal C) : J.comap fromPair = C.comap fromPair := by
  let e := rename (![0,1] : Fin 2 → Fin 3) (R:=Ω)
  have he : fromJet.comp e = fromPair := by
    ext i
    unfold e
    rw [AlgHom.comp_apply,rename_X,fromJet,rename_X,fromPair,rename_X]
    fin_cases i <;> rfl
  rw [← he]
  exact congrArg (fun I : Ideal JetRing => I.comap e) h
theorem static_drop (h : Parent Z₀ false) (h₀ : PairFull Z₀) (hp : C.IsPrime) (hl : Z₀ ≤ C)
    (hs : ¬ PairFull C) : dim (jetIdeal C) ≤ 1 := by
  have ht : jetIdeal Z₀ < jetIdeal C := by
    refine lt_of_le_of_ne (fun _ hx => hl hx) ?_
    intro he
    exact hs ((pair_transfer he).symm.trans h₀)
  have he := dim_strict (h.prime.comap fromJet) ht (hp.comap fromJet).ne_top
  change dim (jetIdeal C) < dim (jetIdeal Z₀) at he
  have hd : dim (jetIdeal Z₀) = 2 := h.jets
  omega
theorem static_slice (h : Parent Z₀ false) (h₀ : PairFull Z₀) (hp : C.IsPrime) (hl : Z₀ ≤ C)
    (hs : ¬ PairFull C) (hv : J.IsPrime) (hd : dim J = 1) (hj : C ≤ J)
    (he : pEquation ∈ J) (hs' : ¬ Nonconstant J 3) :
    C.comap fromPair = J.comap fromPair := by
  apply pair_transfer
  refine prime_eq_of_dim (hp.comap fromJet) (hv.comap fromJet).ne_top (fun _ hx => hj hx) ?_
  rw [show dim (jetIdeal J) = 1 from (fixed_dimension hv he hs').trans hd]
  exact static_drop h h₀ hp hl hs
end Iris71.Geo.Flow
end
end

/- IrisGeoStaticPlane -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height MvPolynomial
variable {J : Ideal R} {i : Fin 2}
local notation "v" => MvPolynomial.X
local notation "B₁" => frame 1 1
theorem pair_width (f : PairRing) : planeX (fromPair f) = f.totalDegree := by
  rw [planeX,fromPair,wt,support_rename_of_injective pair_inj,Finset.sup_image,totalDegree]
  apply Finset.sup_congr rfl
  intro m hm
  have hh : Finsupp.mapDomain pairVar m 2 = 0 := by
    apply Nat.eq_zero_of_le_zero
    apply degreeOf_le_iff.mp (pair_excludes f 2 le_rfl).le
    rw [fromPair,support_rename_of_injective pair_inj]
    exact Finset.mem_image_of_mem _ hm
  change Finsupp.mapDomain pairVar m (pairVar 0)+Finsupp.mapDomain pairVar m (pairVar 1)+
    Finsupp.mapDomain pairVar m 2 = m.degree
  rw [Finsupp.mapDomain_apply_of_injective pair_inj,Finsupp.mapDomain_apply_of_injective pair_inj,
      hh,Finsupp.degree_eq_sum,Fin.sum_univ_two,add_zero]
theorem pair_frame : carry fromPair (standard (Fin 2) Ω) ≤ B₁ := by
  rintro _ ⟨f,hf,rfl⟩
  change fromPair f ∈ B₁
  rw [frame,box_mem]
  have hh : planeX (fromPair f) ≤ 1 := by
    rw [pair_width];simpa [standard,mem_restrictTotalDegree] using hf
  refine ⟨hh,?_,?_⟩
  · apply Finset.sup_le
    intro m hm
    have hu := (Finset.le_sup (f:=jetF slots) hm).trans hh
    have hv := degreeOf_le_iff.mp (pair_excludes f 2 le_rfl).le _ hm
    change m 0+m 1+m 2 ≤ 1 at hu
    change m 1+2*m 2 ≤ 1
    omega
  intro j
  rw [seed_wt]
  fin_cases j
  · exact (pair_excludes f 3 (by decide)).le
  exact (pair_excludes f 4 (by decide)).le
theorem pair_dim (h : J.IsPrime) (hd : dim J = 1) (hv : Nonconstant J (pairVar i)) :
    dim (J.comap fromPair) = 1 := by
  have hm := (dim_pullback fromPair h).trans hd.le
  by_contra hn
  have hz : dim (J.comap fromPair) = 0 := by omega
  let T := PairRing ⧸ J.comap fromPair
  let : (J.comap fromPair).IsPrime := h.comap _
  let : Module.Finite Ω T := moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero hz
  let f := Ideal.Quotient.mkₐ Ω (J.comap fromPair)
  obtain ⟨a,ha⟩ := closed_const (IsIntegral.of_finite Ω (f (v i))).isAlgebraic
  have hh : v i-MvPolynomial.C a ∈ J.comap fromPair := by
    rw [← Ideal.Quotient.eq_zero_iff_mem,map_sub,sub_eq_zero]
    exact ha
  apply hv a
  rwa [Ideal.mem_comap,fromPair,map_sub,rename_X,rename_C] at hh
theorem pair_equation (h : J.IsPrime) (hd : dim J = 1)
    (hv : Nonconstant J 0 ∨ Nonconstant J 1) :
    ∃ f : PairRing, fromPair f ≠ 0 ∧ f ∈ J.comap fromPair ∧
      (planeX (fromPair f):ℚ) ≤ mixed J [B₁] := by
  have hi : dim (J.comap fromPair) = 1 := by
    rcases hv with hv|hv
    · exact pair_dim (i:=0) h hd hv
    exact pair_dim (i:=1) h hd hv
  obtain ⟨f,hf,he⟩ := prime_view h pair_inj
    (show dim (J.comap fromPair)+1 = Fintype.card (Fin 2) by rw [hi];decide)
  have hh : J.comap fromPair = Ideal.span {f} := he
  have hn : f ≠ 0 := fun hz => hf.ne_zero (by simp [hz])
  refine ⟨f,hf.ne_zero,by rw [hh];exact Ideal.mem_span_singleton_self _,?_⟩
  have hu := ordinary_deg (J.comap fromPair)
  rw [deg,hi,List.replicate_succ,List.replicate_zero,hh,affineDegree_span_singleton hn] at hu
  obtain ⟨d,hp,hm⟩ := projection_degree h fromPair (hd.trans hi.symm)
  have hb := hm [standard (Fin 2) Ω] (by simpa [ProperList] using standard_good (Fin 2) Ω) (by simp [hi])
  rw [List.map_cons,List.map_nil,hh,hu] at hb
  rw [pair_width]
  apply le_trans _ (mixed_mono (by simp [ProperList]) hd.le
    (carry_good fromPair (standard_good _ _)) (frame_good ..) pair_frame)
  rw [hb]
  exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast hp)
end Iris71.Geo.Flow
end
end
end UnitSky032

section UnitSky033
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasStaticCount71 -/
section
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
namespace Atlas71.Static
open Polynomial MvPolynomial Finset
open K1 (I K node)
open K1_14 (L liftPoly)
open K1_14_1 (PoleData MarkResidues nodeL)
open Koala6971.Order2 (hasse2)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4)
open Koala7000.Bezout3Cap (emb45Exp emb45Exp_zero emb45Exp_single toGeo5 proj54 proj54_toGeo5
  ext5 mem_ext5_iff affineHilbertFunction_ext5_eq LengthAt4 DimLE4 dimLE4_bot dimLE4_of_le
  dimLE4_after_section one_le_lengthAt4 pointKer4 pointKer4_injective)
open Koala7014.Bezout4Cap
open K1_13_6 (GeoField)
open scoped Polynomial BigOperators TensorProduct Pointwise
noncomputable section
open Koala7000.StaticDiff
abbrev T7000 : ℕ := 178363
def Cstat (k : ℕ) : ℕ :=
  max (4 * k) (2 + (2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k))
theorem Cstat_upper {k : ℕ} (hk : k ≤ 136504) : Cstat k ≤ 546500 := by
  unfold Cstat
  apply max_le
  · omega
  have hd : 0 < T7000 - k := by unfold T7000;omega
  have hh := (Nat.div_lt_iff_lt_mul hd).mpr (show 2*k*(n7000-T7000)+(T7000-k)-1 <
      546499*(T7000-k) by unfold T7000 n7000;omega)
  omega
structure Data71 where
  overhead : ℕ
  word : I → K
structure Decode (M : Data71) (Γ : Finset K) where
  scalar : K → Polynomial K
  distinct : Set.InjOn scalar (Γ : Set K)
  degree : ∀ z ∈ Γ, (scalar z).natDegree ≤ b7000 + M.overhead
  hits : ∀ z ∈ Γ, T7000 ≤ (univ.filter fun i : I => (scalar z).eval (node i) = M.word i).card
def staticJetPoint (M : Data71) {Γ : Finset K}
    (F : Decode M Γ) (γ : K) : Fin 4 → BaseField :=
  let ι := algebraMap (Polynomial L) BaseField
  let sL := liftPoly (F.scalar γ)
  ![ι sL, ι sL.derivative, ι (hasse2 sL), 0]
lemma staticJetPoint_injOn (M : Data71) {Γ : Finset K}
    (F : Decode M Γ) : Set.InjOn (staticJetPoint M F) (Γ : Set K) := by
  intro a ha b hb heq
  have h0 := congrFun heq 0
  dsimp only [staticJetPoint, Matrix.cons_val_zero] at h0
  have hL : liftPoly (F.scalar a) = liftPoly (F.scalar b) :=
    IsFractionRing.injective (Polynomial L) BaseField h0
  exact F.distinct ha hb (Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective hL)
theorem curve_proper_cut_count (M : Data71) {Γ : Finset K}
    (_F : Decode M Γ) {C : Ideal Poly4} (hP : C.IsPrime) (hdim : DimLE4 C 1)
    {c : Class4} (_hc : Chamber4 c.1) {D : Poly4} (hD : HasCap4 D c) (hprop : D ∉ C)
    (pt : K → Fin 4 → BaseField) (hinj : Set.InjOn pt (Γ : Set K))
    {Γ_C : Finset K} (hsub : Γ_C ⊆ Γ)
    (honC : ∀ γ ∈ Γ_C, C ≤ pointKer4 (pt γ))
    (honD : ∀ γ ∈ Γ_C, MvPolynomial.eval (pt γ) D = 0) :
    (Γ_C.card : ℚ) ≤ curveDeg4 C c := by
  classical
  let cs : Fin 4 → Class4 := ![c, unitClass4, unitClass4, unitClass4]
  have hcov : CoversCoords4 cs := coversCoords4_of_unit (i := 1) (by simp [cs, leClass4, leCap4, unitClass4, unitCap4])
  have hdiv := divisorBound4_poly4 hcov C ∅ 0 hP (by simp) (by simpa using hdim) D
    (by simpa [cs] using hD) hprop Γ_C (fun γ => pointKer4 (pt γ)) (fun _ => 1)
    (fun a ha b hb heq => hinj (hsub ha) (hsub hb) (pointKer4_injective heq))
    (fun γ hγ => point_component4_poly4 hP hdim (honC γ hγ) hprop (honD γ hγ))
  have hsum : ∑ γ ∈ Γ_C, ((1 : ℕ) : ℚ) * mixedDeg4 cs (pointKer4 (pt γ)) ∅ = (Γ_C.card : ℚ) := by
    simp [mixedDeg4_pointKer4]
  rw [hsum] at hdiv
  simpa [cs, curveDeg4] using hdiv
def lowerJetPoint (M : Data71) {Γ : Finset K}
    (F : Decode M Γ) (γ : K) : Fin 4 → BaseField :=
  let ι := algebraMap (Polynomial L) BaseField
  let sL := liftPoly (F.scalar γ)
  ![ι sL, ι sL.derivative, 0, 0]
lemma lowerJetPoint_injOn (M : Data71) {Γ : Finset K}
    (F : Decode M Γ) : Set.InjOn (lowerJetPoint M F) (Γ : Set K) := by
  intro a ha b hb heq
  have h0 := congrFun heq 0
  dsimp only [lowerJetPoint, Matrix.cons_val_zero] at h0
  have hL : liftPoly (F.scalar a) = liftPoly (F.scalar b) :=
    IsFractionRing.injective (Polynomial L) BaseField h0
  exact F.distinct ha hb (Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective hL)
lemma eval_lowerJetPoint_eq_static (M : Data71) {Γ : Finset K}
    (F : Decode M Γ) (γ : K) {f : Poly4}
    (hZ : IsZFree f) (hE : ∀ m ∈ f.support, m 2 = 0) :
    MvPolynomial.eval (lowerJetPoint M F γ) f = MvPolynomial.eval (staticJetPoint M F γ) f := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq']
  refine Finset.sum_congr rfl fun m hm => ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  fin_cases i
  · rfl
  · rfl
  · change lowerJetPoint M F γ 2 ^ m 2 = staticJetPoint M F γ 2 ^ m 2
    rw [hE m hm, pow_zero, pow_zero]
  · change lowerJetPoint M F γ 3 ^ m 3 = staticJetPoint M F γ 3 ^ m 3
    rw [hZ m hm, pow_zero, pow_zero]
theorem static_curve_count_constY (M : Data71) {Γ : Finset K}
    (F : Decode M Γ) {C : Ideal Poly4} {c : BaseField}
    (hY : MvPolynomial.X 0 - MvPolynomial.C c ∈ C)
    (pt : K → Fin 4 → BaseField)
    (hpt0 : ∀ γ ∈ Γ, pt γ 0 = algebraMap (Polynomial L) BaseField (liftPoly (F.scalar γ)))
    {Γ_C : Finset K} (hsub : Γ_C ⊆ Γ)
    (honC : ∀ γ ∈ Γ_C, C ≤ pointKer4 (pt γ)) :
    Γ_C.card ≤ 1 := by
  refine Finset.card_le_one.mpr fun a ha b hb => ?_
  have h1 := RingHom.mem_ker.mp (honC a ha hY)
  have h2 := RingHom.mem_ker.mp (honC b hb hY)
  simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_eq_zero] at h1 h2
  rw [hpt0 a (hsub ha)] at h1
  rw [hpt0 b (hsub hb)] at h2
  have hL : liftPoly (F.scalar a) = liftPoly (F.scalar b) :=
    IsFractionRing.injective (Polynomial L) BaseField (h1.trans h2.symm)
  exact F.distinct (hsub ha) (hsub hb)
    (Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective hL)
theorem static_curve_count_gen (M : Data71) {Γ : Finset K}
    (F : Decode M Γ) (hlo : 980 ≤ M.overhead) (hhi : M.overhead ≤ 5433)
    {C : Ideal Poly4} (hP : C.IsPrime) (hdim : DimLE4 C 1)
    {P : Cap4} (hCh : Chamber4 P) (h : ℕ) (hh : h = 1 ∨ h = 2)
    (hact : (h = 1 → 1 ≤ P.2.1) ∧ (h = 2 → 1 ≤ P.2.2.1))
    {R : Poly4} (hRcap : HasCap4 R (P, 0)) (hRE : h = 1 → ∀ m ∈ R.support, m 2 = 0)
    (hRinC : R ∈ C) (hsep_nC : sepH h R ∉ C)
    (pt : K → Fin 4 → BaseField)
    (hinj : Set.InjOn pt (Γ : Set K))
    (heval_eq : ∀ γ ∈ Γ, ∀ f : Poly4, IsZFree f → (h = 1 → ∀ m ∈ f.support, m 2 = 0) →
      MvPolynomial.eval (pt γ) f = MvPolynomial.eval (staticJetPoint M F γ) f)
    (hdeg_pos : 1 ≤ curveDeg4 C (P, 0))
    {Γ_C : Finset K} (hsub : Γ_C ⊆ Γ)
    (honC : ∀ γ ∈ Γ_C, C ≤ pointKer4 (pt γ)) :
    (Γ_C.card : ℚ) ≤ (Cstat (b7000 + M.overhead) : ℚ) * curveDeg4 C (P, 0) := by
  classical
  set m := M.overhead
  set k := b7000 + m
  have hkT : k < T7000 := by dsimp only [k, m, b7000, T7000]; omega
  have hkp : k < p7000 := by dsimp only [k, m, b7000, p7000]; omega
  have hk3 : 3 ≤ k := by dsimp only [k, m, b7000]; omega
  have hRZ : IsZFree R := isZFree_of_hasCap4 hRcap
  have hsepCap : HasCap4 (sepH h R) (P, 0) := by
    rcases P with ⟨d, t, u, w⟩
    rcases hh with rfl | rfl
    · exact hasCap4_mono (leClass4_mk (by omega) (by omega) le_rfl (by omega) le_rfl) (hasCap4_sepH_1 hRcap)
    · exact hasCap4_mono (leClass4_mk (by omega) (by omega) (by omega) (by omega) le_rfl) (hasCap4_sepH_2 hRcap)
  have hsepZ : IsZFree (sepH h R) := isZFree_sepH h hRZ
  have hsepE : h = 1 → ∀ m ∈ (sepH h R).support, m 2 = 0 := fun h1 => by
    subst h1; simp only [sepH, ↓reduceIte]; exact EFree_pderiv (hRE rfl) 1
  let Γ_bad := Γ_C.filter fun γ => MvPolynomial.eval (pt γ) (sepH h R) = 0
  let Γ_good := Γ_C.filter fun γ => MvPolynomial.eval (pt γ) (sepH h R) ≠ 0
  have hcard_split : Γ_C.card = Γ_bad.card + Γ_good.card := by
    have := Finset.card_filter_add_card_filter_not
      (s := Γ_C) (p := fun γ => MvPolynomial.eval (pt γ) (sepH h R) = 0)
    simpa [Γ_bad, Γ_good] using this.symm
  have hbad_le : (Γ_bad.card : ℚ) ≤ curveDeg4 C (P, 0) :=
    curve_proper_cut_count M F hP hdim hCh hsepCap hsep_nC pt hinj
      ((Finset.filter_subset _ _).trans hsub)
      (fun γ hγ => honC γ (Finset.mem_filter.mp hγ).1)
      (fun γ hγ => (Finset.mem_filter.mp hγ).2)
  have hdeg_s : ∀ γ ∈ Γ, (F.scalar γ).natDegree ≤ k := F.degree
  have hhits_s := F.hits
  have hnn : 0 ≤ curveDeg4 C (P, 0) := le_trans (by norm_num) hdeg_pos
  rcases Finset.eq_empty_or_nonempty Γ_good with hge | ⟨γ_ex, hγ_ex⟩
  · rw [hcard_split, hge, Finset.card_empty, add_zero]
    have h1C : (1 : ℚ) ≤ (Cstat k : ℚ) := by
      have : 1 ≤ Cstat k := le_trans (by omega : 1 ≤ 4 * k) (le_max_left _ _)
      exact_mod_cast this
    calc (Γ_bad.card : ℚ) ≤ 1 * curveDeg4 C (P, 0) := by simpa using hbad_le
      _ ≤ (Cstat k : ℚ) * curveDeg4 C (P, 0) := mul_le_mul_of_nonneg_right h1C hnn
  · have hfib : ∀ i : I, (∃ γ ∈ Γ_good, (F.scalar γ).eval (node i) ≠ M.word i) →
        ((Γ_good.filter fun γ => (F.scalar γ).eval (node i) = M.word i).card : ℚ) ≤
          (2 * k : ℚ) * curveDeg4 C (P, 0) := by
      intro i ⟨γ0, hγ0, hmiss⟩
      let Q := taylorCut h R k (nodeL i) (algebraMap K L (M.word i))
      have hQ_cap : HasCap4 Q (scaleClass4 (2 * k) (P, 0)) :=
        hasCap4_taylorCut hCh h hh hact hRcap k hk3 _ _
      have hQZ : IsZFree Q := isZFree_taylorCut h hRZ k _ _
      have hQE : h = 1 → ∀ m ∈ Q.support, m 2 = 0 := by
        intro h1; subst h1
        have hQE_cd : ∀ r, ∀ m ∈ (clearedDeriv 1 R k r).support, m 2 = 0 := by
          intro r m hm
          have hE0 : ∀ n ∈ (MvPolynomial.X (0 : Fin 4) : Poly4).support, n 2 = 0 := by
            intro n hn; rw [MvPolynomial.support_X, Finset.mem_singleton] at hn; subst hn
            exact Finsupp.single_eq_of_ne (by decide)
          have hE1 : ∀ n ∈ (MvPolynomial.X (1 : Fin 4) : Poly4).support, n 2 = 0 := by
            intro n hn; rw [MvPolynomial.support_X, Finset.mem_singleton] at hn; subst hn
            exact Finsupp.single_eq_of_ne (by decide)
          have hEpow : ∀ e, ∀ n ∈ (sepH 1 R ^ e).support, n 2 = 0 := by
            intro e
            induction e with
            | zero =>
              intro n hn
              rw [pow_zero, show (1 : Poly4) = MvPolynomial.C 1 from (map_one MvPolynomial.C).symm] at hn
              have := MvPolynomial.support_C_subset hn; rw [Finset.mem_singleton] at this; subst this; rfl
            | succ e ihe =>
              intro n hn; rw [pow_succ] at hn
              obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hn)
              simp [ihe m1 hm1, hsepE rfl m2 hm2]
          unfold clearedDeriv at hm
          split_ifs at hm
          · obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
            simp [hEpow _ m1 hm1, hE0 m2 hm2]
          · obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
            simp [hEpow _ m1 hm1, hE1 m2 hm2]
          · exfalso; omega
          · obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
            simp [hEpow _ m1 hm1, EFree_num1 (hRE rfl) _ m2 hm2]
        intro m hm
        unfold Q taylorCut at hm
        rw [sub_eq_add_neg] at hm
        rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1' | h2'
        · have hsumE : ∀ (s : Finset ℕ) (f : ℕ → Poly4),
              (∀ r ∈ s, ∀ n ∈ (f r).support, n 2 = 0) → ∀ n ∈ (∑ r ∈ s, f r).support, n 2 = 0 := by
            intro s f hf
            induction s using Finset.induction_on with
            | empty => intro n hn; simp at hn
            | insert a s ha ihs =>
              intro n hn; rw [Finset.sum_insert ha] at hn
              rcases Finset.mem_union.mp (MvPolynomial.support_add hn) with ha' | hs'
              · exact hf a (Finset.mem_insert_self a s) n ha'
              · exact ihs (fun r hr => hf r (Finset.mem_insert_of_mem hr)) n hs'
          refine hsumE _ _ (fun r _ n hn => ?_) m h1'
          obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hn)
          have := MvPolynomial.support_C_subset hm1; rw [Finset.mem_singleton] at this; subst this
          simp [hQE_cd r m2 hm2]
        · rw [MvPolynomial.support_neg] at h2'
          obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ h2')
          have := MvPolynomial.support_C_subset hm1; rw [Finset.mem_singleton] at this; subst this
          have hEpow : ∀ e, ∀ n ∈ (sepH 1 R ^ e).support, n 2 = 0 := by
            intro e
            induction e with
            | zero =>
              intro n hn
              rw [pow_zero, show (1 : Poly4) = MvPolynomial.C 1 from (map_one MvPolynomial.C).symm] at hn
              have := MvPolynomial.support_C_subset hn; rw [Finset.mem_singleton] at this; subst this; rfl
            | succ e ihe =>
              intro n hn; rw [pow_succ] at hn
              obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hn)
              simp [ihe m1 hm1, hsepE rfl m2 hm2]
          simp [hEpow _ m2 hm2]
      have hQ_eval : ∀ γ ∈ Γ_good,
          MvPolynomial.eval (pt γ) Q =
            MvPolynomial.eval (pt γ) (sepH h R) ^ (2 * (k - h) - 1) *
              algebraMap (Polynomial L) BaseField
                (Polynomial.C ((liftPoly (F.scalar γ)).eval (nodeL i) - algebraMap K L (M.word i))) := by
        intro γ hγ
        have hγΓ : γ ∈ Γ := hsub (Finset.mem_filter.mp hγ).1
        rw [heval_eq γ hγΓ Q hQZ hQE, heval_eq γ hγΓ (sepH h R) hsepZ hsepE]
        have hR0 : MvPolynomial.eval (polyJetPoint (liftPoly (F.scalar γ))) R = 0 := by
          have := RingHom.mem_ker.mp (honC γ (Finset.mem_filter.mp hγ).1 hRinC)
          rw [heval_eq γ hγΓ R hRZ hRE] at this
          simpa [staticJetPoint, polyJetPoint] using this
        have hdegL : (liftPoly (F.scalar γ)).natDegree ≤ k := by
          rw [liftPoly, Polynomial.natDegree_map]; exact hdeg_s γ hγΓ
        simpa [staticJetPoint, polyJetPoint, Q] using
          eval_taylorCut h hh hRZ hRE (by omega) hkp (nodeL i) (algebraMap K L (M.word i))
            (liftPoly (F.scalar γ)) hdegL hR0
      have hQ_nC : Q ∉ C := by
        intro hQinC
        have h0 : MvPolynomial.eval (pt γ0) Q = 0 :=
          RingHom.mem_ker.mp (honC γ0 (Finset.mem_filter.mp hγ0).1 hQinC)
        rw [hQ_eval γ0 hγ0] at h0
        have hS0 : MvPolynomial.eval (pt γ0) (sepH h R) ≠ 0 :=
          (Finset.mem_filter.mp hγ0).2
        have hdiff0 := (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hS0)
        have hC0 : Polynomial.C ((liftPoly (F.scalar γ0)).eval (nodeL i) - algebraMap K L (M.word i)) = 0 :=
          IsFractionRing.injective (Polynomial L) BaseField (by simpa using hdiff0)
        have hsub0 : (liftPoly (F.scalar γ0)).eval (nodeL i) - algebraMap K L (M.word i) = 0 :=
          Polynomial.C_eq_zero.mp hC0
        have hev : (liftPoly (F.scalar γ0)).eval (nodeL i) = algebraMap K L ((F.scalar γ0).eval (node i)) := by
          rw [liftPoly, nodeL, Polynomial.eval_map_apply]
        rw [hev, sub_eq_zero] at hsub0
        exact hmiss ((algebraMap K L).injective hsub0)
      have hcut := curve_proper_cut_count M F hP hdim (chamber4_scale hCh (2 * k)) hQ_cap hQ_nC
        pt hinj (Γ_C := Γ_good.filter fun γ => (F.scalar γ).eval (node i) = M.word i)
        ((Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans hsub))
        (fun γ hγ => honC γ (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1)
        (fun γ hγ => by
          have hγg := (Finset.mem_filter.mp hγ).1
          have hhit : (F.scalar γ).eval (node i) = M.word i := (Finset.mem_filter.mp hγ).2
          rw [hQ_eval γ hγg]
          have hev : (liftPoly (F.scalar γ)).eval (nodeL i) = algebraMap K L (M.word i) := by
            rw [liftPoly, nodeL, Polynomial.eval_map_apply, hhit]
          rw [hev, sub_self, map_zero, map_zero, mul_zero])
      simpa [Nat.cast_mul, Nat.cast_ofNat] using hcut.trans_eq (curveDeg4_scale hdim hCh (c := (P, 0)) (2 * k))
    let dNat : ℕ := ⌊(2 * k : ℚ) * curveDeg4 C (P, 0)⌋₊
    have hinc := incidence_bound hkT M.word F.scalar
      (F.distinct.mono ((Finset.filter_subset _ _).trans hsub))
      (fun γ hγ => hdeg_s γ (hsub (Finset.mem_filter.mp hγ).1))
      (fun γ hγ => hhits_s γ (hsub (Finset.mem_filter.mp hγ).1))
      dNat (fun i hi => Nat.le_floor (hfib i hi))
    have hincQ : ((T7000 - k : ℕ) : ℚ) * ((Γ_good.card - 1 : ℕ) : ℚ) ≤
        ((n7000 - T7000 : ℕ) : ℚ) * ((2 * k : ℚ) * curveDeg4 C (P, 0)) := by
      have h1 : (((T7000 - k) * (Γ_good.card - 1) : ℕ) : ℚ) ≤ (((n7000 - T7000) * dNat : ℕ) : ℚ) := by
        exact_mod_cast hinc
      push_cast at h1
      exact h1.trans (mul_le_mul_of_nonneg_left
        (Nat.floor_le (mul_nonneg (by positivity : (0 : ℚ) ≤ (2 * k : ℚ)) hnn)) (Nat.cast_nonneg _))
    have hpos_g : 1 ≤ Γ_good.card := Finset.card_pos.mpr ⟨γ_ex, hγ_ex⟩
    have hTpos : (0 : ℚ) < ((T7000 - k : ℕ) : ℚ) := by exact_mod_cast (show 0 < T7000 - k by omega)
    have hceil_le : ((2 * k * (n7000 - T7000) : ℕ) : ℚ) ≤
        (((2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k) : ℕ) : ℚ) * ((T7000 - k : ℕ) : ℚ) := by
      have hnat : 2 * k * (n7000 - T7000) ≤
          (2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k) * (T7000 - k) := by
        have hD : 0 < T7000 - k := by omega
        have hdm := Nat.div_add_mod (2 * k * (n7000 - T7000) + (T7000 - k) - 1) (T7000 - k)
        have hmod := Nat.mod_lt (2 * k * (n7000 - T7000) + (T7000 - k) - 1) hD
        rw [Nat.mul_comm] at hdm
        omega
      exact_mod_cast hnat
    have hCstat_ge : (2 : ℚ) + (((2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k) : ℕ) : ℚ) ≤
        (Cstat k : ℚ) := by
      exact_mod_cast (le_max_right (4 * k) (2 + (2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k)))
    have hgood_le : ((Γ_good.card - 1 : ℕ) : ℚ) ≤
        (((2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k) : ℕ) : ℚ) * curveDeg4 C (P, 0) := by
      have hmul : ((T7000 - k : ℕ) : ℚ) * ((Γ_good.card - 1 : ℕ) : ℚ) ≤
          ((T7000 - k : ℕ) : ℚ) *
            ((((2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k) : ℕ) : ℚ) * curveDeg4 C (P, 0)) := by
        calc ((T7000 - k : ℕ) : ℚ) * ((Γ_good.card - 1 : ℕ) : ℚ)
            ≤ ((n7000 - T7000 : ℕ) : ℚ) * ((2 * k : ℚ) * curveDeg4 C (P, 0)) := hincQ
          _ = ((2 * k * (n7000 - T7000) : ℕ) : ℚ) * curveDeg4 C (P, 0) := by push_cast; ring
          _ ≤ ((((2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k) : ℕ) : ℚ) *
                ((T7000 - k : ℕ) : ℚ)) * curveDeg4 C (P, 0) := mul_le_mul_of_nonneg_right hceil_le hnn
          _ = _ := by ring
      exact le_of_mul_le_mul_left hmul hTpos
    have hcardQ : (Γ_C.card : ℚ) = (Γ_bad.card : ℚ) + 1 + ((Γ_good.card - 1 : ℕ) : ℚ) := by
      have : Γ_C.card = Γ_bad.card + 1 + (Γ_good.card - 1) := by omega
      exact_mod_cast this
    rw [hcardQ]
    calc (Γ_bad.card : ℚ) + 1 + ((Γ_good.card - 1 : ℕ) : ℚ)
        ≤ curveDeg4 C (P, 0) + curveDeg4 C (P, 0) +
            (((2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k) : ℕ) : ℚ) * curveDeg4 C (P, 0) := by
          linarith
      _ = (2 + (((2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k) : ℕ) : ℚ)) * curveDeg4 C (P, 0) := by
          ring
      _ ≤ (Cstat k : ℚ) * curveDeg4 C (P, 0) := mul_le_mul_of_nonneg_right hCstat_ge hnn
theorem static_curve_count (M : Data71) {Γ : Finset K}
    (F : Decode M Γ) (hlo : 980 ≤ M.overhead) (hhi : M.overhead ≤ 5433)
    {C : Ideal Poly4} (hP : C.IsPrime) (hdim : DimLE4 C 1)
    {P : Cap4} (hCh : Chamber4 P) (h : ℕ) (hh : h = 1 ∨ h = 2)
    (hact : (h = 1 → 1 ≤ P.2.1) ∧ (h = 2 → 1 ≤ P.2.2.1))
    {R : Poly4} (hRcap : HasCap4 R (P, 0)) (hRE : h = 1 → ∀ m ∈ R.support, m 2 = 0)
    (hRinC : R ∈ C) (hsep_nC : sepH h R ∉ C)
    (hdeg_pos : 1 ≤ curveDeg4 C (P, 0))
    {Γ_C : Finset K} (hsub : Γ_C ⊆ Γ)
    (honC : ∀ γ ∈ Γ_C, C ≤ pointKer4 (staticJetPoint M F γ)) :
    (Γ_C.card : ℚ) ≤ (Cstat (b7000 + M.overhead) : ℚ) * curveDeg4 C (P, 0) :=
  static_curve_count_gen M F hlo hhi hP hdim hCh h hh hact hRcap hRE hRinC hsep_nC
    (staticJetPoint M F) (staticJetPoint_injOn M F) (fun _ _ _ _ _ => rfl) hdeg_pos hsub honC
lemma one_le_curveDeg4_of_nonconstY (M : Data71) {Γ : Finset K}
    (F : Decode M Γ) {C : Ideal Poly4} (hP : C.IsPrime) (hdim : DimLE4 C 1)
    {P : Cap4} (hCh : Chamber4 P) (hd : 1 ≤ P.1)
    (pt : K → Fin 4 → BaseField) (hinj : Set.InjOn pt (Γ : Set K))
    {γ : K} (hγ : γ ∈ Γ) (honC : C ≤ pointKer4 (pt γ))
    (hY : MvPolynomial.X 0 - MvPolynomial.C (pt γ 0) ∉ C) :
    1 ≤ curveDeg4 C (P, 0) := by
  have hcap : HasCap4 (MvPolynomial.X 0 - MvPolynomial.C (pt γ 0)) (P, 0) :=
    hasCap4_sub (hasCap4_mono (leClass4_mk hd (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) le_rfl) hasCap4_X_0) (hasCap4_C _ _)
  have hc := curve_proper_cut_count M F hP hdim hCh hcap hY pt hinj (Γ_C := {γ})
    (Finset.singleton_subset_iff.mpr hγ)
    (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact honC)
    (fun a ha => by rw [Finset.mem_singleton.mp ha]; simp)
  simpa using hc
end
end Atlas71.Static
end

/- AtlasStaticLower71 -/
section
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
namespace Atlas71.Static
open Polynomial MvPolynomial Finset
open K1 (I K node)
open K1_14 (L liftPoly)
open K1_14_1 (PoleData MarkResidues nodeL)
open Koala6971.Order2 (hasse2)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4)
open Koala7000.Bezout3Cap (emb45Exp emb45Exp_zero emb45Exp_single toGeo5 proj54 proj54_toGeo5
  ext5 mem_ext5_iff affineHilbertFunction_ext5_eq LengthAt4 DimLE4 dimLE4_bot dimLE4_of_le
  dimLE4_after_section one_le_lengthAt4 pointKer4 pointKer4_injective)
open Koala7014.Bezout4Cap
open K1_13_6 (GeoField)
open scoped Polynomial BigOperators TensorProduct Pointwise
noncomputable section
open Koala7000.StaticDiff
theorem static_lower_irred_count (M : Data71) {Γ : Finset K}
    (F : Decode M Γ) (hlo : 980 ≤ M.overhead) (hhi : M.overhead ≤ 5433)
    {d : ℕ} (hd1 : 1 ≤ d) (hdp : d < p7000)
    {R : Poly4} (hirr : Irreducible R)
    (hRcap : HasCap4 R ((d, d, 0, d), 0))
    {Γ_R : Finset K} (hsub : Γ_R ⊆ Γ)
    (honR : ∀ γ ∈ Γ_R, MvPolynomial.eval (staticJetPoint M F γ) R = 0) :
    (Γ_R.card : ℚ) ≤ (Cstat (b7000 + M.overhead) : ℚ) * (d : ℚ) ^ 2 := by
  classical
  set k := b7000 + M.overhead
  have hRZ : IsZFree R := isZFree_of_hasCap4 hRcap
  have hRE : ∀ m ∈ R.support, m 2 = 0 := fun m hm => Nat.eq_zero_of_le_zero (hRcap m hm).2.1
  by_cases hsep0 : MvPolynomial.pderiv 1 R = 0
  ·
    have hZ0 : ∀ m ∈ R.support, m 1 = 0 := by
      intro m hm
      by_contra hne
      have hpos : 0 < m 1 := Nat.pos_of_ne_zero hne
      have hlt : m 1 < p7000 := by
        have hm_cap := hRcap m hm
        simp only [Support4Cap, Set.mem_ofPred_eq] at hm_cap
        omega
      let m' := m - Finsupp.single 1 1
      have hm_eq : m' + Finsupp.single 1 1 = m := by
        ext i; simp only [m', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        split_ifs with hi
        · subst hi; omega
        · omega
      have hc := congrArg (fun p : Poly4 => p.coeff m') hsep0
      rw [MvPolynomial.coeff_pderiv, AddMonoidAlgebra.coeff_zero, hm_eq] at hc
      have hm'1 : (m' 1 + 1 : ℕ) = m 1 := by
        have := congrFun (congrArg DFunLike.coe hm_eq) 1
        simp at this; omega
      change R.coeff m * ((m' 1 + 1 : ℕ) : BaseField) = 0 at hc
      rw [hm'1] at hc
      rcases mul_eq_zero.mp hc with h0 | h0
      · exact MvPolynomial.mem_support_iff.mp hm h0
      · exact natCast_ne_zero_baseField hpos hlt h0
    let r : Polynomial BaseField := ∑ m ∈ R.support, Polynomial.monomial (m 0) (R.coeff m)
    have hR_eq : R = Polynomial.aeval (MvPolynomial.X (0 : Fin 4) : Poly4) r := by
      rw [R.as_sum, map_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, MvPolynomial.smul_eq_C_mul, mul_one]
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Fin.prod_univ_four, hZ0 m hm, hRE m hm, hRZ m hm, pow_zero, pow_zero, pow_zero,
        mul_one, mul_one, mul_one]
    have hr_irr : Irreducible r := by
      have hne : r ≠ 0 := fun h0 => hirr.ne_zero (by rw [hR_eq, h0, map_zero])
      let ret : Poly4 →+* Polynomial BaseField :=
        MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 0, 0, 0]
      have hret : ∀ p : Polynomial BaseField, ret (Polynomial.aeval (MvPolynomial.X 0) p) = p := by
        intro p
        induction p using Polynomial.induction_on' with
        | add p q hp hq => simp [map_add, hp, hq]
        | monomial n c => simp [ret, Polynomial.C_mul_X_pow_eq_monomial]
      refine ⟨fun hu => hirr.not_isUnit (by rw [hR_eq]; exact hu.map (Polynomial.aeval (MvPolynomial.X 0)).toRingHom),
        fun a b hab => ?_⟩
      have hmul : R = Polynomial.aeval (MvPolynomial.X 0) a * Polynomial.aeval (MvPolynomial.X 0) b := by
        rw [hR_eq, hab, map_mul]
      rcases hirr.isUnit_or_isUnit hmul with ha | hb
      · left
        have hu' : IsUnit (ret (Polynomial.aeval (MvPolynomial.X 0) a)) := ha.map ret
        rwa [hret] at hu'
      · right
        have hu' : IsUnit (ret (Polynomial.aeval (MvPolynomial.X 0) b)) := hb.map ret
        rwa [hret] at hu'
    have hcard1 : Γ_R.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun a ha b hb => ?_
      have hev : ∀ γ ∈ Γ_R, r.eval (staticJetPoint M F γ 0) = 0 := by
        intro γ hγ
        have h0 := honR γ hγ
        rw [hR_eq] at h0
        have hcomp : ∀ p : Polynomial BaseField,
            MvPolynomial.eval (staticJetPoint M F γ) (Polynomial.aeval (MvPolynomial.X 0) p) =
              p.eval (staticJetPoint M F γ 0) := by
          intro p
          induction p using Polynomial.induction_on' with
          | add p q hp hq => simp [map_add, hp, hq]
          | monomial n c => simp [Polynomial.eval_monomial]
        rwa [hcomp] at h0
      obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr (hev a ha)
      have hlin_nu : ¬ IsUnit (Polynomial.X - Polynomial.C (staticJetPoint M F a 0)) := by
        intro hu
        have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
        rw [Polynomial.natDegree_X_sub_C] at h0
        exact one_ne_zero h0
      have hq_u : IsUnit q := (hr_irr.isUnit_or_isUnit hq).resolve_left hlin_nu
      have hq_ne : q ≠ 0 := hq_u.ne_zero
      have hq_C : q = Polynomial.C (q.coeff 0) :=
        Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.natDegree_eq_zero_of_isUnit hq_u)
      have hq0_ne : q.coeff 0 ≠ 0 := fun h0 => hq_ne (by rw [hq_C, h0, map_zero])
      have hb0 := hev b hb
      rw [hq, hq_C, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        Polynomial.eval_C] at hb0
      have hab_eq : staticJetPoint M F a 0 = staticJetPoint M F b 0 :=
        (sub_eq_zero.mp ((mul_eq_zero.mp hb0).resolve_right hq0_ne)).symm
      exact staticJetPoint_injOn M F (hsub ha) (hsub hb) (by
        have hL : liftPoly (F.scalar a) = liftPoly (F.scalar b) :=
          IsFractionRing.injective (Polynomial L) BaseField hab_eq
        have hs : F.scalar a = F.scalar b :=
          Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective hL
        funext i; simp [staticJetPoint, hs])
    have hC1 : 1 ≤ Cstat k := le_trans (by dsimp only [k, b7000]; omega : 1 ≤ 4 * k) (le_max_left _ _)
    have hd2 : 1 ≤ d ^ 2 := by nlinarith
    have hnat : Γ_R.card ≤ Cstat k * d ^ 2 := hcard1.trans (Nat.mul_le_mul hC1 hd2)
    exact_mod_cast hnat
  ·
    let π : Poly4 →ₐ[BaseField] MvPolynomial (Fin 2) BaseField :=
      MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, 0, 0]
    let ι2 : MvPolynomial (Fin 2) BaseField →ₐ[BaseField] Poly4 :=
      MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1]
    have hπι : ∀ p : MvPolynomial (Fin 2) BaseField, π (ι2 p) = p := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C c => simp [π, ι2]
      | add p q hp hq => rw [map_add, map_add, hp, hq]
      | mul_X p i hp =>
        rw [map_mul, map_mul, hp]
        fin_cases i <;> simp [π, ι2]
    have hιπ_free : ∀ f : Poly4, IsZFree f → (∀ m ∈ f.support, m 2 = 0) → ι2 (π f) = f := by
      intro f hfZ hfE
      rw [f.as_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [MvPolynomial.monomial_eq, map_mul, map_mul, MvPolynomial.aeval_C,
        MvPolynomial.algebraMap_eq, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      congr 1
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_four,
        hfE m hm, hfZ m hm, pow_zero, pow_zero, mul_one, mul_one]
      simp [π, ι2]
    have hR_irr2 : Irreducible (π R) := by
      refine ⟨fun hu => hirr.not_isUnit (by rw [← hιπ_free R hRZ hRE]; exact hu.map ι2.toRingHom), fun a b hab => ?_⟩
      have hmul : R = ι2 a * ι2 b := by rw [← hιπ_free R hRZ hRE, hab, map_mul]
      rcases hirr.isUnit_or_isUnit hmul with ha | hb
      · left; simpa [hπι] using ha.map π.toRingHom
      · right; simpa [hπι] using hb.map π.toRingHom
    let C : Ideal Poly4 := Ideal.span {MvPolynomial.X 3, MvPolynomial.X 2, R}
    have hker_sub : ∀ p : Poly4, p - ι2 (π p) ∈ Ideal.span ({MvPolynomial.X 3, MvPolynomial.X 2} : Set Poly4) := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C c => simp [π, ι2]
      | add p q hp hq =>
        rw [map_add, map_add, show p + q - (ι2 (π p) + ι2 (π q)) = (p - ι2 (π p)) + (q - ι2 (π q)) by ring]
        exact Ideal.add_mem _ hp hq
      | mul_X p i hp =>
        rw [map_mul, map_mul]
        have hid : p * MvPolynomial.X i - ι2 (π p) * ι2 (π (MvPolynomial.X i)) =
            (p - ι2 (π p)) * MvPolynomial.X i + ι2 (π p) * (MvPolynomial.X i - ι2 (π (MvPolynomial.X i))) := by
          ring
        rw [hid]
        refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ ?_)
        fin_cases i
        · simp [π, ι2]
        · simp [π, ι2]
        · change MvPolynomial.X 2 - ι2 (π (MvPolynomial.X 2)) ∈ _
          simp only [π, ι2, MvPolynomial.aeval_X, Matrix.cons_val_two, Matrix.head_cons,
            Matrix.tail_cons, map_zero, sub_zero]
          exact Ideal.subset_span (Or.inr rfl)
        · change MvPolynomial.X 3 - ι2 (π (MvPolynomial.X 3)) ∈ _
          simp only [π, ι2, MvPolynomial.aeval_X, Matrix.cons_val_three, Matrix.head_cons,
            Matrix.tail_cons, map_zero, sub_zero]
          exact Ideal.subset_span (Or.inl rfl)
    have hC_eq : C = (Ideal.span {π R}).comap π.toRingHom := by
      apply le_antisymm
      · rw [Ideal.span_le]
        rintro f (rfl | rfl | rfl)
        · simp [π]
        · simp [π]
        · exact Ideal.subset_span rfl
      · intro f hf
        rw [Ideal.mem_comap, Ideal.mem_span_singleton] at hf
        obtain ⟨q, hq⟩ := hf
        have hq' : π f = π R * q := hq
        have hspan_le : Ideal.span ({MvPolynomial.X 3, MvPolynomial.X 2} : Set Poly4) ≤ C :=
          Ideal.span_mono (by intro x hx; rcases hx with rfl | rfl <;> simp)
        have hιπ_mem : ι2 (π f) ∈ C := by
          rw [hq', map_mul, hιπ_free R hRZ hRE]
          exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
        have := Ideal.add_mem C (hspan_le (hker_sub f)) hιπ_mem
        rwa [sub_add_cancel] at this
    have hC_prime : C.IsPrime := by
      rw [hC_eq]
      have : (Ideal.span {π R}).IsPrime :=
        (Ideal.span_singleton_prime hR_irr2.ne_zero).mpr hR_irr2.prime
      exact Ideal.IsPrime.comap π.toRingHom
    have hsep_nC : sepH 1 R ∉ C := by
      intro hmem
      rw [hC_eq, Ideal.mem_comap, Ideal.mem_span_singleton] at hmem
      obtain ⟨q, hq⟩ := hmem
      have hq' : π (sepH 1 R) = π R * q := hq
      have hd1 : (π (sepH 1 R)).degreeOf 1 < (π R).degreeOf 1 := by
        have hEq : π (sepH 1 R) = MvPolynomial.pderiv 1 (π R) := by
          rw [show sepH 1 R = MvPolynomial.pderiv 1 R by simp [sepH]]
          rw [R.as_sum, map_sum, map_sum, map_sum, map_sum]
          refine Finset.sum_congr rfl fun m hm => ?_
          have hmon : MvPolynomial.monomial m (R.coeff m) =
              MvPolynomial.C (R.coeff m) * MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1 := by
            rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
              Fin.prod_univ_four, hRE m hm, hRZ m hm, pow_zero, pow_zero, mul_one, mul_one, mul_assoc]
          rw [hmon]
          simp [π, Derivation.leibniz, MvPolynomial.pderiv_X]
        rw [hEq]
        have hpos1 : 0 < (π R).degreeOf 1 := by
          by_contra h0; push Not at h0
          have hz : MvPolynomial.pderiv 1 (π R) = 0 := by
            ext e; rw [MvPolynomial.coeff_pderiv, AddMonoidAlgebra.coeff_zero]
            have : e + Finsupp.single 1 1 ∉ (π R).support := by
              intro hmem'
              have := MvPolynomial.le_degreeOf_of_mem_support 1 hmem'
              simp at this; omega
            rw [MvPolynomial.notMem_support_iff.mp this]; simp
          rw [← hEq] at hz
          have hsepZ := isZFree_sepH 1 hRZ
          have hsepE : ∀ m ∈ (sepH 1 R).support, m 2 = 0 := by
            simp only [sepH, ↓reduceIte]; exact EFree_pderiv hRE 1
          have := hιπ_free (sepH 1 R) hsepZ hsepE
          rw [hz, map_zero] at this
          exact hsep0 (by simpa [sepH] using this.symm)
        rw [MvPolynomial.degreeOf_eq_sup, Finset.sup_lt_iff hpos1]
        intro e he
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at he
        have hne_c : (π R).coeff (e + Finsupp.single 1 1) ≠ 0 := by
          intro h0; exact he (by simp [h0])
        have hle := MvPolynomial.le_degreeOf_of_mem_support 1 (MvPolynomial.mem_support_iff.mpr hne_c)
        simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hle
        omega
      have hne_s : π (sepH 1 R) ≠ 0 := by
        intro h0
        have hsepZ := isZFree_sepH 1 hRZ
        have hsepE : ∀ m ∈ (sepH 1 R).support, m 2 = 0 := by
          simp only [sepH, ↓reduceIte]; exact EFree_pderiv hRE 1
        have := hιπ_free (sepH 1 R) hsepZ hsepE
        rw [h0, map_zero] at this
        exact hsep0 (by simpa [sepH] using this.symm)
      have hq_ne : q ≠ 0 := fun h0 => hne_s (by rw [hq', h0, mul_zero])
      have hdeg_mul := MvPolynomial.degreeOf_mul_eq (n := 1) hR_irr2.ne_zero hq_ne
      rw [← hq'] at hdeg_mul
      omega
    let cs : Fin 4 → Class4 := ![((d, d, 0, d), 0), UClass4, J0Class4, ((d, d, 0, d), 0)]
    have hChD : Chamber4 (d, d, 0, d) := by unfold Chamber4; dsimp only; omega
    have hcov : CoversCoords4 cs :=
      ⟨⟨2, by simp [cs, J0Class4]⟩, ⟨2, by simp [cs, J0Class4]⟩,
       ⟨2, by simp [cs, J0Class4]⟩, ⟨1, by simp [cs, UClass4]⟩⟩
    have hP0_prime : (Ideal.span ({MvPolynomial.X 3} : Set Poly4)).IsPrime :=
      (Ideal.span_singleton_prime (MvPolynomial.X_ne_zero 3)).mpr MvPolynomial.prime_X
    have hX3_reg : IsLeftRegular (Ideal.Quotient.mk (⊥ : Ideal Poly4) (MvPolynomial.X 3)) :=
      IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp (by
        simp [MvPolynomial.X_ne_zero]))
    have hdim3 : DimLE4 (Ideal.span ({MvPolynomial.X 3} : Set Poly4)) 3 := by
      simpa using dimLE4_after_section hX3_reg dimLE4_bot
    have hX2_nP0 : MvPolynomial.X 2 ∉ Ideal.span ({MvPolynomial.X 3} : Set Poly4) := by
      rw [Ideal.mem_span_singleton]
      intro ⟨q, hq⟩
      have := congrArg (MvPolynomial.eval ![0, 0, 1, 0]) hq
      simp at this
    have hP1_prime : (Ideal.span ({MvPolynomial.X 3, MvPolynomial.X 2} : Set Poly4)).IsPrime := by
      let π32 : Poly4 →+* MvPolynomial (Fin 2) BaseField := π.toRingHom
      have heq : Ideal.span ({MvPolynomial.X 3, MvPolynomial.X 2} : Set Poly4) = RingHom.ker π32 := by
        apply le_antisymm
        · rw [Ideal.span_le]; rintro f (rfl | rfl) <;> simp [π32, π]
        · intro f hf
          have h0 : π f = 0 := RingHom.mem_ker.mp hf
          have hsub := hker_sub f
          rw [h0, map_zero, sub_zero] at hsub
          exact hsub
      rw [heq]; exact RingHom.ker_isPrime π32
    have hX2_reg : IsLeftRegular (Ideal.Quotient.mk (Ideal.span ({MvPolynomial.X 3} : Set Poly4)) (MvPolynomial.X 2)) :=
      IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp hX2_nP0)
    have hP1_eq : Ideal.span ({MvPolynomial.X 3} : Set Poly4) ⊔ Ideal.span {MvPolynomial.X 2} =
        Ideal.span ({MvPolynomial.X 3, MvPolynomial.X 2} : Set Poly4) := by
      rw [← Ideal.span_union]; congr 1
    have hdim2 : DimLE4 (Ideal.span ({MvPolynomial.X 3, MvPolynomial.X 2} : Set Poly4)) 2 := by
      rw [← hP1_eq]; exact dimLE4_after_section hX2_reg hdim3
    have hR_nP1 : R ∉ Ideal.span ({MvPolynomial.X 3, MvPolynomial.X 2} : Set Poly4) := by
      intro hmem
      have hker : π R = 0 := by
        have hle : Ideal.span ({MvPolynomial.X 3, MvPolynomial.X 2} : Set Poly4) ≤ RingHom.ker π.toRingHom := by
          rw [Ideal.span_le]; rintro f (rfl | rfl) <;> simp [π]
        exact RingHom.mem_ker.mp (hle hmem)
      exact hR_irr2.ne_zero hker
    have hR_reg : IsLeftRegular (Ideal.Quotient.mk (Ideal.span ({MvPolynomial.X 3, MvPolynomial.X 2} : Set Poly4)) R) :=
      IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp hR_nP1)
    have hC_sup : Ideal.span ({MvPolynomial.X 3, MvPolynomial.X 2} : Set Poly4) ⊔ Ideal.span {R} = C := by
      dsimp only [C]; rw [← Ideal.span_union]; congr 1; ext x; simp [or_assoc, or_comm]
    have hdim1 : DimLE4 C 1 := by
      rw [← hC_sup]; exact dimLE4_after_section hR_reg hdim2
    have hdegC_le : curveDeg4 C ((d, d, 0, d), 0) ≤ (d : ℚ) ^ 2 := by
      have hstep0 := properCut4_poly4 cs ⊥ ({0, 2, 3} : Finset (Fin 4)) 1 (by decide) (by simpa using dimLE4_bot)
        (MvPolynomial.X 3) (by simpa [cs] using hasCap4_X_3) hX3_reg
      have hstep1 := properCut4_poly4 cs (Ideal.span {MvPolynomial.X 3}) ({0, 3} : Finset (Fin 4)) 2 (by decide)
        (by simpa using hdim3) (MvPolynomial.X 2) (by simpa [cs, J0Class4] using hasCap4_X_2) hX2_reg
      have hstep2 := properCut4_poly4 cs (Ideal.span {MvPolynomial.X 3, MvPolynomial.X 2}) ({0} : Finset (Fin 4)) 3 (by decide)
        (by simpa using hdim2) R (by simpa [cs] using hRcap) hR_reg
      rw [bot_sup_eq] at hstep0
      rw [hP1_eq] at hstep1
      rw [hC_sup] at hstep2
      have hbot := mixedDeg4_bot_eq_I4 cs (fun i => by fin_cases i <;> [exact hChD; exact chamber4_U; exact chamber4_J0; exact hChD])
      have hfin : insert (1 : Fin 4) ({0, 2, 3} : Finset (Fin 4)) = Finset.univ := by decide
      have hins1 : insert (2 : Fin 4) ({0, 3} : Finset (Fin 4)) = ({0, 2, 3} : Finset (Fin 4)) := by decide
      have hins2 : insert (3 : Fin 4) ({0} : Finset (Fin 4)) = ({0, 3} : Finset (Fin 4)) := by decide
      rw [hfin] at hstep0; rw [hins1] at hstep1; rw [hins2] at hstep2
      have hcur := mixedDeg4_curve_eq_curveDeg4 hdim1 (cs := cs)
        (fun i => by fin_cases i <;> [exact hChD; exact chamber4_U; exact chamber4_J0; exact hChD])
        (by
          have h1 : cs 1 = UClass4 := rfl
          have h2 : cs 2 = J0Class4 := rfl
          have h3 : cs 3 = ((d, d, 0, d), 0) := rfl
          rw [h1, h2, h3]
          simp only [leClass4, leCap4, addClass4, addCap4, UClass4, J0Class4, unitClass4, unitCap4]
          omega)
      have hI4 : I4 (cs 0) (cs 1) (cs 2) (cs 3) = (d : ℤ) ^ 2 := by
        simp only [cs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, I4, UClass4, J0Class4,
          M4, M4Z, cap4Z]
        ring
      calc curveDeg4 C ((d, d, 0, d), 0)
          = mixedDeg4 cs C {0} := hcur.symm
        _ ≤ mixedDeg4 cs (Ideal.span {MvPolynomial.X 3, MvPolynomial.X 2}) {0, 3} := hstep2
        _ ≤ mixedDeg4 cs (Ideal.span {MvPolynomial.X 3}) {0, 2, 3} := hstep1
        _ ≤ mixedDeg4 cs ⊥ Finset.univ := hstep0
        _ = (I4 (cs 0) (cs 1) (cs 2) (cs 3) : ℚ) := hbot
        _ = (d : ℚ) ^ 2 := by rw [hI4]; push_cast; rfl
    have honC : ∀ γ ∈ Γ_R, C ≤ pointKer4 (lowerJetPoint M F γ) := by
      intro γ hγ
      rw [show C = Ideal.span {MvPolynomial.X 3, MvPolynomial.X 2, R} from rfl, Ideal.span_le]
      rintro f (rfl | rfl | rfl)
      · simp [pointKer4, RingHom.mem_ker, lowerJetPoint]
      · simp [pointKer4, RingHom.mem_ker, lowerJetPoint]
      · rw [SetLike.mem_coe, pointKer4, RingHom.mem_ker, eval_lowerJetPoint_eq_static M F γ hRZ hRE]
        exact honR γ hγ
    by_cases hconstY : ∃ c : BaseField, MvPolynomial.X 0 - MvPolynomial.C c ∈ C
    · obtain ⟨c, hc⟩ := hconstY
      have hc1 := static_curve_count_constY M F hc (lowerJetPoint M F) (fun _ _ => rfl) hsub honC
      have hC1 : 1 ≤ Cstat k := le_trans (by dsimp only [k, b7000]; omega : 1 ≤ 4 * k) (le_max_left _ _)
      have hd2 : 1 ≤ d ^ 2 := by nlinarith
      exact_mod_cast (hc1.trans (Nat.mul_le_mul hC1 hd2))
    · push Not at hconstY
      rcases Finset.eq_empty_or_nonempty Γ_R with rfl | ⟨γ0, hγ0⟩
      · simp; positivity
      · have hdeg1 := one_le_curveDeg4_of_nonconstY M F hC_prime hdim1 hChD hd1
          (lowerJetPoint M F) (lowerJetPoint_injOn M F) (hsub hγ0) (honC γ0 hγ0)
          (hconstY (lowerJetPoint M F γ0 0))
        have hcnt := static_curve_count_gen M F hlo hhi hC_prime hdim1 hChD 1 (Or.inl rfl)
          ⟨fun _ => hd1, fun h => by omega⟩ hRcap (fun _ => hRE)
          (Ideal.subset_span (by simp)) hsep_nC
          (lowerJetPoint M F) (lowerJetPoint_injOn M F)
          (fun γ _ f hfZ hfE => eval_lowerJetPoint_eq_static M F γ hfZ (hfE rfl))
          hdeg1 hsub honC
        exact hcnt.trans (mul_le_mul_of_nonneg_left hdegC_le (Nat.cast_nonneg _))
theorem static_lower_count (M : Data71) {Γ : Finset K}
    (F : Decode M Γ) (hlo : 980 ≤ M.overhead) (hhi : M.overhead ≤ 5433)
    {d0 : ℕ} (hdp : d0 < p7000)
    {R : Poly4} (hRne : R ≠ 0) (hRcap : HasCap4 R ((d0, d0, 0, d0), 0))
    {Γ_R : Finset K} (hsub : Γ_R ⊆ Γ)
    (honR : ∀ γ ∈ Γ_R, MvPolynomial.eval (staticJetPoint M F γ) R = 0) :
    (Γ_R.card : ℚ) ≤ 546500 * (d0 : ℚ) ^ 2 := by
  classical
  set k := b7000 + M.overhead
  have hC_le_cp : (Cstat k : ℚ) ≤ 546500 := by exact_mod_cast Cstat_upper (by unfold k b7000;omega)
  suffices hgen : ∀ (D : ℕ) (P : Poly4) (Γ_P : Finset K),
      P ≠ 0 → P.totalDegree ≤ D → D < p7000 →
      IsZFree P → (∀ m ∈ P.support, m 2 = 0) →
      Γ_P ⊆ Γ → (∀ γ ∈ Γ_P, MvPolynomial.eval (staticJetPoint M F γ) P = 0) →
      (Γ_P.card : ℚ) ≤ (Cstat k : ℚ) * (P.totalDegree : ℚ) ^ 2 by
    have htd_le : R.totalDegree ≤ d0 := by
      refine Finset.sup_le fun m hm => ?_
      have hm_cap := hRcap m hm
      simp only [Support4Cap, Set.mem_ofPred_eq] at hm_cap
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_four]; omega
    have hres := hgen d0 R Γ_R hRne htd_le hdp (isZFree_of_hasCap4 hRcap)
      (fun m hm => Nat.eq_zero_of_le_zero (hRcap m hm).2.1) hsub honR
    have htdQ : (R.totalDegree : ℚ) ≤ (d0 : ℚ) := by exact_mod_cast htd_le
    calc (Γ_R.card : ℚ) ≤ (Cstat k : ℚ) * (R.totalDegree : ℚ) ^ 2 := hres
      _ ≤ (546500 : ℚ) * (d0 : ℚ) ^ 2 :=
          mul_le_mul hC_le_cp (sq_le_sq' (by linarith) htdQ) (sq_nonneg _) (by norm_num)
  intro D
  induction D using Nat.strong_induction_on with
  | ind D ih =>
    intro P Γ_P hPne hPtd hDp hPZ hPE hPsub honP
    by_cases htd0 : P.totalDegree = 0
    ·
      have hP_C : P = MvPolynomial.C (P.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htd0
      have hc0 : P.coeff 0 ≠ 0 := fun h0 => hPne (by rw [hP_C, h0, map_zero])
      have hempty : Γ_P = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro γ hγ
        have h0 := honP γ hγ
        rw [hP_C, MvPolynomial.eval_C] at h0
        exact hc0 h0
      simp only [hempty, Finset.card_empty, Nat.cast_zero]
      positivity
    · by_cases hirr : Irreducible P
      · have hPcap : HasCap4 P ((P.totalDegree, P.totalDegree, 0, P.totalDegree), 0) := by
          intro m hm
          have hdeg : m.degree ≤ P.totalDegree := MvPolynomial.le_totalDegree hm
          rw [Finsupp.degree_eq_sum, Fin.sum_univ_four] at hdeg
          simp only [Support4Cap, Set.mem_ofPred_eq]
          have h2 := hPE m hm; have h3 := hPZ m hm
          omega
        exact static_lower_irred_count M F hlo hhi (Nat.pos_of_ne_zero htd0) (lt_of_le_of_lt hPtd hDp)
          hirr hPcap hPsub honP
      ·
        have hnu : ¬ IsUnit P := by
          intro hu
          obtain ⟨u, hu⟩ := hu
          have h1 : (P * (u⁻¹ : Poly4ˣ)).totalDegree = 0 := by
            rw [← hu, Units.mul_inv]; simp
          rw [MvPolynomial.totalDegree_mul_of_isDomain hPne (Units.ne_zero _)] at h1
          omega
        have hfac : ∃ A B : Poly4, P = A * B ∧ ¬ IsUnit A ∧ ¬ IsUnit B := by
          rw [irreducible_iff] at hirr
          push Not at hirr
          exact hirr hnu
        obtain ⟨A, B, hAB, hAnu, hBnu⟩ := hfac
        have hAne : A ≠ 0 := fun h0 => hPne (by rw [hAB, h0, zero_mul])
        have hBne : B ≠ 0 := fun h0 => hPne (by rw [hAB, h0, mul_zero])
        have hAtd_pos : 0 < A.totalDegree := by
          by_contra h0; push Not at h0
          have hAC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h0)
          exact hAnu (by rw [hAC]; exact (isUnit_iff_ne_zero.mpr (fun h => hAne (by rw [hAC, h, map_zero]))).map MvPolynomial.C)
        have hBtd_pos : 0 < B.totalDegree := by
          by_contra h0; push Not at h0
          have hBC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h0)
          exact hBnu (by rw [hBC]; exact (isUnit_iff_ne_zero.mpr (fun h => hBne (by rw [hBC, h, map_zero]))).map MvPolynomial.C)
        have htd_add : P.totalDegree = A.totalDegree + B.totalDegree := by
          rw [hAB]; exact MvPolynomial.totalDegree_mul_of_isDomain hAne hBne
        have hdeg_add_var : ∀ i : Fin 4, (A * B).degreeOf i = A.degreeOf i + B.degreeOf i :=
          fun i => MvPolynomial.degreeOf_mul_eq hAne hBne
        have hP3 : P.degreeOf 3 = 0 := by
          rw [MvPolynomial.degreeOf_eq_sup]
          exact Nat.eq_zero_of_le_zero (Finset.sup_le fun n hn => le_of_eq (hPZ n hn))
        have hP2 : P.degreeOf 2 = 0 := by
          rw [MvPolynomial.degreeOf_eq_sup]
          exact Nat.eq_zero_of_le_zero (Finset.sup_le fun n hn => le_of_eq (hPE n hn))
        have hAZ : IsZFree A := by
          intro m hm
          have hle := MvPolynomial.le_degreeOf_of_mem_support 3 hm
          rw [hAB, hdeg_add_var 3] at hP3; omega
        have hBZ : IsZFree B := by
          intro m hm
          have hle := MvPolynomial.le_degreeOf_of_mem_support 3 hm
          rw [hAB, hdeg_add_var 3] at hP3; omega
        have hAE : ∀ m ∈ A.support, m 2 = 0 := by
          intro m hm
          have hle := MvPolynomial.le_degreeOf_of_mem_support 2 hm
          rw [hAB, hdeg_add_var 2] at hP2; omega
        have hBE : ∀ m ∈ B.support, m 2 = 0 := by
          intro m hm
          have hle := MvPolynomial.le_degreeOf_of_mem_support 2 hm
          rw [hAB, hdeg_add_var 2] at hP2; omega
        let Γ_A := Γ_P.filter fun γ => MvPolynomial.eval (staticJetPoint M F γ) A = 0
        let Γ_B := Γ_P.filter fun γ => MvPolynomial.eval (staticJetPoint M F γ) B = 0
        have hcov : Γ_P ⊆ Γ_A ∪ Γ_B := by
          intro γ hγ
          have h0 := honP γ hγ
          rw [hAB, map_mul] at h0
          rcases mul_eq_zero.mp h0 with h1 | h2
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hγ, h1⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hγ, h2⟩)
        have hcard_le : Γ_P.card ≤ Γ_A.card + Γ_B.card :=
          (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
        have hA_cnt := ih A.totalDegree (by omega) A Γ_A hAne le_rfl (by omega) hAZ hAE
          ((Finset.filter_subset _ _).trans hPsub) (fun γ hγ => (Finset.mem_filter.mp hγ).2)
        have hB_cnt := ih B.totalDegree (by omega) B Γ_B hBne le_rfl (by omega) hBZ hBE
          ((Finset.filter_subset _ _).trans hPsub) (fun γ hγ => (Finset.mem_filter.mp hγ).2)
        calc (Γ_P.card : ℚ) ≤ (Γ_A.card : ℚ) + (Γ_B.card : ℚ) := by exact_mod_cast hcard_le
          _ ≤ (Cstat k : ℚ) * (A.totalDegree : ℚ) ^ 2 + (Cstat k : ℚ) * (B.totalDegree : ℚ) ^ 2 :=
              add_le_add hA_cnt hB_cnt
          _ ≤ (Cstat k : ℚ) * ((A.totalDegree : ℚ) + (B.totalDegree : ℚ)) ^ 2 := by
              have hnnC : (0 : ℚ) ≤ (Cstat k : ℚ) := Nat.cast_nonneg _
              have hnnAB : (0 : ℚ) ≤ 2 * (A.totalDegree : ℚ) * (B.totalDegree : ℚ) := by positivity
              nlinarith
          _ = (Cstat k : ℚ) * (P.totalDegree : ℚ) ^ 2 := by rw [htd_add]; push_cast; rfl
end
end Atlas71.Static
end

/- AtlasActive71 -/
section
set_option maxHeartbeats 1250000
noncomputable section
namespace Iris71.Motion
open Finset
open scoped Classical
variable {ι κ : Type} {I J : Finset ι} {P : Motion}
variable {w N t : ι → ℚ} {x y v R : ℚ}
def liftZero (B : Finset ι) (f : B → ℚ) (i : ι) : ℚ :=
  if h : i ∈ B then f ⟨i,h⟩ else 0
theorem liftZero_eq (f : J → ℚ) (i : J) : liftZero J f i = f i := by
  rw [liftZero,dif_pos i.property]
theorem sum_lift (h : J ⊆ I) (hw : ∀ i ∈ I, i ∉ J → w i = 0)
    (f : ι → ℚ) : (∑ i ∈ I, w i*f i) = ∑ i ∈ J.attach, w i*f i := by
  rw [Finset.sum_attach J (fun i => w i*f i)]
  exact (sum_subset h (by intro i hi hn;rw [hw i hi hn,zero_mul])).symm
theorem Factor.inclusion {a : J → ℚ}
    (h : J ⊆ I) (hw : ∀ i ∈ I, i ∉ J → w i = 0)
    (ha : P.Factor J.attach (fun i => w i) (fun i => N i) a y) :
    P.Factor I w N (liftZero J a) y := by
  rcases ha with ⟨hy,hm⟩|⟨f,hf⟩|⟨S,hS,D,hD,h₁,h₂,h₃⟩
  · left
    refine ⟨hy,?_⟩
    intro i hi
    unfold liftZero
    split
    next hj => exact hm ⟨i,hj⟩ (mem_attach ..)
    exact le_rfl
  · right;left
    refine ⟨liftZero J f,hf.degree,?_,?_,?_⟩
    · intro i hi
      by_cases hj : i ∈ J
      · simp only [liftZero,dif_pos hj];exact hf.quad ⟨i,hj⟩ (mem_attach ..)
      simp [liftZero,hj]
    · intro i hi
      by_cases hj : i ∈ J
      · simp only [liftZero,dif_pos hj];exact hf.alt ⟨i,hj⟩ (mem_attach ..)
      left
      simp only [liftZero,dif_neg hj]
      exact div_nonneg (P.degree.le.trans hf.degree) P.degree.le
    rw [sum_lift h hw]
    simp only [liftZero_eq];exact hf.bezout
  right;right
  refine ⟨S.image Subtype.val,?_,D,hD,?_,h₂,?_⟩
  · intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact h j.property
  · rw [sum_image (fun _ _ _ _ he => Subtype.ext he)]
    exact h₁
  rw [sum_lift h hw,sum_image (fun _ _ _ _ he => Subtype.ext he)]
  simp only [liftZero_eq];exact h₃
theorem Layer.inclusion (h : J ⊆ I) (hw : ∀ i ∈ I, i ∉ J → w i = 0)
    (ha : P.Layer κ J.attach (fun i => w i) (fun i => t i) (fun i => N i) R v) :
    P.Layer κ I w t N R v := by
  obtain ⟨r₁,r₂,hp,S,m,y,a,hf,hz,hs⟩ := ha
  refine ⟨r₁,r₂,hp,S,m,y,fun j => liftZero J (a j),
    fun j hj => ⟨(hf j hj).1,Factor.inclusion h hw (hf j hj).2⟩,hz,?_⟩
  rw [sum_lift h hw]
  simp only [liftZero_eq]
  exact hs
end Iris71.Motion
end
end

/- AtlasLens71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
variable {τ ι ν : Type} [Fintype τ] [Fintype ι] [Fintype ν]
variable {Q : Motion}
def topRate : ℚ := 88024/21672
def intrinsic (F : R) := staticFee slots F / Dual.V
theorem intrinsic_nn (F : R) : 0 ≤ intrinsic F :=
  div_nonneg (area_pos ..) Dual.V_pos.le
theorem intrinsic_dvd (hd : F ∣ H) (hn : H ≠ 0) : intrinsic F ≤ intrinsic H := by
  apply div_le_div_of_nonneg_right _ Dual.V_pos.le
  unfold staticFee
  rw [area_formula,area_formula]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (wt_divisor (jetF_add slots) hd hn)) (by norm_num))
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (wt_divisor (idxF_add slots) hd hn)) (by norm_num))
theorem high_factor (F : R) : topRate * degreeOf 2 F ≤ intrinsic F := by
  have h₁ : degreeOf 2 F ≤ wt (jetF slots) F := by
    apply MvPolynomial.degreeOf_le_iff.mpr
    intro d hd
    exact le_trans (Nat.le_add_left _ _) (Finset.le_sup (f:=jetF slots) hd)
  have h₂ : 2*degreeOf 2 F ≤ wt (idxF slots) F := by
    rw [MvPolynomial.degreeOf_eq_sup]
    obtain h | h := F.support.eq_empty_or_nonempty
    · simp [h]
    obtain ⟨d,hd,he⟩ := F.support.exists_mem_eq_sup h (fun d => d 2)
    rw [he]
    exact le_trans (Nat.le_add_left _ _) (Finset.le_sup (f:=idxF slots) hd)
  rw [intrinsic,staticFee,area_formula,topRate,Dual.V]
  have h₃ : (degreeOf 2 F:ℚ) ≤ wt (jetF slots) F := by exact_mod_cast h₁
  have h₄ : 2*(degreeOf 2 F:ℚ) ≤ wt (idxF slots) F := by exact_mod_cast h₂
  linarith only [h₃,h₄]
structure Lens (τ ι ν : Type) [Fintype τ] [Fintype ι] [Fintype ν] where
  e : (τ ⊕ ν) ≃ Fin 5
  u : (Fin 3 ⊕ ι) ≃ τ
  lim : ι → ℕ
  n : ℕ
  card : Fintype.card τ = n+2
  add : n+Fintype.card ν = 3
  coeff : ℚ
  positive : 0 < coeff
  magnitude : R → ℚ
  price : ∀ {F : R}, F ≠ 0 → faceRate u e lim F = magnitude F
  rel : ∀ F : R, coeff * intrinsic F ≤ magnitude F
  dvd : ∀ {F H : R}, F ∣ H → H ≠ 0 → magnitude F ≤ magnitude H
  primary : ∀ {P axis}, Parent P axis → independent e P
  bill : ℚ → Bool → Ideal R → ℚ
  nn : ∀ {P axis E}, 0 < E → Parent P axis → 0 ≤ bill E axis P
  degree : ∀ {P axis E G C}, ScaleEq G C E → Parent P axis →
    bill E axis P / (E*Dual.V) * (spaceMass (n+2) lim:ℚ) / (unitC C)^2 *
      normal2 axis G C = deg (P.map (generic e Ω)) (paddedBox u (Param Ω ν) lim)
def baseLens : Lens (Fin 3) (Fin 0) (Fin 2) where
  e := slots
  u := threeSlots
  lim := rest orderBoth limits
  n := 1
  card := Fintype.card_fin _
  add := by simp
  coeff := 1
  positive := zero_lt_one
  magnitude := intrinsic
  price := alignBoth.first_rate _
  rel := by intro F;rw [one_mul]
  dvd := intrinsic_dvd
  primary := fun hp => independent_slots hp.seeds
  bill := fun E axis P => multiplier axis E*degreeG P
  nn := fun he hp => mul_nonneg (mult_pos he _).le (degreeG_nn hp)
  degree := degree_jet
def Pane.rate (p : Pane) (F : R) := 3/4 * intrinsic F +
  (wt (seedF slots (p.o (.inl 0))) F:ℚ)*88024 / (4*((rest p.o limits 0:ℚ)+1))
def Pane.lens (p : Pane) : Lens (Fin 4) (Fin 1) (Fin 1) where
  e := p.e
  u := fourSlots
  lim := rest p.o limits
  n := 2
  card := Fintype.card_fin _
  add := by simp
  coeff := 3/4
  positive := by norm_num
  magnitude := p.rate
  price := p.h.other_rate _
  rel := by intro F;unfold rate;exact le_add_of_nonneg_right (by positivity)
  dvd := by
    intro F H hd hn
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left (intrinsic_dvd hd hn) (by norm_num)
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (wt_divisor (seedF_add slots _) hd hn)) (by norm_num)
  primary := fun hp => p.ind hp.prime hp.seeds
  bill := p.actual
  nn := p.actual_nn
  degree := p.weight_parent
end Iris71.Geo
end
end
end UnitSky033

section UnitSky034
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasLensControl71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
variable {τ ι ν : Type} [Fintype τ] [Fintype ι] [Fintype ν]
variable {Q : Motion}
namespace Lens
variable (l₀ : Lens τ ι ν)
local notation "Fν" => Param Ω ν
local instance : Infinite (Param Ω ν) := Infinite.of_injective _ (algebraMap Ω (Param Ω ν)).injective
abbrev π := generic l₀.e Ω
abbrev image (P : Ideal R) := P.map l₀.π
abbrev D := paddedBox l₀.u Fν l₀.lim
abbrev W := spaceMass (l₀.n+2) l₀.lim
structure Compatible (Q : Motion) (E : ℚ) : Prop where
  size : Q.dim = l₀.n + 2
  heavy : Q.E = E
  volume : Q.V = Dual.V
  threshold : Q.Y ≤ l₀.coeff * topRate
  staticCost : E * Dual.V ≤ Q.C * l₀.coeff
def Screen (Q : Motion) (P : Ideal R) := ∃ F d, PlaneLaw P F d ∧ Q.Y ≤ l₀.magnitude F
theorem direct : Restriction l₀.π := restricted l₀.e Ω
theorem prime (hp : Parent P axis) : (l₀.image P).IsPrime :=
  (generic_prime l₀.e hp.prime (l₀.primary hp)).1
theorem center (hp : Parent P axis) : (l₀.image P).comap l₀.π = P :=
  (generic_prime l₀.e hp.prime (l₀.primary hp)).2
theorem dim_eq (hp : Parent P axis) : dim (l₀.image P) = l₀.n := by
  have he := generic_dimension l₀.e hp.prime (l₀.primary hp)
  rw [hp.size] at he
  have := l₀.add
  unfold image π
  omega
theorem probe (q : Weigh N G C) (hp : Parent P axis) :
    Nonempty (Probe N l₀.π (l₀.image P) (l₀.n+2) (normal2 axis G C)) := by
  have ha := l₀.add
  obtain ⟨p,_⟩ := q.parent l₀.direct (l₀.prime hp) (n:=l₀.n+2)
    (r:=Fintype.card ν) (axis:=axis) (by rw [l₀.center hp];exact hp)
    (by rw [l₀.dim_eq hp,l₀.center hp,hp.size];exact ha) (by omega)
  exact ⟨p⟩
theorem cost_nonneg (F : R) : 0 ≤ l₀.magnitude F :=
  (mul_nonneg l₀.positive.le (intrinsic_nn F)).trans (l₀.rel F)
theorem price_eq (h : F ≠ 0) :
    rate l₀.u l₀.D l₀.n l₀.W (l₀.π F) = l₀.magnitude F := by
  have he := l₀.price h
  rw [faceRate,l₀.card,Nat.add_sub_cancel] at he
  exact he
theorem charge_eq (hs : ScaleEq G C E) (hm : l₀.Compatible Q E) (hp : Parent P axis) :
    Atlas71.Multi.charge Q.E Q.V l₀.W C (l₀.bill E axis P) * normal2 axis G C = deg (l₀.image P) l₀.D := by
  rw [Atlas71.Multi.charge,hm.heavy,hm.volume]
  refine Eq.trans ?_ (l₀.degree hs hp)
  unfold Atlas71.Physical.factor
  ring
theorem floor (hm : l₀.Compatible Q E) (h : l₀.Screen Q P) (hF : F ≠ 0) (hP : F ∈ P) :
    Q.Y ≤ l₀.magnitude F ∧ Q.Y * degreeOf 2 F ≤ l₀.magnitude F := by
  have he : Q.Y * degreeOf 2 F ≤ l₀.magnitude F := calc
    _ ≤ l₀.coeff * topRate * degreeOf 2 F := mul_le_mul_of_nonneg_right hm.threshold (Nat.cast_nonneg _)
    _ ≤ l₀.coeff * intrinsic F := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (high_factor _) l₀.positive.le
    _ ≤ _ := l₀.rel F
  refine ⟨?_,he⟩
  by_cases hd : degreeOf 2 F = 0
  · obtain ⟨f,d,hf,hc⟩ := h
    exact hc.trans (l₀.dvd ((hf.test F hd).mp hP) hF)
  exact (le_mul_of_one_le_right Q.degree.le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd)).trans he
theorem axis_control (hm : l₀.Compatible Q E) (h : l₀.Screen Q P)
    (q : Weigh N G C) (hp : Parent P true) (hf : Prime F) (hs : SmallFactor F) :
    (van N P F:ℚ)/C ≤ l₀.magnitude F / Q.Y := by
  by_cases ht : F ∈ P
  · have hc := l₀.floor hm h hf.ne_zero ht
    obtain ⟨f,d,hf',_⟩ := h
    obtain ⟨i,hi⟩ := factor_deriv hs hf
    have hd : jetPlaces.card = dim P := by rw [hp.size];decide
    have hu := Polar.bound (p:=p7000) hp.prime (q.solves hp.prime hp.light)
      hd q.outside hf hi hf'.polar hf'.free hf'.prime.not_isUnit (small_var hs 2)
    apply le_trans (b:=((max (degreeOf 2 F) 1:ℕ):ℚ))
    · apply (div_le_iff₀ (Nat.cast_pos.mpr q.pos)).mpr
      rw [mul_comm]
      exact_mod_cast hu
    rw [le_div_iff₀ Q.degree,mul_comm,Nat.cast_max,Nat.cast_one,mul_max_of_nonneg _ _ Q.degree.le,mul_one]
    exact max_le hc.2 hc.1
  rw [Nat.eq_zero_of_not_pos (mt (van_pos N hp.prime hf.ne_zero).mp ht),Nat.cast_zero,zero_div]
  exact div_nonneg (l₀.cost_nonneg _) Q.degree.le
end Lens
end Iris71.Geo
end
end

/- AtlasLensTargets71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
variable {τ ι ν : Type} [Fintype τ] [Fintype ι] [Fintype ν]
variable {Q : Motion}
namespace Lens
variable (l₀ : Lens τ ι ν)
local notation "Fν" => Param Ω ν
local instance : Infinite (Param Ω ν) := Infinite.of_injective _ (algebraMap Ω (Param Ω ν)).injective
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {j₀ : ℕ} {d₀ : ℕ → ℕ}
def Invoices (Q : Motion) (U₀ : Finset κ) (M : κ → Ideal R) (count : κ → ℚ) : Prop :=
  ∀ F : R, Prime F → Fixed F → SmallFactor F →
    staticFee slots F < Q.L → ∀ I ⊆ U₀, (∀ i ∈ I, F ∈ M i) →
    (∑ i ∈ I, count i) ≤ Q.A * staticFee slots F ^ 3
theorem targets (q : Weigh N G C) (hs : ScaleEq G C E) (hm : l₀.Compatible Q E)
    (hn : Set.InjOn M U₀) (hp : ∀ i, Parent (M i) (ax i))
    (hw : ∀ i ∈ U₀, w i = l₀.bill E (ax i) (M i)) :
    Nonempty (Targets N l₀.π (fun i => l₀.image (M i)) U₀ Q l₀.n C l₀.D l₀.W
      w (fun i => normal2 (ax i) G C)) := by
  refine ⟨⟨l₀.direct,hs.pos,hm.size,fun i => (l₀.probe q (hp i)).some,fun i _ => l₀.dim_eq (hp i),?_,?_,?_⟩⟩
  · intro i hi j hj he
    exact hn hi hj ((l₀.center (hp i)).symm.trans ((congrArg (Ideal.comap l₀.π) he).trans (l₀.center (hp j))))
  · intro i hi
    rw [hw i hi];exact l₀.nn hs.large (hp i)
  intro i hi
  rw [hw i hi]
  exact (l₀.charge_eq hs hm (hp i)).le
theorem static_bound (hm : l₀.Compatible Q E) (F : R) :
    Q.E * staticFee slots F ≤ Q.C * l₀.magnitude F := by
  rw [hm.heavy]
  calc
    _ = E * Dual.V * intrinsic F := by rw [intrinsic,Dual.V];ring
    _ ≤ Q.C * l₀.coeff * intrinsic F := mul_le_mul_of_nonneg_right hm.staticCost (intrinsic_nn _)
    _ ≤ _ := by rw [mul_assoc];exact mul_le_mul_of_nonneg_left (l₀.rel _) Q.constant.le
theorem order_eq (q : Parent P axis) (F : R) :
    (van N ((l₀.image P).comap l₀.π) F:ℚ)/C = (van N P F:ℚ)/C := by rw [l₀.center q]
theorem fixed_bill (q : Weigh N G C) (hs : ScaleEq G C E) (hm : l₀.Compatible Q E)
    (hp : ∀ i, Parent (M i) (ax i)) (hw : ∀ i ∈ U₀, 0 ≤ w i) (hc : Invoices Q U₀ M count)
    (hf : Prime F) (hh : Fixed F) (hb : SmallFactor F) :
    Q.Factor U₀ w count (orders N l₀.π (fun i => l₀.image (M i)) C F) (l₀.magnitude F) := by
  let I := U₀.filter (fun i => F ∈ M i)
  refine Or.inr (Or.inr ⟨I,filter_subset _ _,staticFee slots F,area_pos ..,
    fun ht => hc F hf hh hb ht I (filter_subset _ _) (fun i h => (mem_filter.mp h).2),
    l₀.static_bound hm F,?_⟩)
  rw [mul_sum,show I = U₀.filter (fun i => F ∈ M i) from rfl,Finset.sum_filter]
  apply sum_le_sum
  intro i hi
  rw [Multi.orders,l₀.center (hp i)]
  split
  · rw [mul_comm Q.E]
    refine mul_le_mul_of_nonneg_left ?_ (hw i hi)
    rw [hm.heavy,div_le_iff₀ (Nat.cast_pos.mpr hs.pos),← hs.ratio]
    exact Nat.cast_le.mpr (hh.bound q hf hb (hp i))
  next he =>
    rw [Nat.eq_zero_of_not_pos (mt (van_pos N (hp i).prime hf.ne_zero).mp he),
      Nat.cast_zero,zero_div,mul_zero]
theorem touching (q : Weigh N G C) (hp : Parent P false) : Touch N l₀.π (l₀.image P) C := by
  obtain ⟨f,hf,hd⟩ := (show OneLight P from hp.light)
  rw [Touch,l₀.center hp]
  rcases hd with hd|hd
  · exact ⟨f,hf,3,q.first,hd⟩
  · exact ⟨f,hf,4,q.second,hd⟩
end Lens
end Iris71.Geo
end
end

/- AtlasLensFactor71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
variable {τ ι ν : Type} [Fintype τ] [Fintype ι] [Fintype ν]
variable {Q : Motion}
namespace Lens
variable (l₀ : Lens τ ι ν)
local notation "Fν" => Param Ω ν
local instance : Infinite (Param Ω ν) := Infinite.of_injective _ (algebraMap Ω (Param Ω ν)).injective
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {j₀ : ℕ} {d₀ : ℕ → ℕ}
theorem volume_eq (p : LayerData l₀.u l₀.lim (liftSystem Fν l₀.π (N.V j₀)) (l₀.n+2) x d₀) :
    d₀ 0 = l₀.W := p.volume
theorem layer_ne (p : LayerData l₀.u l₀.lim (liftSystem Fν l₀.π (N.V j₀)) (l₀.n+2) x d₀) :
    N.V j₀ ≠ ⊥ := by
  intro he
  have h : liftSystem Fν l₀.π (N.V j₀) = ⊥ := by simp [liftSystem,he]
  apply p.pos
  rw [h]
  exact bot_unique (enlarge_le (by intro f hf _ _;rw [Submodule.mem_bot] at hf;simp [hf]))
theorem per_factor (q : Weigh N G C) (hs : ScaleEq G C E) (hm : l₀.Compatible Q E)
    (p : LayerData l₀.u l₀.lim (liftSystem Fν l₀.π (N.V j₀)) (l₀.n+2) x d₀)
    (hbox : N.V j₀ ≤ boxSpace slots Ω 88021 28892 limits)
    (hp : ∀ i, Parent (M i) (ax i)) (hl : ∀ i ∈ U₀, l₀.Screen Q (M i))
    (hd : Targets N l₀.π (fun i => l₀.image (M i)) U₀ Q l₀.n C l₀.D (d₀ 0) w
      (fun i => normal2 (ax i) G C))
    (hc : Invoices Q U₀ M count) (hf : Prime F)
    (hdiv : ∀ f ∈ enlarge (liftSystem Fν l₀.π (N.V j₀)), l₀.π F ∣ f) :
    Q.Factor U₀ w count (Multi.orders N l₀.π (fun i => l₀.image (M i)) C F)
      (rate l₀.u l₀.D l₀.n (d₀ 0) (l₀.π F)) := by
  have he : rate l₀.u l₀.D l₀.n (d₀ 0) (l₀.π F) = l₀.magnitude F := by
    rw [l₀.volume_eq p];exact l₀.price_eq hf.ne_zero
  by_cases ht : ∃ i ∈ U₀, F ∈ M i
  · obtain ⟨i,hi,hh⟩ := ht
    have hu : l₀.π F ∈ l₀.image (M i) := by
      rw [← Ideal.mem_comap,l₀.center (hp i)]
      exact hh
    obtain ⟨g,hg,hg',hg''⟩ := incident_factor l₀.e (l₀.layer_ne p) hf
      (l₀.prime (hp i)).ne_top hu hdiv
    have hb : SmallFactor F := factorBox hg'' hg' (hbox hg)
    by_cases h : Fixed F
    · rw [he]
      exact l₀.fixed_bill q hs hm hp hd.nonneg hc hf h hb
    obtain ⟨j,hj,hw⟩ := moving_deriv q hb h
    have hy := incident_nz l₀.e hf (l₀.prime (hp i)).ne_top hu hj
    have hdim : Fintype.card (Fin 5) = l₀.n + 2 + Fintype.card ν := by
      have := l₀.add;rw [Fintype.card_fin];omega
    refine hd.moving (E:=l₀.u) p7000 p.stage p.second hdim ?_ hf.ne_zero hj hw hy
      (generic_deriv l₀.e l₀.u j F) ?_ ?_
    · intro i' _
      rw [l₀.center (hp i'),(hp i').size,l₀.add]
    · rw [he]
      exact (l₀.floor hm (hl i hi) hf.ne_zero hh).1
    intro k hk
    have hpk := hp k
    cases hh' : ax k with
    | true =>
      rw [hh'] at hpk
      left
      rw [Multi.orders,l₀.center hpk,he]
      exact l₀.axis_control hm (hl k hk) q hpk hf hb
    | false =>
      rw [hh'] at hpk
      right
      refine ⟨l₀.touching q hpk,?_⟩
      simp [normal2,hs.ratio,hm.heavy]
  push Not at ht
  left
  rw [he]
  refine ⟨l₀.cost_nonneg _,?_⟩
  intro i hi
  rw [Multi.orders,l₀.center (hp i),Nat.eq_zero_of_not_pos
    (mt (van_pos N (hp i).prime hf.ne_zero).mp (ht i hi)),Nat.cast_zero,zero_div]
end Lens
end Iris71.Geo
end
end

/- AtlasLensSource71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
variable {τ ι ν : Type} [Fintype τ] [Fintype ι] [Fintype ν]
variable {Q : Motion}
namespace Lens
variable (l₀ : Lens τ ι ν)
local notation "Fν" => Param Ω ν
local instance : Infinite (Param Ω ν) := Infinite.of_injective _ (algebraMap Ω (Param Ω ν)).injective
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {j₀ : ℕ} {d₀ : ℕ → ℕ}
theorem layer (q : Weigh N G C) (hs : ScaleEq G C E) (hm : l₀.Compatible Q E)
    (p : LayerData l₀.u l₀.lim (liftSystem Fν l₀.π (N.V j₀)) (l₀.n+2) x d₀)
    (ht : j₀ ≤ N.T) (hx : 0 < x) (hbox : N.V j₀ ≤ boxSpace slots Ω 88021 28892 limits)
    (hn : Set.InjOn M U₀) (hp : ∀ i, Parent (M i) (ax i))
    (hw : ∀ i ∈ U₀, w i = l₀.bill E (ax i) (M i))
    (hl : ∀ i ∈ U₀, l₀.Screen Q (M i)) (hc : Invoices Q U₀ M count)
    (hz : ∀ i ∈ U₀, age N C (M i) ≤ t i) :
    Q.Layer ℕ U₀ w t count x (j₀ / unitC C) := by
  have h := l₀.targets q hs hm hn hp hw
  rw [←l₀.volume_eq p] at h
  exact layer_motion p h.some hx ht le_rfl
    (by intro i hi; rw [l₀.center (hp i)]; exact hz i hi)
    (fun _ => l₀.per_factor q hs hm p hbox hp hl h.some hc)
theorem Invoices.lift (hc : Invoices Q U₀ M count) {I : Finset κ} (hi : I ⊆ U₀) :
    Invoices Q I.attach (fun j => M j) (fun j => count j) := by
  intro F hf hh hb hl S hS hs
  have h := hc F hf hh hb hl (S.image Subtype.val)
    (by intro i h;obtain ⟨k,_,rfl⟩ := mem_image.mp h;exact hi k.property)
    (by intro i h;obtain ⟨k,hk,rfl⟩ := mem_image.mp h;exact hs k hk)
  rw [sum_image (fun _ _ _ _ he => Subtype.ext he)] at h
  exact h
theorem source (q : Weigh N G C) (hs : ScaleEq G C E) (hm : l₀.Compatible Q E)
    (hF : Focus N l₀.π l₀.u l₀.lim (unitC C) (l₀.n+2) rows)
    (hbox : ∀ j, N.V j ≤ boxSpace slots Ω 88021 28892 limits)
    (hw : ∀ i ∈ U₀, 0 ≤ w i) (ht : ∀ i ∈ U₀, 0 ≤ t i)
    (hprice : ∀ i ∈ U₀, Q.f * w i ≤ count i)
    (hn : ∀ i ∈ U₀, w i ≠ 0 → ∀ j ∈ U₀, w j ≠ 0 → M i = M j → i = j)
    (hp : ∀ i ∈ U₀, w i ≠ 0 → Parent (M i) (ax i) ∧ w i = l₀.bill E (ax i) (M i) ∧
      l₀.Screen Q (M i) ∧ age N C (M i) ≤ t i)
    (hc : Invoices Q U₀ M count) : Q.Source ℕ rows U₀ w t count := by
  refine ⟨hw,ht,hprice,?_⟩
  intro I hI _ i hi hR
  obtain ⟨j,d,hj,he,hd⟩ := hF.layer i hi hR
  let J := I.filter (fun k => w k ≠ 0)
  have hj' : J ⊆ I := filter_subset _ _
  have hU := hj'.trans hI
  have hne (k : J) : w k ≠ 0 := (mem_filter.mp k.property).2
  have hp' (k : J) := hp k (hU k.property) (hne k)
  rw [←he]
  apply Motion.Layer.inclusion hj' (fun k hk hn => by
    by_contra h;exact hn (mem_filter.mpr ⟨hk,h⟩))
  exact l₀.layer (M:=fun k : J => M k) (ax:=fun k => ax k) q hs hm hd hj hR (hbox j)
    (fun k _ i _ h => Subtype.ext (hn k (hU k.property) (hne k) i (hU i.property) (hne i) h))
    (fun k => (hp' k).1) (fun k _ => (hp' k).2.1) (fun k _ => (hp' k).2.2.1)
    (hc.lift hU) (fun k _ => (hp' k).2.2.2)
end Lens
end Iris71.Geo
end
end

/- AtlasPaneSum71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
namespace Pane
variable (p : Pane)
variable {ι : Type} {U₀ : Finset ι} {M : ι → Ideal R}
variable {f : ι → Bool} {t : ι → ℚ} {d₀ : ι → ℕ}
local instance : Infinite (Generic 1) := Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
def payment (E b r : ℚ) (P : Ideal R) (k : ℕ) := share b k r (p.cost E P k)
theorem pay_nn (hs : 0 < E) (hb : 0 ≤ b) (hr : 0 ≤ r) (hp : Child P k) :
    0 ≤ p.payment E b r P k := by
  have := p.child_nonneg hs hp
  unfold payment share
  split <;> positivity
theorem coarse (q : Weigh N G C) (hs : ScaleEq G C E) (hz : 0 ≤ z) (hs' : 0 < s)
    (hF : Focus N p.π fourSlots (rest p.o limits) (unitC C) 4 rows)
    (hn : Set.InjOn M U₀) (hp : ∀ i ∈ U₀, Parent (M i) (f i))
    (ht : ∀ i ∈ U₀, Early N C (M i) z s (t i)) (hl : ∀ i ∈ U₀, z ≤ t i) :
    CoarseSource rows z s (E*Dual.V) U₀ (fun i => p.actual E (f i) (M i)) t := by
  refine hF.coarse (L:=fun i => p.image (M i)) hs' hz (mul_pos hs.large Dual.V_pos) ?_
    (fun i hi => p.site_parent q hs (hp i hi) (ht i hi)) hl
  intro i hi j hj h
  have h₁ := hp i hi
  have h₂ := hp j hj
  have h₃ := p.compare h₁.prime (p.ind h₁.prime h₁.seeds) h₂.prime (p.ind h₂.prime h₂.seeds) h
  exact hn hi hj (prime_eq_of_dim h₁.prime h₂.prime.ne_top h₃ (by rw [h₁.size,h₂.size]))
theorem child_compare (hn : ∀ i ∈ U₀, ∀ j ∈ U₀, M i ≤ M j → i = j)
    (hp : ∀ i ∈ U₀, Child (M i) (d₀ i)) :
    ∀ i ∈ U₀, ∀ j ∈ U₀, p.image (M i) ≤ p.image (M j) → i = j := by
  intro i hi j hj h
  exact hn i hi j hj (p.compare (hp i hi).prime (p.child_ind (hp i hi)) (hp j hj).prime
    (p.child_ind (hp j hj)) h)
theorem pressure (q : Weigh N G C) (hs : ScaleEq G C E) (hs' : 0 < s) (hb : 0 ≤ b)
    (hF : Focus N p.π fourSlots (rest p.o limits) (unitC C) 4 rows)
    (hn : ∀ i ∈ U₀, ∀ j ∈ U₀, M i ≤ M j → i = j)
    (hp : ∀ i ∈ U₀, Child (M i) (d₀ i))
    (ht : ∀ i ∈ U₀, Later N C (M i) (d₀ i) z s b (t i))
    (hl : ∀ i ∈ U₀, 0 ≤ t i) (hr : ∀ i ∈ U₀, t i ≤ childCap s) :
    Pressure rows z s b (∑ i ∈ U₀, p.payment E b (t i) (M i) (d₀ i)) :=
  hF.pressure (L:=fun i => p.image (M i)) (q:=fun i => p.cost E (M i) (d₀ i)) (k:=d₀)
    hs' hb (p.child_compare hn hp) (fun i hi => p.site_child q hs (hp i hi) (ht i hi))
    (fun i hi => (hp i hi).small) hl hr
end Pane
end Iris71.Geo
end
end

/- IrisDualRoot -/
section
namespace Iris71.Dual
structure Step where
  g : ℕ
  v : ℕ
  y : ℕ
def Step.large (a : Step) : Bool :=
  decide ((unit+timesUp 119700000 a.g)*unit ≤ a.v^2)
def Phase.recN (P : Phase) (g : ℕ) := reciprocalN (P.L₂*g)
def Phase.argument (P : Phase) (g h : ℕ) :=
  overUp (timesUp (timesUp g g) h) (P.recN g)
def Step.root (a : Step) (P : Phase) (h : ℕ) : Bool :=
  decide (P.recN a.g = 0 ∨ (P.argument a.g h)^3 * unit ≤ a.y^4)
def Step.top (a : Step) (P : Phase) (h : ℕ) : ℕ :=
  if P.recN a.g = 0 then 265*unit else
    min (265*unit) (timesUp 649064 (timesUp a.g h)+timesUp 167182 a.y)
variable {a : Step} {P : Phase} {z : Entry} {h t y : ℕ}
theorem Step.large_bound (hv : a.large = true) :
    1+val 119700000 * val a.g ≤ (val a.v)^2 := by
  apply le_trans (add_le_add le_rfl (le_timesUp _ _))
  rw [← val_unit, ← val_add]
  have h' := Nat.cast_le (α := ℚ) |>.mpr (of_decide_eq_true hv)
  push_cast at h'
  have := unit_q
  unfold val Certificate.rat
  field_simp
  push_cast
  linarith only [h']
theorem root_bound (hv : t^3 * unit ≤ y^4) : (val t)^3 ≤ (val y)^4 := by
  have h' := Nat.cast_le (α := ℚ) |>.mpr hv
  push_cast at h'
  have := unit_q
  unfold val Certificate.rat
  field_simp
  linarith only [h']
theorem Phase.recN_bound (P : Phase) (g : ℕ) :
    val (P.recN g) ≤ reciprocal (P.L₂*val g) :=
  reciprocalN_le (val_scale _ _).ge
theorem Phase.argument_bound (P : Phase) (g h : ℕ) (hu : 0 < P.recN g) :
    val g ^2 * val h / reciprocal (P.L₂*val g) ≤ val (P.argument g h) := by
  have hn := P.recN_bound g
  apply (div_le_iff₀ ((val_pos hu).trans_le hn)).mpr
  apply le_trans _ (mul_le_mul_of_nonneg_left hn (val_nn _))
  apply le_trans _ (le_overUp _ hu)
  rw [sq]
  exact (mul_le_mul_of_nonneg_right (le_timesUp _ _) (val_nn _)).trans (le_timesUp _ _)
theorem Step.top_bound (hz : Charged P z) (hb : P.Sleeping z)
    (hg : z.G ≤ val a.g) (hh : z.J - z.G/2 ≤ val h)
    (hu : a.root P h = true) : z.N ≤ val (a.top P h) := by
  have hn : z.N ≤ val (265*unit) := by rw [val_whole]; norm_num; exact hz.limit
  unfold top
  split
  · exact hn
  rename_i he
  rw [val_min,val_add]
  refine le_min hn ?_
  have hp : 0 < P.recN a.g := Nat.pos_of_ne_zero he
  have hx := (val_pos hp).trans_le (P.recN_bound _)
  have hy := root_bound ((of_decide_eq_true hu).resolve_left he)
  have ht : (val a.g ^ 2 * val h / reciprocal (P.L₂ * val a.g)) ^ 3 ≤ val a.y ^ 4 :=
    (pow_le_pow_left₀ (div_nonneg (mul_nonneg (sq_nonneg _) (val_nn _)) hx.le)
      (P.argument_bound _ _ hp) _).trans hy
  apply le_trans (hb _ hg _ hh hx _ (val_nn a.y) ht)
  rw [mul_assoc]
  exact add_le_add (timesUp₂ _ _ _) (le_timesUp _ _)
theorem Step.sleeping_price (hz : Charged P z) (hb : P.Sleeping z)
    (hg : z.G ≤ val a.g) (hh : z.J - z.G/2 ≤ val h)
    (hu : a.root P h = true) : Price z (val 0) (val 0) (val (a.top P h)) :=
  ⟨by simpa using hz.front, by simpa using hz.reverseHalf, top_bound hz hb hg hh hu⟩
end Iris71.Dual
end

/- IrisDualProjected -/
section
namespace Iris71.Dual
def Phase.projectN (P : Phase) (W : Window) (d c : ℕ) :=
  P.payoutN W.r (P.directN W.r (timesUp 101000000 d) c)
variable {P : Phase} {W : Window} {z : Entry} {a : Step} {c d g : ℕ} {D : ℚ → ℚ}
theorem Phase.Projected.bound (hp : 0 < P.C) (hi : W.Inside z) (hz : z.Basic)
    (hc : 0 < c) (hh : z.H ≤ val c) (hq : P.Projected z D)
    (hd : Active z (val W.r) → 0 < D (val W.r) ∧ D (val W.r) ≤ val d) :
    val (P.projectN W d c) * z.N ≤ z.Q := by
  apply Phase.Paid.localBound hp (hq _ hh) hz hi
  intro ht
  obtain ⟨hl,hr⟩ := hd ht
  exact P.directN_le W.r (mul_pos (val_pos (by decide)) hl)
    ((mul_le_mul_of_nonneg_left hr (val_nn _)).trans (le_timesUp _ _)) hc
theorem Phase.Projected.low (hp : 0 < P.C) (hi : W.Inside z) (hz : z.Basic)
    (hc : 0 < W.C) (hg : z.G ≤ val g) (hq : ∀ x ≥ z.G, P.Projected z (fun _ => lowDegree x)) :
    val (P.projectN W (lowDegreeN g) W.C) * z.N ≤ z.Q :=
  (hq _ hg).bound hp hi hz hc hi.front (fun _ => ⟨lowDegree_pos _,lowDegreeN_bound g⟩)
theorem Phase.Projected.high (hp : 0 < P.C) (hi : W.Inside z) (hz : z.Basic)
    (hc : 0 < W.H) (hh : z.H ≤ val W.H)
    (hg : z.G ≤ val g) (hx : 0 < val g) (hq : ∀ x ≥ z.G, P.Projected z (fun _ => jetDegree x)) :
    val (P.projectN W (jetDegreeN g) W.H) * z.N ≤ z.Q :=
  (hq _ hg).bound hp hi hz hc hh (fun _ => ⟨jetDegree_pos hx,jetDegreeN_bound g⟩)
theorem Phase.LargePaid.bound (hp : 0 < P.C) (hi : W.Inside z) (hz : z.Basic)
    (hc : 0 < W.H) (hh : z.H ≤ val W.H) (hg : z.G ≤ val a.g) (hx : 0 < val a.g)
    (hv : a.large = true) (hq : P.LargePaid z) :
    val (P.projectN W (invDegreeN a.g W.r a.v) W.H) * z.N ≤ z.Q := by
  apply (hq _ hg _ (val_nn _) (Step.large_bound hv)).bound hp hi hz hc hh
  intro ht
  have hr : 0 < W.r := Nat.pos_of_ne_zero fun h =>
    ht.2.1.ne' (by rw [h,val_zero])
  exact ⟨lt_of_lt_of_le (jetDegree_pos hx) (le_max_left _ _),invDegreeN_bound _ _ hr⟩
theorem floor_half {l b : ℕ} {x u : ℚ} (hl : val l ≤ x)
    (hv : x/2 ≤ u) (hb : u ≤ val b) :
    l ≤ 2*b ∧ u-x/2 ≤ val (b-l/2) := by
  constructor
  · apply val_le.mp
    rw [val_scale]
    norm_num
    linarith only [hl,hv,hb]
  · rw [val_ramp]
    apply le_max_of_le_right
    linarith only [hl,hb,val_half l]
end Iris71.Dual
end

/- IrisDualLow -/
section
namespace Iris71.Dual
open Certificate
def Score.low (s : Score) (P : Phase) (W : Window) (l g : ℕ) : Bool :=
  let u := P.lowRateN g
  let q := P.projectN W (lowDegreeN g) W.C
  s.direct P .base l u W.C 364898893 0 q &&
    (if l ≤ W.g then s.direct P .weak l u (min W.C W.h) (265*unit) 0 q else true) &&
    (if l ≤ 2*W.H then s.direct P .front l u W.H (265*unit) 0 q else true)
variable {P : Phase} {W : Window} {z : Entry} {p : Parameters} {w : Weights}
variable {l g n ρ : ℕ}
theorem Score.low_sound (hp : 0 < P.C) (hi : W.Inside z) (hz : Charged P z)
    (hc : 0 < W.C) (hl : val l ≤ z.G) (hg : z.G ≤ val g) (hcase : LowCase z.family n ρ)
    (hb : ∀ x ≥ z.G, Price z (P.lowRate x) (val ρ) (val n))
    (hq : ∀ x ≥ z.G, P.Projected z (fun _ => lowDegree x))
    (hs : (w.atTime p W.t).low P W l g = true) :
    z.N ≤ w.charge p z := by
  have hq' := Phase.Projected.low hp hi hz.toBasic hc hg hq
  have hb' := (hb _ hg).round hz.samples (P.lowRateN_bound _) le_rfl
  unfold low at hs
  dsimp only at hs
  obtain ⟨h₀₁,h₂⟩ := Bool.and_eq_true_iff.mp hs
  obtain ⟨h₀,h₁⟩ := Bool.and_eq_true_iff.mp h₀₁
  have side := fun h : l ≤ 2*W.H => by
    rw [ite_eq_left h] at h₂
    exact h₂
  generalize hf : z.family = f at hcase
  cases hcase with
  | medium =>
    have hG : z.G ≤ val W.g := by simpa [Entry.g,hf,Family.useG] using hi.g
    have hH : z.H ≤ val W.h := by simpa [Entry.h,hf,Family.useH] using hi.h
    rw [ite_eq_left (val_le.mp (hl.trans hG))] at h₁
    exact direct_sound hb' hz hf (by rw [val_min]; exact le_min hi.front hH) hl hq' hi.right h₁
  | front =>
    have hH : z.H ≤ val W.H := by simpa [Entry.sH,hf,Family.strongH] using hi.H
    exact direct_sound hb' hz hf hH hl hq' hi.right (side (floor_half hl hz.front hH).1)
  | cheap => exact direct_sound hb' hz hf hi.front hl hq' hi.right h₀
end Iris71.Dual
end

/- IrisDualHigh -/
section
namespace Iris71.Dual
open Certificate
def Score.high (s : Score) (P : Phase) (W : Window) (l : ℕ) (a : Step) : Bool :=
  if l ≤ W.G ∧ l ≤ 2*W.H then
    let h := W.H-l/2
    let q := P.projectN W (invDegreeN a.g W.r a.v) W.H
    a.large && a.root P h &&
      s.direct P .full l (P.properRateN a.g) W.H (265*unit) 0
        (P.projectN W (jetDegreeN a.g) W.H) &&
      s.direct P .full l («over» unit (graphCostN a.g h)) W.H (265*unit) 0 q &&
      s.direct P .full l 0 W.H (a.top P h) 0 q
  else true
def Step.check (a : Step) (s : Score) (P : Phase) (W : Window) (l : ℕ) :=
  s.low P W l a.g && s.high P W l a
variable {P : Phase} {W : Window} {z : Entry} {p : Parameters} {w : Weights}
variable {a : Step} {l : ℕ}
theorem Price.round_zero {x : ℚ} {u : ℕ} (h : Price z x 0 265)
    (hn : 0 ≤ z.N) (hu : val u ≤ x) : Price z (val u) (val 0) (val (265*unit)) := by
  have hr : Price z x 0 (val (265*unit)) := by rw [val_whole]; norm_num; exact h
  exact hr.round hn hu val_zero.le
theorem Step.sound (hp : 0 < P.C) (hi : W.Inside z) (hz : Charged P z)
    (hc : 0 < W.C) (hd : 0 < W.H) (hl : val l ≤ z.G)
    (hx : 0 < z.G) (hg : z.G ≤ val a.g) (hr : Linked P z)
    (hs : a.check (w.atTime p W.t) P W l = true) :
    z.N ≤ w.charge p z := by
  have hx' := hx.trans_le hg
  obtain ⟨h₀,h₁⟩ := Bool.and_eq_true_iff.mp hs
  have high := fun hf : z.family = .full => by
    have hG : z.G ≤ val W.G := by simpa [Entry.sG,hf,Family.strongG] using hi.G
    have hH : z.H ≤ val W.H := by simpa [Entry.sH,hf,Family.strongH] using hi.H
    have hJ : z.J ≤ val W.H := by simpa [Entry.sJ,hf,Family.strongJ] using hi.J
    obtain ⟨hlt,hh⟩ := floor_half hl hz.front hH
    have hj := (floor_half hl hz.reverseHalf hJ).2
    have hlg := val_le.mp (hl.trans hG)
    rw [Score.high,ite_eq_left (And.intro hlg hlt)] at h₁
    simp only [Bool.and_eq_true] at h₁
    exact And.intro hH (And.intro hh (And.intro hj h₁))
  cases hr with
  | low hf hb hq => exact Score.low_sound hp hi hz hc hl hg hf hb hq h₀
  | proper hf hb hq =>
    obtain ⟨hH,_,_,⟨⟨⟨_,hs⟩,_⟩,_⟩⟩ := high hf
    have hq' := Phase.Projected.high hp hi hz.toBasic hd hH hg hx' hq
    have hb' := (hb _ hg).round_zero hz.samples (P.properRateN_bound _)
    exact Score.direct_sound hb' hz hf hH hl hq' hi.right hs
  | graph hf hb hq =>
    obtain ⟨hH,hh,_,⟨⟨⟨⟨hv,_⟩,_⟩,hs⟩,_⟩⟩ := high hf
    have hq' := Phase.LargePaid.bound hp hi hz.toBasic hd hH hg hx' hv hq
    have hb' := (hb _ hg _ hh).round_zero hz.samples (graphRateN_bound _ hx')
    exact Score.direct_sound hb' hz hf hH hl hq' hi.right hs
  | dormant hf hb hq =>
    obtain ⟨hH,_,hj,⟨⟨⟨⟨hv,hu⟩,_⟩,_⟩,hs⟩⟩ := high hf
    have hq' := Phase.LargePaid.bound hp hi hz.toBasic hd hH hg hx' hv hq
    have hb' := Step.sleeping_price hz hb hg hj hu
    exact Score.direct_sound hb' hz hf hH hl hq' hi.right hs
end Iris71.Dual
end

/- IrisDualPlan -/
section
namespace Iris71.Dual
open Certificate Finset
structure Strip where
  size : ℕ
  step : ℕ → Step
def Strip.left (S : Strip) (i : ℕ) := if i = 0 then 15000000 else (S.step (i-1)).g
def Strip.check (S : Strip) (s : Score) (P : Phase) (W : Window) : Bool :=
  decide (0 < S.size ∧ 2*W.C ≤ (S.step (S.size-1)).g) &&
    allN S.size fun i => (S.step i).check s P W (S.left i)
structure Plan where
  atlas : Atlas
  row : ℕ → ℕ
  strip : ℕ → Strip
  w : Weights
def Plan.check (A : Plan) (k : ℕ) (P : Phase) (p : Parameters) (D : Catalog) : Bool :=
  decide (0 < P.C) && A.w.free P &&
    allN A.atlas.size fun i =>
      let W := A.atlas.window i
      let s := A.w.atTime p W.t
      decide (0 < W.C ∧ 0 < W.H) && s.small P W && D.axes k s P W && (A.strip i).check s P W
def Plan.fits (A : Plan) (b : Bin) (n : ℕ) : Bool :=
  A.atlas.covers b.table A.row && A.w.check b n
structure Bound (P : Phase) (p : Parameters) (D : Catalog) (b : Bin) (n : ℕ) : Prop where
  result : ∀ {ι : Type*} {I : Finset ι} {r : ι → Entry},
    b.table.Valid → Upper I r b.table → Totals p b r I →
    (∀ i ∈ I, (r i).Basic) → (∀ i ∈ I, Local P D (r i)) →
    (∑ i ∈ I, (r i).N) ≤ val n
variable {P : Phase} {W : Window} {z : Entry} {p : Parameters} {w : Weights}
variable {S : Strip} {A : Plan} {D : Catalog} {b : Bin} {n : ℕ}
theorem Strip.cover (hs : 0 < S.size) (hl : val 15000000 ≤ z.G)
    (hu : z.G ≤ val (S.step (S.size-1)).g) :
    ∃ i < S.size, val (S.left i) ≤ z.G ∧ z.G ≤ val (S.step i).g := by
  by_contra! h
  have hh : ∀ i < S.size, val (S.step i).g < z.G := by
    intro i
    induction i with
    | zero => exact fun hi => h _ hi hl
    | succ i ih =>
      intro hi
      exact h _ hi (by simpa [left] using (ih (Nat.lt_of_succ_lt hi)).le)
  exact (hh (S.size-1) (Nat.sub_lt hs (by decide))).not_ge hu
theorem Strip.sound (hp : 0 < P.C) (hi : W.Inside z) (hz : Charged P z)
    (hc : 0 < W.C) (hd : 0 < W.H) (hl : val 15000000 ≤ z.G) (hr : Linked P z)
    (hs : S.check (w.atTime p W.t) P W = true) :
    z.N ≤ w.charge p z := by
  obtain ⟨hu,hv⟩ := Bool.and_eq_true_iff.mp hs
  obtain ⟨h₀,h₁⟩ := of_decide_eq_true hu
  have hh : z.G ≤ val (2*W.C) := by
    rw [val_scale]
    norm_num
    linarith only [hz.front,hi.front]
  obtain ⟨i,hh',hl',hg⟩ := cover h₀ hl (hh.trans (val_le.mpr h₁))
  exact Step.sound hp hi hz hc hd hl' ((val_pos (by decide)).trans_le hl) hg hr
    (allN_eq.mp hv i hh')
theorem Plan.local_bound {k : ℕ} (hd : D.valid = true) (ha : A.check k P p D = true)
    {i : ℕ} (hi : i < A.atlas.size) (hw : (A.atlas.window i).Inside z)
    (hz : z.Basic) (hc : Local P D z) (hk : z.Q ≤ rat 200 k) :
    z.N ≤ A.w.charge p z := by
  obtain ⟨h₀,h₁⟩ := Bool.and_eq_true_iff.mp ha
  obtain ⟨hP,hF⟩ := Bool.and_eq_true_iff.mp h₀
  have hp := of_decide_eq_true hP
  have hm := allN_eq.mp h₁ i hi
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hm
  obtain ⟨⟨⟨⟨hh,hj⟩,hs⟩,hx⟩,hl⟩ := hm
  cases hc with
  | free ht hf hq => exact Weights.free_sound hp hF ht hz hf hq
  | small hc hq => exact Score.small_sound hp hw hz hc hq hs
  | axis hc ha => exact Catalog.sound hp hd hw hc ha hk hx
  | linked hc hg ha => exact Strip.sound hp hw hc hh hj hg ha hl
theorem Plan.sound {k : ℕ} (hd : D.valid = true) (ha : A.check k P p D = true)
    (hc : A.fits b n = true) (hk : b.upper ≤ k) : Bound P p D b n := by
  obtain ⟨hc',hn⟩ := Bool.and_eq_true_iff.mp hc
  refine ⟨?_⟩
  intro ι I r hv hu ht hz hl
  apply ht.bound (Weights.check.sound hn)
  intro z h
  obtain ⟨i,hi,hw⟩ := Atlas.exists_window hc' hv hu hz h
  refine local_bound hd ha hi hw (hz z h) (hl z h) ?_
  have hq := Finset.single_le_sum (f:=fun j => (r j).Q)
    (fun j hj => (hz j hj).charge) h
  exact hq.trans (ht.Q.trans ((rat_le (by decide : 0 < 200)).mpr hk))
end Iris71.Dual
end

/- IrisDualSource -/
section
namespace Iris71.Dual
open Certificate Finset
structure Sources (κ : Type*) {ι : Type*} (p : Parameters) (P : Phase) (D : Catalog)
    (I : Finset ι) (r : ι → Entry) (L : Layers (val p.mass)) (Q : ℚ) : Prop where
  basic : ∀ i ∈ I, (r i).Basic
  localBound : ∀ i ∈ I, Local P D (r i)
  total : (∑ i ∈ I, (r i).Q) ≤ Q
  pressure : Pressure L (val 250000) (val p.gap) (val 205000) Q
  sG : Motion.Source κ p.G L I (fun i => (r i).sG) (fun i => (r i).t) (fun i => (r i).N)
  sH : Motion.Source κ p.H L I (fun i => (r i).sH) (fun i => (r i).t) (fun i => (r i).N)
  sJ : Motion.Source κ p.H L I (fun i => (r i).sJ) (fun i => (r i).t) (fun i => (r i).N)
  g : Motion.Source κ p.g L I (fun i => (r i).g) (fun i => (r i).t) (fun i => (r i).N)
  h : Motion.Source κ p.h L I (fun i => (r i).h) (fun i => (r i).t) (fun i => (r i).N)
  H : CoarseSource L (val 250000) (val p.gap) (p.G.E*p.G.V) I
    (fun i => (r i).H) (fun i => (r i).t)
  J : CoarseSource L (val 250000) (val p.gap) (p.G.E*p.G.V) I
    (fun i => (r i).J) (fun i => (r i).t)
universe u v
variable {κ : Type v} {ι : Type u} {p : Parameters} {P : Phase} {D : Catalog} {I : Finset ι}
variable {r : ι → Entry} {L : Layers (val p.mass)} {Q : ℚ} {b : Bin} {n : ℕ}
theorem Sources.mass (h : Sources κ p P D I r L Q) {f : ι → ℚ} (hf : ∀ i ∈ I, 0 ≤ f i) :
    Mass I f (fun i => (r i).t) (val 250000) (val 5310000) :=
  ⟨hf,fun i hi => (h.basic i hi).time,fun i hi => (h.basic i hi).endTime⟩
theorem Sources.sum_bound (h : Sources κ p P D I r L Q)
    (hs : b.Selected L Q) (hv : Bin.Valid.{u,v,u,v,u,v,u,v,u} b p) (hd : Bound.{u} P p D b n) :
    (∑ i ∈ I, (r i).N) ≤ val n := by
  have g := hv.weakG hs.2 h.g (h.mass h.g.nonneg)
  have h' := hv.weakH hs.2 h.h (h.mass h.h.nonneg)
  have H := hv.coarse hs.2 h.H (h.mass h.H.nonneg)
  have J := hv.coarse hs.2 h.J (h.mass h.J.nonneg)
  apply hd.result hv.grid _ _ h.basic h.localBound
  · exact ⟨hv.strongG hs.2 h.sG,hv.strongH hs.2 h.sH,hv.strongH hs.2 h.sJ,
      g.pref,h'.pref,H.pref,J.pref⟩
  · exact ⟨h.total.trans hs.1,⟨g.moment₀,g.moment₁⟩,⟨h'.moment₀,h'.moment₁⟩,
      ⟨H.moment₀,H.moment₁⟩,⟨J.moment₀,J.moment₁⟩⟩
end Iris71.Dual
end

/- IrisConfig -/
section
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
namespace Iris71.Certificate.Data
def cfg880G : Motion :=
  ⟨3, (15803 / 1000), (92151602049024 / 682029720077824), (88024 / 21672), (355535099409357 / 166511162128375), 11,
    (1266700866061 / 1000000000000000), (300 / 10000), Or.inl rfl,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1⟩
def rates880G : Rates := ⟨1000000000000000000000, 4061646363971945367294, 2135202798808468712164, 2279444020102021958949, 2228967857251052743192, 1067553874214686212255, 194109345346224428379, 411026859625231792781⟩
theorem valid880G : rates880G.Valid cfg880G := by
  constructor <;> norm_num [rates880G, cfg880G, rat]
def cfg880H : Motion :=
  ⟨4, (15803 / 1000), (92151602049024 / 682029720077824), (88024 / 28896), (474046799212476 / 166511162128375), 11,
    (1266700866061 / 1000000000000000), (303 / 10000), Or.inr rfl,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1⟩
def rates880H : Rates := ⟨1000000000000000000000, 3046234772978959025470, 2135202798808468712164, 2279444020102021958949, 1253794419703717168046, 1067553874214686212255, 258812460461632571172, 964639494536664273485⟩
theorem valid880H : rates880H.Valid cfg880H := by
  constructor <;> norm_num [rates880H, cfg880H, rat]
def cfg880g : Motion :=
  ⟨3, (15803 / 1000), (92151602049024 / 682029720077824), (95307986 / 24914673), (355535099409357 / 166511162128375), 11,
    (1266700866061 / 1000000000000000), (300 / 10000), Or.inl rfl,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1⟩
def rates880g : Rates := ⟨1000000000000000000000, 3825375753476676173915, 2135202798808468712164, 2279444020102021958949, 1977187206247680438441, 1067553874214686212255, 194109345346224428379, 411026859625231792781⟩
theorem valid880g : rates880g.Valid cfg880g := by
  constructor <;> norm_num [rates880g, cfg880g, rat]
def cfg880h : Motion :=
  ⟨4, (15803 / 1000), (92151602049024 / 682029720077824), (23087077759 / 7830325800), (474046799212476 / 166511162128375), 11,
    (1266700866061 / 1000000000000000), (303 / 10000), Or.inr rfl,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1⟩
def rates880h : Rates := ⟨1000000000000000000000, 2948418539494231517161, 2135202798808468712164, 2279444020102021958949, 1174567166823450313580, 1067553874214686212255, 258812460461632571172, 964639494536664273485⟩
theorem valid880h : rates880h.Valid cfg880h := by
  constructor <;> norm_num [rates880h, cfg880h, rat]
def cfg1080G : Motion :=
  ⟨3, (404 / 27), (92151602049024 / 682029720077824), (88024 / 21672), (2693087907104 / 1332089297027), 11,
    (1541308001784 / 1000000000000000), (300 / 10000), Or.inl rfl,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1⟩
def rates1080G : Rates := ⟨1000000000000000000000, 4061646363971945367294, 2021702233562360076296, 2166492579202104697145, 2228967857251052743192, 1071618037135278514589, 183791112142032734209, 918769384299768172090⟩
theorem valid1080G : rates1080G.Valid cfg1080G := by
  constructor <;> norm_num [rates1080G, cfg1080G, rat]
def cfg1080H : Motion :=
  ⟨4, (404 / 27), (92151602049024 / 682029720077824), (88024 / 28896), (10772351628416 / 3996267891081), 11,
    (1541308001784 / 1000000000000000), (303 / 10000), Or.inr rfl,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1⟩
def rates1080H : Rates := ⟨1000000000000000000000, 3046234772978959025470, 2021702233562360076296, 2166492579202104697145, 1253794419703717168046, 1071618037135278514589, 245054816189376978945, 1222794468964840214463⟩
theorem valid1080H : rates1080H.Valid cfg1080H := by
  constructor <;> norm_num [rates1080H, cfg1080H, rat]
def cfg1080g : Motion :=
  ⟨3, (404 / 27), (92151602049024 / 682029720077824), (95307986 / 24914673), (2693087907104 / 1332089297027), 11,
    (1541308001784 / 1000000000000000), (300 / 10000), Or.inl rfl,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1⟩
def rates1080g : Rates := ⟨1000000000000000000000, 3825375753476676173915, 2021702233562360076296, 2166492579202104697145, 1977187206247680438441, 1071618037135278514589, 183791112142032734209, 918769384299768172090⟩
theorem valid1080g : rates1080g.Valid cfg1080g := by
  constructor <;> norm_num [rates1080g, cfg1080g, rat]
def cfg1080h : Motion :=
  ⟨4, (404 / 27), (92151602049024 / 682029720077824), (23087077759 / 7830325800), (10772351628416 / 3996267891081), 11,
    (1541308001784 / 1000000000000000), (303 / 10000), Or.inr rfl,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1⟩
def rates1080h : Rates := ⟨1000000000000000000000, 2948418539494231517161, 2021702233562360076296, 2166492579202104697145, 1174567166823450313580, 1071618037135278514589, 245054816189376978945, 1222794468964840214463⟩
theorem valid1080h : rates1080h.Valid cfg1080h := by
  constructor <;> norm_num [rates1080h, cfg1080h, rat]
end Iris71.Certificate.Data
end
end UnitSky034

section UnitJointLayers
-- Adapted from the Koala 71.00 proof, with the residual coefficients retained.
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false

section
open Finset
namespace Iris71
namespace Motion
variable {ι κ : Type*}
def FixedLayer (κ : Type*) (P : Motion) (I : Finset ι) (weight t N : ι → ℚ) (R v r₁ r₂ : ℚ) : Prop :=
  Profile P.dim R r₁ r₂ ∧
  ∃ (K : Finset κ) (mult y : κ → ℚ) (order : κ → ι → ℚ),
    (∀ j ∈ K, 0 ≤ mult j ∧ P.Factor I weight N (order j) (y j)) ∧
    (∑ j ∈ K, mult j * y j) ≤ 1-r₁ ∧
    (∑ i ∈ I, weight i * (max 0 (v - t i - ∑ j ∈ K, mult j * order j i))^2)
      ≤ P.E*P.V*(r₁^2-r₂)
variable {P : Motion} {I : Finset ι} {weight t N : ι → ℚ} {W a T : ℚ}
theorem FixedLayer.layer {R v r₁ r₂ : ℚ} (h : FixedLayer κ P I weight t N R v r₁ r₂) :
    Layer κ P I weight t N R v := ⟨r₁,r₂,h⟩
theorem FixedLayer.moving {R v r₁ r₂ : ℚ} (F : FixedLayer κ P I weight t N R v r₁ r₂)
    (H : MotionRate P W a T)
    (hw : ∀ i ∈ I, 0 ≤ weight i) (hm : W ≤ ∑ i ∈ I, weight i)
    (hprice : ∀ i ∈ I, P.f*weight i ≤ N i) :
    (max 0 (v-mean I weight t-a*(1-r₁)))^2 ≤ T^2 * (r₁^2-r₂) := by
  obtain ⟨hp,K,mult,deg,ord,hfactor,hdegree,hbill⟩ := F
  let loss := fun i => ∑ j ∈ K, mult j * ord j i
  let z := mean I weight t + a*(1-r₁)
  have hM := H.weight.trans_le hm
  have hStatic := sum_order H hw hm hprice hfactor hdegree
  have hz : (∑ i ∈ I, weight i*(t i + loss i)) ≤ (∑ i ∈ I, weight i)*z := by
    unfold z
    simp only [mul_add, sum_add_distrib, mean_mul hM]
    exact add_le_add_right hStatic _
  have hJ := two_cut_jensen (v := v) (d := v) le_rfl hw hz
  simp only [← sq, ← sub_sub, loss] at hJ
  have hcost := hJ.trans hbill
  have hT := H.second.trans (mul_le_mul_of_nonneg_left hm (sq_nonneg _))
  have hT' := mul_le_mul_of_nonneg_right hT (sub_nonneg.mpr hp.hodge)
  apply le_of_mul_le_mul_left _ hM
  unfold z at hcost
  rw [← sub_sub] at hcost
  apply (hcost.trans hT').trans_eq
  ring
end Motion
end Iris71
end

section
set_option maxHeartbeats 1250000
noncomputable section
namespace Iris71.Motion
open Finset
open scoped Classical
variable {ι κ : Type} {I J : Finset ι} {P : Motion}
variable {w N t : ι → ℚ} {x y v R : ℚ}
theorem FixedLayer.inclusion {r₁ r₂ : ℚ} (h : J ⊆ I) (hw : ∀ i ∈ I, i ∉ J → w i = 0)
    (ha : P.FixedLayer κ J.attach (fun i => w i) (fun i => t i) (fun i => N i) R v r₁ r₂) :
    P.FixedLayer κ I w t N R v r₁ r₂ := by
  obtain ⟨hp,S,m,y,a,hf,hz,hs⟩ := ha
  refine ⟨hp,S,m,y,fun j => liftZero J (a j),
    fun j hj => ⟨(hf j hj).1,Factor.inclusion h hw (hf j hj).2⟩,hz,?_⟩
  rw [sum_lift h hw]
  simp only [liftZero_eq]
  exact hs
end Iris71.Motion
end
end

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
variable {n b r : ℕ}
variable {c p : ℕ} {u : Finset σ}
variable [Fintype τ] [Infinite F] {κ : Type} [Fintype κ]
variable {E : (Fin 3 ⊕ κ) ≃ τ} {D : Submodule F (MvPolynomial τ F)}
variable {ι : Type} {U : Finset ι} {J' : ι → Ideal (MvPolynomial τ F)}
variable {m : ι → ℕ} {W «Z» count : ι → ℚ} {C : ℕ} {P : Iris71.Motion}
variable {d : ℕ → ℕ} {R v : ℚ} {lim : κ → ℕ}
theorem layer_fixed_motion (p : LayerData E lim (liftSystem F π (N.V t)) (n+2) R d)
    (hh : Targets N π J' U P n C (paddedBox E F lim) (d 0) W m)
    (hr : 0 < R) (ht : t ≤ N.T) (hv : v ≤ t / ((C:ℚ)*88024))
    (hz : ∀ i ∈ U, (N.top ((J' i).comap π):ℚ)/((C:ℚ)*88024) ≤ «Z» i)
    (hf : ∀ f : A, Prime f → (∀ x ∈ enlarge (liftSystem F π (N.V t)), π f ∣ x) →
      P.Factor U W count (orders N π J' C f) (rate E (paddedBox E F lim) n (d 0) (π f))) :
    P.FixedLayer ℕ U W «Z» count R v (ratio d 1) (ratio d 2) := by
  let D := paddedBox E F lim
  have hD : Good D := p.stage.good
  have hd := p.stage.dim_le
  have h₀ : (0:ℚ) < d 0 := Nat.cast_pos.mpr (p.stage.positive 0 (by omega))
  have hc : (0:ℚ) < C := Nat.cast_pos.mpr hh.positive
  have hg : 0 < P.E := lt_trans zero_lt_one P.heavy
  have hV := P.volume
  have hi : IndexTwo D n := p.second
  obtain ⟨x,hx,hdiv,hprice,S,hS,hfee⟩ := separated E (m:=14448) (D:=88024) (by decide)
    p.stage p.pos p.sub hi
  obtain ⟨g,y,hg',he,hy⟩ := hh.direct.clear hx
  obtain ⟨k,q,hq,hm,ho⟩ := make_factors E N hh.direct hD hd hg'
  refine ⟨p.profile hh.size hr,range k,fun _ => 1/88024,
    fun i => rate E D n (d 0) (π (q i)),fun i => orders N π J' C (q i),?_,?_,?_⟩
  · intro i h
    obtain ⟨hq₁,hq₂⟩ := hq i (mem_range.mp h)
    exact ⟨by norm_num,hf _ hq₁ (fun a ha => (map_dvd π hq₂).trans (hy.trans (hdiv a ha)))⟩
  · have h := hm.trans (price_dvd E hD hd hx hy)
    exact price_normal (q:=fun i => price E D (n+1) (π (q i))) h₀
      ((add_le_add h le_rfl).trans hprice)
  · have h := paid_squares hD hh.dim_eq hh.distinct hh.probe
      (fun i h => charge_positive hg hV h₀ hc (hh.nonneg i h)) hh.weight hS ht hg' he
    exact square_normal hg hV h₀ hc hh.nonneg
      (fun i h => cost_le_normal hc (ho ((J' i).comap π)) hv (hz i h))
      (fun _ _ => le_max_left _ _) h hfee
end Atlas71.Multi
end
end

section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset Koala73.Geometry
open scoped Classical
variable {σ K τ F ι : Type} [Field K] [Field F] [Algebra K F] [Fintype σ] [Fintype τ]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
variable {J P : Ideal (MvPolynomial τ F)}
variable {D E : Submodule F (MvPolynomial τ F)}
variable {n m r j t : ℕ}
variable {U : Finset ι} {T : ι → JetTest τ F}
variable {v : ℕ → ι → ℚ} {c b : ℕ → ℚ} {d : ℕ → ℕ}
variable {Λ W : ℚ} {N : Net K σ} {π : MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable {z : ι → ℚ} {low : ι → ℕ → ℚ}
variable {q : ι → ℚ} {k : ι → ℕ} {a x : ℚ} {y : ℕ → ℚ} {l : ℕ}
variable {L : ι → Ideal (MvPolynomial τ F)}
variable {u S s «Z» B₀ R : ℚ} {κ : Type} [Fintype κ] {e : (Fin 3 ⊕ κ) ≃ τ}
variable {lim : κ → ℕ} {ℓ : ι → ℚ}
variable [Infinite F]
theorem Clocked.child_layer_fixed (H : Clocked N π (paddedBox e F lim) Λ) (ht : t ≤ N.T)
    (p : LayerData e lim (liftSystem F π (N.V t)) 4 R d)
    (he : (t:ℚ)/Λ = a) (hu : «Z» < a) (hs : 0 < s) (hb : 0 ≤ B₀)
    (hn : ∀ i ∈ U, ∀ k ∈ U, L i ≤ L k → i = k)
    (hh : ∀ i ∈ U, Site N π (paddedBox e F lim) Λ (d 0) 4 (L i) (baseTime «Z» B₀ (k i))
      (q i) (k i) (childFloor a «Z» s (ℓ i)))
    (hk : ∀ i ∈ U, k i ≤ 1) (hl : ∀ i ∈ U, 0 ≤ ℓ i) (hr : ∀ i ∈ U, ℓ i ≤ Iris71.childCap s) :
    p.four.pressureAt (a-«Z») s B₀ (∑ i ∈ U, share B₀ (k i) (ℓ i) (q i)) := by
  have ha : (t:ℚ)/Λ = «Z»+(a-«Z») := by rw [he];ring
  have hh' := H.child_bound (ℓ:=ℓ) (k:=k) (q:=q) ht p.stage ha (sub_pos.mpr hu) hs hb hn
    (by simpa only [add_sub_cancel] using hh) hk hl hr
  rw [p.stream_terminal (sub_pos.mpr hu) hb] at hh'
  exact hh'
end Atlas71.Multi
end
end

section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
variable {τ ι ν : Type} [Fintype τ] [Fintype ι] [Fintype ν]
variable {Q : Motion}
namespace Lens
variable (l₀ : Lens τ ι ν)
local notation "Fν" => Param Ω ν
local instance : Infinite (Param Ω ν) := Infinite.of_injective _ (algebraMap Ω (Param Ω ν)).injective
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {j₀ : ℕ} {d₀ : ℕ → ℕ}
theorem layer_fixed (q : Weigh N G C) (hs : ScaleEq G C E) (hm : l₀.Compatible Q E)
    (p : LayerData l₀.u l₀.lim (liftSystem Fν l₀.π (N.V j₀)) (l₀.n+2) x d₀)
    (ht : j₀ ≤ N.T) (hx : 0 < x) (hbox : N.V j₀ ≤ boxSpace slots Ω 88021 28892 limits)
    (hn : Set.InjOn M U₀) (hp : ∀ i, Parent (M i) (ax i))
    (hw : ∀ i ∈ U₀, w i = l₀.bill E (ax i) (M i))
    (hl : ∀ i ∈ U₀, l₀.Screen Q (M i)) (hc : Invoices Q U₀ M count)
    (hz : ∀ i ∈ U₀, age N C (M i) ≤ t i) :
    Q.FixedLayer ℕ U₀ w t count x (j₀ / unitC C) (ratio d₀ 1) (ratio d₀ 2) := by
  have h := l₀.targets q hs hm hn hp hw
  rw [←l₀.volume_eq p] at h
  exact layer_fixed_motion p h.some hx ht le_rfl
    (by intro i hi; rw [l₀.center (hp i)]; exact hz i hi)
    (fun _ => l₀.per_factor q hs hm p hbox hp hl h.some hc)
structure FixedSource (l₀ : Lens τ ι ν) (N : Net Ω (Fin 5)) (C : ℕ) (Q : Motion)
    {μ : ℚ} (rows : Layers μ) {κ : Type} (U₀ : Finset κ) (w t count : κ → ℚ) : Prop where
  nonneg : ∀ i ∈ U₀, 0 ≤ w i
  time : ∀ i ∈ U₀, 0 ≤ t i
  price : ∀ i ∈ U₀, Q.f*w i ≤ count i
  layer : ∀ I ⊆ U₀, 0 < (∑ i ∈ I, w i) → ∀ i < rows.n, 0 < rows.R i →
    ∀ (j : ℕ) (d : ℕ → ℕ), j ≤ N.T → (j:ℚ)/unitC C = rows.level i →
      LayerData l₀.u l₀.lim (liftSystem Fν l₀.π (N.V j)) (l₀.n+2) (rows.R i) d →
        Q.FixedLayer ℕ I w t count (rows.R i) (rows.level i) (ratio d 1) (ratio d 2)

theorem FixedSource.source {l₀ : Lens τ ι ν} (h : l₀.FixedSource N C Q rows U₀ w t count)
    (hF : Focus N l₀.π l₀.u l₀.lim (unitC C) (l₀.n+2) rows) :
    Q.Source ℕ rows U₀ w t count := by
  refine ⟨h.nonneg,h.time,h.price,?_⟩
  intro I hI hpos i hi hR
  obtain ⟨j,d,hj,he,hd⟩ := hF.layer i hi hR
  exact (h.layer I hI hpos i hi hR j d hj he hd).layer
theorem source_fixed (q : Weigh N G C) (hs : ScaleEq G C E) (hm : l₀.Compatible Q E)
    (hbox : ∀ j, N.V j ≤ boxSpace slots Ω 88021 28892 limits)
    (hw : ∀ i ∈ U₀, 0 ≤ w i) (ht : ∀ i ∈ U₀, 0 ≤ t i)
    (hprice : ∀ i ∈ U₀, Q.f * w i ≤ count i)
    (hn : ∀ i ∈ U₀, w i ≠ 0 → ∀ j ∈ U₀, w j ≠ 0 → M i = M j → i = j)
    (hp : ∀ i ∈ U₀, w i ≠ 0 → Parent (M i) (ax i) ∧ w i = l₀.bill E (ax i) (M i) ∧
      l₀.Screen Q (M i) ∧ age N C (M i) ≤ t i)
    (hc : Invoices Q U₀ M count) : l₀.FixedSource N C Q rows U₀ w t count := by
  refine ⟨hw,ht,hprice,?_⟩
  intro I hI _ i hi hR
  intro j d hj he hd
  let J := I.filter (fun k => w k ≠ 0)
  have hj' : J ⊆ I := filter_subset _ _
  have hU := hj'.trans hI
  have hne (k : J) : w k ≠ 0 := (mem_filter.mp k.property).2
  have hp' (k : J) := hp k (hU k.property) (hne k)
  rw [←he]
  apply Motion.FixedLayer.inclusion hj' (fun k hk hn => by
    by_contra h;exact hn (mem_filter.mpr ⟨hk,h⟩))
  exact l₀.layer_fixed (M:=fun k : J => M k) (ax:=fun k => ax k) q hs hm hd hj hR (hbox j)
    (fun k _ i _ h => Subtype.ext (hn k (hU k.property) (hne k) i (hU i.property) (hne i) h))
    (fun k => (hp' k).1) (fun k _ => (hp' k).2.1) (fun k _ => (hp' k).2.2.1)
    (hc.lift hU) (fun k _ => (hp' k).2.2.2)
end Lens
end Iris71.Geo
end
end

section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
namespace Pane
variable (p : Pane)
variable {ι : Type} {U₀ : Finset ι} {M : ι → Ideal R}
variable {f : ι → Bool} {t : ι → ℚ} {d₀ : ι → ℕ}
local instance : Infinite (Generic 1) := Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
def FixedPressure (p : Pane) (N : Net Ω (Fin 5)) (C : ℕ) {μ : ℚ}
    (rows : Layers μ) (z s b Q : ℚ) : Prop :=
  ∀ i < rows.n, 0 < rows.R i → ∀ (j : ℕ) (d : ℕ → ℕ), j ≤ N.T →
    (j:ℚ)/unitC C = rows.level i →
    ∀ hd : LayerData fourSlots (rest p.o limits) (liftSystem (Generic 1) p.π (N.V j)) 4 (rows.R i) d,
      z < rows.level i → hd.four.pressureAt (rows.level i - z) s b Q

theorem FixedPressure.pressure {p : Pane} {Q : ℚ} (q : p.FixedPressure N C rows z s b Q)
    (hF : Focus N p.π fourSlots (rest p.o limits) (unitC C) 4 rows) :
    Pressure rows z s b Q := by
  intro i hi hr ht
  obtain ⟨j,d,hj,he,hd⟩ := hF.layer i hi hr
  exact ⟨hd.four,q i hi hr j d hj he hd ht⟩
theorem pressure_fixed (q : Weigh N G C) (hs : ScaleEq G C E) (hs' : 0 < s) (hb : 0 ≤ b)
    (hF : Focus N p.π fourSlots (rest p.o limits) (unitC C) 4 rows)
    (hn : ∀ i ∈ U₀, ∀ j ∈ U₀, M i ≤ M j → i = j)
    (hp : ∀ i ∈ U₀, Child (M i) (d₀ i))
    (ht : ∀ i ∈ U₀, Later N C (M i) (d₀ i) z s b (t i))
    (hl : ∀ i ∈ U₀, 0 ≤ t i) (hr : ∀ i ∈ U₀, t i ≤ childCap s) :
    p.FixedPressure N C rows z s b (∑ i ∈ U₀, p.payment E b (t i) (M i) (d₀ i)) := by
  intro i hi hR j d hj he hd hu
  refine hF.clock.child_layer_fixed (L:=fun i => p.image (M i))
    (q:=fun i => p.cost E (M i) (d₀ i)) (k:=d₀) (ℓ:=t) hj hd he hu hs' hb
    (p.child_compare hn hp) ?_ (fun i hi => (hp i hi).small) hl hr
  intro i hi
  rw [hd.volume]
  exact p.site_child q hs (hp i hi) (ht i hi) _
end Pane
end Iris71.Geo
end
end
end UnitJointLayers

section UnitJointMotion
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

namespace Iris71.Motion
open Finset

/-- The residual pair comes from one layer. The mode records the lens
used for the motion estimate, and the first pane supplies the pressure. -/
inductive Alignment {R : ℚ} (P : Residual4 R) : ℕ → Residual3 R → Prop
  | base (U : Residual3 R) (h : R ≤ min 1 (4*P.r₁-3*U.r₁)*U.r₃) : Alignment P 3 U
  | left : Alignment P 4 P.toResidual3
  | right (U : Residual4 R) (h : R ≤ min 1 (1+4*P.r₁-4*U.r₁)*U.r₄) :
      Alignment P 5 U.toResidual3

structure Linked (κ : Type*) (F : Motion) (mode : ℕ) {m : ℚ}
    (L : Layers m) {ι : Type*} (I : Finset ι) (weight t N : ι → ℚ) (t₀ s b Q : ℚ) : Prop where
  nonneg : ∀ i ∈ I, 0 ≤ weight i
  time : ∀ i ∈ I, 0 ≤ t i
  price : ∀ i ∈ I, F.f*weight i ≤ N i
  layer : ∀ J ⊆ I, 0 < (∑ i ∈ J, weight i) → ∀ i < L.n, 0 < L.R i →
    ∃ (P : Residual4 (L.R i)) (U : Residual3 (L.R i)),
      (t₀ < L.level i → P.pressureAt (L.level i-t₀) s b Q) ∧
      P.r₁ ≤ 1 - Certificate.shadowRate s*(L.level i-Certificate.shadowEdge s) ∧
      Alignment P mode U ∧
      F.FixedLayer κ J weight t N (L.R i) (L.level i) U.r₁ U.r₂

variable {ι κ : Type*} {F : Motion} {mode : ℕ} {m t₀ s b Q : ℚ}
variable {L : Layers m} {I : Finset ι} {weight t N : ι → ℚ}
theorem Linked.source (h : F.Linked κ mode L I weight t N t₀ s b Q) :
    F.Source κ L I weight t N := by
  refine ⟨h.nonneg,h.time,h.price,?_⟩
  intro J hJ hp i hi hR
  obtain ⟨_,_,_,_,_,h⟩ := h.layer J hJ hp i hi hR
  exact h.layer

end Iris71.Motion

namespace Iris71.Dual
open Certificate Finset
structure LinkedSources (κ : Type*) {ι : Type*} (p : Parameters) (P : Phase) (D : Catalog)
    (I : Finset ι) (r : ι → Entry) (L : Layers (val p.mass)) (Q : ℚ) : Prop
    extends Sources κ p P D I r L Q where
  moveG : Motion.Linked κ p.G 3 L I (fun i => (r i).sG) (fun i => (r i).t) (fun i => (r i).N)
    (val 250000) (val p.gap) (val 205000) Q
  moveH : Motion.Linked κ p.H 4 L I (fun i => (r i).sH) (fun i => (r i).t) (fun i => (r i).N)
    (val 250000) (val p.gap) (val 205000) Q
  moveJ : Motion.Linked κ p.H 5 L I (fun i => (r i).sJ) (fun i => (r i).t) (fun i => (r i).N)
    (val 250000) (val p.gap) (val 205000) Q
  weakG : Motion.Linked κ p.g 3 L I (fun i => (r i).g) (fun i => (r i).t) (fun i => (r i).N)
    (val 250000) (val p.gap) (val 205000) Q
  weakH : Motion.Linked κ p.h 4 L I (fun i => (r i).h) (fun i => (r i).t) (fun i => (r i).N)
    (val 250000) (val p.gap) (val 205000) Q
end Iris71.Dual

noncomputable section
namespace Iris71.Geo.Pane
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
local notation "unitC" => Atlas71.Physical.factor
local instance : Infinite (Generic 1) :=
  Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective

theorem focus_pressure (p : Pane) {N : Net Ω (Fin 5)} {C : ℕ} {μ : ℚ} {rows : Layers μ}
    {ι : Type} {U : Finset ι} {L : ι → Ideal (MvPolynomial (Fin 4) (Generic 1))}
    {q ℓ : ι → ℚ} {k : ι → ℕ} {«Z» s B₀ : ℚ}
    (hf : Focus N p.π fourSlots (rest p.o limits) (unitC C) 4 rows) (hs : 0 < s) (hb : 0 ≤ B₀)
    (hn : ∀ i ∈ U, ∀ j ∈ U, L i ≤ L j → i = j)
    (hh : ∀ i ∈ U, ∀ a, Site N p.π p.D (unitC C) p.W 4 (L i)
      (baseTime «Z» B₀ (k i)) (q i) (k i) (childFloor a «Z» s (ℓ i)))
    (hk : ∀ i ∈ U, k i ≤ 1) (hl : ∀ i ∈ U, 0 ≤ ℓ i) (hr : ∀ i ∈ U, ℓ i ≤ childCap s) :
    p.FixedPressure N C rows «Z» s B₀ (∑ i ∈ U, share B₀ (k i) (ℓ i) (q i)) := by
  intro i hi hR j d hj he hd hu
  refine hf.clock.child_layer_fixed (L:=L) (q:=q) (k:=k) (ℓ:=ℓ) hj hd he hu hs hb hn ?_ hk hl hr
  intro j hj
  rw [hd.volume]
  exact hh j hj _

end Iris71.Geo.Pane
end
end UnitJointMotion

section UnitJointBounds
-- Adapted from Sky002 and Sky034 with shared residual bounds in the row hypotheses.
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
namespace Iris71.Certificate
open Finset
structure Bin.LinkedValid (b : Bin) (p : Parameters) (Q : ℚ) (ι κ : Type*) : Prop where
  grid : b.table.Valid
  strongG : ∀ {I : Finset ι} {w t N : ι → ℚ}
    {L : Layers (rat 100000000 p.mass)}, PayTable L 1024 100000000 b.X →
    Motion.Linked κ p.G 3 L I w t N (rat 100000000 250000) (rat 100000000 p.gap)
      (rat 100000000 205000) Q →
    Prefix I w t 100000000 b.table.size b.table.right b.table.G
  strongH : ∀ {I : Finset ι} {w t N : ι → ℚ}
    {L : Layers (rat 100000000 p.mass)}, PayTable L 1024 100000000 b.X →
    Motion.Linked κ p.H 4 L I w t N (rat 100000000 250000) (rat 100000000 p.gap)
      (rat 100000000 205000) Q →
    Prefix I w t 100000000 b.table.size b.table.right b.table.H
  strongJ : ∀ {I : Finset ι} {w t N : ι → ℚ}
    {L : Layers (rat 100000000 p.mass)}, PayTable L 1024 100000000 b.X →
    Motion.Linked κ p.H 5 L I w t N (rat 100000000 250000) (rat 100000000 p.gap)
      (rat 100000000 205000) Q →
    Prefix I w t 100000000 b.table.size b.table.right b.table.H
  weakG : ∀ {I : Finset ι} {w t N : ι → ℚ}
    {L : Layers (rat 100000000 p.mass)}, PayTable L 1024 100000000 b.X →
    Motion.Linked κ p.g 3 L I w t N (rat 100000000 250000) (rat 100000000 p.gap)
      (rat 100000000 205000) Q →
    Mass I w t (rat 100000000 250000) (rat 100000000 5310000) →
    Guard I w t 100000000 b.table.size b.table.right b.table.g p.U₀ p.U₁
      (b.table.moments 0) (b.table.moments 1)
  weakH : ∀ {I : Finset ι} {w t N : ι → ℚ}
    {L : Layers (rat 100000000 p.mass)}, PayTable L 1024 100000000 b.X →
    Motion.Linked κ p.h 4 L I w t N (rat 100000000 250000) (rat 100000000 p.gap)
      (rat 100000000 205000) Q →
    Mass I w t (rat 100000000 250000) (rat 100000000 5310000) →
    Guard I w t 100000000 b.table.size b.table.right b.table.h p.forHeight.U₀ p.forHeight.U₁
      (b.table.moments 2) (b.table.moments 3)
  coarse : ∀ {I : Finset ι} {w t : ι → ℚ}
    {L : Layers (rat 100000000 p.mass)}, PayTable L 1024 100000000 b.X →
    CoarseSource L (rat 100000000 250000) (rat 100000000 p.gap) (p.G.E*p.G.V) I w t →
    Mass I w t (rat 100000000 250000) (rat 100000000 5310000) →
    Guard I w t 100000000 b.table.size b.table.right b.table.B p.forBoth.U₀ p.forBoth.U₁
      (b.table.moments 4) (b.table.moments 5)
end Iris71.Certificate

namespace Iris71.Dual
open Certificate Finset
universe u v
variable {κ : Type v} {ι : Type u} {p : Parameters} {P : Phase} {D : Catalog} {I : Finset ι}
variable {r : ι → Entry} {L : Layers (val p.mass)} {Q : ℚ} {b : Bin} {n : ℕ}

theorem LinkedSources.nonneg (h : LinkedSources κ p P D I r L Q) : rat 200 0 ≤ Q := by
  rw [rat,Nat.cast_zero,zero_div]
  exact (sum_nonneg fun i hi => (h.basic i hi).charge).trans h.total

theorem LinkedSources.sum_bound (h : LinkedSources κ p P D I r L Q)
    (hs : b.Selected L Q) (hv : b.LinkedValid p Q ι κ) (hd : Bound.{u} P p D b n) :
    (∑ i ∈ I, (r i).N) ≤ val n := by
  have g := hv.weakG hs.2 h.weakG (h.toSources.mass h.g.nonneg)
  have h' := hv.weakH hs.2 h.weakH (h.toSources.mass h.h.nonneg)
  have H := hv.coarse hs.2 h.H (h.toSources.mass h.H.nonneg)
  have J := hv.coarse hs.2 h.J (h.toSources.mass h.J.nonneg)
  apply hd.result hv.grid _ _ h.basic h.localBound
  · exact ⟨hv.strongG hs.2 h.moveG,hv.strongH hs.2 h.moveH,hv.strongJ hs.2 h.moveJ,
      g.pref,h'.pref,H.pref,J.pref⟩
  · exact ⟨h.total.trans hs.1,⟨g.moment₀,g.moment₁⟩,⟨h'.moment₀,h'.moment₁⟩,
      ⟨H.moment₀,H.moment₁⟩,⟨J.moment₀,J.moment₁⟩⟩
end Iris71.Dual

namespace Iris71.Certificate
universe u v
theorem Bin.Valid.link {p : Parameters} {b : Bin} {ι : Type u} {κ : Type v} {Q : ℚ}
    (h : Bin.Valid.{u,v,u,v,u,v,u,v,u} b p) : b.LinkedValid p Q ι κ :=
  ⟨h.grid,fun x g => h.strongG x g.source,
    fun x g => h.strongH x g.source,fun x g => h.strongH x g.source,
    fun x g => h.weakG x g.source,fun x g => h.weakH x g.source,h.coarse⟩
end Iris71.Certificate
end UnitJointBounds

section UnitJointAlign
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

namespace Iris71.Certificate
variable {mode n S t s b v r z a T «X» p p₂ p₃ u l f i : ℕ}
variable {R Q w : ℚ} {P : Residual4 R} {U : Residual3 R}

def jointJTest (n S t s b v r z a T «X» p p₂ p₃ u l f i : ℕ) : Bool :=
  decide (z ≤ «X») && jointLimit n S t s b v r «X» p p₂ p₃ i &&
    motionJTest n S a T («X»-z) p u l f i

theorem jointJTest.sound {V : Residual4 R} (hn : 0 < n) (hS : S = 100000000) (hs : 0 < s)
    (hb : 0 < b) (hr : 0 < r)
    (h : jointJTest n S t s b v r z a T «X» p p₂ p₃ u l f i = true)
    (hP : rat S t < w → P.pressureAt (w-rat S t) (rat S s) (rat S b) Q)
    (hSlope : P.r₁ ≤ 1 - shadowRate (rat S s)*(w-shadowEdge (rat S s)))
    (hQ : rat r v ≤ Q) (hR : strip n i < R)
    (hlink : R ≤ min 1 (1+4*P.r₁-4*V.r₁)*V.r₄)
    (hcost : (max 0 (w-rat S z-rat S a*(1-V.r₁)))^2 ≤
      (rat S T)^2*(V.r₁^2-V.r₂)) :
    w ≤ rat S «X» := by
  by_contra! hw
  simp only [jointJTest, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hz,hp⟩,hm⟩ := h
  have hS₀ : 0 < S := by omega
  have hR₀ := (strip_nonneg n i).trans_lt hR
  have hcap := jointLimit.sound hn hS hs hb hr hp hP hSlope hQ hR hw
  let y := min 1 (1+4*P.r₁-4*V.r₁)
  have hy : 0 < y := pos_of_mul_pos_left (hR₀.trans_le hlink) (hR₀.le.trans V.rank₄)
  have hy₁ : y ≤ 1 := min_le_left ..
  have ha : 4*V.r₁+y ≤ 1+4*rat S p := by
    have hd : y ≤ 1+4*P.r₁-4*V.r₁ := min_le_right ..
    linarith only [hd,hcap]
  have h₁ := V.toResidual3.pos₁ hR₀
  have h₂ := V.toResidual3.pos₂ hR₀
  have h₃ := V.toResidual3.pos₃ hR₀
  have hvol : V.r₁^2*R ≤ y*V.r₂^3 := by
    calc
      _ ≤ V.r₁^2*(y*V.r₄) := mul_le_mul_of_nonneg_left hlink (sq_nonneg _)
      _ = y*(V.r₁^2*V.r₄) := by ring
      _ ≤ y*V.r₂^3 := by
        apply mul_le_mul_of_nonneg_left _ hy.le
        apply le_of_mul_le_mul_left _ h₂
        calc
          _ = V.r₁^2*(V.r₂*V.r₄) := by ring
          _ ≤ V.r₁^2*V.r₃^2 := mul_le_mul_of_nonneg_left V.hodge₃ (sq_nonneg _)
          _ = (V.r₁*V.r₃)^2 := by ring
          _ ≤ (V.r₂^2)^2 := pow_le_pow_left₀ (mul_nonneg h₁.le h₃.le) V.hodge₂ _
          _ = _ := by ring
  have hlt := motionJTest.sound hS₀ hn hm hR h₁ hy h₂.le hy₁ ha hvol hcost
  rw [rat_sub hz] at hlt
  linarith only [hlt,hw]

def jointTest (mode n S t s b v r z a T «X» p p₂ p₃ u l f i : ℕ) : Bool :=
  if mode = 3 then jointGTest n S t s b v r z a T «X» p p₂ p₃ u l f i
  else if mode = 4 then jointHTest n S t s b v r z a T «X» p p₂ p₃ u l i
  else jointJTest n S t s b v r z a T «X» p p₂ p₃ u l f i

theorem jointTest.sound {a₀ z₀ : ℚ}
    (hn : 0 < n) (hS : S = 100000000) (hs : 0 < s) (hb : 0 < b) (hr : 0 < r)
    (h : jointTest mode n S t s b v r z a T «X» p p₂ p₃ u l f i = true)
    (hP : rat S t < w → P.pressureAt (w-rat S t) (rat S s) (rat S b) Q)
    (hSlope : P.r₁ ≤ 1 - shadowRate (rat S s)*(w-shadowEdge (rat S s)))
    (hQ : rat r v ≤ Q) (hR : strip n i < R)
    (hlink : Motion.Alignment P mode U)
    (ha : a₀ ≤ rat S a) (hz : z₀ ≤ rat S z)
    (hcost : (max 0 (w-z₀-a₀*(1-U.r₁)))^2 ≤ (rat S T)^2*(U.r₁^2-U.r₂)) :
    w ≤ rat S «X» := by
  have hc : (max 0 (w-rat S z-rat S a*(1-U.r₁)))^2 ≤ (rat S T)^2*(U.r₁^2-U.r₂) := by
    exact le_trans (pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl
      (sub_le_sub (sub_le_sub_left hz _) (mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr U.bound)))) 2)
      hcost
  cases hlink with
  | base V hv => exact jointGTest.sound hn hS hs hb hr h hP hSlope hQ hR hv hc
  | left => exact jointHTest.sound hn hS hs hb hr h hP hSlope hQ hR hc
  | right V hv => exact jointJTest.sound hn hS hs hb hr h hP hSlope hQ hR hv hc

end Iris71.Certificate
end UnitJointAlign

section UnitSkyRowBits
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

namespace Iris71.Certificate.JointPlan

/-- Variable-width plans within a group of rows. -/
def deck (offsets data i : ℕ) :=
  let lo := entry 24 offsets i
  let hi := entry 24 offsets (i+1)
  (data >>> lo) % (1 <<< (hi-lo))

/-- The data for each batch of twelve successive strips use a common
start and bit width in each of the five fields. Strip ends are offsets
from the smallest possible end. The checker verifies the decoded data. -/
def blocks (p : ℕ) := p % 1024
def slab (p i : ℕ) := p >>> ((p >>> (10 + 16*(i/12))) % 65536)
def stride (s : ℕ) := (s >>> 106) % 128
def record (s i : ℕ) := s >>> (113 + stride s * (i%12))
def size0 (s : ℕ) := (s >>> 10) % 32
def size1 (s : ℕ) := (s >>> 18) % 32
def size2 (s : ℕ) := (s >>> 48) % 32
def size3 (s : ℕ) := (s >>> 80) % 32
def size4 (s : ℕ) := (s >>> 101) % 32
def stop (p i : ℕ) :=
  if i = 0 then 0 else
    let s := slab p (i-1)
    i + s % 1024 + record s (i-1) % (1 <<< size0 s)
def slotId (p i : ℕ) :=
  let s := slab p i
  (s >>> 15) % 8 + (record s i >>> size0 s) % (1 <<< size1 s)
def tag (p i : ℕ) := min 3 (slotId p i)
def arg (p i : ℕ) :=
  let s := slab p i
  let y := record s i >>> (size0 s + size1 s)
  let w := (s >>> 23) % (1 <<< 25) + y % (1 <<< size2 s)
  if slotId p i = 3 then 4*w + 1 else
    let z := y >>> size2 s
    let a := (s >>> 53) % (1 <<< 27) + z % (1 <<< size3 s)
    let k := (s >>> 85) % (1 <<< 16) + (z >>> size3 s) % (1 <<< size4 s)
    4*(w + (a <<< 25) + (k <<< 52)) + 2

def width (q : ℕ) := if q % 4 = 0 then (q >>> 2) % (1 <<< 32) else (q >>> 2) % (1 <<< 25)

structure Witness where
  p : ℕ
  p₂ : ℕ
  p₃ : ℕ
  u : ℕ
  v : ℕ
  f : ℕ
  extra : ℕ

def rounded (n d : ℕ) := (n + d / 2) / d

/-- One Newton step followed by a downward correction. Only the integer
inequalities in jointTest are used to certify the result. -/
def cubeStep (x y : ℕ) : ℕ :=
  let z := (2*y + x/(y*y))/3
  if z*z*z > x then z-1 else z

def center (mode a T z x p p₂ p₃ : ℕ) : Witness :=
  let S := 100000000
  let g := if mode = 3 then 3 else 1
  let d := if mode = 3 then 4*p-S else p
  let L := x-z
  let u := min S (rounded ((a*d+g*S*L-g*S*a)*S) (T*d))
  let pos := d*T*(S*S+u*u)
  let neg := d*2*a*u*S
  let base := 2*g*S*S*u
  let h := pos+base*a-(neg+base*L)
  if mode = 4 then
    let v := min 4294967295 (max 1 (rounded (S^3*d*T) (h+3*pos-3*neg)))
    ⟨p,p₂,p₃,u,v,0,0⟩
  else
    let n := if mode = 3 then 3 else 4
    let top := g*S^4*T
    let v := min 4294967295 (max 1 (rounded top h))
    let k := (n-1)*v
    let f := min S (rounded (top+k*pos-k*neg) (n*d*T*S*S))
    ⟨p,p₂,p₃,u,v,f,0⟩

def decode (s mode a T z i q : ℕ) : Witness :=
  let S := 100000000
  let w := width q
  if q % 4 = 1 then
    let p := min S ((100*S+shadowSlope*((if s = shadowHigh then shadowTop else shadowHigh)+250100)+99-shadowSlope*w)/100)
    center mode a T z w p 0 0
  else if q % 4 = 2 then
    let p := (q >>> 27) % (1 <<< 27)
    let k := q >>> 54
    let y := cubeStep (p*p*i*S/1024) (k*2048)
    let v := cubeStep (p*i*i*S*S/1048576) (y*y/p)
    center mode a T z w p y v
  else
    let v := q >>> 2
    ⟨entry 32 v 1,entry 32 v 2,entry 32 v 3,entry 32 v 4,entry 32 v 5,entry 32 v 6,entry 32 v 7⟩

end Iris71.Certificate.JointPlan
end UnitSkyRowBits
