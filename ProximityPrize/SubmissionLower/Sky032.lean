import ProximityPrize.SubmissionLower.Sky029
import ProximityPrize.SubmissionLower.Sky023
import ProximityPrize.SubmissionLower.Sky027
set_option linter.all false
set_option Elab.async false

section AgMerge_Sky031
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
end AgMerge_Sky031

section AgMerge_Sky030
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasCoarse71 -/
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
theorem Clocked.parent_bound (H : Clocked N π D Λ) (ht : t ≤ N.T)
    (p : Stage D (panel N π t) ⊥ 4 d) (he : (t:ℚ)/Λ = «Z»+u)
    (hu : 0 < u) (hs : 0 < s)
    (hn : ∀ i ∈ U, ∀ k ∈ U, L i ≤ L k → i = k)
    (hh : ∀ i ∈ U, Site N π D Λ (d 0) 4 (L i) (z i) (q i) 2 (parentFloor («Z»+u) «Z» s))
    (hz : ∀ i ∈ U, «Z» ≤ z i) :
    Iris71.parentDebit U q z («Z»+u) («Z»+s) ≤ stream (fee4 (clip u s) 0 0 u s) 4 (ratio d) := by
  let U' := U.filter (fun i => z i < min («Z»+u) («Z»+s))
  have hl : U' ⊆ U := filter_subset _ _
  have hx (i) (hi : i ∈ U') : z i < «Z»+u ∧ z i < «Z»+s := lt_min_iff.mp (mem_filter.mp hi).2
  have h₁ := H.sum (L:=L) (U:=U') (low:=fun _ => parentFloor («Z»+u) «Z» s) (k:=fun _ => 2)
    ht p he (fun i hi j hj => hn i (hl hi) j (hl hj)) (fun i hi => hh i (hl hi))
    (by
      intro i hi j hj hk
      interval_cases j
      · exact (hx i hi).2.le
      exact (hx i hi).1.le)
    (by intros;exact le_rfl) (run4_pos (clip_pos hu hs).le le_rfl le_rfl u s)
    (fun i hi => parent_shift hu (hz i (hl hi)) (hx i hi).1 s)
  apply le_of_eq_of_le _ h₁
  unfold Iris71.parentDebit
  refine (sum_subset hl ?_).symm.trans (sum_congr rfl ?_)
  · intro i hi ho
    have he : min («Z»+u) («Z»+s) ≤ z i := le_of_not_gt (fun h => ho (mem_filter.mpr ⟨hi,h⟩))
    rw [max_eq_left (sub_nonpos.mpr he),mul_zero,mul_zero]
  intro i hi
  rw [parent_rise,max_eq_right (sub_nonneg.mpr (hx i hi).1.le),
    max_eq_right (sub_nonneg.mpr (mem_filter.mp hi).2.le)]
theorem Clocked.parent_layer (H : Clocked N π (paddedBox e F lim) Λ) (ht : t ≤ N.T)
    (p : LayerData e lim (liftSystem F π (N.V t)) 4 R d)
    (he : (t:ℚ)/Λ = a) (hu : «Z» < a) (hs : 0 < s) (hS : 0 < S)
    (hn : ∀ i ∈ U, ∀ k ∈ U, L i ≤ L k → i = k)
    (hh : ∀ i ∈ U, Site N π (paddedBox e F lim) Λ (d 0) 4 (L i) (z i) (q i/S) 2 (parentFloor a «Z» s))
    (hz : ∀ i ∈ U, «Z» ≤ z i) :
    Iris71.parentDebit U q z a («Z»+s) ≤ S *
      (if a-«Z» ≤ s then p.four.r₁ - p.four.r₂ else
        (1-p.four.r₁)+(s/(a-«Z»))*(p.four.r₁-p.four.r₂)) := by
  have ha : (t:ℚ)/Λ = «Z»+(a-«Z») := by rw [he];ring
  have hh' := H.parent_bound (q:=fun i => q i/S) ht p.stage ha (sub_pos.mpr hu) hs hn
    (by simpa only [add_sub_cancel] using hh) hz
  rw [add_sub_cancel,p.stream_parents (sub_pos.mpr hu)] at hh'
  rw [mul_comm S,← div_le_iff₀ hS]
  unfold Iris71.parentDebit at hh' ⊢
  rw [div_eq_mul_inv,sum_mul]
  refine le_of_eq_of_le (Finset.sum_congr rfl ?_) hh'
  intro i _
  ring
end Atlas71.Multi
end
end

/- AtlasPressure71 -/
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
def baseTime («Z» B₀ : ℚ) (k : ℕ) := if k = 0 then «Z»-B₀ else «Z»
def share (B₀ : ℚ) (k : ℕ) (r q : ℚ) := if k = 0 then (r+B₀)*B₀*q else r*q
theorem share_nn (hb : 0 ≤ B₀) (hl : 0 ≤ u) (hq : 0 ≤ x) (n : ℕ) :
    0 ≤ share B₀ n u x := by unfold share;split <;> positivity
theorem share_cost (k : ℕ) (hk : k ≤ 1) («Z» : ℚ) (hu : 0 < u) (hs : 0 < s) (hb : 0 ≤ B₀)
    (hl : 0 ≤ x) (hr : x ≤ Iris71.childCap s) (hq : 0 ≤ a) :
    share B₀ k x a * u * min u s * min u (Iris71.childCap s) / Iris71.childCap s ≤
      rise («Z»+u) (baseTime «Z» B₀ k) (childFloor («Z»+u) «Z» s x) a k 4 := by
  interval_cases k
  · simp only [share,baseTime,ite_true]
    rw [curve_rise hu]
    exact Iris71.charge_curve hu.le hs hl hr hb hq
  simp only [share,baseTime,one_ne_zero,ite_false,surface_rise]
  exact Iris71.charge_surface hu.le hs hl hr hq
theorem Clocked.child_bound (H : Clocked N π D Λ) (ht : t ≤ N.T)
    (p : Stage D (panel N π t) ⊥ 4 d) (he : (t:ℚ)/Λ = «Z»+u)
    (hu : 0 < u) (hs : 0 < s) (hb : 0 ≤ B₀)
    (hn : ∀ i ∈ U, ∀ k ∈ U, L i ≤ L k → i = k)
    (hh : ∀ i ∈ U, Site N π D Λ (d 0) 4 (L i) (baseTime «Z» B₀ (k i)) (q i) (k i)
      (childFloor («Z»+u) «Z» s (ℓ i)))
    (hk : ∀ i ∈ U, k i ≤ 1) (hl : ∀ i ∈ U, 0 ≤ ℓ i) (hr : ∀ i ∈ U, ℓ i ≤ Iris71.childCap s) :
    (∑ i ∈ U, share B₀ (k i) (ℓ i) (q i)) * u * min u s * min u (Iris71.childCap s) / Iris71.childCap s ≤ stream (endFee u s B₀) 4 (ratio d) := by
  have hz (i : ι) : «Z»-B₀ ≤ baseTime «Z» B₀ (k i) ∧ baseTime «Z» B₀ (k i) ≤ «Z» := by
    unfold baseTime;split <;> constructor <;> linarith
  have hh' := H.sum ht p he hn hh
    (by
      intro i hi j hj _
      apply (hz i).2.trans
      have := hl i hi
      interval_cases j <;> simp [childFloor] <;> linarith)
    (by intro i _;exact le_rfl) (end_factors hu hs hb)
    (fun i hi => child_shift hu hs (hz i).1 (hz i).2 (hk i hi) (hr i hi))
  apply le_trans _ hh'
  rw [div_eq_mul_inv,sum_mul,sum_mul,sum_mul,sum_mul]
  exact sum_le_sum fun i hi => by
    rw [← div_eq_mul_inv]
    exact share_cost _ (hk _ hi) «Z» hu hs hb (hl i hi) (hr i hi) (hh i hi).nonneg
theorem Clocked.child_layer (H : Clocked N π (paddedBox e F lim) Λ) (ht : t ≤ N.T)
    (p : LayerData e lim (liftSystem F π (N.V t)) 4 R d)
    (he : (t:ℚ)/Λ = a) (hu : «Z» < a) (hs : 0 < s) (hb : 0 ≤ B₀)
    (hn : ∀ i ∈ U, ∀ k ∈ U, L i ≤ L k → i = k)
    (hh : ∀ i ∈ U, Site N π (paddedBox e F lim) Λ (d 0) 4 (L i) (baseTime «Z» B₀ (k i))
      (q i) (k i) (childFloor a «Z» s (ℓ i)))
    (hk : ∀ i ∈ U, k i ≤ 1) (hl : ∀ i ∈ U, 0 ≤ ℓ i) (hr : ∀ i ∈ U, ℓ i ≤ Iris71.childCap s) :
    Iris71.PressureAt R (a-«Z») s B₀ (∑ i ∈ U, share B₀ (k i) (ℓ i) (q i)) := by
  have ha : (t:ℚ)/Λ = «Z»+(a-«Z») := by rw [he];ring
  have hh' := H.child_bound (ℓ:=ℓ) (k:=k) (q:=q) ht p.stage ha (sub_pos.mpr hu) hs hb hn
    (by simpa only [add_sub_cancel] using hh) hk hl hr
  rw [p.stream_terminal (sub_pos.mpr hu) hb] at hh'
  exact ⟨p.four,hh'⟩
end Atlas71.Multi
end
end

/- AtlasTandem71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset
open scoped Classical
variable {f g : ℕ → ℤ} {a b : ℤ} {n : ℕ}
theorem diff_affine (f : ℕ → ℤ) (a b : ℤ) (d m : ℕ) :
    (diff^[d+1] fun i : ℕ => ((i:ℤ)*a+b)*f i) m =
      ((m:ℤ)*a+b)*(diff^[d+1] f m) + (d+1:ℤ)*a*(diff^[d] f (m+1)) := by
  induction d generalizing m with
  | zero =>
    simp only [Function.iterate_succ_apply',Function.iterate_zero_apply,diff,Nat.cast_add,Nat.cast_one]
    ring
  | succ d ih =>
    rw [Function.iterate_succ_apply',diff,ih,ih]
    simp only [Function.iterate_succ_apply',diff,Nat.cast_succ]
    ring
theorem coeff_affine (h : Coeff f n a) (x y : ℤ) :
    Coeff (fun i : ℕ => (i*x+y)*f i) (n+1) ((n+1:ℤ)*x*a) := by
  obtain ⟨k,hk⟩ := h
  refine ⟨k,?_⟩
  intro m hm
  rw [diff_affine,Function.iterate_succ_apply',diff,hk m hm,hk (m+1) (by omega)]
  ring
theorem coeff_plus (h : Coeff f n a) (h' : Coeff g n b) :
    Coeff (fun i => f i + g i) n (a+b) := by
  have he (d i : ℕ) : (diff^[d] fun i => f i + g i) i = diff^[d] f i + diff^[d] g i := by
    induction d generalizing i with
    | zero => rfl
    | succ d ih => simp only [Function.iterate_succ_apply',diff,ih];ring
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := h'
  exact ⟨u+v,fun i hi => by rw [he,hu _ (by omega),hv _ (by omega)]⟩
structure Tandem (f g : ℕ → ℤ) (n : ℕ) (a b : ℤ) : Prop where
  top : Coeff f (n+1) (((n+1).factorial:ℤ)*a)
  lower : Coeff (fun i => f i - g i) n ((n.factorial:ℤ)*b)
theorem Tandem.start (x z : ℤ) :
    Tandem (fun i => i*x+1) (fun i => i*x+1-z) 0 x z := by
  constructor
  · refine ⟨0,fun m _ => ?_⟩
    simp [diff];ring
  · refine ⟨0,fun m _ => ?_⟩
    simp
theorem Tandem.step (h : Tandem f g n a b) (x z : ℤ) :
    Tandem (fun i => (i*x+1)*f i) (fun i => (i*x+1-z)*g i)
      (n+1) (x*a) (x*b+z*a) := by
  constructor
  · convert coeff_affine h.top x 1 using 1
    rw [Nat.factorial_succ (n+1)]
    push_cast;ring
  · have he : (fun i => (i*x+1)*f i-(i*x+1-z)*g i) =
        (fun i => (i*x+(1-z))*(f i-g i)+z*f i) := by funext i;ring
    rw [he]
    convert coeff_plus (coeff_affine h.lower x (1-z)) (scale_coeff h.top z) using 1
    rw [Nat.factorial_succ n];push_cast;ring
def jetCoef (x y : ℕ) : ℤ := 14448^2 * (2*x-y) + 2*14448*73576*y
theorem Tandem.jets (x y : ℕ) :
    Tandem (fun q => (q*14448+1:ℤ)^2 * (q*73576+1))
      (fun q => (q*14448+1-y:ℤ)^2 * (q*73576+1-2*x+y)) 2 (14448^2*73576) (jetCoef x y) := by
  have h := ((Tandem.start 73576 (2*x-y)).step 14448 y).step 14448 y
  convert h using 1 <;> first | funext i;ring | unfold jetCoef;ring | ring
theorem Tandem.none (A : Fin 0 → ℕ) (x y : ℕ) (z : Fin 0 → ℕ) :
    Coeff (tariffPoly A x y z) 2 (2*jetCoef x y) := by
  unfold tariffPoly
  simpa [Nat.factorial] using (Tandem.jets x y).lower
theorem Tandem.one (A : Fin 1 → ℕ) (x y : ℕ) (z : Fin 1 → ℕ) :
    Coeff (tariffPoly A x y z) 3
      (6*(((A 0:ℤ)+1)*jetCoef x y + 2*z 0*(14448^2*73576))) := by
  have hh := ((Tandem.jets x y).step ((A 0:ℤ)+1) (2*z 0)).lower
  convert hh using 1
  · funext q
    simp only [tariffPoly,Fin.prod_univ_one]
    ring
  · norm_num [Nat.factorial]
theorem Tandem.two (A : Fin 2 → ℕ) (x y : ℕ) (z : Fin 2 → ℕ) :
    Coeff (tariffPoly A x y z) 4
      (24*(((A 1:ℤ)+1)*(((A 0:ℤ)+1)*jetCoef x y + 2*z 0*(14448^2*73576)) +
        2*z 1*(((A 0:ℤ)+1)*(14448^2*73576)))) := by
  have hh := (((Tandem.jets x y).step ((A 0:ℤ)+1) (2*z 0)).step
    ((A 1:ℤ)+1) (2*z 1)).lower
  convert hh using 1
  · funext q
    simp only [tariffPoly,Fin.prod_univ_two]
    ring
  · norm_num [Nat.factorial]
end Atlas71.Multi
end
end

/- AtlasRate71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 8000
noncomputable section
namespace Atlas71.Multi
open Finset Iris71
open scoped Classical
variable {ι : Type} {U : Finset ι} {W b cost a val : ι → ℚ}
variable {G V D C y H «Y» : ℚ}
def charge (G V D C W : ℚ) : ℚ := W * D / (G * V * (C*88024)^2)
def normalized (y D : ℚ) : ℚ := y * 88024 / D
theorem charge_positive (hG : 0 < G) (hV : 0 < V) (hD : 0 < D) (hC : 0 < C)
    {w : ℚ} (hw : 0 ≤ w) : 0 ≤ charge G V D C w := by unfold charge;positivity
theorem cost_normal (hG : 0 < G) (hV : 0 < V) (hD : 0 < D) (hC : 0 < C)
    (hv : ∀ i ∈ U, charge G V D C (W i) * b i ≤ val i)
    (ha : ∀ i ∈ U, 0 ≤ a i)
    (ht : D * (∑ i ∈ U, a i * val i) ≤ y^2) :
    (∑ i ∈ U, W i * (a i * b i / C^2)) ≤ G * V * normalized y D ^ 2 := by
  let m := G * V * 88024^2 / D
  have he : G * V * normalized y D ^ 2 = m * (y^2 / D) := by
    unfold m normalized
    field_simp
  rw [he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((le_div_iff₀ hD).mpr (by rw [mul_comm];exact ht)) (by unfold m;positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hh := mul_le_mul_of_nonneg_left (hv i hi)
    (mul_nonneg (show 0 ≤ m by unfold m;positivity) (ha i hi))
  simp only [mul_assoc] at hh
  refine (le_of_eq ?_).trans hh
  unfold m charge
  field_simp
theorem factor_normal (hG : 0 < G) (hV : 0 < V) (hD : 0 < D) (hC : 0 < C)
    (hv : ∀ i ∈ U, charge G V D C (W i) * b i ≤ val i)
    (ha : ∀ i ∈ U, 0 ≤ a i)
    (ht : D * (∑ i ∈ U, a i * val i) ≤ y^2)
    (hd : «Y» ≤ normalized y D)
    (hq : ∀ i ∈ U, cost i * (cost i - C) ≤ a i * b i)
    (hl : ∀ i ∈ U, cost i / C ≤ normalized y D / «Y» ∨
      (G*C)*(cost i - C) ≤ a i * b i) :
    FactorBill U W (fun i => cost i / C) (fun i => a i * b i / C^2)
      G V (normalized y D) «Y» := by
  refine ⟨hd,?_,?_,cost_normal hG hV hD hC hv ha ht⟩
  · intro i hi
    rw [le_div_iff₀ (sq_pos_of_pos hC)]
    refine (le_of_eq ?_).trans (hq i hi)
    field_simp
  · intro i hi
    exact (hl i hi).imp_right fun h => (le_div_iff₀ (sq_pos_of_pos hC)).mpr
      ((le_of_eq (by field_simp)).trans h)
theorem partial_cost {a b C : ℕ} {v : ℚ} (h : (a:ℚ) * ((a - C:ℕ):ℚ) ≤ v*b) :
    (a:ℚ) * ((a:ℚ) - C) ≤ v*b := by
  refine (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)).trans h
  rw [sub_le_iff_le_add]
  exact_mod_cast (show a ≤ a - C + C by omega)
theorem price_normal {k : ℕ} {q : ℕ → ℚ}
    (hD : 0 < D) (h : (∑ i ∈ range k, q i) + H ≤ D) :
    (∑ i ∈ range k, 1/88024 * normalized (q i) D) ≤ 1-H/D := by
  simp only [normalized,div_eq_mul_inv,← Finset.mul_sum,← Finset.sum_mul]
  field_simp
  linarith
theorem square_normal {«X» «Z» : ℚ}
    (hG : 0 < G) (hV : 0 < V) (hD : 0 < D) (hC : 0 < C)
    (hw : ∀ i ∈ U, 0 ≤ W i)
    (hv : ∀ i ∈ U, a i ≤ cost i / (C*88024))
    (hn : ∀ i ∈ U, 0 ≤ a i)
    (h : (∑ i ∈ U, charge G V D C (W i) * cost i ^ 2) ≤ H)
    (hb : D * (H + «Z») ≤ «X» ^ 2) :
    (∑ i ∈ U, W i * a i ^ 2) ≤ G*V*((«X»/D)^2-«Z»/D) := by
  have hm : 0 ≤ G*V/D := by positivity
  have hh : H ≤ «X»^2/D-«Z» := by
    rw [le_sub_iff_add_le,le_div_iff₀ hD,mul_comm]
    exact hb
  have he : G*V*((«X»/D)^2-«Z»/D) = G*V/D*(«X»^2/D-«Z») := by field_simp
  rw [he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.trans hh) hm)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hn _ hi) (hv _ hi) 2) (hw _ hi)).trans_eq ?_
  unfold charge
  field_simp
theorem cost_le_normal {k : ℕ} {q : ℕ → ℕ} {a t z : ℕ} {v l : ℚ} (hC : 0 < C)
    (he : (∑ i ∈ range k, q i) = a) (hv : v ≤ t / (C*88024)) (hl : z / (C*88024) ≤ l) :
    max 0 (v-l-∑ i ∈ range k, 1/88024*((q i:ℚ)/C)) ≤ ((t-z-a:ℕ):ℚ)/(C*88024) := by
  have hpos : 0 < C*88024 := by positivity
  refine max_le (by positivity) ?_
  have hs : (∑ i ∈ range k, 1/88024*((q i:ℚ)/C)) = (a:ℚ)/(C*88024) := by
    rw [← he,Nat.cast_sum]
    simp only [div_eq_mul_inv,← Finset.mul_sum,← Finset.sum_mul]
    field_simp
  rw [hs]
  refine (sub_le_sub (sub_le_sub hv hl) le_rfl).trans ?_
  rw [← sub_div,← sub_div,div_le_div_iff_of_pos_right hpos,sub_le_iff_le_add,sub_le_iff_le_add]
  exact_mod_cast (show t ≤ t-z-a+a+z by omega)
end Atlas71.Multi
end
end

/- AtlasUnit71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 13000
noncomputable section
namespace Atlas71.Multi
open Module Finset MvPolynomial Koala73.Geometry
open scoped Classical Pointwise
universe uK
variable {σ ι K : Type} [Field K] [Fintype σ]
local notation "R" => MvPolynomial σ K
variable {M N : Submodule K (MvPolynomial σ K)} {f g : MvPolynomial σ K}
variable (E : (Fin 3 ⊕ ι) ≃ σ) {D w m : ℕ} {A : ι → ℕ}
variable [Fintype ι] [Infinite K] {L : Type} [Field L] [Algebra K L]
variable {φ : MvPolynomial σ K →ₐ[K] L} {n : ℕ}
theorem tariff_match {s : ℤ} (A : ι → ℕ) (hf : f ≠ 0) (hd : Fintype.card σ = n+1)
    (ht : Coeff (tariffPoly A (wt (jetF E) f) (wt (idxF E) f)
      (fun i => wt (seedF E i) f)) n s) :
    2 * price E (paddedBox E K A) n f = s := by
  rw [← price_double E _ hf hd]
  obtain ⟨k,hk⟩ := tariff_formula E A hf
  have h := price_coeff E A (pow_ne_zero 2 hf) hd
  have he := le_antisymm (h.compare ht ⟨k,fun i hi => (hk i hi).le⟩)
    (ht.compare h ⟨k,fun i hi => (hk i hi).ge⟩)
  unfold price mixed;rw [he]
def jetArea (x y : ℕ) : ℚ := (jetCoef x y:ℚ) / 88024^2
def spaceVolume : ℚ := 92151602049024/682029720077824
def spaceMass (d : ℕ) {κ : Type} [Fintype κ] (A : κ → ℕ) :=
  d.factorial * (14448^2*73576*∏ i, (A i+1))
theorem area_formula (x y : ℕ) :
    jetArea x y = 2*14448^2 / 88024^2 * x + 14448*(2*73576-14448)/88024^2 * y := by
  unfold jetArea jetCoef
  push_cast
  ring
theorem area_pos (x y : ℕ) : 0 ≤ jetArea x y := by
  rw [area_formula];exact add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
    (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
theorem unit3 {E : (Fin 3 ⊕ Fin 0) ≃ σ} (A : Fin 0 → ℕ) (hf : f ≠ 0) :
    normalized (price E (paddedBox E K A) 2 f) (spaceMass 3 A) =
      jetArea (wt (jetF E) f) (wt (idxF E) f) / spaceVolume := by
  have hd : Fintype.card σ = 2+1 := by rw [← Fintype.card_congr E];simp
  have h := tariff_match E A hf hd (Tandem.none _ _ _ _)
  rw [Int.cast_mul,Int.cast_ofNat] at h
  have he := mul_left_cancel₀ (by norm_num : (2:ℚ) ≠ 0) h
  rw [he]
  norm_num [normalized,spaceMass,jetArea,spaceVolume,Nat.factorial]
  ring
theorem unit4 {E : (Fin 3 ⊕ Fin 1) ≃ σ} (A : Fin 1 → ℕ) (hf : f ≠ 0) :
    normalized (price E (paddedBox E K A) 3 f) (spaceMass 4 A) =
      3/4 * (jetArea (wt (jetF E) f) (wt (idxF E) f) / spaceVolume) +
      (wt (seedF E 0) f : ℚ)*88024 / (4*((A 0:ℚ)+1)) := by
  have hd : Fintype.card σ = 3+1 := by rw [← Fintype.card_congr E];simp
  have h := tariff_match E A hf hd (Tandem.one _ _ _ _)
  push_cast at h
  rw [show price E (paddedBox E K A) 3 f = _ from (eq_div_iff (by norm_num : (2:ℚ) ≠ 0)).mpr
    ((mul_comm _ _).trans h)]
  simp only [normalized,spaceMass,Fin.prod_univ_one,jetArea,spaceVolume,Nat.factorial]
  push_cast
  field_simp
  ring
theorem unit5 {E : (Fin 3 ⊕ Fin 2) ≃ σ} (A : Fin 2 → ℕ) (hf : f ≠ 0) :
    normalized (price E (paddedBox E K A) 4 f) (spaceMass 5 A) =
      3/5 * (jetArea (wt (jetF E) f) (wt (idxF E) f) / spaceVolume) +
      (wt (seedF E 0) f : ℚ)*88024 / (5*((A 0:ℚ)+1)) +
      (wt (seedF E 1) f : ℚ)*88024 / (5*((A 1:ℚ)+1)) := by
  have hd : Fintype.card σ = 4+1 := by rw [← Fintype.card_congr E];simp
  have h := tariff_match E A hf hd (Tandem.two _ _ _ _)
  push_cast at h
  rw [show price E (paddedBox E K A) 4 f = _ from (eq_div_iff (by norm_num : (2:ℚ) ≠ 0)).mpr
    ((mul_comm _ _).trans h)]
  simp only [normalized,spaceMass,Fin.prod_univ_two,jetArea,spaceVolume,Nat.factorial]
  push_cast
  field_simp
  ring
end Atlas71.Multi
end
end

/- AtlasFocus71 -/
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
variable {μ : ℚ} {rows : Iris71.Layers μ}
structure Focus (N : Net K σ) (π : A →ₐ[K] B) (e : (Fin 3 ⊕ κ) ≃ τ) (lim : κ → ℕ)
    (Λ : ℚ) (n : ℕ) {μ : ℚ} (rows : Iris71.Layers μ) : Prop where
  clock : Clocked N π (paddedBox e F lim) Λ
  layer : ∀ i < rows.n, 0 < rows.R i → ∃ t d, t ≤ N.T ∧ (t:ℚ)/Λ = rows.level i ∧
    LayerData e lim (liftSystem F π (N.V t)) n (rows.R i) d
theorem Focus.pressure (p : Focus N π e lim Λ 4 rows) (hs : 0 < s) (hb : 0 ≤ B₀)
    (hn : ∀ i ∈ U, ∀ k ∈ U, L i ≤ L k → i = k)
    (hh : ∀ i ∈ U, ∀ a, Site N π (paddedBox e F lim) Λ (spaceMass 4 lim) 4 (L i)
      (baseTime «Z» B₀ (k i)) (q i) (k i) (childFloor a «Z» s (ℓ i)))
    (hk : ∀ i ∈ U, k i ≤ 1) (hl : ∀ i ∈ U, 0 ≤ ℓ i) (hr : ∀ i ∈ U, ℓ i ≤ Iris71.childCap s) :
    Iris71.Pressure rows «Z» s B₀ (∑ i ∈ U, share B₀ (k i) (ℓ i) (q i)) := by
  intro i hi hr' hv
  obtain ⟨t,d,ht,he,hd⟩ := p.layer i hi hr'
  apply p.clock.child_layer ht hd he hv hs hb hn _ hk hl hr
  intro j hj
  rw [hd.volume]
  exact hh j hj _
theorem Focus.coarse (p : Focus N π e lim Λ 4 rows) (hs : 0 < s) (hz : 0 ≤ «Z») (hS : 0 < S)
    (hn : ∀ i ∈ U, ∀ k ∈ U, L i ≤ L k → i = k)
    (hh : ∀ i ∈ U, ∀ a, Site N π (paddedBox e F lim) Λ (spaceMass 4 lim) 4 (L i)
      (z i) (q i/S) 2 (parentFloor a «Z» s))
    (hl : ∀ i ∈ U, «Z» ≤ z i) :
    Iris71.CoarseSource rows «Z» s S U q z := by
  refine ⟨?_,hz,hs,?_⟩
  · intro i hi
    simpa [div_mul_cancel₀ _ hS.ne'] using mul_nonneg (hh i hi 0).nonneg hS.le
  intro V hV _ i hi hr hv
  obtain ⟨t,d,ht,he,hd⟩ := p.layer i hi hr
  refine ⟨hd.four,p.clock.parent_layer (L:=L) ht hd he hv hs hS
    (fun i hi j hj => hn i (hV hi) j (hV hj)) ?_ (fun i hi => hl _ (hV hi))⟩
  intro j hj
  rw [hd.volume]
  exact hh j (hV hj) _
end Atlas71.Multi
end
end

/- AtlasPhysicalFocus71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical
open Atlas71.Multi Koala73.Geometry MvPolynomial
open Koala7054.Contact (specialize mixed seed_comm src)
open Koala7000.IsolatedJet22J (BaseField p7000)
open Koala6971.Order2 (Source2)
open K1_13 (OrderAt)
open K1_14 (L liftPoly)
open K1 (K)
open Iris71.Geo (physicalPoint slots point Ω slotsT slotsS System R Generic)
open Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {h i m a b : ℕ} {U : Submodule L Source2} {P : Source2}
variable {g : Decoders} {t : Finset K} {w z : K} {d : Fin 5 →₀ ℕ}
open Module
variable {μ : ℚ} {rows : Iris71.Layers μ}
variable {N : Net Ω (Fin 5)} {G C : ℕ}
def factor (C : ℕ) : ℚ := C * 88024
structure Pattern (U : Submodule L Source2) (h : ℕ) {μ : ℚ} (rows : Iris71.Layers μ) : Prop where
  num : rows.n = horizon h
  weight : rows.scale = (3*h*88024:ℕ)
  rank : rows.R = levelRank U h
theorem Supply.pattern_first (s : Supply g w t h U) : Pattern U h s.first := ⟨rfl,rfl,rfl⟩
theorem Supply.pattern_second (s : Supply g w t h U) (h' : 1515 ≤ h) :
    Pattern U h (s.second h') := ⟨rfl,rfl,rfl⟩
theorem Scale.factor_pos (r : Scale h a b) : 0 < factor (3*h*b) := by
  have hh : 0 < h := by have := r.low;omega
  have := r.pos
  unfold factor; positivity
theorem Scale.level (r : Scale h a b) (p : Pattern U h rows) (i : ℕ) :
    ((b*(i+1):ℕ):ℚ)/factor (3*h*b) = rows.level i := by
  rw [Iris71.Layers.level,p.weight,factor]
  have hh : 0 < h := by have := r.low;omega
  have := r.pos
  push_cast
  field_simp
  <;> ring
theorem Scale.box (r : Scale h a b) (g w t j) :
    (r.net g w t).V j ≤ boxSpace slots Ω 88021 28892 limits := sections_le _ _ _ _ _
variable {τ κ F : Type} [Fintype τ] [Fintype κ] [Field F] [Algebra Ω F]
variable {E : (Fin 3 ⊕ κ) ≃ τ} {lim : κ → ℕ} {n : ℕ}
variable {π : R →ₐ[Ω] MvPolynomial τ F}
theorem Scale.focus (r : Scale h a b) (p : Pattern U h rows)
    (hc : ∀ j, liftSystem F π ((r.net g w t).V j) ≤ boxSpace E F 88021 28892 lim)
    (hd : ∀ i < horizon h, 0 < levelRank U h i →
      ∃ d, LayerData E lim (liftSystem F π (full r g w t i)) n (levelRank U h i) d) :
    Focus (r.net g w t) π E lim (factor (3*h*b)) n rows := by
  refine ⟨⟨r.factor_pos,fun j _ => box_enlarge E (hc j) (by decide) (by decide) (fun _ => le_rfl)⟩,?_⟩
  intro i hi hr
  rw [p.num] at hi
  rw [p.rank] at hr ⊢
  obtain ⟨d,hd'⟩ := hd _ hi hr
  exact ⟨b*(i+1),d,Nat.mul_le_mul_left b hi,r.level p i,hd'⟩
theorem Supply.eyesS (s : Supply g w t h U) (r : Scale h a b) (p : Pattern U h rows) :
    Focus (r.net g w t) (generic slotsS Ω) fourSlots (rest orderS limits) (factor (3*h*b)) 4 rows :=
  r.focus p (fun j => alignS.box_le (r.box g w t j)) (fun _ hi => s.fourS r hi)
theorem Supply.eyesT (s : Supply g w t h U) (r : Scale h a b) (p : Pattern U h rows) :
    Focus (r.net g w t) (generic slotsT Ω) fourSlots (rest orderT limits) (factor (3*h*b)) 4 rows :=
  r.focus p (fun j => alignT.box_le (r.box g w t j)) (fun _ hi => s.fourT r hi)
theorem Supply.eyesBoth (s : Supply g w t h U) (r : Scale h a b) (p : Pattern U h rows) :
    Focus (r.net g w t) (generic slots Ω) threeSlots (rest orderBoth limits) (factor (3*h*b)) 3 rows :=
  r.focus p (fun j => alignBoth.box_le (r.box g w t j)) (fun _ hi => s.three r hi)
theorem sameSystem (V : System) : liftSystem Ω (AlgHom.id Ω R) V = V := by
  change Submodule.span Ω (V.map LinearMap.id : Set R) = _
  rw [Submodule.map_id,Submodule.span_eq]
theorem Supply.eyesAll (s : Supply g w t h U) (r : Scale h a b) (p : Pattern U h rows) :
    Focus (r.net g w t) (AlgHom.id Ω R) slots limits (factor (3*h*b)) 5 rows :=
  r.focus p (fun j => by rw [sameSystem];exact r.box g w t j) (fun _ hi => by rw [sameSystem];exact s.five r hi)
end Atlas71.Physical
end
end

/- AtlasSlices71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open MvPolynomial Finset Koala73.Geometry
open scoped Classical Pointwise
variable {σ ι : Type} [Fintype σ]
variable (e : (Fin 3 ⊕ ι) ≃ σ)
variable (K : Type) [Field K]
theorem box_seed_add (D w : ℕ) (a b : ι → ℕ) :
    boxSpace e K D w (a+b) = boxSpace e K D w a * boxSpace e K 0 0 b := by
  have he : box e D w (a+b) = box e D w a + box e 0 0 b := by
    ext x
    rw [Set.mem_add]
    constructor
    · rintro ⟨hd,hv,hb⟩
      let y := packExp e 0 0 0 (fun i => min (x (seedSlot e i)) (b i))
      have hy : y ≤ x := by
        intro j
        obtain ⟨i,rfl⟩ := e.surjective j
        cases i with
        | inl i =>
          change y (xSlot e i) ≤ _
          fin_cases i <;> simp [y]
        | inr i =>
          change y (seedSlot e i) ≤ x (seedSlot e i)
          simp [y]
      refine ⟨x-y,?_,y,?_,tsub_add_cancel_of_le hy⟩
      · simp only [box,Set.mem_ofPred_eq,Finsupp.tsub_apply,y,pack_jet,pack_seed]
        refine ⟨hd,hv,fun i => ?_⟩
        have h : x (seedSlot e i) ≤ a i + b i := hb i
        omega
      · simp [box,y]
    · rintro ⟨u,⟨hu,hv,hw⟩,v,⟨hx,hy,hz⟩,rfl⟩
      simp only [box,Set.mem_ofPred_eq,Finsupp.add_apply]
      exact ⟨by omega,by omega,fun i => Nat.add_le_add (hw i) (hz i)⟩
  rw [boxSpace,he,restrictSupport_add];rfl
theorem seeds_pow (a : ι → ℕ) (n : ℕ) :
    (boxSpace e K 0 0 a)^n = boxSpace e K 0 0 (fun i => n*a i) := by
  unfold boxSpace
  rw [← restrictSupport_nsmul]
  have he := box_powers e (m:=0) (D:=0) (by decide) a n
  simp only [Nat.mul_zero] at he
  rw [he]
omit [Fintype σ] in
theorem change_id (V : Submodule K (MvPolynomial σ K)) :
    liftSystem K (AlgHom.id K (MvPolynomial σ K)) V = V := by
  change Submodule.span K (V.map LinearMap.id : Set (MvPolynomial σ K)) = _
  rw [Submodule.map_id,Submodule.span_eq]
end Atlas71.Multi
end
end

/- AtlasFaces71 -/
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
abbrev wideBox := paddedBox slots Ω limits
abbrev baseBox := paddedBox threeSlots (Generic 2) (rest orderBoth limits)
abbrev leftBox := paddedBox fourSlots (Generic 1) (rest orderS limits)
abbrev rightBox := paddedBox fourSlots (Generic 1) (rest orderT limits)
theorem seedBox (a b : ℕ) :
    boxSpace slots Ω 88024 28896 ![a,b] = «Y» * S^a * T^b := by
  rw [«Y»,S,T,seeds_pow,seeds_pow,← box_seed_add]
  change _ = boxSpace slots Ω 88024 28896 (![0,0]+(fun i => a*(![1,0] i))) *
    boxSpace slots Ω 0 0 (fun i => b*(![0,1] i))
  rw [← box_seed_add]
  congr 1
  funext i; fin_cases i
  · change a = 0+a*1+b*0
    ring
  · change b = 0+a*0+b*1
    ring
theorem full_face : wideBox = «Y» * S^3612000 * T^277200 := by
  rw [← seedBox]
  change boxSpace slots Ω 88024 28896 _ = _
  congr 1
  funext i; fin_cases i <;> rfl
theorem left_face : leftBox = liftSystem (Generic 1) (generic slotsS Ω) («Y» * T^277200) := by
  have he : «Y» * T^277200 = boxSpace slots Ω 88024 28896 ![0,277200] := by
    rw [seedBox,pow_zero,mul_one]
  rw [he,alignS.box_eq]
  change boxSpace fourSlots (Generic 1) 88024 28896 _ = _
  congr 1;funext i;fin_cases i;rfl
theorem right_face : rightBox = liftSystem (Generic 1) (generic slotsT Ω) («Y» * S^3612000) := by
  have he : «Y» * S^3612000 = boxSpace slots Ω 88024 28896 ![3612000,0] := by
    rw [seedBox,pow_zero,mul_one]
  rw [he,alignT.box_eq]
  change boxSpace fourSlots (Generic 1) 88024 28896 _ = _
  congr 1;funext i;fin_cases i;rfl
theorem base_face : baseBox = liftSystem (Generic 2) (generic slots Ω) «Y» := by
  rw [«Y»,alignBoth.box_eq]
  change boxSpace threeSlots (Generic 2) 88024 28896 _ = _
  congr 1;funext i;exact Fin.elim0 i
end Iris71.Geo
end
end

/- AtlasFaceExpand71 -/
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
theorem repeat_pair (h : Good U) (g : Good V) : ProperList [U,V] :=
  ((show ProperList [] by simp [ProperList]).cons g).cons h
theorem mixed_plus (hl : ProperList L) (hd : dim J ≤ L.length+1)
    (hu : Good U) (hv : Good V) (n : ℕ) :
    mixed J ((U*V^n)::L) = mixed J (U::L) + (n:ℚ)*mixed J (V::L) := by
  rw [mixed_mul hl hd hu (hv.pow _),mixed_pow hl hd hv]
theorem cross_seed {B : System} (hb : Good B) (hu : Good U) (hv : Good V)
    (hd : dim J = 3) (n : ℕ) :
    mixed J [B,U*V^n,U] = mixed J [U,U,B] + (n:ℚ)*mixed J [U,B,V] := by
  have hf := hu.mul (hv.pow n)
  rw [mixed_perm (I:=J) ((repeat_pair hf hu).cons hb) hd.le (List.Perm.swap (U*V^n) B [U]),
    mixed_plus (repeat_pair hb hu) hd.le hu hv]
  rw [mixed_perm (I:=J) ((repeat_pair hb hu).cons hu) hd.le ((List.Perm.swap U B []).cons U),
    mixed_perm (I:=J) ((repeat_pair hb hu).cons hv) hd.le
      (show [V,B,U].Perm [U,B,V] from ((List.Perm.swap U B []).cons V).trans
        ((List.Perm.swap U V [B]).trans ((List.Perm.swap B V []).cons U)))]
theorem full_seed {B : System} (hb : Good B) (hu : Good U) (hv : Good V)
    (hd : dim J = 3) (n : ℕ) :
    mixed J [B,U*V^n,U*V^n] = mixed J [U,U,B] + 2*n*mixed J [U,B,V] +
      (n:ℚ)^2*mixed J [V,B,V] := by
  let W := U*V^n
  have hf := hu.mul (hv.pow n)
  rw [mixed_perm (I:=J) ((repeat_pair hf hf).cons hb) hd.le (List.Perm.swap W B [W]),
    mixed_plus (repeat_pair hb hf) hd.le hu hv]
  have he : mixed J [U,B,W] = mixed J [B,W,U] :=
    mixed_perm ((repeat_pair hb hf).cons hu) hd.le
      ((List.Perm.swap B U [W]).trans ((List.Perm.swap W U []).cons B))
  have he' : mixed J [V,B,W] = mixed J [W,B,V] :=
    mixed_perm ((repeat_pair hb hf).cons hv) hd.le
      (((List.Perm.swap W B []).cons V).trans ((List.Perm.swap W V [B]).trans ((List.Perm.swap B V []).cons W)))
  rw [he,he']
  dsimp only [W]
  rw [cross_seed hb hu hv hd,mixed_plus (repeat_pair hb hv) hd.le hu hv]
  ring
theorem single_seed {B : System} (hb : Good B) (hu : Good U) (hv : Good V)
    (hd : dim J = 2) (n : ℕ) :
    mixed J [B,U*V^n] = mixed J [U,B] + (n:ℚ)*mixed J [B,V] := by
  rw [mixed_perm (I:=J) (repeat_pair hb (hu.mul (hv.pow n))) hd.le (List.Perm.swap (U*V^n) B []),
    mixed_plus (L:= [B]) (by simpa [ProperList] using hb) hd.le hu hv,
    mixed_perm (I:=J) (repeat_pair hv hb) hd.le (List.Perm.swap B V [])]
end Iris71.Geo
end
end

/- AtlasPane71 -/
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
theorem seed_other (hi : seedIdeal J = ⊥) : Nonconstant J 4 := by
  intro a h
  let q : MvPolynomial (Fin 2) Ω := MvPolynomial.X 1 - MvPolynomial.C a
  have hq : q ∈ J.comap Cut.st := by
    rw [Ideal.mem_comap]
    unfold q
    rw [map_sub,MvPolynomial.aeval_X,MvPolynomial.aeval_C]
    exact h
  rw [show J.comap Cut.st = ⊥ from independent_slots hi,Ideal.mem_bot] at hq
  have he := congrArg (MvPolynomial.aeval (R:=Ω) (![0,a+1] : Fin 2 → Ω)) hq
  simp [q] at he
theorem degree_base (hp : Parent P axis) :
    deg (P.map (generic slots Ω)) baseBox = 88024*degreeG P := by
  have hd := generic_dimension slots hp.prime (independent_slots hp.seeds)
  rw [hp.size,Fintype.card_fin] at hd
  have he : dim (P.map (generic slots Ω)) = 1 := by omega
  rw [deg,he,base_face,degreeG,mixed_seed hp.prime hp.size hp.seeds jet_good,
    List.replicate_succ,List.replicate_zero]
  ring
structure Pane where
  e : (Fin 4 ⊕ Fin 1) ≃ Fin 5
  o : (Fin 1 ⊕ Fin 1) ≃ Fin 2
  h : Aligned slots fourSlots e o
  u : System
  v : System
  m : ℕ
  pos : 0 < m
  lim : rest o limits 0 + 1 = m
  gu : Good u
  gv : Good v
  frame : paddedBox fourSlots (Generic 1) (rest o limits) =
    liftSystem (Generic 1) (generic e Ω) («Y» * v^m)
  ind : ∀ {J}, J.IsPrime → seedIdeal J = ⊥ → independent e J
  line : ∀ {J}, Line J → independent e J
  proj : ∀ {J L}, J.IsPrime → independent e J → ProperList L → dim J ≤ 1+L.length →
    mixed J (u::L) = mixed (J.map (generic e Ω)) (L.map (liftSystem (Generic 1) (generic e Ω)))
  drop : ∀ {J}, J.IsPrime → dim J = 3 → seedIdeal J = ⊥ → mixed J [v,u,v] = 0
  both : ∀ {J}, dim J = 3 → mixed J [«Y»,u,v] = mixed J [«Y»,S,T]
  pair : ∀ {J}, dim J = 2 → mixed J [u,v] = mixed J [S,T]
theorem pane_proj {e : (Fin 4 ⊕ Fin 1) ≃ Fin 5} (h : directions Ω (seedPoly e Ω) = [U])
    (hp : J.IsPrime) (hi : independent e J) (hl : ProperList L) (hd : dim J ≤ 1+L.length) :
    mixed J (U::L) = mixed (J.map (generic e Ω)) (L.map (liftSystem (Generic 1) (generic e Ω))) := by
  have he := generic_mixed e hp hi hl (by simpa using hd)
  rw [h] at he
  exact he
def firstPane : Pane where
  e := slotsS
  o := orderS
  h := alignS
  u := S
  v := T
  m := 277200
  pos := by decide
  lim := rfl
  gu := S_good
  gv := T_good
  frame := left_face
  ind := fun hp hi => independent_slotsS hp (seed_first hi)
  line := fun hp => independent_slotsS hp.prime hp.seed
  proj := pane_proj directions_slotsS
  drop := seeds_right
  both := fun _ => rfl
  pair := fun _ => rfl
def secondPane : Pane where
  e := slotsT
  o := orderT
  h := alignT
  u := T
  v := S
  m := 3612000
  pos := by decide
  lim := rfl
  gu := T_good
  gv := S_good
  frame := right_face
  ind := fun hp hi => independent_slotsT hp (seed_other hi)
  line := fun hp => independent_slotsT hp.prime hp.other
  proj := pane_proj directions_slotsT
  drop := by
    intro J hp hd hi
    rw [mixed_perm (I:=J) ((repeat_pair T_good S_good).cons S_good) hd.le
      ((List.Perm.swap S T []).cons S),seeds_left hp hd hi]
  both := fun hd => mixed_perm ((repeat_pair T_good S_good).cons jet_good) hd.le
    ((List.Perm.swap S T []).cons «Y»)
  pair := fun hd => mixed_perm (repeat_pair T_good S_good) hd.le (List.Perm.swap S T [])
end Iris71.Geo
end
end

/- IrisGeoDirectReverse -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual
variable {C Z₀ : Ideal R} {A : System} {F Q N D : R} {d : ℕ}
local notation "U" => axisU
local notation "B₁" => frame 1 1
local notation "B₂" => frame 2 2
theorem reverse_zero (hp : Parent Z₀ false) (ha : Good A) : mixed Z₀ [T,A,T] = 0 := by
  let : Infinite (Generic 1) := Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
  have hs := seed_other hp.seeds
  have hm := generic_dimension slotsT hp.prime (independent_slotsT hp.prime hs)
  rw [hp.size,Fintype.card_fin] at hm
  have hj : dim (Z₀.map (generic slotsT Ω)) ≤ 2 := by omega
  have h₁ := ha.change_system (Generic 1) (generic slotsT Ω)
  have he := mixed_pow (l:=[liftSystem (Generic 1) (generic slotsT Ω) A])
    (by simpa [ProperList] using h₁) hj (standard_good (Fin 4) (Generic 1)) 0
  rw [pow_zero,Nat.cast_zero,zero_mul] at he
  rw [rotate3 hp.size.le T_good ha T_good,rotate3 hp.size.le ha T_good T_good,
    mixed_slotsT hp.prime hs ((proper1 ha).cons T_good)
      (by simp [hp.size]),List.map_cons,List.map_cons,List.map_nil,T_image,he]
def reverseX (Z₀ : Ideal R) := mixed Z₀ [B₂,U,T]
def reverseY (Z₀ : Ideal R) := mixed Z₀ [B₂,B₂,T]/2-reverseX Z₀
theorem reverse_nn (hd : dim Z₀ = 3) : 0 ≤ reverseX Z₀ ∧ 0 ≤ reverseY Z₀ := by
  have hm := mixed_mono ((proper1 T_good).cons (frame_good 2 2)) hd.le
    axisU_good (frame_good 1 1) (jet_pencil (by decide : (0:Fin 5) ≤ 1))
  rw [three_swap hd axisU_good (frame_good 2 2) T_good] at hm
  exact ⟨mixed_nonneg (((proper1 T_good).cons axisU_good).cons (frame_good ..)) hd.le,
    by unfold reverseY reverseX
       linarith only [hm,jet_index ((proper1 T_good).cons (frame_good 2 2)) hd.le]⟩
theorem reverse_price (hd : dim Z₀ = 3) :
    Link.c θ*reverseY Z₀+Plane.a θ*reverseX Z₀ ≤ degreeJ Z₀ := by
  have hh := jet_mixed ((proper1 T_good).cons jet_good) hd.le
  rw [three_swap hd axisU_good jet_good T_good,three_swap hd (frame_good 2 2) jet_good T_good,
    jet_mixed ((proper1 T_good).cons axisU_good) hd.le,
    jet_mixed ((proper1 T_good).cons (frame_good 2 2)) hd.le,
    three_swap hd axisU_good (frame_good 2 2) T_good] at hh
  rw [degreeJ,hh]
  unfold Link.c Plane.a θ reverseY reverseX
  linarith only [mixed_nonneg (((proper1 T_good).cons axisU_good).cons axisU_good) hd.le]
theorem Probe.reverse (p : Probe Z₀ F Q N D) (q : PlaneLaw Z₀ F d)
    (h : Parent Z₀ false) (hv : dim (planeIdeal Z₀) = 3) :
    mixed Z₀ [varied Ω Q,B₁,T] ≤ reverseY Z₀+planeX F*reverseX Z₀ := by
  have hd := h.size
  have hw := (plane_widths h.prime hd hv).2
  have hh := p.polar.estimate ((proper1 T_good).cons (frame_good 1 1)) hd.le
  rw [reverse_zero h (frame_good ..),hw,three_swap hd S_good (frame_good 1 1) T_good,q.total] at hh
  have h₁ := jet_index ((proper1 T_good).cons (frame_good 2 2)) hd.le
  rw [three_swap hd (frame_good 1 1) (frame_good 2 2) T_good] at h₁
  have h₂ := jet_index ((proper1 T_good).cons axisU_good) hd.le
  rw [three_swap hd (frame_good 1 1) axisU_good T_good,hw] at h₂
  rw [q.second] at h₂ hh
  have hx : (1:ℚ) ≤ planeX F := by exact_mod_cast p.polar.vertical.trans_le p.polar.xy
  unfold reverseY reverseX
  linarith only [hh,h₁,mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hx)]
end Iris71.Geo.Flow
end
end

/- IrisGeoDirectProper -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual
variable {C Z₀ : Ideal R} {F Q N D : R} {d : ℕ}
local notation "B₁" => frame 1 1
theorem reverse_limit (hd : dim Z₀ = 3) (hj : degreeJ Z₀ ≤ 300000)
    (hx : (planeX F:ℚ)*degreeJ Z₀ ≤ 570000000) :
    reverseY Z₀ + planeX F*reverseX Z₀ < p7000 := by
  obtain ⟨h₁,h₂⟩ := reverse_nn hd
  have h₃ := reverse_price hd
  have h₄ := (le_add_of_nonneg_right (mul_nonneg Dual.slope.ap.le h₁)).trans h₃
  have h₅ := (le_add_of_nonneg_left (mul_nonneg (Link.c_pos Dual.slope).le h₂)).trans h₃
  have h₆ := (mul_le_mul_of_nonneg_left h₅ (Nat.cast_nonneg (planeX F))).trans hx
  norm_num [Link.c,Plane.a,θ,p7000] at h₄ h₆ ⊢
  linarith only [h₄,h₆,hj]
theorem Probe.remains (p : Probe Z₀ F Q N D) (q : PlaneLaw Z₀ F d) (hn : Q ∉ Z₀)
    (h : Parent Z₀ false) (hv : dim (planeIdeal Z₀) = 3)
    (hj : degreeJ Z₀ ≤ 300000) (hx : (planeX F:ℚ)*degreeJ Z₀ ≤ 570000000)
    (hc : C.IsPrime) (hd : dim C = 2) (hs : Nonconstant C 3) (hl : Z₀ ≤ C)
    (hi : PairFull C) (he : pEquation ∈ C) : Q ∉ C := by
  obtain ⟨H,b⟩ := branch hc hd hi
  have ht := b.lower hc hd hs
    (show MvPolynomial.X 3^p7000 - MvPolynomial.X 4 ∈ C from he) (by decide)
  intro hm
  have hu := component_cut h.prime h.size hn hc hd hl hm ((proper1 T_good).cons (frame_good 1 1))
    rfl (varied_good _) (varied_var _)
  exact (reverse_limit h.size hj hx).not_ge ((ht.trans hu).trans (p.reverse q h hv))
theorem regular_choice (q : PlaneLaw Z₀ F d)
    (h : Parent Z₀ false) (hv : dim (planeIdeal Z₀) = 3)
    (hj : degreeJ Z₀ ≤ 300000) (hx : (planeX F:ℚ)*degreeJ Z₀ ≤ 570000000)
    (hc : C.IsPrime) (hd : dim C = 2) (hs : Nonconstant C 3) (hl : Z₀ ≤ C)
    (hi : PairFull C) (he : pEquation ∈ C)
    (hp : 0 < planeY F → ∃ Q N D, Probe Z₀ F Q N D ∧ Q ∉ Z₀) :
    Adequate Z₀ C F := by
  intro hy
  obtain ⟨Q,N,D,p,hn⟩ := hp hy
  exact ⟨Q,N,D,p,p.remains q hn h hv hj hx hc hd hs hl hi he⟩
end Iris71.Geo.Flow
end
end

/- AtlasMarginalHigh71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset Module MvPolynomial
open scoped Classical Pointwise
variable {K E L ι σ : Type} [Field K] [Field E] [Field L] [Algebra K E] [Algebra K L]
  [Algebra E L] [IsScalarTower K E L] [Fintype ι]
variable {A B : Submodule K L} {d e : G ι}
variable {V : ι → Submodule K L} {θ : MvPolynomial ι K →ₐ[K] E} {x y : L}
variable {κ : Type} [Fintype κ] {U : κ → Submodule K (MvPolynomial ι K)}
variable {l : List κ} {a b : ℤ}
theorem high_transfer [Infinite K] (hm : Ratios θ) (hu : Valid U)
    [Module.Finite K A] [Module.Finite K B] (h : «over» E B = «over» E A)
    (hh : High (fun d => steps l (size (pull θ L U) B) d = a)) :
    High (fun d => steps l (size (pull θ L U) A) d = a) := by
  have : ∀ i, Module.Finite K (pull θ L U i) := by
    intro i;have := (hu.1 i).2;unfold pull;infer_instance
  obtain ⟨e,c,hc,ht⟩ := pull_clear hm hu h.ge
  obtain ⟨e',c',hc',ht'⟩ := pull_clear hm hu h.le
  obtain ⟨r,hr⟩ := (hh.both (size_le hc ht l)).both (size_le hc' ht' l)
  refine ⟨r+e',fun d hd => ?_⟩
  have hd' : r ≤ d := fun i => (Nat.le_add_right _ _).trans (hd i)
  have h₀ : r ≤ d-e' := fun i => Nat.le_sub_of_add_le (hd i)
  have h₁ := (hr d hd').1.2
  have h₂ := (hr (d-e') h₀).2
  rw [(hr (d+e) (fun i => (hd' i).trans (Nat.le_add_right _ _))).1.1] at h₁
  rw [(hr (d-e') h₀).1.1,show d-e'+e' = d from funext fun i =>
    Nat.sub_add_cancel ((Nat.le_add_left _ _).trans (hd i))] at h₂
  exact le_antisymm h₁ h₂
theorem marginal_high [Infinite K] (hm : Ratios θ) (hu : Valid U) [Module.Finite K A]
    (hb : High (fun d => steps l (fun d => col (RingHom.ker θ) (piece U d)) d = b)) :
    High (fun d => steps l (size (pull θ L U) A) d = (finrank E («over» E A):ℤ) * b) := by
  let v := Module.finBasis E («over» E A)
  let y := fun i => (v i).val
  let B := Submodule.span K (Set.range y)
  have hB : Module.Finite K B := Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_range _))
  have hs : «over» E B = «over» E A := by
    unfold B
    rw [«over»,Submodule.span_span_of_tower]
    exact basis_span («over» E A) v
  have hy : LinearIndependent E y := v.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr
    («over» E A).injective_subtype)
  have hh : High (fun d => steps l (size (pull θ L U) B) d =
      (finrank E («over» E A):ℤ) * b) := by
    refine hb.mp (fun d hd => ?_)
    unfold B
    rw [sample_tensor hu hy,Fintype.card_fin,steps_scale,hd]
  exact high_transfer hm hu hs hh
end Atlas71.Multi
end
end

/- AtlasJump71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 11000
noncomputable section
namespace Atlas71.Multi
open Module Finset MvPolynomial Koala73.Geometry
open scoped Classical Pointwise
variable {K E L ι σ κ : Type} [Field K] [Field E] [Field L] [Algebra K E] [Algebra K L]
  [Algebra E L] [IsScalarTower K E L] [Fintype ι] [Fintype κ] [Finite σ]
local notation "R" => MvPolynomial ι K
local notation "S" => MvPolynomial σ K
variable {A : Submodule K (MvPolynomial ι K)} {U : κ → Submodule K (MvPolynomial ι K)}
variable {l : List (Submodule K (MvPolynomial ι K))}
variable {θ : MvPolynomial ι K →ₐ[K] E} {δ : MvPolynomial σ K →ₐ[K] L}
variable {π : MvPolynomial ι K →ₐ[K] MvPolynomial σ K}
variable {I : Ideal (MvPolynomial ι K)} {J : Ideal (MvPolynomial σ K)}
variable {D B : Submodule K (MvPolynomial σ K)}
theorem jump_rank [Infinite K] (hm : Ratios θ) (h : δ.comp π = castTo θ L)
    (hl : ProperList l) (hq : dim (RingHom.ker θ) ≤ l.length)
    (B : Submodule K S) [Module.Finite K B] :
    High (fun d => moves (l.map (carry π)) (col (RingHom.ker δ))
      (sheet (carry π ∘ canon l) B d) =
      (finrank E («over» E (B.map δ.toLinearMap)):ℤ)*symbol (RingHom.ker θ) l) := by
  let U := canon l
  have hu := canon_valid hl
  obtain ⟨t,ht⟩ := list_at (W:=U) (t:=l) (fun _ h => canon_mem h)
  have hb : High (fun d => steps t (fun d => col (RingHom.ker θ) (piece U d)) d =
      symbol (RingHom.ker θ) l) := by
    rw [moves_piece,ht]
    exact symbol_fixed hu (fun _ h => canon_mem h) hq
  have he := marginal_high (A:=B.map δ.toLinearMap) hm hu hb
  rw [← carried_size h hu,moves_steps,← List.map_map,ht] at he
  exact he
def growthRank (E : Type) [Field E] [Algebra E L] (δ : S →ₐ[K] L)
    (B D : Submodule K S) :=
  finrank E («over» E ((B * D).map δ.toLinearMap)) - finrank E («over» E (B.map δ.toLinearMap))
theorem jump_eq
    (hB : Good B) (hD : Good D) (δ : S →ₐ[K] L) :
    (growthRank E δ B D : ℤ) =
    (finrank E («over» E ((B*D).map δ.toLinearMap)):ℤ) - finrank E («over» E (B.map δ.toLinearMap)) := by
  have := (hB.mul hD).2
  have he : B ≤ B*D := by
    intro x hx;simpa using Submodule.mul_mem_mul hx hD.1
  exact Int.ofNat_sub (Submodule.finrank_mono (Submodule.span_mono (Submodule.map_mono he)))
theorem rank_stage (hD : Good D) (hu : Valid U) (π : R →ₐ[K] S) :
    Valid (extend (extend (carry π ∘ U) D) (standard σ K)) := by
  have hh : ∀ i, Good (extend (extend (carry π ∘ U) D) (standard σ K) i) := by
    rintro (_|(_|i))
    · exact standard_good _ _
    · exact hD
    exact carry_good _ (hu.1 i)
  exact ⟨hh,(standard_ample σ K).inc (product_le (fun i => (hh i).1) none)⟩
def stageBox (D : Submodule K S) (m : ℕ) := D^m * standard σ K ^ m
theorem jump_high [Infinite K] (hD : Good D) (hl : ProperList l)
    (hd : dim J ≤ l.length+1) (π : R →ₐ[K] S) :
    ∃ a : ℕ, ∀ m ≥ a, High (fun d =>
      moves (D::l.map (carry π)) (col J) (sheet (carry π ∘ canon l) (stageBox D m) d) =
        symbol J (D::l.map (carry π))) := by
  let U := canon l
  let W := extend (extend (carry π ∘ U) D) (standard σ K)
  have hv : ∀ A ∈ D :: l.map (carry π), ∃ i, W i = A := by
    intro A hA
    rcases List.mem_cons.mp hA with rfl|ha
    · exact ⟨some none,rfl⟩
    obtain ⟨B,hB,rfl⟩ := List.mem_map.mp ha
    obtain ⟨i,hi⟩ := canon_mem hB
    exact ⟨some (some i),congrArg (carry π) hi⟩
  obtain ⟨a,ha⟩ := High.uniform (symbol_fixed (rank_stage hD (canon_valid hl) π) hv
    (I:=J) (by simpa using hd))
  refine ⟨a,fun m hm => ⟨fun _ => a,fun d hd' => ?_⟩⟩
  let e : G (Option (Option (Option (Fin l.length)))) := fun o => o.elim m fun z => z.elim m d
  have he := ha e (by rintro (_|(_|i));exact hm;exact hm;exact hd' i)
  rw [piece_extend,piece_extend,mul_assoc] at he
  exact he
end Atlas71.Multi
end
end

/- AtlasIncrement71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 11000
noncomputable section
namespace Atlas71.Multi
open Module Finset MvPolynomial Koala73.Geometry
open scoped Classical Pointwise
variable {K E L ι σ κ : Type} [Field K] [Field E] [Field L] [Algebra K E] [Algebra K L]
  [Algebra E L] [IsScalarTower K E L] [Fintype ι] [Fintype κ] [Fintype σ]
local notation "R" => MvPolynomial ι K
local notation "S" => MvPolynomial σ K
variable {A : Submodule K (MvPolynomial ι K)} {U : κ → Submodule K (MvPolynomial ι K)}
variable {l : List (Submodule K (MvPolynomial ι K))}
variable {θ : MvPolynomial ι K →ₐ[K] E} {δ : MvPolynomial σ K →ₐ[K] L}
variable {π : MvPolynomial ι K →ₐ[K] MvPolynomial σ K}
variable {I : Ideal (MvPolynomial ι K)} {J : Ideal (MvPolynomial σ K)}
variable {D B : Submodule K (MvPolynomial σ K)}
variable [Infinite K]
theorem jump_calc (hm : Ratios θ) (h : δ.comp π = castTo θ L)
    (hD : Good D) (hl : ProperList l) (hq : dim (RingHom.ker θ) ≤ l.length)
    (hd : dim (RingHom.ker δ) ≤ l.length+1) :
    ∃ k : ℕ, ∀ m ≥ k, mixed (RingHom.ker δ) (D::l.map (carry π)) =
      (growthRank E δ (stageBox D m) D:ℚ) * mixed (RingHom.ker θ) l := by
  obtain ⟨a,ha⟩ := jump_high hD hl hd π
  refine ⟨a,fun m hm' => ?_⟩
  let B := stageBox D m
  have hB : Good B := (hD.pow _).mul ((standard_good σ K).pow _)
  have := hB.2
  have := (hB.mul hD).2
  obtain ⟨d,h₁,h₂,h₃⟩ := ((ha m hm').both
    ((jump_rank hm h hl hq B).both (jump_rank hm h hl hq (B*D)))).use
  rw [moves_cons,sheet,mul_assoc] at h₁
  have he : symbol (RingHom.ker δ) (D::l.map (carry π)) =
      (growthRank E δ B D:ℤ) * symbol (RingHom.ker θ) l := by
    rw [←h₁,jump_eq hB hD,sub_mul,←h₂,←h₃];rfl
  rw [mixed,mixed,he,Int.cast_mul,Int.cast_natCast]
theorem jump_projection (hm : Ratios θ) (h : δ.comp π = castTo θ L)
    (hd : dim (RingHom.ker δ) ≤ dim (RingHom.ker θ)+1) (hD : Good D) :
    ∃ d : ℕ, ∀ l : List (Submodule K R), ProperList l →
      dim (RingHom.ker θ) ≤ l.length →
      mixed (RingHom.ker δ) (D::l.map (carry π)) = d*mixed (RingHom.ker θ) l := by
  let I := RingHom.ker θ
  let p := List.replicate (dim I) (standard ι K)
  have hp : ProperList p := ProperList.replicate (standard_good _ _) _
  have hq : dim (RingHom.ker θ) ≤ p.length := (List.length_replicate ..).ge
  have hpos : 0 < mixed I p := deg_positive (RingHom.ker_isPrime θ).ne_top
    (standard_good _ _) (standard_ample _ _)
  obtain ⟨r,hr⟩ := jump_calc hm h hD hp hq (hd.trans (Nat.add_le_add_right hq _))
  refine ⟨growthRank E δ (stageBox D r) D,fun l hl hd' => ?_⟩
  obtain ⟨s,hs⟩ := jump_calc hm h hD hl hd' (hd.trans (Nat.add_le_add_right hd' _))
  have he := (hr (r+s) (by omega)).symm.trans (hr r le_rfl)
  rw [hs (r+s) (by omega),mul_right_cancel₀ hpos.ne' he]
theorem growth_projection (hj : J.IsPrime) (π : R →ₐ[K] S)
    (hd : dim J ≤ dim (J.comap π) + 1) (hD : Good D) :
    ∃ d : ℕ, ∀ l : List (Submodule K R), ProperList l → dim (J.comap π) ≤ l.length →
      mixed J (D::l.map (carry π)) = d*mixed (J.comap π) l := by
  let I := J.comap π
  let : I.IsPrime := hj.comap π
  let L := FractionRing (S ⧸ J)
  let E := FractionRing (R ⧸ I)
  let ψ := (geomPoint J).comp π
  have he : RingHom.ker ψ = I := congrArg (fun Q : Ideal S => Q.comap π) (ker_geomPoint J)
  let g := Ideal.Quotient.liftₐ I ψ (fun x hx => show x ∈ RingHom.ker ψ by rw [he];exact hx)
  have hg : Function.Injective g := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [← he];exact hx)
  let u : E →ₐ[K] L := IsFractionRing.liftAlgHom hg
  let : Algebra E L := u.toRingHom.toAlgebra
  let : IsScalarTower K E L := IsScalarTower.of_algebraMap_eq fun x => (u.commutes x).symm
  have h : (geomPoint J).comp π = castTo (geomPoint I) L := by
    apply AlgHom.ext
    intro x
    change ψ x = u (algebraMap (R ⧸ I) E (Ideal.Quotient.mk I x))
    rw [show u = IsFractionRing.liftAlgHom hg from rfl,IsFractionRing.liftAlgHom_apply,
      IsFractionRing.lift_algebraMap]
    rfl
  have hh := jump_projection (geom_ratios I) h (by rw [ker_geomPoint,ker_geomPoint];exact hd) hD
  rw [ker_geomPoint,ker_geomPoint] at hh
  exact hh
end Atlas71.Multi
end
end

/- AtlasPaneDegree71 -/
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
namespace Pane
variable (p : Pane)
abbrev π := generic p.e Ω
abbrev image (P : Ideal R) := P.map p.π
abbrev D := paddedBox fourSlots (Generic 1) (rest p.o limits)
abbrev jet := liftSystem (Generic 1) p.π «Y»
def β : ℚ := p.m / 88024
def I (P : Ideal R) := mixed P [«Y»,«Y»,p.u] / 88024^2
def H (P : Ideal R) := degreeG P / 2 + p.I P / (4*p.β)
def surf (P : Ideal R) := mixed P [«Y»,p.u] / 88024
def count (P : Ideal R) := mixed P [p.u]
def W : ℕ := spaceMass 4 (rest p.o limits)
theorem β_pos : 0 < p.β := div_pos (Nat.cast_pos.mpr p.pos) (by norm_num)
theorem W_expr : (p.W:ℚ) = 4*p.β*Dual.V*88024^4 := by
  rw [W,spaceMass,Fin.prod_univ_one,p.lim,β,Dual.V]
  norm_num [Nat.factorial]
  ring
theorem dimension (hp : P.IsPrime) (hi : independent p.e P) :
    dim (p.image P) + 1 = dim P := by
  rw [generic_dimension p.e hp hi,Fintype.card_fin,Nat.add_comm]
theorem center (hp : P.IsPrime) (hi : independent p.e P) :
    (p.image P).comap p.π = P := (generic_prime p.e hp hi).2
theorem prime (hp : P.IsPrime) (hi : independent p.e P) :
    (p.image P).IsPrime := (generic_prime p.e hp hi).1
theorem degree_parent (hp : Parent P axis) :
    deg (p.image P) p.D = 88024^2 * (p.I P + 2*p.β*degreeG P) := by
  have hi := p.ind hp.prime hp.seeds
  have hd := p.dimension hp.prime hi
  rw [hp.size] at hd
  have he : dim (p.image P) = 2 := by omega
  have hf := jet_good.mul (p.gv.pow p.m)
  have hh := p.proj hp.prime hi (repeat_pair hf hf) hp.size.le
  rw [deg,he]
  simp only [D,p.frame,List.replicate_succ,List.replicate_zero]
  simp only [List.map_cons,List.map_nil] at hh
  rw [show p.image P = P.map (generic p.e Ω) from rfl,←hh,full_seed p.gu jet_good p.gv hp.size,
    p.drop hp.prime hp.size hp.seeds,p.both hp.size,degreeG,I,β]
  ring
theorem degree_H (hp : Parent P axis) :
    deg (p.image P) p.D = 88024^2 * (4*p.β*p.H P) := by
  rw [p.degree_parent hp,H]
  have := p.β_pos
  field_simp
  ring
theorem cross_parent (hp : Parent P axis) :
    mixed (p.image P) [p.D,p.jet] = 88024^2 * (p.I P + p.β*degreeG P) := by
  have hi := p.ind hp.prime hp.seeds
  have hf := jet_good.mul (p.gv.pow p.m)
  have hh := p.proj hp.prime hi (repeat_pair hf jet_good) hp.size.le
  simp only [List.map_cons,List.map_nil] at hh
  rw [D,p.frame]
  exact hh.symm.trans (by rw [cross_seed p.gu jet_good p.gv hp.size,p.both hp.size,degreeG,I,β];ring)
theorem degree_surf (hp : Surface P) :
    deg (p.image P) p.D = 88024 * (p.surf P + p.β*surfaceN P) := by
  have hi := p.ind hp.prime hp.seeds
  have hd := p.dimension hp.prime hi
  rw [hp.size] at hd
  have he : dim (p.image P) = 1 := by omega
  have hf := jet_good.mul (p.gv.pow p.m)
  have hh := p.proj hp.prime hi (L:=[«Y» * p.v^p.m]) (by simpa [ProperList] using hf) hp.size.le
  rw [deg,he,D,p.frame,List.replicate_succ,List.replicate_zero]
  exact hh.symm.trans (by rw [single_seed p.gu jet_good p.gv hp.size,p.pair hp.size,surf,surfaceN,β];ring)
theorem surf_jet (hp : Surface P) : deg (p.image P) p.jet = 88024*p.surf P := by
  have hi := p.ind hp.prime hp.seeds
  have hd := p.dimension hp.prime hi
  rw [hp.size] at hd
  have he : dim (p.image P) = 1 := by omega
  have hh := p.proj hp.prime hi (L:=[«Y»]) (by simpa [ProperList] using jet_good) hp.size.le
  rw [deg,he,List.replicate_succ,List.replicate_zero]
  exact hh.symm.trans (by rw [mixed_perm (I:=P) (repeat_pair p.gu jet_good) hp.size.le
    (List.Perm.swap «Y» p.u []),surf];ring)
theorem degree_line (hp : Line P) : deg (p.image P) p.D = p.count P := by
  have hd := p.dimension hp.prime (p.line hp)
  rw [hp.size] at hd
  rw [deg,show dim (p.image P) = 0 by omega,List.replicate_zero]
  exact (p.proj hp.prime (p.line hp) (L:=[]) (by simp [ProperList]) hp.size.le).symm
end Pane
end Iris71.Geo
end
end
end AgMerge_Sky030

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
