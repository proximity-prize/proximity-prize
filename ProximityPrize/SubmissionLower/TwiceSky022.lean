-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.TwiceSky021
set_option linter.all false
set_option Elab.async false

namespace Twice
set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasSupport71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset MvPolynomial Koala73.Geometry Module
open scoped Classical
variable {σ τ ι K : Type} [Field K] [Fintype τ] [Fintype ι]
variable (e : (τ ⊕ ι) ≃ σ)
variable {A : ι → ℕ} {F : Set (σ →₀ ℕ)} {H : Set (τ →₀ ℕ)}
variable {V : Submodule K (MvPolynomial σ K)} {f : MvPolynomial σ K}
theorem exp_pair {a b : σ →₀ ℕ} (h : keep e a = keep e b) (g : omitExp e a = omitExp e b) :
    a = b := by
  ext j
  obtain ⟨i,rfl⟩ := e.surjective j
  cases i with
  | inl i => exact DFunLike.congr_fun h i
  | inr i => exact DFunLike.congr_fun g i
theorem generic_coeff (f : MvPolynomial σ K) (a : τ →₀ ℕ) :
    (generic e K f).coeff a = coeffMap K ι
      (∑ d ∈ f.support, if keep e d = a then monomial (omitExp e d) (f.coeff d) else 0) := by
  rw [map_sum]
  conv => lhs; rw [as_sum f,map_sum,coeff_sum]
  apply sum_congr rfl
  intro d hd
  rw [generic_monomial,coeff_monomial]
  by_cases he : keep e d = a
  · simp [he]
  · simp [he,Ne.symm he]
theorem keep_support (f : MvPolynomial σ K) :
    (generic e K f).support = f.support.image (keep e) := by
  ext a
  rw [MvPolynomial.mem_support_iff,generic_coeff,map_ne_zero_iff _ (show Function.Injective (coeffMap K ι)
    from IsFractionRing.injective _ _),Finset.mem_image]
  constructor
  · intro h
    by_contra! he
    apply h
    exact sum_eq_zero fun d hd => if_neg (he _ hd)
  rintro ⟨d,hd,rfl⟩ h
  have hz := congrArg (fun g : MvPolynomial ι K => g.coeff (omitExp e d)) h
  rw [coeff_sum,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply,sum_eq_single_of_mem d hd,if_pos rfl,coeff_monomial,if_pos rfl] at hz
  · exact mem_support_iff.mp hd hz
  intro a ha hne
  split
  next he => rw [coeff_monomial];split
             · next h' => exact (hne (exp_pair e he (by first | exact h' | exact h'.symm))).elim
             · rfl
  next => rw [AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply]
theorem wt_generic (w : (τ →₀ ℕ) → ℕ) (f : MvPolynomial σ K) :
    wt w (generic e K f) = wt (fun d => w (keep e d)) f := by
  rw [wt,keep_support,Finset.sup_image]
  rfl
theorem generic_weight_partial (w : (τ →₀ ℕ) → ℕ)
    (h : ∀ x y, w (x+y) = w x + w y) (i : σ) :
    wt w (generic e K (pderiv i f)) ≤ wt w (generic e K f) := by
  rw [wt_generic,wt_generic]
  refine Finset.sup_le fun d hd => ?_
  have hh := Finset.le_sup (f:=fun a => w (keep e a)) (support_partial hd)
  have he : ∀ x y, keep e (x+y) = keep e x + keep e y := by
    intros;ext;simp
  rw [he,h] at hh
  exact le_trans (Nat.le_add_right _ _) hh
theorem generic_deriv {κ : Type} (E : (Fin 3 ⊕ κ) ≃ τ) (i : σ) (f : MvPolynomial σ K) :
    generic e K (pderiv i f) ∈ envelope E (generic e K f) :=
  (box_mem E).mpr ⟨generic_weight_partial _ _ (jetF_add E) i,
    generic_weight_partial _ _ (idxF_add E) i,fun j => generic_weight_partial _ _ (seedF_add E j) i⟩
end Atlas71.Multi
end
end

/- AtlasSlope71 -/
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
local notation "M" => idealOfVars σ L
local notation "XW" => weightedVars L w
def slope (δ : A →ₐ[K] L) (w : σ → ℕ) (f : A) : Germ :=
  ∑ i, C (δ (pderiv i f)) * «X» i ^ w i
theorem slope_add (δ : A →ₐ[K] L) (w : σ → ℕ) (f g : A) :
    slope δ w (f+g) = slope δ w f + slope δ w g := by
  simp only [slope,map_add,add_mul,sum_add_distrib]
theorem slope_mul_X (δ : A →ₐ[K] L) (w : σ → ℕ) (f : A) (j : σ) :
    slope δ w (f * «X» j) = C (δ («X» j)) * slope δ w f + C (δ f) * «X» j ^ w j := by
  unfold slope
  simp only [pderiv_mul,map_add,map_mul,add_mul,sum_add_distrib]
  rw [mul_sum]
  have hs : ∑ i, C (δ f) * C (δ (pderiv i («X» j))) * «X» i ^ w i = C (δ f) * «X» j ^ w j := by
    rw [sum_eq_single j]
    · simp
    · intro i _ hi;simp [pderiv_X_of_ne (Ne.symm hi)]
    · simp
  rw [hs]
  congr 1
  apply sum_congr rfl
  intro i hi
  ring
theorem linear_error (δ : A →ₐ[K] L) (hw : ∀ i, 0 < w i) (f : A) :
    branch δ w f - C (δ f) - slope δ w f ∈ M * XW := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [branch_C,show δ (C c) = algebraMap K L c from δ.commutes _]
    simp [slope]
  | add f g hf hg =>
    rw [map_add,map_add,map_add,slope_add]
    convert Ideal.add_mem _ hf hg using 1
    ring
  | mul_X f i hf =>
    have ha : branch δ w f - C (δ f) ∈ M := by
      rw [← pow_one M,← thick_at_zero,thick_one,map_sub,aeval_C,branch_eval _ hw]
      exact sub_self _
    have hb : («X» i : Germ)^w i ∈ XW := Ideal.subset_span ⟨i,rfl⟩
    have hc := Ideal.mul_mem_mul ha hb
    rw [map_mul,map_mul,map_mul,slope_mul_X,branch_X]
    convert Ideal.add_mem _ (Ideal.mul_mem_left _ (C (δ («X» i))) hf) hc using 1
    ring
theorem linear_mem (δ : A →ₐ[K] L) (hw : ∀ i, 0 < w i) (h : δ f = 0) (hf : f ∈ I) :
    slope δ w f ∈ I.map (branch δ w) ⊔ M * XW := by
  have hh := linear_error δ hw f
  rw [h,map_zero,sub_zero] at hh
  have ht : branch δ w f ∈ I.map (branch δ w) ⊔ M * XW :=
    Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hf)
  simpa using Ideal.sub_mem _ ht (Ideal.mem_sup_right hh)
end Atlas71.Multi
end
end

/- AtlasEliminate71 -/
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
local notation "M" => idealOfVars σ L
local notation "XW" => weightedVars L w
variable {Q : Ideal (MvPolynomial σ L)} {i j : σ} {u : Finset σ}
def Solves (δ : A →ₐ[K] L) (w : σ → ℕ) (u : Finset σ) :=
  ∀ Q : Ideal Germ, (RingHom.ker δ).map (branch δ w) ≤ Q → M * weightedVars L w ≤ Q →
    (∀ i ∈ u, MvPolynomial.X i ^ w i ∈ Q) → weightedVars L w ≤ Q
omit [Fintype σ] in
theorem solve_scale {a : L} {z : Germ} (ha : a ≠ 0) (hz : C a * z ∈ Q) : z ∈ Q := by
  have h := Q.mul_mem_left (C a⁻¹) hz
  rwa [← mul_assoc,← map_mul,inv_mul_cancel₀ ha,map_one,one_mul] at h
omit [Fintype σ] in
theorem sum_component {v : σ → Germ} (hi : i ∈ u)
    (h : ∑ j ∈ u, v j ∈ Q) (ht : ∀ j ∈ u, j ≠ i → v j ∈ Q) : v i ∈ Q := by
  rw [← add_sum_erase _ _ hi] at h
  have hn : ∑ j ∈ u.erase i, v j ∈ Q :=
    Ideal.sum_mem _ (fun j hj => ht j (mem_erase.mp hj).2 (mem_erase.mp hj).1)
  simpa using Q.sub_mem h hn
theorem slope_in (hw : ∀ i, 0 < w i) (hf : f ∈ RingHom.ker δ)
    (h : (RingHom.ker δ).map (branch δ w) ≤ Q) (hm : M * XW ≤ Q) :
    slope δ w f ∈ Q := sup_le h hm (linear_mem δ hw hf hf)
theorem solves_all (δ : A →ₐ[K] L) (w : σ → ℕ) :
    Solves δ w univ := by
  intro Q _ _ h
  rw [weightedVars]
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact h _ (mem_univ i)
theorem Solves.remove (S : Solves δ w u) (hw : ∀ i, 0 < w i)
    (hf : f ∈ RingHom.ker δ) (h₁ : pderiv i f ∉ RingHom.ker δ)
    (h₂ : ∀ j ∉ u, pderiv j f = 0) : Solves δ w (u.erase i) := by
  intro Q h hm hq
  apply S Q h hm
  intro j hj
  by_cases he : j = i
  · subst j
    refine solve_scale (show δ (pderiv i f) ≠ 0 from h₁)
      (sum_component (mem_univ i) (slope_in hw hf h hm) ?_)
    intro k _ hk
    by_cases hv : k ∈ u
    · exact Q.mul_mem_left _ (hq k (mem_erase.mpr ⟨hk,hv⟩))
    · simp [h₂ k hv]
  exact hq _ (mem_erase.mpr ⟨he,hj⟩)
theorem solves_one (hw : ∀ i, 0 < w i)
    (hf : f ∈ RingHom.ker δ) (h₁ : pderiv i f ∉ RingHom.ker δ) :
    Solves δ w (univ.erase i) :=
  (solves_all δ w).remove hw hf h₁ (by simp)
theorem slope_pair (hw : ∀ i, 0 < w i) (hf : f ∈ RingHom.ker δ)
    (h : (RingHom.ker δ).map (branch δ w) ≤ Q) (hm : M * XW ≤ Q) (hne : i ≠ j)
    (hq : ∀ k ∈ (univ.erase i).erase j, MvPolynomial.X k ^ w k ∈ Q) :
    C (δ (pderiv i f)) * MvPolynomial.X i ^ w i + C (δ (pderiv j f)) * MvPolynomial.X j ^ w j ∈ Q := by
  let v := fun k => C (δ (pderiv k f)) * MvPolynomial.X k ^ w k
  have hz : ∑ k, v k ∈ Q := slope_in hw hf h hm
  rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ _
    (mem_erase.mpr ⟨hne.symm,mem_univ _⟩),← add_assoc] at hz
  have hn : ∑ k ∈ (univ.erase i).erase j, v k ∈ Q :=
    Ideal.sum_mem _ (fun k hk => Q.mul_mem_left _ (hq k hk))
  simpa [v] using Q.sub_mem hz hn
theorem solves_two (hw : ∀ i, 0 < w i) (hf : f ∈ RingHom.ker δ) (hg : g ∈ RingHom.ker δ)
    (hne : i ≠ j) (hdet : pderiv i f * pderiv j g - pderiv j f * pderiv i g ∉ RingHom.ker δ) :
    Solves δ w ((univ.erase i).erase j) := by
  intro Q h hm hq
  have h₁ := slope_pair hw hf h hm hne hq
  have h₂ := slope_pair hw hg h hm hne hq
  let d := δ (pderiv i f) * δ (pderiv j g) - δ (pderiv j f) * δ (pderiv i g)
  have hd : d ≠ 0 := by
    rw [RingHom.mem_ker,map_sub,map_mul,map_mul] at hdet
    exact hdet
  rw [weightedVars]
  apply Ideal.span_le.mpr
  rintro _ ⟨k,rfl⟩
  by_cases hi : k = i
  · subst k
    apply solve_scale hd
    dsimp only [d]
    rw [map_sub,map_mul,map_mul]
    convert Q.sub_mem (Q.mul_mem_left (C (δ (pderiv j g))) h₁)
      (Q.mul_mem_left (C (δ (pderiv j f))) h₂) using 1
    ring
  by_cases hj : k = j
  · subst k
    apply solve_scale hd
    dsimp only [d]
    rw [map_sub,map_mul,map_mul]
    convert Q.sub_mem (Q.mul_mem_left (C (δ (pderiv i f))) h₂)
      (Q.mul_mem_left (C (δ (pderiv i g))) h₁) using 1
    ring
  exact hq k (mem_erase.mpr ⟨hj,mem_erase.mpr ⟨hi,mem_univ _⟩⟩)
end Atlas71.Multi
end
end

/- AtlasFill71 -/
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
local notation "M" => idealOfVars σ L
local notation "XW" => weightedVars L w
variable {Q : Ideal (MvPolynomial σ L)} {i j : σ} {u : Finset σ}
variable {b : ℕ}
def normalProduct (w : σ → ℕ) (u : Finset σ) := ∏ i, if i ∈ u then 1 else w i
theorem normalProduct_erase (w : σ → ℕ) (hi : i ∈ u) :
    normalProduct w (u.erase i) = normalProduct w u * w i := by
  have h : ∀ j, (if j ∈ u.erase i then 1 else w j) =
      (if j ∈ u then 1 else w j) * (if j = i then w i else 1) := by
    intro j;by_cases he : j = i
    · subst j; simp [hi]
    · simp [he]
  simp only [normalProduct,h,prod_mul_distrib]
  simp
theorem Solves.limit (h : Solves δ w u) (hw : ∀ i, 0 < w i) :
    ∀ m, localSize ((RingHom.ker δ).map (branch δ w)) 0 m ≤
      normalProduct w u * (m+u.card).choose u.card := by
  apply transverse
  apply h
  · exact le_sup_of_le_left le_sup_left
  · exact le_sup_right
  · intro i hi
    have hn : («X» i : Germ) ∈ via ((RingHom.ker δ).map (branch δ w)) u :=
      Ideal.mem_sup_right (Ideal.subset_span ⟨i,hi,rfl⟩)
    exact Ideal.mem_sup_left (Ideal.pow_mem_of_mem _ hn _ (hw i))
theorem Solves.complete [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (h : Solves δ w u) (hw : ∀ i, 0 < w i)
    (hb : ∀ i ∈ u, w i ≤ b) (hd : dim (RingHom.ker δ) ≤ u.card) :
    ∃ v, Solves δ w v ∧ v.card = dim (RingHom.ker δ) ∧
      normalProduct w v ≤ normalProduct w u * b ^ (u.card - dim (RingHom.ker δ)) := by
  induction u using Finset.strongInductionOn with
  | _ u ih =>
    rcases hd.eq_or_lt with he|he
    · exact ⟨u,h,he.symm,by rw [he,Nat.sub_self,pow_zero,mul_one]⟩
    obtain ⟨f,hf,i,hi,h₁,h₂⟩ := next_coord p (RingHom.ker_isPrime δ) u he
    have hc := card_erase_of_mem hi
    obtain ⟨v,hv,hh,hm⟩ := ih (u.erase i) (erase_ssubset hi) (h.remove hw hf h₁ h₂)
      (fun j hj => hb j (mem_erase.mp hj).2) (by omega)
    refine ⟨v,hv,hh,hm.trans ?_⟩
    rw [normalProduct_erase w hi,show u.card - dim (RingHom.ker δ) =
      (u.erase i).card - dim (RingHom.ker δ) + 1 by omega,pow_succ',← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hb i hi))
end Atlas71.Multi
end
end

/- AtlasTerrain71 -/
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
omit [Fintype σ] in
theorem tangent_bot (σ K : Type) [Field K] :
    tangent (⊥ : Ideal (MvPolynomial σ K)) = ⊥ := by
  apply bot_unique
  intro f h
  apply Ideal.mem_bot.mpr
  ext d
  have hm : homogeneousComponent d.degree f ∈
      (⊥ : Ideal (MvPolynomial σ K)) ⊔ idealOfVars σ K ^ (d.degree+1) := h _
  rw [bot_sup_eq] at hm
  have hh := (mem_pow_idealOfVars_iff' _ _).mp hm d (by omega)
  rw [coeff_homogeneousComponent,if_pos rfl] at hh
  exact hh
theorem local_bot (h : Fintype.card σ = n) :
    localCost (⊥ : Ideal A) n = 1 := by
  rw [localCost,tangent_bot,← h,← dim_zero_ideal K σ,cost_at_dim,affineDegree_bot]
theorem chart_bot (hπ : Function.Injective π) (ρ : A →+* Germ) :
    chartIdeal π.toRingHom ρ ⊥ = ⊥ := by
  have h : Ideal.comap π.toRingHom (⊥ : Ideal B) = ⊥ := by
    ext a
    rw [Ideal.mem_comap,Ideal.mem_bot,Ideal.mem_bot]
    exact map_eq_zero_iff _ hπ
  rw [chartIdeal,h,Ideal.map_bot]
theorem test_formula (hc : ChartAt π.toRingHom ρ J) (hp : J.IsPrime)
    (hd : dim (tangent (chartIdeal π.toRingHom ρ J)) ≤ dim J+r) (I : Ideal B) :
    (hc.test hp r hd).mass n I = localCost (chartIdeal π.toRingHom ρ I) (n+r) := rfl
theorem test_initial (hc : ChartAt π.toRingHom ρ J) (hp : J.IsPrime)
    (hd : dim (tangent (chartIdeal π.toRingHom ρ J)) ≤ dim J+r)
    (hπ : Function.Injective π) (h : Fintype.card σ = n+r) :
    (hc.test hp r hd).mass n ⊥ = 1 := by
  rw [test_formula,chart_bot hπ,local_bot h]
end Atlas71.Multi
end
end

/- AtlasCollect71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset Koala73.Geometry
open scoped Classical
variable {σ k ι : Type} [Field k] [Finite σ]
local notation "R" => MvPolynomial σ k
variable {I P : Ideal (MvPolynomial σ k)}
variable {D : Submodule k (MvPolynomial σ k)}
variable {n : ℕ} {S : List (Ideal (MvPolynomial σ k))}
variable {U : Finset ι} {T : ι → JetTest σ k}
variable {v b : ι → ℚ} {g : Ideal (MvPolynomial σ k) → ℚ}
theorem flat_single (hi : P.IsPrime) (hn : dim P = n) (hg : 0 ≤ g P)
    (hd : ∀ i ∈ U, dim (T i).center = n)
    (hinj : Set.InjOn (fun i => (T i).center) U)
    (hc : ∀ i ∈ U, v i * (T i).mass n (T i).center ≤ g (T i).center) :
    ∑ i ∈ U, v i * (T i).mass n P ≤ g P := by
  by_cases hx : ∃ i ∈ U, (T i).center = P
  · obtain ⟨i,hi',rfl⟩ := hx
    rw [sum_eq_single_of_mem i hi']
    · exact hc i hi'
    intro j hj hne
    have ha : ¬ (T i).center ≤ (T j).center :=
      fun h => hne (hinj hj hi' (prime_eq_of_dim hi (T j).prime.ne_top h
        (by rw [hd j hj,hn])).symm)
    rw [(T j).away ha,mul_zero]
  push Not at hx
  rw [sum_eq_zero]
  · exact hg
  intro i h
  have ha : ¬ P ≤ (T i).center := fun ht =>
    hx i h (prime_eq_of_dim hi (T i).prime.ne_top ht (by rw [hd i h,hn])).symm
  rw [(T i).away ha,mul_zero]
theorem list_bound {m : ι → Ideal R → ℚ}
    (h : ∀ P ∈ S, ∑ i ∈ U, v i * m i P ≤ g P) :
    (∑ i ∈ U, v i * (S.map (m i)).sum) ≤ (S.map g).sum := by
  induction S with
  | nil => simp
  | cons P S ih =>
    simp only [List.map_cons,List.sum_cons,mul_add,Finset.sum_add_distrib]
    exact add_le_add (h P (by simp)) (ih (fun Q hQ => h Q (by simp [hQ])))
theorem flat_bound
    (hs : ∀ P ∈ S, P.IsPrime ∧ dim P = n) (hg : ∀ P ∈ S, 0 ≤ g P)
    (hd : ∀ i ∈ U, dim (T i).center = n)
    (hinj : Set.InjOn (fun i => (T i).center) U)
    (hc : ∀ i ∈ U, v i * (T i).mass n (T i).center ≤ g (T i).center) :
    (∑ i ∈ U, v i * (S.map ((T i).mass n)).sum) ≤ (S.map g).sum :=
  list_bound (m:=fun i => (T i).mass n) fun P hP =>
    flat_single (hs P hP).1 (hs P hP).2 (hg P hP) hd hinj hc
variable [Infinite k]
theorem collect (hD : Good D) (hs : ∀ P ∈ S, P.IsPrime ∧ dim P = n)
    (hd : ∀ i ∈ U, dim (T i).center = n)
    (hinj : Set.InjOn (fun i => (T i).center) U)
    (hc : ∀ i ∈ U, v i * (T i).mass n (T i).center ≤ deg (T i).center D)
    (hm : ∀ i ∈ U, b i ≤ v i * (S.map ((T i).mass n)).sum) :
    (∑ i ∈ U, b i) ≤ fee D S :=
  (sum_le_sum hm).trans (flat_bound (g:=fun P => deg P D) hs
    (fun P _ => deg_nonneg hD P) hd hinj hc)
end Atlas71.Multi
end
end

/- AtlasProbe71 -/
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
def geomPoint (P : Ideal A) [P.IsPrime] : A →ₐ[K] FractionRing (A ⧸ P) :=
  (IsScalarTower.toAlgHom K (A ⧸ P) _).comp (Ideal.Quotient.mkₐ K P)
theorem ker_geomPoint (P : Ideal A) [P.IsPrime] : RingHom.ker (geomPoint P) = P := by
  ext f
  rw [RingHom.mem_ker]
  change algebraMap (A ⧸ P) (FractionRing (A ⧸ P)) (Ideal.Quotient.mk P f) = 0 ↔ _
  rw [map_eq_zero_iff _ (IsFractionRing.injective _ _),Ideal.Quotient.eq_zero_iff_mem]
theorem orderAt_partial (δ : A →ₐ[K] L) (w : σ → ℕ) (hf : f ≠ 0) {i : σ}
    (hi : pderiv i f ≠ 0) :
    orderAt δ w f - w i ≤ orderAt δ w (pderiv i f) := by
  rw [orderAt_iff hi,original,← pderiv_map]
  exact ((orderAt_iff (δ:=δ) (w:=w) hf).mp le_rfl).partial i
theorem through_char (K L : Type) [Field K] [Field L] [Algebra K L] (p : ℕ)
    [CharP K p] : CharP L p := by
  refine ⟨fun m => ?_⟩
  rw [← CharP.cast_eq_zero_iff K p m,← map_eq_zero_iff (algebraMap K L)
    (algebraMap K L).injective,map_natCast]
def van (N : Net K σ) (I : Ideal A) (f : A) : ℕ :=
  if h : I.IsPrime then orderAt (geomPoint I) N.w f else 0
theorem van_eq (N : Net K σ) (hp : I.IsPrime) (f : A) :
    van N I f = orderAt (geomPoint I) N.w f := dif_pos hp
theorem van_mul (N : Net K σ) (I : Ideal A) (hf : f ≠ 0) (hg : g ≠ 0) :
    van N I (f*g) = van N I f + van N I g := by
  by_cases hp : I.IsPrime
  · simp only [van_eq N hp,orderAt_mul _ _ hf hg]
  · simp [van,hp]
theorem van_pos (N : Net K σ) (hp : I.IsPrime) (hf : f ≠ 0) :
    0 < van N I f ↔ f ∈ I := by
  rw [van_eq N hp,branch_pos N.bound hf,← RingHom.mem_ker,ker_geomPoint]
theorem van_partial (N : Net K σ) (hp : I.IsPrime) (hf : f ≠ 0) {i : σ}
    (hi : pderiv i f ≠ 0) : van N I f - N.w i ≤ van N I (pderiv i f) := by
  rw [van_eq N hp,van_eq N hp]
  exact orderAt_partial _ _ hf hi
structure Probe (N : Net K σ) (π : A →ₐ[K] B) (J : Ideal B) (n b : ℕ) where
  T : JetTest τ F
  center : T.center = J
  initial : T.mass n ⊥ = 1
  bound : T.mass (dim J) J ≤ b
  direct : ∀ f ≠ 0, T.order (π f) (van N (J.comap π) f)
  vanish : ∀ x t, T.order x t → 0 < t → x ∈ J
  level : ∀ t ≤ N.T, ∀ x ∈ enlarge (liftSystem F π (N.V t)), T.order x (t-N.top (J.comap π))
  removed : ∀ t ≤ N.T, ∀ (x y : B) (f : A), π f = x*y → f ≠ 0 →
    ∀ g ∈ discount (enlarge (liftSystem F π (N.V t))) x,
      T.order g (t-N.top (J.comap π)-van N (J.comap π) f)
theorem get_probe [IsAlgClosed K] [Fact p.Prime] [CharP K p]
    (hπ : Restriction π) (hj : J.IsPrime) (ha : N.Valid p)
    (hs : letI := hj.comap π; Solves (geomPoint (J.comap π)) N.w u)
    (hb : ∀ i ∈ u, N.w i ≤ c) (hd : dim (J.comap π) ≤ u.card)
    (hn : dim J+r = dim (J.comap π)) (hn' : Fintype.card σ = n+r)
    (hm : normalProduct N.w u * c ^ (u.card - dim (J.comap π)) ≤ b) :
    Nonempty (Probe N π J n b) := by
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
  refine ⟨hc.test hj r hx,rfl,test_initial hc hj hx hπ.1 hn',?_,?_,?_,?_,?_⟩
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
end Atlas71.Multi
end
end

/- AtlasTariff71 -/
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option maxRecDepth 13000
noncomputable section
namespace Atlas71.Multi
open Module Finset MvPolynomial Koala73.Geometry
open scoped Classical Pointwise
universe uK
variable {σ ι K : Type uK} [Field K] [Fintype σ]
local notation "R" => MvPolynomial σ K
variable {M N : Submodule K (MvPolynomial σ K)} {f g : MvPolynomial σ K}
variable (E : (Fin 3 ⊕ ι) ≃ σ) {D w m : ℕ} {A : ι → ℕ}
variable [Fintype ι] [Infinite K] {L : Type uK} [Field L] [Algebra K L]
variable {φ : MvPolynomial σ K →ₐ[K] L} {n : ℕ}
theorem price_coeff (A : ι → ℕ) (hf : f ≠ 0) (hd : Fintype.card σ = n+1) :
    Coeff (fun i => col (Ideal.span {f}) (paddedBox E K A^i)) n
      (symbol (⊥ : Ideal R) (envelope E f :: List.replicate n (paddedBox E K A))) := by
  have hd' : dim (⊥ : Ideal R) ≤ n+1 := by rw [dim_zero_ideal,hd]
  have hx := (NZ.bot hf).cut_dim hd'
  rw [bot_sup_eq] at hx
  have he := (box_sharp E (D:=88024) (m:=14448) (by decide) (fun i => A i + 1) hf).symbol
    (padded_ample E K A) (padded_good E K A) (envelope_good E f) hd'
  rw [he]
  exact pure_symbol _ (padded_good E K A) (padded_ample E K A) hx
theorem price_double (A : ι → ℕ) (hf : f ≠ 0) (hd : Fintype.card σ = n+1) :
    price E (paddedBox E K A) n (f^2) = 2*price E (paddedBox E K A) n f := by
  have hB := padded_good E K A
  apply le_antisymm
  · have hs := (price_coeff E A (pow_ne_zero 2 hf) hd).compare
      (scale_coeff (price_coeff E A hf hd) 2) (by
        refine ⟨0,?_⟩
        intro i _
        have := (hB.pow i).2
        have hh := (box_sharp E (D:=88024) (m:=14448) (by decide)
          (fun i => A i + 1) hf).trim (envelope_good E f).1 i
        simpa using col_power (A:=(paddedBox E K A)^i) f hh 2)
    unfold price mixed
    exact_mod_cast hs
  rw [two_mul,pow_two]
  exact price_add E _ hB (by rw [dim_zero_ideal,hd]) hf hf
omit [Infinite K] [Fintype ι] in
theorem shrink (hf : f ≠ 0) (hd : wt (jetF E) f ≤ D) (hw : wt (idxF E) f ≤ w)
    (ha : ∀ i, wt (seedF E i) f ≤ A i) :
    f*g ∈ boxSpace E K D w A ↔ g ∈ boxSpace E K (D-wt (jetF E) f)
      (w-wt (idxF E) f) (fun i => A i-wt (seedF E i) f) := by
  by_cases hg : g = 0
  · simp [hg]
  have he (u : (σ →₀ ℕ) → ℕ) (hu : ∀ x y, u (x+y) = u x+u y)
      (t : ℕ) (hh : wt u f ≤ t) : wt u (f*g) ≤ t ↔ wt u g ≤ t - wt u f := by
    unfold wt at *
    rw [sup_weight_mul_field _ hu hf hg];omega
  rw [box_mem E,box_mem E,he _ (jetF_add E) _ hd,he _ (idxF_add E) _ hw]
  simp only [he _ (seedF_add E _) _ (ha _)]
omit [Infinite K] in
theorem shrink_col (hf : f ≠ 0) (hd : wt (jetF E) f ≤ D) (hw : wt (idxF E) f ≤ w)
    (ha : ∀ i, wt (seedF E i) f ≤ A i) :
    col (Ideal.span {f}) (boxSpace E K D w A) = (finrank K (boxSpace E K D w A):ℤ) -
      finrank K (boxSpace E K (D-wt (jetF E) f) (w-wt (idxF E) f)
      (fun i => A i-wt (seedF E i) f)) := by
  have := (box_good E K D w A).2
  have := (box_good E K (D-wt (jetF E) f) (w-wt (idxF E) f)
    (fun i => A i-wt (seedF E i) f)).2
  have hh := col_diff (A:=boxSpace E K (D-wt (jetF E) f) (w-wt (idxF E) f)
    (fun i => A i-wt (seedF E i) f)) (B:=boxSpace E K D w A) (NZ.bot hf)
    (fun _ => (shrink E hf hd hw ha).mpr) (by
      simp only [Submodule.restrictScalars_bot,bot_sup_eq]
      exact fun _ => (shrink E hf hd hw ha).mp)
  rwa [bot_sup_eq,col_bot,col_bot] at hh
omit [Infinite K] in
theorem box_rank_one (hd : 2*m ≤ D) (A : ι → ℕ) :
    finrank K (boxSpace E K D (2*m) A) = (m+1)^2 * (D-m+1) * ∏ i, (A i + 1) := by
  have hp := boxSpace_rank E K hd A 1
  rw [pow_one] at hp
  simpa only [one_mul] using hp
def tariffPoly (A : ι → ℕ) (x y : ℕ) (z : ι → ℕ) (q : ℕ) : ℤ :=
  (q*14448+1:ℤ)^2 * (q*73576+1) * (∏ i, ((q:ℤ)*((A i:ℤ)+1)+1)) -
    ((q:ℤ)*14448+1-y)^2 * ((q:ℤ)*73576+1-2*x+y) * (∏ i, ((q:ℤ)*((A i:ℤ)+1)+1-2*z i))
omit [Infinite K] in
theorem tariff_formula (A : ι → ℕ) (hf : f ≠ 0) :
    ∃ k, ∀ q ≥ k, col (Ideal.span {f^2}) (paddedBox E K A ^ q) =
      tariffPoly A (wt (jetF E) f) (wt (idxF E) f) (fun i => wt (seedF E i) f) q := by
  let x := wt (jetF E) f
  let y := wt (idxF E) f
  let z := fun i => wt (seedF E i) f
  refine ⟨2*x+y+2*univ.sup z,?_⟩
  intro q hq
  have hs (i : ι) : 2*z i ≤ q*(A i+1) := by
    have hx : z i ≤ univ.sup z := Finset.le_sup (f:=z) (mem_univ i)
    rw [Nat.mul_succ];omega
  have hd : 2*(q*14448-y) ≤ q*88024 - 2*x := by omega
  have hw : q*28896-2*y = 2*(q*14448-y) := by omega
  rw [paddedBox,box_power_eq E (m:=14448) (by decide)]
  rw [shrink_col E (pow_ne_zero 2 hf) (by rw [wt_pow (jetF_add E) hf];change 2*x ≤ _;omega)
    (by rw [wt_pow (idxF_add E) hf];change 2*y ≤ _;omega)
    (fun i => by rw [wt_pow (seedF_add E i) hf];exact hs i)]
  rw [wt_pow (jetF_add E) hf,wt_pow (idxF_add E) hf,
    show (fun i => q*(A i+1)-wt (seedF E i) (f^2)) = (fun i => q*(A i+1)-2*z i) by
      funext i;rw [wt_pow (seedF_add E i) hf]]
  change (finrank K (boxSpace E K (q*88024) (q*28896) (fun i => q*(A i+1))):ℤ) -
    finrank K (boxSpace E K (q*88024-2*x) (q*28896-2*y) (fun i => q*(A i+1)-2*z i)) =
    tariffPoly A x y z q
  rw [hw,box_rank_one E hd,show q*28896=2*(q*14448) by omega,box_rank_one E (by omega),
    show q*88024-q*14448 = q*73576 by rw [← Nat.mul_sub]]
  have hv : q*14448-y ≤ q*88024-2*x := by omega
  have hs' : ∀ i, ((q*(A i+1)-2*z i+1:ℕ):ℤ) = (q:ℤ)*((A i:ℤ)+1)+1-2*z i := by
    intro i;rw [Nat.cast_add,Nat.cast_sub (hs i)];push_cast;ring
  unfold tariffPoly
  simp only [Nat.cast_sub hv,Nat.cast_sub (show y ≤ q*14448 by omega),
    Nat.cast_sub (show 2*x ≤ q*88024 by omega),Nat.cast_mul,Nat.cast_pow,Nat.cast_prod,
    hs',Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  ring
end Atlas71.Multi
end
end

/- AtlasMarginal71 -/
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
def Ratios (θ : MvPolynomial ι K →ₐ[K] E) := ∀ x : E, ∃ p q, θ q ≠ 0 ∧ θ p / θ q = x
theorem Clears.scaled (hm : Ratios θ) (hx : Clears (seed θ L) B x)
    (r : E) : Clears (seed θ L) B (r • x) := by
  obtain ⟨d,c,hc,hc0,hcx⟩ := hx
  obtain ⟨a,b,hb,rfl⟩ := hm r
  obtain ⟨u,hu⟩ := seed_mem (L:=L) θ a
  obtain ⟨v,hv⟩ := seed_mem (L:=L) θ b
  have h0 : algebraMap E L (θ b) ≠ 0 := (map_ne_zero_iff _ (algebraMap E L).injective).mpr hb
  have ht := fun i => (seed_good (L:=L) θ i).1
  refine ⟨(u⊔v)+d,_,cell_mul (piece_mono ht (le_sup_right : v ≤ u ⊔ v) hv) hc,
    mul_ne_zero h0 hc0,?_⟩
  rw [Algebra.smul_def,map_div₀,mul_mul_mul_comm,mul_div_cancel₀ _ h0]
  exact sheet_mul (piece_mono ht (le_sup_left : u ≤ u ⊔ v) hu) hcx
theorem marginal_mem (hm : Ratios θ) (hx : x ∈ «over» E B) :
    Clears (seed θ L) B x := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact Clears.base hy
  | zero => exact Clears.base (B.zero_mem)
  | add _ _ _ _ h₁ h₂ => exact h₁.add h₂
  | smul r _ _ h => exact h.scaled hm r
theorem marginal_clear (hm : Ratios θ) [Module.Finite K A] (h : «over» E A ≤ «over» E B) :
    ∃ e, ∃ c : L, c ≠ 0 ∧ ∀ x ∈ A, c*x ∈ sheet (seed θ L) B e := by
  obtain ⟨s,hs,eq⟩ := Submodule.fg_def.mp (Submodule.FG.of_finite (N:=A))
  obtain ⟨e,c,_,hc,hh⟩ := clear_set s hs (fun x hx =>
    marginal_mem hm (h (over_mem E (show x ∈ A from eq ▸ Submodule.subset_span hx))))
  have hi : A ≤ (sheet (seed θ L) B e).comap (LinearMap.mulLeft K c) := by
    rw [← eq]
    exact Submodule.span_le.mpr (fun _ hx => hh _ hx)
  exact ⟨e,c,hc,fun _ hx => hi hx⟩
variable {κ : Type} [Fintype κ] {U : κ → Submodule K (MvPolynomial ι K)}
variable {l : List κ} {a b : ℤ}
def pull (θ : MvPolynomial ι K →ₐ[K] E) (L : Type) [Field L] [Algebra K L]
    [Algebra E L] [IsScalarTower K E L] (U : κ → Submodule K (MvPolynomial ι K)) :=
  fun i => (U i).map (castTo θ L).toLinearMap
theorem pull_clear (hm : Ratios θ) (hu : Valid U) [Module.Finite K A] (h : «over» E A ≤ «over» E B) :
    ∃ e, ∃ c : L, c ≠ 0 ∧ ∀ x ∈ A, c*x ∈ sheet (pull θ L U) B e := by
  obtain ⟨e,c,hc,hh⟩ := marginal_clear hm h
  obtain ⟨k,hk⟩ := hu.2 _ (cube_good K e).2
  rw [product_pow] at hk
  refine ⟨fun _ => k,c,hc,fun x hx => ?_⟩
  have hv := hh x hx
  rw [sheet,seed_piece] at hv
  have ht := Submodule.map_mono (f:=(castTo θ L).toLinearMap) hk
  rw [map_piece] at ht
  exact (mul_le_mul_left ht B) hv
theorem marginal_compare [Infinite K] (hm : Ratios θ) (hu : Valid U) [Module.Finite K A]
    [Module.Finite K B] (h : «over» E A ≤ «over» E B)
    (ha : High (fun d => steps l (size (pull θ L U) A) d = a))
    (hb : High (fun d => steps l (size (pull θ L U) B) d = b)) : a ≤ b := by
  have : ∀ i, Module.Finite K (pull θ L U i) := by
    intro i;have := (hu.1 i).2;unfold pull;infer_instance
  obtain ⟨e,c,hc,ht⟩ := pull_clear hm hu h
  obtain ⟨r,hr⟩ := hb
  obtain ⟨d,⟨hh,ht'⟩,hu'⟩ := ((ha.both (size_le hc ht l)).both
    (show High (fun d => r ≤ d) from ⟨r,fun _ h => h⟩)).use
  rw [hh,hr (d+e) (fun i => (hu' i).trans (Nat.le_add_right _ _))] at ht'
  exact ht'
omit [Fintype κ] in
theorem steps_scale (l : List κ) (f : G κ → ℤ) (a : ℤ) (d : G κ) :
    steps l (fun t => a*f t) d = a*steps l f d := by
  induction l generalizing f with
  | nil => rfl
  | cons i l ih =>
    rw [steps,steps,show step i (fun t => a*f t) = fun t => a*step i f t from by
      funext t;rw [step,step,mul_sub],ih]
theorem sample_tensor (hu : Valid U) {γ : Type} [Fintype γ] {y : γ → L}
    (hy : LinearIndependent E y) (θ : MvPolynomial ι K →ₐ[K] E) :
    size (pull θ L U) (Submodule.span K (Set.range y)) =
      fun d => (Fintype.card γ:ℤ) * col (RingHom.ker θ) (piece U d) := by
  funext d
  have : ∀ i, Module.Finite K (U i) := fun i => (hu.1 i).2
  have := finite_piece U d
  let M := (piece U d).map θ.toLinearMap
  have he : piece (pull θ L U) d = M.map (IsScalarTower.toAlgHom K E L).toLinearMap := by
    unfold M pull
    rw [← map_piece,← Submodule.map_comp];rfl
  have : Module.Finite K M := by unfold M;infer_instance
  rw [size,sheet,he,tensor_rank M hy,col_ker θ,Nat.cast_mul]
theorem marginal_eq [Infinite K] (hm : Ratios θ) (hu : Valid U) [Module.Finite K A]
    (ha : High (fun d => steps l (size (pull θ L U) A) d = a))
    (hb : High (fun d => steps l (fun d => col (RingHom.ker θ) (piece U d)) d = b)) :
    a = (finrank E («over» E A):ℤ) * b := by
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
  exact le_antisymm (marginal_compare hm hu hs.ge ha hh) (marginal_compare hm hu hs.le hh ha)
end Atlas71.Multi
end
end

/- AtlasHorizontal71 -/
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
def carry (π : R →ₐ[K] S) (A : Submodule K R) := A.map π.toLinearMap
theorem carry_good (π : R →ₐ[K] S) (h : Good A) : Good (carry π A) := by
  have := h.2
  exact ⟨⟨1,h.1,map_one π⟩,by unfold carry;infer_instance⟩
theorem expand_valid (π : R →ₐ[K] S) (h : Valid U) :
    Valid (extend (carry π ∘ U) (standard σ K)) := by
  have h₀ : ∀ i, Good (extend (carry π ∘ U) (standard σ K) i) := by
    rintro (_|i)
    · exact standard_good _ _
    · exact carry_good π (h.1 i)
  exact ⟨h₀,(standard_ample σ K).inc (product_le (fun i => (h₀ i).1) none)⟩
theorem carried_size (h : δ.comp π = castTo θ L) (hu : Valid U)
    (B : Submodule K S) [Module.Finite K B] :
    (fun d => col (RingHom.ker δ) (sheet (carry π ∘ U) B d)) =
      size (pull θ L U) (B.map δ.toLinearMap) := by
  funext d
  have : ∀ i, Module.Finite K ((carry π ∘ U) i) := fun i => (carry_good π (hu.1 i)).2
  rw [col_ker δ,size,sheet,sheet,Submodule.map_mul,map_piece]
  have he : (fun i => ((carry π ∘ U) i).map δ.toLinearMap) = pull θ L U := by
    funext i;rw [Function.comp_apply,carry,← Submodule.map_comp,pull,← h];rfl
  rw [he]
variable [Infinite K]
theorem high_count (h : δ.comp π = castTo θ L) (hu : Valid U)
    (t : List κ) (hd : dim (RingHom.ker δ) ≤ t.length) :
    ∃ k : ℕ, ∀ m ≥ k, High (fun d => steps t
      (size (pull θ L U) ((standard σ K ^ m : Submodule K S).map δ.toLinearMap)) d =
        symbol (RingHom.ker δ) (t.map (carry π ∘ U))) := by
  have hv : ∀ D ∈ t.map (carry π ∘ U), ∃ i, extend (carry π ∘ U) (standard σ K) i = D := by
    intro D hD; obtain ⟨i,_,rfl⟩ := List.mem_map.mp hD;exact ⟨some i,rfl⟩
  obtain ⟨k,hk⟩ := High.uniform (symbol_fixed (expand_valid π hu) hv
    (I:=RingHom.ker δ) (by simpa using hd))
  refine ⟨k,fun m hm => ?_⟩
  have := ((standard_good σ K).pow m).2
  rw [← carried_size h hu,moves_steps]
  refine ⟨fun _ => k,fun d hd' => ?_⟩
  let e : G (Option κ) := fun o => o.elim m d
  have hh := hk e (by rintro (_|i);exact hm;exact hd' i)
  rw [piece_extend] at hh
  exact hh
def extensionSize (E : Type) [Field E] [Algebra E L] (δ : S →ₐ[K] L) (m : ℕ) :=
  finrank E («over» E ((standard σ K ^ m : Submodule K S).map δ.toLinearMap))
theorem extension_pos (E : Type) [Field E] [Algebra K E] [Algebra E L]
    [IsScalarTower K E L] (δ : S →ₐ[K] L) (m : ℕ) :
    0 < extensionSize E δ m := by
  have := ((standard_good σ K).pow m).2
  have h : (1:L) ∈ «over» E ((standard σ K ^ m : Submodule K S).map δ.toLinearMap) :=
    over_mem E ⟨1,((standard_good σ K).pow m).1,map_one δ⟩
  have hh : Nontrivial («over» E ((standard σ K ^ m : Submodule K S).map δ.toLinearMap)) :=
    ⟨⟨⟨1,h⟩,0,fun he => one_ne_zero (congrArg Subtype.val he)⟩⟩
  exact Module.finrank_pos
theorem horizontal (hm : Ratios θ) (h : δ.comp π = castTo θ L)
    (hl : ProperList l) (hd : dim (RingHom.ker δ) ≤ l.length)
    (hq : dim (RingHom.ker θ) ≤ l.length) :
    ∃ k : ℕ, ∀ m ≥ k, mixed (RingHom.ker δ) (l.map (carry π)) =
      (extensionSize E δ m : ℚ) * mixed (RingHom.ker θ) l := by
  let U := canon l
  have hu := canon_valid hl
  obtain ⟨t,ht⟩ := list_at (W:=U) (t:=l) (fun _ h => canon_mem h)
  have hd' : dim (RingHom.ker δ) ≤ t.length := hd.trans_eq ((congrArg List.length ht.symm).trans (List.length_map U))
  obtain ⟨k,hk⟩ := high_count h hu t hd'
  have hb : High (fun d => steps t (fun d => col (RingHom.ker θ) (piece U d)) d =
      symbol (RingHom.ker θ) l) := by
    rw [moves_piece,ht]
    exact symbol_fixed hu (fun _ h => canon_mem h) hq
  refine ⟨k,fun m hm' => ?_⟩
  have := ((standard_good σ K).pow m).2
  have hh := marginal_eq hm hu (hk m hm') hb
  rw [← List.map_map,ht] at hh
  unfold mixed extensionSize
  rw [hh,Int.cast_mul,Int.cast_natCast]
theorem plane_projection (hm : Ratios θ) (h : δ.comp π = castTo θ L)
    (hd : dim (RingHom.ker δ) = dim (RingHom.ker θ)) :
    ∃ d : ℕ, 0 < d ∧ ∀ l : List (Submodule K R), ProperList l →
      dim (RingHom.ker θ) ≤ l.length →
      mixed (RingHom.ker δ) (l.map (carry π)) = (d:ℚ)*mixed (RingHom.ker θ) l := by
  let I := RingHom.ker θ
  let p := List.replicate (dim I) (standard ι K)
  have hp : ProperList p := ProperList.replicate (standard_good _ _) _
  have hq : dim (RingHom.ker θ) ≤ p.length := (List.length_replicate ..).ge
  have hpos : 0 < mixed I p := deg_positive (RingHom.ker_isPrime θ).ne_top
    (standard_good _ _) (standard_ample _ _)
  obtain ⟨r,hr⟩ := horizontal hm h hp (hd.le.trans hq) hq
  refine ⟨extensionSize E δ r,extension_pos _ _ _,?_⟩
  intro l hl hd'
  obtain ⟨s,hs⟩ := horizontal hm h hl (hd.le.trans hd') hd'
  have he := (hr (r+s) (by omega)).symm.trans (hr r le_rfl)
  rw [hs (r+s) (by omega),mul_right_cancel₀ hpos.ne' he]
end Atlas71.Multi
end
end

/- AtlasCarried71 -/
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
open scoped nonZeroDivisors
theorem geom_ratios (I : Ideal R) [I.IsPrime] : Ratios (geomPoint I) := by
  intro x
  obtain ⟨u,v,hv,hu⟩ := IsFractionRing.div_surjective (R ⧸ I) x
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective u
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective v
  exact ⟨a,b,(map_ne_zero_iff (algebraMap (R ⧸ I) (FractionRing (R ⧸ I)))
    (IsFractionRing.injective _ _)).mpr
    (mem_nonZeroDivisors_iff_ne_zero.mp hv),hu⟩
theorem projection_degree [Infinite K] (hj : J.IsPrime)
    (π : R →ₐ[K] S) (hd : dim J = dim (J.comap π)) :
    ∃ d : ℕ, 0 < d ∧ ∀ l : List (Submodule K R), ProperList l →
      dim (J.comap π) ≤ l.length →
      mixed J (l.map (carry π)) = (d:ℚ)*mixed (J.comap π) l := by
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
  have hh := plane_projection (geom_ratios I) h (by rw [ker_geomPoint,ker_geomPoint];exact hd)
  rw [ker_geomPoint,ker_geomPoint] at hh
  exact hh
end Atlas71.Multi
end
end

/- AtlasTrap71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset Module MvPolynomial Koala73.Geometry
open scoped Classical Pointwise
variable {K : Type} [Field K]
local notation "P4" => MvPolynomial (Fin 4) K
local notation "D4" => G (Fin 4)
variable {d e : G (Fin 4)} {a : Fin 4 →₀ ℕ} {f g : MvPolynomial (Fin 4) K}
def trapezoid (d : D4) := {x : Fin 4 →₀ ℕ |
    x 0 + x 1 ≤ d 0 + d 1 ∧ x 1 ≤ d 1 ∧ x 2 ≤ d 2 ∧ x 3 ≤ d 3}
def trap (K : Type) [Field K] (d : D4) := restrictSupport K (trapezoid d)
def trapIndex (d : D4) :=
  Σ j : Fin (d 1 + 1), Fin (d 0 + d 1 - j.val + 1) × Fin (d 2 + 1) × Fin (d 3 + 1)
instance trap_finite (d : D4) : Fintype (trapIndex d) := by unfold trapIndex;infer_instance
def trapEquiv (d : D4) : trapezoid d ≃ trapIndex d where
  toFun := fun ⟨x,hx⟩ => ⟨⟨x 1,Nat.lt_succ_iff.mpr hx.2.1⟩,
    ⟨x 0, Nat.lt_succ_iff.mpr (Nat.le_sub_of_add_le hx.1)⟩,
    ⟨x 2,Nat.lt_succ_iff.mpr hx.2.2.1⟩,⟨x 3,Nat.lt_succ_iff.mpr hx.2.2.2⟩⟩
  invFun := fun ⟨⟨j,hj⟩,⟨i,hi⟩,⟨a,ha⟩,⟨b,hb⟩⟩ =>
    ⟨Finsupp.equivFunOnFinite.symm ![i,j,a,b],by
      change i+j ≤ d 0 + d 1 ∧ j ≤ d 1 ∧ a ≤ d 2 ∧ b ≤ d 3
      change i < d 0 + d 1 - j + 1 at hi
      omega⟩
  left_inv := fun x => Subtype.ext (by ext i;fin_cases i <;> rfl)
  right_inv := by rintro ⟨⟨j,hj⟩,⟨i,hi⟩,⟨a,ha⟩,⟨b,hb⟩⟩;rfl
theorem trap_good (K : Type) [Field K] (d : D4) : Good (trap K d) := by
  let := Fintype.ofEquiv _ (trapEquiv d).symm
  exact ⟨by simp [trap,mem_restrictSupport_iff,trapezoid],
    Module.Finite.of_basis (basisRestrictSupport K _)⟩
theorem trap_sum (u v : ℕ) :
    2*(∑ i ∈ range (v+1), (u+v-i+1)) = (v+1)*(2*u+v+2) := by
  have ht : (∑ i ∈ range (v+1), (u+v-i+1)) + ∑ i ∈ range (v+1), i = (v+1)*(u+v+1) := by
    rw [← sum_add_distrib]
    exact (sum_congr rfl (g:=fun _ => u+v+1)
      (fun i hi => by have := mem_range.mp hi; omega)).trans (by simp)
  have hx := Finset.sum_range_id_mul_two (v+1)
  rw [Nat.add_sub_cancel] at hx
  nlinarith
theorem trap_rank (K : Type) [Field K] (d : D4) :
    2*finrank K (trap K d) = (d 1+1)*(2*d 0+d 1+2)*(d 2+1)*(d 3+1) := by
  let := Fintype.ofEquiv _ (trapEquiv d).symm
  rw [trap,finrank_eq_card_basis (basisRestrictSupport K _),Fintype.card_congr (trapEquiv d)]
  change 2 * Fintype.card (Σ j : Fin (d 1+1), Fin (d 0+d 1-j.val+1) × Fin (d 2+1) ×
    Fin (d 3+1)) = _
  rw [Fintype.card_sigma]
  simp only [Fintype.card_prod,Fintype.card_fin]
  rw [← sum_mul,← Finset.sum_range (fun i => d 0 + d 1 - i + 1),← mul_assoc,trap_sum]
  ring
theorem trap_add (K : Type) [Field K] (d e : D4) :
    trap K (d+e) = trap K d * trap K e := by
  have he : trapezoid (d+e) = trapezoid d + trapezoid e := by
    ext x
    simp only [trapezoid,Set.mem_ofPred_eq,Pi.add_apply,Set.mem_add]
    constructor
    · intro hx
      let j := min (x 1) (d 1)
      let i := min (x 0) (d 0+d 1-j)
      let y : Fin 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm
        ![i,j,min (x 2) (d 2),min (x 3) (d 3)]
      have hy : y ≤ x := by
        intro t;fin_cases t <;> exact min_le_left _ _
      refine ⟨y,?_,x-y,?_,add_tsub_cancel_of_le hy⟩
      · change i+j ≤ d 0+d 1 ∧ j ≤ d 1 ∧ min (x 2) (d 2) ≤ d 2 ∧ min (x 3) (d 3) ≤ d 3
        unfold i j;omega
      · change x 0-i+(x 1-j) ≤ e 0+e 1 ∧ x 1-j ≤ e 1 ∧ x 2-min (x 2) (d 2) ≤ e 2 ∧
          x 3-min (x 3) (d 3) ≤ e 3
        unfold i j;omega
    · rintro ⟨u,hu,v,hv,rfl⟩
      simp only [Finsupp.add_apply];omega
  rw [trap,he,restrictSupport_add];rfl
theorem trap_zero (K : Type) [Field K] : trap K (0 : D4) = 1 := by
  have he : trapezoid (0 : D4) = 0 := by
    ext x
    constructor
    · intro h
      change x 0 + x 1 ≤ 0 + 0 ∧ x 1 ≤ 0 ∧ x 2 ≤ 0 ∧ x 3 ≤ 0 at h
      change x = 0
      ext i;rw [Finsupp.zero_apply];fin_cases i
      · change x 0 = 0;omega
      · change x 1 = 0;omega
      · change x 2 = 0;omega
      · change x 3 = 0;omega
    · rintro rfl; exact ⟨le_rfl,le_rfl,le_rfl,le_rfl⟩
  rw [trap,he]
  simp
def trapDirs (K : Type) [Field K] (i : Fin 4) := trap K (unitAt i)
theorem trap_piece (K : Type) [Field K] (d : D4) :
    piece (trapDirs K) d = trap K d := by
  have hh (s : Finset (Fin 4)) :
      piece (trapDirs K) (∑ i ∈ s, d i • unitAt i) = trap K (∑ i ∈ s, d i • unitAt i) := by
    induction s using Finset.induction_on with
    | empty => rw [sum_empty,piece_zero,trap_zero]
    | @insert i s hi ih =>
      rw [sum_insert hi,piece_add,trap_add,ih]
      congr 1
      generalize d i = a
      induction a with
      | zero => rw [zero_smul,piece_zero,trap_zero]
      | succ a ih => rw [succ_nsmul,piece_add,trap_add,ih,piece_unit];rfl
  simpa only [unit_sum] using hh univ
theorem trap_valid (K : Type) [Field K] : Valid (trapDirs K) := by
  have hh : ∀ i, Good (trapDirs K i) := fun _ => trap_good _ _
  refine ⟨hh,ample_coords (product_unit fun i => (hh i).1) ?_⟩
  intro i
  rw [product,trap_piece,MvPolynomial.X]
  apply (monomial_mem_restrictSupport K).mpr
  left
  fin_cases i <;> simp [trapezoid]
end Atlas71.Multi
end
end

/- AtlasTrapRank71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset Module MvPolynomial Koala73.Geometry
open scoped Classical Pointwise
variable {K : Type} [Field K]
local notation "P4" => MvPolynomial (Fin 4) K
local notation "D4" => G (Fin 4)
variable {d e : G (Fin 4)} {a : Fin 4 →₀ ℕ} {f g : MvPolynomial (Fin 4) K}
def trapWeight (i : Fin 4) (a : Fin 4 →₀ ℕ) := if i = 0 then a 0 + a 1 else a i
def tops (f : P4) (i : Fin 4) := wt (trapWeight i) f
theorem trapWeight_add (i : Fin 4) (a b : Fin 4 →₀ ℕ) :
    trapWeight i (a+b) = trapWeight i a + trapWeight i b := by
  unfold trapWeight;split <;> simp only [Finsupp.add_apply] <;> omega
theorem tops_mul (hf : f ≠ 0) (hg : g ≠ 0) (i : Fin 4) :
    tops (f*g) i = tops f i + tops g i := sup_weight_mul_field _ (trapWeight_add i) hf hg
theorem trap_mem : f ∈ trap K d ↔ tops f 0 ≤ d 0 + d 1 ∧ tops f 1 ≤ d 1 ∧
    tops f 2 ≤ d 2 ∧ tops f 3 ≤ d 3 := by
  rw [trap,mem_restrictSupport_iff]
  have h (a : Fin 4 →₀ ℕ) : a ∈ trapezoid d ↔ trapWeight 0 a ≤ d 0+d 1 ∧
      trapWeight 1 a ≤ d 1 ∧ trapWeight 2 a ≤ d 2 ∧ trapWeight 3 a ≤ d 3 := by
    simp [trapWeight,trapezoid]
  constructor
  · intro hx
    exact ⟨Finset.sup_le fun a ha => ((h a).mp (hx ha)).1,
      Finset.sup_le fun a ha => ((h a).mp (hx ha)).2.1,
      Finset.sup_le fun a ha => ((h a).mp (hx ha)).2.2.1,
      Finset.sup_le fun a ha => ((h a).mp (hx ha)).2.2.2⟩
  · rintro ⟨h₁,h₂,h₃,h₄⟩ a ha
    exact (h a).mpr ⟨(le_sup (f:=trapWeight 0) ha).trans h₁,
      (le_sup (f:=trapWeight 1) ha).trans h₂,
      (le_sup (f:=trapWeight 2) ha).trans h₃,(le_sup (f:=trapWeight 3) ha).trans h₄⟩
def lowerTrap (f : P4) (d : D4) : D4 :=
  ![d 0 - tops f 0 + tops f 1,d 1 - tops f 1,d 2 - tops f 2,d 3 - tops f 3]
theorem trap_trim (hf : f ≠ 0) (hd : tops f ≤ d) :
    f*g ∈ trap K d ↔ g ∈ trap K (lowerTrap f d) := by
  by_cases hg : g = 0
  · simp [hg]
  have h₀ : tops f 0 ≤ d 0 := hd 0
  have h₁ : tops f 1 ≤ d 1 := hd 1
  have h₂ : tops f 2 ≤ d 2 := hd 2
  have h₃ : tops f 3 ≤ d 3 := hd 3
  rw [trap_mem,trap_mem]
  simp only [tops_mul hf hg,show lowerTrap f d 0 = d 0 - tops f 0 + tops f 1 from rfl,
    show lowerTrap f d 1 = d 1 - tops f 1 from rfl,
    show lowerTrap f d 2 = d 2 - tops f 2 from rfl,
    show lowerTrap f d 3 = d 3 - tops f 3 from rfl]
  omega
theorem trap_col (hf : f ≠ 0) (hd : tops f ≤ d) :
    col (Ideal.span {f}) (trap K d) = (finrank K (trap K d):ℤ) -
      finrank K (trap K (lowerTrap f d)) := by
  have := (trap_good K d).2
  have := (trap_good K (lowerTrap f d)).2
  have hh := col_diff (A:=trap K (lowerTrap f d)) (B:=trap K d) (NZ.bot hf)
    (fun _ => (trap_trim hf hd).mpr) (by
      simp only [Submodule.restrictScalars_bot,bot_sup_eq]
      exact fun _ => (trap_trim hf hd).mp)
  rwa [bot_sup_eq,col_bot,col_bot] at hh
def trapSize (d : D4) : ℤ :=
  ((d 1:ℤ)+1)*(2*(d 0:ℤ)+d 1+2)*(d 2+1)*(d 3+1)
def trapCost (e d : D4) : ℤ :=
  trapSize d - ((d 1:ℤ)-e 1+1)*(2*((d 0:ℤ)-e 0+e 1)+(d 1-e 1:ℤ)+2)*
    ((d 2:ℤ)-e 2+1)*((d 3:ℤ)-e 3+1)
theorem trap_eval (K : Type) [Field K] (d : D4) :
    2*(finrank K (trap K d):ℤ) = trapSize d := by
  unfold trapSize
  exact_mod_cast trap_rank K d
theorem trap_cost (hf : f ≠ 0) (hd : tops f ≤ d) :
    2 * col (Ideal.span {f}) (piece (trapDirs K) d) = trapCost (tops f) d := by
  rw [trap_piece,trap_col hf hd,mul_sub,trap_eval,trap_eval,trapCost]
  congr 1
  unfold trapSize
  rw [show lowerTrap f d 0 = d 0 - tops f 0 + tops f 1 from rfl,
    show lowerTrap f d 1 = d 1 - tops f 1 from rfl,
    show lowerTrap f d 2 = d 2 - tops f 2 from rfl,
    show lowerTrap f d 3 = d 3 - tops f 3 from rfl,
    Nat.cast_add,Nat.cast_sub (hd 0),Nat.cast_sub (hd 1),
    Nat.cast_sub (hd 2),Nat.cast_sub (hd 3)]
end Atlas71.Multi
end
end

/- AtlasTrapSteps71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset Module MvPolynomial Koala73.Geometry
open scoped Classical Pointwise
variable {K : Type} [Field K]
local notation "P4" => MvPolynomial (Fin 4) K
local notation "D4" => G (Fin 4)
variable {d e : G (Fin 4)} {a : Fin 4 →₀ ℕ} {f g : MvPolynomial (Fin 4) K}
theorem trap_symbol [Infinite K] (l : List (Fin 4)) (hf : f ≠ 0) (hl : l.length = 3)
    (k : ℕ) (h : ∀ d, steps l (trapCost (tops f)) d = 2*k) :
    mixed (Ideal.span {f}) (l.map (trapDirs K)) = k := by
  have hh : dim (Ideal.span {f}) ≤ 3 := by
    have ht := (NZ.bot hf).cut_dim (n:=3) (by rw [dim_zero_ideal,Fintype.card_fin])
    rwa [bot_sup_eq] at ht
  unfold mixed
  suffices symbol (Ideal.span {f}) (l.map (trapDirs K)) = k by rw [this,Int.cast_natCast]
  refine symbol_value (trap_valid K) (fun D hD => ?_) (by simpa [hl] using hh) ?_
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hD;exact ⟨i,rfl⟩
  refine ⟨tops f, fun d hd => ?_⟩
  have he := steps_eq (f:=fun x => (2:ℤ)*col (Ideal.span {f}) (piece (trapDirs K) x))
    (g:=trapCost (tops f)) l (fun _ hx => trap_cost hf hx) d hd
  rw [steps_scale,moves_piece,h] at he
  exact mul_left_cancel₀ (by norm_num : (2:ℤ) ≠ 0) he
theorem trap_step1 (e d : D4) : steps [0,2,3] (trapCost e) d = 2*e 1 := by
  simp [steps,step,trapCost,trapSize,unitAt]
  ring
theorem trap_step0 (e d : D4) : steps [1,2,3] (trapCost e) d = 2*e 0 := by
  simp [steps,step,trapCost,trapSize,unitAt]
  ring
theorem trap_step3 (e d : D4) : steps [1,1,2] (trapCost e) d = 2*e 3 := by
  simp [steps,step,trapCost,trapSize,unitAt]
  ring
theorem trap_step2 (e d : D4) : steps [1,1,3] (trapCost e) d = 2*e 2 := by
  simp [steps,step,trapCost,trapSize,unitAt]
  ring
end Atlas71.Multi
end
end

/- AtlasGeomBase71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Module MvPolynomial Finset Koala73.Geometry
open scoped Classical
variable {σ τ K L ι : Type} [Field K] [Field L] [Algebra K L]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial σ L
variable {I : Ideal (MvPolynomial σ K)} {b : Basis ι K L}
variable {x : σ → K} {s : Finset ι} {a : ι → MvPolynomial σ K}
theorem expand (b : Basis ι K L) (f : B) :
    ∃ s : Finset ι, ∃ a : ι → A, f = ∑ i ∈ s, C (b i) * original L (a i) := by
  let s := f.support.biUnion fun d => (b.repr (f.coeff d)).support
  let a := fun i => ∑ d ∈ f.support, monomial d ((b.repr (f.coeff d)) i)
  refine ⟨s,a,?_⟩
  simp only [a,map_sum,Finset.mul_sum]
  rw [sum_comm]
  conv => lhs;rw [as_sum f]
  refine sum_congr rfl fun d hd => ?_
  have he : (∑ i ∈ s, (b.repr (f.coeff d)) i • b i) = f.coeff d := by
    refine (Finset.sum_subset (show (b.repr (f.coeff d)).support ⊆ s from
      fun _ hi => mem_biUnion.mpr ⟨d,hd,hi⟩) ?_).symm.trans (b.linearCombination_repr _)
    intro i _ hi
    rw [Finsupp.notMem_support_iff.mp hi,zero_smul]
  conv => lhs;rw [← he,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [original,map_monomial,C_mul_monomial,Algebra.smul_def,mul_comm]
def ascend (L : Type) [Field L] [Algebra K L] (x : σ → K) :=
  fun i => algebraMap K L (x i)
theorem ascend_eval (L : Type) [Field L] [Algebra K L] (x : σ → K) (g : A) :
    aeval (ascend L x) (original L g) = algebraMap K L (aeval x g) := by
  induction g using MvPolynomial.induction_on with
  | C c => simp [original]
  | add f g hf hg => simp only [map_add,hf,hg]
  | mul_X f i hf => rw [map_mul,map_mul,hf,map_mul,map_mul]; simp [original,ascend]
theorem expand_point :
    aeval (ascend L x) (∑ i ∈ s, C (b i) * original L (a i)) = 0 ↔
      ∀ i ∈ s, aeval x (a i) = 0 := by
  have he : aeval (ascend L x) (∑ i ∈ s, C (b i) * original L (a i)) =
      ∑ i ∈ s, aeval x (a i) • b i := by
    rw [map_sum]
    apply sum_congr rfl
    intro i hi
    rw [map_mul,ascend_eval,aeval_C,Algebra.smul_def,mul_comm]
    rfl
  rw [he]
  exact ⟨fun h => linearIndependent_iff'.mp b.linearIndependent s (fun i => aeval x (a i)) h,
    fun h => sum_eq_zero fun i hi => by rw [h i hi,zero_smul]⟩
def overIdeal (L : Type) [Field L] [Algebra K L] (I : Ideal A) : Ideal (MvPolynomial σ L) :=
  Ideal.map (original L) I
theorem over_zero (h : (∑ i ∈ s, C (b i) * original L (a i)) ∈ overIdeal L I)
    (hx : x ∈ zeroLocus K I) : ∀ i ∈ s, aeval x (a i) = 0 := by
  have he : overIdeal L I ≤ RingHom.ker (aeval (ascend L x) : B →ₐ[L] L) := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro g hg
    rw [Ideal.mem_comap,RingHom.mem_ker,ascend_eval,hx g hg,map_zero]
  exact expand_point.mp (he h)
variable [Finite σ] [IsAlgClosed K]
theorem in_over (hp : I.IsPrime) :
    (∑ i ∈ s, C (b i) * original L (a i)) ∈ overIdeal L I ↔ ∀ i ∈ s, a i ∈ I := by
  constructor
  · intro h i hi
    rw [← IsPrime.vanishingIdeal_zeroLocus (K:=K) I]
    exact fun x hx => over_zero h hx i hi
  intro h
  exact Ideal.sum_mem _ fun i hi => Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (h i hi))
theorem over_prime (L : Type) [Field L] [Algebra K L] (hp : I.IsPrime) :
    (overIdeal L I).IsPrime := by
  let b := Module.Free.chooseBasis K L
  have hv : ∀ x ∈ zeroLocus K I, overIdeal L I ≤ RingHom.ker
      (aeval (ascend L x) : MvPolynomial σ L →ₐ[L] L) := by
    intro x hx
    apply Ideal.map_le_iff_le_comap.mpr
    intro g hg
    rw [Ideal.mem_comap,RingHom.mem_ker,ascend_eval,hx g hg,map_zero]
  refine ⟨?_,?_⟩
  · intro he
    apply hp.ne_top
    rw [← IsPrime.vanishingIdeal_zeroLocus (K:=K) I]
    apply (Ideal.eq_top_iff_one _).mpr
    intro x hx
    have h₁ := hv x hx (show (1 : MvPolynomial σ L) ∈ overIdeal L I by rw [he];exact Submodule.mem_top)
    rw [RingHom.mem_ker,map_one] at h₁
    exact (one_ne_zero h₁).elim
  intro f g h
  obtain ⟨s,a,rfl⟩ := expand b f
  obtain ⟨t,c,rfl⟩ := expand b g
  rw [in_over hp,in_over hp]
  by_contra! he
  obtain ⟨⟨i,hi,ha⟩,⟨j,hj,hc⟩⟩ := he
  have ht : a i * c j ∈ I := by
    rw [← IsPrime.vanishingIdeal_zeroLocus (K:=K) I]
    intro x hx
    have hh := hv x hx h
    rw [RingHom.mem_ker,map_mul,mul_eq_zero,expand_point,expand_point] at hh
    rw [map_mul,mul_eq_zero]
    exact hh.imp (fun t => t i hi) (fun t => t j hj)
  exact (hp.mem_or_mem ht).elim ha hc
end Atlas71.Multi
end
end
end Twice
