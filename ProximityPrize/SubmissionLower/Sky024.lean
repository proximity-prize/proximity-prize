import ProximityPrize.SubmissionLower.Sky021
import ProximityPrize.SubmissionLower.Sky017
set_option Elab.async false
set_option linter.all false

section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option autoImplicit false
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
end

section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasReverse71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
noncomputable section
namespace Atlas71.Multi
open Module Finset MvPolynomial Koala73.Geometry Filter
open scoped Classical
variable {σ k : Type} [Field k] [Finite σ]
local notation "R" => MvPolynomial σ k
local notation "M" => idealOfVars σ k
variable {I J : Ideal (MvPolynomial σ k)} {f : MvPolynomial σ k} {m n : ℕ}
theorem reverse_step (hf : NZ I f) (h : I ⊔ Ideal.span {f} ≤ J) :
    ∃ c : ℕ, ∀ m ≥ c, localSize J 0 m + localSize I 0 (m-c) ≤ localSize I 0 m := by
  obtain ⟨c,hc⟩ := hf.artin M
  refine ⟨c,fun m hm => ?_⟩
  let U := I ⊔ thick 0 (m+1)
  let V := J ⊔ thick 0 (m+1)
  let W := I ⊔ thick 0 (m-c+1)
  have huv : U ≤ V := sup_le_sup_right (le_sup_left.trans h) _
  let F := (Ideal.Quotient.factorₐ k huv).toLinearMap
  have hs : Function.Surjective F := Ideal.Quotient.factor_surjective huv
  let L := (Ideal.Quotient.mkₐ k U).toLinearMap.comp (LinearMap.mulLeft k f)
  have hi : LinearMap.range L ≤ LinearMap.ker F := by
    rintro _ ⟨x,rfl⟩
    rw [LinearMap.mem_ker]
    change Ideal.Quotient.mk V (f*x) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_sup_left (J.mul_mem_right _ (h (Ideal.mem_sup_right
        (Ideal.mem_span_singleton_self _)))))
  have hk : LinearMap.ker L ≤ W.restrictScalars k := by
    intro x hx
    change Ideal.Quotient.mk U (f*x) = 0 at hx
    unfold U at hx
    rw [Ideal.Quotient.eq_zero_iff_mem,thick_at_zero] at hx
    change x ∈ I ⊔ thick 0 (m-c+1)
    rw [thick_at_zero,show m-c+1 = m+1-c by omega]
    exact hc _ (by omega) x hx
  let G := (Ideal.Quotient.mkₐ k W).toLinearMap
  have hG : Function.Surjective G := Ideal.Quotient.mk_surjective
  have hg : LinearMap.ker L ≤ LinearMap.ker G := by
    intro x hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hk hx)
  have ht : finrank k (R ⧸ W) ≤ finrank k (LinearMap.range L) := by
    rw [← L.quotKerEquivRange.finrank_eq]
    let B := (LinearMap.ker L).liftQ G hg
    have hb : Function.Surjective B := by
      intro x
      obtain ⟨a,rfl⟩ := hG x
      exact ⟨Submodule.Quotient.mk a,rfl⟩
    letI : Module.Finite k (R ⧸ LinearMap.ker L) := Module.Finite.equiv L.quotKerEquivRange.symm
    exact LinearMap.finrank_le_finrank_of_surjective (f:=B) hb
  have he := F.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top] at he
  exact (Nat.add_le_add_left (ht.trans (Submodule.finrank_mono hi)) _).trans_eq he
theorem local_nz (h : I ≤ thick 0 1) : tangent I ≠ ⊤ := by
  intro he
  have h₀ : (1:R) ∈ tangent I := by rw [he];exact Submodule.mem_top
  have h₁ : homogeneousComponent 0 (1:R) ∈ I ⊔ M ^ (0+1) := h₀ _
  rw [← thick_at_zero,sup_eq_right.mpr h,thick_one] at h₁
  simpa using h₁
theorem dim_reverse (hf : NZ I f) (h : I ⊔ Ideal.span {f} ≤ J) (hm : J ≤ thick 0 1) :
    dim (tangent J) < dim (tangent I) := by
  obtain ⟨c,hc⟩ := reverse_step hf h
  let P := affineHilbertPolynomial (tangent I)
  let Q := affineHilbertPolynomial (tangent J)
  have he : ∀ᶠ n : ℕ in atTop, Q.eval (n:ℚ) ≤
      (Polynomial.backwardDifference (c:ℚ) P).eval (n:ℚ) := by
    obtain ⟨d,hd⟩ := eventually_atTop.mp (germ_eventual I)
    filter_upwards [germ_eventual J,eventually_ge_atTop (d+c)] with n hn hh
    unfold P Q
    rw [hn,Polynomial.eval_backwardDifference,← Nat.cast_sub (by omega : c ≤ n),
      hd _ (by omega),hd _ (by omega),le_sub_iff_add_le]
    exact_mod_cast hc n (by omega)
  have ht := Polynomial.natDegree_le_of_eventually_eval_natCast_le
    (eventually_eval_affineHilbertPolynomial_nonneg (tangent J)) he
  have hd : Q ≠ 0 := fun hh => by
    have hpos := leadingCoeff_affineHilbertPolynomial_pos (local_nz hm)
    change 0 < Q.leadingCoeff at hpos
    simp [hh] at hpos
  have hbd : Polynomial.backwardDifference (c:ℚ) P ≠ 0 := by
    intro h₀
    have hu := Polynomial.coeff_le_of_natDegree_le_of_eventually_eval_natCast_le
      (le_refl Q.natDegree) (by rw [h₀];simp) he
    rw [h₀,Polynomial.coeff_zero] at hu
    exact (leadingCoeff_affineHilbertPolynomial_pos (local_nz hm)).not_ge hu
  have hp : 0 < P.natDegree := by
    by_contra! hh
    have he' := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hh)
    rw [he',Polynomial.backwardDifference_C] at hbd
    contradiction
  exact lt_of_le_of_lt ht.1 ((Polynomial.natDegree_backwardDifference_le _ _).trans_lt
    (Nat.sub_lt hp (by decide)))
theorem point_ideal (σ k : Type) [Field k] :
    thick (0 : σ → k) 1 = RingHom.ker ((aeval (0 : σ → k) : MvPolynomial σ k →ₐ[k] k)) := by
  ext f;rw [thick_one,RingHom.mem_ker]
open Algebra in
theorem point_dimension (σ k : Type) [Field k] [Finite σ] :
    dim (thick (0 : σ → k) 1) = 0 := by
  rw [point_ideal]
  let φ := (aeval (0 : σ → k) : MvPolynomial σ k →ₐ[k] k)
  let J := RingHom.ker φ
  let g := Ideal.Quotient.liftₐ J φ (fun _ h => h)
  have hg : Function.Injective g := by
    apply (injective_iff_map_eq_zero g).mpr
    intro x hx
    obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  have he := trdeg_le_of_injective g hg
  rw [quotient_dimension (RingHom.ker_isPrime φ),show trdeg k k = 0 from trdeg_eq_zero] at he
  exact_mod_cast Nat.eq_zero_of_le_zero (show dim J ≤ 0 by exact_mod_cast he)
theorem tangent_dim_lower (hp : I.IsPrime) (hm : I ≤ thick 0 1) :
    dim I ≤ dim (tangent I) := by
  induction I using WellFounded.induction (wellFounded_gt (α:=Ideal R)) with
  | h I ih =>
    rcases hm.eq_or_lt with he|hl
    · rw [he,point_dimension];exact Nat.zero_le _
    obtain ⟨f,hf,ha⟩ := SetLike.exists_of_lt hl
    have h₁ : I ⊔ Ideal.span {f} ≤ thick 0 1 :=
      sup_le hl.le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hf))
    have ht : (thick (0 : σ → k) 1).IsPrime := by rw [point_ideal];exact RingHom.ker_isPrime _
    obtain ⟨P,hP,hQ⟩ := Ideal.exists_minimalPrimes_le h₁
    have hi : I < P := lt_of_le_not_ge (le_sup_left.trans hP.le)
      (fun h => ha (h (hP.le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))))
    have he : dim P + 1 = dim I := principalCut_natDegree_affineHilbertPolynomial_add_one ha hP
    have hn : NZ I f := fun _ h => (hp.mem_or_mem h).resolve_left ha
    have hh := dim_reverse hn hP.le hQ
    have hz := ih P hi hP.isPrime hQ
    omega
end Atlas71.Multi
end
end

/- AtlasGeoDim71 -/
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
variable [Finite σ] [IsAlgClosed K]
variable {δ : MvPolynomial σ K →ₐ[K] L}
open Algebra
theorem lift_into (L : Type) [Field L] [Algebra K L] (v : τ → A) (g : MvPolynomial τ K) :
    aeval (fun i => original L (v i)) (original L g) = original L (aeval v g) := by
  induction g using MvPolynomial.induction_on with
  | C c => simp [original]
  | add f g hf hg => simp only [map_add,hf,hg]
  | mul_X f i hf => rw [map_mul,map_mul,hf,map_mul,map_mul];simp [original]
theorem over_inject (L : Type) [Field L] [Algebra K L] (hp : I.IsPrime)
    (v : τ → A) (h : Function.Injective ((Ideal.Quotient.mkₐ K I).comp (aeval v))) :
    Function.Injective ((Ideal.Quotient.mkₐ L (overIdeal L I)).comp
      (aeval (fun i => original L (v i)))) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro g hg
  obtain ⟨s,x,rfl⟩ := expand (Module.Free.chooseBasis K L) g
  rw [AlgHom.comp_apply,Ideal.Quotient.mkₐ_eq_mk,Ideal.Quotient.eq_zero_iff_mem] at hg
  simp only [map_sum,map_mul,aeval_C,algebraMap_eq,lift_into] at hg
  have hh := (in_over (a:=fun i => aeval v (x i)) hp).mp hg
  apply sum_eq_zero
  intro i hi
  have he : x i = 0 := (map_eq_zero_iff _ h).mp (Ideal.Quotient.eq_zero_iff_mem.mpr (hh i hi))
  rw [he,map_zero,mul_zero]
theorem over_dim (L : Type) [Field L] [Algebra K L] (hp : I.IsPrime) :
    dim I ≤ dim (overIdeal L I) := by
  obtain ⟨d,g,hg,hfin⟩ := exists_finite_inj_algHom_of_fg K (A ⧸ I)
  have hd : dim I = d := by
    simpa [dim,Nat.card_fin] using
      natDegree_affineHilbertPolynomial_eq_card_of_finite_of_injective g hfin hg
  choose v hv using fun i : Fin d => Ideal.Quotient.mk_surjective (g («X» i))
  have he : (Ideal.Quotient.mkₐ K I).comp (aeval v) = g := by
    ext i;rw [AlgHom.comp_apply,aeval_X];exact hv i
  have ht := trdeg_le_of_injective _ (over_inject L hp v (he.symm ▸ hg))
  rw [quotient_dimension (over_prime L hp)] at ht
  rw [hd]
  simpa [Cardinal.mk_fin] using ht
omit [IsAlgClosed K] in
theorem shift_dim (v : σ → K) (I : Ideal A) :
    dim (I.map (around v)) = dim I := by
  have h₁ : (I.map (around v)).comap (around v) = I :=
    I.comap_map_of_bijective _ ⟨around_injective v,fun f => ⟨_,around_around v f⟩⟩
  have he := natDegree_affineHilbertPolynomial_comap_of_surjective (around v)
    (fun f => ⟨_,around_around v f⟩) (I.map (around v))
  rw [h₁] at he
  exact he.symm
theorem displacement_ideal (I : Ideal A) (δ : A →ₐ[K] L) :
    I.map (displacement δ) = (overIdeal L I).map (around (atImage δ)) := by
  change _ = (I.map (original L)).map (around (atImage δ)).toRingHom
  rw [Ideal.map_map];rfl
theorem displacement_dim (hp : I.IsPrime) (h : I ≤ RingHom.ker δ) :
    dim I ≤ dim (tangent (I.map (displacement δ))) := by
  have hi : Function.Bijective (around (atImage δ)) :=
    ⟨around_injective _,fun f => ⟨_,around_around _ f⟩⟩
  have ht : (I.map (displacement δ)).IsPrime := by
    rw [displacement_ideal]
    letI := over_prime L hp
    exact Ideal.map_isPrime_of_equiv (AlgEquiv.ofBijective _ hi)
  have hh : I.map (displacement δ) ≤ thick 0 1 := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro f hf
    rw [Ideal.mem_comap,thick_at_zero,mem_pow_idealOfVars_iff']
    intro d hd
    have he : d = 0 := (Finsupp.degree_eq_zero_iff d).mp (by omega)
    rw [he,displacement_zero]
    exact h hf
  apply le_trans _ (tangent_dim_lower ht hh)
  rw [displacement_ideal,shift_dim]
  exact over_dim L hp
end Atlas71.Multi
end
end

/- AtlasBranched71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
noncomputable section
namespace Atlas71.Multi
open Module Finset MvPolynomial Koala73.Geometry Filter
open scoped Classical
variable {σ k : Type} [Field k] [Finite σ]
local notation "R" => MvPolynomial σ k
local notation "M" => idealOfVars σ k
variable {I J : Ideal (MvPolynomial σ k)} {f : MvPolynomial σ k} {m n : ℕ}
variable {τ : Type} [Finite τ]
local notation "S" => MvPolynomial τ k
variable {w : σ → ℕ}
open Algebra
theorem ascend_branch (φ : R →ₐ[k] S) (hf : Function.Injective φ)
    (hx : ∀ i, ∃ n : ℕ, 0 < n ∧ ∃ a ∈ thick (0 : σ → k) 1, φ a = MvPolynomial.X i ^ n)
    (hp : I.IsPrime) (hm : I ≤ thick 0 1) :
    ∃ J : Ideal S, J.IsPrime ∧ J.comap φ = I ∧ J ≤ thick 0 1 := by
  letI : Algebra R S := φ.toRingHom.toAlgebra
  have hi : Algebra.IsIntegral R S := by
    constructor
    intro f
    induction f using MvPolynomial.induction_on with
    | C c =>
      have he : algebraMap R S (C c) = C c := φ.commutes c
      rw [← he];exact isIntegral_algebraMap
    | add f g hf hg => exact hf.add hg
    | mul_X f i h =>
      obtain ⟨n,hn,a,_,ha⟩ := hx i
      apply h.mul
      apply IsIntegral.of_pow hn
      rw [← ha];exact isIntegral_algebraMap
  have h0 : (⊥ : Ideal S).under R ≤ I := by
    intro f h
    have he : φ f = 0 := h
    rw [(map_eq_zero_iff φ hf).mp he]
    exact I.zero_mem
  obtain ⟨J,_,hj,hj'⟩ := Ideal.exists_ideal_over_prime_of_isIntegral I (⊥ : Ideal S) h0
  have hO : (thick (0 : σ → k) 1).IsPrime := by
    rw [point_ideal];exact RingHom.ker_isPrime _
  obtain ⟨Q,hQ,hq,hu⟩ := Ideal.exists_ideal_over_prime_of_isIntegral
    (thick (0 : σ → k) 1) J (hj'.le.trans hm)
  have he : thick (0 : τ → k) 1 ≤ Q := by
    rw [thick_at_zero,pow_one,idealOfVars]
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    obtain ⟨n,hn,a,ha,hx⟩ := hx i
    apply hq.mem_of_pow_mem (n:=n)
    rw [← hx]
    exact show a ∈ Q.under R from hu.ge ha
  have hh : (thick (0 : τ → k) 1).IsPrime := by
    rw [point_ideal];exact RingHom.ker_isPrime _
  have ht := prime_eq_of_dim hh hq.ne_top he (by rw [point_dimension];exact Nat.zero_le _)
  exact ⟨J,hj,hj',hQ.trans ht.ge⟩
theorem tangent_mono (h : I ≤ J) : tangent I ≤ tangent J :=
  fun _ hf n => sup_le_sup_right h _ (hf n)
theorem dim_pullback (φ : R →ₐ[k] S) {J : Ideal (MvPolynomial τ k)} (hj : J.IsPrime) :
    dim (J.comap φ) ≤ dim J := by
  have ht := trdeg_le_of_injective (Ideal.quotientMapₐ J φ le_rfl) Ideal.quotientMap_injective
  rw [quotient_dimension (hj.comap φ),quotient_dimension hj] at ht
  exact_mod_cast ht
theorem spread_dimension [Fintype σ] (hw : ∀ i, 0 < w i) (hp : I.IsPrime)
    (hm : I ≤ thick 0 1) :
    dim I ≤ dim (tangent (I.map (spread w k))) := by
  have hi : Function.Injective (spread w k) := by
    intro f g h
    ext d
    rw [← spread_read hw f d,h,spread_read hw]
  have hx : ∀ i, ∃ n : ℕ, 0 < n ∧ ∃ a ∈ thick (0 : σ → k) 1, spread w k a = MvPolynomial.X i ^ n :=
    fun i => ⟨w i,hw i,MvPolynomial.X i,by rw [thick_one,aeval_X];rfl,aeval_X _ _⟩
  obtain ⟨J,hj,he,hq⟩ := ascend_branch _ hi hx hp hm
  have h := dim_pullback (spread w k) hj
  rw [he] at h
  exact h.trans ((tangent_dim_lower hj hq).trans
    (dim_anti (tangent_mono (Ideal.map_le_iff_le_comap.mpr he.ge))))
end Atlas71.Multi
end
end

/- AtlasWeighted71 -/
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
variable [Fintype σ] [IsAlgClosed K]
variable {δ : MvPolynomial σ K →ₐ[K] L}
open Algebra
variable {w : σ → ℕ} {s' : Finset σ}
theorem shift_prime (hp : I.IsPrime) (δ : A →ₐ[K] L) :
    (I.map (displacement δ)).IsPrime := by
  have hi : Function.Bijective (around (atImage δ)) :=
    ⟨around_injective _,fun f => ⟨_,around_around _ f⟩⟩
  rw [displacement_ideal]
  letI := over_prime L hp
  exact Ideal.map_isPrime_of_equiv (AlgEquiv.ofBijective _ hi)
theorem shift_mem (h : I ≤ RingHom.ker δ) :
    I.map (displacement δ) ≤ thick 0 1 := by
  apply Ideal.map_le_iff_le_comap.mpr
  intro f hf
  rw [Ideal.mem_comap,thick_at_zero,mem_pow_idealOfVars_iff']
  intro d hd
  have he : d = 0 := (Finsupp.degree_eq_zero_iff d).mp (by omega)
  rw [he,displacement_zero]
  exact h hf
theorem weighted_image (δ : A →ₐ[K] L) (w : σ → ℕ) (I : Ideal A) :
    I.map (branch δ w) = (I.map (displacement δ)).map (spread w L) := by
  change _ = (I.map (displacement δ)).map (spread w L).toRingHom
  rw [Ideal.map_map];rfl
theorem weighted_dim (hw : ∀ i, 0 < w i) (hp : I.IsPrime) (h : I ≤ RingHom.ker δ) :
    dim I ≤ dim (tangent (I.map (branch δ w))) := by
  rw [weighted_image]
  apply le_trans _ (spread_dimension hw (shift_prime hp δ) (shift_mem h))
  rw [displacement_ideal,shift_dim]
  exact over_dim L hp
theorem Solves.rank (hw : ∀ i, 0 < w i) (h : Solves δ w s') :
    dim (RingHom.ker δ) ≤ s'.card :=
  (weighted_dim hw (RingHom.ker_isPrime δ) le_rfl).trans (local_cmp _ (h.limit hw)).1
theorem Solves.prune (hw : ∀ i, 0 < w i) (h : Solves δ w s') {i : σ}
    {f : MvPolynomial σ K} (hf : f ∈ RingHom.ker δ) (hi : pderiv i f ∉ RingHom.ker δ)
    (ht : ∀ j ∉ s', pderiv j f ∈ RingHom.ker δ) :
    Solves δ w (s'.erase i) := by
  intro Q hq hm hz
  apply h Q hq hm
  intro j hj
  by_cases he : j = i
  · subst j
    refine solve_scale (show δ (pderiv i f) ≠ 0 from hi)
      (sum_component (mem_univ i) (slope_in hw hf hq hm) ?_)
    intro k _ hk
    by_cases hv : k ∈ s'
    · exact Q.mul_mem_left _ (hz k (mem_erase.mpr ⟨hk,hv⟩))
    · have he : δ (pderiv k f) = 0 := ht k hv
      simp [he]
  exact hz _ (mem_erase.mpr ⟨he,hj⟩)
theorem Solves.rigid (hw : ∀ i, 0 < w i) (h : Solves δ w s')
    (hd : s'.card = dim (RingHom.ker δ)) {f : MvPolynomial σ K}
    (hf : f ∈ RingHom.ker δ) (ht : ∀ j ∉ s', pderiv j f ∈ RingHom.ker δ) :
    ∀ i, pderiv i f ∈ RingHom.ker δ := by
  intro i
  by_cases hi : i ∈ s'
  · by_contra hn
    have hu := (h.prune hw hf hn ht).rank hw
    rw [← hd] at hu
    exact (card_lt_card (erase_ssubset hi)).not_ge hu
  exact ht i hi
end Atlas71.Multi
end
end

/- AtlasStable71 -/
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
def Stable (I : Ideal A) (j : σ) (f : A) (n : ℕ) :=
  ∀ a ≤ n, ((pderiv j)^[a]) f ∈ I
omit [Fintype σ] in
theorem Stable.zero (I : Ideal A) (j : σ) (n : ℕ) : Stable I j 0 n := by
  intro a _
  have he : ((pderiv j)^[a]) (0:A) = 0 := by
    induction a with
    | zero => rfl
    | succ a ih => rw [Function.iterate_succ_apply',ih (by omega),map_zero]
  rw [he];exact I.zero_mem
omit [Fintype σ] in
theorem Stable.mem (h : Stable I j f n) : f ∈ I :=
  h 0 (Nat.zero_le _)
omit [Fintype σ] in
theorem Stable.step (h : Stable I j f (n+1)) : Stable I j (pderiv j f) n :=
  fun a ha => (Function.iterate_succ_apply (pderiv j) a f) ▸ h (a+1) (by omega)
omit [Fintype σ] in
theorem Stable.trunc (h : Stable I j f (n+1)) : Stable I j f n :=
  fun a ha => h a (by omega)
omit [Fintype σ] in
theorem Stable.cons (hf : f ∈ I) (h : Stable I j (pderiv j f) n) : Stable I j f (n+1) := by
  intro a ha
  cases a with
  | zero => exact hf
  | succ a => rw [Function.iterate_succ_apply];exact h a (by omega)
theorem rigid_step [IsAlgClosed K] (hp : I.IsPrime)
    (hs : letI := hp; Solves (geomPoint I) N.w u)
    (hd : u.card = dim I) (hw : ∀ k ∉ u, N.w k ≤ c)
    (hf : f ≠ 0) (ht : c*n < van N I f) : Stable I j f n := by
  let := hp
  induction n generalizing f with
  | zero =>
    intro a ha
    rw [show a = 0 by omega]
    exact (van_pos N hp hf).mp (by omega)
  | succ n ih =>
    have hv : Stable I j f n := ih hf (by rw [Nat.mul_succ] at ht;omega)
    have ht' (k : σ) (hk : k ∉ u) : Stable I j (pderiv k f) n := by
      by_cases he : pderiv k f = 0
      · rw [he]; exact Stable.zero _ _ _
      have hl := van_partial N hp hf he
      have hx := hw k hk
      rw [Nat.mul_succ] at ht
      exact ih he (by omega)
    intro a ha
    by_cases hl : a ≤ n
    · exact hv _ hl
    have hx (k : σ) (hk : k ∉ u) : pderiv k ((pderiv j)^[n] f) ∈ RingHom.ker (geomPoint I) := by
      rw [ker_geomPoint,((commute_pderiv k j).iterate_right n) f]
      exact ht' k hk _ le_rfl
    rw [show a = n+1 by omega,Function.iterate_succ_apply',← ker_geomPoint I]
    exact hs.rigid N.bound (by rw [ker_geomPoint];exact hd)
      (by rw [ker_geomPoint];exact hv n le_rfl) hx j
omit [Fintype σ] in
theorem Stable.sub (hf : Stable I j f n) (hg : Stable I j g n) :
    Stable I j (f-g) n := by
  induction n generalizing f g with
  | zero =>
    intro a ha
    rw [show a = 0 by omega]
    exact I.sub_mem hf.mem hg.mem
  | succ n ih =>
    apply Stable.cons (I.sub_mem hf.mem hg.mem)
    rw [map_sub]; exact ih hf.step hg.step
omit [Fintype σ] in
theorem Stable.mul (hf : Stable I j f n) (g : A) : Stable I j (g*f) n := by
  induction n generalizing f g with
  | zero =>
    intro a ha
    rw [show a = 0 by omega]
    exact I.mul_mem_left g hf.mem
  | succ n ih =>
    apply Stable.cons (I.mul_mem_left g hf.mem)
    rw [pderiv_mul]
    have ht : Stable I j (-(pderiv j g * f)) n := by
      simpa using ih hf.trunc (-(pderiv j g))
    have hx := (ih hf.step g).sub ht
    simpa [add_comm,mul_comm] using hx
end Atlas71.Multi
end
end

/- AtlasPolar71 -/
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
variable {N : Net K σ}
variable  {n b r : ℕ}
variable {c p : ℕ} {u : Finset σ}
variable {i j : σ}
theorem smaller_var (hd : degreeOf j f ≤ n + 1) : degreeOf j (pderiv j f) ≤ n := by
  apply degreeOf_le_iff.mpr
  intro a ha
  have hu := degreeOf_le_iff.mp hd _ (support_partial ha)
  rw [Finsupp.add_apply,Finsupp.single_eq_same] at hu
  exact Nat.le_of_succ_le_succ hu
theorem x_partial (j : σ) (f : A) (a : σ →₀ ℕ) :
    («X» j * pderiv j f).coeff a = f.coeff a * (a j : K) := by
  rw [coeff_X_mul']
  split
  next h =>
    have hp := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp h)
    rw [coeff_pderiv,tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hp),← Nat.cast_add_one]
    rw [Finsupp.tsub_apply,Finsupp.single_eq_same,Nat.sub_add_cancel hp]
  next h =>
    rw [not_iff_not.mpr Finsupp.mem_support_iff,not_ne_iff] at h
    simp [h]
theorem trim_var (hd : degreeOf j f ≤ n + 1) :
    degreeOf j (C ((n+1:ℕ):K) * f - «X» j * pderiv j f) ≤ n := by
  apply degreeOf_le_iff.mpr
  intro a ha
  by_contra! h
  rw [mem_support_iff,coeff_sub,coeff_C_mul,x_partial] at ha
  have hx : f.coeff a ≠ 0 := by intro h₁; simp [h₁] at ha
  have he := le_antisymm (degreeOf_le_iff.mp hd a (mem_support_iff.mpr hx)) h
  exact ha (by rw [he,mul_comm,sub_self])
def Polar (I : Ideal A) (j : σ) (z : A) :=
  ∀ f ∈ I, degreeOf j f = 0 → z ∣ f
variable {z : MvPolynomial σ K}
theorem Polar.extract [CharP K p] (hz : Polar I j z) (hd : degreeOf j f ≤ n)
    (hn : n < p) (hs : Stable I j f n) : z ∣ f := by
  induction n generalizing f with
  | zero => exact hz f hs.mem (Nat.eq_zero_of_le_zero hd)
  | succ n ih =>
    have ha := ih (smaller_var hd) (by omega) hs.step
    have hb := ih (trim_var hd) (by omega) ((hs.trunc.mul _).sub (hs.step.mul _))
    have hc : z ∣ C ((n+1:ℕ):K) * f := by
      simpa using dvd_add hb (dvd_mul_of_dvd_right ha («X» j))
    have h₀ : ((n+1:ℕ):K) ≠ 0 := by
      rw [Ne,CharP.cast_eq_zero_iff K p]
      exact fun h => hn.not_ge (Nat.le_of_dvd (Nat.succ_pos _) h)
    have hu := dvd_mul_of_dvd_right hc (C ((n+1:ℕ):K)⁻¹)
    rwa [← mul_assoc,← map_mul,inv_mul_cancel₀ h₀,map_one,one_mul] at hu
theorem var_dvd (j : σ) (h : f ∣ g) (h₀ : g ≠ 0) : degreeOf j f ≤ degreeOf j g := by
  obtain ⟨k,rfl⟩ := h
  rw [degreeOf_mul_eq (left_ne_zero_of_mul h₀) (right_ne_zero_of_mul h₀)]
  exact Nat.le_add_right _ _
theorem deriv_degree (j i : σ) (f : A) : degreeOf j (pderiv i f) ≤ degreeOf j f := by
  apply degreeOf_le_iff.mpr
  intro a ha
  have hh := degreeOf_le_iff.mp (le_refl (degreeOf j f)) _ (support_partial ha)
  exact (Nat.le_add_right _ ((Finsupp.single i (1:ℕ)) j)).trans (by rw [Finsupp.add_apply] at hh;exact hh)
theorem Polar.bound [Fintype σ] [CharP K p] [IsAlgClosed K] (hp : I.IsPrime)
    (hs : letI := hp; Solves (geomPoint I) N.w u)
    (hd : u.card = dim I) (hw : ∀ k ∉ u, N.w k ≤ c) (hf : Prime f) (ha : pderiv i f ≠ 0)
    (hz : Polar I j z) (hz' : degreeOf j z = 0) (hu : ¬ IsUnit z)
    (hv : degreeOf j f < p) : van N I f ≤ c * max (degreeOf j f) 1 := by
  by_contra! ht
  have ht' : c * degreeOf j f < van N I f :=
    (Nat.mul_le_mul_left _ (le_max_left _ _)).trans_lt ht
  have h₁ := hz.extract le_rfl hv (rigid_step hp hs hd hw hf.ne_zero ht')
  have h₂ := ((hf.irreducible.dvd_iff.mp h₁).resolve_left hu).dvd
  have h₀ : z ≠ 0 := ne_zero_of_dvd_ne_zero hf.ne_zero h₁
  have he := var_dvd j h₂ h₀
  rw [hz'] at he
  have h₃ : pderiv i f ∈ I := rigid_step (j:=i) hp hs hd hw hf.ne_zero
    ((Nat.mul_le_mul_left _ (le_max_right _ _)).trans_lt ht) 1 le_rfl
  have h₄ := hz _ h₃ (Nat.eq_zero_of_le_zero ((deriv_degree j i f).trans he))
  exact (partial_smaller ha).not_ge (totalDegree_le_of_dvd_of_isDomain (h₂.trans h₄) ha)
end Atlas71.Multi
end
end

/- AtlasPrimeView71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Module MvPolynomial Koala73.Geometry
open scoped Classical
variable {K ι σ : Type} [Field K] [Fintype ι]
local notation "R" => MvPolynomial ι K
local notation "S" => MvPolynomial σ K
variable {I : Ideal (MvPolynomial ι K)} {J : Ideal (MvPolynomial σ K)}
variable {f : MvPolynomial σ K} {g : MvPolynomial ι K} {v : ι → σ}
theorem prime_incident (hp : J.IsPrime) (hf : f ≠ 0) (h : f ∈ J) :
    ∃ p ∈ J, Prime p ∧ p ∣ f := by
  induction f using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => contradiction
  | h₂ a ha => exact False.elim (hp.ne_top (Ideal.eq_top_of_isUnit_mem _ h ha))
  | h₃ a p ha hp' ih =>
    rcases hp.mem_or_mem h with h|h
    · exact ⟨p,h,hp',dvd_mul_right _ _⟩
    obtain ⟨x,hx,hx',hd⟩ := ih ha h
    exact ⟨x,hx,hx',dvd_mul_of_dvd_right hd p⟩
theorem pull_factor (hv : Function.Injective v) (h : f ∣ rename v g) (hg : g ≠ 0) :
    ∃ p : R, rename v p = f := by
  apply exists_rename_eq_of_vars_subset_range f v hv
  intro i hi
  have hh : degreeOf i (rename v g) ≠ 0 := by
    have h₁ := var_dvd i h ((map_ne_zero_iff _ (rename_injective v hv)).mpr hg)
    exact (Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp hi)).trans_le h₁ |>.ne'
  obtain ⟨j,_,he⟩ := mem_vars_rename v g (mem_vars_iff_degreeOf_ne_zero.mpr hh)
  exact ⟨j,he⟩
theorem pull_span [Nonempty ι] (hv : Function.Injective v) (g : R) :
    (Ideal.span {rename v g}).comap (rename v : R →ₐ[K] S) = Ideal.span {g} := by
  let φ : S →ₐ[K] R := rename (Function.invFun v)
  have h (x : R) : φ (rename v x) = x := by
    rw [show φ = rename (Function.invFun v) from rfl,rename_rename,
      (Function.leftInverse_invFun hv).comp_eq_id,rename_id_apply]
  ext x
  rw [Ideal.mem_comap,Ideal.mem_span_singleton,Ideal.mem_span_singleton]
  exact ⟨fun hh => by simpa only [h] using map_dvd φ hh,map_dvd _⟩
theorem prime_view [Infinite K] [Nonempty ι] (hp : J.IsPrime) (hv : Function.Injective v)
    (hd : dim (J.comap (rename v : R →ₐ[K] S)) + 1 = Fintype.card ι) :
    ∃ g : R, Prime (rename v g) ∧ J.comap (rename v : R →ₐ[K] S) = Ideal.span {g} := by
  let I := J.comap (rename v : R →ₐ[K] S)
  have hh : I ≠ ⊥ := by
    intro h
    change dim I+1 = _ at hd
    rw [h,dim_zero_ideal] at hd;omega
  obtain ⟨x,hx,hx'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hh
  obtain ⟨f,hf,hp',h⟩ := prime_incident hp ((map_ne_zero_iff _ (rename_injective v hv)).mpr hx') hx
  obtain ⟨g,rfl⟩ := pull_factor hv h hx'
  have pg := (Ideal.isPrime_span_singleton_of_prime hp').comap (rename v : R →ₐ[K] S)
  rw [pull_span hv] at pg
  have h₀ : g ≠ 0 := fun h => hp'.ne_zero (by simp [h])
  have h₁ : dim (Ideal.span {g}) ≤ dim I := by
    have ht := (NZ.bot h₀).cut_dim (n:=dim I) (by rw [dim_zero_ideal];exact hd.ge)
    rwa [bot_sup_eq] at ht
  exact ⟨g,hp',(prime_eq_of_dim pg (hp.comap _).ne_top
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hf)) h₁).symm⟩
end Atlas71.Multi
end
end

/- AtlasPlaneRead71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Atlas71 Atlas71.Multi Koala73.Geometry MvPolynomial
open scoped Classical
variable {P : Ideal R} {F : R} {d : ℕ}
local notation "P4" => MvPolynomial (Fin 4) Ω
local notation "π" => (rename planeVar : MvPolynomial (Fin 4) Ω →ₐ[Ω] R)
variable {f : MvPolynomial (Fin 4) Ω}
theorem planeVar_inj : Function.Injective planeVar := Fin.succAbove_right_injective
theorem plane_pre (hf : degreeOf 2 F = 0) : ∃ f, π f = F := by
  apply exists_rename_eq_of_vars_subset_range _ _ planeVar_inj
  intro i hi
  exact Fin.exists_succAbove_eq (by rintro rfl;exact (mem_vars_iff_degreeOf_ne_zero.mp hi) hf)
theorem plane_free (f : P4) : degreeOf 2 (π f) = 0 := by
  by_contra h
  obtain ⟨i,_,he⟩ := mem_vars_rename _ _ (mem_vars_iff_degreeOf_ne_zero.mpr h)
  exact Fin.succAbove_ne _ _ he
theorem plane_x (f : P4) : planeX (π f) = tops f 0 := by
  rw [planeX,wt,support_rename_of_injective planeVar_inj,Finset.sup_image]
  apply Finset.sup_congr rfl
  intro a ha
  have hh : Finsupp.mapDomain planeVar a 2 = 0 := by
    apply Nat.eq_zero_of_le_zero
    apply degreeOf_le_iff.mp (plane_free f).le
    rw [support_rename_of_injective planeVar_inj]
    exact Finset.mem_image_of_mem _ ha
  change Finsupp.mapDomain planeVar a (planeVar 0) + Finsupp.mapDomain planeVar a (planeVar 1) +
    Finsupp.mapDomain planeVar a 2 = _
  rw [Finsupp.mapDomain_apply_of_injective planeVar_inj,Finsupp.mapDomain_apply_of_injective
    planeVar_inj,hh,add_zero]
  simp [trapWeight]
theorem top_var (i : Fin 4) (hi : i ≠ 0) (f : P4) :
    tops f i = degreeOf (planeVar i) (π f) := by
  rw [degreeOf_rename_of_injective planeVar_inj]
  apply le_antisymm
  · refine Finset.sup_le (fun a ha => ?_)
    simpa [trapWeight,hi] using degreeOf_le_iff.mp (le_refl (degreeOf i f)) a ha
  · apply degreeOf_le_iff.mpr
    intro a ha
    exact (show a i = trapWeight i a from by simp [trapWeight,hi]).le.trans
      (Finset.le_sup (f:=trapWeight i) ha)
theorem plane_test (he : planeIdeal P = Ideal.span {f}) (Q : R) (hq : degreeOf 2 Q = 0) :
    Q ∈ P ↔ π f ∣ Q := by
  obtain ⟨g,rfl⟩ := plane_pre hq
  change g ∈ planeIdeal P ↔ _
  rw [he,← pull_span planeVar_inj f,Ideal.mem_comap,Ideal.mem_span_singleton]
theorem trap_carry (i : Fin 4) (hi : i ≠ 1) :
    carry π (trapDirs Ω i) = varied Ω (MvPolynomial.X (planeVar i) : R) := by
  have he : trapezoid (unitAt i) = cubeSet (unitAt i) := by
    ext a
    simp only [trapezoid,cubeSet,Set.mem_setOf_eq]
    have hz : unitAt i 1 = 0 := by simp [unitAt,Ne.symm hi]
    constructor
    · rintro ⟨hu,hv,hs,ht⟩ k
      rw [hz] at hu
      have h0 : a 0 ≤ unitAt i 0 := by omega
      fin_cases k <;> first | exact h0 | exact hv | exact hs | exact ht
    · intro h
      exact ⟨add_le_add (h 0) (h 1),h 1,h 2,h 3⟩
  have hh : trapDirs Ω i = cubeDirs Ω i := by rw [trapDirs,trap,he];rfl
  rw [hh,cube_unit,carry,Submodule.map_span,varied]
  simp only [Set.image_insert_eq,Set.image_singleton,AlgHom.toLinearMap_apply,map_one,rename_X]
theorem seed_wt (i : Fin 2) (F : R) : wt (seedF slots i) F = degreeOf (seedSlot slots i) F := by
  apply le_antisymm
  · exact Finset.sup_le (fun a ha => degreeOf_le_iff.mp le_rfl a ha)
  · exact degreeOf_le_iff.mpr (fun a ha => Finset.le_sup (f:=seedF slots i) ha)
theorem plane_uv_mem {d : ℕ} (F : R) :
    F ∈ frame d 1 ↔ planeX F ≤ d ∧ degreeOf 1 F ≤ 1 ∧ degreeOf 2 F = 0 ∧
      degreeOf 3 F ≤ 0 ∧ degreeOf 4 F ≤ 0 := by
  rw [frame,box_mem]
  have ht : wt (idxF slots) F ≤ 1 ↔ degreeOf 1 F ≤ 1 ∧ degreeOf 2 F = 0 := by
    constructor
    · intro hh
      have hu (a : Fin 5 →₀ ℕ) (ha : a ∈ F.support) : a 1 + 2*a 2 ≤ 1 :=
        (Finset.le_sup (f:=idxF slots) ha).trans hh
      exact ⟨degreeOf_le_iff.mpr (fun a ha => by have := hu a ha;omega),
        Nat.eq_zero_of_le_zero (degreeOf_le_iff.mpr (fun a ha => by have := hu a ha;omega))⟩
    · rintro ⟨ha,hb⟩
      apply Finset.sup_le
      intro a hx
      change a 1 + 2*a 2 ≤ 1
      have hh := degreeOf_le_iff.mp ha a hx
      have hg := degreeOf_le_iff.mp hb.le a hx
      omega
  simp only [ht,seed_wt,Fin.forall_fin_two,and_assoc]
  rfl
theorem trap_uv : carry π (trapDirs Ω 1) = frame 1 1 := by
  have hh (f : P4) : f ∈ trapDirs Ω 1 ↔ π f ∈ frame 1 1 := by
    rw [trapDirs,trap_mem,plane_uv_mem,plane_x,top_var 1 (by decide),top_var 2 (by decide),
      top_var 3 (by decide),plane_free]
    simp only [unitAt,↓reduceIte,zero_add,ne_eq,Fin.reduceEq,true_and]
    rfl
  ext F
  constructor
  · rintro ⟨f,hf,rfl⟩
    exact (hh f).mp hf
  · intro hf
    obtain ⟨f,rfl⟩ := plane_pre ((plane_uv_mem F).mp hf).2.2.1
    exact ⟨f,(hh f).mpr hf,rfl⟩
end Iris71.Geo
end
end

/- AtlasPlane71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Atlas71 Atlas71.Multi Koala73.Geometry MvPolynomial
open scoped Classical
variable {P : Ideal R} {F : R} {d : ℕ}
local notation "P4" => MvPolynomial (Fin 4) Ω
local notation "π" => (rename planeVar : MvPolynomial (Fin 4) Ω →ₐ[Ω] R)
variable {f : MvPolynomial (Fin 4) Ω}
theorem plane_law (hp : P.IsPrime) (hd : dim P = 3) (hq : dim (planeIdeal P) = 3) :
    ∃ F d, PlaneLaw P F d := by
  obtain ⟨f,hf,he⟩ := prime_view hp planeVar_inj (show dim (planeIdeal P)+1 =
    Fintype.card (Fin 4) by rw [hq,Fintype.card_fin])
  have h₀ : f ≠ 0 := fun h => hf.ne_zero (by simp [h])
  obtain ⟨d,hd',hu⟩ := projection_degree hp π (hd.trans hq.symm)
  have hr (l : List (Fin 4)) (hl : l.length = 3) (j : Fin 4)
      (hs : ∀ k, steps l (trapCost (tops f)) k = 2*tops f j) :
      mixed P (l.map (carry π ∘ trapDirs Ω)) = (d:ℚ)*tops f j := by
    have hg : ProperList (l.map (trapDirs Ω)) := by
      intro A hA
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hA
      exact (trap_valid Ω).1 i
    have ht := hu _ hg (by rw [List.length_map,hl];exact hq.le)
    rw [List.map_map,he,trap_symbol _ h₀ hl _ hs] at ht
    exact ht
  have ht0 : (carry π ∘ trapDirs Ω) 0 = varied Ω (MvPolynomial.X 0 : R) := trap_carry 0 (by decide)
  have ht1 : (carry π ∘ trapDirs Ω) 1 = frame 1 1 := trap_uv
  have ht2 : (carry π ∘ trapDirs Ω) 2 = S := (trap_carry 2 (by decide)).trans S_varied.symm
  have ht3 : (carry π ∘ trapDirs Ω) 3 = T := (trap_carry 3 (by decide)).trans T_varied.symm
  refine ⟨π f,d,hf.irreducible,plane_free f,plane_test he,hd',?_,?_,?_,?_⟩
  · have h := hr [0,2,3] rfl 1 (trap_step1 _)
    simp only [List.map_cons,List.map_nil,ht0,ht2,ht3,top_var 1 (by decide)] at h
    exact h
  · have h := hr [1,2,3] rfl 0 (trap_step0 _)
    simp only [List.map_cons,List.map_nil,ht1,ht2,ht3,← plane_x] at h
    exact h
  · have h := hr [1,1,2] rfl 3 (trap_step3 _)
    simp only [List.map_cons,List.map_nil,ht1,ht2,top_var 3 (by decide)] at h
    exact h
  · have h := hr [1,1,3] rfl 2 (trap_step2 _)
    simp only [List.map_cons,List.map_nil,ht1,ht3,top_var 2 (by decide)] at h
    exact h
theorem PlaneLaw.polar (q : PlaneLaw P F d) : Polar P 2 F :=
  fun Q hQ hd => (q.test Q hd).mp hQ
end Iris71.Geo
end
end

/- AtlasWidth71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Atlas71 Atlas71.Multi Koala73.Geometry MvPolynomial
open scoped Classical
variable {P : Ideal R} {F : R} {d : ℕ}
local notation "P4" => MvPolynomial (Fin 4) Ω
local notation "π" => (rename planeVar : MvPolynomial (Fin 4) Ω →ₐ[Ω] R)
variable {f : MvPolynomial (Fin 4) Ω}
theorem trap_width2 (e d : G (Fin 4)) : steps [0,1,3] (trapCost e) d = 2*e 2 := by
  simp [steps,step,trapCost,trapSize,unitAt]
  ring
theorem trap_width3 (e d : G (Fin 4)) : steps [0,1,2] (trapCost e) d = 2*e 3 := by
  simp [steps,step,trapCost,trapSize,unitAt]
  ring
def axisU := varied Ω (MvPolynomial.X 0 : R)
theorem plane_widths (hp : P.IsPrime) (hd : dim P = 3) (hq : dim (planeIdeal P) = 3) :
    mixed P [axisU,frame 1 1,S] = mixed P [frame 1 1,frame 1 1,S] ∧
    mixed P [axisU,frame 1 1,T] = mixed P [frame 1 1,frame 1 1,T] := by
  obtain ⟨f,hf,he⟩ := prime_view hp planeVar_inj (show dim (planeIdeal P)+1 =
    Fintype.card (Fin 4) by rw [hq,Fintype.card_fin])
  have h₀ : f ≠ 0 := fun h => hf.ne_zero (by simp [h])
  obtain ⟨d,hd',hu⟩ := projection_degree hp π (hd.trans hq.symm)
  have hr (l : List (Fin 4)) (hl : l.length = 3) (j : Fin 4)
      (hs : ∀ k, steps l (trapCost (tops f)) k = 2*tops f j) :
      mixed P (l.map (carry π ∘ trapDirs Ω)) = (d:ℚ)*tops f j := by
    have hg : ProperList (l.map (trapDirs Ω)) := by
      intro A hA
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hA
      exact (trap_valid Ω).1 i
    have ht := hu _ hg (by rw [List.length_map,hl];exact hq.le)
    rw [List.map_map,he,trap_symbol _ h₀ hl _ hs] at ht
    exact ht
  have ht0 : (carry π ∘ trapDirs Ω) 0 = varied Ω (MvPolynomial.X 0 : R) := trap_carry 0 (by decide)
  have ht1 : (carry π ∘ trapDirs Ω) 1 = frame 1 1 := trap_uv
  have ht2 : (carry π ∘ trapDirs Ω) 2 = S := (trap_carry 2 (by decide)).trans S_varied.symm
  have ht3 : (carry π ∘ trapDirs Ω) 3 = T := (trap_carry 3 (by decide)).trans T_varied.symm
  constructor
  · have ha := hr [0,1,2] rfl 3 (trap_width3 _)
    have hb := hr [1,1,2] rfl 3 (trap_step3 _)
    have hx := ha.trans hb.symm
    simp only [List.map_cons,List.map_nil,ht0,ht1,ht2] at hx
    exact hx
  · have ha := hr [0,1,3] rfl 2 (trap_width2 _)
    have hb := hr [1,1,3] rfl 2 (trap_step2 _)
    have hx := ha.trans hb.symm
    simp only [List.map_cons,List.map_nil,ht0,ht1,ht3] at hx
    exact hx
theorem axisU_good : Good axisU := varied_good _
theorem axisU_in : axisU ≤ frame 1 0 := by
  apply Submodule.span_le.mpr
  rintro x (rfl|hx)
  · exact (frame_good 1 0).1
  · obtain rfl : x = MvPolynomial.X 0 := hx
    simpa using frame_mem (a:=1) (b:=0) (c:=0) (d:=1) (w:=0) (by decide) (by decide)
theorem axisU_cap (m : ℕ) : axisU^m ≤ frame 1 0^m := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact (mul_le_mul_left ih axisU).trans (mul_le_mul_right axisU_in _)
set_option backward.isDefEq.respectTransparency true in
theorem axis_slab_gen (r s : ℕ) (hr : r+s ≤ 88024) (hs : s ≤ 28896) :
    axisU^r * frame 1 1^s ≤ «Y» := by
  apply Submodule.mul_le.mpr
  intro f hf g hg
  have h₀ : f ∈ frame 1 0^r := axisU_cap r hf
  have h₁ := box_pow slots (m:=r) (D:=1) (w:=0) (A:=![0,0]) h₀
  have h₂ := box_pow slots (m:=s) (D:=1) (w:=1) (A:=![0,0]) hg
  have h₃ := box_mul slots h₁ h₂
  exact box_incl slots (D':=88024) (w':=28896) (A':=![0,0]) (by simpa using hr)
    (by simpa using hs) (by intro i;fin_cases i <;> simp) h₃
theorem axis_mix_gen (r s : ℕ) (hr : r+s ≤ 88024) (hs : s ≤ 28896)
    {l : List System} (hl : ProperList l) (hd : dim P ≤ l.length+1) :
    r * mixed P (axisU::l) + s * mixed P (frame 1 1::l) ≤ mixed P («Y»::l) := by
  have hh := mixed_mono hl hd ((axisU_good.pow r).mul ((frame_good 1 1).pow s))
    (frame_good 88024 28896) (axis_slab_gen r s hr hs)
  rw [mixed_mul hl hd (axisU_good.pow r) ((frame_good 1 1).pow s),mixed_pow hl hd axisU_good,
    mixed_pow hl hd (frame_good 1 1)] at hh
  exact hh
theorem axis_mix {l : List System} (hl : ProperList l) (hd : dim P ≤ l.length+1) :
    59128 * mixed P (axisU::l) + 28896 * mixed P (frame 1 1::l) ≤ mixed P («Y»::l) := by
  simpa only [Nat.cast_ofNat] using axis_mix_gen 59128 28896 (by decide) (by decide) hl hd
end Iris71.Geo
end
end

/- AtlasPlaneBound71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Atlas71 Atlas71.Multi Koala73.Geometry MvPolynomial
open scoped Classical
variable {P : Ideal R} {F : R} {d : ℕ}
open Iris71.Dual (θ)
variable {D D' D₀ : System}
theorem three_swap (hd : dim P = 3) (hD : Good D) (hD' : Good D') (hZ : Good D₀) :
    mixed P [D,D',D₀] = mixed P [D',D,D₀] := by
  have h : ProperList [D,D',D₀] := by
    simp only [ProperList,List.mem_cons,List.not_mem_nil,or_false]
    rintro _ (rfl|rfl|rfl) <;> assumption
  exact mixed_perm h (by simp [hd]) (List.Perm.swap _ _ _)
theorem axis_bilinear (hd : dim P = 3) (hZ : Good D₀)
    (hw : mixed P [axisU,frame 1 1,D₀] = mixed P [frame 1 1,frame 1 1,D₀]) :
    (2*θ-θ^2)*mixed P [frame 1 1,frame 1 1,D₀] ≤
      mixed P [«Y»,«Y»,D₀] / 88024^2 := by
  have hD : Good «Y» := frame_good 88024 28896
  have hU := axisU_good
  have hV := frame_good 1 1
  have ht : ProperList [D₀] := by simp [ProperList,hZ]
  have hl {W : System} (h : Good W) := axis_mix (ht.cons h) (P:=P) (by simp [hd])
  have hu := hl hU
  have hv := hl hV
  have hy := hl hD
  rw [three_swap hd hV hU hZ,hw] at hu
  rw [hw] at hv
  rw [three_swap hd hU hD hZ,three_swap hd hV hD hZ] at hy
  have hh := mixed_nonneg ((ht.cons hU).cons hU) (I:=P) (by simp [hd])
  unfold θ
  linarith only [hu,hv,hy,hh]
theorem PlaneLaw.lowerG (q : PlaneLaw P F d) (hd : dim P = 3) :
    (d:ℚ)*(θ*planeX F + (1-θ)*planeY F) ≤ degreeG P := by
  have ht : ProperList [S,T] := by
    have hs : Good S := box_good ..
    have ht : Good T := box_good ..
    simp [ProperList,hs,ht]
  have hl := axis_mix ht (P:=P) (by simp [hd])
  rw [axisU,q.value,q.total] at hl
  unfold θ degreeG
  linarith only [hl]
theorem PlaneLaw.lowerI (q : PlaneLaw P F d) (hp : P.IsPrime) (hd : dim P = 3)
    (hq : dim (planeIdeal P) = 3) :
    (2*θ-θ^2)*((d:ℚ)*planeB F) ≤ degreeI P := by
  rw [← q.first]
  exact axis_bilinear hd (show Good S from box_good ..) (plane_widths hp hd hq).1
theorem PlaneLaw.lowerJ (q : PlaneLaw P F d) (hp : P.IsPrime) (hd : dim P = 3)
    (hq : dim (planeIdeal P) = 3) :
    (2*θ-θ^2)*((d:ℚ)*planeA F) ≤ degreeJ P := by
  rw [← q.second]
  exact axis_bilinear hd (show Good T from box_good ..) (plane_widths hp hd hq).2
end Iris71.Geo
end
end

/- IrisPlaneBivar -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Plane
open Polynomial
open scoped Polynomial.Bivariate
variable {k : Type} [Field k]
abbrev Triple (k : Type) [Field k] := MvPolynomial (Fin 3) k
def insertUV (k : Type) [Field k] : k[X][Y] →ₐ[k] Triple k :=
  aevalAeval (MvPolynomial.X 0) (MvPolynomial.X 1)
def takeUV (k : Type) [Field k] : Triple k →ₐ[k] k[X][Y] :=
  MvPolynomial.aeval ![Polynomial.C (Polynomial.X : Polynomial k),(Polynomial.X : Polynomial (Polynomial k)),0]
theorem take_insert (P : k[X][Y]) : takeUV k (insertUV k P) = P := by
  have h : (takeUV k).comp (insertUV k) = AlgHom.id k _ := by
    apply (aevalAevalEquiv k k[X][Y]).symm.injective
    simp only [aevalAevalEquiv_symm_apply,AlgHom.comp_apply,AlgHom.id_apply,insertUV,
      aevalAeval_X,aevalAeval_Y,takeUV,MvPolynomial.aeval_X]
    rfl
  exact DFunLike.congr_fun h P
theorem insert_take {F : Triple k} (hw : MvPolynomial.degreeOf 2 F = 0) :
    insertUV k (takeUV k F) = F := by
  let g := (insertUV k).comp (takeUV k)
  let i := AlgHom.id k (Triple k)
  apply MvPolynomial.hom_congr_vars (f₁:=g.toRingHom) (f₂:=i.toRingHom) (p₁:=F) _ _ rfl
  · ext c : 1
    exact (g.commutes c).trans (i.commutes c).symm
  intro j hj _
  change insertUV k (takeUV k (MvPolynomial.X j)) = MvPolynomial.X j
  rw [takeUV,MvPolynomial.aeval_X]
  fin_cases j
  · exact aevalAeval_X (R:=k) _ _
  · exact aevalAeval_Y (R:=k) _ _
  exact (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hj hw).elim
theorem take_prime {F : Triple k} (hw : MvPolynomial.degreeOf 2 F = 0)
    (hp : Prime F) : Prime (takeUV k F) := by
  constructor
  · intro hh
    exact hp.ne_zero ((insert_take hw).symm.trans (by rw [hh,map_zero]))
  constructor
  · intro hh
    exact hp.not_isUnit ((insert_take hw) ▸ hh.map (insertUV k))
  intro a b hab
  have ht := map_dvd (insertUV k) hab
  rw [map_mul,insert_take hw] at ht
  rcases hp.dvd_or_dvd ht with h|h
  · left
    have he := map_dvd (takeUV k) h
    rwa [take_insert] at he
  right
  have he := map_dvd (takeUV k) h
  rwa [take_insert] at he
def spot (i j : ℕ) : Fin 3 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 j
theorem spot_eq {i j m n : ℕ} : spot i j = spot m n ↔ i = m ∧ j = n := by
  constructor
  · intro he
    have h₀ := DFunLike.congr_fun he 0
    have h₁ := DFunLike.congr_fun he 1
    simp [spot] at h₀ h₁
    exact ⟨h₀,h₁⟩
  rintro ⟨rfl,rfl⟩;rfl
theorem insert_coeff (P : k[X][Y]) (i j : ℕ) :
    (insertUV k P).coeff (spot i j) = (P.coeff j).coeff i := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,MvPolynomial.coeff_add,coeff_add,coeff_add,hp,hq]
  | monomial n p =>
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add,map_add,MvPolynomial.coeff_add,coeff_add,coeff_add,hp,hq]
    | monomial m a =>
      have h : insertUV k (monomial n (monomial m a)) = MvPolynomial.monomial (spot m n) a := by
        rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,insertUV,aevalAeval_C,aevalAeval_Y,
          ← C_mul_X_pow_eq_monomial,map_mul,map_pow,aeval_X,aeval_C]
        rw [MvPolynomial.algebraMap_eq,MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.X_pow_eq_monomial,MvPolynomial.C_mul_monomial,
          MvPolynomial.monomial_mul_monomial,mul_one,mul_one]
        rfl
      simp only [h,MvPolynomial.coeff_monomial,spot_eq,coeff_monomial]
      by_cases hn : n = j
      · subst n
        simp [coeff_monomial,Finsupp.single_apply,eq_comm]
      simp [hn,Ne.symm hn]
end Iris71.Plane
end
end

/- IrisPlaneBidegree -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Plane
open Polynomial Atlas71 Atlas71.Multi
open scoped Polynomial.Bivariate
variable {k : Type} [Field k] {F : Triple k}
theorem uv_coeff (hw : MvPolynomial.degreeOf 2 F = 0) (i j : ℕ) :
    F.coeff (spot i j) = ((takeUV k F).coeff j).coeff i := by
  simpa only [insert_take hw] using insert_coeff (takeUV k F) i j
theorem uv_support (hw : MvPolynomial.degreeOf 2 F = 0)
    {a : Fin 3 →₀ ℕ} (ha : a ∈ F.support) : a = spot (a 0) (a 1) := by
  have he : a 2 = 0 := Nat.eq_zero_of_le_zero (MvPolynomial.degreeOf_le_iff.mp hw.le a ha)
  ext i;fin_cases i <;> simp [spot,he]
theorem uv_vert (hw : MvPolynomial.degreeOf 2 F = 0) :
    (takeUV k F).natDegree = MvPolynomial.degreeOf 1 F := by
  apply le_antisymm
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    ext i
    rw [coeff_zero,← uv_coeff hw]
    by_contra hn
    have hh := (MvPolynomial.degreeOf_le_iff (n:=1)).mp le_rfl _
      (MvPolynomial.mem_support_iff.mpr hn)
    simp [spot] at hh
    exact (not_le.mpr hj) hh
  apply MvPolynomial.degreeOf_le_iff.mpr
  intro a ha
  by_contra! hn
  have he := MvPolynomial.mem_support_iff.mp ha
  rw [uv_support hw ha,uv_coeff hw,coeff_eq_zero_of_natDegree_lt hn,coeff_zero] at he
  exact he rfl
theorem uv_total (hw : MvPolynomial.degreeOf 2 F = 0) :
    total (takeUV k F) = wt (fun m => m 0 + m 1 + m 2) F := by
  apply le_antisymm
  · apply total_le_iff.mpr
    intro i j hij
    rw [← uv_coeff hw]
    by_contra hn
    have hh := Finset.le_sup (f:=fun m : Fin 3 →₀ ℕ => m 0 + m 1 + m 2)
      (MvPolynomial.mem_support_iff.mpr hn)
    apply not_le.mpr hij
    simpa [spot,wt] using hh
  apply Finset.sup_le
  intro a ha
  have h₂ := Nat.eq_zero_of_le_zero (MvPolynomial.degreeOf_le_iff.mp hw.le a ha)
  rw [h₂,add_zero]
  by_contra! hn
  have he := MvPolynomial.mem_support_iff.mp ha
  rw [uv_support hw ha,uv_coeff hw,total_le_iff.mp le_rfl _ _ hn] at he
  exact he rfl
end Iris71.Plane
end
end

/- IrisGeoCartesian -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Submodule Atlas71.Multi Iris71.Dual
open Koala73.Geometry (dim)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {C : Ideal R} {P : Phase} {b : K} {G : Decoders} {Γ t : Finset K}
variable {h d w : ℕ} {η τ D : ℚ}
structure Reading (C : Ideal R) (D : ℚ) : Prop where
  basis : ∀ (E : Type) [Field E] [Algebra Ω E] [Algebra (Generic 2) E]
    [IsScalarTower Ω (Generic 2) E] [Module.Finite (Generic 2) E]
    (f : R →ₐ[Ω] E), Fibre2 C f → ∃ d w : ℕ, 1 ≤ d ∧ (d:ℚ) ≤ D ∧
      88024*(w:ℚ) ≤ 28896*D ∧ span (Generic 2) (f '' (frame d w : Set R)) = ⊤
theorem Reading.payment_at (q : Reading C D) {δ : ℚ} (hδ : δ = 101/100 ∨ (δ = 1 ∧ D ≤ 600)) (hp : C.IsPrime) (hd : dim C = 2) (hi : seedIdeal C = ⊥)
    (hH : surfaceJ C ≤ 3490000) (hn : surfaceN C < p7000)
    (hg : On G b C Γ) (pk : Packet G b t h) (ht : Tuning P h) (hΓ : Γ ⊆ t)
    (hL : P.L ≤ 72936) (hu : δ*D ≤ 3252) :
    (surfaceSheet C hd.le Γ.card).Span P (δ*D) := by
  apply via_surface hp hd hi
  intro E _ _ _ _ _ f hf
  obtain ⟨d,w,h₁,hD,hw,hz⟩ := q.basis E f hf
  have hδ₀ : 0 ≤ δ := by rcases hδ with rfl|⟨rfl,_⟩ <;> norm_num
  have h₀ := (Nat.cast_nonneg d).trans hD
  apply sheet_span hd.le hL (by positivity) hu
  exact hf.samples hδ hp hd hi hz h₁ hD hw hH hn hg pk ht hΓ
theorem Reading.payment (q : Reading C D) (hp : C.IsPrime) (hd : dim C = 2) (hi : seedIdeal C = ⊥)
    (hH : surfaceJ C ≤ 3490000) (hn : surfaceN C < p7000)
    (hg : On G b C Γ) (pk : Packet G b t h) (ht : Tuning P h) (hΓ : Γ ⊆ t)
    (hL : P.L ≤ 72936) (hu : 101/100*D ≤ 3252) :
    (surfaceSheet C hd.le Γ.card).Span P (val 101000000*D) := by
  rw [show val 101000000 = 101/100 by norm_num [val,Certificate.rat,unit]]
  exact q.payment_at (Or.inl rfl) hp hd hi hH hn hg pk ht hΓ hL hu
def cartDegree (η τ : ℚ) := (η+2)/(τ-val 250000)
theorem cartesian_size (hη : η ≤ E₁) (hτ : val 820000 < τ) :
    101/100*cartDegree η τ ≤ 3252 := by
  have hp : 0 < τ-val 250000 := by
    norm_num [val,Certificate.rat,unit] at hτ ⊢
    linarith only [hτ]
  rw [cartDegree,← mul_div_assoc]
  apply (div_le_iff₀ hp).mpr
  norm_num [val,Certificate.rat,unit,E₁] at hτ hη ⊢
  linarith only [hτ,hη]
theorem Surface.cartesian (s : Surface C) (q : Reading C (cartDegree η τ))
    (hH : surfaceJ C ≤ 3490000) (hn : surfaceN C < p7000)
    (hg : On G b C Γ) (pk : Packet G b t h) (ht : Tuning P h) (hΓ : Γ ⊆ t)
    (hL : P.L ≤ 72936) (hη : η ≤ E₁) (hτ : val 820000 < τ) :
    (surfaceSheet C s.size.le Γ.card).Cartesian P η τ :=
  by
    refine ⟨q.payment s.prime s.size s.seeds hH hn hg pk ht hΓ hL (cartesian_size hη hτ),?_⟩
    intro he
    have h₀ := q.payment_at (δ:=1) (Or.inr ⟨rfl,he⟩) s.prime s.size s.seeds hH hn hg pk ht hΓ hL
      (by change 1*cartDegree η τ ≤ 3252; linarith only [show cartDegree η τ ≤ 600 from he])
    simpa [cartDegree] using h₀
end Iris71.Geo
end
end

/- IrisPlaneProjection -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry
open MvPolynomial (aeval)
variable {C J : Ideal R} {keep : Bool}
def mask (keep : Bool) : R →ₐ[Ω] R :=
  aeval ![MvPolynomial.X 0,if keep then MvPolynomial.X 1 else 0,0,MvPolynomial.X 3,MvPolynomial.X 4]
def projected (keep : Bool) (J : Ideal R) := J.comap (mask keep)
theorem mask_seed (k : Bool) (i : Fin 2) : mask k (seedPoly slots Ω i) = seedPoly slots Ω i := by
  rw [mask,seedPoly,MvPolynomial.aeval_X]
  fin_cases i <;> rfl
theorem mask_S (k : Bool) : mask k (MvPolynomial.X 3) = MvPolynomial.X 3 := mask_seed k 0
theorem mask_T (k : Bool) : mask k (MvPolynomial.X 4) = MvPolynomial.X 4 := mask_seed k 1
theorem projected_seed (hi : seedIdeal C = ⊥) (k : Bool) :
    seedIdeal (projected k C) = ⊥ := by
  have he : (mask k).comp Cut.st = Cut.st := by
    ext i : 1
    rw [AlgHom.comp_apply,MvPolynomial.aeval_X,mask_seed]
  rw [seedIdeal,projected]
  change (C.comap (mask k)).comap (MvPolynomial.rename (fun i => slots (.inr i))) = ⊥
  rw [← seed_eq]
  change C.comap ((mask k).comp Cut.st) = ⊥
  rw [he]
  exact independent_slots hi
open Algebra in
theorem comap_dimension (hp : J.IsPrime) (π : R →ₐ[Ω] R) : dim (J.comap π) ≤ dim J := by
  let q := Ideal.Quotient.mkₐ Ω J
  let e := q.comp π
  let g := Ideal.Quotient.liftₐ (J.comap π) e (fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr hx)
  have hi : Function.Injective g := by
    apply (injective_iff_map_eq_zero _).mpr
    intro y hy
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    change π x ∈ J
    exact Ideal.Quotient.eq_zero_iff_mem.mp hy
  have ht := trdeg_le_of_injective g hi
  rw [quotient_dimension (hp.comap π),quotient_dimension hp] at ht
  exact_mod_cast ht
theorem projected_dimension (hp : C.IsPrime) (hd : dim C = 2) (hi : seedIdeal C = ⊥) (k : Bool) :
    dim (projected k C) = 2 := by
  have hh : dim (projected k C) ≤ 2 := (comap_dimension hp (mask k)).trans hd.le
  have hm := generic_dimension slots (show (projected k C).IsPrime from hp.comap _)
    (independent_slots (projected_seed hi k))
  rw [Fintype.card_fin] at hm
  omega
theorem projected_varies (hs : Nonconstant J 3) (k : Bool) : Nonconstant (projected k J) 3 := by
  intro a ha
  rw [projected,Ideal.mem_comap,map_sub,mask_S] at ha
  rw [show MvPolynomial.C a = algebraMap Ω R a from rfl,AlgHom.commutes] at ha
  exact hs a ha
theorem projected_line (hp : J.IsPrime) (hd : dim J = 1) (hs : Nonconstant J 3) (k : Bool) :
    dim (projected k J) = 1 := by
  have hh : dim (projected k J) ≤ 1 := (comap_dimension hp (mask k)).trans hd.le
  have h := (show (projected k J).IsPrime from hp.comap _)
  have hm := generic_dimension slotsS h (independent_slotsS h (projected_varies hs k))
  rw [Fintype.card_fin] at hm
  omega
theorem projected_graph (he : pEquation ∈ J) (k : Bool) : pEquation ∈ projected k J := by
  rw [projected,Ideal.mem_comap,pEquation,map_sub,map_pow,mask_S,mask_T]
  exact he
end Iris71.Geo
end
end

/- IrisPlaneCarry -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry
variable {C : Ideal R} {k : Bool} {d w : ℕ}
theorem mask_monomial (k : Bool) (m : Fin 5 →₀ ℕ) (hm : m ∈ box slots d w ![0,0]) :
    mask k (MvPolynomial.monomial m 1) = 0 ∨
      ∃ a b : ℕ, a+b ≤ d ∧ b ≤ (if k then w else 0) ∧
      mask k (MvPolynomial.monomial m 1) = MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b := by
  have he : MvPolynomial.monomial m (1:Ω) =
      (MvPolynomial.X 0:R)^(m 0) * MvPolynomial.X 1^(m 1) * MvPolynomial.X 2^(m 2) := by
    rw [MvPolynomial.X_pow_eq_monomial,MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.X_pow_eq_monomial,MvPolynomial.monomial_mul_monomial,
      MvPolynomial.monomial_mul_monomial,one_mul,one_mul]
    exact congrArg (fun m => MvPolynomial.monomial m (1:Ω)) (junior m hm)
  have hd : m 0 + m 1 + m 2 ≤ d := hm.1
  have hw : m 1 + 2*m 2 ≤ w := hm.2.1
  rw [he,mask,map_mul,map_mul,map_pow,map_pow,map_pow,
    MvPolynomial.aeval_X,MvPolynomial.aeval_X,MvPolynomial.aeval_X]
  by_cases hc : m 2 = 0
  · cases k
    · by_cases hb : m 1 = 0
      · exact .inr ⟨m 0,0,by omega,by simp,by simp [hc,hb]⟩
      exact .inl (by simp [hb])
    exact .inr ⟨m 0,m 1,by omega,by simp;omega,by simp [hc]⟩
  exact .inl (by simp [hc])
theorem mask_frame (k : Bool) (d w : ℕ) :
    carry (mask k) (frame d w) ≤ frame d w := by
  rw [carry,frame,boxSpace,MvPolynomial.restrictSupport_eq_span,Submodule.map_span]
  apply span_le.mpr
  rintro _ ⟨_,⟨m,hm,rfl⟩,rfl⟩
  rw [← MvPolynomial.restrictSupport_eq_span,AlgHom.toLinearMap_apply]
  rcases mask_monomial k m hm with hh|⟨a,b,hd,hw,he⟩
  · rw [hh];exact zero_mem _
  rw [he]
  have hi : b+2*0 ≤ w := by split at hw <;> omega
  simpa only [pow_zero,mul_one] using! frame_mem hd (c:=0) hi
theorem mask_carry_S (k : Bool) : carry (mask k) S = S := by
  rw [S_varied,carry,varied,Submodule.map_span]
  simp only [Set.image_insert_eq,Set.image_singleton,AlgHom.toLinearMap_apply,map_one,mask_S]
theorem mask_carry_T (k : Bool) : carry (mask k) T = T := by
  rw [T_varied,carry,varied,Submodule.map_span]
  simp only [Set.image_insert_eq,Set.image_singleton,AlgHom.toLinearMap_apply,map_one,mask_T]
theorem projected_mixed (hp : C.IsPrime) (hd : dim C = 2) (hi : seedIdeal C = ⊥) (k : Bool)
    {A B : System} (ha : Good A) (hb : Good B)
    (hle : carry (mask k) A ≤ A) (he : carry (mask k) B = B) :
    mixed (projected k C) [A,B] ≤ mixed C [A,B] := by
  have hd' := projected_dimension hp hd hi k
  have hl : ProperList [B] := by simpa [ProperList] using hb
  obtain ⟨e,he',hu⟩ := projection_degree hp (mask k) (hd.trans hd'.symm)
  have hh := hu [A,B] (hl.cons ha) hd'.le
  rw [List.map_cons,List.map_cons,List.map_nil,he] at hh
  have hn := mixed_nonneg (I:=projected k C) (hl.cons ha) hd'.le
  have hv : (1:ℚ) ≤ e := by exact_mod_cast he'
  apply (le_mul_of_one_le_left hn hv).trans
  rw [projected,← hh]
  exact mixed_mono hl hd.le (carry_good _ ha) ha hle
theorem projected_N (hp : C.IsPrime) (hd : dim C = 2) (hi : seedIdeal C = ⊥) (k : Bool) :
    surfaceN (projected k C) ≤ surfaceN C :=
  projected_mixed hp hd hi k S_good T_good (mask_carry_S k).le (mask_carry_T k)
theorem projected_J (hp : C.IsPrime) (hd : dim C = 2) (hi : seedIdeal C = ⊥) (k : Bool) :
    surfaceJ (projected k C) ≤ surfaceJ C :=
  div_le_div_of_nonneg_right (projected_mixed hp hd hi k jet_good T_good
    (mask_frame k 88024 28896) (mask_carry_T k)) (by norm_num)
theorem projected_H (hp : C.IsPrime) (hd : dim C = 2) (hi : seedIdeal C = ⊥) (k : Bool) :
    surfaceH (projected k C) ≤ surfaceH C :=
  div_le_div_of_nonneg_right (projected_mixed hp hd hi k jet_good S_good
    (mask_frame k 88024 28896) (mask_carry_S k)) (by norm_num)
end Iris71.Geo
end
end
end

section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisPlaneSwitch -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Physical Iris71.Height
open Koala7014.Bezout4Cap (Cap4 Chamber4)
open MvPolynomial (aeval)
def flatCaps (k : Bool) (d w : ℕ) : Cap4 :=
  (d,if k then w else 0,0,if k then w else 0)
variable {C J : Ideal R} {k : Bool} {d w : ℕ}
theorem flat_chamber (k : Bool) (hd : w ≤ d) : Chamber4 (flatCaps k d w) := by
  cases k <;> simp [flatCaps,Chamber4,hd]
variable {E : Type} [Field E] [Algebra Ω E] [Algebra (Generic 1) E]
variable [IsScalarTower Ω (Generic 1) E] {f : R →ₐ[Ω] E}
theorem flat_monomial (f : R →ₐ[Ω] E) {a b : ℕ}
    (hd : a+b ≤ d) (hw : b ≤ if k then w else 0) :
    f (MvPolynomial.X 0^a * MvPolynomial.X 1^b) ∈
      space (Generic 1) (jet f (pick (flatCaps k d w))) (Quartz71.Census.Slice (flatCaps k d w)) := by
  let u : Fin 3 →₀ ℕ := Finsupp.single 0 a + Finsupp.single 1 b
  apply subset_span
  refine ⟨u,?_,?_⟩
  · change u 2 ≤ 0 ∧ u 1+u 2 ≤ _ ∧ u 1+2*u 2 ≤ _ ∧ u 0+u 1+u 2 ≤ _
    simp [u,flatCaps,hd,hw]
  have hv : jet f (pick (flatCaps k d w)) 1^b = f (MvPolynomial.X 1)^b := by
    by_cases hh : 1 ≤ if k then w else 0
    · simp [jet,pick,flatCaps,hh]
    rw [show b = 0 by omega,pow_zero,pow_zero]
  rw [value,show u 0 = a by simp [u],show u 1 = b by simp [u],
    show u 2 = 0 by simp [u],hv,pow_zero,mul_one,map_mul,map_pow,map_pow]
  rfl
theorem flat_le (f : R →ₐ[Ω] E) (k : Bool) (d w : ℕ) :
    lifted (f.comp (mask k)) d w ≤
      space (Generic 1) (jet f (pick (flatCaps k d w))) (Quartz71.Census.Slice (flatCaps k d w)) := by
  rw [lifted,frame,boxSpace,MvPolynomial.restrictSupport_eq_span,change_span]
  apply span_le.mpr
  rintro _ ⟨_,⟨m,hm,rfl⟩,rfl⟩
  rw [AlgHom.comp_apply]
  rcases mask_monomial k m hm with hh|⟨a,b,hd,hw,he⟩
  · rw [hh,map_zero];exact zero_mem _
  rw [he]
  exact flat_monomial f hd hw
theorem eval_subspace {A : Submodule (Generic 1) E} {v : Fin 3 → E}
    (hf : ∀ x, f x ∈ A) (hv : ∀ i, ∃ a, f a = v i)
    (q : MvPolynomial (Fin 3) (Generic 1)) : aeval v q ∈ A := by
  have hh (p : MvPolynomial (Fin 3) (Generic 1)) (x : R) : aeval v p * f x ∈ A := by
    induction p using MvPolynomial.induction_on generalizing x with
    | C c =>
      rw [MvPolynomial.aeval_C,← Algebra.smul_def];exact A.smul_mem _ (hf _)
    | add p r hp hr =>
      rw [map_add,add_mul];exact A.add_mem (hp x) (hr x)
    | mul_X p i hp =>
      obtain ⟨a,ha⟩ := hv i
      rw [map_mul,MvPolynomial.aeval_X,mul_assoc,← ha,← map_mul]
      exact hp _
  simpa only [map_one,mul_one] using hh q 1
variable [Module.Finite (Generic 1) E]
variable {E' : Type} [Field E'] [Algebra Ω E'] [Algebra (Generic 1) E']
variable [IsScalarTower Ω (Generic 1) E'] {g : R →ₐ[Ω] E'}
theorem Fibre.flat_span (hf : Fibre J f) (hg : Fibre (projected k J) g)
    (hs : lifted g d w = ⊤) :
    ∀ q, aeval (R:=Generic 1) (jet f (pick (flatCaps k d w))) q ∈
      space (Generic 1) (jet f (pick (flatCaps k d w))) (Quartz71.Census.Slice (flatCaps k d w)) := by
  let φ := f.comp (mask k)
  have hh (x : R) : g x = 0 ↔ φ x = 0 := by
    rw [← hg.vanish,projected,Ideal.mem_comap,hf.vanish];rfl
  have hy (i : Fin 1) : g (seedPoly slotsS Ω i) =
      algebraMap (Generic 1) E' (coeffMap Ω (Fin 1) (MvPolynomial.X i)) := by
    rw [Subsingleton.elim i (0:Fin 1)]
    exact hg.seed
  have hv (i : Fin 1) (y : E) (hy : y ∈ lifted φ d w) : φ (seedPoly slotsS Ω i)*y ∈ lifted φ d w := by
    rw [Subsingleton.elim i (0:Fin 1)]
    change f (mask k (MvPolynomial.X 3)) * y ∈ lifted φ d w
    rw [mask_S,hf.seed,← Algebra.smul_def]
    exact smul_mem _ _ hy
  have hm (x : R) : φ x ∈ lifted φ d w :=
    transfer hy hh hv (A:=(frame d w:Set R)) (fun _ h => change_mem (Generic 1) φ h)
      (hs.ge mem_top)
  intro q
  apply flat_le f k d w
  apply eval_subspace hm _ q
  intro i
  fin_cases i
  · exact ⟨MvPolynomial.X 0,by simp [φ,mask,jet]⟩
  · by_cases ht : 1 ≤ if k then w else 0
    · have he : k = true := by cases k; exact (Nat.not_succ_le_zero 0 ht).elim; rfl
      subst k
      have h₁ : 1 ≤ w := ht
      exact ⟨MvPolynomial.X 1,by simp [φ,mask,jet,pick,flatCaps,h₁]⟩
    exact ⟨0,by simp [jet,pick,flatCaps,ht]⟩
  exact ⟨0,by simp [jet,pick,flatCaps]⟩
end Iris71.Geo
end
end

/- IrisPlanePayment -/
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Dual
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Koala7014.Bezout4Cap (Cap4 Chamber4)
variable {C J : Ideal R} {P : Phase} {b : K} {G : Decoders} {Γ t : Finset K}
variable {k : Bool} {h d w : ℕ} {D : ℚ}
section Curve
variable {E : Type} [Field E] [Algebra Ω E] [Algebra (Generic 1) E]
variable [IsScalarTower Ω (Generic 1) E] [Module.Finite (Generic 1) E] {f : R →ₐ[Ω] E}
variable {E' : Type} [Field E'] [Algebra Ω E'] [Algebra (Generic 1) E']
variable [IsScalarTower Ω (Generic 1) E'] {g : R →ₐ[Ω] E'}
theorem Fibre.flat_price (hf : Fibre J f) (hd : dim J ≤ 1) (hu : Nonconstant J 0)
    (hz : On G b J Γ) (pk : Packet G b t h) (ht : Tuning P h) (hΓ : Γ ⊆ t)
    (hn : lineN J < p7000) (hp : 1 ≤ d) (hD : (d:ℚ) ≤ D) (hw : 88024*(w:ℚ) ≤ 28896*D)
    (hg : Fibre (projected k J) g) (hspan : lifted g d w = ⊤) :
    reciprocal (P.L*D) * Γ.card ≤ D*lineH J := by
  have h₀ := (Nat.cast_nonneg _).trans hD
  let n := max d w
  have hx : (n:ℚ) ≤ D := by
    rw [show n = max d w from rfl,Nat.cast_max]
    exact max_le hD (by linarith only [hw,h₀])
  have hs : lifted g n w = ⊤ :=
    top_unique (hspan.ge.trans (lifted_order (le_max_left _ _) le_rfl))
  have hw' : 88024*((if k then w else 0:ℕ) : ℚ) ≤ 28896*D := by
    split
    · exact hw
    simp only [Nat.cast_zero,mul_zero];positivity
  apply le_trans _ (mixed_frame_line hd hx hw')
  have hh : Chamber4 (flatCaps k n w) := flat_chamber k (le_max_right _ _)
  exact hf.weighted hd hu hz pk ht hΓ hn hh (hp.trans (le_max_left _ _))
    (ht.jet_lam hh.2.1 hx hw') (frame_good ..) (frame_value f (flatCaps k n w))
    (hf.flat_span hg hs)
end Curve
theorem Reading.flat (q : Reading (projected k C) D) (hp : C.IsPrime) (hd : dim C = 2)
    (hi : seedIdeal C = ⊥) (hH : surfaceJ C ≤ 3490000) (hn : surfaceN C < p7000)
    (hg : On G b C Γ) (pk : Packet G b t h) (ht : Tuning P h) (hΓ : Γ ⊆ t)
    (hL : P.L ≤ 72936) (hu : 101/100*D ≤ 3252) :
    (surfaceSheet C hd.le Γ.card).Span P (val 101000000*D) := by
  have hp' : (projected k C).IsPrime := hp.comap _
  have hd' := projected_dimension hp hd hi k
  have hi' := projected_seed hi k
  have hH' := (projected_J hp hd hi k).trans hH
  apply via_surface hp' hd' hi'
  intro E₀ _ _ _ _ _ f₀ hf₀
  obtain ⟨d,w,h₁,hD,hw,hz⟩ := q.basis E₀ f₀ hf₀
  rw [show val 101000000 = 101/100 by norm_num [val,Certificate.rat,unit]]
  have h₀ := (Nat.cast_nonneg d).trans hD
  apply sheet_span hd.le hL (by positivity) hu
  apply graph_aggregate hp hd hi hn hg pk ht hΓ (reciprocal_nn _) _ le_rfl
  · intro J hj hdJ hl hm hs hv hn' Γ' hsub hg'
    apply via_line hj hdJ hs
    intro E _ _ _ _ _ f hf
    have hj' : (projected k J).IsPrime := hj.comap _
    have hdJ' := projected_line hj hdJ hs k
    have hs' := projected_varies hs k
    apply via_line hj' hdJ' hs'
    intro F _ _ _ _ _ g hgp
    have hm' := projected_graph hm k
    rw [hgp.vanish,pEquation,map_sub,map_pow,sub_eq_zero] at hm'
    have hl' : projected k C ≤ projected k J := Ideal.comap_mono hl
    obtain ⟨d',w',he,hD',hw',hz'⟩ := hf₀.padded (δ:=101/100) (Or.inl rfl) hp' hd' hi' hz hD hw hH' hgp hj' hdJ' hs' hl' hm'
    exact (hf.flat_price hdJ.le hv hg' pk ht (hsub.trans hΓ) hn' (h₁.trans he) hD' hw' hgp hz').trans
      (le_add_of_nonneg_right (mul_nonneg (reciprocal_nn _) (lineN_nn hdJ.le)))
  have he : (1:ℚ) ≤ d := by exact_mod_cast h₁
  have hv : reciprocal (P.L*(101/100*D)) ≤ 10/89 := min_le_left _ _
  linarith only [hv,he,hD]
end Iris71.Geo
end
end

/- IrisGeoPlaneBasis -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Dual
open MvPolynomial (aeval)
open scoped Polynomial.Bivariate
variable {C : Ideal R} {k : Bool} {D : ℚ}
variable {E : Type} [Field E] [Algebra Ω E] [Algebra (Generic 2) E]
variable [IsScalarTower Ω (Generic 2) E] {f : R →ₐ[Ω] E}
theorem Fibre2.adjoin_pair (hf : Fibre2 (projected k C) f) :
    Algebra.adjoin (Generic 2) ({f (MvPolynomial.X 0),f (MvPolynomial.X 1)} : Set E) = ⊤ := by
  have hz : f (MvPolynomial.X 2) = 0 := by
    rw [← hf.vanish,projected,Ideal.mem_comap,mask,MvPolynomial.aeval_X]
    exact C.zero_mem
  apply top_unique
  intro x _
  obtain ⟨q,rfl⟩ := hf.full x
  have hm : aeval ![f (MvPolynomial.X 0),f (MvPolynomial.X 1),f (MvPolynomial.X 2)] q ∈
      Algebra.adjoin (Generic 2) (Set.range ![f (MvPolynomial.X 0),f (MvPolynomial.X 1),
        f (MvPolynomial.X 2)]) := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨q,rfl⟩
  refine Algebra.adjoin_le (s:=Set.range ![f (MvPolynomial.X 0),f (MvPolynomial.X 1),
    f (MvPolynomial.X 2)]) ?_ hm
  rintro _ ⟨i,rfl⟩
  fin_cases i
  · exact Algebra.subset_adjoin (by simp)
  · exact Algebra.subset_adjoin (by simp)
  · rw [hz];exact zero_mem _
theorem Fibre2.adjoin_value (hf : Fibre2 (projected false C) f) :
    Algebra.adjoin (Generic 2) ({f (MvPolynomial.X 0)} : Set E) = ⊤ := by
  have hz : f (MvPolynomial.X 1) = 0 := by
    rw [← hf.vanish,projected,Ideal.mem_comap,mask,MvPolynomial.aeval_X]
    exact C.zero_mem
  apply top_unique
  rw [← hf.adjoin_pair,hz]
  apply Algebra.adjoin_le
  rintro _ (rfl|hx)
  · exact Algebra.subset_adjoin rfl
  rw [Set.mem_singleton_iff] at hx
  rw [hx];exact zero_mem _
theorem plane_in {d w : ℕ} (f : R →ₐ[Ω] E) :
    Plane.support (Generic 2) (f (MvPolynomial.X 0)) (f (MvPolynomial.X 1)) d w ≤
      span (Generic 2) (f '' (frame (max 1 d) w : Set R)) := by
  apply span_le.mpr
  rintro _ ⟨i,j,hd,hw,rfl⟩
  apply subset_span
  refine ⟨MvPolynomial.X 0^i*MvPolynomial.X 1^j,?_,by simp⟩
  simpa only [pow_zero,mul_one] using!
    frame_mem (d:=max 1 d) (w:=w) (a:=i) (b:=j) (c:=0) (by omega) (by omega)
theorem reading_plane (hD : 1 ≤ D)
    (h : ∀ (E : Type) [Field E] [Algebra Ω E] [Algebra (Generic 2) E]
      [IsScalarTower Ω (Generic 2) E] [Module.Finite (Generic 2) E]
      (f : R →ₐ[Ω] E), Fibre2 (projected k C) f → ∃ l w : ℕ, (l:ℚ) ≤ D ∧
        (w:ℚ) ≤ θ*D ∧ Plane.support (Generic 2) (f (MvPolynomial.X 0)) (f (MvPolynomial.X 1)) l w = ⊤) :
    Reading (projected k C) D := by
  constructor
  intro E _ _ _ _ _ f hf
  obtain ⟨l,w,hl,hw,he⟩ := h E f hf
  refine ⟨max 1 l,w,le_max_left _ _,?_,?_,top_unique (he.ge.trans (plane_in f))⟩
  · rw [Nat.cast_max,Nat.cast_one]
    exact max_le hD hl
  unfold θ at hw
  linarith only [hw]
theorem reading_value (hD : 1 ≤ D) (hn : surfaceN (projected false C) ≤ D+1) :
    Reading (projected false C) D := by
  apply reading_plane hD
  intro E _ _ _ _ _ f hf
  have hh : finrank (Generic 2) E ≤ ⌊D⌋₊+1 := by
    rw [hf.degree] at hn
    have h₂ := Nat.lt_floor_add_one D
    have h₃ : (finrank (Generic 2) E:ℚ) < (⌊D⌋₊:ℚ)+2 := by linarith only [hn,h₂]
    have : finrank (Generic 2) E < ⌊D⌋₊+2 := by exact_mod_cast h₃
    omega
  have hd : 0 ≤ D := by linarith only [hD]
  refine ⟨⌊D⌋₊,0,Nat.floor_le hd,?_,Plane.scalar_span hf.adjoin_value hh _ _⟩
  rw [Nat.cast_zero];exact mul_nonneg θ_pos.le hd
end Iris71.Geo
end
end

/- IrisPlaneGeneric -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry
open MvPolynomial (aeval degreeOf)
open Plane (insertUV takeUV)
variable {C Z₀ : Ideal R} {F : R} {d : ℕ}
def localPlane (F : R) : Polynomial (Polynomial (Generic 2)) :=
  takeUV (Generic 2) (generic slots Ω F)
theorem free_generic (h : degreeOf 2 F = 0) : degreeOf 2 (generic slots Ω F) = 0 := by
  rw [MvPolynomial.degreeOf_eq_sup]
  change wt (fun m => m 2) (generic slots Ω F) = 0
  rw [wt_generic]
  rw [MvPolynomial.degreeOf_eq_sup] at h
  exact h
theorem local_total (h : degreeOf 2 F = 0) : Plane.total (localPlane F) = planeX F := by
  rw [localPlane,Plane.uv_total (free_generic h),wt_generic]
  rfl
theorem local_vertical (h : degreeOf 2 F = 0) : (localPlane F).natDegree = planeY F := by
  rw [localPlane,Plane.uv_vert (free_generic h),MvPolynomial.degreeOf_eq_sup]
  change wt (fun m => m 1) (generic slots Ω F) = planeY F
  rw [wt_generic,planeY,MvPolynomial.degreeOf_eq_sup]
  rfl
theorem local_prime (hp : Prime F) (hf : F ∈ C) (hi : seedIdeal C = ⊥)
    (hw : degreeOf 2 F = 0) : Prime (localPlane F) := by
  have hh : Ideal.span {F} ≤ C := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hf)
  have hs : independent slots (Ideal.span {F}) := by
    apply bot_unique
    exact (Ideal.comap_mono hh).trans (show C.comap Cut.st = ⊥ from independent_slots hi).le
  have hm := (generic_prime slots ((Ideal.span_singleton_prime hp.ne_zero).mpr hp) hs).1
  rw [Ideal.map_span,Set.image_singleton] at hm
  have hn := (map_ne_zero_iff _ (generic_injective slots Ω)).mpr hp.ne_zero
  exact Plane.take_prime (free_generic hw) ((Ideal.span_singleton_prime hn).mp hm)
theorem free_mask (hw : degreeOf 2 F = 0) : mask true F = F := by
  let i := AlgHom.id Ω R
  apply MvPolynomial.hom_congr_vars (f₁:=(mask true).toRingHom) (f₂:=i.toRingHom) (p₁:=F) _ _ rfl
  · ext c : 1
    exact ((mask true).commutes c).trans (i.commutes c).symm
  intro j hj _
  change mask true (MvPolynomial.X j) = MvPolynomial.X j
  rw [mask,MvPolynomial.aeval_X]
  fin_cases j
  · rfl
  · rfl
  · exact (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hj hw).elim
  · rfl
  · rfl
variable {E : Type} [Field E] [Algebra Ω E] [Algebra (Generic 2) E]
variable [IsScalarTower Ω (Generic 2) E] {f : R →ₐ[Ω] E}
def readGeneric (f : R →ₐ[Ω] E) : Plane.Triple (Generic 2) →ₐ[Generic 2] E :=
  aeval ![f (MvPolynomial.X 0),f (MvPolynomial.X 1),f (MvPolynomial.X 2)]
theorem Fibre2.read (hf : Fibre2 C f) (F : R) : readGeneric f (generic slots Ω F) = f F := by
  have he : ((readGeneric f).restrictScalars Ω).comp (generic slots Ω) = f := by
    ext i
    rw [AlgHom.comp_apply]
    obtain ⟨j,rfl⟩ := slots.surjective i
    cases j with
    | inl j =>
      change readGeneric f (generic slots Ω _) = _
      rw [generic_left,readGeneric,MvPolynomial.aeval_X]
      fin_cases j <;> rfl
    | inr j =>
      change readGeneric f (generic slots Ω (seedPoly slots Ω j)) = _
      rw [generic_right,AlgHom.commutes]
      exact (hf.seed j).symm
  exact DFunLike.congr_fun he F
theorem Fibre2.local_mem (hf : Fibre2 C f) (hF : F ∈ C)
    (hw : degreeOf 2 F = 0) :
    Polynomial.aevalAeval (f (MvPolynomial.X 0)) (f (MvPolynomial.X 1)) (localPlane F) = 0 := by
  have he : (readGeneric f).comp (insertUV (Generic 2)) =
      Polynomial.aevalAeval (f (MvPolynomial.X 0)) (f (MvPolynomial.X 1)) := by
    apply (Polynomial.aevalAevalEquiv (Generic 2) E).symm.injective
    simp only [Polynomial.aevalAevalEquiv_symm_apply,AlgHom.comp_apply,insertUV,
      Polynomial.aevalAeval_X,Polynomial.aevalAeval_Y,readGeneric,MvPolynomial.aeval_X]
    rfl
  rw [← he,AlgHom.comp_apply,localPlane,Plane.insert_take (free_generic hw),hf.read,← hf.vanish]
  exact hF
theorem Fibre2.local_zero (hf : Fibre2 (projected true C) f) (hF : F ∈ C)
    (hw : degreeOf 2 F = 0) :
    Polynomial.aevalAeval (f (MvPolynomial.X 0)) (f (MvPolynomial.X 1)) (localPlane F) = 0 := by
  apply hf.local_mem _ hw
  rwa [projected,Ideal.mem_comap,free_mask hw]
end Iris71.Geo
end
end

/- IrisGeoPlaneRead -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Dual
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {C : Ideal R} {F : R} {P : Phase} {b : K} {G : Decoders} {Γ t : Finset K}
variable {h : ℕ} {D : ℚ}
theorem plane_reading (hi : seedIdeal C = ⊥) (hp : Prime F) (hF : F ∈ C)
    (hw : MvPolynomial.degreeOf 2 F = 0) (hy : 0 < planeY F)
    (hr : Plane.Room θ (planeX F) (planeY F) (surfaceN (projected true C)) D) :
    Reading (projected true C) D := by
  have hp' := local_prime hp hF hi hw
  have hy' : 0 < (localPlane F).natDegree := by rwa [local_vertical hw]
  have hx : (1:ℚ) ≤ planeX F := by
    have h₁ : 1 ≤ Plane.total (localPlane F) := hy'.trans_le (Plane.vertical_le_total _)
    rw [local_total hw] at h₁
    exact_mod_cast h₁
  apply reading_plane (hx.trans hr.horizontal)
  intro E _ _ _ _ _ f hf
  rw [← local_total hw,← local_vertical hw,hf.degree] at hr
  exact hr.span hp' (hf.local_zero hF hw) hy' hf.adjoin_pair
structure Panel (C : Ideal R) (P : Phase) (G : Decoders) (b : K) (Γ : Finset K) : Prop where
  prime : C.IsPrime
  size : dim C = 2
  seeds : seedIdeal C = ⊥
  reverse : surfaceJ C ≤ 3490000
  small : surfaceN C < p7000
  samples : On G b C Γ
  packet : ∃ t h, Packet G b t h ∧ Tuning P h ∧ Γ ⊆ t
  weight : P.L ≤ 72936
  baseline : (surfaceSheet C size.le Γ.card).Span P 3252
theorem Panel.flat (a : Panel C P G b Γ) {k : Bool} (qr : Reading (projected k C) D) :
    (surfaceSheet C a.size.le Γ.card).Span P (val 101000000*D) := by
  obtain ⟨t,h,pk,ht,hΓ⟩ := a.packet
  rcases le_total (101/100*D) 3252 with hu|hu
  · exact qr.flat a.prime a.size a.seeds a.reverse a.small a.samples pk ht hΓ a.weight hu
  apply a.baseline.mono
  rwa [show val 101000000 = 101/100 by norm_num [val,Certificate.rat,unit]]
theorem Panel.reads (a : Panel C P G b Γ) (hp : Prime F) (hF : F ∈ C)
    (hw : MvPolynomial.degreeOf 2 F = 0) (hy : 0 < planeY F) :
    (surfaceSheet C a.size.le Γ.card).Reads P (planeX F) (planeY F)
      (surfaceN (projected true C)) := fun _ hr =>
  a.flat (plane_reading a.seeds hp hF hw hy hr)
theorem Panel.scalar (a : Panel C P G b Γ) (hD : 1 ≤ D)
    (hn : surfaceN (projected false C) ≤ D+1) :
    (surfaceSheet C a.size.le Γ.card).Span P (val 101000000*D) :=
  a.flat (reading_value hD hn)
end Iris71.Geo
end
end

/- IrisDualDegree -/
section
namespace Iris71.Dual
def graphCostN (g h : ℕ) :=
  timesUp 216123 (timesUp g g)+timesUp 4387 (timesUp h h)+timesUp 359 (timesUp g h)
def invDegreeN (g r v : ℕ) :=
  max (jetDegreeN g) (max (overUp (2*unit) r) (timesUp 182300000 g+overUp (unit+v) (2*r)))
def Phase.lowRateN (P : Phase) (g : ℕ) :=
  «over» (6813*reciprocalN (P.L₀*lowDegreeN g)) (lowDegreeN g)
def Phase.properRateN (P : Phase) (g : ℕ) :=
  «over» (37247*reciprocalN (P.L₂*g)) (areaCostN g)
theorem timesUp₂ (a b c : ℕ) : val a * (val b * val c) ≤ val (timesUp a (timesUp b c)) :=
  (mul_le_mul_of_nonneg_left (le_timesUp _ _) (val_nn _)).trans (le_timesUp _ _)
theorem lowDegreeN_bound (g : ℕ) : lowDegree (val g) ≤ val (lowDegreeN g) := by
  unfold lowDegree lowDegreeN
  rw [val_max,val_whole]
  exact max_le_max (by norm_num) (le_timesUp _ _)
theorem jetDegreeN_bound (g : ℕ) : jetDegree (val g) ≤ val (jetDegreeN g) := le_timesUp _ _
theorem jetDegree_pos {x : ℚ} (hx : 0 < x) : 0 < jetDegree x :=
  mul_pos (val_pos (by decide)) hx
theorem lowDegree_pos (x : ℚ) : 0 < lowDegree x :=
  lt_of_lt_of_le (by norm_num : (0:ℚ) < 10) (le_max_left _ _)
theorem areaCostN_bound (g : ℕ) : areaCost (val g) ≤ val (areaCostN g) := by
  unfold areaCost areaCostN
  rw [val_max,val_add,val_whole,sq]
  exact max_le_max (le_timesUp _ _) (add_le_add (timesUp₂ _ _ _) (by norm_num))
theorem graphCostN_bound (g h : ℕ) :
    graphCost (val g) (val h) ≤ val (graphCostN g h) := by
  unfold graphCost graphCostN
  rw [val_add,val_add,sq,sq,mul_assoc]
  exact add_le_add (add_le_add (timesUp₂ _ _ _) (timesUp₂ _ _ _)) (timesUp₂ _ _ _)
theorem invDegreeN_bound (g v : ℕ) {r : ℕ} (hr : 0 < r) :
    invDegree (val g) (val r) (val v) ≤ val (invDegreeN g r v) := by
  unfold invDegree invDegreeN
  rw [val_max,val_max,val_add]
  refine max_le_max (jetDegreeN_bound _) (max_le_max ?_ (add_le_add (le_timesUp _ _) ?_))
  · have h := div_over (2*unit) hr
    rw [val_whole] at h
    norm_num at h
    exact h
  · have h := div_over (unit+v) (show 0 < 2*r by omega)
    rw [val_scale,val_add,val_unit] at h
    norm_num at h
    exact h
theorem Phase.lowRateN_bound (P : Phase) (g : ℕ) :
    val (P.lowRateN g) ≤ P.lowRate (val g) := by
  unfold lowRateN lowRate
  apply (le_div_iff₀ (lowDegree_pos _)).mpr
  apply le_trans (mul_le_mul_of_nonneg_left (lowDegreeN_bound g) (val_nn _))
  apply le_trans (over_le _ _)
  rw [val_scale]
  norm_num
  apply reciprocalN_le
  rw [val_scale]
  exact mul_le_mul_of_nonneg_left (lowDegreeN_bound g) (Nat.cast_nonneg _)
theorem Phase.properRateN_bound (P : Phase) (g : ℕ) :
    val (P.properRateN g) ≤ P.properRate (val g) := by
  have hh : 0 < areaCost (val g) := by
    apply lt_of_lt_of_le _ (le_max_right _ _)
    have := val_nn 1330000000
    positivity
  unfold properRateN properRate
  apply (le_div_iff₀ hh).mpr
  apply le_trans (mul_le_mul_of_nonneg_left (areaCostN_bound g) (val_nn _))
  apply le_trans (over_le _ _)
  rw [val_scale]
  norm_num
  apply reciprocalN_le
  exact (val_scale _ _).ge
theorem graphRateN_bound {g : ℕ} (h : ℕ) (hg : 0 < val g) :
    val («over» unit (graphCostN g h)) ≤ 1/graphCost (val g) (val h) := by
  have hh : 0 < graphCost (val g) (val h) := by
    unfold graphCost
    have h₀ := val_pos (show 0 < 216123 by decide)
    have h₁ := val_nn 4387
    have h₂ := val_nn 359
    have h₃ := val_nn h
    positivity
  apply (le_div_iff₀ hh).mpr
  apply le_trans (mul_le_mul_of_nonneg_left (graphCostN_bound g h) (val_nn _))
  exact (over_le _ _).trans_eq val_unit
end Iris71.Dual
end

/- IrisSheetLinked -/
section
namespace Iris71.Dual
open Plane
inductive Sheet.High (C : Sheet) (P : Phase) (z : Entry) : Prop where
  | scalar (hs : C.PlaneCharge P (val 101000000*(z.G/θ)) z.H)
  | plane {x y d t j : ℚ} (hp : Proper x y d t j)
      (hb : 2 ≤ y ∨ 4 ≤ x) (hg : curveFee θ x y d t ≤ z.G) (hr : C.Reads P x y j)
inductive Sheet.Low (C : Sheet) (P : Phase) (z : Entry) : Prop where
  | scalar (hs : C.PlaneCharge P (val 101000000*(z.G/θ)) z.H)
  | value {x d t j : ℚ} (hp : Proper x 1 d t j)
      (hx : x ≤ 6) (hg : curveFee θ x 1 d t ≤ z.G)
      (hr : C.Span P (val 101000000*j))
inductive Sheet.Large (C : Sheet) (P : Phase) (z : Entry) : Prop where
  | high (hs : C.High P z)
  | invariant {x y j t : ℚ} (hxy : y ≤ x) (hy : 1 ≤ y) (ht : 0 ≤ t)
      (ht' : t+x ≤ area x y) (hG : z.G = fee θ x y + θ*t/2)
      (hj : ∀ r, Active z r → j*r ≤ z.G) (hr : C.Reads P x y j)
variable {P : Phase} {z : Entry} {C : Sheet} {g r v E : ℚ}
theorem Sheet.High.charge (h : C.High P z) (hz : 0 < z.G) (hg : z.G ≤ g) :
    C.PlaneCharge P (val 101000000*jetDegree g) z.H := by
  cases h with
  | scalar hs =>
    apply hs.mono
    apply mul_le_mul_of_nonneg_left _ (val_nn _)
    apply (div_le_iff₀ θ_pos).mpr
    exact (hg.trans (jet_charge (hz.le.trans hg))).trans
      (mul_le_mul_of_nonneg_left slope.a_le (jetDegree_pos (hz.trans_le hg)).le)
  | plane hp hb hh hr =>
    exact (hr.proper hp hb (hh.trans hg)).charge
      (mul_pos (val_pos (by decide)) (jetDegree_pos (hz.trans_le hg)))
theorem Sheet.Low.charge (h : C.Low P z) (hz : 0 < z.G) (hg : z.G ≤ g) :
    C.PlaneCharge P (val 101000000*lowDegree g) z.H := by
  have h₁ := low_charge (hz.le.trans hg)
  cases h with
  | scalar hs =>
    apply hs.mono
    apply mul_le_mul_of_nonneg_left _ (val_nn _)
    exact (div_le_div_of_nonneg_right (by linarith only [hz,hg] : z.G ≤ 2*g) θ_pos.le).trans h₁
  | value hp hx hh hr =>
    have hj := hp.low_degree slope hx (hh.trans hg)
    exact (hr.mono (mul_le_mul_of_nonneg_left (hj.trans h₁) (val_nn _))).charge
      (mul_pos (val_pos (by decide)) (lowDegree_pos _))
theorem inv_pos {g : ℚ} (hg : 0 < g) (r v : ℚ) : 0 < invDegree g r v :=
  lt_of_lt_of_le (jetDegree_pos hg) (le_max_left _ _)
theorem Sheet.Large.charge (h : C.Large P z) (hz : 0 < z.G) (hg : z.G ≤ g)
    (hv : 0 ≤ v) (hv' : 1+val 119700000*g ≤ v^2) (ha : Active z r) :
    C.PlaneCharge P (val 101000000*invDegree g r v) z.H := by
  cases h with
  | high hs =>
    exact (hs.charge hz hg).mono (mul_le_mul_of_nonneg_left (le_max_left _ _) (val_nn _))
  | invariant hxy hy ht ht' hG hj hr =>
    exact (hr.invariant hxy hy ha.2.1 ht ht' hG (hj _ ha) hg hv hv').charge
      (mul_pos (val_pos (by decide)) (inv_pos (hz.trans_le hg) _ _))
variable {ι κ : Type*} {I : Finset ι} {J : Finset κ} {s : ι → Sheet} {l : κ → Curve}
theorem Allocation.high (h : Allocation P E z I J s l) (hf : Frame P E)
    (hc : Charged P z) (hz : 0 < z.G)
    (hs : ∀ i ∈ I, val 820000 < z.t → (s i).High P z) :
    ∀ g ≥ z.G, P.Projected z (fun _ => jetDegree g) := by
  intro g hg
  exact h.projected hf (by linarith only [hc.front,hz])
    (fun _ _ => jetDegree_pos (hz.trans_le hg)) (fun i hi _ ha => (hs i hi ha.1).charge hz hg)
theorem Allocation.low (h : Allocation P E z I J s l) (hf : Frame P E)
    (hc : Charged P z) (hz : 0 < z.G)
    (hs : ∀ i ∈ I, val 820000 < z.t → (s i).Low P z) :
    ∀ g ≥ z.G, P.Projected z (fun _ => lowDegree g) := by
  intro g hg
  exact h.projected hf (by linarith only [hc.front,hz])
    (fun _ _ => lowDegree_pos _) (fun i hi _ ha => (hs i hi ha.1).charge hz hg)
theorem Allocation.large (h : Allocation P E z I J s l) (hf : Frame P E)
    (hc : Charged P z) (hz : 0 < z.G)
    (hs : ∀ i ∈ I, val 820000 < z.t → (s i).Large P z) :
    P.LargePaid z := by
  intro g hg v hv hv'
  exact h.projected hf (by linarith only [hc.front,hz])
    (fun r _ => inv_pos (hz.trans_le hg) r v)
    (fun i hi _ ha => (hs i hi ha.1).charge hz hg hv hv' ha)
end Iris71.Dual
end

/- IrisGeoPlaneValue -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Dual
open MvPolynomial (degreeOf)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {C : Ideal R} {F : R} {P : Phase} {b : K} {G : Decoders} {Γ : Finset K} {g h : ℚ}
theorem free_value (hw : degreeOf 2 F = 0) (hy : planeY F = 0) : mask false F = F := by
  let i := AlgHom.id Ω R
  apply MvPolynomial.hom_congr_vars (f₁:=(mask false).toRingHom) (f₂:=i.toRingHom) (p₁:=F) _ _ rfl
  · ext c : 1
    exact ((mask false).commutes c).trans (i.commutes c).symm
  intro j hj _
  change mask false (MvPolynomial.X j) = MvPolynomial.X j
  rw [mask,MvPolynomial.aeval_X]
  fin_cases j
  · rfl
  · exact (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hj hy).elim
  · exact (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hj hw).elim
  · rfl
  · rfl
theorem scalar_rank {D E : Type} [Field D] [Field E] [Algebra D E] [Module.Finite D E]
    {x : E} {f : Polynomial D} (hg : Algebra.adjoin D ({x} : Set E) = ⊤) (hn : f ≠ 0)
    (he : Polynomial.aeval x f = 0) : finrank D E ≤ f.natDegree := by
  have h : IntermediateField.adjoin D ({x} : Set E) = ⊤ := by
    apply top_unique
    intro z _
    have hu : Algebra.adjoin D ({x} : Set E) ≤
        (IntermediateField.adjoin D ({x} : Set E)).toSubalgebra :=
      Algebra.adjoin_le (IntermediateField.subset_adjoin D _)
    rw [hg] at hu
    exact hu (show z ∈ (⊤ : Subalgebra D E) from trivial)
  have hh := Polynomial.natDegree_le_of_dvd (minpoly.dvd D x he) hn
  rwa [← IntermediateField.adjoin.finrank (IsIntegral.of_finite D x),h,
    IntermediateField.finrank_top'] at hh
theorem scalar_small (hp : C.IsPrime) (hd : dim C = 2) (hi : seedIdeal C = ⊥)
    (h : Prime F) (hm : F ∈ C) (hw : degreeOf 2 F = 0) (hy : planeY F = 0) :
    surfaceN (projected false C) ≤ planeX F := by
  have hn := (local_prime h hm hi hw).ne_zero
  have he := Polynomial.eq_C_of_natDegree_eq_zero ((local_vertical hw).trans hy)
  have hh : (localPlane F).coeff 0 ≠ 0 := by
    intro hz
    apply hn
    rw [he,hz,map_zero]
  have ht := Plane.coeff_total_le (local_total hw).le hh
  apply via_surface (show (projected false C).IsPrime from hp.comap _)
    (projected_dimension hp hd hi false) (projected_seed hi false)
  intro E _ _ _ _ _ f hf
  have hv := hf.local_mem (F:=F) (by rwa [projected,Ideal.mem_comap,free_value hw hy]) hw
  rw [he,Polynomial.aevalAeval_C] at hv
  rw [hf.degree]
  exact Nat.cast_le.mpr ((scalar_rank hf.adjoin_value hh hv).trans ht)
theorem Panel.scalar_charge (a : Panel C P G b Γ) (hp : Prime F) (hm : F ∈ C)
    (hw : degreeOf 2 F = 0) (hy : planeY F = 0) (hg : 1 ≤ g) (hx : θ * planeX F ≤ g) :
    (surfaceSheet C a.size.le Γ.card).PlaneCharge P (val 101000000*(g/θ)) h := by
  have h₁ : (planeX F:ℚ) ≤ g/θ := (le_div_iff₀ θ_pos).mpr (by rwa [mul_comm])
  have h₂ : 1 ≤ g/θ := (le_div_iff₀ θ_pos).mpr (by unfold θ;linarith only [hg])
  apply Sheet.scalar_charge (by linarith only [hg])
  apply a.scalar h₂
  exact (scalar_small a.prime a.size a.seeds hp hm hw hy).trans
    (h₁.trans (le_add_of_nonneg_right zero_le_one))
end Iris71.Geo
end
end

/- IrisGeoSlab -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height
open MvPolynomial (degreeOf)
local notation "u" => (MvPolynomial.X 0 : R)
local notation "v" => (MvPolynomial.X 1 : R)
local notation "w₂" => (MvPolynomial.X 2 : R)
variable {C : Ideal R} {F : R} {x y a b i j k : ℕ}
def slab (x y a b : ℕ) : System := axisU^(x-y) * frame 1 1^y * (S^a * T^b)
theorem slab_good (x y a b : ℕ) : Good (slab x y a b) :=
  ((axisU_good.pow _).mul ((frame_good _ _).pow _)).mul ((S_good.pow _).mul (T_good.pow _))
theorem five_term (m : Fin 5 →₀ ℕ) :
    MvPolynomial.monomial m (1:Ω) = u^(m 0)*v^(m 1)*w₂^(m 2)*
      (MvPolynomial.X 3^(m 3)*MvPolynomial.X 4^(m 4)) := by
  simp only [MvPolynomial.X_pow_eq_monomial,MvPolynomial.monomial_mul_monomial,one_mul]
  apply congrArg (fun m => MvPolynomial.monomial m (1:Ω))
  ext l
  fin_cases l <;> simp
theorem line_term (h : i+j ≤ y) : u^i*v^j ∈ (frame 1 1)^y := by
  have hu : u ∈ frame 1 1 := by
    simpa using frame_mem (d:=1) (w:=1) (a:=1) (b:=0) (c:=0) (by decide) (by decide)
  have hv : v ∈ frame 1 1 := by
    simpa using frame_mem (d:=1) (w:=1) (a:=0) (b:=1) (c:=0) (by decide) (by decide)
  apply power_increase (frame_good 1 1).1 h
  change u^i*v^j ∈ (frame 1 1)^(i+j)
  rw [pow_add]
  exact mul_mem_mul (pow_mem_pow _ hu _) (pow_mem_pow _ hv _)
theorem plane_term (h : i+j ≤ x) (hv : j ≤ y) : u^i*v^j ∈ axisU^(x-y) * (frame 1 1)^y := by
  let n := min i (x-y)
  rw [← Nat.add_sub_of_le (show n ≤ i from min_le_left _ _)]
  rw [pow_add,mul_assoc]
  exact mul_mem_mul (varied_mem u (min_le_right i (x-y))) (line_term (by unfold n;omega))
theorem slab_term (m : Fin 5 →₀ ℕ) (h : m 0+m 1 ≤ x) (hv : m 1 ≤ y)
    (hw : m 2 = 0) (hs : m 3 ≤ a) (ht : m 4 ≤ b) :
    MvPolynomial.monomial m (1:Ω) ∈ slab x y a b := by
  rw [five_term,hw,pow_zero,mul_one,slab,S_varied,T_varied]
  exact mul_mem_mul (plane_term h hv)
    (mul_mem_mul (varied_mem _ hs) (varied_mem _ ht))
theorem slab_mem (hd : planeX F ≤ x) (hv : planeY F ≤ y) (hw : degreeOf 2 F = 0)
    (hs : planeA F ≤ a) (ht : planeB F ≤ b) : F ∈ slab x y a b := by
  have h : MvPolynomial.restrictSupport Ω (F.support : Set (Fin 5 →₀ ℕ)) ≤ slab x y a b := by
    rw [MvPolynomial.restrictSupport_eq_span]
    apply span_le.mpr
    rintro _ ⟨m,hm,rfl⟩
    have hh : m 0 + m 1 + m 2 ≤ x := (Finset.le_sup (f:=jetF slots) hm).trans hd
    exact slab_term m (by omega) (MvPolynomial.degreeOf_le_iff.mp hv _ hm)
      (Nat.eq_zero_of_le_zero (MvPolynomial.degreeOf_le_iff.mp hw.le _ hm))
      (MvPolynomial.degreeOf_le_iff.mp hs _ hm) (MvPolynomial.degreeOf_le_iff.mp ht _ hm)
  exact h ((MvPolynomial.mem_restrictSupport_iff Ω).mpr (fun _ hx => hx))
theorem slab_mixed {l : List System} (hl : ProperList l) (hd : dim C ≤ l.length+1)
    (hxy : y ≤ x) (a b : ℕ) :
    mixed C (slab x y a b :: l) =
      ((x:ℚ)-y)*mixed C (axisU::l) + y*mixed C (frame 1 1::l) +
        (a*mixed C (S::l) + b*mixed C (T::l)) := by
  rw [slab,mixed_mul hl hd ((axisU_good.pow _).mul ((frame_good _ _).pow _))
      ((S_good.pow _).mul (T_good.pow _)),
    mixed_mul hl hd (axisU_good.pow _) ((frame_good _ _).pow _),
    mixed_mul hl hd (S_good.pow _) (T_good.pow _),mixed_pow hl hd axisU_good,
    mixed_pow hl hd (frame_good _ _),mixed_pow hl hd S_good,mixed_pow hl hd T_good,
    Nat.cast_sub hxy]
end Iris71.Geo
end
end

/- IrisGeoPair -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height
local notation "u" => (MvPolynomial.X 0 : R)
local notation "v" => (MvPolynomial.X 1 : R)
local notation "w₂" => (MvPolynomial.X 2 : R)
variable {Z₀ : Ideal R} {F : R} {x y a b i j k : ℕ}
theorem junior_term (m : Fin 5 →₀ ℕ) (hm : m ∈ box slots x y ![0,0]) :
    MvPolynomial.monomial m (1:Ω) = u^(m 0)*v^(m 1)*w₂^(m 2) := by
  have h₃ : m 3 = 0 := Nat.eq_zero_of_le_zero (hm.2.2 0)
  have h₄ : m 4 = 0 := Nat.eq_zero_of_le_zero (hm.2.2 1)
  simp only [five_term,h₃,h₄,pow_zero,mul_one]
theorem pair_plane : (frame 1 1)^2 ≤ frame 2 2 := by
  rw [sq]
  apply Submodule.mul_le.mpr
  intro f hf g hg
  exact box_incl slots (le_refl (1+1)) (le_refl (1+1)) (by intro i;fin_cases i <;>simp)
    (box_mul slots hf hg)
theorem pair_w : axisU * varied Ω w₂ ≤ frame 2 2 := by
  apply Submodule.mul_le.mpr
  intro f hf g hg
  have hw : varied Ω w₂ ≤ frame 1 2 := by
    apply span_le.mpr
    rintro _ (rfl|hh)
    · exact (frame_good _ _).1
    rw [Set.mem_singleton_iff] at hh
    rw [hh]
    simpa using frame_mem (d:=1) (w:=2) (a:=0) (b:=0) (c:=1) (by decide) (by decide)
  exact box_incl slots (le_refl (1+1)) (le_refl (0+2)) (by intro i;fin_cases i <;>simp)
    (box_mul slots (axisU_in hf) (hw hg))
theorem pair_eq : frame 2 2 = (frame 1 1)^2 ⊔ axisU * varied Ω w₂ := by
  apply le_antisymm _ (sup_le pair_plane pair_w)
  rw [frame,boxSpace,MvPolynomial.restrictSupport_eq_span]
  apply span_le.mpr
  rintro _ ⟨m,hm,rfl⟩
  simp only [junior_term m hm]
  have hd : m 0 + m 1 + m 2 ≤ 2 := hm.1
  have hi : m 1 + 2*m 2 ≤ 2 := hm.2.1
  by_cases h : m 2 = 0
  · rw [h,pow_zero,mul_one]
    exact Submodule.mem_sup_left (line_term (by omega))
  rw [show m 2 = 1 by omega,show m 1 = 0 by omega,pow_zero,pow_one,mul_one]
  have hu := varied_mem (k:=Ω) u (show m 0 ≤ 1 by omega)
  rw [pow_one] at hu
  exact Submodule.mem_sup_right (mul_mem_mul hu (varied_var _))
theorem split_term (ht : i+j+k ≤ x) (hv : j+2*k ≤ y) :
    u^i*v^j*w₂^k ∈ axisU^(x-y) * frame y y := by
  let n := min i (x-y)
  rw [← Nat.add_sub_of_le (show n ≤ i from min_le_left _ _),pow_add,mul_assoc (u^n) (u^(i-n)) (v^j),mul_assoc]
  exact mul_mem_mul (varied_mem u (min_le_right i (x-y))) (frame_mem (d:=y) (a:=i-n) (b:=j) (c:=k) (by unfold n;omega) hv)
theorem frame_split (h : y ≤ x) : frame x y = axisU^(x-y) * frame y y := by
  apply le_antisymm
  · rw [frame,boxSpace,MvPolynomial.restrictSupport_eq_span]
    apply span_le.mpr
    rintro _ ⟨m,hm,rfl⟩
    simp only [junior_term m hm]
    exact split_term hm.1 hm.2.1
  apply Submodule.mul_le.mpr
  intro f hf g hg
  have hh := box_mul slots (box_pow slots (axisU_cap _ hf)) hg
  exact box_incl slots (by omega) (by omega) (by intro i;fin_cases i <;>simp) hh
theorem pair_pow (n : ℕ) : (frame 2 2)^n = frame (n*2) (n*2) := by
  have he : (fun i => n*(![0,0] : Fin 2 → ℕ) i) = ![0,0] := by
    funext i
    fin_cases i <;> simp
  unfold frame
  change (boxSpace slots Ω 2 (2*1) ![0,0])^n = _
  rw [box_power_eq slots (m:=1) (by decide),he]
theorem jet_split_gen (n k : ℕ) (h : n*2 ≤ k) :
    frame k (n*2) = axisU^(k-n*2) * (frame 2 2)^n := by
  rw [pair_pow,frame_split h]
theorem jet_mixed_gen {l : List System} (hl : ProperList l) (hd : dim Z₀ ≤ l.length+1)
    (n k : ℕ) (h : n*2 ≤ k) :
    mixed Z₀ (frame k (n*2)::l) =
      (↑(k-n*2):ℚ)*mixed Z₀ (axisU::l) + (n:ℚ)*mixed Z₀ (frame 2 2::l) := by
  rw [jet_split_gen n k h,mixed_mul hl hd (axisU_good.pow _) ((frame_good _ _).pow _),
    mixed_pow hl hd axisU_good,mixed_pow hl hd (frame_good _ _)]
theorem jet_mixed {l : List System} (hl : ProperList l) (hd : dim Z₀ ≤ l.length+1) :
    mixed Z₀ («Y»::l) =
      59128*mixed Z₀ (axisU::l) + 14448*mixed Z₀ (frame 2 2::l) := by
  simpa only [show 88024-14448*2 = 59128 by decide, Nat.cast_ofNat] using!
    jet_mixed_gen hl hd 14448 88024 (by decide)
theorem jet_index {l : List System} (hl : ProperList l) (hd : dim Z₀ ≤ l.length+1) :
    2*mixed Z₀ (frame 1 1::l) ≤ mixed Z₀ (frame 2 2::l) := by
  have hh := mixed_mono hl hd ((frame_good _ _).pow _) (frame_good _ _) pair_plane
  rw [mixed_pow hl hd (frame_good _ _),Nat.cast_ofNat] at hh
  exact hh
end Iris71.Geo
end
end

/- IrisGeoSeeds -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height
variable {Z₀ C : Ideal R} {A : System} {F : R}
theorem seeds_proper : ProperList [S,T] :=
  (show ProperList [T] by simpa [ProperList] using T_good).cons S_good
theorem mixed_seed (hp : Z₀.IsPrime) (hd : dim Z₀ = 3) (hi : seedIdeal Z₀ = ⊥)
    (hA : Good A) : mixed Z₀ [A,S,T] =
      mixed (Z₀.map (generic slots Ω)) [liftSystem (Generic 2) (generic slots Ω) A] := by
  rw [mixed_perm (seeds_proper.cons hA) hd.le (show [A,S,T].Perm [S,T,A] from
    (List.Perm.swap S A [T]).trans ((List.Perm.swap T A []).cons S)),
    mixed_slots hp hi (l:=[A]) (by simpa [ProperList] using hA) (by simp [hd])]
  rfl
theorem seed_null (hp : Z₀.IsPrime) (hd : dim Z₀ = 3) (hi : seedIdeal Z₀ = ⊥)
    (i : Fin 2) : mixed Z₀ [varied Ω (seedPoly slots Ω i),S,T] = 0 := by
  let : Infinite (Generic 2) := Infinite.of_injective _ (algebraMap Ω (Generic 2)).injective
  have hJ := generic_dimension slots hp (independent_slots hi)
  rw [Fintype.card_fin,hd] at hJ
  have he := mixed_pow (l:=[]) (by simp [ProperList])
    (show dim (Z₀.map (generic slots Ω)) ≤ 1 by omega)
    (standard_good (Fin 3) (Generic 2)) 0
  rw [pow_zero,Nat.cast_zero,zero_mul] at he
  rw [mixed_seed hp hd hi (varied_good _)]
  have hh : liftSystem (Generic 2) (generic slots Ω) (varied Ω (seedPoly slots Ω i)) = 1 := by
    rw [varied,change_span,Set.image_insert_eq,Set.image_singleton,map_one,generic_right]
    apply le_antisymm (span_le.mpr ?_) (Submodule.one_le.mpr (subset_span (by simp)))
    rintro _ (rfl|hx)
    · exact Submodule.mem_one.mpr ⟨1,map_one _⟩
    rw [Set.mem_singleton_iff] at hx
    exact Submodule.mem_one.mpr ⟨_,hx.symm⟩
  rw [hh]
  exact he
theorem seeds_left (hp : Z₀.IsPrime) (hd : dim Z₀ = 3) (hi : seedIdeal Z₀ = ⊥) :
    mixed Z₀ [S,S,T] = 0 := by
  conv_lhs => arg 2; lhs; rw [S_varied]
  exact seed_null hp hd hi 0
theorem seeds_right (hp : Z₀.IsPrime) (hd : dim Z₀ = 3) (hi : seedIdeal Z₀ = ⊥) :
    mixed Z₀ [T,S,T] = 0 := by
  conv_lhs => arg 2; lhs; rw [T_varied]
  exact seed_null hp hd hi 1
theorem component_cut {n : ℕ} (hp : Z₀.IsPrime) (hd : dim Z₀ = n+1) (hn : F ∉ Z₀)
    (hc : C.IsPrime) (hs : dim C = n) (hle : Z₀ ≤ C) (hm : F ∈ C)
    {l : List System} (hl : ProperList l) (hj : l.length = n)
    (hA : Good A) (hF : F ∈ A) : mixed C l ≤ mixed Z₀ (A::l) := by
  obtain ⟨L,hL⟩ := proper_cut hp hn hd
  apply le_trans _ (hL.globals l A hl hj hA hF)
  exact list_bound (f:=fun J => mixed J l) (hL.full C hc hle hm hs)
    (fun J hJ => mixed_nonneg hl ((hL.has J hJ).2.2.2.le.trans hj.ge))
end Iris71.Geo
end
end

/- IrisGeoPolar -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height
local notation "u" => (MvPolynomial.X 0 : R)
local notation "v" => (MvPolynomial.X 1 : R)
local notation "w₂" => (MvPolynomial.X 2 : R)
variable {Z₀ : Ideal R} {F Q N D : R} {x y a b i j k : ℕ}
structure PolarData (Q N D : R) (x y a b : ℕ) : Prop where
  xy : y ≤ x
  vertical : 0 < y
  law : Q = N + w₂ * D
  top : N ∈ slab x (min x (y+1)) a b
  bottom : D ∈ slab (x-1) (y-1) a b
theorem slab_pair (hxy : y ≤ x) (hy : 0 < y) (a b : ℕ) :
    slab (x-1) (y-1) a b * (frame 1 1)^2 = slab (x+1) (y+1) a b := by
  unfold slab
  rw [show x-1-(y-1) = x+1-(y+1) by omega, mul_right_comm, mul_assoc (axisU^_),
    ← pow_add,show y-1+2 = y+1 by omega]
theorem slab_value (hxy : y ≤ x) (a b : ℕ) :
    axisU * slab x (min x (y+1)) a b ≤ slab (x+1) (y+1) a b := by
  unfold slab
  rcases hxy.eq_or_lt with h|h
  · subst x
    simp only [min_eq_left (Nat.le_succ y),Nat.sub_self,pow_zero,one_mul]
    rw [← mul_assoc,pow_succ']
    have hi : axisU ≤ frame 1 1 := axisU_in.trans
      (box_incl slots le_rfl (by decide) (fun _ => le_rfl))
    exact mul_le_mul_left (mul_le_mul_left hi _) _
  rw [min_eq_right h,← mul_assoc,← mul_assoc axisU,← pow_succ',
    show x-(y+1)+1=x+1-(y+1) by omega]
theorem PolarData.numerator (h : PolarData Q N D x y a b) {f : R} (hf : f ∈ axisU) :
    f*N ∈ slab (x-1) (y-1) a b * (frame 1 1)^2 := by
  rw [slab_pair h.xy h.vertical]
  exact slab_value h.xy a b (mul_mem_mul hf h.top)
theorem PolarData.cover (h : PolarData Q N D x y a b) :
    axisU * varied Ω Q ≤ slab (x-1) (y-1) a b * frame 2 2 := by
  let A := slab (x-1) (y-1) a b
  apply Submodule.mul_le.mpr
  intro f hf
  suffices hh : varied Ω Q ≤ (A * frame 2 2).comap (LinearMap.mulLeft Ω f) from
    fun _ hg => hh hg
  apply span_le.mpr
  rintro _ (rfl|hh)
  · change f*1 ∈ A * frame 2 2
    have hi : axisU ≤ frame 2 2 := axisU_in.trans
      (box_incl slots (by decide) (by decide) (fun _ => le_rfl))
    simpa only [mul_one,one_mul] using mul_mem_mul (slab_good (x-1) (y-1) a b).1 (hi hf)
  rw [Set.mem_singleton_iff] at hh
  rw [hh]
  change f*Q ∈ A * frame 2 2
  rw [h.law,mul_add,mul_comm w₂,mul_left_comm]
  exact add_mem (mul_le_mul_right pair_plane A (h.numerator hf))
    (mul_mem_mul h.bottom (pair_w (mul_mem_mul hf (varied_var _))))
theorem PolarData.estimate (h : PolarData Q N D x y a b) {l : List System}
    (hl : ProperList l) (hd : dim Z₀ ≤ l.length+1) :
    mixed Z₀ (varied Ω Q::l) ≤ mixed Z₀ (frame 2 2::l) +
      ((x:ℚ)-y-1)*mixed Z₀ (axisU::l) + (y-1:ℚ)*mixed Z₀ (frame 1 1::l) +
      (a*mixed Z₀ (S::l) + b*mixed Z₀ (T::l)) := by
  have hh := mixed_mono hl hd (axisU_good.mul (varied_good _))
    ((slab_good _ _ _ _).mul (frame_good _ _)) h.cover
  have h₁ := h.vertical
  have h₂ := h.xy
  rw [mixed_mul hl hd axisU_good (varied_good _),
    mixed_mul hl hd (slab_good _ _ _ _) (frame_good _ _),
    slab_mixed hl hd (by omega),Nat.cast_sub (by omega : 1 ≤ y),
    Nat.cast_sub (by omega : 1 ≤ x),Nat.cast_one] at hh
  linarith only [hh]
end Iris71.Geo
end
end

/- IrisGeoExcess -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual
variable {Z₀ C : Ideal R} {F Q N D : R} {d a b : ℕ}
def jetExcess (Z₀ : Ideal R) : ℚ :=
  mixed Z₀ [frame 2 2,S,T] - 2*mixed Z₀ [frame 1 1,S,T]
theorem jetExcess_nn (hd : dim Z₀ = 3) : 0 ≤ jetExcess Z₀ :=
  sub_nonneg.mpr (jet_index seeds_proper hd.le)
theorem PlaneLaw.xy (q : PlaneLaw Z₀ F d) : planeY F ≤ planeX F := by
  rw [← local_vertical q.free,← local_total q.free]
  exact Plane.vertical_le_total _
theorem PlaneLaw.exactG (q : PlaneLaw Z₀ F d) (hd : dim Z₀ = 3) :
    degreeG Z₀ = Plane.curveFee θ (planeX F) (planeY F) d (jetExcess Z₀) := by
  rw [degreeG,jet_mixed seeds_proper hd.le,axisU,q.value,jetExcess,q.total]
  unfold Plane.curveFee Plane.fee θ
  ring
theorem PlaneLaw.fee_le (q : PlaneLaw Z₀ F d) (hd : dim Z₀ = 3) :
    Plane.fee θ (planeX F) (planeY F) ≤ degreeG Z₀ := by
  have hf := Dual.slope.le_fee (x:=(planeX F:ℚ)) (y:=planeY F) (by exact_mod_cast q.xy)
  have hd' : (1:ℚ) ≤ d := by exact_mod_cast q.pos
  apply le_trans _ (q.lowerG hd)
  exact le_mul_of_one_le_left ((Nat.cast_nonneg _).trans hf) hd'
theorem PlaneLaw.one_le (q : PlaneLaw Z₀ F d) (hd : dim Z₀ = 3) (hy : 0 < planeY F) :
    1 ≤ degreeG Z₀ := by
  exact (show (1:ℚ) ≤ planeY F by exact_mod_cast hy).trans
    ((Dual.slope.le_fee (by exact_mod_cast q.xy)).trans (q.fee_le hd))
theorem PlaneLaw.polar_price (q : PlaneLaw Z₀ F d) (hp : Z₀.IsPrime)
    (hd : dim Z₀ = 3) (hi : seedIdeal Z₀ = ⊥)
    (u : PolarData Q N D (planeX F) (planeY F) a b) :
    mixed Z₀ [varied Ω Q,S,T] ≤
      d * (Plane.area (planeX F) (planeY F) + planeX F - planeY F) + jetExcess Z₀ := by
  have hh := u.estimate seeds_proper hd.le
  rw [axisU,q.value,q.total,seeds_left hp hd hi,seeds_right hp hd hi] at hh
  rw [jetExcess,q.total]
  unfold Plane.area
  linarith only [hh]
theorem PlaneLaw.proper (q : PlaneLaw Z₀ F d) (hp : Z₀.IsPrime)
    (hd : dim Z₀ = 3) (hi : seedIdeal Z₀ = ⊥)
    (u : PolarData Q N D (planeX F) (planeY F) a b) (hn : Q ∉ Z₀)
    (hc : C.IsPrime) (hs : dim C = 2) (hle : Z₀ ≤ C) (hm : Q ∈ C)
    {j : ℚ} (hj : j ≤ surfaceN C) :
    Plane.Proper (planeX F) (planeY F) d (jetExcess Z₀) j := by
  refine ⟨by exact_mod_cast q.xy,by exact_mod_cast u.vertical,by exact_mod_cast q.pos,
    jetExcess_nn hd,?_⟩
  exact hj.trans ((component_cut hp hd hn hc hs hle hm seeds_proper rfl
    (varied_good _) (varied_var _)).trans (q.polar_price hp hd hi u))
end Iris71.Geo
end
end

/- IrisGeoPolarBox -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual
local notation "w₂" => (MvPolynomial.X 2 : R)
variable {J Z₀ : Ideal R} {F N Q D : R} {d x y x' y' a b : ℕ} {g : ℚ}
def budget (x y a b : ℕ) := frame x y * (S^a * T^b)
theorem budget_good (x y a b : ℕ) : Good (budget x y a b) :=
  (frame_good x y).mul ((S_good.pow a).mul (T_good.pow b))
theorem frame_prod (hx : x+x' ≤ d) (hy : y+y' ≤ a) : frame x y * frame x' y' ≤ frame d a := by
  apply Submodule.mul_le.mpr
  intro p hp q hq
  exact box_incl slots hx hy (by intro i;fin_cases i <;>simp) (box_mul slots hp hq)
theorem slab_budget (hx : y ≤ x) (hy : y ≤ y') (a b : ℕ) :
    slab x y a b ≤ budget x y' a b := by
  apply mul_le_mul_left
  apply Submodule.mul_le.mpr
  intro p hp q hq
  have hr := box_mul slots (box_pow slots (axisU_cap _ hp)) (box_pow slots hq)
  exact box_incl slots (by omega) (by omega) (by intro i;fin_cases i <;>simp) hr
theorem PolarData.budget (h : PolarData Q N D x y a b) : Q ∈ Geo.budget x (y+1) a b := by
  rw [h.law]
  apply add_mem (slab_budget (min_le_left ..) (min_le_right ..) a b h.top)
  have hv := h.vertical
  have hu := h.xy
  have hw : w₂ ∈ frame 1 2 := by
    simpa using frame_mem (d:=1) (w:=2) (a:=0) (b:=0) (c:=1) (by decide) (by decide)
  have hl : frame 1 2 * Geo.budget (x-1) (y-1) a b ≤ Geo.budget x (y+1) a b := by
    rw [Geo.budget,Geo.budget,← mul_assoc]
    exact mul_le_mul_left (frame_prod (by omega) (by omega)) _
  exact hl (mul_mem_mul hw (slab_budget (by omega : y-1 ≤ x-1) le_rfl a b h.bottom))
theorem budget_bound {l : List System} (hl : ProperList l) (hd : dim J ≤ l.length+1)
    (hx : θ*(x:ℚ) ≤ g) (hy : (y:ℚ) ≤ g) (a b : ℕ) :
    mixed J (budget x y a b::l) ≤ g/θ*(mixed J («Y»::l)/88024) +
      (a*mixed J (S::l) + b*mixed J (T::l)) := by
  rw [budget,mixed_mul hl hd (frame_good _ _) ((S_good.pow _).mul (T_good.pow _)),
    mixed_mul hl hd (S_good.pow _) (T_good.pow _),mixed_pow hl hd S_good,mixed_pow hl hd T_good]
  exact add_le_add (mixed_frame hl hd ((le_div_iff₀ θ_pos).mpr (by rwa [mul_comm]))
    (by unfold θ;linarith only [hy])) le_rfl
theorem PlaneLaw.polar_bound (q : PlaneLaw Z₀ F d) (hd : dim Z₀ = 3) (hg : degreeG Z₀ ≤ g)
    {l : List System} (hl : ProperList l) (hj : dim J ≤ l.length+1) (a b : ℕ) :
    mixed J (budget (planeX F) (planeY F+1) a b::l) ≤
      (g+1)/θ*(mixed J («Y»::l)/88024) + (a*mixed J (S::l) + b*mixed J (T::l)) := by
  have hf := (q.fee_le hd).trans hg
  have hy := (Dual.slope.le_fee (by exact_mod_cast q.xy)).trans hf
  unfold Plane.fee at hf
  apply budget_bound hl hj _ _ a b
  · linarith only [hf,mul_nonneg (sub_nonneg.mpr Dual.slope.lt.le) (Nat.cast_nonneg (α:=ℚ) (planeY F))]
  rw [Nat.cast_add,Nat.cast_one]
  exact add_le_add hy le_rfl
end Iris71.Geo
end
end

/- IrisHeightDivide -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Height
open Module Submodule Atlas71.Multi Koala73.Geometry
variable {K L E M : Type} [Field K] [CommRing L] [Algebra K L]
variable {I : Ideal L} {A B U V : Submodule K L} {d e : L}
def Clear (I : Ideal L) (d : L) (A B : Submodule K L) :=
  ∀ x ∈ A, ∃ y ∈ B, d*x-y ∈ I
theorem Clear.ident (I : Ideal L) (A : Submodule K L) : Clear I 1 A A :=
  fun x hx => ⟨x,hx,by simp⟩
theorem Clear.mul (h : Clear I d A B) (h' : Clear I e U V) :
    Clear I (d*e) (A*U) (B*V) := by
  intro x hx
  refine Submodule.mul_induction_on hx ?_ ?_
  · intro a ha b hb
    obtain ⟨c,hc,he⟩ := h a ha
    obtain ⟨f,hf,he'⟩ := h' b hb
    refine ⟨c*f,mul_mem_mul hc hf,?_⟩
    rw [show d*e*(a*b)-c*f = e*b*(d*a-c) + c*(e*b-f) by ring]
    exact I.add_mem (I.mul_mem_left _ he) (I.mul_mem_left _ he')
  · intro a b ha hb
    obtain ⟨c,hc,he⟩ := ha
    obtain ⟨f,hf,he'⟩ := hb
    exact ⟨c+f,add_mem hc hf,by rw [mul_add,add_sub_add_comm];exact I.add_mem he he'⟩
theorem Clear.pow (h : Clear I d A B) (n : ℕ) : Clear I (d^n) (A^n) (B^n) := by
  induction n with
  | zero => simpa only [pow_zero] using Clear.ident I (1:Submodule K L)
  | succ n ih => rw [pow_succ,pow_succ,pow_succ];exact ih.mul h
theorem Clear.bound (h : Clear I d A B) (hp : I.IsPrime) (hn : d ∉ I) (hb : Good B) :
    col I A ≤ col I B := by
  let q := Ideal.Quotient.mkₐ K I
  have hz : q d ≠ 0 := fun hh => hn (Ideal.Quotient.eq_zero_iff_mem.mp hh)
  let f := LinearMap.mulLeft K (q d)
  have hi : Function.Injective f := fun a b hab => mul_left_cancel₀ hz hab
  have hl : (A.map q.toLinearMap).map f ≤ B.map q.toLinearMap := by
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    obtain ⟨y,hy,he⟩ := h x hx
    have hr : q (d*x-y) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr he
    rw [map_sub,map_mul,sub_eq_zero] at hr
    exact ⟨y,hy,hr.symm⟩
  let := hb.2
  have hh := (Submodule.equivMapOfInjective _ hi (A.map q.toLinearMap)).finrank_eq
  exact Int.ofNat_le.mpr (hh.le.trans (Submodule.finrank_mono hl))
variable [Field E] [CommRing M] [Algebra K E] [Algebra K M] [Algebra E M] [IsScalarTower K E M]
theorem Clear.lift (h : Clear I d A B) (f : L →ₐ[K] M) :
    Clear (I.map f) (f d) (liftSystem E f A) (liftSystem E f B) := by
  intro z hz
  unfold liftSystem at hz
  induction hz using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨x,hx,rfl⟩ := ha
    obtain ⟨y,hy,he⟩ := h x hx
    refine ⟨_,change_mem E f hy,?_⟩
    rw [AlgHom.toLinearMap_apply,← map_mul,← map_sub]
    exact Ideal.mem_map_of_mem _ he
  | zero => exact ⟨0,zero_mem _,by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨c,hc,he⟩ := ha
    obtain ⟨v,hv,he'⟩ := hb
    exact ⟨c+v,add_mem hc hv,by rw [mul_add,add_sub_add_comm];exact add_mem he he'⟩
  | smul a b _ hb =>
    obtain ⟨c,hc,he⟩ := hb
    refine ⟨a • c,smul_mem _ _ hc,?_⟩
    rw [mul_smul_comm,← smul_sub]
    rw [Algebra.smul_def];exact (I.map f).mul_mem_left _ he
variable {σ : Type} [Finite σ] [Infinite K] {J : Ideal (MvPolynomial σ K)}
variable {g : MvPolynomial σ K} {A' B' : Submodule K (MvPolynomial σ K)}
theorem Clear.degree (h : Clear J g A' B') (hp : J.IsPrime) (hd : dim J ≤ 1)
    (hn : g ∉ J) (ha : Good A') (hb : Good B') : mixed J [A'] ≤ mixed J [B'] := by
  apply degree_le ha hb hd hd
  intro i j
  have he := (Clear.ident J ((standard σ K)^i)).mul (h.pow j)
  rw [one_mul] at he
  exact he.bound hp (by simpa using mt (hp.mem_of_pow_mem (n:=j)) hn)
    (((standard_good _ _).pow _).mul (hb.pow _))
end Iris71.Height
end
end

/- IrisGeoGraphRate -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {J Z₀ C : Ideal R} {F N Q D : R} {d a b : ℕ} {g : ℚ}
theorem T_image : liftSystem (Generic 1) (generic slotsT Ω) T = 1 := by
  rw [T_varied,varied,change_span,Set.image_insert_eq,Set.image_singleton,map_one]
  change span (Generic 1) {1,generic slotsT Ω (seedPoly slotsT Ω 0)} = _
  rw [generic_right]
  apply le_antisymm (span_le.mpr ?_) (Submodule.one_le.mpr (subset_span (by simp)))
  rintro _ (rfl|hx)
  · exact Submodule.mem_one.mpr ⟨1,map_one _⟩
  rw [Set.mem_singleton_iff] at hx
  exact Submodule.mem_one.mpr ⟨_,hx.symm⟩
theorem T_square (hp : C.IsPrime) (hd : dim C = 2) (ht : Nonconstant C 4) :
    mixed C [T,T] = 0 := by
  let : Infinite (Generic 1) := Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
  have hm := generic_dimension slotsT hp (independent_slotsT hp ht)
  rw [hd,Fintype.card_fin] at hm
  have he := mixed_pow (l:=[]) (by simp [ProperList])
    (show dim (C.map (generic slotsT Ω)) ≤ 1 by omega) (standard_good (Fin 4) (Generic 1)) 0
  rw [pow_zero,Nat.cast_zero,zero_mul] at he
  rw [mixed_slotsT hp ht (l:=[T]) (by simpa [ProperList] using T_good) (by simp [hd]),
    List.map_cons,List.map_nil,T_image]
  exact he
theorem power_clear (h : MvPolynomial.X 3 ^ d - MvPolynomial.X 4 ∈ J) :
    Clear J 1 T (S^d) := by
  have hi : T ≤ S^d ⊔ J.restrictScalars Ω := by
    rw [T_varied]
    apply span_le.mpr
    rintro _ (rfl|hx)
    · exact Submodule.mem_sup_left (S_good.pow d).1
    rw [Set.mem_singleton_iff] at hx
    rw [hx]
    apply Submodule.mem_sup.mpr
    refine ⟨MvPolynomial.X 3^d,?_,_,J.neg_mem h,by ring⟩
    rw [S_varied];exact varied_mem _ le_rfl
  intro x hx
  obtain ⟨v,hv,w,hw,he⟩ := Submodule.mem_sup.mp (hi hx)
  exact ⟨v,hv,by rw [one_mul,← he,add_sub_cancel_left];exact hw⟩
theorem power_cost (hp : J.IsPrime) (hd : dim J = 1) (hs : Nonconstant J 3)
    (he : MvPolynomial.X 3 ^ d - MvPolynomial.X 4 ∈ J) (h₀ : 0 < d) :
    lineR J = d*lineN J ∧ Nonconstant J 4 := by
  apply via_line hp hd hs
  intro E _ _ _ _ _ f hf
  have hh := (power_clear he).degree hp hd.le (fun h => hp.ne_top ((Ideal.eq_top_iff_one J).mpr h)) T_good (S_good.pow _)
  rw [mixed_pow (l:=[]) (by simp [ProperList]) hd.le S_good] at hh
  rw [hf.vanish,map_sub,map_pow,sub_eq_zero] at he
  refine ⟨hh.antisymm ?_,hf.power_varies hs h₀ he⟩
  rw [S_varied,T_varied]
  exact power_degree hd.le hf.vanish h₀ he
theorem graph_cost (hp : J.IsPrime) (hd : dim J = 1) (hs : Nonconstant J 3)
    (he : pEquation ∈ J) :
    lineR J = Census.p*lineN J ∧ Nonconstant J 4 := by
  rw [← p_eq]
  exact power_cost hp hd hs he (show 0 < p7000 by decide)
theorem PlaneLaw.accident (q : PlaneLaw Z₀ F d) (hd : dim Z₀ = 3) (hg : degreeG Z₀ ≤ g)
    (u : PolarData Q N D (planeX F) (planeY F) a b)
    (hc : C.IsPrime) (hs : dim C = 2) (hn : Q ∉ C)
    (hp : J.IsPrime) (hj : dim J = 1) (hl : C ≤ J) (h₃ : Nonconstant J 3)
    (he : pEquation ∈ J) (hm : Q ∈ J) :
    Census.p*lineN J ≤ (g+1)*surfaceJ C/θ + a*surfaceN C := by
  have ht : ProperList [T] := by simpa [ProperList] using T_good
  have hh := (component_cut hc hs hn hp hj hl hm ht rfl (budget_good ..) u.budget).trans
    (q.polar_bound hd hg ht hs.le _ _)
  obtain ⟨hR,hv⟩ := graph_cost hp hj h₃ he
  rw [T_square hc hs (fun c h => hv c (hl h)),mul_zero,add_zero] at hh
  rw [← hR]
  unfold lineR surfaceJ surfaceN θ
  unfold θ at hh
  linarith only [hh]
theorem PlaneLaw.away {s : K} {G : Decoders} {Γ : Finset K}
    (q : PlaneLaw Z₀ F d) (hd : dim Z₀ = 3) (hg : degreeG Z₀ ≤ g)
    (u : PolarData Q N D (planeX F) (planeY F) a b)
    (hp : J.IsPrime) (hj : dim J = 1) (h₃ : Nonconstant J 3)
    (he : pEquation ∈ J) (hm : Q ∉ J) (hz : On G s J Γ)
    (hQ : ∀ z ∈ Γ, MvPolynomial.aeval (point G s z) Q = 0) :
    (Γ.card:ℚ) ≤ (g+1)/θ*lineH J+(Census.p*b+a)*lineN J := by
  have hh := (point_cut hp hj.le (budget_good ..) hm u.budget (point_injective G s) hz hQ).trans
    (q.polar_bound hd hg (l:=[]) (by simp [ProperList]) hj.le _ _)
  apply hh.trans
  change _ + (_*lineN J + _*lineR J) ≤ _
  rw [(graph_cost hp hj h₃ he).1]
  unfold lineH
  exact le_of_eq (by ring)
end Iris71.Geo
end
end
end

section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisGeoScalar -/
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Physical
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Koala7014.Bezout4Cap (Chamber4 Support4Cap3)
open Koala7014.IsolatedJet22J (lamMode1 Kcost1)
open Polynomial
variable {E D : Type} [Field E] [Field D] [Algebra D E] [Module.Finite D E]
variable {α : E} {d : ℕ}
theorem scalar_caps (h : (minpoly D α).natDegree ≤ d+1) (f : MvPolynomial (Fin 3) D) :
    MvPolynomial.aeval ![α,0,0] f ∈ space D ![α,0,0] (Quartz71.Census.Slice (d,0,0,0)) := by
  have hi := IsIntegral.of_finite D α
  have hu : minpoly D α ≠ 1 := by
    intro he
    have := minpoly.natDegree_pos hi
    simp [he] at this
  have hmem : MvPolynomial.aeval ![α,0,0] f ∈ Algebra.adjoin D ({α} : Set E) := by
    have hn : MvPolynomial.aeval ![α,0,0] f ∈ Algebra.adjoin D (Set.range ![α,0,0]) := by
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact ⟨f,rfl⟩
    refine Algebra.adjoin_le (s:=Set.range ![α,0,0]) ?_ hn
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact Algebra.self_mem_adjoin_singleton D α
    · exact zero_mem _
    · exact zero_mem _
  obtain ⟨p,hp⟩ := Algebra.adjoin_mem_exists_aeval D α hmem
  let q := p %ₘ minpoly D α
  have hq : q.natDegree ≤ d :=
    Nat.le_of_lt_succ ((natDegree_modByMonic_lt p (minpoly.monic hi) hu).trans_le h)
  have he : Polynomial.aeval α q = MvPolynomial.aeval ![α,0,0] f :=
    (minpoly.aeval_modByMonic_minpoly p α).trans hp
  rw [← he,← Polynomial.sum_monomial_eq q]
  unfold Polynomial.sum
  rw [map_sum]
  apply Submodule.sum_mem
  intro i hi
  rw [Polynomial.aeval_monomial,← Algebra.smul_def]
  apply Submodule.smul_mem
  apply Submodule.subset_span
  have hd := (Polynomial.le_natDegree_of_mem_supp i hi).trans hq
  exact ⟨Finsupp.single 0 i,by simp [Quartz71.Census.Slice,Support4Cap3,hd],
    by simp [Physical.value]⟩
variable {J : Ideal R} [Algebra Ω E] [Algebra (Generic 1) E] [IsScalarTower Ω (Generic 1) E]
variable [Module.Finite (Generic 1) E]
variable {f : R →ₐ[Ω] E} {w : K} {G : Decoders} {Γ t : Finset K} {h : ℕ}
theorem Fibre.scalar_price (hf : Fibre J f) (hd : dim J ≤ 1) (hu : Nonconstant J 0)
    (hz : On G w J Γ) (p : Packet G w t h) (hl : 980 ≤ h) (hh : h ≤ 5433) (hΓ : Γ ⊆ t)
    (hn : lineN J < p7000)
    (hs : (minpoly (Generic 1) (f (MvPolynomial.X 0))).natDegree ≤ 1001) :
    (Γ.card : ℚ) ≤ 8900*lineH J := by
  obtain ⟨he,hK⟩ := Quartz71.Curve.cost_rectangle
    ((Quartz71.Curve.lam_mono (T:=178363) (L0:=(1000,0,0,0))
      (show 131071 + h ≤ 136504 by omega)).trans (by decide))
  have hspan : ∀ q, MvPolynomial.aeval (R:=Generic 1) (jet f (pick (1000,0,0,0))) q ∈
      space (Generic 1) (jet f (pick (1000,0,0,0))) (Quartz71.Census.Slice (1000,0,0,0)) := by
    have hy : jet f (pick (1000,0,0,0)) = ![f (MvPolynomial.X 0),0,0] := by simp [jet,pick]
    rw [hy]
    exact scalar_caps (d:=1000) hs
  have h₀ : 0 ≤ lineH J := div_nonneg
    (mixed_nonneg (l:=[«Y»]) (by simpa [ProperList] using (show Good «Y» from box_good ..)) hd)
    (by norm_num)
  have h₁ := hf.direct hd hu hz p hl hh hΓ hn (by unfold Chamber4;decide) (by decide)
    he (q:=1000) le_rfl (by decide) hspan
  have hk : (Kcost1 178363 (131071 + h) (1000,0,0,0) : ℚ) ≤ 89000 := by exact_mod_cast hK
  norm_num at h₁
  linarith only [h₁,h₀,mul_le_mul_of_nonneg_right hk h₀]
end Iris71.Geo
end
end

/- IrisGeoFlatPrice -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual
open Iris71.Physical
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Koala7014.Bezout4Cap (Cap4 Chamber4)
open Koala7014.IsolatedJet22J (lamMode1 Kcost1)
open MvPolynomial (aeval)
variable {J : Ideal R} {E : Type} [Field E] [Algebra Ω E]
variable {f : R →ₐ[Ω] E} {s : K} {G : Decoders} {Γ t : Finset K} {h d w : ℕ}
variable {P : Phase} {D x : ℚ}
theorem slab_value_mem (f : R →ₐ[Ω] E) (d w : ℕ) (m : Fin 3 →₀ ℕ)
    (hm : m ∈ Quartz71.Census.Slice (d,w,0,w)) :
    Physical.value (jet f (pick (d,w,0,w))) m ∈ (slab d w 0 0).map f.toLinearMap := by
  obtain ⟨h₂,h₁,hi,hd⟩ := hm
  dsimp only at h₂ h₁ hi hd
  have hh := plane_term (i:=m 0) (j:=m 1) (x:=d) (y:=w) (by omega) (by omega)
  have hv : jet f (pick (d,w,0,w)) 1 ^ m 1 = f (MvPolynomial.X 1) ^ m 1 := by
    by_cases h : 1 ≤ w
    · simp [jet,pick,h]
    rw [show m 1 = 0 by omega,pow_zero,pow_zero]
  rw [slab,pow_zero,pow_zero,mul_one,mul_one]
  refine ⟨_,hh,?_⟩
  rw [AlgHom.toLinearMap_apply,map_mul,map_pow,map_pow,Physical.value,hv,
    show m 2 = 0 by omega,pow_zero,mul_one]
  rfl
variable [Algebra (Generic 1) E] [IsScalarTower Ω (Generic 1) E] [Module.Finite (Generic 1) E]
theorem Fibre.slab_weighted (hf : Fibre J f) (hd : dim J ≤ 1) (hu : Nonconstant J 0)
    (hz : On G s J Γ) (p : Packet G s t h) (ht : Tuning P h) (hΓ : Γ ⊆ t)
    (hn : lineN J < p7000) (hw : w ≤ d) (hp : 1 ≤ d)
    (hx : ((9920+h:ℕ):ℚ)*d+122920*w ≤ x)
    (hspan : ∀ q, aeval (R:=Generic 1) (jet f (pick (d,w,0,w))) q ∈
      space (Generic 1) (jet f (pick (d,w,0,w))) (Quartz71.Census.Slice (d,w,0,w))) :
    reciprocal x * Γ.card ≤ ((d:ℚ)-w)*mixed J [axisU]+w*mixed J [frame 1 1] := by
  have hh : Chamber4 (d,w,0,w) := flat_chamber true hw
  have hx' : (lamMode1 178363 (131071+h) (d,w,0,w):ℚ) ≤ max 18720360 x := by
    apply (Koala7014.IsolatedJet22J.lam_scale (s:=(d,w,0,w)) hw ht.low ht.high).trans
    apply max_le_max le_rfl
    simpa only [Nat.cast_add,Nat.cast_ofNat] using hx
  have h₁ := hf.weighted hd hu hz p ht hΓ hn hh hp hx' (slab_good d w 0 0) (slab_value_mem f d w) hspan
  rw [slab_mixed (l:=[]) (by simp [ProperList]) hd hw] at h₁
  simpa only [Nat.cast_zero,zero_mul,add_zero] using h₁
theorem Fibre.value_weighted (hf : Fibre J f) (hd : dim J ≤ 1) (hu : Nonconstant J 0)
    (hz : On G s J Γ) (p : Packet G s t h) (ht : Tuning P h) (hΓ : Γ ⊆ t)
    (hn : lineN J < p7000) (hd' : 1 ≤ d)
    (hx : ((9920+h:ℕ):ℚ)*d ≤ x)
    (hs : (minpoly (Generic 1) (f (MvPolynomial.X 0))).natDegree ≤ d+1) :
    reciprocal x * Γ.card ≤ d*mixed J [axisU] := by
  have hy : jet f (pick (d,0,0,0)) = ![f (MvPolynomial.X 0),0,0] := by simp [jet,pick]
  have hh := hf.slab_weighted hd hu hz p ht hΓ hn (Nat.zero_le _) hd'
    (x:=x) (by simpa using hx) (by rw [hy];exact scalar_caps hs)
  simpa only [Nat.cast_zero,zero_mul,add_zero,sub_zero] using hh
theorem scalar_line (hp : J.IsPrime) (hd : dim J = 1) (hs : Nonconstant J 3)
    (hu : Nonconstant J 0) (hz : On G s J Γ) (p : Packet G s t h) (ht : Tuning P h) (hΓ : Γ ⊆ t)
    (hn : lineN J < p7000) (hD : lineN J ≤ D) :
    reciprocal (P.L*D)*Γ.card ≤ D*lineH J := by
  have h₀ := (lineN_pos hp hd hs).trans hD
  have h₁ : 1 ≤ ⌊D⌋₊ := Nat.le_floor (by simpa using h₀)
  have h₂ := Nat.floor_le (by linarith only [h₀] : 0 ≤ D)
  apply via_line hp hd hs
  intro E _ _ _ _ _ f hf
  have hx : ((9920+h:ℕ):ℚ)*⌊D⌋₊ ≤ P.L*D := by
    have h₃ : 9920+h ≤ P.L := by have := ht.jet;omega
    exact mul_le_mul (Nat.cast_le.mpr h₃) h₂ (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rw [hf.degree] at hD
  have h₄ := Nat.le_floor hD
  have hh := hf.value_weighted hd.le hu hz p ht hΓ hn h₁ hx
    ((minpoly.natDegree_le _).trans (h₄.trans (Nat.le_succ _)))
  exact hh.trans (mul_le_mul h₂ (value_le hd.le)
    (mixed_nonneg (l:=[axisU]) (by simpa [ProperList] using axisU_good) hd.le)
    (by linarith only [h₀]))
end Iris71.Geo
end
end

/- IrisGeoOnCut -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Dual
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {Z₀ C : Ideal R} {F Q N D : R} {d a b : ℕ} {P : Phase}
variable {s : K} {G : Decoders} {Γ : Finset K} {z : Entry}
theorem Panel.on_high (c : Panel C P G s Γ) (q : PlaneLaw Z₀ F d) (hp : Z₀.IsPrime)
    (hd : dim Z₀ = 3) (hi : seedIdeal Z₀ = ⊥) (hle : Z₀ ≤ C)
    (u : PolarData Q N D (planeX F) (planeY F) a b) (hn : Q ∉ Z₀) (hm : Q ∈ C)
    (hg : degreeG Z₀ ≤ z.G) (hb : 2 ≤ planeY F ∨ 4 ≤ planeX F) :
    (surfaceSheet C c.size.le Γ.card).High P z := by
  have hj := projected_N c.prime c.size c.seeds true
  exact Sheet.High.plane (q.proper hp hd hi u hn c.prime c.size hle hm hj)
    (by exact_mod_cast hb) ((q.exactG hd).ge.trans hg)
    (c.reads q.prime (hle q.mem) q.free u.vertical)
theorem Panel.on_low (c : Panel C P G s Γ) (q : PlaneLaw Z₀ F d) (hp : Z₀.IsPrime)
    (hd : dim Z₀ = 3) (hi : seedIdeal Z₀ = ⊥) (hle : Z₀ ≤ C)
    (u : PolarData Q N D (planeX F) (planeY F) a b) (hn : Q ∉ Z₀) (hm : Q ∈ C)
    (hg : degreeG Z₀ ≤ z.G) (hy : planeY F = 1) (hx : planeX F ≤ 6) :
    (surfaceSheet C c.size.le Γ.card).Low P z := by
  have hj := projected_N c.prime c.size c.seeds false
  have hh := q.proper hp hd hi u hn c.prime c.size hle hm hj
  have hG := (q.exactG hd).ge.trans hg
  rw [hy,Nat.cast_one] at hh hG
  have h₁ : 1 ≤ surfaceN (projected false C) := by
    apply via_surface (show (projected false C).IsPrime from c.prime.comap _)
      (projected_dimension c.prime c.size c.seeds false) (projected_seed c.seeds false)
    intro E _ _ _ _ _ f hf
    rw [hf.degree]
    exact_mod_cast (finrank_pos (R:=Generic 2) (M:=E))
  exact Sheet.Low.value hh (by exact_mod_cast hx) hG (c.scalar h₁ (le_add_of_nonneg_right zero_le_one))
theorem Panel.on_value (c : Panel C P G s Γ) (q : PlaneLaw Z₀ F d)
    (hd : dim Z₀ = 3) (hle : Z₀ ≤ C)
    (hg : degreeG Z₀ ≤ z.G) (hy : planeY F = 0) (h₁ : 1 ≤ z.G) :
    (surfaceSheet C c.size.le Γ.card).High P z := by
  have hx := (q.fee_le hd).trans hg
  rw [Plane.fee,hy,Nat.cast_zero,mul_zero,add_zero] at hx
  exact Sheet.High.scalar (c.scalar_charge q.prime (hle q.mem) q.free hy h₁ hx)
end Iris71.Geo
end
end

/- IrisGeoInvariant -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual
local notation "w₂" => (MvPolynomial.X 2 : R)
variable {Z₀ C : Ideal R} {A B : System} {F Q N D : R} {x y d a b : ℕ}
theorem mixed_clear (hp : Z₀.IsPrime) (hd : dim Z₀ = 3) (hi : seedIdeal Z₀ = ⊥)
    (ha : Good A) (hb : Good B) (hn : D ∉ Z₀) (hc : Clear Z₀ D A B) :
    mixed Z₀ [A,S,T] ≤ mixed Z₀ [B,S,T] := by
  let : Infinite (Generic 2) := Infinite.of_injective _ (algebraMap Ω (Generic 2)).injective
  rw [mixed_seed hp hd hi ha,mixed_seed hp hd hi hb]
  obtain ⟨hj,he⟩ := generic_prime slots hp (independent_slots hi)
  have hJ := generic_dimension slots hp (independent_slots hi)
  rw [Fintype.card_fin,hd] at hJ
  have hn' : generic slots Ω D ∉ Z₀.map (generic slots Ω) := by
    intro hv
    apply hn
    rw [← he]
    exact hv
  exact (hc.lift (E:=Generic 2) (generic slots Ω)).degree hj (by omega) hn'
    (ha.change_system _ _) (hb.change_system _ _)
theorem PolarData.resolve (h : PolarData Q N D x y a b) (hz : Q ∈ Z₀) :
    Clear Z₀ D (frame 2 2) (slab (x-1) (y-1) a b * (frame 1 1)^2) := by
  let M := slab (x-1) (y-1) a b * (frame 1 1)^2
  let H := M ⊔ Z₀.restrictScalars Ω
  suffices hl : frame 2 2 ≤ H.comap (LinearMap.mulLeft Ω D) by
    intro f hf
    obtain ⟨g,hg,t,ht,he⟩ := Submodule.mem_sup.mp (show D*f ∈ H from hl hf)
    exact ⟨g,hg,by rw [← he,add_sub_cancel_left];exact ht⟩
  rw [pair_eq]
  refine sup_le ?_ ?_
  · intro f hf
    exact Submodule.mem_sup_left (mul_mem_mul h.bottom hf)
  apply Submodule.mul_le.mpr
  intro f hf
  suffices hl : varied Ω w₂ ≤ H.comap (LinearMap.mulLeft Ω (D*f)) by
    intro g hg
    change D*(f*g) ∈ H
    rw [← mul_assoc]
    exact hl hg
  apply span_le.mpr
  rintro _ (rfl|hh)
  · change D*f*1 ∈ H
    rw [mul_one]
    have hi : axisU ≤ (frame 1 1)^2 := by
      rw [sq]
      exact (axisU_in.trans (box_incl slots le_rfl (by decide : 0 ≤ 1) (fun _ => le_rfl))).trans
        (le_prod (frame_good 1 1).1)
    exact Submodule.mem_sup_left (mul_mem_mul h.bottom (hi hf))
  rw [Set.mem_singleton_iff] at hh
  rw [hh]
  change D*f*w₂ ∈ H
  apply Submodule.mem_sup.mpr
  refine ⟨-(f*N),neg_mem (h.numerator hf),f*Q,Z₀.mul_mem_left _ hz,?_⟩
  rw [h.law]
  ring
theorem PlaneLaw.invariant_price (q : PlaneLaw Z₀ F d) (hp : Z₀.IsPrime)
    (hd : dim Z₀ = 3) (hi : seedIdeal Z₀ = ⊥)
    (u : PolarData Q N D (planeX F) (planeY F) a b) (hz : Q ∈ Z₀) (hn : D ∉ Z₀) :
    jetExcess Z₀ ≤ d * (Plane.area (planeX F) (planeY F) - planeX F) := by
  have hh := mixed_clear hp hd hi (frame_good 2 2)
    ((slab_good _ _ _ _).mul ((frame_good _ _).pow _)) hn (u.resolve hz)
  have h₁ := u.vertical
  have h₂ := u.xy
  rw [mixed_mul seeds_proper hd.le (slab_good ..) ((frame_good _ _).pow _),
    mixed_pow seeds_proper hd.le (frame_good _ _),slab_mixed seeds_proper hd.le (by omega),
    axisU,q.value,q.total,seeds_left hp hd hi,seeds_right hp hd hi,Nat.cast_ofNat,
    Nat.cast_sub (by omega : 1 ≤ planeY F),Nat.cast_sub (by omega : 1 ≤ planeX F),
    Nat.cast_one] at hh
  rw [jetExcess,q.total]
  unfold Plane.area
  linarith only [hh]
end Iris71.Geo
end
end

/- IrisGeoBirational -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Height
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry
variable {K E σ ι : Type} [Field K] [Field E] [Algebra K E]
variable {f : (MvPolynomial σ K) →ₐ[K] E} {g₁ : (MvPolynomial ι K) →ₐ[K] E} {φ : (MvPolynomial ι K) →ₐ[K] (MvPolynomial σ K)}
def Ratio (g₁ : (MvPolynomial ι K) →ₐ[K] E) (x : E) := ∃ a b, g₁ b ≠ 0 ∧ g₁ a / g₁ b = x
theorem Ratio.eval (g₁ : (MvPolynomial ι K) →ₐ[K] E) (p : (MvPolynomial ι K)) : Ratio g₁ (g₁ p) :=
  ⟨p,1,by simp,by simp⟩
variable {x y : E}
theorem Ratio.add (h : Ratio g₁ x) (h' : Ratio g₁ y) : Ratio g₁ (x+y) := by
  obtain ⟨a,b,hb,rfl⟩ := h
  obtain ⟨c,d,hd,rfl⟩ := h'
  exact ⟨a*d+b*c,b*d,by rw [map_mul];exact mul_ne_zero hb hd,
    by rw [map_add,map_mul,map_mul,map_mul,div_add_div _ _ hb hd]⟩
theorem Ratio.mul (h : Ratio g₁ x) (h' : Ratio g₁ y) : Ratio g₁ (x*y) := by
  obtain ⟨a,b,hb,rfl⟩ := h
  obtain ⟨c,d,hd,rfl⟩ := h'
  exact ⟨a*c,b*d,by rw [map_mul];exact mul_ne_zero hb hd,
    by rw [map_mul,map_mul,div_mul_div_comm]⟩
theorem Ratio.div (h : Ratio g₁ x) (h' : Ratio g₁ y) (hy : y ≠ 0) : Ratio g₁ (x/y) := by
  obtain ⟨a,b,hb,rfl⟩ := h
  obtain ⟨c,d,hd,rfl⟩ := h'
  have hc : g₁ c ≠ 0 := fun h => hy (by rw [h,zero_div])
  exact ⟨a*d,b*c,by rw [map_mul];exact mul_ne_zero hb hc,
    by rw [map_mul,map_mul,div_div_div_eq]⟩
theorem ratios_from_coords (hf : Ratios f)
    (h : ∀ i, Ratio g₁ (f (MvPolynomial.X i))) : Ratios g₁ := by
  have he (p : (MvPolynomial σ K)) : Ratio g₁ (f p) := by
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [show MvPolynomial.C c = algebraMap K (MvPolynomial σ K) c from rfl,AlgHom.commutes,← g₁.commutes]
      exact Ratio.eval _ _
    | add p q hp hq => rw [map_add];exact hp.add hq
    | mul_X p i hp => rw [map_mul];exact hp.mul (h i)
  intro x
  obtain ⟨p,q,hq,rfl⟩ := hf x
  exact (he p).div (he q) hq
variable [Fintype ι] [Fintype σ] [Infinite K] {l : List (Submodule K (MvPolynomial ι K))}
theorem ratio_mixed (h : Ratios (f.comp φ)) (hl : ProperList l)
    (hd : dim (RingHom.ker f) ≤ l.length) (he : dim (RingHom.ker (f.comp φ)) ≤ l.length) :
    mixed (RingHom.ker f) (l.map (carry φ)) = mixed (RingHom.ker (f.comp φ)) l := by
  have hh : f.comp φ = castTo (f.comp φ) E := by ext p : 1; rfl
  obtain ⟨k,hk⟩ := horizontal h hh hl hd he
  have hk' : extensionSize E f k = 1 := by
    have hi := extension_pos E f k
    have hu := Submodule.finrank_le
      («over» E (((standard σ K)^k : Submodule K (MvPolynomial σ K)).map f.toLinearMap))
    rw [Module.finrank_self] at hu
    unfold extensionSize at *
    omega
  rw [hk _ le_rfl,hk',Nat.cast_one,one_mul]
end Iris71.Height
end
end

/- IrisGeoPlaneGraph -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height
open MvPolynomial (degreeOf rename)
local notation "π" => (rename planeVar : MvPolynomial (Fin 4) Ω →ₐ[Ω] R)
local notation "w₂" => (MvPolynomial.X 2 : R)
variable {Z₀ : Ideal R} {A B : System} {F Q N D : R} {x y d a b : ℕ}
theorem pre_mul (ha : A ≤ (π).range.toSubmodule) (hb : B ≤ (π).range.toSubmodule) :
    A*B ≤ (π).range.toSubmodule := Submodule.mul_le.mpr (fun _ hx _ hy =>
  (π).range.mul_mem (ha hx) (hb hy))
theorem pre_pow (ha : A ≤ (π).range.toSubmodule) (n : ℕ) : A^n ≤ (π).range.toSubmodule := by
  induction n with
  | zero => rw [pow_zero];exact Submodule.one_le.mpr (π).range.one_mem
  | succ n ih => rw [pow_succ];exact pre_mul ih ha
theorem pre_var {i : Fin 5} (h : i ≠ 2) :
    varied Ω (MvPolynomial.X i:R) ≤ (π).range.toSubmodule := by
  apply span_le.mpr
  rintro _ (rfl|hh)
  · exact (π).range.one_mem
  rw [Set.mem_singleton_iff] at hh
  rw [hh]
  exact plane_pre (F:=MvPolynomial.X i) (by simp [MvPolynomial.degreeOf_X,Ne.symm h,h])
theorem slab_pre (h : F ∈ slab x y a b) : ∃ f, π f = F := by
  have h₀ : axisU ≤ (π).range.toSubmodule := pre_var (by decide)
  have h₁ : frame 1 1 ≤ (π).range.toSubmodule := fun f hf =>
    plane_pre ((plane_uv_mem f).mp hf).2.2.1
  have h₂ : S ≤ (π).range.toSubmodule := by rw [S_varied];exact pre_var (by decide)
  have h₃ : T ≤ (π).range.toSubmodule := by rw [T_varied];exact pre_var (by decide)
  exact pre_mul (pre_mul (pre_pow h₀ _) (pre_pow h₁ _)) (pre_mul (pre_pow h₂ _) (pre_pow h₃ _)) h
theorem PolarData.ratios (h : PolarData Q N D x y a b) [Z₀.IsPrime]
    (hz : Q ∈ Z₀) (hn : D ∉ Z₀) : Ratios ((geomPoint Z₀).comp π) := by
  let f := geomPoint Z₀
  let g₀ := f.comp π
  apply ratios_from_coords (geom_ratios Z₀)
  intro i
  by_cases hi : i = 2
  · subst i
    obtain ⟨n,hn'⟩ := slab_pre h.top
    obtain ⟨d,hd⟩ := slab_pre h.bottom
    have hq : f Q = 0 := by rw [← RingHom.mem_ker,ker_geomPoint];exact hz
    have hd' : f D ≠ 0 := fun he => hn (by rw [← ker_geomPoint Z₀];exact he)
    have hg : g₀ d ≠ 0 := by rw [show g₀ = f.comp π from rfl,AlgHom.comp_apply,hd];exact hd'
    refine ⟨-n,d,hg,?_⟩
    apply (div_eq_iff hg).mpr
    change g₀ (-n) = f w₂ * g₀ d
    rw [show g₀ = f.comp π from rfl,map_neg,AlgHom.comp_apply,AlgHom.comp_apply,hn',hd]
    rw [h.law,map_add,map_mul] at hq
    exact neg_eq_of_add_eq_zero_right hq
  obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq hi
  have hh : (π (MvPolynomial.X j)) = MvPolynomial.X i := by
    rw [MvPolynomial.rename_X];exact congrArg MvPolynomial.X hj
  rw [← hh]
  exact Ratio.eval _ _
end Iris71.Geo
end
end

/- IrisGeoDegreeOne -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual
open MvPolynomial (degreeOf rename)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
local notation "π" => (rename planeVar : MvPolynomial (Fin 4) Ω →ₐ[Ω] R)
variable {Z₀ C : Ideal R} {F Q N D : R} {x y d a b : ℕ}
theorem PlaneLaw.eq_span (q : PlaneLaw Z₀ F d) {f : MvPolynomial (Fin 4) Ω} (he : π f = F) :
    planeIdeal Z₀ = Ideal.span {f} := by
  ext g
  change π g ∈ Z₀ ↔ _
  rw [q.test (π g) (plane_free g),← he,← pull_span planeVar_inj f,
    Ideal.mem_comap,Ideal.mem_span_singleton]
theorem PlaneLaw.degree_one (q : PlaneLaw Z₀ F d) (hp : Z₀.IsPrime)
    (hd : dim Z₀ = 3) (u : PolarData Q N D (planeX F) (planeY F) a b)
    (hz : Q ∈ Z₀) (hn : D ∉ Z₀) : d = 1 := by
  obtain ⟨f,hf⟩ := plane_pre q.free
  have hf₀ : f ≠ 0 := fun h => q.prime.ne_zero (by rw [← hf,h,map_zero])
  have he : RingHom.ker ((geomPoint Z₀).comp π) = planeIdeal Z₀ :=
    congrArg (fun I : Ideal R => I.comap π) (ker_geomPoint Z₀)
  have hw := q.eq_span hf
  have hl : ProperList ([0,2,3].map (trapDirs Ω)) := by
    intro A hA
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hA
    exact (trap_valid Ω).1 i
  have he' : dim (planeIdeal Z₀) ≤ 3 := by
    have ht := (NZ.bot hf₀).cut_dim (n:=3) (by rw [dim_zero_ideal,Fintype.card_fin])
    rwa [bot_sup_eq,← hw] at ht
  have hh := ratio_mixed (u.ratios hz hn) hl (by rw [ker_geomPoint,hd];exact le_rfl)
    (by rw [he];exact he')
  rw [List.map_map,ker_geomPoint,he,hw,trap_symbol _ hf₀ rfl _ (trap_step1 _)] at hh
  have hu : (carry π ∘ trapDirs Ω) 0 = axisU := trap_carry 0 (by decide)
  have hs : (carry π ∘ trapDirs Ω) 2 = S := (trap_carry 2 (by decide)).trans S_varied.symm
  have ht : (carry π ∘ trapDirs Ω) 3 = T := (trap_carry 3 (by decide)).trans T_varied.symm
  simp only [List.map_cons,List.map_nil,hu,hs,ht,top_var 1 (by decide),hf] at hh
  change mixed Z₀ [axisU,S,T] = (planeY F:ℚ) at hh
  rw [axisU,q.value] at hh
  have hv : (planeY F:ℚ) ≠ 0 := by exact_mod_cast u.vertical.ne'
  have hh' := mul_right_cancel₀ hv (hh.trans (one_mul _).symm)
  exact_mod_cast hh'
variable {P : Phase} {s : K} {G : Decoders} {Γ : Finset K} {z : Entry}
theorem Panel.invariant (c : Panel C P G s Γ) (q : PlaneLaw Z₀ F d) (hp : Z₀.IsPrime)
    (hd : dim Z₀ = 3) (hi : seedIdeal Z₀ = ⊥) (hle : Z₀ ≤ C)
    (u : PolarData Q N D (planeX F) (planeY F) a b) (hz : Q ∈ Z₀) (hn : D ∉ Z₀)
    (hg : degreeG Z₀ = z.G) (hn' : ∀ r, Active z r → surfaceN C*r ≤ z.G) :
    (surfaceSheet C c.size.le Γ.card).Large P z := by
  have ht := q.invariant_price hp hd hi u hz hn
  have hG := hg.symm.trans (q.exactG hd)
  rw [q.degree_one hp hd u hz hn,Nat.cast_one,one_mul] at ht
  rw [Plane.curveFee,q.degree_one hp hd u hz hn,Nat.cast_one,one_mul] at hG
  apply Sheet.Large.invariant (by exact_mod_cast q.xy) (by exact_mod_cast u.vertical)
    (jetExcess_nn hd) (by linarith only [ht]) hG _ (c.reads q.prime (hle q.mem) q.free u.vertical)
  intro r hr
  exact (mul_le_mul_of_nonneg_right (projected_N c.prime c.size c.seeds true) hr.2.1.le).trans
    (hn' _ hr)
end Iris71.Geo
end
end

/- IrisGeoAway -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Dual Iris71.Census
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {Z₀ C : Ideal R} {F Q N D : R} {d a b : ℕ} {P : Phase}
variable {s : K} {G : Decoders} {Γ : Finset K} {z : Entry} {x : ℚ}
theorem Panel.away (c : Panel C P G s Γ) (q : PlaneLaw Z₀ F d)
    (hd : dim Z₀ = 3) (hg : degreeG Z₀ ≤ z.G) (hh : z.G/2 ≤ z.H)
    (u : PolarData Q N D (planeX F) (planeY F) a b) (hn : Q ∉ C)
    (hQ : ∀ v ∈ Γ, MvPolynomial.aeval (point G s v) Q = 0)
    (ha : (a:ℚ) ≤ 1000000) (hb : 2*Plane.a θ*b ≤ 4*B*z.H)
    (hc : 57/10000*surfaceN C ≤ z.G) :
    (surfaceSheet C c.size.le Γ.card).PlaneCharge P (val 101000000*(z.G/θ)) z.H := by
  have h₁ := (q.one_le hd u.vertical).trans hg
  rcases le_total (awayDegree z.G) 3252 with hD|hD
  · obtain ⟨t,h,pk,ht,hΓ⟩ := c.packet
    intro x hx h₀ h₂
    have hy := away_low (P:=P) h₁ hx h₀
    have hz := mul_nonneg p_pos.le B_pos.le
    have hu := graph_aggregate c.prime c.size c.seeds c.small c.samples pk ht hΓ hx hy
      (show x ≤ p*B+x from le_add_of_nonneg_left hz)
    have ht' : x*Γ.card ≤ awayRate x*(p7000*surfaceH C+surfaceJ C)+(p*B+x)*surfaceN C := by
      apply hu
      intro J hj hdJ hl he hs hv hn' Γ' hsub hg'
      by_cases hm : Q ∈ J
      · have ha₀ := q.accident hd hg u c.prime c.size hn hj hdJ hl hs he hm
        have hcost := scalar_line hj hdJ hs hv hg' pk ht (hsub.trans hΓ) hn'
          (away_accident h₁ ha (surfaceN_nn c.size.le) hc c.reverse ha₀)
        exact (away_scalar h₁ hD c.weight (lineH_nn hdJ.le) (Nat.cast_nonneg _) hx h₀ hcost).trans
          (le_add_of_nonneg_right (mul_nonneg (add_nonneg hz hx) (lineN_nn hdJ.le)))
      exact away_cost h₁ hD hh ha hb (lineH_nn hdJ.le) (lineN_nn hdJ.le) hx h₀ h₂
        (q.away hd hg u hj hdJ hs he hm hg' (fun v hv => hQ v (hsub hv)))
    apply sheet_after c.size.le hx (mul_nonneg p_pos.le (surfaceSheet C c.size.le Γ.card).mass_nn)
    rw [p_eq] at ht'
    change _ ≤ p*(surfaceH C+B*surfaceN C)+x*(surfaceN C+800000*surfaceJ C)
    have h₃ : awayRate x ≤ 1 := min_le_left _ _
    have h₄ : awayRate x ≤ 800000*x := min_le_right _ _
    linarith only [ht',mul_le_mul_of_nonneg_right h₃ (mul_nonneg p_pos.le (surfaceH_nn c.size.le)),
      mul_le_mul_of_nonneg_right h₄ (surfaceJ_nn c.size.le)]
  exact (c.baseline.mono hD).charge (lt_of_lt_of_le (by norm_num) (away_one h₁))
end Iris71.Geo
end
end

/- IrisGeoPanel -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Dual
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {Z₀ C : Ideal R} {F Q N D : R} {d h : ℕ} {P : Phase}
variable {s : K} {G : Decoders} {Γ t : Finset K} {z : Entry} {η τ : ℚ}
theorem Surface.panel (sC : Surface C) (q : Reading C (cartDegree η τ))
    (hH : surfaceJ C ≤ 3490000) (hn : surfaceN C < p7000)
    (hg : On G s C Γ) (pk : Packet G s t h) (ht : Tuning P h) (hΓ : Γ ⊆ t)
    (hL : P.L ≤ 72936) (hη : η ≤ E₁) (hτ : val 820000 < τ) :
    Panel C P G s Γ := by
  refine ⟨sC.prime,sC.size,sC.seeds,hH,hn,hg,⟨t,h,pk,ht,hΓ⟩,hL,?_⟩
  apply (q.payment sC.prime sC.size sC.seeds hH hn hg pk ht hΓ hL
    (cartesian_size hη hτ)).mono
  rw [show val 101000000 = 101/100 by norm_num [val,unit,Certificate.rat]]
  exact cartesian_size hη hτ
structure LinkedBudget (Z₀ : Ideal R) (z : Entry) : Prop where
  prime : Z₀.IsPrime
  size : dim Z₀ = 3
  seeds : seedIdeal Z₀ = ⊥
  view : dim (planeIdeal Z₀) = 3
  priceG : degreeG Z₀ = z.G
  priceI : degreeI Z₀ ≤ 4*B*z.H
  priceJ : degreeJ Z₀ ≤ 4*Dual.A*z.J
  reverse : z.J ≤ 1500
  front : z.G/2 ≤ z.H
theorem LinkedBudget.narrow (b : LinkedBudget Z₀ z) (q : PlaneLaw Z₀ F d) :
    (planeA F : ℚ) ≤ 1000000 ∧ 2*Plane.a θ*planeB F ≤ 4*B*z.H := by
  have hd : (1:ℚ) ≤ d := by exact_mod_cast q.pos
  have hp : 0 < 2*θ-θ^2 := by norm_num [θ]
  constructor
  · have ht := (q.lowerJ b.prime b.size b.view).trans b.priceJ
    have h₂ := mul_le_mul_of_nonneg_left b.reverse (show 0 ≤ 4*Dual.A by norm_num [Dual.A])
    have h₃ := mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (Nat.cast_nonneg (planeA F)) hd) hp.le
    have h₄ := (h₃.trans ht).trans h₂
    norm_num [θ,Dual.A] at h₄
    linarith only [h₄]
  rw [show 2*Plane.a θ = 2*θ-θ^2 by unfold Plane.a; ring]
  exact (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left (Nat.cast_nonneg (planeB F)) hd) hp.le).trans
    ((q.lowerI b.prime b.size b.view).trans b.priceI)
structure LinkedPanel (Z₀ C : Ideal R) (P : Phase) (G : Decoders) (s : K)
    (Γ : Finset K) (z : Entry) : Prop where
  budget : LinkedBudget Z₀ z
  panel : Panel C P G s Γ
  incident : Z₀ ≤ C
  active : val 820000 < z.t
  count : ∀ r, Active z r → surfaceN C*r ≤ z.G
theorem LinkedPanel.outside (b : LinkedPanel Z₀ C P G s Γ z) (q : PlaneLaw Z₀ F d)
    (u : PolarData Q N D (planeX F) (planeY F) (planeA F) (planeB F))
    (hn : Q ∉ C) (hv : ∀ v ∈ Γ, MvPolynomial.aeval (point G s v) Q = 0) :
    (surfaceSheet C b.panel.size.le Γ.card).PlaneCharge P (val 101000000*(z.G/θ)) z.H := by
  obtain ⟨ha,hb⟩ := b.budget.narrow q
  apply b.panel.away q b.budget.size b.budget.priceG.le b.budget.front u hn hv ha hb
  rw [mul_comm]
  apply b.count
  refine ⟨b.active,by norm_num,?_⟩
  have h₀ := b.active
  norm_num [val,unit,Certificate.rat] at h₀ ⊢
  linarith only [h₀]
theorem LinkedPanel.high (b : LinkedPanel Z₀ C P G s Γ z) (q : PlaneLaw Z₀ F d)
    (u : PolarData Q N D (planeX F) (planeY F) (planeA F) (planeB F))
    (hn : Q ∉ Z₀) (hv : ∀ v ∈ Γ, MvPolynomial.aeval (point G s v) Q = 0)
    (hb : 2 ≤ planeY F ∨ 4 ≤ planeX F) :
    (surfaceSheet C b.panel.size.le Γ.card).High P z := by
  by_cases hm : Q ∈ C
  · exact b.panel.on_high q b.budget.prime b.budget.size b.budget.seeds b.incident u hn hm
      b.budget.priceG.le hb
  exact .scalar (b.outside q u hm hv)
theorem LinkedPanel.low (b : LinkedPanel Z₀ C P G s Γ z) (q : PlaneLaw Z₀ F d)
    (u : PolarData Q N D (planeX F) (planeY F) (planeA F) (planeB F))
    (hn : Q ∉ Z₀) (hv : ∀ v ∈ Γ, MvPolynomial.aeval (point G s v) Q = 0)
    (hy : planeY F = 1) (hx : planeX F ≤ 6) :
    (surfaceSheet C b.panel.size.le Γ.card).Low P z := by
  by_cases hm : Q ∈ C
  · exact b.panel.on_low q b.budget.prime b.budget.size b.budget.seeds b.incident u hn hm
      b.budget.priceG.le hy hx
  exact .scalar (b.outside q u hm hv)
theorem LinkedPanel.invariant (b : LinkedPanel Z₀ C P G s Γ z) (q : PlaneLaw Z₀ F d)
    (u : PolarData Q N D (planeX F) (planeY F) (planeA F) (planeB F))
    (hz : Q ∈ Z₀) (hn : D ∉ Z₀) :
    (surfaceSheet C b.panel.size.le Γ.card).Large P z :=
  b.panel.invariant q b.budget.prime b.budget.size b.budget.seeds b.incident u hz hn
    b.budget.priceG b.count
theorem LinkedPanel.value (b : LinkedPanel Z₀ C P G s Γ z) (q : PlaneLaw Z₀ F d)
    (hy : planeY F = 0) (h₁ : 1 ≤ z.G) :
    (surfaceSheet C b.panel.size.le Γ.card).High P z :=
  b.panel.on_value q b.budget.size b.incident b.budget.priceG.le hy h₁
end Iris71.Geo
end
end

/- IrisGeoDerivative -/
section
/-! Rational-function derivation and the five-coordinate chain rule.
Adapted from the StaticDiff7000 four-coordinate computation. -/
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open Polynomial MvPolynomial Finset
open scoped Polynomial BigOperators TensorProduct Pointwise
abbrev Raw := MvPolynomial (Fin 5) BaseField
local notation "hasse2" => Polynomial.hasseDeriv 2
section
variable {L : Type} [Field L]
local notation "fieldX" => FractionRing (Polynomial L)
def dX (x : fieldX) : fieldX :=
  Localization.liftOn x (fun (a : Polynomial L) (b : nonZeroDivisors (Polynomial L)) =>
    (algebraMap (Polynomial L) fieldX a.derivative * algebraMap (Polynomial L) fieldX b.1 -
     algebraMap (Polynomial L) fieldX a * algebraMap (Polynomial L) fieldX b.1.derivative) /
    (algebraMap (Polynomial L) fieldX b.1) ^ 2) <| by
    intro a1 a2 b1 b2 heq
    have hb1 : algebraMap (Polynomial L) fieldX b1.1 ≠ 0 := by
      exact fun h => nonZeroDivisors.ne_zero b1.2 ((IsFractionRing.injective (Polynomial L) fieldX) (h.trans (map_zero _).symm))
    have hb2 : algebraMap (Polynomial L) fieldX b2.1 ≠ 0 := by
      exact fun h => nonZeroDivisors.ne_zero b2.2 ((IsFractionRing.injective (Polynomial L) fieldX) (h.trans (map_zero _).symm))
    have hcross : a1 * b2.1 = a2 * b1.1 := by
      have h1 := Localization.r_iff_exists.mp heq
      obtain ⟨c, hc⟩ := h1
      have hc0 : (c : Polynomial L) ≠ 0 := nonZeroDivisors.ne_zero c.2
      exact mul_left_cancel₀ hc0 (by linear_combination hc)
    have hder := congrArg Polynomial.derivative hcross
    simp only [Polynomial.derivative_mul] at hder
    have hderF := congrArg (algebraMap (Polynomial L) fieldX) hder
    have hcrossF := congrArg (algebraMap (Polynomial L) fieldX) hcross
    simp only [map_add, map_mul] at hderF hcrossF
    rw [div_eq_div_iff (pow_ne_zero 2 hb1) (pow_ne_zero 2 hb2)]
    linear_combination
      algebraMap (Polynomial L) fieldX b1.1 * algebraMap (Polynomial L) fieldX b2.1 * hderF -
      (algebraMap (Polynomial L) fieldX b1.1 * algebraMap (Polynomial L) fieldX b2.1.derivative +
       algebraMap (Polynomial L) fieldX b2.1 * algebraMap (Polynomial L) fieldX b1.1.derivative) * hcrossF
lemma dX_mk (a : Polynomial L) (b : nonZeroDivisors (Polynomial L)) :
    dX (Localization.mk a b) =
      (algebraMap (Polynomial L) fieldX a.derivative * algebraMap (Polynomial L) fieldX b.1 -
       algebraMap (Polynomial L) fieldX a * algebraMap (Polynomial L) fieldX b.1.derivative) /
      (algebraMap (Polynomial L) fieldX b.1) ^ 2 :=
  Localization.liftOn_mk _ _ a b
lemma dX_algebraMap (a : Polynomial L) :
    dX (algebraMap (Polynomial L) fieldX a) = algebraMap (Polynomial L) fieldX a.derivative := by
  have hmk : algebraMap (Polynomial L) fieldX a = Localization.mk a 1 :=
    (Localization.mk_one_eq_algebraMap a).symm
  rw [hmk, dX_mk]
  simp
lemma dX_zero : dX (0 : fieldX) = 0 := by
  simpa using dX_algebraMap (0 : Polynomial L)
lemma dX_one : dX (1 : fieldX) = 0 := by
  simpa using dX_algebraMap (1 : Polynomial L)
lemma dX_C (c : L) : dX (algebraMap (Polynomial L) fieldX (Polynomial.C c)) = 0 := by
  rw [dX_algebraMap, Polynomial.derivative_C, map_zero]
lemma dX_add (x y : fieldX) : dX (x + y) = dX x + dX y := by
  refine Localization.induction_on₂ x y (fun ⟨a1, b1⟩ ⟨a2, b2⟩ => ?_)
  rw [Localization.add_mk, dX_mk, dX_mk, dX_mk]
  have hb1 : algebraMap (Polynomial L) fieldX b1.1 ≠ 0 := by
    exact fun h => nonZeroDivisors.ne_zero b1.2 ((IsFractionRing.injective (Polynomial L) fieldX) (h.trans (map_zero _).symm))
  have hb2 : algebraMap (Polynomial L) fieldX b2.1 ≠ 0 := by
    exact fun h => nonZeroDivisors.ne_zero b2.2 ((IsFractionRing.injective (Polynomial L) fieldX) (h.trans (map_zero _).symm))
  simp only [Submonoid.coe_mul, Polynomial.derivative_mul,
    map_add, map_mul]
  field_simp [hb1, hb2]
  ring
lemma dX_mul (x y : fieldX) : dX (x * y) = dX x * y + x * dX y := by
  refine Localization.induction_on₂ x y (fun ⟨a1, b1⟩ ⟨a2, b2⟩ => ?_)
  rw [Localization.mk_mul, dX_mk, dX_mk, dX_mk]
  have hb1 : algebraMap (Polynomial L) fieldX b1.1 ≠ 0 := by
    exact fun h => nonZeroDivisors.ne_zero b1.2 ((IsFractionRing.injective (Polynomial L) fieldX) (h.trans (map_zero _).symm))
  have hb2 : algebraMap (Polynomial L) fieldX b2.1 ≠ 0 := by
    exact fun h => nonZeroDivisors.ne_zero b2.2 ((IsFractionRing.injective (Polynomial L) fieldX) (h.trans (map_zero _).symm))
  have hmk1 : Localization.mk a1 b1 = algebraMap (Polynomial L) fieldX a1 / algebraMap (Polynomial L) fieldX b1.1 := by
    rw [Localization.mk_eq_mk', IsFractionRing.mk'_eq_div]
  have hmk2 : Localization.mk a2 b2 = algebraMap (Polynomial L) fieldX a2 / algebraMap (Polynomial L) fieldX b2.1 := by
    rw [Localization.mk_eq_mk', IsFractionRing.mk'_eq_div]
  rw [hmk1, hmk2]
  simp only [Submonoid.coe_mul, Polynomial.derivative_mul, map_add, map_mul]
  field_simp [hb1, hb2]
  ring
lemma dX_neg (x : fieldX) : dX (-x) = -dX x := by
  have h := dX_add x (-x)
  rw [add_neg_cancel, dX_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm
lemma dX_sub (x y : fieldX) : dX (x - y) = dX x - dX y := by
  rw [sub_eq_add_neg, dX_add, dX_neg, ← sub_eq_add_neg]
lemma dX_pow (x : fieldX) (n : ℕ) : dX (x ^ n) = (n : fieldX) * x ^ (n - 1) * dX x := by
  induction n with
  | zero => simp [dX_one]
  | succ n ih =>
    rw [pow_succ, dX_mul, ih]
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, Nat.cast_succ]
      rw [pow_succ x m]
      ring
end
open K1_14 (L liftPoly)
def pderivX (f : Raw) : Raw :=
  ∑ m ∈ f.support, MvPolynomial.monomial m (dX (f.coeff m))
lemma coeff_pderivX (f : Raw) (m : Fin 5 →₀ ℕ) :
    (pderivX f).coeff m = dX (f.coeff m) := by
  classical
  unfold pderivX
  rw [MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  by_cases hm : m ∈ f.support
  · rw [Finset.sum_eq_single m]
    · simp
    · intro b _ hbm; simp [hbm]
    · intro h; exact (h hm).elim
  · rw [Finset.sum_eq_zero]
    · rw [MvPolynomial.notMem_support_iff.mp hm, dX_zero]
    · intro b hb; simp [show b ≠ m from fun h => hm (h ▸ hb)]
lemma support_pderivX_subset (f : Raw) : (pderivX f).support ⊆ f.support := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, coeff_pderivX] at hm
  rw [MvPolynomial.mem_support_iff]
  intro h0; exact hm (by rw [h0, dX_zero])
lemma pderivX_zero : pderivX 0 = 0 := by ext m; simp [coeff_pderivX, dX_zero]
lemma pderivX_C (c : BaseField) : pderivX (MvPolynomial.C c) = MvPolynomial.C (dX c) := by
  ext m; rw [coeff_pderivX, MvPolynomial.coeff_C, MvPolynomial.coeff_C]
  split_ifs <;> simp [dX_zero]
lemma pderivX_X (i : Fin 5) : pderivX (MvPolynomial.X i) = 0 := by
  ext m; rw [coeff_pderivX, MvPolynomial.coeff_X, AddMonoidAlgebra.coeff_zero]
  split_ifs <;> simp [dX_one, dX_zero]
lemma pderivX_add (f g : Raw) : pderivX (f + g) = pderivX f + pderivX g := by
  ext m; simp [coeff_pderivX, dX_add]
lemma pderivX_neg (f : Raw) : pderivX (-f) = -pderivX f := by
  ext m; simp [coeff_pderivX, dX_neg]
lemma pderivX_sub (f g : Raw) : pderivX (f - g) = pderivX f - pderivX g := by
  ext m; simp [coeff_pderivX, dX_sub]
lemma pderivX_mul (f g : Raw) : pderivX (f * g) = pderivX f * g + f * pderivX g := by
  ext m
  rw [coeff_pderivX]
  change dX ((f * g).coeff m) = (pderivX f * g).coeff m + (f * pderivX g).coeff m
  rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  have hdSum : ∀ (s : Finset ((Fin 5 →₀ ℕ) × (Fin 5 →₀ ℕ))) (h : (Fin 5 →₀ ℕ) × (Fin 5 →₀ ℕ) → BaseField),
      dX (∑ x ∈ s, h x) = ∑ x ∈ s, dX (h x) := by
    intro s h
    induction s using Finset.induction_on with
    | empty => simp [dX_zero]
    | insert a s ha ih => rw [Finset.sum_insert ha, dX_add, ih, Finset.sum_insert ha]
  rw [hdSum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [dX_mul, coeff_pderivX, coeff_pderivX]
lemma dX_eval (x : Fin 5 → BaseField) (f : Raw) :
    dX (MvPolynomial.eval x f) =
      MvPolynomial.eval x (pderivX f) +
        ∑ i : Fin 5, MvPolynomial.eval x (MvPolynomial.pderiv i f) * dX (x i) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [pderivX_C]
  | add p q hp hq =>
    rw [map_add, dX_add, hp, hq, pderivX_add, map_add]
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    ring
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.eval_X, dX_mul, hp, pderivX_mul, pderivX_X, mul_zero, add_zero,
      map_mul, MvPolynomial.eval_X]
    have hpi : ∑ j : Fin 5, MvPolynomial.eval x (MvPolynomial.pderiv j (p * MvPolynomial.X i)) * dX (x j) =
        MvPolynomial.eval x p * dX (x i) +
        (∑ j : Fin 5, MvPolynomial.eval x (MvPolynomial.pderiv j p) * dX (x j)) * x i := by
      rw [Finset.sum_mul]
      have hsplit : ∀ j : Fin 5,
          MvPolynomial.eval x (MvPolynomial.pderiv j (p * MvPolynomial.X i)) * dX (x j) =
          MvPolynomial.eval x p * MvPolynomial.eval x (MvPolynomial.pderiv j (MvPolynomial.X i)) * dX (x j) +
            MvPolynomial.eval x (MvPolynomial.pderiv j p) * dX (x j) * x i := fun j => by
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, MvPolynomial.eval_X]; ring
      simp_rw [hsplit, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single i]
      · simp [MvPolynomial.pderiv_X]
      · intro j _ hji
        rw [MvPolynomial.pderiv_X_of_ne (Ne.symm hji), map_zero, mul_zero, zero_mul]
      · simp
    rw [hpi]; ring
lemma two_mul_hasse2 (g : Polynomial L) :
    (2 : Polynomial L) * hasse2 g = g.derivative.derivative := by
  ext m
  rw [Polynomial.coeff_derivative, Polynomial.coeff_derivative]
  have h2 : ((2 : Polynomial L) * hasse2 g).coeff m = (2 : L) * (hasse2 g).coeff m := by
    rw [show (2 : Polynomial L) = Polynomial.C (2 : L) from (Polynomial.C_ofNat 2).symm, Polynomial.coeff_C_mul]
  rw [h2]
  have hhasse : (hasse2 g).coeff m = (((m + 2).choose 2 : ℕ) : L) * g.coeff (m + 2) := by
    rw [Polynomial.hasseDeriv_coeff]
  rw [hhasse]
  have hch : 2 * (m + 2).choose 2 = (m + 1) * (m + 2) := by
    have h1 := Nat.choose_two_right (m + 2)
    have hsub : m + 2 - 1 = m + 1 := by omega
    rw [hsub] at h1
    have h2dvd : 2 ∣ (m + 2) * (m + 1) := by
      simpa [Nat.mul_comm] using (Nat.even_mul_succ_self (m + 1)).two_dvd
    rw [h1, Nat.mul_div_cancel' h2dvd, Nat.mul_comm]
  have hchL : (2 : L) * (((m + 2).choose 2 : ℕ) : L) = ((m + 1 : ℕ) : L) * ((m + 2 : ℕ) : L) := by
    have := congrArg (Nat.cast (R := L)) hch
    simpa [Nat.cast_mul, Nat.cast_ofNat] using this
  calc (2 : L) * ((((m + 2).choose 2 : ℕ) : L) * g.coeff (m + 2))
      = ((2 : L) * (((m + 2).choose 2 : ℕ) : L)) * g.coeff (m + 2) := by ring
    _ = ((m + 1 : ℕ) : L) * ((m + 2 : ℕ) : L) * g.coeff (m + 2) := by rw [hchL]
    _ = g.coeff (m + 1 + 1) * (↑(m + 1) + 1) * (↑m + 1) := by
        rw [show m + 1 + 1 = m + 2 by omega]; push_cast; ring
end Iris71.Geo.Flow
end
end

/- IrisGeoRaw -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open MvPolynomial
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
def includeRaw : Raw →+* R := MvPolynomial.map (algebraMap BaseField Ω)
theorem raw_injective : Function.Injective includeRaw :=
  map_injective _ (algebraMap BaseField Ω).injective
theorem raw_support (H : Raw) : (includeRaw H).support = H.support :=
  support_map_of_injective H (algebraMap BaseField Ω).injective
theorem raw_eval (H : Raw) (g : Decoders) (s z : K) :
    aeval (point g s z) (includeRaw H) =
      algebraMap BaseField Ω (eval (physicalPoint g s z) H) := by
  rw [aeval_eq_eval,includeRaw,eval_map,eval₂_comp]; rfl
def extract (l : Ω →ₗ[BaseField] BaseField) (F : R) : Raw :=
  ∑ m ∈ F.support, monomial m (l (F.coeff m))
theorem extract_support (l : Ω →ₗ[BaseField] BaseField) (F : R) (m : Fin 5 →₀ ℕ) :
    (extract l F).coeff m = l (F.coeff m) := by
  classical
  rw [extract,coeff_sum,Finset.sum_eq_single m,coeff_monomial,ite_eq_left rfl]
  · intro n _ h
    simp [coeff_monomial,h]
  · intro h
    simp [notMem_support_iff.mp h]
theorem extract_eval (l : Ω →ₗ[BaseField] BaseField) (F : R) (G : Decoders) (s z : K) :
    eval (physicalPoint G s z) (extract l F) = l (aeval (point G s z) F) := by
  rw [extract,map_sum,aeval_eq_eval,eval_eq,map_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hh := map_smul l
    (∏ i ∈ m.support, physicalPoint G s z i ^ m i) (F.coeff m)
  rw [Algebra.smul_def,smul_eq_mul,map_prod] at hh
  simp only [map_pow] at hh
  rw [eval_monomial,mul_comm (F.coeff m),mul_comm (l (F.coeff m))]
  exact hh.symm
structure Lift (F : R) (H : Raw) : Prop where
  source : ∃ l, H = extract l F
  live : H ≠ 0
  small : (includeRaw H).support ⊆ F.support
  zeros : ∀ (G : Decoders) (s z : K), aeval (point G s z) F = 0 →
    eval (physicalPoint G s z) H = 0
variable {F Q : R} {H : Raw}
theorem choose_lift (h : F ≠ 0) : ∃ H : Raw, Lift F H := by
  obtain ⟨m,hm⟩ := support_nonempty.mpr h
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_ne_zero BaseField (mem_support_iff.mp hm)
  refine ⟨extract l F,⟨l,rfl⟩,?_,?_,?_⟩
  · intro hz
    exact hl (by rw [← extract_support,hz];rfl)
  · rw [raw_support]
    intro n hn
    rw [mem_support_iff,extract_support] at hn
    exact mem_support_iff.mpr fun h => hn (by rw [h,map_zero])
  · intro G s z hz
    rw [extract_eval,hz,map_zero]
theorem Lift.ne (h : Lift F H) : includeRaw H ≠ 0 :=
  fun he => h.live (raw_injective (he.trans (map_zero _).symm))
theorem Lift.proportional (h : Lift F H) (hd : F ∣ includeRaw H) :
    ∃ a : Ω, a ≠ 0 ∧ includeRaw H = C a * F := by
  obtain ⟨k,hk⟩ := hd
  have hn := h.ne
  rw [hk] at hn
  have ht : (includeRaw H).totalDegree ≤ F.totalDegree := Finset.sup_mono h.small
  rw [hk,totalDegree_mul_of_isDomain (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at ht
  have hc := totalDegree_eq_zero_iff_eq_C.mp (show k.totalDegree = 0 by omega)
  refine ⟨k.coeff 0,?_,hk.trans (by rw [mul_comm];exact congrArg (· * F) hc)⟩
  intro hz
  exact right_ne_zero_of_mul hn (hc.trans (by rw [hz,map_zero]))
end Iris71.Geo.Flow
end
end

/- IrisGeoOperator -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open MvPolynomial
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
def slope (H : Raw) : Raw := 2 * pderiv 1 H
def drift (H : Raw) : Raw := pderivX H + MvPolynomial.X 1 * pderiv 0 H
def move (H : Raw) : Raw := drift H + MvPolynomial.X 2 * slope H
theorem move_mul (H K : Raw) : move (H*K) = move H*K + H*move K := by
  simp only [move,drift,slope,pderivX_mul,Derivation.leibniz,smul_eq_mul]
  ring
def coords (g : Polynomial L) (c : L) (n : ℕ) : Fin 5 → BaseField :=
  let ι := algebraMap (Polynomial L) BaseField
  let y := ι (Polynomial.C c)
  ![ι g, ι g.derivative, ι (Polynomial.hasseDeriv 2 g), y, y^n]
variable {g : Polynomial L} {c : L} {n : ℕ}
theorem phys0 : dX (coords g c n 0) = coords g c n 1 :=
  dX_algebraMap g
theorem phys1 : dX (coords g c n 1) = 2*coords g c n 2 := by
  let ι := algebraMap (Polynomial L) BaseField
  change dX (ι g.derivative) = 2 * ι (Polynomial.hasseDeriv 2 g)
  rw [dX_algebraMap,← two_mul_hasse2,map_mul,map_ofNat]
theorem phys3 : dX (coords g c n 3) = 0 := dX_C c
theorem phys4 : dX (coords g c n 4) = 0 := by
  change dX (coords g c n 3 ^ n) = 0
  rw [dX_pow,phys3,mul_zero]
theorem coords_eval (H : Raw) (hw : degreeOf 2 H = 0) :
    eval (coords g c n) (move H) = dX (eval (coords g c n) H) := by
  have hw' : pderiv 2 H = 0 := pderiv_eq_zero_of_notMem_vars
    (fun h => mem_vars_iff_degreeOf_ne_zero.mp h hw)
  rw [dX_eval,Fin.sum_univ_succ,Fin.sum_univ_four]
  change _ = _ + (eval (coords g c n) (pderiv 0 H)* dX (coords g c n 0)+
    (eval (coords g c n) (pderiv 1 H)* dX (coords g c n 1) +
      eval (coords g c n) (pderiv 2 H)* dX (coords g c n 2) +
      eval (coords g c n) (pderiv 3 H)* dX (coords g c n 3) +
      eval (coords g c n) (pderiv 4 H)* dX (coords g c n 4)))
  rw [phys0,phys1,phys3,phys4,hw']
  simp only [move,slope,drift,map_add,map_mul,map_ofNat,eval_X,map_zero]
  ring
theorem move_eval (G : Decoders) (s z : K) (H : Raw) (hw : degreeOf 2 H = 0) :
    eval (physicalPoint G s z) (move H) = dX (eval (physicalPoint G s z) H) :=
  coords_eval (g:=liftPoly (G z)) (c:=algebraMap K L (z-s)) (n:=p7000) H hw
end Iris71.Geo.Flow
end
end

/- IrisGeoMoveBox -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open MvPolynomial Atlas71 Atlas71.Multi Submodule
variable {F : R} {H : Raw} {x y a b : ℕ} {m : Fin 5 →₀ ℕ}
def Fits (H : Raw) (x y a b : ℕ) : Prop :=
  ∀ m ∈ H.support, m 0+m 1 ≤ x ∧ m 1 ≤ y ∧ m 2 = 0 ∧ m 3 ≤ a ∧ m 4 ≤ b
theorem Lift.fits (h : Lift F H) (hw : degreeOf 2 F = 0) :
    Fits H (planeX F) (planeY F) (planeA F) (planeB F) := by
  intro m hm
  have hf := h.small ((raw_support H).symm ▸ hm)
  have hx : m 0 + m 1 + m 2 ≤ planeX F := Finset.le_sup (f:=jetF slots) hf
  exact ⟨(Nat.le_add_right _ _).trans hx,degreeOf_le_iff.mp le_rfl m hf,
    Nat.eq_zero_of_le_zero (degreeOf_le_iff.mp hw.le m hf),
    degreeOf_le_iff.mp le_rfl m hf,degreeOf_le_iff.mp le_rfl m hf⟩
theorem Fits.free (h : Fits H x y a b) : degreeOf 2 H = 0 :=
  Nat.eq_zero_of_le_zero (degreeOf_le_iff.mpr fun m hm => (h m hm).2.2.1.le)
theorem Fits.occurs (h : Fits H x y a b) : includeRaw H ∈ slab x y a b := by
  have hx : restrictSupport Ω (H.support : Set (Fin 5 →₀ ℕ)) ≤ slab x y a b := by
    rw [restrictSupport_eq_span]
    apply span_le.mpr
    rintro _ ⟨m,hm,rfl⟩
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h m hm
    exact slab_term m h₁ h₂ h₃ h₄ h₅
  apply hx
  rw [mem_restrictSupport_iff,raw_support]
theorem Fits.widen (h : Fits H x y a b) : Fits H x (min x (y+1)) a b := by
  intro m hm
  obtain ⟨h₁,h₂,h₃⟩ := h m hm
  exact ⟨h₁,by omega,h₃⟩
theorem Fits.vertical (h : Fits H x y a b) : Fits (pderiv 1 H) (x-1) (y-1) a b := by
  intro m hm
  have hu := h _ (support_partial hm)
  simp only [Finsupp.add_apply,Finsupp.single_eq_same,Finsupp.single_eq_of_ne (by decide : (0:Fin 5) ≠ 1),
    Finsupp.single_eq_of_ne (by decide : (2:Fin 5) ≠ 1),
    Finsupp.single_eq_of_ne (by decide : (3:Fin 5) ≠ 1),
    Finsupp.single_eq_of_ne (by decide : (4:Fin 5) ≠ 1),add_zero] at hu
  omega
theorem Fits.shift (h : Fits H x y a b) : Fits (MvPolynomial.X 1 * pderiv 0 H) x (y+1) a b := by
  intro m hm
  rw [support_X_mul] at hm
  obtain ⟨n,hn,rfl⟩ := Finset.mem_map.mp hm
  have hu := h _ (support_partial hn)
  change (Finsupp.single (1 : Fin 5) (1:ℕ)+n) 0 + (Finsupp.single (1 : Fin 5) (1:ℕ)+n) 1 ≤ x ∧
    (Finsupp.single (1 : Fin 5) (1:ℕ)+n) 1 ≤ y+1 ∧ (Finsupp.single (1 : Fin 5) (1:ℕ)+n) 2 = 0 ∧
    (Finsupp.single (1 : Fin 5) (1:ℕ)+n) 3 ≤ a ∧ (Finsupp.single (1 : Fin 5) (1:ℕ)+n) 4 ≤ b
  simp at hu ⊢
  omega
theorem Fits.drift (h : Fits H x y a b) : Fits (Flow.drift H) x (min x (y+1)) a b := by
  intro m hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with hh|hh
  · exact h.widen m (support_pderivX_subset H hh)
  obtain ⟨h₁,h₂,h₃⟩ := h.shift _ hh
  exact ⟨h₁,by omega,h₃⟩
theorem Fits.slope (h : Fits H x y a b) :
    includeRaw (Flow.slope H) ∈ slab (x-1) (y-1) a b := by
  rw [Flow.slope,map_mul,map_ofNat,two_mul]
  exact add_mem h.vertical.occurs h.vertical.occurs
theorem Fits.polar (h : Fits H x y a b) (hxy : y ≤ x) (hy : 0 < y) :
    PolarData (includeRaw (move H)) (includeRaw (Flow.drift H))
      (includeRaw (Flow.slope H)) x y a b := by
  refine ⟨hxy,hy,?_,h.drift.occurs,h.slope⟩
  rw [move,map_add,map_mul,show includeRaw (MvPolynomial.X 2) = MvPolynomial.X 2 from map_X ..]
theorem Fits.direct (h : Fits H x y a b) (hxy : y ≤ x) (hy : 0 < y) :
    PolarData (includeRaw H) (includeRaw H) 0 x y a b :=
  ⟨hxy,hy,by rw [mul_zero,add_zero],h.widen.occurs,zero_mem _⟩
end Iris71.Geo.Flow
end
end

/- IrisGeoProbe -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open MvPolynomial Atlas71.Multi
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {Z₀ : Ideal R} {F Q N D : R} {H : Raw} {d : ℕ}
theorem nat_ne {n : ℕ} (hn : 0 < n) (hp : n < p7000) : (n:Ω) ≠ 0 := by
  let : CharP Ω K1.p := charP_of_injective_ringHom label.injective K1.p
  rw [Ne,CharP.cast_eq_zero_iff Ω K1.p]
  exact fun h => hp.not_ge (Nat.le_of_dvd hn h)
theorem raw_var (i : Fin 5) (H : Raw) : degreeOf i (includeRaw H) = degreeOf i H := by
  rw [degreeOf_eq_sup,degreeOf_eq_sup,raw_support]
theorem Lift.regular (l : Lift F H) (hy : 0 < planeY F) (hp : planeY F < p7000)
    (hw : degreeOf 2 F = 0) (hd : F ∣ includeRaw H) :
    degreeOf 2 (includeRaw (slope H)) = 0 ∧ ¬ F ∣ includeRaw (slope H) := by
  obtain ⟨a,ha,he⟩ := l.proportional hd
  have h₁ : degreeOf 1 (includeRaw H) = planeY F := by
    rw [he,degreeOf_mul_eq (by simpa using ha) (ne_zero_of_dvd_ne_zero l.ne hd),
      degreeOf_C,zero_add];rfl
  have h₀ : pderiv 1 (includeRaw H) ≠ 0 :=
    pderiv_ne_zero_of_natCast_ne_zero _ _ (by rw [h₁]; exact nat_ne hy hp)
  have h₂ : (2:R) ≠ 0 := by
    have hn : (2:Ω) ≠ 0 := by simpa using nat_ne (n:=2) (by decide) (by decide)
    rw [show (2 : R) = C (2:Ω) by rw [map_ofNat]]
    exact fun h => hn (C_injective _ _ (h.trans (map_zero _).symm))
  have hs : includeRaw (slope H) = 2 * pderiv 1 (includeRaw H) := by
    rw [slope,map_mul,map_ofNat,includeRaw,pderiv_map]
  have hx (i : Fin 5) : degreeOf i (includeRaw (slope H)) = degreeOf i (pderiv 1 (includeRaw H)) := by
    rw [hs,degreeOf_mul_eq h₂ h₀,show (2:R) = C (2:Ω) by rw [map_ofNat],degreeOf_C,zero_add]
  constructor
  · rw [hx]
    apply Nat.eq_zero_of_le_zero
    apply (deriv_degree 2 1 _).trans
    rw [raw_var,(l.fits hw).free]
  intro h
  have hr := var_dvd 1 h (by rw [hs];exact mul_ne_zero h₂ h₀)
  rw [hx] at hr
  have ht := hr.trans (degreeOf_pderiv_le_sub_one _ _)
  rw [h₁] at ht
  exact (Nat.sub_lt hy (by decide : 0 < 1)).not_ge ht
structure Probe (Z₀ : Ideal R) (F Q N D : R) : Prop where
  polar : PolarData Q N D (planeX F) (planeY F) (planeA F) (planeB F)
  regular : Q ∈ Z₀ → D ∉ Z₀
  rule : ∃ H : Raw, Lift F H ∧ (Q = includeRaw H ∨ Q = includeRaw (move H))
theorem Probe.eval (a : Probe Z₀ F Q N D) (hw : degreeOf 2 F = 0) (G : Decoders) (s z : K)
    (hf : aeval (point G s z) F = 0) : aeval (point G s z) Q = 0 := by
  obtain ⟨H,l,rfl|rfl⟩ := a.rule
  · rw [raw_eval,l.zeros G s z hf,map_zero]
  rw [raw_eval,move_eval _ _ _ _ (l.fits hw).free,l.zeros G s z hf,dX_zero,map_zero]
theorem probe (q : PlaneLaw Z₀ F d) (hy : 0 < planeY F) (hp : planeY F < p7000) :
    ∃ Q N D, Probe Z₀ F Q N D := by
  obtain ⟨H,l⟩ := choose_lift q.prime.ne_zero
  have hb := l.fits q.free
  by_cases hd : F ∣ includeRaw H
  · obtain ⟨hw,hn⟩ := l.regular hy hp q.free hd
    exact ⟨_,_,_,hb.polar q.xy hy,fun _ hm => hn ((q.test _ hw).mp hm),H,l,.inr rfl⟩
  · have hw := (raw_var 2 H).trans hb.free
    exact ⟨_,_,_,hb.direct q.xy hy,fun hm => (hd ((q.test _ hw).mp hm)).elim,H,l,.inl rfl⟩
end Iris71.Geo.Flow
end
end

/- IrisGeoFold -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open MvPolynomial
local notation "v" => MvPolynomial.X
variable {J₀ : Ideal R} {F : R} {H : Raw} {n : ℕ}
variable {A : Type} [Field A]
def put (A : Type) [Field A] (n : ℕ) :
    MvPolynomial (Fin 5) A →ₐ[A] MvPolynomial (Fin 5) A :=
  aeval (fun i => if i = (4:Fin 5) then v 3 ^ n else v i)
theorem put_X (i : Fin 5) : put A n (v i) = if i = 4 then v 3 ^ n else v i :=
  aeval_X _ i
theorem put_C (c : A) : put A n (C c) = C c := aeval_C _ _
theorem put_mem (h : v 3 ^ n - v 4 ∈ J₀) (F : R) : put Ω n F ∈ J₀ ↔ F ∈ J₀ := by
  let π : R →ₐ[Ω] R ⧸ J₀ := Ideal.Quotient.mkₐ Ω J₀
  have h₀ : π (v 3 ^ n) = π (v 4) := Ideal.Quotient.eq.mpr h
  have he : π.comp (put Ω n) = π := by
    ext i
    rw [AlgHom.comp_apply,put_X]
    split
    · subst i;exact h₀
    exact rfl
  rw [← Ideal.Quotient.eq_zero_iff_mem,← Ideal.Quotient.eq_zero_iff_mem]
  exact iff_of_eq (congrArg (· = 0) (DFunLike.congr_fun he F))
theorem raw_put (n : ℕ) (H : Raw) :
    includeRaw (put BaseField n H) = put Ω n (includeRaw H) := by
  induction H using MvPolynomial.induction_on with
  | C c => rw [put_C,includeRaw,map_C,put_C]
  | add f g hf hg => rw [map_add,map_add,hf,hg,map_add,map_add]
  | mul_X f i hf =>
    rw [map_mul,map_mul,hf,map_mul,map_mul,put_X,includeRaw,map_X,put_X]
    split <;> simp only [map_pow,map_X]
theorem extract_add (l : Ω →ₗ[BaseField] BaseField) (F G : R) :
    extract l (F+G) = extract l F + extract l G := by
  ext m
  simp [extract_support]
theorem extract_mul (l : Ω →ₗ[BaseField] BaseField) (F : R) (H : Raw) :
    extract l (F*includeRaw H) = extract l F * H := by
  ext m
  rw [extract_support,coeff_mul,coeff_mul,map_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [includeRaw,coeff_map,extract_support,mul_comm,mul_comm _ (H.coeff z.2),← Algebra.smul_def,
    map_smul,smul_eq_mul]
theorem extract_C (l : Ω →ₗ[BaseField] BaseField) (c : Ω) :
    extract l (C c) = C (l c) := by
  ext m
  rw [extract_support,coeff_C,coeff_C]
  split <;> simp
theorem extract_put (l : Ω →ₗ[BaseField] BaseField) (n : ℕ) (F : R) :
    extract l (put Ω n F) = put BaseField n (extract l F) := by
  induction F using MvPolynomial.induction_on with
  | C c => rw [put_C,extract_C,put_C]
  | add f g hf hg => rw [map_add,extract_add,hf,hg,extract_add,map_add]
  | mul_X f i hf =>
    rw [show (v i:R) = includeRaw (v i) from (map_X ..).symm,
      map_mul,← raw_put,extract_mul,hf,extract_mul,map_mul]
theorem Lift.inherit (h : Lift F H) (n : ℕ) (J : Raw)
    (hd : includeRaw J ∣ put Ω n F) : J ∣ put BaseField n H := by
  obtain ⟨l,rfl⟩ := h.source
  obtain ⟨q,hq⟩ := hd
  rw [← extract_put,hq,mul_comm,extract_mul]
  exact dvd_mul_left ..
end Iris71.Geo.Flow
end
end
end

section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisGeoSuccession -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open MvPolynomial
local notation "v" => MvPolynomial.X
variable {J Z₀ : Ideal R} {F F' Q N D : R} {H : Raw} {n : ℕ}
theorem move_add (H K : Raw) : move (H+K) = move H + move K := by
  simp only [move,drift,slope,pderivX_add,map_add]
  ring
theorem move_C (c : BaseField) : move (C c) = C (dX c) := by
  simp [move,slope,drift,pderivX_C]
theorem move_X (i : Fin 5) : move (v i) =
    if i = 0 then v 1 else if i = 1 then 2*v 2 else 0 := by
  fin_cases i <;> simp [move,slope,drift,pderivX_X,pderiv_X]; ring
theorem move_power (n : ℕ) : move (v 3 ^ n) = 0 := by
  induction n with
  | zero => rw [pow_zero,← map_one C,move_C,dX_one,map_zero]
  | succ n ih => rw [pow_succ,move_mul,ih,move_X];norm_num
theorem move_put (n : ℕ) (H : Raw) :
    put BaseField n (move H) = move (put BaseField n H) := by
  induction H using MvPolynomial.induction_on with
  | C c => rw [move_C,put_C,put_C,move_C]
  | add f g hf hg => rw [move_add,map_add,hf,hg,map_add,move_add]
  | mul_X f i hf =>
    rw [move_mul,map_add,map_mul,map_mul,hf,map_mul,move_mul]
    have hv : put BaseField n (move (v i)) = move (put BaseField n (v i)) := by
      fin_cases i <;> simp [put_X,move_X,move_power,map_ofNat]
    rw [hv]
theorem Lift.carries (l : Lift F' H) (hd : F' ∣ includeRaw H) (hf : F' ∣ put Ω n F) :
    includeRaw H ∣ put Ω n F := by
  obtain ⟨a,ha,he⟩ := l.proportional hd
  obtain ⟨k,hk⟩ := hf
  refine ⟨C a⁻¹*k,?_⟩
  rw [hk,he,mul_mul_mul_comm,← map_mul,mul_inv_cancel₀ ha,map_one,one_mul]
theorem Lift.passes (l : Lift F' H) (a : Probe Z₀ F Q N D)
    (hp : v 3 ^ n - v 4 ∈ J) (hf : F' ∣ put Ω n F) (hd : F' ∣ includeRaw H)
    (hh : includeRaw H ∈ J) (hq : Q ∉ J) : includeRaw (move H) ∉ J := by
  intro hv
  obtain ⟨W,t,hW⟩ := a.rule
  obtain ⟨k,hk⟩ := t.inherit n H (l.carries hd hf)
  apply hq
  rw [← put_mem hp]
  rcases hW with rfl|rfl
  · rw [← raw_put,hk,map_mul]
    exact J.mul_mem_right _ hh
  rw [← raw_put,move_put,hk,move_mul,map_add,map_mul,map_mul]
  exact J.add_mem (J.mul_mem_right _ hv) (J.mul_mem_right _ hh)
end Iris71.Geo.Flow
end
end

/- IrisGeoFoldSupport -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open MvPolynomial Atlas71 Atlas71.Multi Submodule
local notation "v" => MvPolynomial.X
local notation "Mon" => Fin 5 →₀ ℕ
variable {F J : R} {n : ℕ}
theorem put_ne (hf : F ≠ 0) (ha : planeA F < n) : put Ω n F ≠ 0 := by
  let q : R := v 3 ^ n - v 4
  have he : degreeOf 3 q = n := by
    have hx : degreeOf 3 (-(v 4 : R)) = 0 := by simp; exact degreeOf_X_of_ne (by decide)
    rw [show q = _ + _ from sub_eq_add_neg ..,
      degreeOf_add_eq_of_degreeOf_lt,degreeOf_X_self_pow]
    rw [hx,degreeOf_X_self_pow]
    exact (Nat.zero_le _).trans_lt ha
  intro h
  let I := Ideal.span {q}
  have hq : q ∈ I := Ideal.subset_span (Set.mem_singleton q)
  have hm : F ∈ I := (put_mem hq F).mp (by rw [h];exact I.zero_mem)
  have hd := var_dvd 3 (Ideal.mem_span_singleton.mp hm) hf
  exact ha.not_ge (he ▸ hd)
def relocate (n : ℕ) (m : Mon) : Mon :=
  Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) + Finsupp.single 2 (m 2) +
  Finsupp.single 3 (m 3+n*m 4)
theorem put_term (n : ℕ) (m : Mon) :
    put Ω n (monomial m 1) = monomial (relocate n m) 1 := by
  rw [five_term,five_term]
  simp only [map_mul,map_pow,put_X]
  simp [relocate,pow_add,pow_mul]
theorem put_support (n : ℕ) (F : R) {m : Mon} (hm : m ∈ (put Ω n F).support) :
    ∃ a ∈ F.support, relocate n a = m := by
  let T := restrictSupport Ω (relocate n '' (F.support : Set Mon))
  have he : restrictSupport Ω (F.support : Set Mon) ≤ T.comap (put Ω n).toLinearMap := by
    rw [restrictSupport_eq_span]
    apply span_le.mpr
    rintro _ ⟨a,ha,rfl⟩
    change put Ω n (monomial a 1) ∈ T
    rw [put_term]
    apply (mem_restrictSupport_iff Ω).mpr
    intro b hb
    exact ⟨a,ha,by simpa using hb⟩
  have hx : put Ω n F ∈ T := he ((mem_restrictSupport_iff Ω).mpr (fun _ hx => hx))
  exact (mem_restrictSupport_iff Ω).mp hx hm
theorem put_free (F : R) (n : ℕ) : degreeOf 4 (put Ω n F) = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply degreeOf_le_iff.mpr
  intro m hm
  obtain ⟨a,_,rfl⟩ := put_support _ _ hm
  simp [relocate]
theorem put_degree {i : Fin 5} (hi : i < 3) (F : R) (n : ℕ) :
    degreeOf i (put Ω n F) ≤ degreeOf i F := by
  apply degreeOf_le_iff.mpr
  intro m hm
  obtain ⟨a,ha,rfl⟩ := put_support _ _ hm
  have he : relocate n a i = a i := by fin_cases i <;> simp_all [relocate]
  rw [he]
  exact degreeOf_le_iff.mp le_rfl _ ha
theorem put_width (F : R) (n : ℕ) : planeX (put Ω n F) ≤ planeX F := by
  apply Finset.sup_le
  intro m hm
  obtain ⟨a,ha,rfl⟩ := put_support _ _ hm
  have he : jetF slots (relocate n a) = jetF slots a := by
    change relocate n a 0 + relocate n a 1 + relocate n a 2 = a 0+a 1+a 2
    simp [relocate]
  rw [he]
  exact Finset.le_sup (f:=jetF slots) ha
theorem width_dvd (hh : F ∣ J) (hj : J ≠ 0) : planeX F ≤ planeX J := by
  obtain ⟨q,rfl⟩ := hh
  rw [planeX,planeX,wt,wt,sup_weight_mul_field _ (jetF_add slots)
    (left_ne_zero_of_mul hj) (right_ne_zero_of_mul hj)]
  exact Nat.le_add_right _ _
end Iris71.Geo.Flow
end
end

/- IrisGeoBranch -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open MvPolynomial Atlas71 Atlas71.Multi Koala73.Geometry
local notation "v" => MvPolynomial.X
variable {J Z₀ : Ideal R} {F Q F' : R} {n d : ℕ}
def branchVar : Fin 3 → Fin 5 := ![0,1,3]
def pairVar : Fin 2 → Fin 5 := ![0,1]
local notation "π" => (rename branchVar : MvPolynomial (Fin 3) Ω →ₐ[Ω] R)
local notation "ι" => (rename pairVar : MvPolynomial (Fin 2) Ω →ₐ[Ω] R)
structure Branch (J : Ideal R) (Q : R) : Prop where
  prime : Prime Q
  free : degreeOf 2 Q = 0
  omitted : degreeOf 4 Q = 0
  test : ∀ P : R, degreeOf 2 P = 0 → degreeOf 4 P = 0 → (P ∈ J ↔ Q ∣ P)
theorem Branch.mem (b : Branch J Q) : Q ∈ J := (b.test Q b.free b.omitted).mpr dvd_rfl
theorem Branch.xy (b : Branch J Q) : planeY Q ≤ planeX Q := by
  rw [← local_vertical b.free,← local_total b.free]
  exact Plane.vertical_le_total _
theorem branch_injective : Function.Injective branchVar := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide
theorem branch_pre (hw : degreeOf 2 Q = 0) (ht : degreeOf 4 Q = 0) : ∃ f, π f = Q := by
  apply exists_rename_eq_of_vars_subset_range _ _ branch_injective
  intro i hi
  have hn := mem_vars_iff_degreeOf_ne_zero.mp hi
  fin_cases i
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact (hn hw).elim
  · exact ⟨2,rfl⟩
  · exact (hn ht).elim
theorem branch_dim (hp : J.IsPrime) (hd : dim J = 2) (hi : J.comap ι = ⊥) :
    dim (J.comap π) = 2 := by
  let τ : MvPolynomial (Fin 2) Ω →ₐ[Ω] MvPolynomial (Fin 3) Ω := rename Fin.castSucc
  have he : (π).comp τ = ι := by
    ext i
    rw [AlgHom.comp_apply,show τ (v i) = v (Fin.castSucc i) from rename_X ..,rename_X,rename_X]
    fin_cases i <;> rfl
  have hl := dim_pullback τ (hp.comap π)
  have hi' : (J.comap π).comap τ = ⊥ := by
    change J.comap ((π).comp τ) = ⊥
    exact (congrArg (fun q : MvPolynomial (Fin 2) Ω →ₐ[Ω] R => J.comap q) he).trans hi
  rw [hi',dim_zero_ideal,Fintype.card_fin] at hl
  exact ((dim_pullback π hp).trans hd.le).antisymm hl
theorem branch (hp : J.IsPrime) (hd : dim J = 2) (hi : J.comap ι = ⊥) :
    ∃ Q, Branch J Q := by
  obtain ⟨q,hq,he⟩ := prime_view hp branch_injective
    (show dim (J.comap π)+1 = Fintype.card (Fin 3) by rw [branch_dim hp hd hi,Fintype.card_fin])
  have hh (i : Fin 5) (hn : ∀ j, branchVar j ≠ i) : degreeOf i (π q) = 0 := by
    by_contra hu
    obtain ⟨j,_,hv⟩ := mem_vars_rename _ _ (mem_vars_iff_degreeOf_ne_zero.mpr hu)
    exact hn j hv
  refine ⟨π q,hq,hh 2 (by intro j;fin_cases j <;> decide),
    hh 4 (by intro j;fin_cases j <;> decide),?_⟩
  intro P hw ht
  obtain ⟨f,rfl⟩ := branch_pre hw ht
  change f ∈ J.comap π ↔ _
  rw [he,← pull_span branch_injective q,Ideal.mem_comap,Ideal.mem_span_singleton]
theorem Branch.specializes (b : Branch J Q) (h : v 3 ^ n - v 4 ∈ J)
    (hf : F ∈ J) (hw : degreeOf 2 F = 0) : Q ∣ put Ω n F :=
  (b.test _ (Nat.eq_zero_of_le_zero ((put_degree (by decide : (2 : Fin 5) < 3) F n).trans hw.le))
    (put_free _ _)).mp ((put_mem h F).mpr hf)
theorem Branch.widths (b : Branch J Q) (h : v 3 ^ n - v 4 ∈ J) (q : PlaneLaw Z₀ F d)
    (hl : Z₀ ≤ J) (ha : planeA F < n) : planeX Q ≤ planeX F ∧ planeY Q ≤ planeY F := by
  have hh := b.specializes h (hl q.mem) q.free
  have hn := put_ne q.prime.ne_zero ha
  exact ⟨(width_dvd hh hn).trans (put_width ..),
    (var_dvd 1 hh hn).trans (put_degree (by decide) _ _)⟩
end Iris71.Geo.Flow
end
end

/- IrisGeoSuccessor -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open MvPolynomial Atlas71 Atlas71.Multi Koala73.Geometry
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
local notation "v" => MvPolynomial.X
variable {J Z₀ : Ideal R} {F Q N D F' : R} {n d : ℕ}
theorem Branch.successor (b : Branch J F') (h : v 3 ^ n - v 4 ∈ J)
    (q : PlaneLaw Z₀ F d) (hl : Z₀ ≤ J) (a : Probe Z₀ F Q N D)
    (hq : Q ∉ J) (hy : 0 < planeY F') :
    ∃ Q' N' D', Q' ∉ J ∧
      PolarData Q' N' D' (planeX F') (planeY F') (planeA F') 0 ∧
      ∀ (G : Decoders) (s z : K), aeval (point G s z) F' = 0 → aeval (point G s z) Q' = 0 := by
  obtain ⟨H,l⟩ := choose_lift b.prime.ne_zero
  have hb : Fits H (planeX F') (planeY F') (planeA F') 0 := by
    have hh := l.fits b.free
    rw [planeB,b.omitted] at hh
    exact hh
  by_cases hh : includeRaw H ∈ J
  · have he : degreeOf 4 H = 0 :=
      Nat.eq_zero_of_le_zero (degreeOf_le_iff.mpr (fun _ hm => (hb _ hm).2.2.2.2))
    have hd := (b.test _ ((raw_var 2 H).trans hb.free) ((raw_var 4 H).trans he)).mp hh
    exact ⟨_,_,_,l.passes a h (b.specializes h (hl q.mem) q.free) hd hh hq,
      hb.polar b.xy hy,fun G s z hf => by rw [raw_eval,move_eval _ _ _ _ hb.free,
        l.zeros G s z hf,dX_zero,map_zero]⟩
  exact ⟨_,_,_,hh,hb.direct b.xy hy,fun G s z hf => by rw [raw_eval,l.zeros G s z hf,map_zero]⟩
end Iris71.Geo.Flow
end
end

/- IrisGeoOneSeed -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open MvPolynomial Atlas71 Atlas71.Multi Koala73.Geometry
open Plane (takeUV insertUV Triple)
local notation "v" => MvPolynomial.X
local notation "Biv" => Polynomial (Polynomial (Generic 1))
local notation "Quad" => MvPolynomial (Fin 4) (Generic 1)
local notation "toFour" => (rename Fin.castSucc : Triple (Generic 1) →ₐ[Generic 1] Quad)
variable {J : Ideal R} {F : R} {A : Triple (Generic 1)}
theorem putS_degree (i : Fin 4) (F : R) :
    degreeOf i (generic slotsS Ω F) = degreeOf (slotsS (.inl i)) F := by
  rw [degreeOf_eq_sup,degreeOf_eq_sup]
  exact wt_generic slotsS (fun m => m i) F
theorem Branch.remove (q : Branch J F) : ∃ A : Triple (Generic 1), toFour A = generic slotsS Ω F := by
  apply exists_rename_eq_of_vars_subset_range _ _ (Fin.castSucc_injective 3)
  intro i hi
  have hh := mem_vars_iff_degreeOf_ne_zero.mp hi
  rw [putS_degree] at hh
  fin_cases i
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  exact (hh q.omitted).elim
theorem from_four (h : toFour A = generic slotsS Ω F) (i : Fin 3) :
    degreeOf i A = degreeOf (slotsS (.inl i.castSucc)) F := by
  rw [← putS_degree,← h,degreeOf_rename_of_injective (Fin.castSucc_injective 3)]
theorem from_four_width (h : toFour A = generic slotsS Ω F) :
    wt (fun m => m 0+m 1+m 2) A = planeX F := by
  have he : wt (fun m => m 0+m 1+m 2) (generic slotsS Ω F) = planeX F :=
    wt_generic slotsS _ _
  rw [← he,← h,wt,wt,support_rename_of_injective (Fin.castSucc_injective 3),Finset.sup_image]
  symm
  apply Finset.sup_congr rfl
  intro a _
  change Finsupp.mapDomain Fin.castSucc a (Fin.castSucc 0)+
    Finsupp.mapDomain Fin.castSucc a (Fin.castSucc 1)+
    Finsupp.mapDomain Fin.castSucc a (Fin.castSucc 2) = _
  rw [Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective 3),
    Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective 3),
    Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective 3)]
theorem from_four_prime (h : Prime (toFour A)) : Prime A := by
  have hr (B C : Triple (Generic 1)) (hd : toFour B ∣ toFour C) : B ∣ C := by
    have he := pull_span (K:=Generic 1) (Fin.castSucc_injective 3) B
    rw [← Ideal.mem_span_singleton,← he]
    exact Ideal.mem_span_singleton.mpr hd
  refine ⟨fun hz => h.ne_zero (by rw [hz,map_zero]),fun hu => h.not_isUnit (hu.map _),?_⟩
  intro a b hab
  have ht := map_dvd (toFour) hab
  rw [map_mul] at ht
  exact (h.dvd_or_dvd ht).imp (hr _ _) (hr _ _)
theorem Branch.over (q : Branch J F) (hp : J.IsPrime) (hs : Nonconstant J 3) :
    ∃ P : Biv, Prime P ∧ P.natDegree = planeY F ∧ Plane.total P = planeX F ∧
      toFour (insertUV (Generic 1) P) = generic slotsS Ω F := by
  obtain ⟨A,ha⟩ := q.remove
  have hw : degreeOf 2 A = 0 := (from_four ha 2).trans q.free
  have hh : Ideal.span {F} ≤ J := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr q.mem)
  have hi : independent slotsS (Ideal.span {F}) := by
    apply bot_unique
    exact (Ideal.comap_mono hh).trans (show _ = ⊥ from independent_slotsS hp hs).le
  have hm := (generic_prime slotsS ((Ideal.span_singleton_prime q.prime.ne_zero).mpr q.prime) hi).1
  rw [Ideal.map_span,Set.image_singleton,← ha] at hm
  have hn := (map_ne_zero_iff _ (generic_injective slotsS Ω)).mpr q.prime.ne_zero
  rw [← ha] at hn
  refine ⟨takeUV (Generic 1) A,Plane.take_prime hw (from_four_prime
    ((Ideal.span_singleton_prime hn).mp hm)),?_,?_,?_⟩
  · rw [Plane.uv_vert hw];exact from_four ha 1
  · rw [Plane.uv_total hw];exact from_four_width ha
  · rw [Plane.insert_take hw,ha]
end Iris71.Geo.Flow
end
end

/- IrisGeoBranchRead -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Submodule MvPolynomial Atlas71 Atlas71.Multi Koala73.Geometry
open Plane (takeUV insertUV Triple)
local notation "v" => MvPolynomial.X
local notation "Biv" => Polynomial (Polynomial (Generic 1))
local notation "Quad" => MvPolynomial (Fin 4) (Generic 1)
local notation "toFour" => (rename Fin.castSucc : Triple (Generic 1) →ₐ[Generic 1] Quad)
variable {J : Ideal R} {F : R} {P : Biv} {k : Bool} {n d w : ℕ}
theorem line_projection_le (hp : J.IsPrime) (hd : dim J = 1) (hs : Nonconstant J 3)
    (k : Bool) : lineN (projected k J) ≤ lineN J := by
  have hd' := projected_line hp hd hs k
  have hl : ProperList [S] := by simpa [ProperList] using S_good
  obtain ⟨e,he,hu⟩ := projection_degree hp (mask k) (hd.trans hd'.symm)
  have hh := hu [S] hl hd'.le
  rw [List.map_cons,List.map_nil,mask_carry_S] at hh
  exact (le_mul_of_one_le_left (lineN_nn hd'.le) (show (1:ℚ) ≤ e by exact_mod_cast he)).trans_eq hh.symm
variable {E : Type} [Field E] [Algebra Ω E] [Algebra (Generic 1) E]
variable [IsScalarTower Ω (Generic 1) E] {f : R →ₐ[Ω] E}
theorem Fibre.adjoin_pair (hf : Fibre (projected k J) f) (he : pEquation ∈ J) :
    Algebra.adjoin (Generic 1) ({f (v 0),f (v 1)} : Set E) = ⊤ := by
  have hz : f (v 2) = 0 := by
    rw [← hf.vanish,projected,Ideal.mem_comap,mask,aeval_X]
    exact J.zero_mem
  have ht (n : ℕ) (h : v 3 ^ n - v 4 ∈ projected k J) :
      f (v 4) ∈ Algebra.adjoin (Generic 1) ({f (v 0),f (v 1)} : Set E) := by
    rw [hf.vanish,map_sub,map_pow,sub_eq_zero,hf.seed] at h
    rw [← h,← map_pow]
    exact Subalgebra.algebraMap_mem _ _
  apply top_unique
  intro x _
  obtain ⟨q,rfl⟩ := hf.full x
  have hm : aeval ![f (v 0),f (v 1),f (v 2),f (v 4)] q ∈
      Algebra.adjoin (Generic 1) (Set.range ![f (v 0),f (v 1),f (v 2),f (v 4)]) := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨q,rfl⟩
  refine Algebra.adjoin_le (s:=Set.range ![f (v 0),f (v 1),f (v 2),f (v 4)]) ?_ hm
  rintro _ ⟨i,rfl⟩
  fin_cases i
  · exact Algebra.subset_adjoin (by simp)
  · exact Algebra.subset_adjoin (by simp)
  · rw [hz];exact zero_mem _
  exact ht p7000 (projected_graph he k)
def fibrePoint (f : R →ₐ[Ω] E) : Quad →ₐ[Generic 1] E :=
  aeval ![f (v 0),f (v 1),f (v 2),f (v 4)]
theorem Fibre.read (hf : Fibre J f) (F : R) : fibrePoint f (generic slotsS Ω F) = f F := by
  have he : ((fibrePoint f).restrictScalars Ω).comp (generic slotsS Ω) = f := by
    ext i
    rw [AlgHom.comp_apply]
    obtain ⟨j,rfl⟩ := slotsS.surjective i
    cases j with
    | inl j =>
      change fibrePoint f (generic slotsS Ω _) = _
      rw [generic_left,fibrePoint,aeval_X]
      fin_cases j <;> rfl
    | inr j =>
      change fibrePoint f (generic slotsS Ω (seedPoly slotsS Ω j)) = _
      rw [generic_right,AlgHom.commutes]
      rw [Subsingleton.elim j (0:Fin 1)]
      exact hf.seed.symm
  exact DFunLike.congr_fun he F
theorem Fibre.plane_zero (hf : Fibre (projected true J) f) (hF : F ∈ J)
    (hw : degreeOf 2 F = 0)
    (ha : toFour (insertUV (Generic 1) P) = generic slotsS Ω F) :
    Polynomial.aevalAeval (f (v 0)) (f (v 1)) P = 0 := by
  have he : ((fibrePoint f).comp (toFour)).comp (insertUV (Generic 1)) =
      Polynomial.aevalAeval (f (v 0)) (f (v 1)) := by
    apply (Polynomial.aevalAevalEquiv (Generic 1) E).symm.injective
    simp only [Polynomial.aevalAevalEquiv_symm_apply,AlgHom.comp_apply,insertUV,
      Polynomial.aevalAeval_X,Polynomial.aevalAeval_Y,rename_X,fibrePoint,aeval_X]
    rfl
  rw [← he,AlgHom.comp_apply,AlgHom.comp_apply,ha,hf.read,← hf.vanish,
    projected,Ideal.mem_comap,free_mask hw]
  exact hF
theorem lift_plane (f : R →ₐ[Ω] E) :
    Plane.support (Generic 1) (f (v 0)) (f (v 1)) d w ≤ lifted f d w := by
  apply span_le.mpr
  rintro _ ⟨i,j,hd,hw,rfl⟩
  apply subset_span
  refine ⟨v 0^i*v 1^j,?_,by simp⟩
  simpa only [pow_zero,mul_one] using! frame_mem (d:=d) (w:=w) (a:=i) (b:=j)
    (c:=0) (by omega) (by omega)
end Iris71.Geo
end
end

/- IrisLinkPolar -/
section
namespace Iris71.Link
open Plane
def c (θ : ℚ) := θ^2/2
def jet (θ S «X» : ℚ) := c θ*(S-«X»/2)+a θ*«X»
def high (θ G : ℚ) := max (max ((2*G-1)/c θ) (G^2/(a θ)^2+1/(2*a θ))) (G/(2*θ*a θ))
def low (θ x : ℚ) := max (θ/c θ) ((fee θ x 1+(1-θ)/2)/a θ)
structure Index (S «X» : ℚ) : Prop where
  pos : 0 ≤ «X»
  cap : «X» ≤ 2*S
variable {S «X» θ G m n W u v x y U L l w D : ℚ}
theorem c_pos (h : Slope θ) : 0 < c θ := by
  have := h.pos
  unfold c
  positivity
theorem Index.base (h : Index S «X») : 0 ≤ S-«X»/2 := by linarith only [h.cap]
theorem Index.nonneg (h : Index S «X») : 0 ≤ S := by linarith only [h.cap,h.pos]
theorem Index.jet_ge (h : Index S «X») (hθ : Slope θ) : a θ*«X» ≤ jet θ S «X» :=
  le_add_of_nonneg_left (mul_nonneg (c_pos hθ).le h.base)
theorem Index.jet_nn (h : Index S «X») (hθ : Slope θ) : 0 ≤ jet θ S «X» :=
  (mul_nonneg hθ.ap.le h.pos).trans (h.jet_ge hθ)
theorem Index.factor (h : Index S «X») (hθ : Slope θ)
    (hu : u/c θ ≤ W) (hv : v/a θ ≤ W) :
    u*(S-«X»/2)+v*«X» ≤ W * jet θ S «X» := by
  have hu' := (div_le_iff₀ (c_pos hθ)).mp hu
  have hv' := (div_le_iff₀ hθ.ap).mp hv
  unfold jet
  linarith only [mul_le_mul_of_nonneg_right hu' h.base,mul_le_mul_of_nonneg_right hv' h.pos]
theorem high_pos (hθ : Slope θ) (G : ℚ) : 0 < high θ G := by
  have hh := hθ.ap
  exact lt_of_lt_of_le (show 0 < G^2/(a θ)^2+1/(2*a θ) by positivity)
    ((le_max_right _ _).trans (le_max_left _ _))
theorem high_bound (h : Index S «X») (hθ : Slope θ) (hn : 1 ≤ n) (hm : n ≤ m)
    (hg : fee θ m n ≤ G) :
    «X»*(4*m*n-2*n^2-n+1)+(2*n-1)*S ≤ high θ G * jet θ S «X» := by
  have hf := hθ.le_fee hm
  have h₁ : (2*n-1)/c θ ≤ high θ G := by
    apply le_trans _ ((le_max_left _ _).trans (le_max_left _ _))
    exact div_le_div_of_nonneg_right (by linarith only [hf,hg]) (c_pos hθ).le
  have hs : (fee θ m n)^2 ≤ G^2 := by
    have hp : 0 ≤ fee θ m n := by linarith only [hn,hf]
    gcongr
  have hq := (area_square θ m n).trans hs
  have h₂ : (4*m*n-2*n^2+1/2)/a θ ≤ high θ G := by
    apply le_trans _ ((le_max_right _ _).trans (le_max_left _ _))
    have ha := hθ.ap
    field_simp
    unfold area at hq
    linarith only [hq]
  linarith only [h.factor hθ h₁ h₂]
theorem scalar_bound (h : Index S «X») (hθ : Slope θ)
    (hg : θ*m ≤ G) :
    «X»*m/2 ≤ high θ G * jet θ S «X» := by
  have hp := high_pos hθ G
  have h₁ : 0 / c θ ≤ high θ G := by simpa using hp.le
  have h₂ : (m/2)/a θ ≤ high θ G := by
    apply le_trans _ (le_max_right _ _)
    have ha := hθ.ap
    have ht := hθ.pos
    field_simp
    linarith only [hg]
  linarith only [h.factor hθ h₁ h₂]
theorem height_bound (h : Index S «X») (hθ : Slope θ) (hn : 1 ≤ n) (hm : n ≤ m)
    (hg : fee θ m n ≤ G) (hx : x ≤ m) (hy : y ≤ n)
    (hu : U ≤ «X»*(y+1+n)/2) (hl : L ≤ S+«X»*(x-1+m)/2) :
    (2*m-2*n)*U+(2*n-1)*L ≤ high θ G * jet θ S «X» := by
  have hu' : U ≤ «X»*(2*n+1)/2 :=
    hu.trans (by linarith only [mul_le_mul_of_nonneg_left hy h.pos])
  have hl' : L ≤ S+«X»*(2*m-1)/2 :=
    hl.trans (by linarith only [mul_le_mul_of_nonneg_left hx h.pos])
  apply le_trans _ (high_bound h hθ hn hm hg)
  linarith only [mul_le_mul_of_nonneg_left hu' (show 0 ≤ 2*m-2*n by linarith only [hm]),
    mul_le_mul_of_nonneg_left hl' (show 0 ≤ 2*n-1 by linarith only [hn]),
    mul_nonneg h.pos (show 0 ≤ n+1/2 by linarith only [hn])]
theorem low_bound (h : Index S «X») (hθ : Slope θ) (hu : U ≤ 3*«X»/2)
    (hl : L ≤ S+«X»*(2*x-1)/2) :
    (1-θ)*U+θ*L ≤ low θ x * jet θ S «X» := by
  have h₁ : θ/c θ ≤ low θ x := le_max_left _ _
  have h₂ : (fee θ x 1+(1-θ)/2)/a θ ≤ low θ x := le_max_right _ _
  have hh := h.factor hθ h₁ h₂
  unfold fee at hh
  linarith only [hh,mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hθ.lt.le),
    mul_le_mul_of_nonneg_left hl hθ.pos.le]
theorem plane_bound (hU : 0 ≤ U) (hL : U ≤ L)
    (hl : l ≤ D) (hw : w ≤ θ*D) :
    (l-w)*U+w*L ≤ D*((1-θ)*U+θ*L) := by
  linarith only [mul_le_mul_of_nonneg_right hl hU,mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr hL)]
end Iris71.Link
end

/- IrisLinkCut -/
section
namespace Iris71.Link
open Plane
structure Mixed (S «X» α x y U L : ℚ) : Prop where
  positive : 0 ≤ α
  lower : 0 ≤ U
  upper : U ≤ L
  static : Index S «X»
  u : U ≤ α*«X»*(2*y+1)/2
  line : L ≤ α*(S+«X»*(2*x-1)/2)
variable {S «X» α d e k θ G m n x y U L l w D : ℚ}
theorem mixed_of_seed (ha : 0 ≤ α) (hi : Index S «X») (hk : 2*k ≤ «X»)
    (he : d*e = α*k) (hy : 0 ≤ y) (hx : 0 ≤ x) (hu : 0 ≤ U) (hl : U ≤ L)
    (hu' : U ≤ α*«X»*(y+1)/2 + e*d*y)
    (hl' : L ≤ α*(S+«X»*(x-1)/2) + e*d*x) :
    Mixed S «X» α x y U L := by
  have h₁ : 2*e*d ≤ α*«X» := by linarith only [he,mul_le_mul_of_nonneg_left hk ha]
  exact ⟨ha,hu,hl,hi,by linarith only [hu',mul_le_mul_of_nonneg_right h₁ hy],
    by linarith only [hl',mul_le_mul_of_nonneg_right h₁ hx]⟩
theorem Mixed.high_charge (h : Mixed S «X» α x y U L) (hθ : Slope θ)
    (hn : 1 ≤ n) (hm : n ≤ m) (hx : x ≤ m) (hy : y ≤ n) (hg : fee θ m n ≤ G) :
    (2*m-2*n)*U+(2*n-1)*L ≤ α*(high θ G * jet θ S «X») := by
  have hx₀ := h.static.pos
  have hu : «X»*(2*y+1)/2 ≤ «X»*(y+1+n)/2 := by
    linarith only [mul_le_mul_of_nonneg_left hy hx₀]
  have hl : S+«X»*(2*x-1)/2 ≤ S+«X»*(x-1+m)/2 := by
    linarith only [mul_le_mul_of_nonneg_left hx hx₀]
  have hh := height_bound h.static hθ hn hm hg hx hy hu hl
  linarith only [mul_le_mul_of_nonneg_left hh h.positive,
    mul_le_mul_of_nonneg_left h.u (show 0 ≤ 2*m-2*n by linarith only [hm]),
    mul_le_mul_of_nonneg_left h.line (show 0 ≤ 2*n-1 by linarith only [hn])]
theorem Mixed.low_charge (h : Mixed S «X» α x 1 U L) (hθ : Slope θ)
    (hl : l ≤ D) (hw : w ≤ θ*D) (hd : 0 ≤ D) :
    (l-w)*U+w*L ≤ D*(α*(low θ x * jet θ S «X»)) := by
  apply le_trans (plane_bound h.lower h.upper hl hw)
  apply mul_le_mul_of_nonneg_left _ hd
  have hh := low_bound h.static hθ (le_refl (3*«X»/2)) (le_refl (S+«X»*(2*x-1)/2))
  linarith only [mul_le_mul_of_nonneg_left hh h.positive,
    mul_le_mul_of_nonneg_left h.u (sub_nonneg.mpr hθ.lt.le),
    mul_le_mul_of_nonneg_left h.line hθ.pos.le]
theorem Mixed.value_charge (h : Mixed S «X» α x 1 U L) (hθ : Slope θ) (hd : 0 ≤ D) :
    D*U ≤ α*((3*D/2)/a θ * jet θ S «X») := by
  have hh := (div_le_iff₀ hθ.ap).mpr (show 3*D/2 ≤ (3*D/2)/a θ * a θ by
    rw [div_mul_cancel₀ _ hθ.ap.ne'])
  have hh' := mul_le_mul_of_nonneg_left (h.static.jet_ge hθ)
    (show 0 ≤ (3*D/2)/a θ by have := hθ.ap; positivity)
  rw [← mul_assoc,div_mul_cancel₀ _ hθ.ap.ne'] at hh'
  linarith only [mul_le_mul_of_nonneg_left hh' h.positive,mul_le_mul_of_nonneg_left h.u hd]
def weight (B R l w : ℚ) := l*B+w*(R-B)
def factor (θ B R : ℚ) := max R (B/θ)
theorem high_weight {B R : ℚ} (hθ : Slope θ) (hb : 0 ≤ B) (hr : B ≤ R)
    (hl : l ≤ 2*m) (hw : w ≤ 2*n) (hm : n ≤ m) (hn : 0 ≤ n)
    (hg : fee θ m n ≤ G) :
    weight B R l w ≤ 2*G*factor θ B R := by
  have h₁ : R ≤ factor θ B R := le_max_left _ _
  have h₂ : B ≤ factor θ B R * θ :=
    (div_le_iff₀ hθ.pos).mp (le_max_right _ _)
  have h₃ := mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr hm)
  have h₄ := mul_le_mul_of_nonneg_right h₁ hn
  have h₅ := mul_le_mul_of_nonneg_right hg ((hb.trans hr).trans h₁)
  unfold weight
  unfold fee at h₅
  linarith only [h₃,h₄,h₅,mul_le_mul_of_nonneg_right hl hb,
    mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr hr)]
theorem low_weight {B R : ℚ} (hb : 0 ≤ B) (hr : B ≤ R)
    (hl : l ≤ D) (hw : w ≤ θ*D) :
    weight B R l w ≤ D*(B+θ*(R-B)) := by
  unfold weight
  linarith only [mul_le_mul_of_nonneg_right hl hb,
    mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr hr)]
end Iris71.Link
end

/- IrisPlaneDirectBox -/
section
set_option maxHeartbeats 1250000
namespace Iris71.Plane
structure DirectBox (x y j m n : ℚ) : Prop where
  one : 1 ≤ y
  order : y ≤ x
  horizontal : x ≤ m
  vertical : y ≤ n
  more : n ≤ m
  size : j ≤ (x-y)*n + (y+1)*m
variable {x y j m n l w : ℚ}
theorem DirectBox.fill (q : DirectBox x y j m n) (hl : l+1 = 2*m) (hw : w+1 = 2*n) :
    j+2*x*y < l*y+w*(x-y)+y^2+2*x+y := by
  linarith only [q.size,q.one,mul_nonneg (sub_nonneg.mpr q.horizontal) (sub_nonneg.mpr q.one),
    mul_nonneg (sub_nonneg.mpr q.vertical) (sub_nonneg.mpr q.order),
    congrArg (· *y) hl,congrArg (· *(x-y)) hw]
theorem DirectBox.narrow (q : DirectBox x y j m n) (hl : l+1 = 2*m) (hw : w+x = l+1+y) :
    j+2*x*y < l*y+w*(x-y)+y^2+2*x+y := by
  have hx := q.one.trans q.order
  linarith only [q.size,hx,mul_nonneg (sub_nonneg.mpr q.horizontal) (sub_nonneg.mpr hx),
    mul_nonneg (sub_nonneg.mpr q.more) (sub_nonneg.mpr q.order),
    congrArg (· *x) hl,congrArg (· *(x-y)) hw]
theorem DirectBox.caps {x y j M N : ℕ} (q : DirectBox x y j m n)
    (hM : (M:ℚ) = 2*m) (hN : (N:ℚ) = 2*n) :
    ∃ l w : ℕ, 1 ≤ l ∧ w ≤ l ∧ (l:ℚ)+1 = 2*m ∧ (w:ℚ)+1 ≤ 2*n ∧ Fits x y j l w := by
  have hxy : y ≤ x := by exact_mod_cast q.order
  have hx : 2*x ≤ M := by exact_mod_cast (show 2*(x:ℚ) ≤ M by linarith only [q.horizontal,hM])
  have hy : 2*y ≤ N := by exact_mod_cast (show 2*(y:ℚ) ≤ N by linarith only [q.vertical,hN])
  have hp : 1 ≤ y := by exact_mod_cast q.one
  have hn : N ≤ M := by exact_mod_cast (show (N:ℚ) ≤ M by linarith only [q.more,hM,hN])
  let l := M-1
  let w := min (N-1) (l+1+y-x)
  have hl : (l:ℚ)+1 = 2*m := by rw [← hM];exact_mod_cast (show l+1=M by omega)
  have hw : (w:ℚ)+1 ≤ 2*n := by rw [← hN];exact_mod_cast (show w+1≤N by omega)
  refine ⟨l,w,by omega,by omega,hl,hw,by omega,by omega,?_⟩
  apply (Nat.cast_lt (α := ℚ)).mp
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_add,
    Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hxy,Nat.cast_pow,
    Nat.cast_mul,Nat.cast_ofNat]
  by_cases he : w+1 = N
  · apply q.fill hl
    rw [← hN];exact_mod_cast he
  apply q.narrow hl
  exact_mod_cast (show w+x = l+1+y by omega)
end Iris71.Plane
end

/- IrisGeoDirectLine -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency true
noncomputable section
namespace Iris71.Geo
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Dual
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {J C : Ideal R} {F : R} {P : Phase} {s : K}
variable {G : Decoders} {Γ t : Finset K} {h l w M N : ℕ} {x m n g η : ℚ}
theorem direct_weight (ht : Tuning P h) (hc : Frame P η)
    (hm : n ≤ m) (hn : 0 ≤ n) (hg : Plane.fee θ m n ≤ g)
    (hl : (l:ℚ) ≤ 2*m) (hw : (w:ℚ) ≤ 2*n) :
    ((9920+h:ℕ):ℚ)*l+122920*w ≤ P.L₂*g := by
  have hu := Link.high_weight (R:=122920+P.L₀) Dual.slope (Nat.cast_nonneg P.L₀)
    (by linarith) hl hw hm hn hg
  have hg' := hn.trans ((Dual.slope.le_fee hm).trans hg)
  have hy := mul_le_mul_of_nonneg_right ((Nat.cast_le (α:=ℚ)).mpr ht.value) (Nat.cast_nonneg l)
  unfold Link.weight Link.factor at hu
  linarith only [hu,hy,mul_le_mul_of_nonneg_right hc.high hg']
theorem line_pair_le (hd : dim J ≤ 1) : mixed J [axisU] ≤ mixed J [frame 1 1] :=
  mixed_mono (l:=[]) (by simp [ProperList]) hd axisU_good (frame_good ..)
    (axisU_in.trans (frame_order le_rfl (by decide)))
theorem direct_caps (hd : dim J ≤ 1) (hl : (l:ℚ)+1 = 2*m) (hw : (w:ℚ)+1 ≤ 2*n) :
    ((l:ℚ)-w)*mixed J [axisU]+w*mixed J [frame 1 1] ≤
      (2*m-2*n)*mixed J [axisU]+(2*n-1)*mixed J [frame 1 1] := by
  linarith only [congrArg (· *mixed J [axisU]) hl,mul_nonneg (sub_nonneg.mpr hw)
    (sub_nonneg.mpr (line_pair_le hd))]
theorem Flow.Branch.line_bill (q : Flow.Branch C F) (hp : C.IsPrime)
    (hs : Nonconstant C 3) (hl : C ≤ J) (hj : J.IsPrime) (hd : dim J = 1)
    (he : pEquation ∈ J) (hs' : Nonconstant J 3) (hu : Nonconstant J 0) (hn : lineN J < p7000)
    (hz : On G s J Γ) (pk : Packet G s t h) (ht : Tuning P h) (hΓ : Γ ⊆ t)
    (hc : Frame P η) (hg : Plane.fee θ m n ≤ g) (hM : (M:ℚ) = 2*m) (hN : (N:ℚ) = 2*n)
    (hb : Plane.DirectBox (planeX F) (planeY F) (lineN J) m n) :
    reciprocal (P.L₂*g) * Γ.card ≤
      (2*m-2*n)*mixed J [axisU]+(2*n-1)*mixed J [frame 1 1] := by
  obtain ⟨A,hA,hy,hx,ha⟩ := q.over hp hs
  apply via_line hj hd hs'
  intro E _ _ _ _ _ f hf
  apply via_line (show (projected true J).IsPrime from hj.comap _)
    (projected_line hj hd hs' true) (projected_varies hs' true)
  intro E' _ _ _ _ _ f' hf'
  have b : Plane.DirectBox (Plane.total A) A.natDegree (finrank (Generic 1) E') m n := by
    rw [hx,hy,← hf'.degree]
    exact ⟨hb.one,hb.order,hb.horizontal,hb.vertical,hb.more,(line_projection_le hj hd hs' true).trans hb.size⟩
  obtain ⟨l,w,hl₀,hw₀,hl₁,hw₁,hfit⟩ := b.caps hM hN
  have hv : 0 < A.natDegree := by exact_mod_cast (show (0:ℚ) < A.natDegree from lt_of_lt_of_le (by norm_num) b.one)
  have hr := hfit.span hA (hf'.plane_zero (hl q.mem) q.free ha) hv (hf'.adjoin_pair he)
  have htop : lifted f' l w = ⊤ := top_unique (hr.ge.trans (lift_plane f'))
  have hn₀ : 0 ≤ n := (Nat.cast_nonneg _).trans hb.vertical
  have hx := direct_weight (l:=l) (w:=w) ht hc hb.more hn₀ hg
    (by linarith only [hl₁]) (by linarith only [hw₁])
  have hs₀ := hf.flat_span (d:=l) (w:=w) hf' htop
  simp only [flatCaps,ite_true] at hs₀
  have hbill := hf.slab_weighted (w:=w) (d:=l) (x:=P.L₂*g) hd.le hu hz pk ht hΓ hn hw₀ hl₀ hx hs₀
  exact hbill.trans (direct_caps hd.le hl₁ hw₁)
end Iris71.Geo
end
end

/- IrisGeoDirectCut -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Dual Iris71.Height
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {J C : Ideal R} {F Q N D : R} {P : Phase} {s : K}
variable {a b x y : ℕ} {m n g η u l : ℚ}
theorem first_square (hp : C.IsPrime) (hd : dim C = 2) (hs : Nonconstant C 3) :
    mixed C [S,S] = 0 := by
  let : Infinite (Generic 1) := Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
  let J := C.map (generic slotsS Ω)
  have hm := generic_dimension slotsS hp (independent_slotsS hp hs)
  have hj : dim J ≤ 1 := by
    rw [hd,Fintype.card_fin] at hm
    unfold J
    omega
  have he := mixed_pow (l:=[]) (by simp [ProperList]) hj
    (standard_good (Fin 4) (Generic 1)) 0
  rw [pow_zero,Nat.cast_zero,zero_mul] at he
  rw [mixed_slotsS hp hs (l:=[S]) (by simpa [ProperList] using S_good) (by simp [hd]),
    List.map_cons,List.map_nil,S_image]
  exact he
structure SpanBudget (C : Ideal R) (m n : ℚ) : Prop where
  prime : C.IsPrime
  size : dim C = 2
  seed : Nonconstant C 3
  graph : pEquation ∈ C
  value : mixed C [axisU,S] ≤ n
  jets : mixed C [frame 2 2,S] ≤ 2*m
  order : n ≤ m
theorem SpanBudget.lower (b : SpanBudget C m n) : 0 ≤ mixed C [axisU,S] :=
  mixed_nonneg ((show ProperList [S] by simpa [ProperList] using S_good).cons axisU_good) b.size.le
theorem SpanBudget.jet (b : SpanBudget C m n) : mixed C [frame 1 1,S] ≤ m := by
  have hl : ProperList [S] := by simpa [ProperList] using S_good
  linarith only [b.jets,jet_index (Z₀:=C) hl b.size.le]
theorem SpanBudget.bound (b : SpanBudget C m n) (p : PolarData Q N D x y a 0) :
    mixed C [varied Ω Q,S] ≤ ((x:ℚ)-y-1)*mixed C [axisU,S] + (y+1)*m := by
  have hs : ProperList [S] := by simpa [ProperList] using S_good
  have hh := p.estimate (Z₀:=C) hs b.size.le
  rw [first_square b.prime b.size b.seed,Nat.cast_zero] at hh
  have hy : (1:ℚ) ≤ y := by exact_mod_cast p.vertical
  linarith only [hh,b.jets,mul_le_mul_of_nonneg_left b.jet (sub_nonneg.mpr hy)]
theorem SpanBudget.price (b : SpanBudget C m n) (p : PolarData Q N D x y a 0) :
    mixed C [varied Ω Q,S] ≤ ((x:ℚ)-y)*n + (y+1)*m := by
  have hxy : (y:ℚ) ≤ x := by exact_mod_cast p.xy
  linarith only [b.bound p,b.lower,mul_le_mul_of_nonneg_left b.value (sub_nonneg.mpr hxy)]
theorem SpanBudget.direct (b : SpanBudget C m n) (p : PolarData Q N D x y a 0)
    (hx : (x:ℚ) ≤ m) (hy : (y:ℚ) ≤ n)
    (hn : Q ∉ C) (hj : J.IsPrime) (hd : dim J = 1) (hl : C ≤ J) (hQ : Q ∈ J) :
    Plane.DirectBox x y (lineN J) m n := by
  have hs : ProperList [S] := by simpa [ProperList] using S_good
  exact ⟨by exact_mod_cast p.vertical,by exact_mod_cast p.xy,hx,hy,b.order,
    (component_cut b.prime b.size hn hj hd hl hQ hs rfl (varied_good _) (varied_var _)).trans (b.price p)⟩
theorem SpanBudget.low (b : SpanBudget C m n) (p : PolarData Q N D x 1 a 0)
    (hx : x ≤ 6) (hg : Plane.fee θ m n ≤ g) :
    mixed C [varied Ω Q,S] ≤ lowDegree g := by
  have ht := b.bound p
  rw [Nat.cast_one] at ht
  have h₁ := (low_charge ((b.lower.trans b.value).trans ((Dual.slope.le_fee b.order).trans hg)))
  have h₂ : (x:ℚ) ≤ 6 := by exact_mod_cast hx
  have h₃ := mul_le_mul_of_nonneg_right h₂ b.lower
  norm_num [Plane.fee,θ] at hg h₁
  linarith only [ht,h₁,h₂,h₃,hg,b.lower,b.value]
end Iris71.Geo
end
end

/- IrisGeoDrop -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 11000
noncomputable section
namespace Iris71.Geo.Flow
open Module Finset MvPolynomial Koala73.Geometry Atlas71 Atlas71.Multi
open scoped Classical
variable {K ι σ : Type} [Field K] [Fintype ι] [Fintype σ]
local notation "A" => MvPolynomial ι K
local notation "B" => MvPolynomial σ K
variable {J : Ideal (MvPolynomial σ K)}
theorem projection_drop [Infinite K] (hj : J.IsPrime) (π : A →ₐ[K] B)
    (l : List (Submodule K A)) (hl : ProperList l) (hd : dim J ≤ l.length)
    (hq : dim (J.comap π) < l.length) : mixed J (l.map (carry π)) = 0 := by
  let I := J.comap π
  let : I.IsPrime := hj.comap π
  let L := FractionRing (B ⧸ J)
  let E := FractionRing (A ⧸ I)
  let ψ := (geomPoint J).comp π
  have he : RingHom.ker ψ = I := congrArg (fun Q : Ideal B => Q.comap π) (ker_geomPoint J)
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
    change ψ x = u (algebraMap (A ⧸ I) E (Ideal.Quotient.mk I x))
    rw [show u = IsFractionRing.liftAlgHom hg from rfl,IsFractionRing.liftAlgHom_apply,
      IsFractionRing.lift_algebraMap]
    rfl
  obtain ⟨k,hk⟩ := horizontal (geom_ratios I) h hl
    (by rw [ker_geomPoint];exact hd) (by rw [ker_geomPoint];exact hq.le)
  have hh := hk k le_rfl
  rw [ker_geomPoint,ker_geomPoint,mixed_drop hl hq,mul_zero] at hh
  exact hh
theorem square_null {J : Ideal (MvPolynomial σ K)} [Infinite K] (hj : J.IsPrime)
    (hd : dim J ≤ 2) (Q : MvPolynomial σ K) : mixed J [varied K Q,varied K Q] = 0 := by
  let π : MvPolynomial (Fin 1) K →ₐ[K] B := aeval (fun _ => Q)
  let V : Submodule K (MvPolynomial (Fin 1) K) := varied K (MvPolynomial.X 0)
  have hV : Good V := varied_good _
  have hv : carry π V = varied K Q := by
    unfold carry V varied
    rw [Submodule.map_span]
    simp only [Set.image_insert_eq,Set.image_singleton,AlgHom.toLinearMap_apply,map_one]
    rw [show π (MvPolynomial.X 0) = Q from aeval_X ..]
  have ht : dim (J.comap π) ≤ 1 := by
    apply (dim_anti (bot_le : ⊥ ≤ J.comap π)).trans
    rw [dim_zero_ideal,Fintype.card_fin]
  have he := projection_drop hj π [V,V]
    ((show ProperList [V] by simpa [ProperList] using hV).cons hV) hd (by simp;omega)
  simpa only [List.map_cons,List.map_nil,hv] using he
end Iris71.Geo.Flow
end
end

/- IrisGeoValueLaw -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open MvPolynomial Atlas71 Atlas71.Multi Koala73.Geometry
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
local notation "v" => MvPolynomial.X
variable {J : Ideal R} {F Q : R} {H : Raw} {x a : ℕ}
theorem Branch.value_degree (q : Branch J F) (hy : planeY F = 0) :
    planeX F = degreeOf 0 F := by
  apply le_antisymm
  · apply Finset.sup_le
    intro m hm
    change m 0 + m 1 + m 2 ≤ degreeOf 0 F
    rw [Nat.eq_zero_of_le_zero (degreeOf_le_iff.mp hy.le m hm),
      Nat.eq_zero_of_le_zero (degreeOf_le_iff.mp q.free.le m hm),add_zero,add_zero]
    exact degreeOf_le_iff.mp le_rfl m hm
  apply degreeOf_le_iff.mpr
  intro m hm
  exact le_trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    (show m 0+m 1+m 2 ≤ planeX F from Finset.le_sup (f:=jetF slots) hm)
theorem Branch.value_pos (q : Branch J F) (hp : J.IsPrime) (hs : Nonconstant J 3)
    (hy : planeY F = 0) : 0 < degreeOf 0 F := by
  obtain ⟨P,hP,hv,hx,_⟩ := q.over hp hs
  have he := Polynomial.eq_C_of_natDegree_eq_zero (hv.trans hy)
  have hn : P.coeff 0 ≠ 0 := fun h => hP.ne_zero (he.trans (by rw [h,map_zero]))
  have ht := Plane.coeff_total_le hx.le hn
  have hh : (P.coeff 0).natDegree ≠ 0 := by
    intro h₀
    have hu := Polynomial.eq_C_of_natDegree_eq_zero h₀
    have hz : (P.coeff 0).coeff 0 ≠ 0 := fun h => hn (hu.trans (by rw [h,map_zero]))
    apply hP.not_isUnit
    rw [he,hu]
    exact ((isUnit_iff_ne_zero.mpr hz).map Polynomial.C).map Polynomial.C
  rw [← q.value_degree hy]
  exact lt_of_lt_of_le (Nat.pos_of_ne_zero hh) (by simpa using ht)
theorem Fits.value_derivative (h : Fits H x 0 a 0) :
    pderiv 1 (includeRaw (Flow.drift H)) = pderiv 0 (includeRaw H) := by
  have hv : degreeOf 1 H = 0 :=
    Nat.eq_zero_of_le_zero (degreeOf_le_iff.mpr fun _ hm => (h _ hm).2.1)
  have hv' : degreeOf 1 (pderivX H) = 0 :=
    Nat.eq_zero_of_le_zero (degreeOf_le_iff.mpr fun _ hm => (h _ (support_pderivX_subset H hm)).2.1)
  have hh : degreeOf 1 (pderiv 0 H) = 0 :=
    Nat.eq_zero_of_le_zero ((deriv_degree _ _ _).trans hv.le)
  have ht {P : Raw} (ha : degreeOf 1 P = 0) : pderiv 1 P = 0 :=
    pderiv_eq_zero_of_notMem_vars (fun hm => mem_vars_iff_degreeOf_ne_zero.mp hm ha)
  rw [includeRaw,pderiv_map,Flow.drift,map_add,ht hv',pderiv_mul,ht hh,pderiv_X,pderiv_map]
  simp
theorem Fits.cut_shape (h : Fits H x 0 a 0) (hx : 0 < x) :
    Fits H x 1 a 0 ∧ Fits (Flow.drift H) x 1 a 0 := by
  rw [← show min x (0+1) = 1 from min_eq_right hx]
  exact ⟨h.widen,h.drift⟩
theorem Lift.no_value (l : Lift F H) (q : Branch J F)
    (h : Fits H (planeX F) 0 a 0) (hy : planeY F = 0)
    (hx : 0 < degreeOf 0 F) (hp : planeX F < p7000) (hd : F ∣ includeRaw H) :
    includeRaw (Flow.drift H) ∉ J := by
  have hx' : 0 < planeX F := by rwa [q.value_degree hy]
  have hb := (h.cut_shape hx').2
  have ht : degreeOf 4 (Flow.drift H) = 0 :=
    Nat.eq_zero_of_le_zero (degreeOf_le_iff.mpr fun _ hm => (hb _ hm).2.2.2.2)
  intro hm
  have hh := (q.test _ ((raw_var 2 _).trans hb.free) ((raw_var 4 _).trans ht)).mp hm
  have hv : F ∣ pderiv 0 (includeRaw H) := by
    rw [← h.value_derivative]
    obtain ⟨r,hr⟩ := hh
    have he : pderiv 1 F = 0 :=
      pderiv_eq_zero_of_notMem_vars (fun hx => mem_vars_iff_degreeOf_ne_zero.mp hx hy)
    rw [hr,pderiv_mul,he,zero_mul,zero_add]
    exact dvd_mul_right ..
  obtain ⟨c,hc,he⟩ := l.proportional hd
  have h₁ : degreeOf 0 (includeRaw H) = degreeOf 0 F := by
    rw [he,degreeOf_mul_eq (by simpa using hc) q.prime.ne_zero,degreeOf_C,zero_add]
  have h₀ : pderiv 0 (includeRaw H) ≠ 0 :=
    pderiv_ne_zero_of_natCast_ne_zero _ _ (by rw [h₁]; exact nat_ne hx ((q.value_degree hy).symm.trans_lt hp))
  have hu := (var_dvd 0 hv h₀).trans (degreeOf_pderiv_le_sub_one _ _)
  rw [h₁] at hu
  omega
end Iris71.Geo.Flow
end
end

/- IrisGeoDirectChoice -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open MvPolynomial Atlas71 Atlas71.Multi Koala73.Geometry
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
local notation "v" => MvPolynomial.X
variable {J Z₀ : Ideal R} {F Q U N D F' : R} {H : Raw} {x y a n d : ℕ}
structure DirectCut (J : Ideal R) (F Q : R) : Prop where
  proper : Q ∉ J
  zeros : ∀ (G : Decoders) (s z : K), aeval (point G s z) F = 0 → aeval (point G s z) Q = 0
  kind : (planeY F = 0 ∧ 0 < planeX F ∧ Q ∈ slab (planeX F) 1 (planeA F) 0) ∨
    ∃ N D, PolarData Q N D (planeX F) (planeY F) (planeA F) 0
theorem Branch.value_cut (q : Branch J F) (hp : J.IsPrime) (hs : Nonconstant J 3)
    (hy : planeY F = 0) (hx : planeX F < p7000) : ∃ Q, DirectCut J F Q := by
  have hu := q.value_pos hp hs hy
  have h₁ : 0 < planeX F := by rwa [q.value_degree hy]
  obtain ⟨H,l⟩ := choose_lift q.prime.ne_zero
  have hb : Fits H (planeX F) 0 (planeA F) 0 := by
    have hh := l.fits q.free
    rw [hy,planeB,q.omitted] at hh
    exact hh
  by_cases hh : includeRaw H ∈ J
  · have he : degreeOf 4 H = 0 :=
      Nat.eq_zero_of_le_zero (degreeOf_le_iff.mpr (fun _ hm => (hb _ hm).2.2.2.2))
    have hd := (q.test _ ((raw_var 2 H).trans hb.free) ((raw_var 4 H).trans he)).mp hh
    refine ⟨_,l.no_value q hb hy hu hx hd,?_,.inl ⟨hy,h₁,(hb.cut_shape h₁).2.occurs⟩⟩
    intro G s z hf
    have hv : pderiv 1 H = 0 := pderiv_eq_zero_of_notMem_vars fun hi =>
      mem_vars_iff_degreeOf_ne_zero.mp hi (Nat.eq_zero_of_le_zero
        (degreeOf_le_iff.mpr fun _ hm => (hb _ hm).2.1))
    have hd' : drift H = move H := by rw [move,slope,hv,mul_zero,mul_zero,add_zero]
    rw [hd',raw_eval,move_eval _ _ _ _ hb.free,l.zeros G s z hf,dX_zero,map_zero]
  exact ⟨_,hh,fun G s z hf => by rw [raw_eval,l.zeros G s z hf,map_zero],
    .inl ⟨hy,h₁,(hb.cut_shape h₁).1.occurs⟩⟩
theorem Branch.choice (b : Branch J F') (hp : J.IsPrime) (hs : Nonconstant J 3)
    (h : v 3 ^ n - v 4 ∈ J) (q : PlaneLaw Z₀ F d) (hl : Z₀ ≤ J)
    (hx : planeX F' < p7000) (hre : planeA F < n)
    (ha : 0 < planeY F → ∃ Q N D, Probe Z₀ F Q N D ∧ Q ∉ J) :
    ∃ U, DirectCut J F' U := by
  by_cases hy : planeY F' = 0
  · exact b.value_cut hp hs hy hx
  have hh : 0 < planeY F :=
    (Nat.pos_of_ne_zero hy).trans_le (b.widths h q hl hre).2
  obtain ⟨Q,N,D,hq,hn⟩ := ha hh
  obtain ⟨U,N',D',hu,hu',he⟩ := b.successor h q hl hq hn (Nat.pos_of_ne_zero hy)
  exact ⟨U,hu,he,.inr ⟨N',D',hu'⟩⟩
theorem put_height (F : R) (n : ℕ) : planeA (put Ω n F) ≤ planeA F+n*planeB F := by
  apply degreeOf_le_iff.mpr
  intro m hm
  obtain ⟨a,ha,rfl⟩ := put_support _ _ hm
  have hs : a 3 ≤ planeA F := degreeOf_le_iff.mp le_rfl _ ha
  have ht : a 4 ≤ planeB F := degreeOf_le_iff.mp le_rfl _ ha
  simpa [relocate] using Nat.add_le_add hs (Nat.mul_le_mul_left n ht)
theorem Branch.seed_bound (b : Branch J F') (h : v 3 ^ n - v 4 ∈ J)
    (q : PlaneLaw Z₀ F d) (hl : Z₀ ≤ J) (ha : planeA F < n) :
    planeA F' ≤ planeA F+n*planeB F :=
  (var_dvd 3 (b.specializes h (hl q.mem) q.free) (put_ne q.prime.ne_zero ha)).trans (put_height ..)
end Iris71.Geo.Flow
end
end

/- IrisGeoDirectWidth -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height
variable {A B : System} {C : Ideal R} {F Q : R} {a x y : ℚ}
theorem proper1 (ha : Good A) : ProperList [A] := by simpa [ProperList] using ha
theorem swap2 (hd : dim C ≤ 2) (ha : Good A) (hb : Good B) : mixed C [A,B] = mixed C [B,A] :=
  mixed_perm ((proper1 hb).cons ha) hd (List.Perm.swap _ _ _)
theorem positive2 (hd : dim C ≤ 2) (ha : Good A) (hb : Good B) : 0 ≤ mixed C [A,B] :=
  mixed_nonneg ((proper1 hb).cons ha) hd
theorem plane_house (hd : dim C ≤ 2) (ha : Good A) :
    mixed C [axisU,A] ≤ mixed C [frame 1 1,A] :=
  mixed_mono (proper1 ha) hd axisU_good (frame_good ..)
    (axisU_in.trans (frame_order le_rfl (by decide)))
theorem slab_house {x y a b : ℕ} (hd : dim C ≤ 2) (ha : Good A) (hxy : y ≤ x)
    (hq : Q ∈ slab x y a b) :
    mixed C [varied Ω Q,A] ≤
      ((x:ℚ)-y)*mixed C [axisU,A] + y*mixed C [frame 1 1,A] +
        (a*mixed C [S,A] + b*mixed C [T,A]) := by
  have h : varied Ω Q ≤ slab x y a b := by
    apply Submodule.span_le.mpr
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl|hz
    · exact (slab_good ..).1
    rw [Set.mem_singleton_iff] at hz
    exact hz.symm ▸ hq
  rw [← slab_mixed (proper1 ha) hd hxy]
  exact mixed_mono (proper1 ha) hd (varied_good _) (slab_good ..) h
theorem DirectCut.upper (q : DirectCut C F Q) (hp : C.IsPrime) (hd : dim C ≤ 2)
    (ha : (planeA F : ℚ) ≤ a) (hy : (planeY F : ℚ) ≤ y) :
    mixed C [varied Ω Q,axisU] ≤
      ((y+1)/2)*mixed C [frame 2 2,axisU] + a*mixed C [axisU,S] := by
  have hz : mixed C [axisU,axisU] = 0 := square_null hp hd (MvPolynomial.X 0)
  have hs := mul_le_mul_of_nonneg_right ha (positive2 hd S_good axisU_good)
  have hh := jet_index (Z₀:=C) (proper1 axisU_good) hd
  have hx := mul_le_mul_of_nonneg_right hy (positive2 hd (frame_good 2 2) axisU_good)
  rw [swap2 hd axisU_good S_good]
  rcases q.kind with ⟨hy',hx',hc⟩ | ⟨N,D,hc⟩
  · have he := slab_house hd axisU_good hx' hc
    rw [hz,Nat.cast_one,Nat.cast_zero] at he
    rw [hy',Nat.cast_zero] at hx
    linarith only [hs,hh,hx,he]
  have he := hc.estimate (proper1 axisU_good) hd
  have h₁ : (1:ℚ) ≤ planeY F := by exact_mod_cast hc.vertical
  rw [hz,Nat.cast_zero] at he
  linarith only [hs,hx,he,mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr h₁)]
theorem DirectCut.second (q : DirectCut C F Q) (hd : dim C ≤ 2)
    (ha : (planeA F : ℚ) ≤ a) (hx : (planeX F : ℚ) ≤ x) :
    mixed C [varied Ω Q,frame 1 1] ≤ mixed C [frame 2 2,frame 1 1] +
      (x-1)*mixed C [frame 1 1,frame 1 1] + a*mixed C [frame 1 1,S] := by
  have hs := mul_le_mul_of_nonneg_right ha (positive2 hd S_good (frame_good 1 1))
  have hh := jet_index (Z₀:=C) (proper1 (frame_good 1 1)) hd
  have hz := positive2 hd axisU_good (frame_good 1 1)
  have hv := plane_house hd (frame_good 1 1)
  have hx' := mul_le_mul_of_nonneg_right hx (hz.trans hv)
  rw [swap2 hd (frame_good ..) S_good]
  rcases q.kind with ⟨_,hu,hc⟩ | ⟨N,D,hc⟩
  · have he := slab_house hd (frame_good 1 1) hu hc
    rw [Nat.cast_one,Nat.cast_zero] at he
    have h₁ : (1:ℚ) ≤ planeX F := by exact_mod_cast hu
    linarith only [he,hs,hh,hx',hz,hv,mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr h₁)]
  have he := hc.estimate (proper1 (frame_good 1 1)) hd
  have h₁ : (planeY F:ℚ) ≤ planeX F := by exact_mod_cast hc.xy
  rw [Nat.cast_zero] at he
  linarith only [he,hs,hx',hz,mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr h₁)]
end Iris71.Geo.Flow
end
end

/- IrisGeoDirectScalar -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open Module Submodule MvPolynomial Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Dual
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Plane (takeUV insertUV Triple)
local notation "v" => MvPolynomial.X
local notation "Biv" => Polynomial (Polynomial (Generic 1))
local notation "Quad" => MvPolynomial (Fin 4) (Generic 1)
local notation "toFour" => (rename Fin.castSucc : Triple (Generic 1) →ₐ[Generic 1] Quad)
variable {J C : Ideal R} {F Q : R} {P : Phase} {s : K}
variable {G : Decoders} {Γ t : Finset K} {h d : ℕ} {x m n g η D : ℚ}
theorem Branch.scalar_poly {E : Type} [Field E] [Algebra Ω E] [Algebra (Generic 1) E]
    [IsScalarTower Ω (Generic 1) E] {f : R →ₐ[Ω] E} (q : Branch C F)
    (hp : C.IsPrime) (hs : Nonconstant C 3) (hy : planeY F = 0) (hl : C ≤ J) (hf : Fibre J f) :
    (minpoly (Generic 1) (f (v 0))).natDegree ≤ planeX F := by
  obtain ⟨A,hA,hv,hu,ha⟩ := q.over hp hs
  have he : ((fibrePoint f).comp (toFour)).comp (insertUV (Generic 1)) =
      Polynomial.aevalAeval (f (v 0)) (f (v 1)) := by
    apply (Polynomial.aevalAevalEquiv (Generic 1) E).symm.injective
    simp only [Polynomial.aevalAevalEquiv_symm_apply,AlgHom.comp_apply,insertUV,
      Polynomial.aevalAeval_X,Polynomial.aevalAeval_Y,rename_X,fibrePoint,aeval_X]
    rfl
  have hv₀ : Polynomial.aevalAeval (f (v 0)) (f (v 1)) A = 0 := by
    rw [← he,AlgHom.comp_apply,AlgHom.comp_apply,ha,hf.read,← hf.vanish]
    exact hl q.mem
  have hz := Polynomial.eq_C_of_natDegree_eq_zero (hv.trans hy)
  have hn : A.coeff 0 ≠ 0 := fun h₀ => hA.ne_zero (hz.trans (by rw [h₀,map_zero]))
  rw [hz,Polynomial.aevalAeval_C] at hv₀
  have ht := Plane.coeff_total_le hu.le hn
  exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd _ _ hv₀) hn).trans (by simpa using ht)
theorem Branch.scalar_bill (q : Branch C F) (hp : C.IsPrime)
    (hs : Nonconstant C 3) (hy : planeY F = 0) (hl : C ≤ J) (hj : J.IsPrime) (hd : dim J = 1)
    (hs' : Nonconstant J 3) (hu : Nonconstant J 0) (hn : lineN J < p7000)
    (hz : On G s J Γ) (pk : Packet G s t h) (ht : Tuning P h) (hΓ : Γ ⊆ t)
    (hx : ((9920+h:ℕ):ℚ) * planeX F ≤ x) (hm : (planeX F:ℚ) ≤ D) :
    reciprocal x * Γ.card ≤ D*mixed J [axisU] := by
  apply via_line hj hd hs'
  intro E _ _ _ _ _ f hf
  have hv : 1 ≤ planeX F := by rw [q.value_degree hy];exact q.value_pos hp hs hy
  exact (hf.value_weighted hd.le hu hz pk ht hΓ hn hv hx
    ((q.scalar_poly hp hs hy hl hf).trans (Nat.le_succ _))).trans
    (mul_le_mul_of_nonneg_right hm (mixed_nonneg (proper1 axisU_good) hd.le))
theorem degree_bill (hj : J.IsPrime) (hd : dim J = 1) (hs' : Nonconstant J 3)
    (hu : Nonconstant J 0) (hn : lineN J < p7000) (hz : On G s J Γ)
    (pk : Packet G s t h) (ht : Tuning P h) (hΓ : Γ ⊆ t)
    (hD : 2 ≤ D) (hj' : lineN J ≤ D) :
    reciprocal (P.L₀ * D) * Γ.card ≤ (D-1)*mixed J [axisU] := by
  apply via_line hj hd hs'
  intro E _ _ _ _ _ f hf
  have h₁ : 1 ≤ ⌊D-1⌋₊ := Nat.le_floor (by push_cast;linarith only [hD])
  have h₂ := Nat.floor_le (by linarith only [hD] : 0 ≤ D-1)
  have hx : ((9920+h:ℕ):ℚ)*⌊D-1⌋₊ ≤ P.L₀*D :=
    mul_le_mul (Nat.cast_le.mpr ht.value) (by linarith only [h₂]) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rw [hf.degree] at hj'
  have h₃ : finrank (Generic 1) E ≤ ⌊D-1⌋₊+1 := by
    apply Nat.sub_le_iff_le_add.mp
    apply Nat.le_floor
    rw [Nat.cast_sub (Module.finrank_pos (R:=Generic 1) (M:=E)),Nat.cast_one]
    linarith only [hj']
  exact (hf.value_weighted hd.le hu hz pk ht hΓ hn h₁ hx ((minpoly.natDegree_le _).trans h₃)).trans
    (mul_le_mul_of_nonneg_right h₂ (mixed_nonneg (proper1 axisU_good) hd.le))
end Iris71.Geo.Flow
end
end

/- IrisGeoDirectSpan -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open Module Submodule MvPolynomial Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Dual Iris71.Height
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {J C : Ideal R} {F Q : R} {P : Phase} {s : K}
variable {G : Decoders} {Γ t : Finset K} {h d : ℕ} {x y m n g η D : ℚ}
structure LawBudget (C : Ideal R) (F Q : R) (m n : ℚ) : Prop extends SpanBudget C m n where
  branch : Branch C F
  cut : DirectCut C F Q
  width : (planeX F:ℚ) ≤ m
  height : (planeY F:ℚ) ≤ n
  limit : m ≤ 20000
theorem DirectCut.seed (q : DirectCut C F Q) (hp : C.IsPrime) (hd : dim C = 2)
    (hs : Nonconstant C 3) (hx : (planeX F:ℚ) ≤ x) (hy : (planeY F:ℚ) ≤ y) :
    mixed C [varied Ω Q,S] ≤
      x*mixed C [axisU,S] + ((y+1)/2)*mixed C [frame 2 2,S] := by
  have hs' := positive2 hd.le axisU_good S_good
  have hm := positive2 hd.le (frame_good 2 2) S_good
  have hh := jet_index (Z₀:=C) (proper1 S_good) hd.le
  have hu := mul_le_mul_of_nonneg_right hx hs'
  have hv := mul_le_mul_of_nonneg_right hy hm
  rcases q.kind with ⟨hy',hx',hc⟩ | ⟨N,D,hc⟩
  · have he := slab_house hd.le S_good hx' hc
    rw [first_square hp hd hs,Nat.cast_one,Nat.cast_zero] at he
    rw [hy',Nat.cast_zero] at hv
    linarith only [he,hh,hu,hv,hs']
  have he := hc.estimate (proper1 S_good) hd.le
  have h₁ : (1:ℚ) ≤ planeY F := by exact_mod_cast hc.vertical
  rw [first_square hp hd hs,Nat.cast_zero] at he
  linarith only [he,hu,hv,mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr h₁),
    mul_nonneg (show 0 ≤ (planeY F:ℚ)+1 by positivity) hs']
theorem LawBudget.at_most (b : LawBudget C F Q m n) :
    mixed C [varied Ω Q,S] ≤ m*(2*m+1) := by
  have hp := (Nat.cast_nonneg _).trans b.width
  have hh := b.cut.seed b.prime b.size b.seed b.width (b.height.trans b.order)
  linarith only [hh,mul_le_mul_of_nonneg_left (b.value.trans b.order) hp,
    mul_le_mul_of_nonneg_left b.jets (show 0 ≤ m+1 by linarith only [hp])]
theorem LawBudget.small (b : LawBudget C F Q m n) (hj : J.IsPrime) (hd : dim J = 1)
    (hl : C ≤ J) (hq : Q ∈ J) : lineN J < p7000 := by
  have hh := component_cut b.prime b.size b.cut.proper hj hd hl hq (proper1 S_good) rfl
    (varied_good _) (varied_var _)
  refine (hh.trans b.at_most).trans_lt ?_
  have hm := b.limit
  have hp := (Nat.cast_nonneg _).trans b.width
  have hz : (20000:ℚ)*(2*20000+1) < p7000 := by norm_num [p7000]
  exact lt_of_le_of_lt (mul_le_mul hm (by linarith only [hm])
    (by linarith only [hp]) (by norm_num)) hz
theorem LawBudget.min (b : LawBudget C F Q m n) : 1 ≤ m := by
  apply le_trans _ b.width
  rcases b.cut.kind with ⟨_,hx,_⟩ | ⟨_,_,h⟩
  · exact_mod_cast hx
  exact_mod_cast h.vertical.trans_le h.xy
theorem LawBudget.low_bill (b : LawBudget C F Q m n) (hj : J.IsPrime) (hd : dim J = 1)
    (hl : C ≤ J) (hq : Q ∈ J) (hs : Nonconstant J 3) (hu : Nonconstant J 0)
    (hz : On G s J Γ) (pk : Packet G s t h) (ht : Tuning P h) (hΓ : Γ ⊆ t)
    (hg : Plane.fee θ m n ≤ g) (hx : planeX F ≤ 6) (hy : planeY F ≤ 1) :
    reciprocal (P.L₀ * lowDegree g) * Γ.card ≤ (lowDegree g-1)*mixed J [axisU] := by
  have hD : 10 ≤ lowDegree g := le_max_left _ _
  have hn := b.small hj hd hl hq
  rcases b.cut.kind with ⟨hy',_,_⟩ | ⟨N,D,hc⟩
  · have hx' : (planeX F:ℚ) ≤ 6 := by exact_mod_cast hx
    exact b.branch.scalar_bill b.prime b.seed hy' hl hj hd hs hu hn hz pk ht hΓ
      (mul_le_mul (Nat.cast_le.mpr ht.value) (by linarith only [hx',hD])
        (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by linarith only [hx',hD])
  have h₁ : planeY F = 1 := le_antisymm hy hc.vertical
  rw [h₁] at hc
  exact degree_bill hj hd hs hu hn hz pk ht hΓ (by linarith only [hD])
    ((component_cut b.prime b.size b.cut.proper hj hd hl hq (proper1 S_good) rfl
      (varied_good _) (varied_var _)).trans (b.low hc hx hg))
end Iris71.Geo.Flow
end
end
end

section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisGeoDirectFare -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Dual
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {J C : Ideal R} {F Q : R} {P : Phase} {s : K}
variable {G : Decoders} {Γ t : Finset K} {h x y M N : ℕ} {m n g η D k u l : ℚ}
inductive Fare (P : Phase) (m n g : ℚ) (x y : ℕ) : ℚ → ℚ → ℚ → Prop
  | high (hn : 1 ≤ n) (M N : ℕ) (hm : (M:ℚ) = 2*m) (hv : (N:ℚ) = 2*n) :
    Fare P m n g x y (P.L₂*g) (2*m-2*n) (2*n-1)
  | scalar (hn : n = 0) (hm : 2 ≤ m) :
    Fare P m n g x y (P.L₂*g) m (1/8)
  | low (hx : x ≤ 6) (hy : y ≤ 1) :
    Fare P m n g x y (P.L₀*lowDegree g) (lowDegree g-1) (1/8)
theorem Fare.prices (q : Fare P m n g x y k u l) (hm : n ≤ m) (hg : 0 ≤ g) :
    0 ≤ k ∧ 0 ≤ u ∧ 1/8 ≤ l := by
  cases q with
  | high hn _ _ _ _ =>
    exact ⟨by positivity,by linarith only [hm],by linarith only [hn]⟩
  | scalar _ h => exact ⟨by positivity,by linarith only [h],le_rfl⟩
  | low _ _ =>
    have hh : 10 ≤ lowDegree g := le_max_left _ _
    exact ⟨mul_nonneg (Nat.cast_nonneg _) (by linarith only [hh]),by linarith only [hh],le_rfl⟩
theorem LawBudget.value_bill (b : LawBudget C F Q m n) (hj : J.IsPrime) (hd : dim J = 1)
    (hl : C ≤ J) (hq : Q ∈ J) (hs : Nonconstant J 3) (hu : Nonconstant J 0)
    (hz : On G s J Γ) (pk : Packet G s t h) (ht : Tuning P h) (hΓ : Γ ⊆ t)
    (hc : Frame P η) (hg : Plane.fee θ m n ≤ g) (hy : planeY F = 0) :
    reciprocal (P.L₂*g) * Γ.card ≤ m*mixed J [axisU] := by
  have hs₁ : 0 ≤ m := le_trans (by norm_num) b.min
  have hs₂ := (Nat.cast_nonneg _).trans b.height
  have hh := direct_weight (l:=planeX F) (w:=0) ht hc b.order hs₂ hg
    (by linarith only [b.width,hs₁]) (by push_cast;linarith only [hs₂])
  rw [Nat.cast_zero,mul_zero,add_zero] at hh
  exact b.branch.scalar_bill b.prime b.seed hy hl hj hd hs hu (b.small hj hd hl hq)
    hz pk ht hΓ hh b.width
theorem LawBudget.horizontal (b : LawBudget C F Q m n) (hj : J.IsPrime) (hd : dim J = 1)
    (hl : C ≤ J) (hq : Q ∈ J) (hs : Nonconstant J 3) (hu : Nonconstant J 0)
    (hz : On G s J Γ) (pk : Packet G s t h) (ht : Tuning P h) (hΓ : Γ ⊆ t)
    (hc : Frame P η) (hg : Plane.fee θ m n ≤ g)
    (hx : planeX F ≤ x) (hy : planeY F ≤ y) (q : Fare P m n g x y k u l) :
    reciprocal k * Γ.card ≤ u*mixed J [axisU]+l*mixed J [frame 1 1] := by
  have h₀ := mixed_nonneg (proper1 axisU_good) hd.le
  have h₁ := h₀.trans (line_pair_le hd.le)
  cases q with
  | low hx' hy' =>
    exact (b.low_bill hj hd hl hq hs hu hz pk ht hΓ hg (hx.trans hx') (hy.trans hy')).trans
      (le_add_of_nonneg_right (mul_nonneg (by norm_num) h₁))
  | scalar hn _ =>
    have hv : planeY F = 0 := Nat.eq_zero_of_le_zero
      (by exact_mod_cast b.height.trans_eq hn)
    exact (b.value_bill hj hd hl hq hs hu hz pk ht hΓ hc hg hv).trans
      (le_add_of_nonneg_right (mul_nonneg (by norm_num) h₁))
  | high hn M N hM hN =>
    rcases b.cut.kind with ⟨hv,_,_⟩ | ⟨a,d,hp⟩
    · apply (b.value_bill hj hd hl hq hs hu hz pk ht hΓ hc hg hv).trans
      linarith only [mul_nonneg (sub_nonneg.mpr b.min) h₀,mul_le_mul_of_nonneg_left
        (line_pair_le hd.le) (show 0 ≤ 2*n-1 by linarith only [hn])]
    exact b.branch.line_bill b.prime b.seed hl hj hd (hl b.graph) hs hu (b.small hj hd hl hq)
      hz pk ht hΓ hc hg hM hN (b.direct hp b.width b.height b.cut.proper hj hd hl hq)
end Iris71.Geo.Flow
end
end

/- IrisGeoDirectSum -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Dual Iris71.Height
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open MvPolynomial (aeval)
variable {J C Z₀ : Ideal R} {L : List (Ideal R)} {F Q : R} {P : Phase} {s : K}
variable {G : Decoders} {Γ t : Finset K} {h x y : ℕ} {m n g η k u l : ℚ}
def Clear (Z₀ : Ideal R) (G : Decoders) (s : K) (Γ : Finset K) : Prop :=
  ∀ J : Ideal R, J.IsPrime → dim J = 1 → Z₀ ≤ J → ¬ Nonconstant J 3 → pEquation ∈ J →
    ∀ z ∈ Γ, atPrime G s J z → Nonconstant J 0 ∨ Nonconstant J 1
theorem Clear.weaken (q : Clear Z₀ G s Γ) (hl : Z₀ ≤ C) {Γ' : Finset K} (hs : Γ' ⊆ Γ) :
    Clear C G s Γ' :=
  fun J hp hd hj hn h z hz => q J hp hd (hl.trans hj) hn h z (hs hz)
theorem Clear.vertical (q : Clear C G s Γ) (hj : J.IsPrime) (hd : dim J = 1) (hl : C ≤ J)
    (he : pEquation ∈ J) (hs : ¬ Nonconstant J 3) (hz : On G s J Γ) :
    (Γ.card:ℚ) ≤ mixed J [frame 1 1] := by
  rcases Γ.eq_empty_or_nonempty with h|⟨z,hz'⟩
  · rw [h,Finset.card_empty,Nat.cast_zero]
    exact mixed_nonneg (proper1 (frame_good ..)) hd.le
  obtain ⟨c,hc⟩ := not_forall_not.mp hs
  have eq (a : K) (ha : a ∈ Γ) : point G s a 3 = c := by
    have hh := hz a ha _ hc
    simpa only [map_sub,MvPolynomial.aeval_X,MvPolynomial.aeval_C,sub_eq_zero,
      Algebra.algebraMap_self_apply] using hh
  have hi : ∃ i, Nonconstant J i ∧ MvPolynomial.X i ∈ frame 1 1 := by
    rcases q J hj hd hl hs he z hz' (hz z hz') with hu|hv
    · exact ⟨0,hu,by simpa only [pow_one,pow_zero,mul_one] using!
        (frame_mem (d:=1) (w:=1) (a:=1) (b:=0) (c:=0) (by decide) (by decide))⟩
    exact ⟨1,hv,by simpa only [pow_one,pow_zero,mul_one,one_mul] using!
        (frame_mem (d:=1) (w:=1) (a:=0) (b:=1) (c:=0) (by decide) (by decide))⟩
  obtain ⟨i,hi,hm⟩ := hi
  apply point_cut hj hd.le (frame_good ..) (hi (point G s z i)) _ (point_injective G s) hz
  · intro a ha
    have hh : a = z := seed_injective G s ((eq a ha).trans (eq z hz').symm)
    simp [hh]
  apply sub_mem hm
  rw [show MvPolynomial.C _ = algebraMap Ω R _ from rfl,Algebra.algebraMap_eq_smul_one]
  exact smul_mem _ _ (frame_good 1 1).1
theorem split_cost (h : Divisor C Q 1 L) (hd : dim C = 2)
    (hu : 0 ≤ u) (hl : 0 ≤ l) (hk : 0 ≤ k) :
    (L.map (fun J => u*mixed J [axisU]+l*mixed J [frame 1 1]+k*lineN J)).sum ≤
      u*mixed C [varied Ω Q,axisU]+l*mixed C [varied Ω Q,frame 1 1]+k*mixed C [varied Ω Q,S] := by
  have he (s : List (Ideal R)) :
      (s.map (fun J => u*mixed J [axisU]+l*mixed J [frame 1 1]+k*lineN J)).sum =
        u*(s.map (fun J => mixed J [axisU])).sum+l*(s.map (fun J => mixed J [frame 1 1])).sum+
          k*(s.map (fun J => mixed J [S])).sum := by
    induction s with
    | nil => simp
    | cons a s ih =>
      simp only [List.map_cons,List.sum_cons,ih]
      unfold lineN
      ring
  rw [he]
  have hm {A : System} (ha : Good A) :=
    h.globals [A] (varied Ω Q) (proper1 ha) rfl (varied_good _) (varied_var _)
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hm axisU_good) hu)
    (mul_le_mul_of_nonneg_left (hm (frame_good ..)) hl)) (mul_le_mul_of_nonneg_left (hm S_good) hk)
theorem reciprocal_eighth (k : ℚ) : reciprocal k ≤ 1/8 :=
  (show reciprocal k ≤ 10/89 from min_le_left _ _).trans (by norm_num)
theorem LawBudget.sum (b : LawBudget C F Q m n) (hz : On G s C Γ) (pk : Packet G s t h)
    (ht : Tuning P h) (hΓ : Γ ⊆ t) (hr : Clear C G s Γ) (hc : Frame P η)
    (hg : Plane.fee θ m n ≤ g) (hx : planeX F ≤ x) (hy : planeY F ≤ y)
    (q : Fare P m n g x y k u l) :
    reciprocal k * Γ.card ≤ u*mixed C [varied Ω Q,axisU]+l*mixed C [varied Ω Q,frame 1 1]+
      reciprocal k*mixed C [varied Ω Q,S] := by
  obtain ⟨L,hL⟩ := proper_cut b.prime b.cut.proper (show dim C = 1+1 from b.size)
  have h₀ := q.prices b.order ((b.lower.trans b.value).trans ((Dual.slope.le_fee b.order).trans hg))
  have hl₀ := (reciprocal_eighth k).trans h₀.2.2
  have hl₁ := (reciprocal_nn k).trans hl₀
  apply le_trans _ (split_cost hL b.size h₀.2.1 hl₁ (reciprocal_nn k))
  apply div_sum hL b.prime b.size b.cut.proper hz
    (fun z hz' => b.cut.zeros _ _ _ (hz z hz' _ b.branch.mem)) (reciprocal_nn k)
  intro J hj Γ' hsub h'
  obtain ⟨hJ,hl,hf,hj'⟩ := hL.has J hj
  have hu := mixed_nonneg (proper1 axisU_good) hj'.le
  have hv := hu.trans (line_pair_le hj'.le)
  have hs := mul_nonneg (reciprocal_nn k) (lineN_nn hj'.le)
  by_cases h₃ : Nonconstant J 3
  · by_cases h₁ : Nonconstant J 0
    · exact (b.horizontal hJ hj' hl hf h₃ h₁ h' pk ht (hsub.trans hΓ) hc hg hx hy q).trans
        (le_add_of_nonneg_right hs)
    have hh := constant_value h' h₁ pk ht (hsub.trans hΓ)
    exact (mul_le_mul_of_nonneg_left (hh.trans (lineN_pos hJ hj' h₃)) (reciprocal_nn k)).trans
      (le_add_of_nonneg_left (add_nonneg (mul_nonneg h₀.2.1 hu) (mul_nonneg hl₁ hv)))
  have hh := (hr.weaken le_rfl hsub).vertical hJ hj' hl (hl b.graph) h₃ h'
  exact (mul_le_mul hl₀ hh (Nat.cast_nonneg _) hl₁).trans
    ((le_add_of_nonneg_left (mul_nonneg h₀.2.1 hu)).trans (le_add_of_nonneg_right hs))
end Iris71.Geo.Flow
end
end

/- IrisGeoDirectCharge -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Dual
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {C : Ideal R} {F Q : R} {P : Phase} {s : K}
variable {G : Decoders} {Γ t : Finset K} {h x y : ℕ} {m n g η k u l a w : ℚ}
local notation "U" => axisU
local notation "B₁" => frame 1 1
local notation "B₂" => frame 2 2
abbrev Measure := System → System → ℚ
def row (x y a k u l w : ℚ) (μ : Measure) :=
  u*(((y+1)/2)*μ B₂ U + a*μ U S) +
    l*(μ B₂ B₁ + (x-1)*μ B₁ B₁ + a*μ B₁ S) +
    reciprocal k*(x*μ U S + ((y+1)/2)*μ B₂ S + w*μ B₂ S)
def area (C : Ideal R) : Measure := fun A B => mixed C [A,B]
theorem row_mono {x y : ℚ} {μ ν : Measure} (hx : 1 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a)
    (hu : 0 ≤ u) (hl : 0 ≤ l) (hw : 0 ≤ w)
    (hle : ∀ A B : System, Good A → Good B → μ A B ≤ ν A B) :
    row x y a k u l w μ ≤ row x y a k u l w ν := by
  have hx' : 0 ≤ x := le_trans (by norm_num) hx
  have hy' : 0 ≤ (y+1)/2 := by positivity
  have hk := reciprocal_nn k
  have hz := sub_nonneg.mpr hx
  unfold row
  gcongr <;> apply hle <;> first | exact axisU_good | exact S_good | exact frame_good ..
theorem row_add {x y : ℚ} (μ ν : Measure) :
    row x y a k u l w (fun A B => μ A B+ν A B) = row x y a k u l w μ + row x y a k u l w ν := by
  unfold row;ring
theorem row_list {x y : ℚ} (L : List (Ideal R)) :
    (L.map (fun C => row x y a k u l w (area C))).sum =
      row x y a k u l w (fun A B => (L.map (fun C => mixed C [A,B])).sum) := by
  induction L with
  | nil => simp [row]
  | cons C L ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    exact (row_add (area C) (fun A B => (L.map (fun J => mixed J [A,B])).sum)).symm
theorem row_vacant {x y : ℚ} (hd : dim C ≤ 2) (hx : 1 ≤ x) (hy : 0 ≤ y)
    (ha : 0 ≤ a) (hu : 0 ≤ u) (hl : 0 ≤ l) (hw : 0 ≤ w) :
    l*mixed C [B₂,B₁] + reciprocal k*(w*mixed C [B₂,S]) ≤ row x y a k u l w (area C) := by
  have hx' : 0 ≤ x := le_trans (by norm_num) hx
  have hy' : 0 ≤ (y+1)/2 := by positivity
  have hh := positive2 hd (frame_good 2 2) axisU_good
  have hz := positive2 hd axisU_good S_good
  have ht := positive2 hd (frame_good 1 1) (frame_good 1 1)
  have hs := positive2 hd (frame_good 1 1) S_good
  have hm := positive2 hd (frame_good 2 2) S_good
  have hn := sub_nonneg.mpr hx
  unfold row area
  apply add_le_add
  · exact (mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_right (mul_nonneg hn ht)).trans (le_add_of_nonneg_right
        (mul_nonneg ha hs))) hl).trans (le_add_of_nonneg_left (by positivity))
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (reciprocal_nn _)
theorem LawBudget.charge (b : LawBudget C F Q m n) (hz : On G s C Γ) (pk : Packet G s t h)
    (ht : Tuning P h) (hΓ : Γ ⊆ t) (hr : Clear C G s Γ) (hc : Frame P η)
    (hg : Plane.fee θ m n ≤ g) (hx : planeX F ≤ x) (hy : planeY F ≤ y)
    (q : Fare P m n g x y k u l) (ha : (planeA F:ℚ) ≤ a) (hw : 0 ≤ w) :
    reciprocal k * Γ.card ≤ row x y a k u l w (area C) := by
  have h₀ := q.prices b.order ((b.lower.trans b.value).trans ((Dual.slope.le_fee b.order).trans hg))
  apply (b.sum hz pk ht hΓ hr hc hg hx hy q).trans
  apply add_le_add
  · exact add_le_add
      (mul_le_mul_of_nonneg_left (b.cut.upper b.prime b.size.le ha (Nat.cast_le.mpr hy)) h₀.2.1)
      (mul_le_mul_of_nonneg_left (b.cut.second b.size.le ha (Nat.cast_le.mpr hx))
        (le_trans (by norm_num) h₀.2.2))
  exact mul_le_mul_of_nonneg_left ((b.cut.seed b.prime b.size b.seed
    (Nat.cast_le.mpr hx) (Nat.cast_le.mpr hy)).trans (le_add_of_nonneg_right
      (mul_nonneg hw (positive2 b.size.le (frame_good ..) S_good)))) (reciprocal_nn k)
end Iris71.Geo.Flow
end
end

/- IrisGeoDirectGraph -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Dual Iris71.Height
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {C Z₀ : Ideal R} {L : List (Ideal R)} {A B D : System} {s : K} {G : Decoders}
variable {Γ : Finset K} {x y m n g η k u l a w : ℚ}
def graphArea (Z₀ : Ideal R) : Measure := fun A B =>
  p7000*mixed Z₀ [A,B,S]+mixed Z₀ [A,B,T]
theorem rotate3 (hd : dim Z₀ ≤ 3) (ha : Good A) (hb : Good B) (hc : Good D) :
    mixed Z₀ [A,B,D] = mixed Z₀ [B,D,A] :=
  mixed_perm (((proper1 hc).cons hb).cons ha) hd ((List.Perm.swap B A [D]).trans
    ((List.Perm.swap D A []).cons B))
theorem graph_seed (hp : Z₀.IsPrime) (hd : dim Z₀ = 3) (hs : Nonconstant Z₀ 3) (ha : Good A) :
    graphArea Z₀ A S = mixed Z₀ [A,S,T] := by
  let : Infinite (Generic 1) := Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
  have hm := generic_dimension slotsS hp (independent_slotsS hp hs)
  rw [hd,Fintype.card_fin] at hm
  have hj : dim (Z₀.map (generic slotsS Ω)) ≤ 2 := by omega
  have h₁ := ha.change_system (Generic 1) (generic slotsS Ω)
  have he := mixed_pow (l:=[liftSystem (Generic 1) (generic slotsS Ω) A])
    (by simpa [ProperList] using h₁) hj (standard_good (Fin 4) (Generic 1)) 0
  rw [pow_zero,Nat.cast_zero,zero_mul] at he
  rw [graphArea,rotate3 hd.le ha S_good S_good,mixed_slotsS hp hs ((proper1 ha).cons S_good)
    (by simp [hd]),List.map_cons,List.map_cons,List.map_nil,S_image,he,mul_zero,zero_add]
theorem graph_bound_aux (N : ℕ) (h : Divisor Z₀ (MvPolynomial.X 3 ^ N - MvPolynomial.X 4) 2 L)
    (hd : dim Z₀ = 3) (ha : Good A) (hb : Good B) :
    (L.map (fun C => mixed C [A,B])).sum ≤ N*mixed Z₀ [A,B,S]+mixed Z₀ [A,B,T] := by
  have hl := (proper1 hb).cons ha
  have hh := h.globals [A,B] _ hl rfl ((S_good.pow N).mul T_good) (graph_member N)
  rw [mixed_mul hl hd.le (S_good.pow N) T_good,mixed_pow hl hd.le S_good,
    rotate3 hd.le S_good ha hb,rotate3 hd.le T_good ha hb] at hh
  exact hh
theorem graph_bound (h : Divisor Z₀ pEquation 2 L) (hd : dim Z₀ = 3) (ha : Good A) (hb : Good B) :
    (L.map (fun C => mixed C [A,B])).sum ≤ graphArea Z₀ A B :=
  graph_bound_aux p7000 h hd ha hb
theorem graph_span (h : Divisor Z₀ pEquation 2 L) (hp : Z₀.IsPrime)
    (hd : dim Z₀ = 3) (hi : seedIdeal Z₀ = ⊥) (hC : C ∈ L) (hs : Nonconstant C 3)
    (hn : mixed Z₀ [axisU,S,T] ≤ n) (hm : mixed Z₀ [frame 2 2,S,T] ≤ 2*m) (ho : n ≤ m) :
    SpanBudget C m n := by
  obtain ⟨hc,_,he,hd'⟩ := h.has C hC
  have hu {A : System} (ha : Good A) : mixed C [A,S] ≤ mixed Z₀ [A,S,T] := by
    rw [← graph_seed hp hd (seed_first hi) ha]
    exact (list_bound (f:=fun J => mixed J [A,S]) hC (fun J hj =>
      positive2 (h.has J hj).2.2.2.le ha S_good)).trans (graph_bound h hd ha S_good)
  exact ⟨hc,hd',hs,he,(hu axisU_good).trans hn,(hu (frame_good ..)).trans hm,ho⟩
theorem graph_charge (h : Divisor Z₀ pEquation 2 L) (hp : Z₀.IsPrime)
    (hd : dim Z₀ = 3) (hi : seedIdeal Z₀ = ⊥) (hz : On G s Z₀ Γ)
    (hx : 1 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a) (hu : 0 ≤ u) (hl : 0 ≤ l) (hw : 0 ≤ w)
    (hr : ∀ C ∈ L, ∀ Γ' ⊆ Γ, On G s C Γ' →
      reciprocal k*(Γ':Finset K).card ≤ row x y a k u l w (area C)) :
    reciprocal k*Γ.card ≤ row x y a k u l w (graphArea Z₀) := by
  have hh := div_sum h hp hd (graph_proper hi) hz (fun z _ => pEquation_zero G s z)
    (reciprocal_nn k) (price:=fun C => row x y a k u l w (area C)) hr
  rw [row_list] at hh
  exact hh.trans (row_mono hx hy ha hu hl hw (fun _ _ ha hb => graph_bound h hd ha hb))
end Iris71.Geo.Flow
end
end

/- IrisGeoDirectIndex -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Dual
variable {Z₀ : Ideal R} {A B : System} {F : R} {d : ℕ} {m n g : ℚ}
local notation "U" => axisU
local notation "B₁" => frame 1 1
local notation "B₂" => frame 2 2
def indexX (Z₀ : Ideal R) := graphArea Z₀ B₂ U
def indexS (Z₀ : Ideal R) := (graphArea Z₀ B₂ B₂-indexX Z₀)/2
def depthM (Z₀ : Ideal R) := mixed Z₀ [B₂,S,T]/2
def depthN (Z₀ : Ideal R) := mixed Z₀ [U,S,T]
def planeHeight (F : R) : ℚ := planeA F+(p7000:ℚ)*planeB F
theorem graph_nn (hd : dim Z₀ = 3) (ha : Good A) (hb : Good B) :
    0 ≤ graphArea Z₀ A B := add_nonneg
  (mul_nonneg (Nat.cast_nonneg _) (mixed_nonneg (((proper1 S_good).cons hb).cons ha) hd.le))
  (mixed_nonneg (((proper1 T_good).cons hb).cons ha) hd.le)
theorem graph_swap (hd : dim Z₀ = 3) (ha : Good A) (hb : Good B) :
    graphArea Z₀ A B = graphArea Z₀ B A := by
  rw [graphArea,three_swap hd ha hb S_good,three_swap hd ha hb T_good];rfl
theorem graph_double (hd : dim Z₀ = 3) (ha : Good A) :
    2*graphArea Z₀ B₁ A ≤ graphArea Z₀ B₂ A := by
  unfold graphArea
  rw [mul_add,mul_left_comm]
  exact add_le_add (mul_le_mul_of_nonneg_left (jet_index ((proper1 S_good).cons ha) hd.le)
    (Nat.cast_nonneg _)) (jet_index ((proper1 T_good).cons ha) hd.le)
theorem graph_incl (hd : dim Z₀ = 3) (ha : Good A) :
    graphArea Z₀ U A ≤ graphArea Z₀ B₁ A := by
  have hu : U ≤ B₁ := axisU_in.trans (frame_order le_rfl (by decide))
  exact add_le_add (mul_le_mul_of_nonneg_left
    (mixed_mono ((proper1 S_good).cons ha) hd.le axisU_good (frame_good ..) hu)
    (Nat.cast_nonneg _)) (mixed_mono ((proper1 T_good).cons ha) hd.le axisU_good (frame_good ..) hu)
theorem graph_jet (hd : dim Z₀ = 3) (ha : Good A) :
    graphArea Z₀ «Y» A = 59128*graphArea Z₀ U A+14448*graphArea Z₀ B₂ A := by
  unfold graphArea
  rw [jet_mixed ((proper1 S_good).cons ha) hd.le,jet_mixed ((proper1 T_good).cons ha) hd.le]
  ring
theorem graph_pair (hd : dim Z₀ = 3) : graphArea Z₀ B₂ B₁ ≤ indexS Z₀+indexX Z₀/2 := by
  have hh := graph_double hd (frame_good 2 2)
  rw [graph_swap hd (frame_good 1 1) (frame_good 2 2)] at hh
  unfold indexS
  linarith only [hh]
theorem graph_index (hd : dim Z₀ = 3) : Link.Index (indexS Z₀) (indexX Z₀) := by
  have hx := graph_incl hd (frame_good 2 2)
  rw [graph_swap hd axisU_good (frame_good 2 2)] at hx
  refine ⟨graph_nn hd (frame_good ..) axisU_good,?_⟩
  unfold indexS indexX
  linarith only [hx,graph_double hd (frame_good 2 2)]
theorem graph_price (hd : dim Z₀ = 3) :
    Link.jet θ (indexS Z₀) (indexX Z₀) ≤ p7000*degreeI Z₀+degreeJ Z₀ := by
  have hh := graph_jet hd jet_good
  rw [graph_swap hd axisU_good jet_good,graph_swap hd (frame_good 2 2) jet_good,
    graph_jet hd axisU_good,graph_jet hd (frame_good 2 2),graph_swap hd axisU_good (frame_good 2 2)] at hh
  have he : graphArea Z₀ «Y» «Y» / 88024^2 = p7000*degreeI Z₀+degreeJ Z₀ := by
    unfold graphArea degreeI degreeJ;ring
  rw [← he,hh]
  unfold Link.jet Link.c Plane.a θ indexS indexX
  linarith only [graph_nn hd axisU_good axisU_good]
theorem graph_width (hp : Z₀.IsPrime) (hd : dim Z₀ = 3) (hv : dim (planeIdeal Z₀) = 3) :
    2*graphArea Z₀ B₁ B₁ ≤ indexX Z₀ := by
  have hh := graph_double hd axisU_good
  rw [graph_swap hd (frame_good 1 1) axisU_good,graphArea,
    (plane_widths hp hd hv).1,(plane_widths hp hd hv).2] at hh
  exact hh
theorem graph_height (q : PlaneLaw Z₀ F d) :
    graphArea Z₀ B₁ B₁ = (d:ℚ)*planeHeight F := by
  rw [graphArea,q.first,q.second,planeHeight]
  ring
theorem graph_fee (hd : dim Z₀ = 3) :
    Plane.fee θ (depthM Z₀) (depthN Z₀) = degreeG Z₀ := by
  unfold Plane.fee θ depthM depthN degreeG
  rw [jet_mixed seeds_proper hd.le]
  ring
end Iris71.Geo.Flow
end
end

/- IrisGeoDirectPlane -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Dual
variable {Z₀ : Ideal R} {F : R} {d : ℕ} {k u l w : ℚ}
local notation "U" => axisU
local notation "B₁" => frame 1 1
local notation "B₂" => frame 2 2
theorem depth_total (hd : dim Z₀ = 3) (q : PlaneLaw Z₀ F d) :
    (d:ℚ)*planeX F ≤ depthM Z₀ := by
  unfold depthM
  rw [← q.total]
  linarith only [jet_index seeds_proper hd.le]
theorem depth_value (q : PlaneLaw Z₀ F d) : depthN Z₀ = (d:ℚ)*planeY F := q.value
theorem depth_order (hd : dim Z₀ = 3) :
    depthN Z₀ ≤ depthM Z₀ := by
  have ht : U ≤ B₁ := axisU_in.trans (frame_order le_rfl (by decide))
  have hh := mixed_mono seeds_proper hd.le axisU_good (frame_good ..) ht
  unfold depthN depthM
  linarith only [hh,jet_index seeds_proper hd.le]
theorem depth_width (hd : dim Z₀ = 3) (q : PlaneLaw Z₀ F d) :
    (planeX F:ℚ) ≤ depthM Z₀ :=
  (le_mul_of_one_le_left (Nat.cast_nonneg _) (show (1:ℚ) ≤ d by exact_mod_cast q.pos)).trans
    (depth_total hd q)
theorem depth_height (q : PlaneLaw Z₀ F d) : (planeY F:ℚ) ≤ depthN Z₀ := by
  rw [depth_value q]
  exact le_mul_of_one_le_left (Nat.cast_nonneg _) (show (1:ℚ) ≤ d by exact_mod_cast q.pos)
theorem depth_nat (hd : dim Z₀ = 3) : ∃ M : ℕ, (M:ℚ) = 2*depthM Z₀ := by
  have hh := mixed_nonneg (seeds_proper.cons (frame_good 2 2)) hd.le
  unfold mixed at hh
  have ht : 0 ≤ symbol Z₀ [B₂,S,T] := by exact_mod_cast hh
  refine ⟨(symbol Z₀ [B₂,S,T]).toNat,?_⟩
  unfold depthM mixed
  rw [← Int.cast_natCast,Int.toNat_of_nonneg ht]
  ring
theorem depth_nat' (q : PlaneLaw Z₀ F d) : ∃ N : ℕ, (N:ℚ) = 2*depthN Z₀ := by
  refine ⟨2*d*planeY F,?_⟩
  rw [depth_value q];push_cast;ring
def extra (x y m n w : ℚ) := x*n+(y+1)*m+2*m*w
theorem row_plane (q : PlaneLaw Z₀ F d) (hp : Z₀.IsPrime) (hd : dim Z₀ = 3)
    (hi : seedIdeal Z₀ = ⊥) (hv : dim (planeIdeal Z₀) = 3) (hx : 1 ≤ planeX F)
    (hu : 0 ≤ u) (hl : 0 ≤ l) :
    row (planeX F) (planeY F) (planeHeight F) k u l w (graphArea Z₀) ≤
      u*((planeY F+1/2:ℚ)*indexX Z₀)+l*(indexS Z₀+planeX F*indexX Z₀)+
      reciprocal k*extra (planeX F) (planeY F) (depthM Z₀) (depthN Z₀) w := by
  have hs := seed_first hi
  have hw := graph_width hp hd hv
  rw [graph_height q] at hw
  have hₓ : (1:ℚ) ≤ planeX F := by exact_mod_cast hx
  have hU : graphArea Z₀ U S = (d:ℚ)*planeY F := (graph_seed hp hd hs axisU_good).trans q.value
  have hL : graphArea Z₀ B₁ S = (d:ℚ)*planeX F := (graph_seed hp hd hs (frame_good ..)).trans q.total
  have hM : graphArea Z₀ B₂ S = 2*depthM Z₀ := by
    rw [graph_seed hp hd hs (frame_good ..),depthM];ring
  have hv' : graphArea Z₀ B₂ U = indexX Z₀ := rfl
  rw [row,hU,hL,hM,hv',graph_height q]
  apply add_le_add
  · apply add_le_add
    · apply mul_le_mul_of_nonneg_left _ hu
      linarith only [mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α:=ℚ) (planeY F))]
    apply mul_le_mul_of_nonneg_left _ hl
    linarith only [graph_pair hd,mul_le_mul_of_nonneg_left hw
      (show 0 ≤ (planeX F:ℚ)-1/2 by linarith only [hₓ])]
  rw [extra,depth_value q]
  exact le_of_eq (by ring)
end Iris71.Geo.Flow
end
end

/- IrisGeoDirectArithmetic -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Geo.Flow
open Iris71.Dual Plane Link
variable {qx b x y m n g D : ℚ}
theorem high_direct (hi : Index b qx) (hx : x ≤ m) (hy : y ≤ n)
    (ho : n ≤ m) (hn : 1 ≤ n) (hg : fee θ m n ≤ g) :
    (2*m-2*n)*((y+1/2)*qx)+(2*n-1)*(b+x*qx) ≤ high θ g * Link.jet θ b qx := by
  apply le_trans _ (high_bound hi Dual.slope hn ho hg)
  have h₁ := mul_le_mul_of_nonneg_right hx hi.pos
  have h₂ := mul_le_mul_of_nonneg_right hy hi.pos
  linarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 2*n-1 by linarith only [hn]),
    mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 2*m-2*n by linarith only [ho]),hi.pos]
theorem scalar_direct (hi : Index b qx) (hx : x ≤ m) (hy : y ≤ 0)
    (hm : 2 ≤ m) (hg : fee θ m 0 ≤ g) :
    m*((y+1/2)*qx)+(1/8)*(b+x*qx) ≤ high θ g * Link.jet θ b qx := by
  have h₁ : (1/8)/c θ ≤ high θ g := by
    apply le_trans _ ((le_max_left _ _).trans (le_max_left _ _))
    apply div_le_div_of_nonneg_right _ (c_pos Dual.slope).le
    norm_num [fee,θ] at hg
    linarith only [hg,hm]
  have h₂ : (5*m/8+1/16)/a θ ≤ high θ g := by
    apply le_trans _ ((le_max_right _ _).trans (le_max_left _ _))
    have h₃ := pow_le_pow_left₀ (by unfold fee θ;norm_num;linarith only [hm]) hg 2
    norm_num [fee,θ,a] at h₃ ⊢
    linarith only [h₃,hm,sq_nonneg (m-1)]
  apply le_trans _ (hi.factor Dual.slope h₁ h₂)
  linarith only [mul_le_mul_of_nonneg_right hx hi.pos,mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hy hi.pos) (show 0 ≤ m by linarith only [hm])]
theorem low_direct (hi : Index b qx) (hx : x ≤ 6) (hy : y ≤ 1) (hd : 10 ≤ D) :
    (D-1)*((y+1/2)*qx)+(1/8)*(b+x*qx) ≤ ((3*D/2)/a θ) * Link.jet θ b qx := by
  have h₁ : (1/8)/c θ ≤ (3*D/2)/a θ := by
    norm_num [θ,a,c];linarith only [hd]
  apply le_trans _ (hi.factor Dual.slope h₁ (le_refl _))
  linarith only [hi.pos,mul_le_mul_of_nonneg_right hx hi.pos,mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hy hi.pos) (show 0 ≤ D-1 by linarith only [hd])]
theorem extra_bound {w : ℚ} (ho : n ≤ m) (hx : x ≤ m) (hy : y ≤ m)
    (hn : 0 ≤ n) : extra x y m n w ≤ m*(2*m+1+2*w) := by
  have hh := hn.trans ho
  unfold extra
  linarith only [mul_le_mul_of_nonneg_right hx hn,mul_le_mul_of_nonneg_right hy hh,
    mul_le_mul_of_nonneg_left ho hh]
end Iris71.Geo.Flow
end

/- IrisLinkRate -/
section
namespace Iris71.Dual
open Link Plane Census
def Entry.I (z : Entry) := 4*B*(z.H-z.G/2)
def Entry.R (z : Entry) := 4*A*(z.J-z.G/2)
def inflate : ℚ := 10003/10000
def ProperBill (P : Phase) (z : Entry) :=
  reciprocal (P.L₂*z.G)*z.N*scale ≤ inflate*p*z.I*high θ z.G
def LowBill (P : Phase) (z : Entry) :=
  reciprocal (P.L₀*lowDegree z.G)*z.N*scale ≤ inflate*p*z.I*((3*lowDegree z.G/2)/a θ)
variable {P : Phase} {z : Entry} {x : ℚ}
theorem Charged.I_nn (hc : Charged P z) : 0 ≤ z.I :=
  mul_nonneg (mul_nonneg (by norm_num) B_pos.le) (sub_nonneg.mpr hc.front)
theorem Charged.R_nn (hc : Charged P z) : 0 ≤ z.R :=
  mul_nonneg (mul_nonneg (by norm_num) A_pos.le) (sub_nonneg.mpr hc.reverseHalf)
theorem inflate_pos : 0 < inflate := by norm_num [inflate]
theorem high_cost {g : ℚ} (hg : 0 ≤ g) (hx : g ≤ x) : high θ g ≤ areaCost x := by
  have h₀ := hg.trans hx
  have h₁ := pow_le_pow_left₀ hg hx 2
  unfold high areaCost
  apply max_le
  · apply max_le
    · apply le_max_of_le_left
      norm_num [θ,c,val,unit,Certificate.rat]
      linarith only [hg,hx]
    · apply le_max_of_le_right
      norm_num [θ,a,val,unit,Certificate.rat]
      linarith only [h₁,sq_nonneg g]
  · apply le_max_of_le_left
    norm_num [θ,a,val,unit,Certificate.rat]
    linarith only [hg,hx]
theorem high_rate (hc : Charged P z) (hh : ProperBill P z) (hx : z.G ≤ x) :
    P.properRate x*z.N ≤ z.H-z.G/2 := by
  have h₀ := reciprocal_anti (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg P.L₂))
  have h₁ := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₀ hc.samples)
    scale_pos.le).trans hh
  have h₂ := (high_pos slope _).trans_le (high_cost hc.degree hx)
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_left (high_cost hc.degree hx)
    (mul_nonneg (mul_nonneg inflate_pos.le p_pos.le) hc.I_nn))
  have h₄ : 37247*inflate*p*(4*B) ≤ scale := by norm_num [inflate,p,B,scale]
  unfold Phase.properRate
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ h₂).mpr
  apply le_of_mul_le_mul_right _ scale_pos
  unfold Entry.I at h₃
  linarith only [h₃,mul_le_mul_of_nonneg_right h₄
    (mul_nonneg (sub_nonneg.mpr hc.front) h₂.le)]
theorem low_rate (hc : Charged P z) (hh : LowBill P z) (hx : z.G ≤ x) :
    P.lowRate x*z.N ≤ z.H-z.G/2 := by
  have hd : lowDegree z.G ≤ lowDegree x :=
    max_le_max le_rfl (mul_le_mul_of_nonneg_left hx (val_nn _))
  have h₀ := reciprocal_anti (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg P.L₀))
  have h₁ := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₀ hc.samples)
    scale_pos.le).trans hh
  have hd' : (3*lowDegree z.G/2)/a θ ≤ (3*lowDegree x/2)/a θ := by
    apply div_le_div_of_nonneg_right _ slope.ap.le
    linarith only [hd]
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left hd'
    (mul_nonneg (mul_nonneg inflate_pos.le p_pos.le) hc.I_nn))
  have h₃ : 6813*inflate*p*(4*B)*(3/2) ≤ scale*a θ := by
    norm_num [inflate,p,B,a,θ,scale]
  unfold Phase.lowRate
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (lowDegree_pos _)).mpr
  apply le_of_mul_le_mul_right _ (mul_pos scale_pos slope.ap)
  unfold Entry.I at h₂
  rw [← mul_div_assoc] at h₂
  have h₄ := (le_div_iff₀ slope.ap).mp h₂
  linarith only [h₄,mul_le_mul_of_nonneg_right h₃
    (mul_nonneg (sub_nonneg.mpr hc.front) (lowDegree_pos x).le)]
end Iris71.Dual
end

/- IrisLinkGraph -/
section
namespace Iris71.Dual
open Link Plane Census
def GraphBill (z : Entry) : Prop :=
  z.N*scale ≤ inflate * (681/1000*(89/10)*p*z.I*(z.G/a θ)^2 +
    400520*(z.I^3/V^2+z.I^2*z.G*(1/(θ*V)+1/(2*a θ*c θ))))
variable {P : Phase} {z : Entry} {g h x y : ℚ}
theorem graph_cost (hg : 0 ≤ g) (hh : 0 ≤ h) :
    inflate * (681/1000*(89/10)*p*(4*B*h)*(g/a θ)^2 +
      400520*((4*B*h)^3/V^2+(4*B*h)^2*g*(1/(θ*V)+1/(2*a θ*c θ))))
    ≤ graphCost g h*h*scale := by
  have h₀ : inflate*(681/1000*(89/10)*p*(4*B)/(a θ)^2) ≤ val 216123*scale := by
    norm_num [inflate,B,p,a,θ,val,unit,Certificate.rat,scale]
  have h₁ : inflate*400520*(4*B)^3/V^2 ≤ val 4387*scale := by
    norm_num [inflate,B,V,val,unit,Certificate.rat,scale]
  have h₂ : inflate*400520*(4*B)^2*(1/(θ*V)+1/(2*a θ*c θ)) ≤ val 359*scale := by
    norm_num [inflate,B,V,θ,c,a,val,unit,Certificate.rat,scale]
  unfold graphCost
  rw [div_pow]
  simp only [div_eq_mul_inv] at h₀ h₁ h₂ ⊢
  linarith only [mul_le_mul_of_nonneg_right h₀ (mul_nonneg (sq_nonneg g) hh),
    mul_le_mul_of_nonneg_right h₁ (pow_nonneg hh 3),
    mul_le_mul_of_nonneg_right h₂ (mul_nonneg hg (sq_nonneg h))]
theorem graph_mono (hg : 0 ≤ g) (hh : 0 ≤ h) (hx : g ≤ x) (hy : h ≤ y) :
    graphCost g h ≤ graphCost x y := by
  refine add_le_add (add_le_add ?_ ?_) ?_
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hg hx 2) (val_nn _)
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh hy 2) (val_nn _)
  · exact mul_le_mul (mul_le_mul_of_nonneg_left hx (val_nn _)) hy hh
      (mul_nonneg (val_nn _) (hg.trans hx))
theorem GraphBill.price (h : GraphBill z) (hc : Charged P z) (hz : 0 < z.G)
    (hx : z.G ≤ x) (hy : z.H-z.G/2 ≤ y) : Price z (1/graphCost x y) 0 265 := by
  have hh := sub_nonneg.mpr hc.front
  have h₀ := h.trans (graph_cost hc.degree hh)
  have h₁ := graph_mono hc.degree hh hx hy
  have h₂ : 0 < graphCost x y := by
    apply lt_of_lt_of_le _ h₁
    unfold graphCost
    have h₃ := val_pos (show 0 < 216123 by decide)
    have h₄ := val_nn 4387
    have h₅ := val_nn 359
    positivity
  refine ⟨?_,by simpa using hc.reverseHalf,hc.limit⟩
  rw [← le_sub_iff_add_le',div_mul_eq_mul_div]
  apply (div_le_iff₀ h₂).mpr
  apply le_of_mul_le_mul_right _ scale_pos
  linarith only [h₀,mul_le_mul_of_nonneg_right h₁ (mul_nonneg hh scale_pos.le)]
end Iris71.Dual
end

/- IrisLinkSleep -/
section
namespace Iris71.Dual
open Link Plane Census
def staticCoefficient := (4*131222^2+400520)/V^2
def DormantBill (P : Phase) (z : Entry) : Prop :=
  ∃ M : ℚ, 0 ≤ M ∧ z.N*scale ≤ (p+1)*z.R*z.G/c θ+M ∧
    M^4 * reciprocal (P.L₂*z.G)^3 ≤
      staticCoefficient * ((p+1)*z.G^2*z.R/a θ)^3
variable {P : Phase} {z : Entry} {g h x y : ℚ}
theorem dormant_linear (hg : 0 ≤ g) (hh : 0 ≤ h) :
    (p+1)*(4*A*h)*g/c θ ≤ val 649064*g*h*scale := by
  have h₀ : (p+1)*(4*A)/c θ ≤ val 649064*scale := by
    norm_num [p,A,c,θ,val,unit,Certificate.rat,scale]
  simp only [div_eq_mul_inv] at h₀ ⊢
  linarith only [mul_le_mul_of_nonneg_right h₀ (mul_nonneg hg hh)]
theorem dormant_quartic (g : ℚ) (hh : 0 ≤ h) :
    staticCoefficient * ((p+1)*g^2*(4*A*h)/a θ)^3 ≤
      (val 167182*scale)^4 * (g^2*h)^3 := by
  have h₀ : staticCoefficient * ((p+1)*(4*A)/a θ)^3 ≤ (val 167182*scale)^4 := by
    norm_num [staticCoefficient,V,p,A,a,θ,val,unit,Certificate.rat,scale]
  simp only [div_eq_mul_inv] at h₀ ⊢
  linarith only [mul_le_mul_of_nonneg_right h₀ (pow_nonneg (mul_nonneg (sq_nonneg g) hh) 3)]
theorem DormantBill.price (h : DormantBill P z) (hc : Charged P z) :
    P.Sleeping z := by
  obtain ⟨M,hm,hN,hM⟩ := h
  intro x hx y hy hu v hv hv'
  have h₀ := sub_nonneg.mpr hc.reverseHalf
  have hx' := hc.degree.trans hx
  have hy' := h₀.trans hy
  have h₁ := mul_le_mul hx hy h₀ hx'
  have h₂ := mul_le_mul (pow_le_pow_left₀ hc.degree hx 2) hy h₀ (sq_nonneg x)
  have h₃ := hM.trans (dormant_quartic z.G h₀)
  have h₄ := reciprocal_anti (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg P.L₂))
  have h₅ := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.le h₄ 3) (pow_nonneg hm 4)).trans h₃
  have h₆ := h₅.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) h₀) h₂ 3) (by positivity))
  rw [div_pow] at hv'
  have h₇ := (div_le_iff₀ (pow_pos hu 3)).mp hv'
  have hv₀ := val_nn 167182
  have hs := scale_pos
  have h₈ : M ≤ val 167182*v*scale := by
    by_contra! hlt
    have h₉ := pow_lt_pow_left₀ hlt (by positivity) (show 4 ≠ (0:ℕ) by decide)
    linarith only [h₆,mul_le_mul_of_nonneg_left h₇ (show 0 ≤ (val 167182*scale)^4 by positivity),
      mul_lt_mul_of_pos_right h₉ (pow_pos hu 3)]
  apply le_of_mul_le_mul_right _ hs
  unfold Entry.R at hN
  linarith only [hN,dormant_linear hc.degree h₀,h₈,
    mul_le_mul_of_nonneg_left h₁ (mul_nonneg (val_nn 649064) hs.le)]
end Iris71.Dual
end

/- IrisSheetAxis -/
section
namespace Iris71.Dual
open Plane
def width (j f : ℚ) := j/f+f/a θ+1
variable {P : Phase} {C : Sheet} {G x y j d t r v E f : ℚ} {z : Entry}
theorem width_room (hxy : y ≤ x) (hy : 1 ≤ y) (hj : 0 ≤ j) (hf : f = fee θ x y) :
    Room θ x y j (width j f) := by
  have hy' : 0 ≤ y := by linarith only [hy]
  have hx := hy'.trans hxy
  have hp : 0 < f := by linarith only [hy,hf,slope.le_fee hxy]
  have h₀ := div_nonneg hj hp.le
  have h₁ : f ≤ f/a θ*a θ := (div_mul_cancel₀ _ slope.ap.ne').ge
  have h₂ : f ≤ width j f*a θ := by
    unfold width
    linarith only [h₁,mul_nonneg h₀ slope.ap.le,slope.ap]
  refine ⟨slope.horizontal hx hy' (hf.ge.trans h₂),slope.vertical hxy hy' (hf.ge.trans h₂),?_,?_⟩
  · have h₃ : area x y ≤ f/a θ*f := by
      apply le_of_mul_le_mul_right _ slope.ap
      rw [hf]
      have h₄ := area_le hxy hy
      have h₅ : 0 ≤ area x y := hx.trans h₄
      linarith only [area_square θ x y,mul_nonneg h₅ slope.ap.le,
        congrArg (· * fee θ x y) (div_mul_cancel₀ (fee θ x y) slope.ap.ne')]
    rw [← hf]
    unfold width
    linarith only [h₃,hx,hy',hp,div_mul_cancel₀ j hp.ne']
  · intro _
    have h₃ := slope.horizontal hx hy' (hf.ge.trans h₁)
    have h₄ := hf.le.trans (slope.fee_le hxy)
    unfold width
    linarith only [hx,div_mul_cancel₀ j hp.ne',mul_le_mul_of_nonneg_left h₄ h₀,
      mul_le_mul_of_nonneg_right h₃ hx]
theorem Sheet.Reads.axis {tick : ℕ} (h : C.Reads P x y j) (hf : Frame P E)
    (hc : C.Cartesian P E z.t) (ha : Active z r)
    (hxy : y ≤ x) (hy : 1 ≤ y) (hj : 0 ≤ j) (hn : j ≤ C.n)
    (he : f = fee θ x y) (h₆ : f/a θ+1 ≤ tick) : C.Axis P tick r f := by
  let D := (E+2)/(z.t-val 250000)
  let d := min D (width j f)
  have hd : 0 < D := div_pos (by linarith only [hf.positive]) ha.available
  have hp : 0 < f := by linarith only [hy,he,slope.le_fee hxy]
  have hw := width_room hxy hy hj he
  have hv : 0 < width j f := by linarith only [hw.horizontal,hxy,hy]
  have ht : d*r ≤ val P.C := by
    have h₁ : d*r ≤ D*(z.t-val 250000) := mul_le_mul (min_le_left _ _) ha.2.2 ha.2.1.le hd.le
    unfold D at h₁
    rw [div_mul_cancel₀ _ ha.available.ne'] at h₁
    have h₂ : 1 ≤ val 101000000 := by norm_num [val,unit,Certificate.rat]
    exact h₁.trans ((le_mul_of_one_le_left (by linarith only [hf.positive]) h₂).trans hf.cart)
  have hn' : f*max 0 (d-tick) ≤ C.n := by
    have h₁ := h₆
    have h₂ : d ≤ width j f := min_le_right _ _
    unfold width at h₂
    have h₃ : d-tick ≤ j/f := by linarith only [h₁,h₂]
    rw [mul_max_of_nonneg _ _ hp.le,mul_zero]
    exact max_le C.degree ((mul_le_mul_of_nonneg_left h₃ hp.le).trans
      ((mul_div_cancel₀ j hp.ne').le.trans hn))
  refine ⟨d,lt_min hd hv,ht,hn',?_⟩
  rcases min_choice D (width j f) with h₁|h₁
  · change d = D at h₁
    rw [h₁]
    exact hc.1
  · change d = width j f at h₁
    rw [h₁]
    exact h _ hw
end Iris71.Dual
end

/- IrisLinked -/
section
namespace Iris71.Dual
variable {P : Phase} {z : Entry} {E : ℚ} {ι κ : Type*}
variable {I : Finset ι} {J : Finset κ} {s : ι → Sheet} {l : κ → Curve}
variable {top ρ : ℕ}
theorem ProperBill.price (h : ProperBill P z) (hc : Charged P z) :
    ∀ x ≥ z.G, Price z (P.properRate x) 0 265 := by
  intro x hx
  exact ⟨by linarith only [high_rate hc h hx],by simpa using hc.reverseHalf,hc.limit⟩
theorem LowBill.price (h : LowBill P z) (hc : Charged P z)
    (ht : z.N ≤ val top) (hr : val ρ*A*z.I ≤ B*z.R) :
    ∀ x ≥ z.G, Price z (P.lowRate x) (val ρ) (val top) := by
  have h₀ : val ρ*(z.H-z.G/2) ≤ z.J-z.G/2 := by
    apply le_of_mul_le_mul_right _ (mul_pos A_pos B_pos)
    unfold Entry.I Entry.R at hr
    linarith only [hr]
  intro x hx
  have h₁ := low_rate hc h hx
  exact ⟨by linarith only [h₁],by
    linarith only [h₀,mul_le_mul_of_nonneg_left h₁ (val_nn ρ)],ht⟩
theorem Allocation.link_proper (h : Allocation P E z I J s l) (hf : Frame P E)
    (hc : Charged P z) (hz : 0 < z.G) (he : z.family = .full)
    (hb : ProperBill P z) (hs : ∀ i ∈ I, val 820000 < z.t → (s i).High P z) :
    Linked P z :=
  .proper he (hb.price hc) (h.high hf hc hz hs)
theorem Allocation.link_graph (h : Allocation P E z I J s l) (hf : Frame P E)
    (hc : Charged P z) (hz : 0 < z.G) (he : z.family = .full)
    (hb : GraphBill z) (hs : ∀ i ∈ I, val 820000 < z.t → (s i).Large P z) :
    Linked P z :=
  .graph he (fun _ hx _ hy => hb.price hc hz hx hy) (h.large hf hc hz hs)
theorem Allocation.link_dormant (h : Allocation P E z I J s l) (hf : Frame P E)
    (hc : Charged P z) (hz : 0 < z.G) (he : z.family = .full)
    (hb : DormantBill P z) (hs : ∀ i ∈ I, val 820000 < z.t → (s i).Large P z) :
    Linked P z :=
  .dormant he (hb.price hc) (h.large hf hc hz hs)
theorem Allocation.link_low (h : Allocation P E z I J s l) (hf : Frame P E)
    (hc : Charged P z) (hz : 0 < z.G) (he : LowCase z.family top ρ)
    (hb : LowBill P z) (ht : z.N ≤ val top) (hr : val ρ*A*z.I ≤ B*z.R)
    (hs : ∀ i ∈ I, val 820000 < z.t → (s i).Low P z) :
    Linked P z :=
  .low he (hb.price hc ht hr) (h.low hf hc hz hs)
end Iris71.Dual
end

/- IrisGeoDirectTrial -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Dual
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {Z₀ : Ideal R} {F : R} {d : ℕ} {P : Phase} {z : Entry} {Γ : Finset K}
variable {k u l v : ℚ}
def curveLoss (g : ℚ) : ℚ := 550000*(g/θ)^2
def curveRate (m : ℚ) : ℚ := 273250*m
structure Trial (P : Phase) (z : Entry) (Z₀ : Ideal R) (F : R) (d : ℕ) (Γ : Finset K) : Prop where
  parent : Parent Z₀ false
  view : dim (planeIdeal Z₀) = 3
  law : PlaneLaw Z₀ F d
  total : 1 ≤ planeX F
  active : 1 ≤ planeB F
  size : degreeG Z₀ = z.G
  left : degreeI Z₀ = z.I
  right : degreeJ Z₀ = z.R
  cap : z.R ≤ 300000
  usable : z.N = 0 ∨ z.N*Census.scale + curveLoss z.G ≤ Γ.card
  paid : ∀ k u l : ℚ, Fare P (depthM Z₀) (depthN Z₀) z.G (planeX F) (planeY F) k u l →
    reciprocal k*Γ.card ≤
      row (planeX F) (planeY F) (planeHeight F) k u l (curveRate (depthM Z₀)) (graphArea Z₀)
theorem Trial.factor (q : Trial P z Z₀ F d Γ) :
    Link.jet θ (indexS Z₀) (indexX Z₀) ≤ inflate*Census.p*z.I := by
  have hh := graph_price q.parent.size
  rw [q.left,q.right] at hh
  have hi := q.law.lowerI q.parent.prime q.parent.size q.view
  rw [q.left] at hi
  have hb : (1:ℚ) ≤ (d:ℚ)*planeB F := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast q.law.pos) (by exact_mod_cast q.active)
  apply hh.trans
  norm_num [p7000,θ,inflate,Census.p] at hi ⊢
  linarith only [q.cap,hi,hb]
theorem depth_global (q : PlaneLaw Z₀ F d) (hd : dim Z₀ = 3) {g : ℚ}
    (hg : degreeG Z₀ ≤ g) : depthM Z₀ ≤ g/θ := by
  apply (le_div_iff₀ Dual.slope.pos).mpr
  have hh := (graph_fee hd).le.trans hg
  have hn := (Nat.cast_nonneg _).trans (depth_height q)
  unfold Plane.fee at hh
  linarith only [hh,mul_nonneg (sub_nonneg.mpr Dual.slope.lt.le) hn]
theorem Trial.loss (q : Trial P z Z₀ F d Γ) :
    extra (planeX F) (planeY F) (depthM Z₀) (depthN Z₀)
      (curveRate (depthM Z₀)) ≤ curveLoss z.G := by
  have hx := depth_width q.parent.size q.law
  have hy := depth_height q.law
  have ho := depth_order q.parent.size
  have hm := (show (1:ℚ) ≤ planeX F by exact_mod_cast q.total).trans hx
  have hm' := le_trans (by norm_num : (0:ℚ) ≤ 1) hm
  apply (extra_bound ho hx (hy.trans ho) ((Nat.cast_nonneg _).trans hy)).trans
  have hh := pow_le_pow_left₀ hm' (depth_global q.law q.parent.size q.size.le) 2
  unfold curveRate curveLoss
  linarith only [hh,mul_le_mul_of_nonneg_left hm hm',hm']
theorem Trial.bill (q : Trial P z Z₀ F d Γ)
    (hf : Fare P (depthM Z₀) (depthN Z₀) z.G (planeX F) (planeY F) k u l) (hv : 0 ≤ v)
    (hr : u*((planeY F+1/2:ℚ)*indexX Z₀)+l*(indexS Z₀+planeX F*indexX Z₀) ≤
      v*Link.jet θ (indexS Z₀) (indexX Z₀)) :
    reciprocal k*z.N*Census.scale ≤ inflate*Census.p*z.I*v := by
  have ho := depth_order q.parent.size
  have hg := (graph_fee q.parent.size).trans q.size
  have hn := (Nat.cast_nonneg _).trans (depth_height q.law)
  have h₀ := hf.prices ho (hn.trans ((Dual.slope.le_fee ho).trans hg.le))
  have hh := (q.paid k u l hf).trans (row_plane q.law q.parent.prime q.parent.size
    q.parent.seeds q.view q.total h₀.2.1 (by linarith only [h₀.2.2]))
  have hi := (graph_index q.parent.size).jet_nn Dual.slope
  have ht := mul_le_mul_of_nonneg_left q.factor hv
  rcases q.usable with he|he
  · rw [he,mul_zero,zero_mul]
    exact mul_nonneg (hi.trans q.factor) hv
  linarith only [hr,ht,hh,mul_le_mul_of_nonneg_left (add_le_add_right q.loss
    (z.N*Census.scale) |>.trans he) (reciprocal_nn k)]
end Iris71.Geo.Flow
end
end

/- IrisGeoDirectBill -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Dual
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {Z₀ C : Ideal R} {F : R} {d : ℕ} {P : Phase} {z : Entry} {Γ : Finset K}
theorem Trial.proper (q : Trial P z Z₀ F d Γ) (h : 1 ≤ planeY F ∨ 2 ≤ planeX F) :
    ProperBill P z := by
  have hm := depth_width q.parent.size q.law
  have hn := depth_height q.law
  have hg := (graph_fee q.parent.size).trans q.size
  have hi := graph_index q.parent.size
  by_cases hy : 1 ≤ planeY F
  · have hv : 1 ≤ depthN Z₀ := le_trans (by exact_mod_cast hy) hn
    obtain ⟨M,hM⟩ := depth_nat q.parent.size
    obtain ⟨N,hN⟩ := depth_nat' q.law
    exact q.bill (.high hv M N hM hN) (Link.high_pos Dual.slope _).le
      (high_direct hi hm hn (depth_order q.parent.size) hv hg.le)
  have hx := h.resolve_left hy
  have hy' : planeY F = 0 := by omega
  have he : depthN Z₀ = 0 := by rw [depth_value q.law,hy',Nat.cast_zero,mul_zero]
  have hv : 2 ≤ depthM Z₀ := le_trans (by exact_mod_cast hx) hm
  rw [he] at hg hn
  exact q.bill (.scalar he hv) (Link.high_pos Dual.slope _).le (scalar_direct hi hm hn hv hg.le)
theorem Trial.low (q : Trial P z Z₀ F d Γ) (hx : planeX F ≤ 6) (hy : planeY F ≤ 1) :
    LowBill P z := by
  have hD : 10 ≤ lowDegree z.G := le_max_left _ _
  have hp : 0 ≤ lowDegree z.G := le_trans (by norm_num) hD
  exact q.bill (.low hx hy) (div_nonneg (by positivity) Dual.slope.ap.le)
    (low_direct (graph_index q.parent.size) (by exact_mod_cast hx) (by exact_mod_cast hy) hD)
def PairFull (C : Ideal R) :=
  C.comap (MvPolynomial.rename pairVar :
    MvPolynomial (Fin 2) Ω →ₐ[Ω] R) = ⊥
def Adequate (Z₀ C : Ideal R) (F : R) :=
  0 < planeY F → ∃ Q N D, Probe Z₀ F Q N D ∧ Q ∉ C
theorem law_choice (q : PlaneLaw Z₀ F d) (hp : Parent Z₀ false) (hL : Z₀ ≤ C)
    (hb : SpanBudget C (depthM Z₀) (depthN Z₀)) (hg : degreeG Z₀ ≤ 3400)
    (ha : planeA F < p7000) (hi : PairFull C) (he : Adequate Z₀ C F) :
    ∃ H Q, LawBudget C H Q (depthM Z₀) (depthN Z₀) ∧ planeX H ≤ planeX F ∧
      planeY H ≤ planeY F ∧ (planeA H:ℚ) ≤ planeHeight F := by
  obtain ⟨H,b⟩ := branch hb.prime hb.size hi
  have hgraph : (MvPolynomial.X 3 : R)^p7000 - MvPolynomial.X 4 ∈ C := hb.graph
  obtain ⟨h₁,h₂⟩ := b.widths hgraph q hL ha
  have h₃ := b.seed_bound hgraph q hL ha
  have hm := (depth_global q hp.size hg).trans (show (3400:ℚ)/θ ≤ 20000 by norm_num [θ])
  have hx := (Nat.cast_le (α:=ℚ) |>.mpr h₁).trans (depth_width hp.size q)
  have hy := (Nat.cast_le (α:=ℚ) |>.mpr h₂).trans (depth_height q)
  have hx' : planeX H < p7000 := by
    exact_mod_cast (hx.trans hm).trans_lt (show (20000:ℚ) < p7000 by norm_num [p7000])
  obtain ⟨Q,hQ⟩ := b.choice hb.prime hb.seed hgraph q hL hx' ha he
  refine ⟨H,Q,⟨hb,b,hQ,hx,hy,hm⟩,h₁,h₂,?_⟩
  unfold planeHeight
  exact_mod_cast h₃
end Iris71.Geo.Flow
end
end

/- IrisGeoDirectPencil -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height MvPolynomial
variable {C : Ideal R} {F : R} {i j : Fin 5}
local notation "v" => MvPolynomial.X
local notation "axis" => fun i : Fin 5 => varied Ω (v i : R)
theorem pencil_pos (hp : C.IsPrime) (hd : dim C = 2)
    (e : (Fin 3 ⊕ Fin 2) ≃ Fin 5) (hi : independent e C) :
    1 ≤ mixed C [varied Ω (seedPoly e Ω 0),varied Ω (seedPoly e Ω 1)] := by
  let : Infinite (Generic 2) := Infinite.of_injective _ (algebraMap Ω (Generic 2)).injective
  rw [← mixed_perm (directions_proper (K:=Ω) (seedPoly e Ω))
    (by rw [directions_length,Fintype.card_fin,hd]) (directions_pair (K:=Ω) (seedPoly e Ω))]
  have he := generic_mixed e (l:=[]) hp hi (by simp [ProperList]) (by simp [hd])
  rw [List.append_nil,List.map_nil] at he
  rw [he]
  exact zero_positive (generic_prime e hp hi).1 (generic_zero e hp hi (by simpa using hd))
theorem pair_positive (hp : C.IsPrime) (hd : dim C = 2) (h : PairFull C) :
    1 ≤ mixed C [varied Ω (v 0 : R),varied Ω (v 1 : R)] := by
  let e := slots.trans ((Equiv.swap 3 0).trans (Equiv.swap 4 1))
  have he : independent e C := by
    rw [independent,seed_eq]
    have hf : (fun j => e (.inr j)) = pairVar := by funext j;fin_cases j <;> rfl
    rw [hf];exact h
  exact pencil_pos hp hd e he
theorem seed_pencil (hp : C.IsPrime) (hd : dim C = 2) (hi : i ≤ 1)
    (h : C.comap (rename ![i,3] : MvPolynomial (Fin 2) Ω →ₐ[Ω] R) = ⊥) :
    1 ≤ mixed C [varied Ω (v i : R),S] := by
  rw [S_varied]
  have : i = 0 ∨ i = 1 := by omega
  rcases this with rfl|rfl
  · let e := slots.trans ((Equiv.swap 3 0).trans (Equiv.swap 4 3))
    have he : independent e C := by
      rw [independent,seed_eq]
      have hf : (fun j => e (.inr j)) = ![0,3] := by funext j;fin_cases j <;> rfl
      rw [hf];exact h
    exact pencil_pos hp hd e he
  let e := slots.trans ((Equiv.swap 3 1).trans (Equiv.swap 4 3))
  have he : independent e C := by
    rw [independent,seed_eq]
    have hf : (fun j => e (.inr j)) = ![1,3] := by funext j;fin_cases j <;> rfl
    rw [hf];exact h
  exact pencil_pos hp hd e he
end Iris71.Geo.Flow
end
end

/- IrisGeoDirectPower -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height MvPolynomial
variable {C : Ideal R} {i j : Fin 5} {n : ℕ}
local notation "v" => MvPolynomial.X
local notation "Quad" => MvPolynomial (Fin 4) (Generic 1)
theorem pencil_power_aux (hp : C.IsPrime) (hd : dim C = 2) (hu : Nonconstant C i)
    (he : v 3^n-v 4 ∈ C) (hn : 0 < n) (e : (Fin 4 ⊕ Fin 1) ≃ Fin 5)
    (hi : e (.inr 0) = i) (j k : Fin 4) (hj : e (.inl j) = 3) (hk : e (.inl k) = 4) :
    (n:ℚ)*mixed C [varied Ω (v i : R),S] ≤ mixed C [varied Ω (v i : R),T] := by
  let : Infinite (Generic 1) := Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
  let J := C.map (generic e Ω)
  have h₀ : seedPoly e Ω 0 = v i := congrArg v hi
  have h₁ : independent e C := single_independent e hp (by rw [h₀];exact hu)
  have h₂ := generic_dimension e hp h₁
  rw [hd,Fintype.card_fin] at h₂
  have h₃ : dim J ≤ 1 := by unfold J;omega
  letI : J.IsPrime := (generic_prime e hp h₁).1
  let f := geomPoint J
  have hf (x : Quad) : x ∈ J ↔ f x = 0 := by
    rw [← RingHom.mem_ker]
    exact Iff.of_eq (congrArg (fun I => x ∈ I) (ker_geomPoint J).symm)
  have h₄ : v j^n-v k ∈ J := by
    have hh := Ideal.mem_map_of_mem (generic e Ω) he
    rw [map_sub,map_pow,← hj,← hk,generic_left,generic_left] at hh
    exact hh
  rw [hf,map_sub,map_pow,sub_eq_zero] at h₄
  have hh (a : Fin 4) :
      mixed C [varied Ω (v i : R),varied Ω (v (e (.inl a)) : R)] =
        mixed J [varied (Generic 1) (v a : Quad)] := by
    have hm := generic_mixed e hp h₁ (proper1 (varied_good (K:=Ω) (v (e (.inl a)) : R)))
      (by simp [hd])
    rw [directions_single,h₀,List.cons_append,List.nil_append,List.map_cons,List.map_nil] at hm
    refine hm.trans ?_
    rw [varied,change_span,Set.image_insert_eq,Set.image_singleton,map_one,generic_left]
    rfl
  rw [S_varied,T_varied,← hj,← hk,hh,hh]
  exact power_degree h₃ hf hn h₄
theorem pencil_power (hp : C.IsPrime) (hd : dim C = 2) (hu : Nonconstant C i)
    (he : v 3^n-v 4 ∈ C) (hn : 0 < n) (hi : i ≤ 1) :
    (n:ℚ)*mixed C [varied Ω (v i : R),S] ≤ mixed C [varied Ω (v i : R),T] := by
  have : i = 0 ∨ i = 1 := by omega
  rcases this with rfl|rfl
  · exact pencil_power_aux hp hd hu he hn (slotsT.trans (Equiv.swap 4 0)) rfl 3 0 rfl rfl
  exact pencil_power_aux hp hd hu he hn (slotsT.trans (Equiv.swap 4 1)) rfl 3 1 rfl rfl
end Iris71.Geo.Flow
end
end

/- IrisGeoDirectPencilPlane -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height MvPolynomial
variable {C : Ideal R} {F : R} {i j : Fin 5} {n : ℕ}
local notation "v" => MvPolynomial.X
local notation "lens" => (rename ![i,3] : MvPolynomial (Fin 2) Ω →ₐ[Ω] R)
theorem jet_pencil (hi : i ≤ 1) : varied Ω (v i : R) ≤ frame 1 1 := by
  apply Submodule.span_le.mpr
  rintro _ (rfl|hh)
  · exact (frame_good ..).1
  rw [Set.mem_singleton_iff] at hh
  rw [hh]
  have : i = 0 ∨ i = 1 := by omega
  rcases this with rfl|rfl
  · simpa only [pow_one,pow_zero,mul_one] using!
      (frame_mem (d:=1) (w:=1) (a:=1) (b:=0) (c:=0) (by decide) (by decide))
  simpa only [pow_one,pow_zero,mul_one,one_mul] using!
      (frame_mem (d:=1) (w:=1) (a:=0) (b:=1) (c:=0) (by decide) (by decide))
theorem PairFull.width (h : PairFull C) (hp : C.IsPrime) (hd : dim C = 2) :
    1 ≤ mixed C [frame 1 1,frame 1 1] := by
  let V := varied Ω (v 1 : R)
  have hv : Good V := varied_good _
  have ht := mixed_mono (proper1 hv) hd.le axisU_good (frame_good ..) (jet_pencil (by decide : (0:Fin 5) ≤ 1))
  apply (pair_positive hp hd h).trans
  apply ht.trans
  rw [swap2 hd.le (frame_good ..) hv]
  exact mixed_mono (proper1 (frame_good ..)) hd.le hv (frame_good ..) (jet_pencil (by decide : (1:Fin 5) ≤ 1))
theorem Branch.independent (b : Branch C F) (hi : i ≤ 1) (hj : j ≤ 1) (hne : i ≠ j)
    (h : 0 < degreeOf j F) :
    C.comap (rename ![i,3] : MvPolynomial (Fin 2) Ω →ₐ[Ω] R) = ⊥ := by
  have hinj : Function.Injective (![i,3] : Fin 2 → Fin 5) := by
    intro a b he
    fin_cases a <;> fin_cases b <;> simp at he ⊢ <;> omega
  apply bot_unique
  intro g hg
  rw [Ideal.mem_bot]
  by_contra hn
  have hz (k : Fin 5) (h₀ : k ≠ i) (h₁ : k ≠ 3) : degreeOf k (lens g) = 0 := by
    by_contra h₂
    obtain ⟨l,_,he⟩ := mem_vars_rename _ _ (mem_vars_iff_degreeOf_ne_zero.mpr h₂)
    fin_cases l <;> simp at he <;> exact (by first | exact h₀ he.symm | exact h₁ he.symm)
  have hh := (b.test (lens g) (hz 2 (by omega) (by decide)) (hz 4 (by omega) (by decide))).mp hg
  have hu := var_dvd j hh ((map_ne_zero_iff _ (rename_injective _ hinj)).mpr hn)
  rw [hz j hne.symm (by omega)] at hu
  exact (not_le_of_gt h) hu
theorem Branch.lower (b : Branch C F) (hp : C.IsPrime) (hd : dim C = 2)
    (hs : Nonconstant C 3) (he : v 3^n-v 4 ∈ C) (hn : 0 < n) :
    (n:ℚ) ≤ mixed C [frame 1 1,T] := by
  have hh (i j : Fin 5) (hi : i ≤ 1) (hj : j ≤ 1) (hne : i ≠ j)
      (h : 0 < degreeOf j F) : (n:ℚ) ≤ mixed C [frame 1 1,T] := by
    have h₀ := b.independent hi hj hne h
    have h₁ : Nonconstant C i := by
      intro a ha
      have hu : (v 0-MvPolynomial.C a : MvPolynomial (Fin 2) Ω) ∈ C.comap
          (rename ![i,3] : MvPolynomial (Fin 2) Ω →ₐ[Ω] R) := by
        rw [Ideal.mem_comap,map_sub,rename_X,rename_C];exact ha
      rw [h₀,Ideal.mem_bot] at hu
      have hv := congrArg (aeval (R:=Ω) (![a+1,0] : Fin 2 → Ω)) hu
      simp at hv
    exact (le_mul_of_one_le_right (Nat.cast_nonneg _) (seed_pencil hp hd hi h₀)).trans
      ((pencil_power hp hd h₁ he hn hi).trans (mixed_mono (proper1 T_good) hd.le
        (varied_good _) (frame_good ..) (jet_pencil hi)))
  by_cases hv : planeY F = 0
  · exact hh 1 0 (by decide) (by decide) (by decide) (b.value_pos hp hs hv)
  exact hh 0 1 (by decide) (by decide) (by decide) (Nat.pos_of_ne_zero hv)
end Iris71.Geo.Flow
end
end
end
