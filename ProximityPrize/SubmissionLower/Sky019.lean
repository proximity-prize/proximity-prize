-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Sky018

set_option autoImplicit false
set_option Elab.async true
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisPlane -/
section
set_option maxHeartbeats 1250000
noncomputable section
open Polynomial Finset Module
open scoped Polynomial.Bivariate
namespace Iris71.Plane
variable {k E : Type*} [Field k] [Field E] [Algebra k E]
variable {α β : E} {F : k[X][Y]} {d w : ℕ}
theorem total_Y : total (Polynomial.X : k[X][Y]) = 1 := by
  have hx : (C (Polynomial.X : k[X])) ≠ 0 := by simp
  change (eval₂ (mapRingHom C) (C (Polynomial.X : k[X]) * Polynomial.X) (Polynomial.X : k[X][Y])).natDegree = 1
  rw [eval₂_X,natDegree_mul hx X_ne_zero,natDegree_C,natDegree_X]
theorem total_one : total (1 : k[X][Y]) = 0 := by simp [total]
theorem scalar_data (hp : Prime F) (hc : F.coeff 0 = 0)
    (hF : aevalAeval α β F = 0) :
    F.natDegree = 1 ∧ total F = 1 ∧ β = 0 := by
  obtain ⟨G,hg⟩ := Polynomial.X_dvd_iff.mpr hc
  have hu := (hp.irreducible.isUnit_or_isUnit hg).resolve_left
    (fun h => by simpa using natDegree_eq_zero_of_isUnit h)
  have hu' := hu.map (aevalAeval (R := k) α β)
  rw [hg,map_mul,aevalAeval_Y] at hF
  rw [hg, natDegree_mul X_ne_zero hu.ne_zero,natDegree_X,natDegree_eq_zero_of_isUnit hu,
    total_mul X_ne_zero hu.ne_zero,total_Y]
  have ht : total G = 0 := natDegree_eq_zero_of_isUnit (hu.map stretch)
  exact ⟨rfl,by rw [ht], (mul_eq_zero.mp hF).resolve_right hu'.ne_zero⟩
variable [FiniteDimensional k E]
theorem scalar_span (hgen : Algebra.adjoin k ({α} : Set E) = ⊤)
    (hn : finrank k E ≤ d+1) (β : E) (w : ℕ) :
    support k α β d w = ⊤ := by
  let F₁ : k[X][Y] := Polynomial.X-1
  have hp : Prime F₁ := by simpa [F₁] using prime_X_sub_C (1 : k[X])
  have hy : F₁.natDegree = 1 := by simpa [F₁] using natDegree_X_sub_C (1 : k[X])
  have ht : total F₁ = 1 :=
    le_antisymm ((total_sub_le _ _).trans (by rw [total_Y,total_one]; decide))
      (hy.symm.le.trans (vertical_le_total F₁))
  have hgen₁ : Algebra.adjoin k ({α,1} : Set E) = ⊤ := by
    apply top_unique
    rw [← hgen]
    exact Algebra.adjoin_mono (by simp)
  have htop : support k α (1 : E) d 0 = ⊤ := by
    apply span_of_constant_ne (F := F₁) hp
    · simp [F₁]
    · simp [F₁]
    · omega
    · omega
    · omega
    · exact hgen₁
    · rw [ht,hy]
      omega
  apply top_unique
  rw [← htop]
  apply Submodule.span_le.mpr
  rintro v ⟨i,j,hij,hj,rfl⟩
  have hv : α^i*(1 : E)^j = α^i*β^0 := by simp
  exact Submodule.subset_span ⟨i,0,by omega,Nat.zero_le _,hv⟩
theorem interpolation (hp : Prime F) (hF : aevalAeval α β F = 0)
    (hy : 0 < F.natDegree) (hw : F.natDegree ≤ w+1)
    (hd : total F+w ≤ d+F.natDegree+1)
    (hgen : Algebra.adjoin k ({α,β} : Set E) = ⊤)
    (hn : finrank k E + 2*total F*F.natDegree <
      d*F.natDegree + w*(total F-F.natDegree) + F.natDegree^2 + 2*total F + F.natDegree) :
    support k α β d w = ⊤ := by
  by_cases hc : F.coeff 0 = 0
  · obtain ⟨h₁,h₂,rfl⟩ := scalar_data hp hc hF
    rw [h₁,h₂] at hn
    apply scalar_span _ (by omega)
    apply top_unique
    rw [← hgen]
    apply Algebra.adjoin_le
    intro x hx
    rcases hx with rfl|hx
    · exact Algebra.subset_adjoin (Set.mem_singleton _)
    · rw [Set.mem_singleton_iff] at hx
      rw [hx]
      exact zero_mem _
  · exact span_of_constant_ne hp hc hF hy hw hd hgen hn
end Iris71.Plane
end
end

/- IrisRectDegree -/
section
noncomputable section
open Polynomial Finset Module
open scoped Polynomial.Bivariate
namespace Iris71.Rect
open Plane
variable {k : Type*} [Field k] {F G : k[X][Y]} {d w x y : ℕ}
def horizontal (F : k[X][Y]) := (Bivariate.swap F).natDegree
theorem swap_coeff (F : k[X][Y]) (i j : ℕ) :
    ((Bivariate.swap F).coeff i).coeff j = (F.coeff j).coeff i := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add,coeff_add,hp,hq]
  | monomial n p =>
    rw [Bivariate.swap_monomial,coeff_mul_C,coeff_map,coeff_C_mul,coeff_X_pow]
    by_cases h : j = n
    · rw [h,ite_eq_left rfl,mul_one,coeff_monomial_same]
    · rw [ite_eq_right h,mul_zero,coeff_monomial_of_ne _ h,coeff_zero]
theorem horizontal_iff : horizontal F ≤ x ↔ ∀ i j, x < i → (F.coeff j).coeff i = 0 := by
  constructor
  · intro h i j hi
    rw [← swap_coeff,coeff_eq_zero_of_natDegree_lt (h.trans_lt hi),coeff_zero]
  · intro h
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    ext j
    rw [swap_coeff,coeff_zero]
    exact h _ _ hi
theorem horizontal_coeff (F : k[X][Y]) (j : ℕ) :
    (F.coeff j).natDegree ≤ horizontal F :=
  natDegree_le_iff_coeff_eq_zero.mpr fun i hi => horizontal_iff.mp le_rfl i j hi
theorem horizontal_mul (hF : F ≠ 0) (hG : G ≠ 0) :
    horizontal (F*G) = horizontal F + horizontal G := by
  unfold horizontal
  rw [map_mul,natDegree_mul (by simpa using hF) (by simpa using hG)]
theorem horizontal_mul_le (F G : k[X][Y]) :
    horizontal (F*G) ≤ horizontal F + horizontal G := by
  unfold horizontal
  rw [map_mul]
  exact natDegree_mul_le
theorem horizontal_sub_le (F G : k[X][Y]) :
    horizontal (F-G) ≤ max (horizontal F) (horizontal G) := by
  unfold horizontal
  rw [map_sub]
  exact natDegree_sub_le _ _
theorem horizontal_low (w : ℕ) (F : k[X][Y]) : horizontal (low w F) ≤ horizontal F := by
  apply horizontal_iff.mpr
  intro i j hi
  rw [low_coeff]
  split
  · exact horizontal_iff.mp le_rfl i j hi
  · exact coeff_zero _
theorem horizontal_comm (w : ℕ) (S F G : k[X][Y]) :
    horizontal (comm w S F G) ≤ horizontal G + horizontal F + horizontal S := by
  rw [comm_apply]
  apply (horizontal_sub_le _ _).trans
  apply max_le
  · exact (horizontal_mul_le _ _).trans ((Nat.add_le_add_left
      ((horizontal_low w (F*S)).trans (horizontal_mul_le F S)) _).trans (by omega))
  · exact (horizontal_mul_le _ _).trans ((Nat.add_le_add_left
      ((horizontal_low w (G*S)).trans (horizontal_mul_le G S)) _).trans (by omega))
def Grid (F : k[X][Y]) (d w : ℕ) : Prop := horizontal F ≤ d ∧ F.natDegree ≤ w
theorem Grid.of_coeff (h : ∀ i j, d < i ∨ w < j → (F.coeff j).coeff i = 0) :
    Grid F d w := by
  refine ⟨horizontal_iff.mpr (fun i j hij => h i j (.inl hij)),?_⟩
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  ext i
  exact (h i j (.inr hj)).trans (Polynomial.coeff_zero _).symm
end Iris71.Rect
end
end

/- IrisRectBasis -/
section
noncomputable section
open Polynomial Finset
open scoped Polynomial.Bivariate
namespace Iris71.Rect
open Plane
def shape (d w : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (range (w+1)).sigma fun _ => range (d+1)
variable {k : Type*} [Field k] {d w i j : ℕ}
theorem mem_shape : (⟨j,i⟩ : Σ _ : ℕ, ℕ) ∈ shape d w ↔ i ≤ d ∧ j ≤ w := by
  simp only [shape,mem_sigma,mem_range]
  omega
theorem shape_card : (shape d w).card = (w+1)*(d+1) := by
  simp [shape,card_sigma]
def build (d w : ℕ) : (↥(shape d w) → k) →ₗ[k] k[X][Y] where
  toFun c := ∑ p : ↥(shape d w), monomial p.val.1 (monomial p.val.2 (c p))
  map_add' c e := by simp [sum_add_distrib]
  map_smul' a c := by
    simp only [Pi.smul_apply,RingHom.id_apply,Finset.smul_sum]
    refine sum_congr rfl fun p _ => ?_
    ext i j
    simp only [AddMonoidAlgebra.coeff_smul_apply,coeff_monomial,Finsupp.single_apply]
    split_ifs <;> simp [Finsupp.single_apply, mul_ite]
theorem build_coeff (c : ↥(shape d w) → k) (h : (⟨j,i⟩ : Σ _ : ℕ, ℕ) ∈ shape d w) :
    ((build d w c).coeff j).coeff i = c ⟨⟨j,i⟩,h⟩ := by
  change ((∑ p : ↥(shape d w), monomial p.val.1 (monomial p.val.2 (c p)) :
    k[X][Y]).coeff j).coeff i = _
  simp only [finsetSum_coeff]
  rw [sum_eq_single_of_mem (⟨⟨j,i⟩,h⟩ : ↥(shape d w)) (mem_univ _)]
  · rw [coeff_monomial_same,coeff_monomial_same]
  · rintro ⟨⟨l,u⟩,hp⟩ _ hn
    by_cases hl : j = l
    · subst l
      have hi : i ≠ u := by
        rintro rfl
        exact hn rfl
      rw [coeff_monomial_same,coeff_monomial_of_ne _ hi]
    · rw [coeff_monomial_of_ne _ hl, coeff_zero]
theorem build_grid (c : ↥(shape d w) → k) : Grid (build d w c) d w := by
  apply Grid.of_coeff
  intro i j hij
  change ((∑ p : ↥(shape d w), monomial p.val.1 (monomial p.val.2 (c p)) :
    k[X][Y]).coeff j).coeff i = 0
  simp only [finsetSum_coeff]
  apply sum_eq_zero
  rintro ⟨⟨l,u⟩,hp⟩ _
  have := mem_shape.mp hp
  by_cases hl : j = l
  · subst l
    rw [coeff_monomial_same,coeff_monomial_of_ne _ (show i ≠ u by omega)]
  · rw [coeff_monomial_of_ne _ hl, coeff_zero]
theorem build_zero {c : ↥(shape d w) → k} (h : build d w c = 0) : c = 0 := by
  funext p
  rcases p with ⟨⟨j,i⟩,hp⟩
  rw [← build_coeff c hp,h]
  simp
def sample (d w u v : ℕ) : k[X][Y] →ₗ[k] (↥(shape d w) → k) where
  toFun P p := (P.coeff (v+p.val.1)).coeff (u+p.val.2)
  map_add' P Q := by funext p; simp
  map_smul' a P := by funext p; simp
theorem sample_zero {u v : ℕ} {F : k[X][Y]} (hz : sample d w u v F = 0)
    (hd : i ≤ d) (hw : j ≤ w) : (F.coeff (v+j)).coeff (u+i) = 0 :=
  congrFun hz ⟨⟨j,i⟩,mem_shape.mpr ⟨hd,hw⟩⟩
end Iris71.Rect
end
end

/- IrisRectShift -/
section
noncomputable section
open Polynomial Finset Module
open scoped Polynomial.Bivariate
namespace Iris71.Rect
open Plane
variable {k E : Type*} [Field k] [Field E] [Algebra k E]
variable {α β : E} {f : E →ₗ[k] k} {d w j : ℕ} {G F : k[X][Y]}
def Vanish (α β : E) (f : E →ₗ[k] k) (d w : ℕ) : Prop :=
  ∀ i j : ℕ, i ≤ d → j ≤ w → f (α^i*β^j) = 0
theorem seq_bound (h : Vanish α β f d w) (hs : seq α β f w ≠ 0) :
    horizontal (seq α β f w) + d + 2 ≤ (minpoly k α).natDegree := by
  have vanish : ∀ i j, (minpoly k α).natDegree < i+d+2 →
      ((seq α β f w).coeff j).coeff i = 0 := by
    intro i j hij
    rw [seq_coeff]
    split
    · rename_i hj
      rw [phi_apply]
      apply sum_eq_zero
      intro l hl
      rcases lt_or_ge (minpoly k α).natDegree (i+l+1) with hlt|hle
      · rw [coeff_eq_zero_of_natDegree_lt hlt,zero_mul]
      · rw [h l (w-j) (by omega) (by omega),mul_zero]
    · exact coeff_zero _
  have hsize : d+2 ≤ (minpoly k α).natDegree := by
    by_contra! hbad
    apply hs
    ext i j
    rw [vanish _ _ (by omega)]
    simp
  have htotal : horizontal (seq α β f w) ≤ (minpoly k α).natDegree-(d+2) :=
    horizontal_iff.mpr fun i j hij => vanish _ _ (by omega)
  omega
theorem low_seq_short (hf : Vanish α β f d w) (hF : aevalAeval α β F = 0)
    (hy : F.natDegree ≤ j) (hj : j ≤ w) (hd : horizontal F ≤ d+1) :
    (low w (F * seq α β f w)).coeff j = 0 := by
  rw [low_seq_coeff _ hj]
  have h : ∀ i ∈ range (j+1), F.coeff i * phi α f (β^(w-j+i)) =
      phi α f (aeval α (F.coeff i) * β^i * β^(w-j)) := by
    intro i hi
    have := mem_range.mp hi
    rw [mul_assoc,← pow_add,add_comm i]
    apply phi_shift_poly
    intro m hm
    have ht := horizontal_coeff F i
    exact hf m _ (by omega) (by omega)
  simp_rw [sum_congr rfl h]
  rw [← map_sum,← sum_mul,← Plane.eval_sum (Nat.lt_succ_of_le hy),hF,zero_mul,map_zero]
theorem low_seq_degree (hf : Vanish α β f d w) (hF : aevalAeval α β F = 0)
    (hy : 0 < F.natDegree) (hd : horizontal F ≤ d+1) :
    (low w (F * seq α β f w)).natDegree < F.natDegree := by
  suffices (low w (F * seq α β f w)).natDegree ≤ F.natDegree-1 by omega
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rcases le_or_gt j w with hjw|hjw
  · exact low_seq_short hf hF (by omega) hjw hd
  · rw [low_coeff,ite_eq_right hjw.not_ge]
end Iris71.Rect
end
end

/- IrisRectRead -/
section
noncomputable section
open Polynomial Finset
open scoped Polynomial.Bivariate
namespace Iris71.Rect
open Plane
variable {k : Type*} [Field k] {F G Q : k[X][Y]} {A : k[X]} {w d x y : ℕ}
theorem sample_divisible (hlow : ∀ j ≤ w, Q.coeff j = 0)
    (hhigh : Q.natDegree ≤ w+y) (hdiv : ∀ j, A ∣ Q.coeff j)
    (ht : horizontal Q ≤ d+A.natDegree)
    (hz : sample d (y-1) A.natDegree (w+1) Q = 0) : Q = 0 := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro j
  rw [coeff_zero]
  by_contra hn
  have hj : w < j := lt_of_not_ge fun h => hn (hlow j h)
  have hj' : j ≤ Q.natDegree :=
    le_of_not_gt fun h => hn (coeff_eq_zero_of_natDegree_lt h)
  have hi := natDegree_le_of_dvd (hdiv j) hn
  have hsum := (horizontal_coeff Q j).trans ht
  have hzero := sample_zero (i := (Q.coeff j).natDegree-A.natDegree)
    (j := j-(w+1)) hz (by omega) (by omega)
  rw [Nat.add_sub_of_le (show w+1 ≤ j by omega),Nat.add_sub_of_le hi,coeff_natDegree] at hzero
  exact leadingCoeff_ne_zero.mpr hn hzero
theorem sample_multiple (hF : F ≠ 0) (hdiv : F ∣ G)
    (hB : Grid G d w)
    (hz : sample (d-horizontal F) (w-F.natDegree) F.leadingCoeff.natDegree F.natDegree G = 0) :
    G = 0 := by
  obtain ⟨H,rfl⟩ := hdiv
  by_cases hH : H = 0
  · simp [hH]
  obtain ⟨hd,hw⟩ := hB
  rw [horizontal_mul hF hH] at hd
  rw [natDegree_mul hF hH] at hw
  have ht := horizontal_coeff H H.natDegree
  rw [coeff_natDegree] at ht
  have hzero := sample_zero (i := H.leadingCoeff.natDegree) (j := H.natDegree)
    hz (by omega) (by omega)
  rw [coeff_mul_degree_add_degree,coeff_mul_degree_add_degree] at hzero
  exact False.elim (mul_ne_zero
    (leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hF))
    (leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hH)) hzero)
theorem shape_difference {n : ℕ} (hy : 0 < y) (hw : y ≤ w+1)
    (h : (shape (d+x+2) (w+1)).card ≤ n +
      ((shape (d+2) (w+1-y)).card + (shape (2*x) (y-1)).card)) :
    (d+2)*y + (w+2)*x ≤ n + 2*x*y := by
  simp only [shape_card] at h
  have h₁ := congrArg (· * (d+2+1)) (Nat.sub_add_cancel hw)
  rw [Nat.sub_add_cancel (show 1 ≤ y by omega)] at h
  linarith only [h,h₁]
end Iris71.Rect
end
end

/- IrisRectRank -/
section
noncomputable section
open Polynomial Finset Module
open scoped Polynomial.Bivariate
namespace Iris71.Rect
open Plane
variable {k E : Type*} [Field k] [Field E] [Algebra k E]
variable {α β : E} {f : E →ₗ[k] k} {F : k[X][Y]} {d w : ℕ}
def reading (α β : E) (f : E →ₗ[k] k) (F : k[X][Y]) (d w : ℕ) :=
  let x := horizontal F
  let y := F.natDegree
  let U := sample (d+2) (w+1-y) F.leadingCoeff.natDegree y (k := k)
  let V := sample (2*x) (y-1) (minpoly k α).natDegree (w+1) (k := k)
  ((aevalAeval α β).toLinearMap.prod (U.prod (V.comp (comm w (seq α β f w) F)))).comp
    (build (d+x+2) (w+1))
theorem reading_injective (hp : Prime F) (h₀ : F.coeff 0 ≠ 0)
    (hF : aevalAeval α β F = 0)
    (hy : 0 < F.natDegree) (hw : F.natDegree ≤ w+1)
    (hd : horizontal F ≤ d+1)
    (hf : Vanish α β f d w) (hs : seq α β f w ≠ 0) :
    Function.Injective (reading α β f F d w) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro c hc
  let x := horizontal F
  let y := F.natDegree
  let m := d+x+2
  let G := build m (w+1) c
  let Q := comm w (seq α β f w) F G
  have hval : aevalAeval α β G = 0 := congrArg Prod.fst hc
  have hlead : sample (d+2) (w+1-y) F.leadingCoeff.natDegree y G = 0 :=
    congrArg (fun v => v.2.1) hc
  have hslice : sample (2*x) (y-1) (minpoly k α).natDegree (w+1) Q = 0 :=
    congrArg (fun v => v.2.2) hc
  have hb : Grid G m (w+1) := build_grid c
  have hl := low_seq_degree hf hF hy hd
  have hv : Q.natDegree ≤ w+y := comm_vertical rfl hb.2 hl
  have hq : horizontal Q ≤ 2*x + (minpoly k α).natDegree := by
    have hq₀ : horizontal Q ≤ horizontal G + x + horizontal (seq α β f w) := horizontal_comm _ _ _ _
    have h₁ := seq_bound hf hs
    have h₂ : horizontal G ≤ d+x+2 := hb.1
    omega
  have hz : Q = 0 := sample_divisible (fun _ hj => comm_low hj _ _ _) hv
    (fun j => comm_dvd hF hw hval hb.2 j f) hq hslice
  have hne := low_mul_ne h₀ hs (seq_degree α β f w)
  have hg := comm_kernel hp hne hl hz
  have he : m - horizontal F = d+2 := by unfold m x; omega
  rw [← he] at hlead
  exact build_zero (sample_multiple hp.ne_zero hg hb hlead)
theorem functional_bound [FiniteDimensional k E] (hp : Prime F) (h₀ : F.coeff 0 ≠ 0)
    (hF : aevalAeval α β F = 0)
    (hy : 0 < F.natDegree) (hw : F.natDegree ≤ w+1)
    (hd : horizontal F ≤ d+1)
    (hf : Vanish α β f d w) {i j : ℕ} (hj : j ≤ w) (hne : f (α^i*β^j) ≠ 0) :
    (d+2)*F.natDegree + (w+2)*horizontal F
      ≤ finrank k E + 2*horizontal F*F.natDegree := by
  have hα := Algebra.IsIntegral.isIntegral (R := k) α
  have hs := seq_nonzero hα hj hne
  have hi := reading_injective hp h₀ hF hy hw hd hf hs
  have h := LinearMap.finrank_le_finrank_of_injective hi
  simp only [finrank_fintype_fun_eq_card,finrank_prod,Fintype.card_coe] at h
  exact shape_difference hy hw h
end Iris71.Rect
end
end

/- IrisRectSpan -/
section
noncomputable section
open Polynomial Finset Module
open scoped Polynomial.Bivariate
namespace Iris71.Rect
open Plane
variable {k E : Type*} [Field k] [Field E] [Algebra k E] [FiniteDimensional k E]
variable {α β : E} {f : E →ₗ[k] k} {F : k[X][Y]} {d w : ℕ}
def support (k : Type*) [Field k] [Algebra k E] (α β : E) (d w : ℕ) : Submodule k E :=
  Submodule.span k {v | ∃ i j : ℕ, i ≤ d ∧ j ≤ w ∧ v = α^i*β^j}
theorem span_of_constant_ne (hp : Prime F) (h₀ : F.coeff 0 ≠ 0)
    (hF : aevalAeval α β F = 0)
    (hy : 0 < F.natDegree) (hw : F.natDegree ≤ w+1)
    (hd : horizontal F ≤ d+1)
    (hgen : Algebra.adjoin k ({α,β} : Set E) = ⊤)
    (hn : finrank k E + 2*horizontal F*F.natDegree <
      (d+2)*F.natDegree + (w+2)*horizontal F) :
    support k α β d w = ⊤ := by
  apply Submodule.dualAnnihilator_eq_bot_iff.mp
  apply (Submodule.eq_bot_iff _).mpr
  intro f hf
  have hv : Vanish α β f d w := fun i j hi hj =>
    (Submodule.mem_dualAnnihilator f).mp hf _
      (Submodule.subset_span ⟨i,j,hi,hj,rfl⟩)
  apply zero_functional hp hF hy hw hgen
  intro i j hj
  by_contra h
  exact hn.not_ge (functional_bound hp h₀ hF hy hw hd hv hj h)
theorem interpolation (hp : Prime F) (hF : aevalAeval α β F = 0)
    (hy : 0 < F.natDegree) (hw : F.natDegree ≤ w+1)
    (hd : horizontal F ≤ d+1)
    (hgen : Algebra.adjoin k ({α,β} : Set E) = ⊤)
    (hn : finrank k E + 2*horizontal F*F.natDegree <
      (d+2)*F.natDegree + (w+2)*horizontal F) :
    support k α β d w = ⊤ := by
  by_cases hc : F.coeff 0 = 0
  · obtain ⟨h₁,h₂,rfl⟩ := scalar_data hp hc hF
    have h₃ : horizontal F = 0 := by
      obtain ⟨G,hg⟩ := Polynomial.X_dvd_iff.mpr hc
      have hu := (hp.irreducible.isUnit_or_isUnit hg).resolve_left
        (fun h => by simpa using natDegree_eq_zero_of_isUnit h)
      rw [hg,horizontal_mul X_ne_zero hu.ne_zero]
      unfold horizontal
      rw [Bivariate.swap_Y,natDegree_C,natDegree_eq_zero_of_isUnit (hu.map Bivariate.swap)]
    rw [h₁,h₃] at hn
    have hgen₀ : Algebra.adjoin k ({α} : Set E) = ⊤ := by
      apply top_unique
      rw [← hgen]
      apply Algebra.adjoin_le
      intro x hx
      rcases hx with rfl|hx
      · exact Algebra.subset_adjoin (Set.mem_singleton _)
      · rw [Set.mem_singleton_iff] at hx
        rw [hx]
        exact zero_mem _
    apply top_unique
    rw [← Plane.scalar_span hgen₀ (show finrank k E ≤ d+1 by omega) (0 : E) w]
    apply Submodule.span_le.mpr
    rintro v ⟨i,j,hij,hj,rfl⟩
    exact Submodule.subset_span ⟨i,j,by omega,hj,rfl⟩
  · exact span_of_constant_ne hp hc hF hy hw hd hgen hn
end Iris71.Rect
end
end

/- IrisRectSection -/
section
noncomputable section
open Polynomial Finset Module
open scoped Polynomial.Bivariate
namespace Iris71.Rect
variable {k E : Type*} [Field k] [Field E] [Algebra k E]
variable {α β : E} {F G : k[X][Y]} {d w x y i j : ℕ}
theorem Grid.mul (h : Grid F d w) (h' : Grid G x y) :
    Grid (F*G) (d+x) (w+y) :=
  ⟨(horizontal_mul_le _ _).trans (Nat.add_le_add h.1 h'.1),
    natDegree_mul_le.trans (Nat.add_le_add h.2 h'.2)⟩
theorem Grid.add (h : Grid F d w) (h' : Grid G d w) : Grid (F+G) d w := by
  refine ⟨?_,natDegree_add_le _ _ |>.trans (max_le h.2 h'.2)⟩
  unfold horizontal
  rw [map_add]
  exact (natDegree_add_le _ _).trans (max_le h.1 h'.1)
theorem Grid.off (h : Grid F d w) (hij : ¬(i ≤ d ∧ j ≤ w)) :
    (F.coeff j).coeff i = 0 := by
  rcases le_or_gt i d with hi|hi
  · rw [coeff_eq_zero_of_natDegree_lt (h.2.trans_lt (show w < j by omega)),coeff_zero]
  · exact horizontal_iff.mp h.1 i j hi
theorem Grid.rebuild (h : Grid F d w) :
    build d w (sample d w 0 0 F) = F := by
  ext j i
  by_cases hij : i ≤ d ∧ j ≤ w
  · rw [build_coeff _ (mem_shape.mpr hij)]
    change (F.coeff (0+j)).coeff (0+i) = _
    rw [zero_add,zero_add]
  · rw [Grid.off (build_grid _) hij,h.off hij]
theorem Grid.read_zero (h : Grid F d w) (hz : sample d w 0 0 F = 0) : F = 0 := by
  rw [← h.rebuild,hz,map_zero]
def evalGrid (k : Type*) [Field k] [Algebra k E] (α β : E) (d w : ℕ) :=
  (aevalAeval α β).toLinearMap.comp (build d w (k := k))
theorem evalGrid_surj (h : support k α β d w = ⊤) :
    (evalGrid k α β d w).range = ⊤ := by
  apply top_unique
  rw [← h]
  apply Submodule.span_le.mpr
  rintro v ⟨i,j,hi,hj,rfl⟩
  let F : k[X][Y] := monomial j (monomial i 1)
  have hb : Grid F d w := by
    apply Grid.of_coeff
    intro a b hab
    unfold F
    by_cases hbj : b = j
    · subst b
      rw [coeff_monomial_same,coeff_monomial_of_ne _ (show a ≠ i by omega)]
    · rw [coeff_monomial_of_ne _ hbj,coeff_zero]
  refine ⟨sample d w 0 0 F,?_⟩
  change aevalAeval α β (build d w (sample d w 0 0 F)) = _
  rw [hb.rebuild]
  unfold F
  rw [← C_mul_X_pow_eq_monomial,← C_mul_X_pow_eq_monomial]
  simp
theorem section_of_support (h : support k α β d w = ⊤) :
    ∃ f : E →ₗ[k] k[X][Y], (∀ e, aevalAeval α β (f e) = e) ∧ ∀ e, Grid (f e) d w := by
  obtain ⟨r,hr⟩ := LinearMap.exists_rightInverse_of_surjective _ (evalGrid_surj h)
  exact ⟨(build d w).comp r,fun e => DFunLike.congr_fun hr e,fun _ => build_grid _⟩
theorem small_equation [FiniteDimensional k E] (α β : E)
    (h : finrank k E < (d+1)*(w+1)) :
    ∃ F : k[X][Y], F ≠ 0 ∧ Grid F d w ∧ aevalAeval α β F = 0 := by
  have hker : (evalGrid k α β d w).ker ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [finrank_fintype_fun_eq_card,Fintype.card_coe,shape_card,mul_comm (w+1)]
    exact h
  obtain ⟨v,hv,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  exact ⟨build d w v,fun hz => hne (build_zero hz),build_grid v,hv⟩
end Iris71.Rect
end
end

/- IrisRectBezout -/
section
noncomputable section
open Polynomial Finset Module
open scoped Polynomial.Bivariate
namespace Iris71.Rect
variable {k E : Type*} [Field k] [Field E] [Algebra k E]
variable {α β : E} {F G : k[X][Y]} {s : E →ₗ[k] k[X][Y]} {n x y : ℕ}
abbrev Coeff (k : Type*) (x y : ℕ) := ↥(shape x y) → k
def compare (s : E →ₗ[k] k[X][Y]) (F G : k[X][Y]) (n x y : ℕ) :=
  let A := Coeff k (x+n) (y+n)
  let B := build (x+n) (y+n) (k := k)
  let R := (LinearMap.snd k E (A × A))
  let P := B.comp ((LinearMap.fst k A A).comp R)
  let Q := B.comp ((LinearMap.snd k A A).comp R)
  let val := s.comp (LinearMap.fst k E (A × A))
  let C := val + (LinearMap.mulLeft k F).comp P + (LinearMap.mulLeft k G).comp Q
  ((sample (x+(x+n)) (y+(y+n)) 0 0).comp C).prod
    ((sample n n F.leadingCoeff.natDegree y).comp Q)
theorem compare_injective (hp : Prime F) (hG : Grid G (horizontal F) F.natDegree)
    (hnd : ¬F ∣ G) (hf : aevalAeval α β F = 0) (hg : aevalAeval α β G = 0)
    (h₁ : ∀ e, aevalAeval α β (s e) = e)
    (h₂ : ∀ e, Grid (s e) (horizontal F+(horizontal F+n)) (F.natDegree+(F.natDegree+n))) :
    Function.Injective (compare s F G n (horizontal F) F.natDegree) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  rintro ⟨e,p,q⟩ hv
  let x := horizontal F
  let y := F.natDegree
  let P := build (x+n) (y+n) p
  let Q := build (x+n) (y+n) q
  have hb : Grid F x y := ⟨le_rfl,le_rfl⟩
  have h₃ : Grid Q (x+n) (y+n) := build_grid q
  have h₄ := ((h₂ e).add (hb.mul (build_grid p))).add (hG.mul h₃)
  have hz : s e + F*P + G*Q = 0 := h₄.read_zero (congrArg Prod.fst hv)
  have hq : sample n n F.leadingCoeff.natDegree y Q = 0 := congrArg Prod.snd hv
  have he := congrArg (aevalAeval (R := k) α β) hz
  simp only [map_add,map_mul,h₁,hf,hg,zero_mul,add_zero,map_zero] at he
  subst e
  rw [map_zero,zero_add] at hz
  have hd : F ∣ G*Q := by
    rw [eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hz)]
    exact dvd_neg.mpr (dvd_mul_right F _)
  have hdiv := (hp.dvd_or_dvd hd).resolve_left hnd
  have hzq : Q = 0 := by
    apply sample_multiple hp.ne_zero hdiv h₃
    rw [show x+n-horizontal F = n by unfold x; omega,show y+n-F.natDegree = n by unfold y; omega]
    exact hq
  rw [hzq,mul_zero,add_zero] at hz
  have hp₀ := build_zero ((mul_eq_zero.mp hz).resolve_left hp.ne_zero)
  have hq₀ := build_zero hzq
  rw [hp₀,hq₀]
  rfl
theorem bezout [FiniteDimensional k E] (hp : Prime F)
    (hy : 0 < F.natDegree) (hG : Grid G (horizontal F) F.natDegree)
    (hnd : ¬F ∣ G) (hf : aevalAeval α β F = 0) (hg : aevalAeval α β G = 0)
    (hgen : Algebra.adjoin k ({α,β} : Set E) = ⊤) :
    finrank k E ≤ 2*horizontal F*F.natDegree := by
  let x := horizontal F
  let y := F.natDegree
  let n := finrank k E
  have h : support k α β (x+(x+n)) (y+(y+n)) = ⊤ := by
    apply interpolation hp hf hy (by unfold y; omega) (by unfold x; omega) hgen
    have h₀ : n ≤ n*y := Nat.le_mul_of_pos_right _ hy
    change n + 2*x*y < (x+(x+n)+2)*y + (y+(y+n)+2)*x
    nlinarith [show 0 < y from hy]
  obtain ⟨s,h₁,h₂⟩ := section_of_support h
  have hi := compare_injective hp hG hnd hf hg h₁ h₂
  have hd := LinearMap.finrank_le_finrank_of_injective hi
  simp only [Coeff,finrank_prod,finrank_fintype_fun_eq_card,Fintype.card_coe,shape_card] at hd
  unfold n at hd
  linarith only [hd]
end Iris71.Rect
end
end

/- IrisRectPrime -/
section
noncomputable section
open Polynomial Finset Module
open scoped Polynomial.Bivariate
namespace Iris71.Rect
variable {k E : Type*} [Field k] [Field E] [Algebra k E]
variable {α β : E} {F G : k[X][Y]} {d w : ℕ}
theorem prime_factor (h : F ≠ 0) (hf : aevalAeval α β F = 0) :
    ∃ G : k[X][Y], Prime G ∧ G ∣ F ∧ aevalAeval α β G = 0 := by
  induction F using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (h rfl).elim
  | h₂ x hx => exact ((hx.map (aevalAeval α β)).ne_zero hf).elim
  | h₃ a p ha hp ih =>
    rw [map_mul,mul_eq_zero] at hf
    rcases hf with h₁|h₂
    · exact ⟨p,hp,dvd_mul_right _ _,h₁⟩
    obtain ⟨q,hq,hdiv,he⟩ := ih ha h₂
    exact ⟨q,hq,hdiv.trans (dvd_mul_left _ _),he⟩
theorem prime_grid [FiniteDimensional k E] (α β : E)
    (h : finrank k E < (d+1)*(w+1)) :
    ∃ F : k[X][Y], Prime F ∧ Grid F d w ∧ aevalAeval α β F = 0 := by
  obtain ⟨F,hne,hb,hf⟩ := small_equation α β h
  obtain ⟨G,hp,hd,hg⟩ := prime_factor hne hf
  have hl := natDegree_le_of_dvd (map_dvd Bivariate.swap hd) (by simpa using hne)
  exact ⟨G,hp,⟨hl.trans hb.1,(natDegree_le_of_dvd hd hne).trans hb.2⟩,hg⟩
variable [FiniteDimensional k E]
theorem multiple_scalar (hp : Prime F) (hy : 0 < F.natDegree)
    (hf : aevalAeval α β F = 0) (hgen : Algebra.adjoin k ({α,β} : Set E) = ⊤)
    (hn : 2*horizontal F*F.natDegree < finrank k E)
    (hG : Grid G (horizontal F) F.natDegree) (hg : aevalAeval α β G = 0) :
    ∃ z : k, z • F = G := by
  have hd : F ∣ G := by
    by_contra hnd
    exact hn.not_ge (bezout hp hy hG hnd hf hg hgen)
  obtain ⟨Q,rfl⟩ := hd
  by_cases hq : Q = 0
  · exact ⟨0,by simp [hq]⟩
  obtain ⟨hx,hw⟩ := hG
  rw [horizontal_mul hp.ne_zero hq] at hx
  rw [natDegree_mul hp.ne_zero hq] at hw
  have h₁ := eq_C_of_natDegree_eq_zero (show Q.natDegree = 0 by omega)
  have h₂ := eq_C_of_natDegree_eq_zero
    (show (Q.coeff 0).natDegree = 0 by have := horizontal_coeff Q 0; omega)
  refine ⟨(Q.coeff 0).coeff 0,?_⟩
  have he : (Q.coeff 0).coeff 0 • (1 : k[X][Y]) = Q := by
    apply Eq.trans _ (h₁.trans (congrArg C h₂)).symm
    ext i j
    simp only [AddMonoidAlgebra.coeff_smul_apply,coeff_one,coeff_C]
    split_ifs
    · change (Q.coeff 0).coeff 0 • ((1 : k[X]).coeff j) = (C ((Q.coeff 0).coeff 0)).coeff j
      rw [coeff_one,coeff_C]
      split <;> simp
    · simp
  conv_rhs => rw [← he]
  rw [mul_smul_comm,mul_one]
theorem evalGrid_ker (hp : Prime F) (hy : 0 < F.natDegree)
    (hf : aevalAeval α β F = 0) (hgen : Algebra.adjoin k ({α,β} : Set E) = ⊤)
    (hn : 2*horizontal F*F.natDegree < finrank k E) :
    (evalGrid k α β (horizontal F) F.natDegree).ker =
      Submodule.span k {sample (horizontal F) F.natDegree 0 0 F} := by
  have hb : Grid F (horizontal F) F.natDegree := ⟨le_rfl,le_rfl⟩
  apply le_antisymm
  · intro v hv
    obtain ⟨z,hz⟩ := multiple_scalar hp hy hf hgen hn (build_grid v) hv
    apply Submodule.mem_span_singleton.mpr
    refine ⟨z,?_⟩
    apply sub_eq_zero.mp
    apply build_zero
    rw [map_sub,map_smul,hb.rebuild,hz,sub_self]
  · apply Submodule.span_le.mpr
    apply Set.singleton_subset_iff.mpr
    change aevalAeval α β (build _ _ (sample _ _ 0 0 F)) = 0
    rwa [hb.rebuild]
theorem evalGrid_rank (hp : Prime F) (hy : 0 < F.natDegree)
    (hf : aevalAeval α β F = 0) (hgen : Algebra.adjoin k ({α,β} : Set E) = ⊤)
    (hn : 2*horizontal F*F.natDegree < finrank k E) :
    finrank k (evalGrid k α β (horizontal F) F.natDegree).range =
      horizontal F*F.natDegree+horizontal F+F.natDegree := by
  have hb : Grid F (horizontal F) F.natDegree := ⟨le_rfl,le_rfl⟩
  have hz : sample (horizontal F) F.natDegree 0 0 F ≠ 0 :=
    fun h => hp.ne_zero (hb.read_zero h)
  have h := (evalGrid k α β (horizontal F) F.natDegree).finrank_range_add_finrank_ker
  rw [evalGrid_ker hp hy hf hgen hn,finrank_span_singleton hz,finrank_fintype_fun_eq_card,
    Fintype.card_coe,shape_card] at h
  linarith only [h]
end Iris71.Rect
end
end

/- IrisRectThin -/
section
namespace Iris71.Rect
structure Test (c s v : ℚ) : Prop where
  cost : 4 ≤ c
  width : 2 ≤ s
  half : 2*s ≤ c
  pos : 0 < v
  small : v < 1/2
  root : (1+2*v)^2 ≤ 4*c*v
structure Narrow (c v J n a j : ℚ) : Prop where
  horizontal : a*J ≤ n
  vertical : j*c ≤ J
  area : a*j ≤ v*n
variable {c s v J A a j n : ℚ}
theorem Test.small_root (h : Test c s v) {u : ℚ} (hu : u ≤ 1)
    (hq : 4*c*u ≤ (1+2*u)^2) : u ≤ v := by
  by_contra! hlt
  have h₀ : 0 < c-1-u-v := by linarith only [h.cost,h.small,hu]
  linarith only [h.root,hq,mul_pos (sub_pos.mpr hlt) h₀]
theorem Test.thin (h : Test c s v) (hn : 0 < n) (hJ : 0 < J)
    (ha : 0 ≤ a) (hj : 0 ≤ j) (h₁ : a*J ≤ s*n) (h₂ : j*s ≤ J)
    (hA : c*n ≤ A*J) (hcut : A*j+J*a ≤ n+2*a*j) : Narrow c v J n a j := by
  have hs : 0 < s := by linarith only [h.width]
  have hA' : 2*a ≤ A := by
    apply le_of_mul_le_mul_right _ hJ
    linarith only [h₁,hA,mul_le_mul_of_nonneg_right h.half hn.le]
  have hJ' : 2*j ≤ J := by
    linarith only [h₂,mul_le_mul_of_nonneg_right h.width hj]
  have h₃ : A*j ≤ n := by
    linarith only [hcut,mul_le_mul_of_nonneg_left hJ' ha]
  have h₄ : J*a ≤ n := by
    linarith only [hcut,mul_le_mul_of_nonneg_right hA' hj]
  have h₅ : a*j ≤ n := by
    apply le_of_mul_le_mul_right _ hs
    linarith only [h₁,mul_le_mul_of_nonneg_left h₂ ha]
  refine ⟨by linarith only [h₄],?_,?_⟩
  · apply le_of_mul_le_mul_right _ hn
    linarith only [mul_le_mul_of_nonneg_right hA hj,mul_le_mul_of_nonneg_right h₃ hJ.le]
  · apply (div_le_iff₀ hn).mp
    apply h.small_root ((div_le_one hn).mpr h₅)
    have h₆ : 0 ≤ A := by linarith only [hA',ha]
    have h₇ : 0 ≤ A*j+J*a := by positivity
    have h₈ := pow_le_pow_left₀ h₇ hcut 2
    have h₉ := mul_le_mul_of_nonneg_right hA (mul_nonneg ha hj)
    field_simp
    linarith only [h₈,h₉,sq_nonneg (A*j-J*a)]
end Iris71.Rect
end

/- IrisRectAlternative -/
section
noncomputable section
open Polynomial Finset Module
open scoped Polynomial.Bivariate
namespace Iris71.Rect
variable {c s v : ℚ} {n J : ℕ}
def breadth (c : ℚ) (n J : ℕ) := ⌊c*n/J⌋₊
theorem Test.box (h : Test c s v) (hJ : 0 < J) (n : ℕ) :
    ∃ d w : ℕ, d ≤ breadth c n J ∧ w ≤ J ∧ (d : ℚ)*J ≤ s*n ∧
      (w : ℚ)*s ≤ J ∧ n < (d+1)*(w+1) := by
  have hs : 0 < s := by linarith only [h.width]
  have hj : 0 < (J : ℚ) := by exact_mod_cast hJ
  have h₀ : s*(n : ℚ)/J ≤ c*n/J := by
    have hsc : s ≤ c := by linarith only [h.half,hs]
    gcongr
  have h₁ : 0 ≤ s*(n : ℚ)/J := by positivity
  have h₂ : (J : ℚ)/s ≤ J := by
    apply (div_le_iff₀ hs).mpr
    linarith only [mul_le_mul_of_nonneg_left h.width hj.le,hj]
  have h₃ : 0 ≤ (J : ℚ)/s := by positivity
  let d := ⌊s*(n : ℚ)/J⌋₊
  let w := ⌊(J : ℚ)/s⌋₊
  have hd : (d : ℚ) ≤ s*n/J := Nat.floor_le h₁
  have hw : (w : ℚ) ≤ J/s := Nat.floor_le h₃
  refine ⟨d,w,Nat.le_floor (hd.trans h₀),Nat.cast_le.mp (hw.trans h₂),
    (le_div_iff₀ hj).mp hd,(le_div_iff₀ hs).mp hw,?_⟩
  have h₄ : s*(n : ℚ)/J < (d : ℚ)+1 := Nat.lt_floor_add_one _
  have h₅ : (J : ℚ)/s < (w : ℚ)+1 := Nat.lt_floor_add_one _
  have hp : (n : ℚ) < ((d : ℚ)+1)*((w : ℚ)+1) := by
    calc
      _ = (s*n/J)*(J/s) := by field_simp
      _ < _ := mul_lt_mul_of_nonneg_of_pos h₄ h₅.le h₁ (by positivity)
  exact_mod_cast hp
theorem Test.cap (_h : Test c s v) (hJ : 0 < J) (n : ℕ) :
    c*n ≤ ((breadth c n J : ℚ)+2)*J := by
  have hj : 0 < (J : ℚ) := by exact_mod_cast hJ
  have h₀ : c*n/J < (breadth c n J : ℚ)+1 := Nat.lt_floor_add_one _
  linarith only [(div_lt_iff₀ hj).mp h₀,hj]
variable {k E : Type*} [Field k] [Field E] [Algebra k E] [FiniteDimensional k E]
variable {α β : E}
theorem Test.alternative (h : Test c s v) (hJ : 0 < J)
    (hgen : Algebra.adjoin k ({α,β} : Set E) = ⊤) :
    support k α β (breadth c (finrank k E) J) J = ⊤ ∨
    ∃ F : k[X][Y], Prime F ∧ aevalAeval α β F = 0 ∧
      ((F.natDegree = 0 ∧ (horizontal F : ℚ)*J ≤ s*finrank k E) ∨
        (0 < F.natDegree ∧ Narrow c v J (finrank k E) (horizontal F) F.natDegree ∧
        finrank k (evalGrid k α β (horizontal F) F.natDegree).range =
          horizontal F*F.natDegree+horizontal F+F.natDegree)) := by
  let n := finrank k E
  let A := breadth c n J
  have hn : 0 < (n : ℚ) := Nat.cast_pos.mpr finrank_pos
  have hj : 0 < (J : ℚ) := Nat.cast_pos.mpr hJ
  obtain ⟨d,w,hd,hw,hd',hw',hsize⟩ := h.box hJ n
  obtain ⟨F,hp,hgrid,hf⟩ := prime_grid α β hsize
  have ha : (horizontal F : ℚ)*J ≤ s*n :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hgrid.1) hj.le).trans hd'
  rcases Nat.eq_zero_or_pos F.natDegree with hz|hz
  · exact .inr ⟨F,hp,hf,.inl ⟨hz,ha⟩⟩
  have hv : (F.natDegree : ℚ)*s ≤ J :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hgrid.2)
      (show 0 ≤ s by linarith only [h.width])).trans hw'
  by_cases hcut : n+2*horizontal F*F.natDegree <
      (A+2)*F.natDegree+(J+2)*horizontal F
  · exact .inl (interpolation hp hf hz (by have := hgrid.2; omega)
      ((hgrid.1.trans hd).trans (Nat.le_succ _)) hgen hcut)
  have h₀ : (A+2 : ℚ)*F.natDegree+(J+2 : ℚ)*horizontal F ≤
      n+2*(horizontal F : ℚ)*F.natDegree := by exact_mod_cast le_of_not_gt hcut
  have h₁ : (A+2 : ℚ)*F.natDegree+(J : ℚ)*horizontal F ≤
      n+2*(horizontal F : ℚ)*F.natDegree := by
    linarith only [h₀,Nat.cast_nonneg (α := ℚ) (horizontal F)]
  have hh := h.thin hn hj (Nat.cast_nonneg _) (Nat.cast_nonneg _) ha hv (h.cap hJ n) h₁
  have h₂ : 2*(horizontal F : ℚ)*F.natDegree < n := by
    linarith only [hh.area,mul_lt_mul_of_pos_right h.small hn]
  exact .inr ⟨F,hp,hf,.inr ⟨hz,hh,evalGrid_rank hp hz hf hgen (by exact_mod_cast h₂)⟩⟩
end Iris71.Rect
end
end

/- IrisCensusPrice -/
section
namespace Iris71.Census
def p : ℚ := 2130706433
def scale : ℚ := 1000000000000000
def v : ℚ := 157/5000
def μ (u : ℚ) := max (23/5000/u) (1/3)
def error (u n n' H : ℚ) := 35*n'+n+600000000*(41/20000)*u*H
def bill (u n n' H : ℚ) := μ u*p*n+error u n n' H
theorem p_pos : 0 < p := by norm_num [p]
theorem scale_pos : 0 < scale := by norm_num [scale]
theorem test : Rect.Test 9 3 v := by constructor <;> norm_num [v]
structure Caps (u n n' H : ℚ) : Prop where
  time : 171/20000 ≤ u
  degree : 0 < n
  reverse : 0 ≤ n'
  height : 0 ≤ H
  cap : u*n' ≤ 49/1000*p
inductive Price (n n' H N : ℚ) : Prop where
  | value (bound : N ≤ 10281*H)
  | seed (bound : N ≤ p*3*n/1000+n')
  | rectangle (bound : N ≤ 10281/1000*(9*n*n'/1000+1000*H))
  | relation {a j δ : ℚ}
      (ha : 1 ≤ a) (hj : 1 ≤ j) (hn : Rect.Narrow 9 v 1000 n a j)
      (hd : δ*n ≤ (a*j+a+j)*(a*n'+j*H))
      (bound : N ≤ 89/10*j*(p*a+δ)+j)
variable {u n n' H N a j δ : ℚ}
theorem μ_min (u : ℚ) : 1/3 ≤ μ u := le_max_right _ _
theorem μ_pos (u : ℚ) : 0 < μ u := lt_of_lt_of_le (by norm_num) (μ_min u)
theorem Caps.pos (h : Caps u n n' H) : 0 < u := by linarith only [h.time]
theorem Caps.small (h : Caps u n n' H) : n' ≤ 980/171*p := by
  linarith only [h.cap,mul_le_mul_of_nonneg_right h.time h.reverse]
theorem Caps.loss (h : Caps u n n' H) : 10516*H ≤ 600000000*(41/20000)*u*H :=
  mul_le_mul_of_nonneg_right (by linarith only [h.time]) h.height
theorem Caps.rectangle (h : Caps u n n' H) :
    10281/1000*(9*n*n'/1000+1000*H) ≤ bill u n n' H := by
  have h₀ : 10281/1000*9*n'/1000 ≤ μ u * p := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) p_pos.le)
    rw [div_mul_eq_mul_div _ u p]
    apply (le_div_iff₀ h.pos).mpr
    linarith only [h.cap,p_pos]
  unfold bill error
  linarith only [mul_le_mul_of_nonneg_right h₀ h.degree.le,h.loss,h.reverse,h.height,h.degree]
theorem Caps.value (h : Caps u n n' H) : 10281*H ≤ bill u n n' H := by
  apply le_trans _ h.rectangle
  linarith only [mul_nonneg h.degree.le h.reverse]
theorem Caps.seed (h : Caps u n n' H) : p*3*n/1000+n' ≤ bill u n n' H := by
  have hh := mul_le_mul_of_nonneg_right (μ_min u) (mul_nonneg p_pos.le h.degree.le)
  unfold bill error
  linarith only [hh,h.loss,h.reverse,h.height,h.degree,mul_nonneg p_pos.le h.degree.le]
theorem Caps.relation_height (h : Caps u n n' H) (ha : 1 ≤ a) (hj : 1 ≤ j)
    (hn : Rect.Narrow 9 v 1000 n a j)
    (hd : δ*n ≤ (a*j+a+j)*(a*n'+j*H)) :
    j*δ ≤ (v+1/1000)*v*n*n' + v*(1000/9)*n' + 3*v*(1000/9)^2*H := by
  have hv := test.pos
  have h₀ : 0 ≤ a := by linarith only [ha]
  have h₁ : 0 ≤ j := by linarith only [hj]
  have h₂ : a*j+a ≤ (v+1/1000)*n := by linarith only [hn.area,hn.horizontal]
  have h₃ : j ≤ 1000/9 := by linarith only [hn.vertical]
  have h₄ : a*j+a+j ≤ 3*v*n := by
    linarith only [hn.area,mul_le_mul_of_nonneg_left hj h₀,mul_le_mul_of_nonneg_left ha h₁]
  have h₅ := mul_le_mul h₂ hn.area (mul_nonneg h₀ h₁)
    (mul_nonneg (by positivity) h.degree.le)
  have h₆ := mul_le_mul hn.area h₃ h₁ (mul_nonneg hv.le h.degree.le)
  have h₇ := mul_le_mul h₄ (pow_le_pow_left₀ h₁ h₃ 2) (sq_nonneg _)
    (mul_nonneg (by positivity) h.degree.le)
  apply le_of_mul_le_mul_right _ h.degree
  linarith only [mul_le_mul_of_nonneg_left hd h₁,mul_le_mul_of_nonneg_right h₅ h.reverse,
    mul_le_mul_of_nonneg_right h₆ h.reverse,mul_le_mul_of_nonneg_right h₇ h.height]
theorem Caps.relation (h : Caps u n n' H) (ha : 1 ≤ a) (hj : 1 ≤ j)
    (hn : Rect.Narrow 9 v 1000 n a j)
    (hd : δ*n ≤ (a*j+a+j)*(a*n'+j*H)) :
    89/10*j*(p*a+δ)+j ≤ bill u n n' H := by
  have h₀ := h.relation_height ha hj hn hd
  have h₁ := mul_le_mul_of_nonneg_left hn.area p_pos.le
  have h₂ := mul_le_mul_of_nonneg_left h.small h.degree.le
  have h₃ : j ≤ n := by
    have h₄ := mul_le_mul_of_nonneg_right ha (show 0 ≤ j by linarith only [hj])
    have h₅ := mul_le_mul_of_nonneg_right test.small.le h.degree.le
    linarith only [h₄,h₅,hn.area,h.degree]
  have h₄ := mul_le_mul_of_nonneg_right (μ_min u) (mul_nonneg p_pos.le h.degree.le)
  unfold v at h₀ h₁
  unfold bill error
  linarith only [h₀,h₁,h₂,h₃,h₄,h.loss,h.height,h.reverse,mul_nonneg p_pos.le h.degree.le]
theorem Price.bound (h : Caps u n n' H) (hc : Price n n' H N) :
    N ≤ bill u n n' H := by
  cases hc with
  | value he => exact he.trans h.value
  | seed he => exact he.trans h.seed
  | rectangle he => exact he.trans h.rectangle
  | relation ha hj hn hd he => exact he.trans (h.relation ha hj hn hd)
end Iris71.Census
end

/- IrisDualFrame -/
section
namespace Iris71.Dual
open Census
def θ : ℚ := 28896/88024
def A : ℚ := 3072000/88024
def B : ℚ := 264800/88024
def V : ℚ := 92151602049024/682029720077824
def E₁ : ℚ := 16834/1000
def E₂ : ℚ := 404/27
def gap : ℚ := 41/20000
def norm (E : ℚ) := 4*B*V*E
def reverseNorm (E : ℚ) := 4*A*V*E
theorem gap_pos : 0 < gap := by norm_num [gap]
theorem B_pos : 0 < B := by norm_num [B]
theorem A_pos : 0 < A := by norm_num [A]
theorem V_pos : 0 < V := by norm_num [V]
theorem θ_pos : 0 < θ := by norm_num [θ]
theorem norm_pos {E : ℚ} (h : 0 < E) : 0 < norm E :=
  mul_pos (mul_pos (mul_pos (by norm_num) B_pos) V_pos) h
structure Frame (P : Phase) (E : ℚ) : Prop where
  positive : 0 < E
  cart : val 101000000*(E+2) ≤ val P.C
  side : val P.s ≤ V*E
  base : P.base*p*norm E ≤ scale
  axis : val P.axis*norm E ≤ 1
  order : P.early ≤ P.late
  early : 3*P.early*(23/5000:ℚ)*(171/20000-gap) ≤ P.late*(171/20000:ℚ)^2
  late : 3*P.late*(23/5000:ℚ)*(261/20000-gap) ≤ P.late*(261/20000:ℚ)^2
  eta : P.late*p*norm E*E ≤ 3*gap*scale
  cap : (7854/200)*reverseNorm E*E ≤ 49/1000*p*gap
  forward : (7854/200)*norm E*E ≤ 17/2000*p*gap
  line : P.L₀+94640*θ ≤ P.L
  high : 2*max (94640+(P.L₀:ℚ)) (P.L₀/θ) ≤ P.L₂
theorem frame_first : Frame first E₁ := by
  constructor <;> norm_num [first,E₁,A,B,V,θ,norm,reverseNorm,gap,p,scale,val,unit,
    Certificate.rat,max_def]
theorem frame_second : Frame second E₂ := by
  constructor <;> norm_num [second,E₂,A,B,V,θ,norm,reverseNorm,gap,p,scale,val,unit,
    Certificate.rat,max_def]
end Iris71.Dual
end

/- IrisCensusRate -/
section
namespace Iris71.Dual
open Census
variable {r u t E : ℚ} {P : Phase} {z : Entry}
theorem early_quotient {k l : ℕ} (hu : t ≤ u) (ht : 2*gap ≤ t)
    (hr : 0 ≤ r) (hru : r ≤ u-gap) (hk : k ≤ l)
    (h : 3*k*(23/5000:ℚ)*(t-gap) ≤ l*t^2) :
    k*r*μ u ≤ l*u/3 := by
  have ht' : 0 < t := by linarith only [gap_pos,ht]
  have hu' := ht'.trans_le hu
  have hw : r*t^2 ≤ (t-gap)*u^2 := by
    have hh : gap*t ≤ (t-gap)*u :=
      (mul_le_mul_of_nonneg_right (by linarith only [ht] : gap ≤ t-gap) ht'.le).trans
        (mul_le_mul_of_nonneg_left hu (by linarith only [ht,gap_pos]))
    linarith only [mul_le_mul_of_nonneg_right hru (sq_nonneg t),
      mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hh)]
  unfold μ
  rw [mul_max_of_nonneg _ _ (mul_nonneg (Nat.cast_nonneg _) hr)]
  apply max_le
  · rw [← mul_div_assoc]
    apply (div_le_iff₀ hu').mpr
    apply le_of_mul_le_mul_right _ (pow_pos ht' 2)
    linarith only [mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α := ℚ) k),
      mul_le_mul_of_nonneg_right h (sq_nonneg u)]
  · have h₀ : (k:ℚ)*r ≤ l*u := mul_le_mul (Nat.cast_le.mpr hk)
      (by linarith only [hru,gap_pos]) hr (Nat.cast_nonneg _)
    linarith only [h₀]
theorem Frame.eta_quotient (h : Frame P E) (ha : Active z r) :
    P.eta r*μ (z.t-9/20000) ≤ P.late*(z.t-9/20000)/3 := by
  obtain ⟨ht,hr,hu⟩ := ha
  norm_num [val,unit,Certificate.rat] at ht hu
  have hv : r ≤ z.t-9/20000-gap := by unfold gap; linarith only [hu]
  unfold Phase.eta
  split
  · exact early_quotient (by linarith only [ht]) (by norm_num [gap]) hr.le hv h.order h.early
  · rename_i hn
    norm_num [val,unit,Certificate.rat] at hn
    split
    · rename_i hh
      norm_num [val,unit,Certificate.rat] at hh
      have hz : 69/5000 ≤ z.t-9/20000 := by linarith only [hu,hh]
      have he : μ (z.t-9/20000) = 1/3 := by
        apply max_eq_right
        apply (div_le_iff₀ (by linarith only [hz])).mpr
        linarith only [hz]
      rw [he]
      have hx : r+val 205000 ≤ z.t-9/20000 := by
        norm_num [val,unit,Certificate.rat]
        linarith only [hu]
      linarith only [mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℚ) P.late)]
    exact early_quotient (by linarith only [hu,hn]) (by norm_num [gap]) hr.le hv le_rfl h.late
theorem Frame.eta_bill (h : Frame P E) (ha : Active z r) {n : ℚ} (hn : 0 ≤ n) :
    P.eta r*(μ (z.t-9/20000)*p*n/scale) ≤
      (z.t-9/20000)*gap*n/(norm E*E) := by
  have hu : 0 < z.t-9/20000 := by
    have h₀ := ha.1
    norm_num [val,unit,Certificate.rat] at h₀
    linarith only [h₀]
  have hh := norm_pos h.positive
  have hk := h.positive
  have hp := p_pos
  have hs := scale_pos
  rw [← mul_div_assoc,div_le_div_iff₀ hs (by positivity)]
  have h₁ := mul_le_mul_of_nonneg_right (h.eta_quotient ha)
    (show 0 ≤ p*n*(norm E*E) by positivity)
  have h₂ := mul_le_mul_of_nonneg_right h.eta (mul_nonneg hu.le hn)
  linarith only [h₁,h₂]
theorem Frame.census_caps (h : Frame P E) (ha : val 900000 < z.t)
    {n n' H : ℚ} (hn : 0 < n) (hn' : 0 ≤ n') (hh : 0 ≤ H)
    (hcap : (z.t-9/20000)*gap*n' ≤ (7854/200)*reverseNorm E*E) :
    Caps (z.t-9/20000) n n' H := by
  norm_num [val,unit,Certificate.rat] at ha
  refine ⟨by linarith only [ha],hn,hn',hh,?_⟩
  apply le_of_mul_le_mul_right _ gap_pos
  linarith only [hcap,h.cap]
theorem Frame.census_forward (h : Frame P E) (ha : val 900000 < z.t)
    {n : ℚ} (hn : 0 ≤ n) (hcap : (z.t-9/20000)*gap*n ≤ (7854/200)*norm E*E) : n < p := by
  norm_num [val,unit,Certificate.rat] at ha
  have hh := hcap.trans h.forward
  unfold gap at hh
  linarith only [hh,mul_le_mul_of_nonneg_right ha.le hn,p_pos]
end Iris71.Dual
end

/- IrisDualDirect -/
section
namespace Iris71.Dual
open Certificate
structure Charged (P : Phase) (z : Entry) : Prop extends z.Basic where
  inside : val P.s * z.Q ≤ z.H
  front : z.G/2 ≤ z.H
  reverseHalf : z.G/2 ≤ z.J
  limit : z.N ≤ 246
structure Price (z : Entry) (u ρ top : ℚ) : Prop where
  cost : z.G/2+u*z.N ≤ z.H
  side : z.G/2+ρ*u*z.N ≤ z.J
  limit : z.N ≤ top
variable {P : Phase} {z : Entry} {w : Weights} {p : Parameters} {f : Family}
variable {q b l u ρ top : ℕ} {x y : ℚ}
theorem Charged.height_paid (h : Charged P z) (hq : val q * z.N ≤ z.Q) :
    val (times P.s q)*z.N ≤ z.H := by
  apply le_trans (mul_le_mul_of_nonneg_right (times_le _ _) h.samples)
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hq (val_nn _)).trans h.inside
theorem Price.round (h : Price z x y (val top)) (hn : 0 ≤ z.N)
    (hu : val u ≤ x) (hρ : val ρ ≤ y) : Price z (val u) (val ρ) (val top) := by
  have hr := mul_le_mul hρ hu (val_nn _) ((val_nn _).trans hρ)
  exact ⟨(add_le_add_right (mul_le_mul_of_nonneg_right hu hn) _).trans h.cost,
    (add_le_add_right (mul_le_mul_of_nonneg_right hr hn) _).trans h.side,h.limit⟩
theorem Price.direct (h : Price z (val u) (val ρ) (val top))
    (hl : val l ≤ z.G) :
    val («over» l top)*z.N ≤ z.G :=
  (mul_le_mul_of_nonneg_left h.limit (val_nn _)).trans ((over_le _ _).trans hl)
theorem Price.pressure (h : Price z (val u) (val ρ) (val top))
    (hb : z.H ≤ val b) (hl : val l ≤ z.G) (hz : z.Basic) :
    val («over» (times l u) (b-l/2))*z.N ≤ z.G := by
  let y := b-l/2
  have hu : val u*z.N ≤ val y := by
    unfold y
    rw [val_ramp]
    apply le_max_of_le_right
    linarith only [h.cost,hb,hl,val_half l]
  rcases Nat.eq_zero_or_pos y with hy|hy
  · change val («over» _ y)*z.N ≤ z.G
    rw [hy]
    simp [«over»,hz.degree]
  have hr : val («over» (times l u) y)*val y ≤ z.G*val u :=
    ((over_le _ _).trans (times_le _ _)).trans (mul_le_mul_of_nonneg_right hl (val_nn _))
  apply le_of_mul_le_mul_right _ (val_pos hy)
  linarith only [mul_le_mul_of_nonneg_right hr hz.samples,mul_le_mul_of_nonneg_left hu hz.degree]
def perDegree (l u b top : ℕ) : ℕ :=
  max («over» l top) («over» (times l u) (b-l/2))
def Score.direct (s : Score) (P : Phase) (f : Family) (l u b top ρ q : ℕ) : Bool :=
  let g := perDegree l u b top
  s.pass f g (max (g/2+u) (times P.s q)) (g/2+times ρ u) q
theorem Price.lower (h : Price z (val u) (val ρ) (val top))
    (hc : Charged P z) (hf : z.family = f)
    (hb : z.H ≤ val b) (hl : val l ≤ z.G)
    (hq : val q * z.N ≤ z.Q) :
    let g := perDegree l u b top
    Lower z f g (max (g/2+u) (times P.s q)) (g/2+times ρ u) q := by
  let g := perDegree l u b top
  have h₁ : val g * z.N ≤ z.G := by
    unfold g perDegree
    rw [val_max,max_mul_of_nonneg _ _ hc.samples]
    exact max_le (h.direct hl) (h.pressure hb hl hc.toBasic)
  have h₂ : val (g/2) * z.N ≤ z.G/2 := by
    linarith only [h₁,mul_le_mul_of_nonneg_right (val_half g) hc.samples]
  refine ⟨hf,h₁,?_,?_,hq⟩
  · rw [val_max,max_mul_of_nonneg _ _ hc.samples,val_add]
    exact max_le (by linarith only [h₂,h.cost]) (hc.height_paid hq)
  · rw [val_add]
    linarith only [h₂,h.side,mul_le_mul_of_nonneg_right (times_le ρ u) hc.samples]
theorem Score.direct_sound {t : ℕ}
    (hr : Price z (val u) (val ρ) (val top))
    (hc : Charged P z) (hf : z.family = f)
    (hb : z.H ≤ val b) (hl : val l ≤ z.G)
    (hq : val q * z.N ≤ z.Q) (hz : z.t ≤ val t)
    (hs : (w.atTime p t).direct P f l u b top ρ q = true) :
    z.N ≤ w.charge p z :=
  Score.sound hz hc.samples (hr.lower hc hf hb hl hq) hs
end Iris71.Dual
end

/- IrisDualSmall -/
section
namespace Iris71.Dual
open Certificate
def Phase.smallFee (P : Phase) (x : ℚ) := max (val 6000000) (val P.proper*(x+35))
def Phase.curveFee (P : Phase) (x : ℚ) := val P.curve*(x+38)^2
def Phase.smallN (P : Phase) (W : Window) :=
  max 6000000 (timesUp P.proper (W.C+35*unit))
def Phase.curveN (P : Phase) (W : Window) :=
  let x := max W.G W.H+38*unit
  timesUp P.curve (timesUp x x)
inductive Small (P : Phase) (z : Entry) : Prop where
  | front (hf : z.family = .base) (he : ∀ x ≥ z.H, z.N ≤ P.smallFee x*z.H)
  | back (hf : z.family = .base) (he : z.N ≤ val 3030000*z.J)
  | proper (hf : z.family = .front ∨ z.family = .full)
      (he : ∀ x ≥ z.sG, z.sH ≤ x → z.N ≤ P.curveFee x*z.H)
def Score.small (s : Score) (P : Phase) (W : Window) : Bool :=
  let q := P.payoutN W.r 0
  s.pass .base 0 («over» unit (P.smallN W)) 0 q &&
    s.pass .base 0 0 («over» unit 3030000) q &&
    s.pass .front 0 («over» unit (P.curveN W)) 0 q
variable {P : Phase} {z : Entry} {w : Weights} {p : Parameters} {W : Window}
theorem Phase.smallN_bound (P : Phase) (W : Window) :
    P.smallFee (val W.C) ≤ val (P.smallN W) := by
  unfold smallFee smallN
  rw [val_max]
  have h := le_timesUp P.proper (W.C+35*unit)
  rw [val_add,val_whole] at h
  norm_num at h
  exact max_le_max le_rfl h
theorem Phase.curveN_bound (P : Phase) (W : Window) :
    P.curveFee (val (max W.G W.H)) ≤ val (P.curveN W) := by
  let x := max W.G W.H+38*unit
  have h := (mul_le_mul_of_nonneg_left (le_timesUp x x) (val_nn P.curve)).trans
    (le_timesUp _ _)
  have he : val x = val (max W.G W.H)+38 := by rw [show x = _ from rfl,val_add,val_whole]; norm_num
  change val P.curve*(val (max W.G W.H)+38)^2 ≤ _
  rw [← he,sq]
  exact h
theorem inverse_charge {x : ℚ} {u : ℕ} (hx : 0 ≤ x) (hh : z.N ≤ val u*x) :
    val («over» unit u)*z.N ≤ x := by
  have h := over_le unit u
  rw [val_unit] at h
  linarith only [mul_le_mul_of_nonneg_left hh (val_nn («over» unit u)),
    mul_le_mul_of_nonneg_right h hx]
theorem Score.small_sound (hp : 0 < P.C) (hw : W.Inside z)
    (hb : z.Basic) (hc : Small P z) (hq : P.Plain z)
    (hs : (w.atTime p W.t).small P W = true) : z.N ≤ w.charge p z := by
  simp only [small,Bool.and_eq_true] at hs
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := hs
  have hq' := hq.localBound hp hb hw
  have hg : val 0*z.N ≤ z.G := by simpa using hb.degree
  have hh : val 0*z.N ≤ z.H := by simpa using hb.height
  have hj : val 0*z.N ≤ z.J := by simpa using hb.reverse
  cases hc with
  | front hf he =>
    have hu := inverse_charge hb.height ((he _ hw.front).trans
      (mul_le_mul_of_nonneg_right (P.smallN_bound _) hb.height))
    exact Score.sound hw.right hb.samples ⟨hf,hg,hu,hj,hq'⟩ h₁
  | back hf he =>
    exact Score.sound hw.right hb.samples ⟨hf,hg,hh,inverse_charge hb.reverse he,hq'⟩ h₂
  | proper hf he =>
    have hl := hw.G.trans (val_le.mpr (le_max_left W.G W.H))
    have hr := hw.H.trans (val_le.mpr (le_max_right W.G W.H))
    have hu := inverse_charge hb.height ((he _ hl hr).trans
      (mul_le_mul_of_nonneg_right (P.curveN_bound _) hb.height))
    rcases hf with hf|hf
    · exact Score.sound hw.right hb.samples ⟨hf,hg,hu,hj,hq'⟩ h₃
    · exact Score.sound hw.right hb.samples ⟨hf,hg,hu,hj,hq'⟩ h₃
def Weights.free (w : Weights) (P : Phase) :=
  decide (unit*unit ≤ w.X * P.payoutN 5453000 0)
theorem Weights.free_sound (hp : 0 < P.C)
    (h : w.free P = true) (ht : z.t = val 5703000)
    (hb : z.Basic) (hf : z.family = .base)
    (hq : P.Plain z) : z.N ≤ w.charge p z := by
  have ha : Active z (val 5453000) := by
    unfold Active
    rw [ht]
    norm_num [val,unit,rat]
  have hh : val (P.payoutN 5453000 0)*z.N ≤ z.Q := by
    apply le_trans _ (hq _ ha)
    apply mul_le_mul_of_nonneg_right _ hb.samples
    unfold Phase.payoutN Phase.payout
    rw [val_min,val_max,Phase.etaN_eq,val_zero]
    exact min_le_min le_rfl (max_le_max (Phase.cartN_le hp (by decide)) le_rfl)
  apply Score.sound (p := p) (w := w) ht.le hb.samples
    (f := .base) (g := 0) (h := 0) (j := 0)
    ⟨hf,by simpa using hb.degree,by simpa using hb.height,by simpa using hb.reverse,hh⟩
  simpa [Weights.free,Score.pass,Weights.atTime,Family.useH,Family.useG] using h
end Iris71.Dual
end

/- IrisDualAxis -/
section
namespace Iris71.Dual
open Certificate
structure Axis where
  family : Family
  G : ℕ
  H : ℕ
  J : ℕ
  g : ℕ
  h : ℕ
  j : ℕ
  z : ℕ
  root : ℕ
def Axis.check (a : Axis) : Bool :=
  decide ((a.root+23*a.z)^2 ≤ 4*52152*a.z*unit ∧ (a.z = 0 → a.root = 0))
/-- Near the right end of a window we can use a second supporting
line for the reciprocal, because the admissible degree times the
elapsed time is bounded by the phase constant. -/
def Phase.allowance (P : Phase) (r : ℚ) : ℚ :=
  if P.L ≤ 68984 ∧ P.C ≤ 1960000000 then
    min (val P.loss) (max 0 (209/10-280*r))
  else val P.loss
def Phase.allowanceN (P : Phase) (n : ℕ) : ℕ :=
  if P.L ≤ 68984 ∧ P.C ≤ 1960000000 then
    min P.loss (2090000000-280*n)
  else P.loss
theorem Phase.allowance_val (P : Phase) (n : ℕ) :
    val (P.allowanceN n) = P.allowance (val n) := by
  unfold allowanceN allowance
  split
  · rw [val_min,val_ramp,val_scale]
    norm_num [val,unit,Certificate.rat]
  rfl
def Phase.AxisPaid (P : Phase) (z : Entry) (x : ℚ) : Prop :=
  ∀ r, Active z r → ∀ u,
    (∀ d : ℚ, 0 < d → d*r ≤ val P.C →
      u ≤ 52152*r/d + x*r*max 0 (d-23)) →
    P.payout r (val P.axis * max 0 (u-P.allowance r*r))*z.N ≤ z.Q
structure Axis.Matches (a : Axis) (P : Phase) (z : Entry) : Prop where
  family : z.family = a.family
  G : val a.G ≤ z.G
  H : val a.H ≤ z.H
  J : val a.J ≤ z.J
  g : val a.g*z.N ≤ z.G
  h : val a.h*z.N ≤ z.H
  j : val a.j*z.N ≤ z.J
  price : if a.z = 0 then P.Plain z else P.AxisPaid z (val a.z)
def Axis.income (a : Axis) (P : Phase) (r : ℕ) : ℕ :=
  let tangent := times a.root r
  if a.z*P.C^2 ≤ 52152*r^2*unit ∧ 23*r ≤ P.C then
    max tangent («over» (times (52152*r) r) P.C + times a.z (P.C-23*r))
  else tangent
def Axis.rate (a : Axis) (P : Phase) (r : ℕ) : ℕ :=
  if a.z = 0 then 0 else
  times P.axis (a.income P r - timesUp (P.allowanceN r) r)
variable {a : Axis} {P : Phase} {z : Entry} {W : Window} {r d : ℚ}
theorem Axis.root_bound (hc : a.check = true) :
    (val a.root+23*val a.z)^2 ≤ 4*52152*val a.z := by
  obtain ⟨hs,_⟩ := of_decide_eq_true hc
  have hh := Nat.cast_le (α := ℚ) |>.mpr hs
  push_cast at hh
  unfold val rat
  have hu := unit_q
  field_simp
  linarith only [hh]
theorem Axis.tangent (hc : a.check = true) (hr : 0 < r) (hd : 0 < d) :
    val a.root*r ≤ 52152*r/d+val a.z*r*max 0 (d-23) := by
  have hx := root_bound hc
  have hu : (val a.root+23*val a.z)*d ≤ 52152+val a.z*d^2 := by
    by_contra! hlt
    have hp := mul_pos (by norm_num : (0:ℚ)<4*52152) (sub_pos.mpr hlt)
    linarith only [hp,mul_le_mul_of_nonneg_right hx (sq_nonneg d),
      sq_nonneg ((val a.root+23*val a.z)*d-2*52152)]
  have hz : val a.root ≤ 52152/d+val a.z*max 0 (d-23) := by
    have h₁ := mul_le_mul_of_nonneg_left (le_max_right (0:ℚ) (d-23)) (val_nn a.z)
    apply le_trans _ (add_le_add_right h₁ _)
    field_simp
    linarith only [hu]
  rw [← div_mul_eq_mul_div]
  linarith only [mul_le_mul_of_nonneg_right hz hr.le]
theorem Axis.endpoint (hP : 0 < P.C) (hr : 0 < r) (hd : 0 < d)
    (hc : d*r ≤ val P.C) (hz : val a.z*(val P.C)^2 ≤ 52152*r^2) :
    52152*r*r/val P.C+val a.z*(val P.C-23*r) ≤
      52152*r/d+val a.z*r*max 0 (d-23) := by
  have hv := val_pos hP
  have h₁ : val a.z*d*val P.C ≤ 52152*r := by
    apply le_of_mul_le_mul_right _ hr
    linarith only [hz,mul_le_mul_of_nonneg_left hc (mul_nonneg (val_nn a.z) hv.le)]
  apply le_trans _ (add_le_add_right
    (mul_le_mul_of_nonneg_left (le_max_right (0 : ℚ) (d-23)) (mul_nonneg (val_nn a.z) hr.le)) _)
  field_simp
  linarith only [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr h₁)]
theorem Axis.income_le {n : ℕ} (hc : a.check = true) (hP : 0 < P.C) (hn : 0 < val n)
    (hd : 0 < d) (he : d*val n ≤ val P.C) :
    val (a.income P n) ≤ 52152*val n/d + val a.z*val n*max 0 (d-23) := by
  have h₀ := (times_le _ _).trans (tangent hc hn hd)
  unfold income
  dsimp only
  split
  · rename_i h
    rw [val_max,val_add]
    apply max_le h₀
    have hz : val a.z*(val P.C)^2 ≤ 52152*(val n)^2 := by
      have hh := Nat.cast_le (α := ℚ) |>.mpr h.1
      push_cast at hh
      unfold val rat
      have := unit_q
      field_simp
      linarith only [hh]
    apply le_trans _ (endpoint hP hn hd he hz)
    apply add_le_add
    · apply le_trans (over_div _ hP)
      apply div_le_div_of_nonneg_right _ (val_nn _)
      have hh := times_le (52152*n) n
      rw [val_scale] at hh
      norm_num at hh
      exact hh
    · have hh := times_le a.z (P.C-23*n)
      rw [val_sub h.2,val_scale] at hh
      norm_num at hh
      exact hh
  · exact h₀
theorem Axis.Matches.charge (hm : a.Matches P z) (hw : W.Inside z)
    (hp : 0 < P.C) (hb : z.Basic) (hc : a.check = true) :
    val (P.payoutN W.r (a.rate P W.r))*z.N ≤ z.Q := by
  have h := hm.price
  unfold Axis.rate
  split
  · rename_i he
    rw [ite_eq_left he] at h
    exact h.localBound hp hb hw
  · rename_i he
    rw [ite_eq_right he] at h
    apply Phase.Paid.localBound_at (f := fun r =>
      val P.axis * max 0 (val (a.income P W.r)-P.allowance r*r)) hp _ hb hw
    · intro _
      apply le_trans (times_le _ _)
      rw [val_ramp,← Phase.allowance_val]
      exact mul_le_mul_of_nonneg_left (max_le_max le_rfl (sub_le_sub_left (le_timesUp _ _) _))
        (val_nn _)
    · intro hr
      exact h _ hr _ fun d hd hD => Axis.income_le hc hp hr.2.1 hd hD
end Iris71.Dual
end
