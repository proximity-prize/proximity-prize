-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.TwiceSky009
set_option linter.all false
set_option Elab.async false

namespace Twice
set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisPlaneDegree -/
section
noncomputable section
open Polynomial Finset
open scoped Polynomial.Bivariate
namespace Iris71.Plane
variable {k : Type*} [Field k] {F G : k[X][Y]} {x y d w i j : ℕ}
def stretch : k[X][Y] →+* k[X][Y] :=
  eval₂RingHom (mapRingHom C) (C («X» : k[X]) * «X»)
def total (F : k[X][Y]) : ℕ := (stretch F).natDegree
theorem stretch_coeff (F : k[X][Y]) (t j : ℕ) :
    ((stretch F).coeff t).coeff j =
      if j ≤ t then (F.coeff j).coeff (t-j) else 0 := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add,coeff_add,hp,hq]
    split <;> simp
  | monomial n p =>
    change ((eval₂ (mapRingHom C) (C («X» : k[X]) * «X») (monomial n p)).coeff t).coeff j = _
    rw [eval₂_monomial,mul_pow,← mul_assoc,coeff_mul_X_pow']
    rw [coeff_monomial,Finsupp.single_apply]
    rw [show (mapRingHom (C : k →+* k[X])) p = p.map C by rfl,← C_pow]
    by_cases hnj : n = j
    · subst j
      rw [ite_eq_left (rfl : n = n)]
      by_cases hnt : n ≤ t
      · rw [ite_eq_left hnt,ite_eq_left hnt,coeff_mul_C,coeff_map,coeff_C_mul,
          coeff_X_pow,ite_eq_left rfl,mul_one]
      · rw [ite_eq_right hnt,ite_eq_right hnt,coeff_zero]
    · rw [ite_eq_right hnj,coeff_zero,ite_self]
      by_cases hnt : n ≤ t
      · rw [ite_eq_left hnt,coeff_mul_C,coeff_map,coeff_C_mul,coeff_X_pow,
          ite_eq_right (Ne.symm hnj),mul_zero]
      · rw [ite_eq_right hnt,coeff_zero]
theorem stretch_slot (F : k[X][Y]) (i j : ℕ) :
    ((stretch F).coeff (i+j)).coeff j = (F.coeff j).coeff i := by
  simp [stretch_coeff]
theorem stretch_ne (hF : F ≠ 0) : stretch F ≠ 0 := by
  intro h
  apply hF
  ext i j
  rw [← stretch_slot,h]
  simp
theorem total_mul (hF : F ≠ 0) (hG : G ≠ 0) :
    total (F*G) = total F + total G := by
  unfold total
  rw [map_mul,natDegree_mul (stretch_ne hF) (stretch_ne hG)]
theorem total_mul_le (F G : k[X][Y]) : total (F*G) ≤ total F + total G := by
  unfold total
  rw [map_mul]
  exact natDegree_mul_le
theorem total_sub_le (F G : k[X][Y]) : total (F-G) ≤ max (total F) (total G) := by
  unfold total
  rw [map_sub]
  exact natDegree_sub_le _ _
theorem total_le_iff : total F ≤ x ↔
    ∀ i j, x < i+j → (F.coeff j).coeff i = 0 := by
  constructor
  · intro h i j hij
    rw [← stretch_slot, coeff_eq_zero_of_natDegree_lt (h.trans_lt hij),coeff_zero]
  · intro h
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro t ht
    ext j
    rw [stretch_coeff,coeff_zero]
    split
    · exact h _ _ (by omega)
    · rfl
theorem coeff_total_le (h : total F ≤ x) (hj : F.coeff j ≠ 0) :
    (F.coeff j).natDegree + j ≤ x := by
  by_contra! hlt
  have hz := total_le_iff.mp h _ _ hlt
  rw [coeff_natDegree] at hz
  exact (leadingCoeff_ne_zero.mpr hj) hz
theorem vertical_le_total (F : k[X][Y]) : F.natDegree ≤ total F := by
  by_cases hf : F = 0
  · simp [hf]
  have h := coeff_total_le (le_refl (total F))
    (show F.coeff F.natDegree ≠ 0 by simpa using leadingCoeff_ne_zero.mpr hf)
  omega
def Box (F : k[X][Y]) (d w : ℕ) : Prop := total F ≤ d ∧ F.natDegree ≤ w
theorem Box.coeff_zero (h : Box F d w) (hi : d < i+j ∨ w < j) :
    (F.coeff j).coeff i = 0 := by
  rcases hi with h₁|h₁
  · exact total_le_iff.mp h.1 i j h₁
  · rw [coeff_eq_zero_of_natDegree_lt (h.2.trans_lt h₁),Polynomial.coeff_zero]
theorem Box.of_coeff (h : ∀ i j, d < i+j ∨ w < j → (F.coeff j).coeff i = 0) :
    Box F d w := by
  refine ⟨total_le_iff.mpr (fun i j hij => h i j (.inl hij)),?_⟩
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  ext i
  exact (h i j (.inr hj)).trans (Polynomial.coeff_zero _).symm
theorem Box.mul (hF : Box F d w) (hG : Box G x y) : Box (F*G) (d+x) (w+y) :=
  ⟨(total_mul_le F G).trans (Nat.add_le_add hF.1 hG.1),
    natDegree_mul_le.trans (Nat.add_le_add hF.2 hG.2)⟩
end Iris71.Plane
end
end

/- IrisPlaneBasis -/
section
noncomputable section
open Polynomial Finset
open scoped Polynomial.Bivariate
namespace Iris71.Plane
def shape (d w : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (range (w+1)).sigma fun j => range (d+1-j)
variable {k : Type*} [Field k] {d w i j : ℕ}
theorem mem_shape : (⟨j,i⟩ : Σ _ : ℕ, ℕ) ∈ shape d w ↔ i+j ≤ d ∧ j ≤ w := by
  simp only [shape,mem_sigma,mem_range]
  omega
theorem shape_card (h : w ≤ d+1) :
    2*(shape d w).card + w*(w+1) = (w+1)*(2*d+2) := by
  simp only [shape,card_sigma,card_range]
  induction w with
  | zero => simp;omega
  | succ w ih =>
    rw [sum_range_succ]
    have hh := ih (by omega)
    have he := Nat.sub_add_cancel h
    nlinarith only [hh,he]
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
theorem build_box (c : ↥(shape d w) → k) : Box (build d w c) d w := by
  apply Box.of_coeff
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
    (hd : i+j ≤ d) (hw : j ≤ w) : (F.coeff (v+j)).coeff (u+i) = 0 :=
  congrFun hz ⟨⟨j,i⟩,mem_shape.mpr ⟨hd,hw⟩⟩
end Iris71.Plane
end
end

/- IrisPlaneSequence -/
section
noncomputable section
open Polynomial Finset
namespace Iris71.Plane
variable {k E : Type*} [Field k] [Field E] [Algebra k E]
variable (α : E) (f : E →ₗ[k] k)
def phiCoeff (γ : E) (i : ℕ) : k :=
  ∑ j ∈ range (minpoly k α).natDegree,
    (minpoly k α).coeff (i+j+1) * f (α^j * γ)
def phiPoly (γ : E) : k[X] :=
  ∑ i ∈ range (minpoly k α).natDegree, monomial i (phiCoeff α f γ i)
theorem phiCoeff_zero (γ : E) {i : ℕ} (hi : (minpoly k α).natDegree ≤ i) :
    phiCoeff α f γ i = 0 := by
  apply sum_eq_zero
  intro j _
  rw [coeff_eq_zero_of_natDegree_lt (show (minpoly k α).natDegree < i+j+1 by omega),zero_mul]
theorem phi_coeff (γ : E) (i : ℕ) : (phiPoly α f γ).coeff i = phiCoeff α f γ i := by
  unfold phiPoly
  rw [finsetSum_coeff]
  rw [sum_eq_single i]
  · exact coeff_monomial_same _ _
  · exact fun j _ h => coeff_monomial_of_ne _ (Ne.symm h)
  · intro h
    rw [coeff_monomial_same,phiCoeff_zero _ _ _ (le_of_not_gt (mt mem_range.mpr h))]
def phi : E →ₗ[k] k[X] where
  toFun := phiPoly α f
  map_add' x y := by
    ext i
    simp only [coeff_add,phi_coeff,phiCoeff,mul_add,map_add,sum_add_distrib]
  map_smul' r x := by
    ext i
    simp only [RingHom.id_apply,AddMonoidAlgebra.coeff_smul_apply,phi_coeff,phiCoeff,mul_smul_comm,
      map_smul,smul_eq_mul,Finset.mul_sum]
    exact sum_congr rfl (fun j _ => by ring)
theorem phi_apply (γ : E) (i : ℕ) : (phi α f γ).coeff i = phiCoeff α f γ i :=
  phi_coeff α f γ i
theorem phi_succ_coeff (γ : E) (i : ℕ) :
    phiCoeff α f γ i =
      phiCoeff α f (α*γ) (i+1) + (minpoly k α).coeff (i+1)*f γ := by
  let A := minpoly k α
  let h := fun j => A.coeff (i+j+1) * f (α^j * γ)
  have hz : h A.natDegree = 0 := by
    unfold h
    rw [coeff_eq_zero_of_natDegree_lt (show A.natDegree < i+A.natDegree+1 by omega),zero_mul]
  have hsum : phiCoeff α f γ i = ∑ j ∈ range (A.natDegree+1), h j := by
    rw [sum_range_succ,hz,add_zero]; rfl
  rw [hsum,sum_range_succ']
  have h₀ : h 0 = A.coeff (i+1) * f γ := by simp [h]
  rw [h₀]
  congr 1
  unfold phiCoeff
  refine sum_congr rfl fun j _ => ?_
  unfold h
  rw [pow_succ,mul_assoc,show i+(j+1)+1 = i+1+j+1 by omega]
theorem phi_zero_coeff (γ : E) :
    phiCoeff α f (α*γ) 0 + (minpoly k α).coeff 0 * f γ = 0 := by
  let A := minpoly k α
  have h : (∑ i ∈ range (A.natDegree+1), A.coeff i • α^i) = 0 := by
    rw [← aeval_eq_sum_range]
    exact minpoly.aeval k α
  have he := congrArg (fun a => f (a * γ)) h
  simp only [sum_mul,smul_mul_assoc,map_sum,map_smul,smul_eq_mul,zero_mul,map_zero] at he
  rw [sum_range_succ'] at he
  simp only [pow_zero,one_mul,pow_succ,mul_assoc] at he
  simpa only [phiCoeff,zero_add] using he
theorem phi_shift (γ : E) : Polynomial.X * phi α f γ =
    phi α f (α*γ) + minpoly k α * C (f γ) := by
  ext i
  cases i with
  | zero =>
    rw [coeff_X_mul_zero,coeff_add,coeff_mul_C,phi_apply,phi_zero_coeff]
  | succ i =>
    rw [coeff_X_mul,coeff_add,coeff_mul_C,phi_apply,phi_apply,phi_succ_coeff]
theorem phi_eval_shift (γ : E) :
    aeval α (phi α f (α*γ)) = α * aeval α (phi α f γ) := by
  have h := congrArg (aeval α) (phi_shift α f γ)
  simp only [map_mul,map_add,aeval_X,minpoly.aeval,zero_mul,add_zero] at h
  exact h.symm
theorem phi_zero_imp (hα : IsIntegral k α) {γ : E} (h : phi α f γ = 0) :
    f γ = 0 ∧ phi α f (α*γ) = 0 := by
  have hs := phi_shift α f γ
  rw [h,mul_zero] at hs
  have hc := congrArg (fun p : k[X] => p.coeff (minpoly k α).natDegree) hs
  simp only [coeff_zero,coeff_add,coeff_mul_C,phi_apply,phiCoeff_zero α f _ le_rfl,
    coeff_natDegree, (minpoly.monic hα).leadingCoeff,one_mul,zero_add] at hc
  have hz : f γ = 0 := hc.symm
  rw [hz,map_zero,mul_zero,add_zero] at hs
  exact ⟨hz,hs.symm⟩
end Iris71.Plane
end
end

/- IrisPlaneLow -/
section
noncomputable section
open Polynomial Finset
open scoped Polynomial.Bivariate
namespace Iris71.Plane
variable {k : Type*} [Field k] {F G S : k[X][Y]} {w j : ℕ}
theorem mul_coeff_range {A : Type*} [Semiring A] (F G : A[X]) (j : ℕ) :
    (F*G).coeff j = ∑ i ∈ range (j+1), F.coeff i * G.coeff (j-i) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i l =>
    F.coeff i * G.coeff l)]
def series (w : ℕ) (b : ℕ → k[X]) : k[X][Y] :=
  ∑ i ∈ range (w+1), monomial i (b i)
theorem series_coeff (w : ℕ) (b : ℕ → k[X]) (j : ℕ) :
    (series w b).coeff j = if j ≤ w then b j else 0 := by
  unfold series
  rw [finsetSum_coeff]
  by_cases h : j ≤ w
  · rw [sum_eq_single_of_mem j (mem_range.mpr (Nat.lt_succ_of_le h))
      (fun i _ hi => coeff_monomial_of_ne _ (Ne.symm hi)), coeff_monomial_same,ite_eq_left h]
  · rw [ite_eq_right h]
    exact sum_eq_zero fun i hi => coeff_monomial_of_ne _
      (show j ≠ i by have := mem_range.mp hi; omega)
def low (w : ℕ) : k[X][Y] →ₗ[k] k[X][Y] where
  toFun F := series w F.coeff
  map_add' F G := by
    apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro i
    simp only [series_coeff,coeff_add]
    split <;> simp
  map_smul' a F := by
    apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro i
    simp only [series_coeff,AddMonoidAlgebra.coeff_smul_apply,RingHom.id_apply]
    split <;> simp
theorem low_coeff (w : ℕ) (F : k[X][Y]) (j : ℕ) :
    (low w F).coeff j = if j ≤ w then F.coeff j else 0 :=
  series_coeff w F.coeff j
theorem low_box (w : ℕ) (F : k[X][Y]) : Box (low w F) (total F) w := by
  apply Box.of_coeff
  intro i j h
  rw [low_coeff]
  split
  · exact total_le_iff.mp le_rfl _ _ (by omega)
  · exact coeff_zero _
theorem low_mul_low_coeff (F G : k[X][Y]) (h : j ≤ w) :
    (F*low w G).coeff j = (F*G).coeff j := by
  rw [mul_coeff_range,mul_coeff_range]
  refine sum_congr rfl fun i hi => ?_
  rw [low_coeff,ite_eq_left ((Nat.sub_le j i).trans h)]
theorem low_mul_ne (h₀ : F.coeff 0 ≠ 0) (hs : S ≠ 0) (hw : S.natDegree ≤ w) :
    low w (F*S) ≠ 0 := by
  intro hz
  apply hs
  apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro i
  rw [coeff_zero]
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rcases le_or_gt i w with hi|hi
    · have h := congrArg (fun P : k[X][Y] => P.coeff i) hz
      simp only [low_coeff,ite_eq_left hi,coeff_zero,mul_coeff_range] at h
      rw [sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos _)),Nat.sub_zero] at h
      · exact (mul_eq_zero.mp h).resolve_left h₀
      · intro j hj hj'
        have := mem_range.mp hj
        rw [ih (i-j) (by omega), mul_zero]
    · exact coeff_eq_zero_of_natDegree_lt (hw.trans_lt hi)
def comm (w : ℕ) (S F : k[X][Y]) : k[X][Y] →ₗ[k] k[X][Y] where
  toFun G := G * low w (F*S) - F * low w (G*S)
  map_add' G H := by simp only [add_mul,map_add,mul_add]; ring
  map_smul' a G := by
    simp only [RingHom.id_apply,smul_mul_assoc,map_smul,mul_smul_comm,smul_sub]
theorem comm_apply (w : ℕ) (S F G : k[X][Y]) :
    comm w S F G = G * low w (F*S) - F * low w (G*S) := rfl
theorem comm_low (h : j ≤ w) (S F G : k[X][Y]) :
    (comm w S F G).coeff j = 0 := by
  rw [comm_apply, coeff_sub,low_mul_low_coeff _ _ h,low_mul_low_coeff _ _ h,
    show G*(F*S)=F*(G*S) by ring, sub_self]
theorem comm_total (w : ℕ) (S F G : k[X][Y]) :
    total (comm w S F G) ≤ total G + total F + total S := by
  rw [comm_apply]
  apply (total_sub_le _ _).trans
  apply max_le
  · exact (total_mul_le _ _).trans ((Nat.add_le_add_left
      ((low_box w (F*S)).1.trans (total_mul_le F S)) _).trans (by omega))
  · exact (total_mul_le _ _).trans ((Nat.add_le_add_left
      ((low_box w (G*S)).1.trans (total_mul_le G S)) _).trans (by omega))
theorem comm_vertical {y : ℕ} (hf : F.natDegree = y) (hg : G.natDegree ≤ w+1)
    (h : (low w (F*S)).natDegree < y) : (comm w S F G).natDegree ≤ w+y := by
  rw [comm_apply]
  apply (natDegree_sub_le _ _).trans
  have hl := (low_box w (G*S)).2
  exact max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega))
end Iris71.Plane
end
end

/- IrisPlaneShift -/
section
noncomputable section
open Polynomial Finset
open scoped Polynomial.Bivariate
namespace Iris71.Plane
variable {k E : Type*} [Field k] [Field E] [Algebra k E]
variable {α β : E} {f : E →ₗ[k] k} {d w : ℕ}
theorem phi_shift_pow {γ : E} {i : ℕ} (h : ∀ j < i, f (α^j*γ) = 0) :
    «X»^i * phi α f γ = phi α f (α^i * γ) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ' («X» : k[X]),mul_assoc,ih (fun j hj => h j (by omega)),
      phi_shift,h i (by omega),map_zero,mul_zero,add_zero,pow_succ',mul_assoc]
theorem phi_shift_poly (p : k[X]) {γ : E} (h : ∀ j < p.natDegree, f (α^j*γ) = 0) :
    p * phi α f γ = phi α f (aeval α p * γ) := by
  rw [aeval_eq_sum_range, sum_mul, map_sum]
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow,sum_mul]
  refine sum_congr rfl fun i hi => ?_
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [mul_assoc,phi_shift_pow (fun j hj => h j (hj.trans_le hi')),
    smul_mul_assoc,map_smul,Polynomial.smul_eq_C_mul]
theorem phi_eval_pow (α γ : E) (f : E →ₗ[k] k) (i : ℕ) :
    aeval α (phi α f (α^i*γ)) = α^i * aeval α (phi α f γ) := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ',mul_assoc,phi_eval_shift,ih,mul_assoc]
theorem phi_eval_poly (α γ : E) (f : E →ₗ[k] k) (p : k[X]) :
    aeval α (p * phi α f γ) = aeval α (phi α f (aeval α p * γ)) := by
  rw [map_mul,aeval_eq_sum_range α (p := p), sum_mul,sum_mul,map_sum,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_mul_assoc,smul_mul_assoc,map_smul,map_smul,phi_eval_pow]
theorem eval_sum {G : k[X][Y]} {m : ℕ} (hG : G.natDegree < m) (α β : E) :
    aevalAeval α β G = ∑ i ∈ range m, aeval α (G.coeff i) * β^i := by
  conv_lhs => rw [G.as_sum_range_C_mul_X_pow' hG]
  simp only [map_sum,map_mul,aevalAeval_C,map_pow,aevalAeval_Y]
def Vanish (α β : E) (f : E →ₗ[k] k) (d w : ℕ) : Prop :=
  ∀ i j : ℕ, i+j ≤ d → j ≤ w → f (α^i*β^j) = 0
def seq (α β : E) (f : E →ₗ[k] k) (w : ℕ) : k[X][Y] :=
  series w fun i => phi α f (β^(w-i))
theorem seq_coeff (α β : E) (f : E →ₗ[k] k) (w i : ℕ) :
    (seq α β f w).coeff i = if i ≤ w then phi α f (β^(w-i)) else 0 :=
  series_coeff _ _ _
theorem seq_degree (α β : E) (f : E →ₗ[k] k) (w : ℕ) :
    (seq α β f w).natDegree ≤ w := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [seq_coeff,ite_eq_right hj.not_ge]
theorem seq_nonzero (hα : IsIntegral k α) {i j : ℕ} (hj : j ≤ w)
    (hn : f (α^i*β^j) ≠ 0) : seq α β f w ≠ 0 := by
  intro h
  have hz := congrArg (fun P : k[X][Y] => P.coeff (w-j)) h
  simp only [seq_coeff,ite_eq_left (Nat.sub_le _ _),Nat.sub_sub_self hj,coeff_zero] at hz
  have hpow : ∀ n : ℕ, phi α f (α^n*β^j) = 0 := by
    intro n
    induction n with
    | zero => simpa using hz
    | succ n ih =>
      rw [pow_succ',mul_assoc]
      exact (phi_zero_imp α f hα ih).2
  exact hn (phi_zero_imp α f hα (hpow i)).1
theorem seq_bound (h : Vanish α β f d w) (hs : seq α β f w ≠ 0) :
    total (seq α β f w) + d + 2 ≤ (minpoly k α).natDegree + w := by
  have vanish : ∀ i j, (minpoly k α).natDegree + w < i+j+d+2 →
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
  have hsize : d+2 ≤ (minpoly k α).natDegree+w := by
    by_contra! hbad
    apply hs
    ext i j
    rw [vanish _ _ (by omega)]
    simp
  have htotal : total (seq α β f w) ≤ (minpoly k α).natDegree+w-(d+2) :=
    total_le_iff.mpr fun i j hij => vanish _ _ (by omega)
  omega
end Iris71.Plane
end
end

/- IrisPlaneTail -/
section
noncomputable section
open Polynomial Finset
open scoped Polynomial.Bivariate
namespace Iris71.Plane
variable {k E : Type*} [Field k] [Field E] [Algebra k E]
variable {α β : E} {f : E →ₗ[k] k} {d w j : ℕ} {G F : k[X][Y]}
theorem low_seq_coeff (G : k[X][Y]) (h : j ≤ w) (α β : E) (f : E →ₗ[k] k) :
    (low w (G * seq α β f w)).coeff j =
      ∑ i ∈ range (j+1), G.coeff i * phi α f (β^(w-j+i)) := by
  rw [low_coeff,ite_eq_left h,mul_coeff_range]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  rw [seq_coeff,ite_eq_left (show j-i ≤ w by omega),show w-(j-i) = w-j+i by omega]
theorem low_seq_short (hf : Vanish α β f d w) (hF : aevalAeval α β F = 0)
    (hy : F.natDegree ≤ j) (hj : j ≤ w) (hd : total F + w ≤ d + F.natDegree + 1) :
    (low w (F * seq α β f w)).coeff j = 0 := by
  rw [low_seq_coeff _ hj]
  have h : ∀ i ∈ range (j+1), F.coeff i * phi α f (β^(w-j+i)) =
      phi α f (aeval α (F.coeff i) * β^i * β^(w-j)) := by
    intro i hi
    have := mem_range.mp hi
    rw [mul_assoc,← pow_add,add_comm i]
    apply phi_shift_poly
    intro m hm
    have hn : F.coeff i ≠ 0 := by
      intro h
      rw [h,natDegree_zero] at hm
      omega
    have ht := coeff_total_le (le_refl (total F)) hn
    exact hf m _ (by omega) (by omega)
  simp_rw [sum_congr rfl h]
  rw [← map_sum,← sum_mul,← eval_sum (Nat.lt_succ_of_le hy),hF,zero_mul,map_zero]
theorem low_seq_degree (hf : Vanish α β f d w) (hF : aevalAeval α β F = 0)
    (hy : 0 < F.natDegree) (hd : total F + w ≤ d + F.natDegree + 1) :
    (low w (F * seq α β f w)).natDegree < F.natDegree := by
  suffices (low w (F * seq α β f w)).natDegree ≤ F.natDegree-1 by omega
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rcases le_or_gt j w with hjw|hjw
  · exact low_seq_short hf hF (by omega) hjw hd
  · rw [low_coeff,ite_eq_right hjw.not_ge]
theorem low_seq_eval (hG : aevalAeval α β G = 0) (hg : G.natDegree ≤ w+1)
    (j : ℕ) (f : E →ₗ[k] k) :
    aeval α ((low w (G * seq α β f w)).coeff j) =
      - ∑ l ∈ range (w+2), if j < l then
        aeval α (G.coeff l * phi α f (β^(w+l-j))) else 0 := by
  by_cases hj : j ≤ w
  · let h := fun l => aeval α (G.coeff l * phi α f (β^(w-j+l)))
    have ht : ∑ l ∈ range (w+2), h l = 0 := by
      have hm : ∀ l, h l = aeval α (phi α f (aeval α (G.coeff l) * β^l * β^(w-j))) := by
        intro l
        unfold h
        rw [phi_eval_poly, mul_assoc,←pow_add,add_comm l]
      simp_rw [hm]
      rw [← map_sum,← map_sum,← sum_mul,← eval_sum (Nat.lt_succ_of_le hg),hG,
        zero_mul,map_zero,map_zero]
    rw [low_seq_coeff _ hj,map_sum]
    apply eq_neg_of_add_eq_zero_left
    change (∑ l ∈ range (j+1), h l) + _ = 0
    have hsub : range (j+1) = (range (w+2)).filter (fun i => ¬j < i) := by
      ext i
      simp only [mem_range,mem_filter]
      omega
    rw [hsub,sum_filter,← sum_add_distrib]
    apply Eq.trans _ ht
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : j < i
    · rw [ite_eq_right (not_not.mpr hi),ite_eq_left hi,zero_add]
      unfold h
      rw [show w+i-j = w-j+i by omega]
    · rw [ite_eq_left hi,ite_eq_right hi,add_zero]
  · rw [low_coeff,ite_eq_right hj,map_zero]
    symm
    rw [neg_eq_zero]
    refine sum_eq_zero fun i hi => ?_
    have := mem_range.mp hi
    exact ite_eq_right (by omega)
end Iris71.Plane
end
end

/- IrisPlaneCommutator -/
section
noncomputable section
open Polynomial Finset
open scoped Polynomial.Bivariate
namespace Iris71.Plane
variable {k E : Type*} [Field k] [Field E] [Algebra k E]
variable {α β : E} {f : E →ₗ[k] k} {d w j : ℕ} {G F : k[X][Y]}
theorem bounded_mul_coeff (hg : G.natDegree ≤ w+1) (hj : w+1 ≤ j) (F : k[X][Y]) :
    (G*F).coeff j = ∑ i ∈ range (w+2), G.coeff i * F.coeff (j-i) := by
  rw [mul_coeff_range]
  symm
  apply sum_subset (range_mono (show w+2 ≤ j+1 by omega))
  intro i hi h
  have hw := mt mem_range.mpr h
  rw [coeff_eq_zero_of_natDegree_lt (show G.natDegree < i by omega),zero_mul]
def tailTerm (α β : E) (f : E →ₗ[k] k) (w j : ℕ)
    (G F : k[X][Y]) (i l : ℕ) : E :=
  if j < i+l then
    aeval α (G.coeff i * F.coeff l * phi α f (β^(w+(i+l)-j))) else 0
theorem tailTerm_symm (α β : E) (f : E →ₗ[k] k) (w j : ℕ)
    (G F : k[X][Y]) (i l : ℕ) :
    tailTerm α β f w j G F i l = tailTerm α β f w j F G l i := by
  unfold tailTerm
  rw [add_comm i,mul_comm (G.coeff i)]
theorem product_eval_tail (hF : aevalAeval α β F = 0) (hf : F.natDegree ≤ w+1)
    (hg : G.natDegree ≤ w+1) (hj : w+1 ≤ j) (f : E →ₗ[k] k) :
    aeval α ((G*low w (F*seq α β f w)).coeff j) =
      -∑ i ∈ range (w+2), ∑ l ∈ range (w+2), tailTerm α β f w j G F i l := by
  rw [bounded_mul_coeff hg hj,map_sum,← sum_neg_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [map_mul,low_seq_eval hF hf,mul_neg,mul_sum]
  congr 1
  refine sum_congr rfl fun l hl => ?_
  have := mem_range.mp hi
  have h : j-i < l ↔ j < i+l := by omega
  unfold tailTerm
  rw [if_congr h rfl rfl]
  split
  · rw [← map_mul,← mul_assoc,show w+l-(j-i) = w+(i+l)-j by omega]
  · simp
theorem comm_eval_zero (hF : aevalAeval α β F = 0) (hf : F.natDegree ≤ w+1)
    (hG : aevalAeval α β G = 0) (hg : G.natDegree ≤ w+1) (j : ℕ) (f : E →ₗ[k] k) :
    aeval α ((comm w (seq α β f w) F G).coeff j) = 0 := by
  rcases le_or_gt j w with hj|hj
  · rw [comm_low hj,map_zero]
  rw [comm_apply,coeff_sub,map_sub,product_eval_tail hF hf hg hj,
    product_eval_tail hG hg hf hj,sum_comm,sub_eq_zero]
  simp_rw [tailTerm_symm α β f w j G F]
theorem comm_dvd (hF : aevalAeval α β F = 0) (hf : F.natDegree ≤ w+1)
    (hG : aevalAeval α β G = 0) (hg : G.natDegree ≤ w+1) (j : ℕ) (f : E →ₗ[k] k) :
    minpoly k α ∣ (comm w (seq α β f w) F G).coeff j :=
  minpoly.dvd k α (comm_eval_zero hF hf hG hg j f)
theorem comm_kernel {S : k[X][Y]} (hF : Prime F)
    (hne : low w (F*S) ≠ 0) (hdeg : (low w (F*S)).natDegree < F.natDegree)
    (hz : comm w S F G = 0) : F ∣ G := by
  rw [comm_apply,sub_eq_zero] at hz
  have hdiv : F ∣ G * low w (F*S) := ⟨_,hz⟩
  exact (hF.dvd_or_dvd hdiv).resolve_right fun h => hdeg.not_ge (natDegree_le_of_dvd h hne)
end Iris71.Plane
end
end

/- IrisPlaneRead -/
section
noncomputable section
open Polynomial Finset
open scoped Polynomial.Bivariate
namespace Iris71.Plane
variable {k : Type*} [Field k] {F G Q : k[X][Y]} {A : k[X]} {w d x y : ℕ}
theorem sample_divisible (hlow : ∀ j ≤ w, Q.coeff j = 0)
    (hhigh : Q.natDegree ≤ w+y) (hdiv : ∀ j, A ∣ Q.coeff j)
    (ht : total Q ≤ d+A.natDegree+(w+1))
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
  have hsum := coeff_total_le ht hn
  have hzero := sample_zero (i := (Q.coeff j).natDegree-A.natDegree)
    (j := j-(w+1)) hz (by omega) (by omega)
  rw [Nat.add_sub_of_le (show w+1 ≤ j by omega),Nat.add_sub_of_le hi,coeff_natDegree] at hzero
  exact leadingCoeff_ne_zero.mpr hn hzero
theorem sample_multiple (hF : F ≠ 0) (hdiv : F ∣ G)
    (hB : Box G d w)
    (hz : sample (d-total F) (w-F.natDegree) F.leadingCoeff.natDegree F.natDegree G = 0) :
    G = 0 := by
  obtain ⟨H,rfl⟩ := hdiv
  by_cases hH : H = 0
  · simp [hH]
  obtain ⟨hd,hw⟩ := hB
  rw [total_mul hF hH] at hd
  rw [natDegree_mul hF hH] at hw
  have ht := coeff_total_le (le_refl (total H)) (show H.coeff H.natDegree ≠ 0 by rw [coeff_natDegree];exact leadingCoeff_ne_zero.mpr hH)
  rw [coeff_natDegree] at ht
  have hzero := sample_zero (i := H.leadingCoeff.natDegree) (j := H.natDegree)
    hz (by omega) (by omega)
  rw [coeff_mul_degree_add_degree,coeff_mul_degree_add_degree] at hzero
  exact False.elim (mul_ne_zero
    (leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hF))
    (leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hH)) hzero)
def large (d w x y : ℕ) := d + w + x + y + 4
def narrow (w x y : ℕ) := w + 2*x + y + 1
theorem shape_difference {n : ℕ} (hy : 0 < y) (hw : y ≤ w+1)
    (h : (shape (large d w x y) (w+1)).card ≤ n +
      ((shape (large d w x y - x) (w+1-y)).card + (shape (narrow w x y) (y-1)).card)) :
    d*y + w*(x-y) + y^2 + 2*x + y ≤ n + 2*x*y + w*(y-x) := by
  have h₁ := shape_card (d := large d w x y) (w := w+1) (by unfold large; omega)
  have h₂ := shape_card (d := large d w x y - x) (w := w+1-y) (by unfold large; omega)
  have h₃ := shape_card (d := narrow w x y) (w := y-1) (by unfold narrow; omega)
  have h₄ : (x-y) + y = (y-x) + x := by omega
  have h₅ := congrArg (w * ·) h₄
  have h₆ := Nat.sub_add_cancel hw
  have h₇ := Nat.sub_add_cancel (show 1 ≤ y by omega)
  have h₈ := Nat.sub_add_cancel (show x ≤ large d w x y by unfold large; omega)
  zify at h h₁ h₂ h₃ h₅ h₆ h₇ h₈ ⊢
  have he := sub_eq_of_eq_add (show ((w:ℤ)+1) = ↑(w+1-y) + (y:ℤ) by linarith only [h₆])
  rw [← he] at h₂
  have he' := sub_eq_of_eq_add (show (y:ℤ) = ↑(y-1) + (1:ℤ) by linarith only [h₇])
  rw [← he'] at h₃
  have he'' := sub_eq_of_eq_add (show (large d w x y:ℤ) = ↑(large d w x y - x) + (x:ℤ) by linarith only [h₈])
  rw [← he''] at h₂
  unfold large narrow at *
  push_cast at *
  linarith only [h,h₁,h₂,h₃,h₅]
end Iris71.Plane
end
end

/- IrisPlaneRank -/
section
noncomputable section
open Polynomial Finset Module
open scoped Polynomial.Bivariate
namespace Iris71.Plane
variable {k E : Type*} [Field k] [Field E] [Algebra k E]
variable {α β : E} {f : E →ₗ[k] k} {F : k[X][Y]} {d w : ℕ}
def reading (α β : E) (f : E →ₗ[k] k) (F : k[X][Y]) (d w : ℕ) :=
  let x := total F
  let y := F.natDegree
  let U := sample (large d w x y - x) (w+1-y) F.leadingCoeff.natDegree y (k := k)
  let V := sample (narrow w x y) (y-1) (minpoly k α).natDegree (w+1) (k := k)
  ((aevalAeval α β).toLinearMap.prod (U.prod (V.comp (comm w (seq α β f w) F)))).comp
    (build (large d w x y) (w+1))
theorem reading_injective (hp : Prime F) (h₀ : F.coeff 0 ≠ 0)
    (hF : aevalAeval α β F = 0)
    (hy : 0 < F.natDegree) (hw : F.natDegree ≤ w+1)
    (hd : total F + w ≤ d + F.natDegree + 1)
    (hf : Vanish α β f d w) (hs : seq α β f w ≠ 0) :
    Function.Injective (reading α β f F d w) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro c hc
  let x := total F
  let y := F.natDegree
  let m := large d w x y
  let G := build m (w+1) c
  let Q := comm w (seq α β f w) F G
  have hval : aevalAeval α β G = 0 := congrArg Prod.fst hc
  have hlead : sample (m-x) (w+1-y) F.leadingCoeff.natDegree y G = 0 :=
    congrArg (fun v => v.2.1) hc
  have hslice : sample (narrow w x y) (y-1) (minpoly k α).natDegree (w+1) Q = 0 :=
    congrArg (fun v => v.2.2) hc
  have hb : Box G m (w+1) := build_box c
  have hl := low_seq_degree hf hF hy hd
  have hv : Q.natDegree ≤ w+y := comm_vertical rfl hb.2 hl
  have hq : total Q ≤ narrow w x y + (minpoly k α).natDegree + (w+1) := by
    have hq₀ : total Q ≤ total G + x + total (seq α β f w) := comm_total _ _ _ _
    have h₁ := seq_bound hf hs
    have h₂ : total G ≤ large d w x y := hb.1
    unfold narrow
    unfold large at h₂
    omega
  have hz : Q = 0 := sample_divisible (fun _ hj => comm_low hj _ _ _) hv
    (fun j => comm_dvd hF hw hval hb.2 j f) hq hslice
  have hne := low_mul_ne h₀ hs (seq_degree α β f w)
  have hg := comm_kernel hp hne hl hz
  exact build_zero (sample_multiple hp.ne_zero hg hb hlead)
theorem functional_bound [FiniteDimensional k E] (hp : Prime F) (h₀ : F.coeff 0 ≠ 0)
    (hF : aevalAeval α β F = 0)
    (hy : 0 < F.natDegree) (hw : F.natDegree ≤ w+1)
    (hd : total F + w ≤ d + F.natDegree + 1)
    (hf : Vanish α β f d w) {i j : ℕ} (hj : j ≤ w) (hne : f (α^i*β^j) ≠ 0) :
    d*F.natDegree + w*(total F-F.natDegree) + F.natDegree^2 + 2*total F + F.natDegree
      ≤ finrank k E + 2*total F*F.natDegree := by
  have hα := Algebra.IsIntegral.isIntegral (R := k) α
  have hs := seq_nonzero hα hj hne
  have hi := reading_injective hp h₀ hF hy hw hd hf hs
  have h := LinearMap.finrank_le_finrank_of_injective hi
  simp only [finrank_fintype_fun_eq_card,finrank_prod,Fintype.card_coe] at h
  have hx := shape_difference hy hw h
  rw [Nat.sub_eq_zero_of_le (vertical_le_total F), mul_zero, add_zero] at hx
  exact hx
end Iris71.Plane
end
end

/- IrisPlaneSpan -/
section
set_option maxHeartbeats 1250000
noncomputable section
open Polynomial Finset Module
open scoped Polynomial.Bivariate
namespace Iris71.Plane
variable {k E : Type*} [Field k] [Field E] [Algebra k E]
variable {α β : E} {f : E →ₗ[k] k} {F : k[X][Y]} {d w : ℕ}
theorem eval_surjective (h : Algebra.adjoin k ({α,β} : Set E) = ⊤) :
    Function.Surjective (aevalAeval α β : k[X][Y] →ₐ[k] E) := by
  apply (AlgHom.range_eq_top _).mp
  apply top_unique
  rw [← h]
  apply Algebra.adjoin_le
  intro x hx
  rcases hx with rfl|hx
  · exact ⟨C Polynomial.X,aevalAeval_X _ _⟩
  · rw [Set.mem_singleton_iff] at hx
    subst x
    exact ⟨Polynomial.X,aevalAeval_Y _ _⟩
theorem exists_active_coeff (hF : Prime F) (hy : 0 < F.natDegree)
    (hα : IsIntegral k α) :
    ∃ j ≤ F.natDegree, aeval α (F.coeff j) ≠ 0 := by
  by_contra! h
  have hd : C (minpoly k α) ∣ F := by
    apply (C_dvd_iff_dvd_coeff _ _).mpr
    intro i
    rcases le_or_gt i F.natDegree with hi|hi
    · exact minpoly.dvd _ _ (h _ hi)
    · rw [coeff_eq_zero_of_natDegree_lt hi]
      exact dvd_zero _
  obtain ⟨P,hp⟩ := hd
  rcases hF.irreducible.isUnit_or_isUnit hp with hu|hu
  · exact (minpoly.irreducible hα).not_isUnit (Polynomial.isUnit_C.mp hu)
  · have hl := natDegree_mul_le (p := C (minpoly k α)) (q := P)
    rw [← hp,natDegree_C,natDegree_eq_zero_of_isUnit hu] at hl
    omega
variable [FiniteDimensional k E]
theorem inverse_eval (α : E) (p : k[X]) :
    ∃ q : k[X], aeval α q = (aeval α p)⁻¹ := by
  have h := Algebra.IsIntegral.isIntegral (R := k) (aeval α p)
  have hsub : Algebra.adjoin k ({aeval α p} : Set E) ≤ (aeval (R := k) α).range :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr ⟨p,rfl⟩)
  exact hsub h.inv_mem_adjoin
theorem zero_functional (hp : Prime F) (hF : aevalAeval α β F = 0)
    (hy : 0 < F.natDegree) (hw : F.natDegree ≤ w+1)
    (hgen : Algebra.adjoin k ({α,β} : Set E) = ⊤)
    (hz : ∀ i j : ℕ, j ≤ w → f (α^i*β^j) = 0) : f = 0 := by
  classical
  let I := (range (F.natDegree+1)).filter fun j => aeval α (F.coeff j) ≠ 0
  have hI : I.Nonempty := by
    obtain ⟨j,hj,h⟩ := exists_active_coeff hp hy
      (Algebra.IsIntegral.isIntegral (R := k) α)
    exact ⟨j,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hj),h⟩⟩
  let m := I.max' hI
  have hm := mem_filter.mp (I.max'_mem hI)
  have hm' : m ≤ w+1 := (Nat.le_of_lt_succ (mem_range.mp hm.1)).trans hw
  have hne : aeval α (F.coeff m) ≠ 0 := hm.2
  obtain ⟨q,hq⟩ := inverse_eval α (F.coeff m)
  have hall : ∀ j : ℕ, ∀ p : k[X], f (aeval α p * β^j) = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro p
      rcases le_or_gt j w with hj|hj
      · rw [aeval_eq_sum_range,sum_mul,map_sum]
        refine sum_eq_zero fun i _ => ?_
        rw [smul_mul_assoc,map_smul,hz _ _ hj,smul_zero]
      let c := aeval α (p*q) * β^(j-m)
      have hsum := congrArg (fun x => f (x*c)) hF
      simp only [eval_sum (Nat.lt_succ_self F.natDegree),sum_mul,map_sum,zero_mul,map_zero] at hsum
      rw [sum_eq_single_of_mem m hm.1] at hsum
      · have heq : aeval α (F.coeff m) * β^m * c = aeval α p * β^j := by
          unfold c
          rw [map_mul,hq]
          calc
            _ = (aeval α (F.coeff m) * (aeval α (F.coeff m))⁻¹) *
                aeval α p * β^(j-m+m) := by rw [pow_add]; ring
            _ = _ := by rw [mul_inv_cancel₀ hne,one_mul,Nat.sub_add_cancel (by omega)]
        rwa [heq] at hsum
      · intro i hi him
        rcases lt_or_gt_of_ne him with hlt|hgt
        · have hsmall : i+(j-m) < j := by omega
          convert ih _ hsmall (F.coeff i*(p*q)) using 2
          unfold c
          simp only [map_mul,pow_add]
          ring
        · have h₀ : aeval α (F.coeff i) = 0 := by
            by_contra hi'
            exact hgt.not_ge (le_max' I i (mem_filter.mpr ⟨hi,hi'⟩))
          rw [h₀,zero_mul,zero_mul,map_zero]
  apply LinearMap.ext
  intro x
  obtain ⟨G,rfl⟩ := eval_surjective hgen x
  rw [LinearMap.zero_apply,eval_sum (Nat.lt_succ_self _),map_sum]
  exact sum_eq_zero fun j _ => hall j _
def support (k : Type*) [Field k] [Algebra k E] (α β : E) (d w : ℕ) : Submodule k E :=
  Submodule.span k {v | ∃ i j : ℕ, i+j ≤ d ∧ j ≤ w ∧ v = α^i*β^j}
theorem span_of_constant_ne (hp : Prime F) (h₀ : F.coeff 0 ≠ 0)
    (hF : aevalAeval α β F = 0)
    (hy : 0 < F.natDegree) (hw : F.natDegree ≤ w+1)
    (hd : total F+w ≤ d+F.natDegree+1)
    (hgen : Algebra.adjoin k ({α,β} : Set E) = ⊤)
    (hn : finrank k E + 2*total F*F.natDegree <
      d*F.natDegree + w*(total F-F.natDegree) + F.natDegree^2 + 2*total F + F.natDegree) :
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
end Iris71.Plane
end
end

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
end Twice
