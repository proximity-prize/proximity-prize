import ProximityPrize.SubmissionLower.Jet91Lattice

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 600000
namespace Jet91
open K1_13 (Shape)
open K1_13_6_2_4 (Exponent)
open scoped Pointwise

open Polynomial MvPolynomial
open K1_13 (Geom Row InBox shape indexDegree)
open K1_13_1 (indexDegree_eq)
open K1_13_6 K1_13_6_2 K1_13_6_2_2
open K1_13_6_2_2_1 (topWeight fifthWeight)
noncomputable section
local notation "W" => MvPolynomial.weightedTotalDegree

structure Spec (p : Shape) (g : Row 4) : Prop where
  hb : 2 ≤ p.b
  hj : 6 ≤ p.j
  ht : 2 ≤ p.t
  hg : InBox (shape g) p

def sep (g : Row 4) : Row 5 := lift4 (separant g)
def second (g : Row 4) : Row 5 := MvPolynomial.pderiv 3 (sep g)
def lower (g : Row 4) : Row 5 := lift4 (partialFlow g)
def tailFlow (P : Row 5) : Row 5 :=
  coefficientDerivative5 P +
  ∑ i ∈ (Finset.univ : Finset (Fin 4)).erase 3, MvPolynomial.C (Polynomial.C ((i.val + 1 : ℕ) : Geom)) *
      MvPolynomial.X i.succ * MvPolynomial.pderiv i.castSucc P

def Fits (P : Row 5) (b j t h : ℤ) : Prop :=
  ((W 1 P : ℕ) : ℤ) ≤ b ∧ ((W Fin.val P : ℕ) : ℤ) ≤ j ∧
  ((W topWeight P : ℕ) : ℤ) ≤ t ∧ ((W fifthWeight P : ℕ) : ℤ) ≤ h
private theorem const_mul_bound {n : ℕ} (w : Fin n → ℕ) (a : (Polynomial Geom)) (P : Row n) :
    W w (MvPolynomial.C a * P) ≤ W w P := by
  simpa only [weightedTotalDegree_C, zero_add] using
    weightedTotalDegree_mul_le w (MvPolynomial.C a) P
theorem var_bound {n : ℕ} (w : Fin n → ℕ) (i : Fin n) :
    W w (MvPolynomial.X i : Row n) ≤ w i :=
  mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mp
    (X_mem_restrictWeightedDegree _ _ _ le_rfl)
private theorem coefficient_bound {n : ℕ} (w : Fin n → ℕ) (P : Row n) :
    W w (∑ m ∈ P.support, MvPolynomial.monomial m (derivative (P.coeff m))) ≤ W w P := by
  classical
  apply Finset.sup_mono
  intro m hm
  obtain ⟨j, hj, hmj⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
  have h : j = m := by
    by_contra hne
    exact (MvPolynomial.mem_support_iff.mp hmj)
      (by rw [MvPolynomial.coeff_monomial, ite_eq_right hne])
  exact h ▸ hj
private theorem shift_bound {n : ℕ} (w : Fin n → ℕ) (i j : Fin n) (P : Row n)
    (δ : ℕ) (h : w j ≤ w i + δ) :
    W w (MvPolynomial.X j * pderiv i P) ≤ W w P + δ := by
  apply Finset.sup_le
  intro m hm
  rw [MvPolynomial.mem_support_iff, coeff_X_mul'] at hm
  split_ifs at hm with hj
  · have hn : m - Finsupp.single j 1 + Finsupp.single i 1 ∈ P.support := by
      rw [coeff_pderiv] at hm
      exact MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hm)
    have hw := le_weightedTotalDegree w hn
    have he := Finsupp.weight_sub_single_add (w := w) (Finsupp.mem_support_iff.mp hj)
    rw [map_add, Finsupp.weight_single, one_smul] at hw
    omega
  · exact (hm rfl).elim
private theorem flow_bound {n : ℕ} (w : Fin (n + 1) → ℕ) (δ : ℕ)
    (I : Finset (Fin n)) (hshift : ∀ i ∈ I, w i.succ ≤ w i.castSucc + δ) (P : Row (n + 1))
    {d : ℕ} (hP : W w P ≤ d) :
    W w ((∑ m ∈ P.support, MvPolynomial.monomial m (derivative (P.coeff m))) +
      ∑ i ∈ I, MvPolynomial.C (Polynomial.C ((i.val + 1 : ℕ) : Geom)) *
        MvPolynomial.X i.succ * pderiv i.castSucc P) ≤ d + δ := by
  classical
  apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mp
  apply Submodule.add_mem
  · exact mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mpr
      ((coefficient_bound w P).trans (hP.trans (Nat.le_add_right _ _)))
  · apply Submodule.sum_mem
    intro i hi
    apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mpr
    rw [mul_assoc]
    exact (const_mul_bound w _ _).trans
      ((shift_bound w _ _ P δ (hshift i hi)).trans (Nat.add_le_add_right hP δ))
private theorem lift_weight (w : Fin 5 → ℕ) (P : Row 4) :
    W w (lift4 P) = W (w ∘ Fin.castSucc) P :=
  weightedTotalDegree_rename_of_injective (Fin.castSucc_injective 4)
private theorem separant_bound (w : Fin 5 → ℕ) {g : Row 4} {B : ℕ}
    (hg : W (w ∘ Fin.castSucc) g ≤ B) :
    W w (lift4 (separant g)) ≤ B - w ((3 : Fin 4).castSucc) := by
  rw [lift_weight, separant]
  exact (weightedTotalDegree_pderiv_le_sub _ _ _).trans (Nat.sub_le_sub_right hg _)

theorem Fits.flow {P : Row 5} {b j t h : ℤ} (hp : Fits P b j t h) :
    Fits (fixedFlow P) b (j+1) (t+1) (h+1) := by
  have eb : W 1 (fixedFlow P) ≤ W 1 P + 0 :=
    flow_bound 1 0 Finset.univ (by intro i _; exact le_rfl) P le_rfl
  have ej : W Fin.val (fixedFlow P) ≤ W Fin.val P + 1 :=
    flow_bound Fin.val 1 Finset.univ (by intro i _; exact le_rfl) P le_rfl
  have et : W topWeight (fixedFlow P) ≤ W topWeight P + 1 :=
    flow_bound topWeight 1 Finset.univ (by intro i _; fin_cases i <;> decide) P le_rfl
  have eh : W fifthWeight (fixedFlow P) ≤ W fifthWeight P + 1 :=
    flow_bound fifthWeight 1 Finset.univ (by intro i _; fin_cases i <;> decide) P le_rfl
  unfold Fits at hp ⊢
  omega

theorem Fits.tail {P : Row 5} {b j t h : ℤ} (hp : Fits P b j t h) :
    Fits (tailFlow P) b (j+1) (t+1) h := by
  have eb : W 1 (tailFlow P) ≤ W 1 P + 0 :=
    flow_bound 1 0 ((Finset.univ : Finset (Fin 4)).erase 3) (by intro i _; exact le_rfl) P le_rfl
  have ej : W Fin.val (tailFlow P) ≤ W Fin.val P + 1 :=
    flow_bound Fin.val 1 ((Finset.univ : Finset (Fin 4)).erase 3) (by intro i _; exact le_rfl) P le_rfl
  have et : W topWeight (tailFlow P) ≤ W topWeight P + 1 :=
    flow_bound topWeight 1 ((Finset.univ : Finset (Fin 4)).erase 3) (by intro i _; fin_cases i <;> decide) P le_rfl
  have eh : W fifthWeight (tailFlow P) ≤ W fifthWeight P + 0 :=
    flow_bound fifthWeight 0 ((Finset.univ : Finset (Fin 4)).erase 3) (by intro i hi; fin_cases i <;> first | decide | exact absurd hi (by decide)) P le_rfl
  unfold Fits at hp ⊢
  omega

private theorem dir_bound (w : Fin 5 → ℕ) {i : Fin 5} {P : Row 5}
    (hn : MvPolynomial.pderiv i P ≠ 0) :
    W w (MvPolynomial.pderiv i P) + w i ≤ W w P := by
  have hw : w i ≤ W w P := by
    by_contra ht
    apply hn
    ext m
    rw [coeff_pderiv]
    have hz : P.coeff (m + Finsupp.single i 1) = 0 := by
      by_contra hs
      have hm := le_weightedTotalDegree w (MvPolynomial.mem_support_iff.mpr hs)
      rw [map_add, Finsupp.weight_single, one_smul] at hm
      omega
    simp [hz]
  exact (Nat.add_le_add_right (weightedTotalDegree_pderiv_le_sub _ _ _) _).trans
    (Nat.le_of_eq (Nat.sub_add_cancel hw))

theorem Fits.dir {P : Row 5} {b j t h : ℤ} (hp : Fits P b j t h) {i : Fin 5}
    (hn : MvPolynomial.pderiv i P ≠ 0) :
    Fits (MvPolynomial.pderiv i P) (b-1) (j-i.val) (t-topWeight i) (h-fifthWeight i) := by
  have eb := dir_bound 1 hn
  rw [Pi.one_apply] at eb
  have ej := dir_bound Fin.val hn
  have et := dir_bound topWeight hn
  have eh := dir_bound fifthWeight hn
  unfold Fits at hp ⊢
  omega

theorem Spec.bounds {p : Shape} {g : Row 4} (hs : Spec p g) :
    Fits (sep g) ((p.b : ℤ)-1) ((p.j : ℤ)-3) ((p.t : ℤ)-1) 0 ∧
    Fits (lower g) (p.b : ℤ) ((p.j : ℤ)+1) ((p.t : ℤ)+1) 0 := by
  have hG := hs.hg
  have ht := hs.ht
  have hj := hs.hj
  have hb := hs.hb
  change g.totalDegree ≤ p.b ∧ indexDegree g ≤ p.j ∧
    g.degreeOf 3 ≤ p.t at hG
  have hTotal : MvPolynomial.weightedTotalDegree ((1 : Fin 5 → ℕ) ∘ Fin.castSucc) g ≤ p.b := by
    change MvPolynomial.weightedTotalDegree (1 : Fin 4 → ℕ) g ≤ p.b
    rw [weightedTotalDegree_one]
    exact hG.1
  have hIndex : MvPolynomial.weightedTotalDegree ((Fin.val : Fin 5 → ℕ) ∘ Fin.castSucc) g ≤ p.j := by
    change MvPolynomial.weightedTotalDegree (Fin.val : Fin 4 → ℕ) g ≤ p.j
    rw [← indexDegree_eq]
    exact hG.2.1
  have hTop : MvPolynomial.weightedTotalDegree (topWeight ∘ Fin.castSucc) g ≤ p.t := by
    have hw : topWeight ∘ Fin.castSucc = (Pi.single (3 : Fin 4) 1 : Fin 4 → ℕ) := by
      funext i
      simp [topWeight]
    rw [hw, weightedTotalDegree_piSingle]
    exact hG.2.2
  have hFifth : MvPolynomial.weightedTotalDegree (fifthWeight ∘ Fin.castSucc) g ≤ 0 := by
    have hw : fifthWeight ∘ Fin.castSucc = (0 : Fin 4 → ℕ) := by
      funext i
      change (Pi.single (Fin.last 4) 1 : Fin 5 → ℕ) i.castSucc = 0
      rw [Pi.single_apply, ite_eq_right (Fin.castSucc_ne_last i)]
    rw [hw]
    apply Finset.sup_le
    intro m _
    simp [Finsupp.weight_eq_sum]
  constructor
  · have eb := separant_bound _ hTotal
    have ej := separant_bound _ hIndex
    have et := separant_bound _ hTop
    have eh := separant_bound _ hFifth
    change W 1 (lift4 (separant g)) ≤ p.b-1 at eb
    change W Fin.val (lift4 (separant g)) ≤ p.j-3 at ej
    change W topWeight (lift4 (separant g)) ≤ p.t-1 at et
    change W fifthWeight (lift4 (separant g)) ≤ 0 at eh
    unfold Fits sep
    omega
  · unfold Fits lower
    simp only [lift_weight]
    have eb : W ((1 : Fin 5 → ℕ) ∘ Fin.castSucc) (partialFlow g) ≤ p.b+0 :=
      flow_bound _ 0 Finset.univ (fun _ _ => le_rfl) _ hTotal
    have ej : W ((Fin.val : Fin 5 → ℕ) ∘ Fin.castSucc) (partialFlow g) ≤ p.j+1 :=
      flow_bound _ 1 Finset.univ (fun _ _ => le_rfl) _ hIndex
    have et : W (topWeight ∘ Fin.castSucc) (partialFlow g) ≤ p.t+1 :=
      flow_bound _ 1 Finset.univ (by intro i _; fin_cases i <;> decide) _ hTop
    have eh : W (fifthWeight ∘ Fin.castSucc) (partialFlow g) ≤ 0+0 :=
      flow_bound _ 0 Finset.univ (by intro i _; fin_cases i <;> decide) _ hFifth
    omega

end

end Jet91
