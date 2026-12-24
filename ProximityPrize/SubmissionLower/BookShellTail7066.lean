import Mathlib

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
namespace Koala7054.Layer.Persistent.Shell
open Finset
open scoped BigOperators

def tail12 (k L : ℕ) : ℕ :=
  (k+1)^2 * (6 * (L-k) * (L-k+1) + k * (k+2))

private lemma sumCut (L n : ℕ) (hn : n ≤ L) :
    2 * (∑ x ∈ range (L+1), (n-x)) = n*(n+1) := by
  induction L generalizing n with
  | zero =>
    have : n = 0 := by omega
    simp [this]
  | succ L ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [sum_range_succ']
      simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, mul_add]
      rw [ih n (by omega)]
      ring

private lemma sumSlice (d n : ℕ) :
    6 * (∑ y ∈ range (n+1), (d+n-y)*(d+n-y+1)) =
      2*(n+1)*(n*n+3*n*d+2*n+3*d*d+3*d) := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    rw [sum_range_succ']
    simp only [Nat.add_succ, Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
    rw [mul_add, ih]
    simp only [Nat.succ_eq_add_one]
    ring

private def slicePrice (k L z : ℕ) :=
  ∑ y ∈ range (2*(k-z)+1), (L-z-y)*(L-z-y+1)

private lemma countSlices (k L : ℕ) (h : 2*k ≤ L) :
    6 * (∑ z ∈ range (k+1), slicePrice k L z) = tail12 k L := by
  induction k generalizing L with
  | zero => simp [slicePrice,tail12]; ring
  | succ k ih =>
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [sum_range_succ', mul_add]
    have step : (∑ z ∈ range (k+1), slicePrice (k+1) (2*(k+1)+d) (z+1)) =
        ∑ z ∈ range (k+1), slicePrice k (2*k+1+d) z := by
      refine sum_congr rfl fun z _ => ?_
      unfold slicePrice
      rw [Nat.add_sub_add_right, show 2*(k+1)+d-(z+1) = 2*k+1+d-z by omega]
    have first : slicePrice (k+1) (2*(k+1)+d) 0 =
        ∑ y ∈ range (2*(k+1)+1), (d+2*(k+1)-y)*(d+2*(k+1)-y+1) := by
      simp only [slicePrice, Nat.sub_zero, Nat.add_comm (2*(k+1)) d]
    rw [step, ih _ (by omega), first, sumSlice]
    unfold tail12
    rw [show 2*k+1+d-k = k+1+d by omega, show 2*(k+1)+d-(k+1) = k+1+d by omega]
    ring

private abbrev Index66 := ℕ × (Σ _ : ℕ, ℕ × ℕ)
private def box66 (A k L : ℕ) : Finset Index66 :=
  range (A+1) ×ˢ ((range (k+1)).sigma fun z => range (2*(k-z)+1) ×ˢ range (L+1))
private def charge66 (L : ℕ) (p : Index66) :=
  L - (p.2.2.2 + p.2.2.1 + p.2.1)

private lemma inBox (A k L : ℕ) (p : Index66) :
    p ∈ box66 A k L ↔ p.1 ≤ A ∧ p.2.2.1 + 2*p.2.1 ≤ 2*k ∧ p.2.2.2 ≤ L := by
  rcases p with ⟨a,z,y,x⟩
  simp only [box66,mem_product,mem_range,mem_sigma]
  omega

private lemma countBox (A k L : ℕ) (h : 2*k ≤ L) :
    12 * (∑ p ∈ box66 A k L, charge66 L p) = (A+1)*tail12 k L := by
  have layer : 12 * (∑ q ∈ (range (k+1)).sigma
      (fun z => range (2*(k-z)+1) ×ˢ range (L+1)), charge66 L (0,q)) = tail12 k L := by
    rw [sum_sigma, ← countSlices k L h, show 12 = 6*2 by rfl, mul_assoc]
    congr 1
    rw [mul_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [sum_product,mul_sum]
    unfold slicePrice
    refine sum_congr rfl fun y _ => ?_
    simp only [charge66, show ∀ x : ℕ, L - (x+y+z) = L-z-y-x from fun x => by omega]
    exact sumCut L (L-z-y) (by omega)
  unfold box66
  rw [sum_product, mul_sum, ← card_range (A+1), ← smul_eq_mul, ← sum_const]
  exact sum_congr (by rw [card_range]) fun a _ => layer

private def index66 (m : Fin 4 →₀ ℕ) : Index66 :=
  (m 3, ⟨m 2,m 1,m 0⟩)

theorem exterior_tail {A u w L : ℕ} (huw : u ≤ w) (hL : 2*w ≤ L)
    (s : Finset (Fin 4 →₀ ℕ))
    (hs : ∀ m ∈ s, m 3 ≤ A ∧ 2*u < m 1 + 2*m 2 ∧ m 1 + 2*m 2 ≤ 2*w) :
    12 * (∑ m ∈ s, (L - (m 0 + m 1 + m 2))) ≤
      (A+1) * (tail12 w L - tail12 u L) := by
  classical
  have sub : box66 A u L ⊆ box66 A w L := by
    intro p hp
    rw [inBox] at hp ⊢
    omega
  let t := s.filter fun m => m 0 ≤ L
  have trunc : (∑ m ∈ s, (L-(m 0+m 1+m 2))) =
      ∑ m ∈ t, (L-(m 0+m 1+m 2)) := by
    symm
    apply sum_subset (filter_subset _ _)
    intro m hm ht
    have hx : L < m 0 := by
      by_contra! h
      exact ht (mem_filter.mpr ⟨hm,h⟩)
    omega
  have inj : Function.Injective index66 := by
    intro m n e
    have h3 : m 3 = n 3 := congrArg (fun p : Index66 => p.1) e
    have h2 : m 2 = n 2 := congrArg (fun p : Index66 => p.2.1) e
    have h1 : m 1 = n 1 := congrArg (fun p : Index66 => p.2.2.1) e
    have h0 : m 0 = n 0 := congrArg (fun p : Index66 => p.2.2.2) e
    ext j
    fin_cases j
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  have bound : (∑ m ∈ t, (L-(m 0+m 1+m 2))) ≤
      ∑ p ∈ box66 A w L \ box66 A u L, charge66 L p := by
    refine sum_le_sum_of_injOn index66 inj.injOn ?_ (fun _ _ => le_rfl) (fun _ _ _ => Nat.zero_le _)
    intro p hp
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hp
    obtain ⟨hx,hy⟩ := mem_filter.mp hm
    obtain ⟨h1,h2,h3⟩ := hs m hx
    simp only [mem_sdiff,inBox,index66]
    omega
  have eq := congrArg (fun n : ℕ => 12*n) (sum_sdiff sub (f := charge66 L))
  rw [mul_add, countBox A u L (by omega), countBox A w L hL] at eq
  rw [trunc, Nat.mul_sub]
  exact (Nat.mul_le_mul_left 12 bound).trans (by omega)
end Koala7054.Layer.Persistent.Shell
