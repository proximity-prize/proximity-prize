import ProximityPrize.SubmissionLower.SliceScore7049
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false

namespace Koala7000.Plucker.Sliced
open Finset
open scoped BigOperators
noncomputable section

/-- Ramps for summing the column and row counts. -/
def ramp : ℕ → ℕ
  | 0 => 0
  | n+1 => ramp n + (n+1)

def ark : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | n+2 => ark n + n

def crest (n : ℕ) := ramp n + ark n

lemma T_step (n : ℕ) : ramp (n-1) + n = ramp n := by
  cases n <;> simp [ramp]

lemma Z_step (n : ℕ) : ark (n-2) + (n-2) = ark n := by
  match n with
  | 0 | 1 | _+2 => simp [ark]

lemma T_sum (m n : ℕ) :
    (∑ a ∈ range n, (m-a)) + ramp (m-n) = ramp m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ← Nat.sub_sub]
    have h := T_step (m-n)
    omega

lemma Z_sum (m n : ℕ) :
    (∑ a ∈ range n, (m-2*a)) + ark (m+2-2*n) = ark (m+2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, Nat.mul_succ, ← Nat.sub_sub]
    have h := Z_step (m+2-2*n)
    rw [show m+2-2*n-2 = m-2*n by omega] at h ⊢
    omega

lemma rowLower (m g t : ℕ) :
    (∑ a ∈ range (g+1), min (t+1+a) (m-a)) + ramp (m-g-1) + ark (m-t-1+2) =
      ramp m + ark (m-t-1-2*g) := by
  have h : (∑ a ∈ range (g+1), min (t+1+a) (m-a)) +
      (∑ a ∈ range (g+1), (m-t-1-2*a)) = ∑ a ∈ range (g+1), (m-a) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun a _ => by omega
  have e := T_sum m (g+1)
  have f := Z_sum (m-t-1) (g+1)
  rw [show m-(g+1)=m-g-1 by omega] at e
  rw [show m-t-1+2-2*(g+1) = m-t-1-2*g by omega] at f
  omega

lemma rowUpper (m t : ℕ) (hm : m ≤ 2*t+2) :
    (∑ j ∈ range t, min (t-j) (m-2-2*j)) + ramp (m-t-1-1) = ark m := by
  have h : (∑ j ∈ range t, min (t-j) (m-2-2*j)) +
      (∑ j ∈ range t, (m-t-1-1-j)) = ∑ j ∈ range t, (m-2-2*j) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    omega
  have f := Z_sum (m-2) t
  have e := T_sum (m-t-1-1) t
  rw [show m-t-1-1-t=0 by omega, ramp, add_zero] at e
  have hz : ∀ n, n ≤ 2 → ark n = 0 := by
    intro n h
    interval_cases n <;> rfl
  rw [hz _ (by omega), add_zero] at f
  have : ark (m-2+2) = ark m := by
    by_cases ht : 2 ≤ m
    · rw [Nat.sub_add_cancel ht]
    · rw [hz _ (by omega), hz _ (by omega)]
  omega

lemma row_identity (w L g q k b : ℕ) (hb : b+k = w+L) (hq : 3*g+b ≤ 3*q+2) :
    rCount w L g q k + ramp (b-1-q) + crest (b+2*g-1-2*q) =
      crest (b+g-q) + ark (b-1-2*q) := by
  let m := b+g-q
  let t := q-g
  have hg : g ≤ q := by omega
  let r (j : ℕ) := min (q+1-j) (w+L+3*min j g-(q+k+2*j))
  have hc : rCount w L g q k = ∑ j ∈ range (q+1), r j := by
    unfold rCount
    rw [card_filter, sum_product_right]
    apply sum_congr rfl
    intro j hj
    rw [← card_filter]
    have hf : (range (q+1)).filter (fun y => y+j ≤ q ∧ y+q+k+2*j < w+L+3*min j g) =
        range (r j) := by
      ext y
      simp only [mem_filter, mem_range, r]
      omega
    rw [hf, card_range]
  have splitR : (∑ j ∈ range (q+1), r j) =
      (∑ a ∈ range (g+1), min (t+1+a) (m-a)) +
      (∑ j ∈ range t, min (t-j) (m-2-2*j)) := by
    rw [show q+1 = g+1+t by omega, sum_range_add, ← sum_range_reflect r (g+1)]
    congr 1
    · refine sum_congr rfl ?_
      intro a ha
      rw [mem_range] at ha
      unfold r t m
      omega
    · refine sum_congr rfl ?_
      intro j hj
      unfold r t m
      omega
  rw [hc, splitR, show b-1-q=m-g-1 by omega, show b+2*g-1-2*q=m-t-1 by omega,
    show b-1-2*q=m-t-1-2*g by omega]
  change _ = crest m + _
  have hl := rowLower m g t
  have hu := rowUpper m t (by omega)
  have ht := T_step (m-t-1)
  rw [ark] at hl
  unfold crest
  omega

def column (B v a : ℕ) := min (min (a+1) v) (B-a)

lemma column_slope (B v a : ℕ) (hv : 2*v ≤ B+1) :
    column B v a + (a+1-v) + (a+1-(B+1-v)) = (a+1) + (a+1-(B+1)) := by
  unfold column
  omega

lemma front (s n : ℕ) :
    ∑ a ∈ range n, (a+1-s) = ramp (n-s) := by
  induction n with
  | zero => simp [ramp]
  | succ n ih =>
    rw [sum_range_succ, ih, show n-s = n+1-s-1 by omega]
    exact T_step _

lemma column_identity (w u L q k b B v : ℕ)
    (hb : b+k = w+L) (hk : w ≤ k) (hB : B = min (w+1) b)
    (hv : v = min (u+1) ((B+1)/2)) :
    cCount w w u L q k + ramp (q+1-v) + ramp (q+1-(B+1-v)) = ramp (q+1) + ramp (q+1-(B+1)) := by
  have he : cCount w w u L q k = ∑ a ∈ range (q+1), column B v a := by
    have hg : cCount w w u L q k = ∑ a ∈ range (min q w + 1), column B v a := by
      unfold cCount
      rw [card_filter, sum_product]
      apply sum_congr rfl
      intro a _
      rw [← card_filter]
      have hf : (range (u+1)).filter (fun i => i ≤ a ∧ a+i ≤ w ∧ w ≤ k+a+i ∧ k+a+i < w+L)
          = range (column B v a) := by
        ext i
        simp only [mem_filter, mem_range, column]
        omega
      rw [hf,card_range]
    rw [hg]
    apply sum_subset (range_mono (by omega))
    intro a ha hn
    simp only [mem_range] at ha hn
    unfold column
    omega
  rw [he, ← front, ← front, ← front, show ramp (q+1) = ∑ a ∈ range (q+1), (a+1-0) by rw [front, Nat.sub_zero],
    ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun a _ => column_slope B v a (by omega)

def mass (c : ℕ → ℕ) (x l r : ℕ) : ℕ := ∑ q ∈ Finset.Ico l r, (x-q) * c q

lemma mass_range (c : ℕ → ℕ) (x n : ℕ) :
    mass c x 0 n = ∑ q ∈ range n, (x-q) * c q := by
  rw [mass, Nat.Ico_zero_eq_range]

lemma mass_add (c : ℕ → ℕ) (x l r s : ℕ) (hl : l ≤ r) (hr : r ≤ s) :
    mass c x l r + mass c x r s = mass c x l s := by
  exact Finset.sum_Ico_consecutive _ hl hr

lemma mass_scale (c : ℕ → ℕ) (x l r a : ℕ) :
    mass (fun q => a * c q) x l r = a * mass c x l r := by
  simp only [mass, mul_sum, mul_left_comm]

lemma mass_pair (c f : ℕ → ℕ) (x l r : ℕ) :
    mass (fun q => c q + f q) x l r = mass c x l r + mass f x l r := by
  simp only [mass, Nat.mul_add,sum_add_distrib]

lemma mass_succ (c : ℕ → ℕ) (x l r : ℕ) (h : l ≤ r) :
    mass c x l (r+1) = mass c x l r + (x-r) * c r := by
  rw [← mass_add c x l r (r+1) h (Nat.le_succ r)]
  simp [mass]

lemma greedy_lower_go (c : ℕ → ℕ) (j m : ℕ) :
    ∀ q z, z ≤ ∑ i ∈ range m, c (q+i) →
      j*z ≤ greedyFillGo c m q z + (∑ i ∈ range m, (j-(q+i))*c (q+i)) := by
  induction m with
  | zero =>
    intro q z h
    simp at h
    simp [h]
  | succ m ih =>
    intro q z h
    rw [sum_range_succ', Nat.add_zero] at h
    rw [greedyFillGo, sum_range_succ', Nat.add_zero]
    let t := min z (c q)
    have hh : z-t ≤ ∑ i ∈ range m, c (q+1+i) := by
      have he : (∑ i ∈ range m, c (q+(i+1))) = (∑ i ∈ range m, c (q+1+i)) := by
        exact sum_congr rfl fun i _ => by rw [show q+(i+1)=q+1+i by omega]
      rw [he] at h
      unfold t
      omega
    have he : (∑ i ∈ range m, (j-(q+(i+1)))*c (q+(i+1))) =
        (∑ i ∈ range m, (j-(q+1+i))*c (q+1+i)) := by
      exact sum_congr rfl fun i _ => by rw [show q+(i+1)=q+1+i by omega]
    rw [he]
    have hstep : j*t ≤ q*t + (j-q)*c q := by
      calc
        j*t ≤ (q+(j-q))*t := Nat.mul_le_mul_right _ (by omega)
        _ ≤ _ := by rw [add_mul]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (min_le_right ..)) _
    have hsum : j*z = j*t + j*(z-t) := by
      rw [← mul_add, Nat.add_sub_of_le (show t ≤ z from min_le_left ..)]
    have hint := ih (q+1) (z-t) hh
    simp only [Nat.add_zero]
    unfold t at *
    omega

lemma mass_credit (c : ℕ → ℕ) (x n : ℕ) (hx : n ≤ x) :
    mass c x 0 n + (∑ q ∈ range n, q*c q) = x * ∑ q ∈ range n, c q := by
  rw [mass_range, ← sum_add_distrib, Finset.mul_sum]
  apply sum_congr rfl
  intro q hq
  rw [mem_range] at hq
  rw [← add_mul, Nat.sub_add_cancel (by omega)]

lemma dual_ineq (B L D w t u g k j l n : ℕ) (hn : n = min (D+1) (B+1+j))
    (hj : j ≤ n) (hl : l ≤ n) :
    mass (fun q => cCount w t u L q k) (B+1+j) l n ≤
      best B L D w t u g k + mass (fun q => cCount w t u L q k) j 0 j +
      mass (fun q => rCount w L g q k) (B+1+j) l n := by
  let c q := cCount w t u L q k
  let r q := rCount w L g q k
  let f q := uCount w t u L g q k
  let x := B+1+j
  let d := n-1
  have hd : d+1 = n := by unfold d; omega
  have hx : n ≤ x := by unfold x; omega
  have hsub : mass c x l n ≤ mass f x l n + mass r x l n := by
    rw [← mass_pair]
    apply sum_le_sum
    intro q _
    apply Nat.mul_le_mul_left
    change c q ≤ f q + r q
    unfold f c r uCount
    omega
  have hval : value B L w t u g k d ≤ best B L D w t u g k :=
    Finset.le_sup (f := value B L w t u g k) (Finset.mem_range.mpr (by omega : d < D+1))
  let z := gradeU d w t u L g k
  have hz : z = ∑ i ∈ range n, f i := by unfold z gradeU; rw [hd]
  have hn1 : gradeNum d w t u L g k = ∑ i ∈ range n, i*f i := by unfold gradeNum; rw [hd]
  have hfill : j*z ≤ greedyFill c d z + mass c j 0 j := by
    have hc : z ≤ ∑ i ∈ range n, c (0+i) := by
      rw [hz]
      apply sum_le_sum
      intro q _
      rw [zero_add]
      exact Nat.sub_le _ _
    have he := greedy_lower_go c j n 0 z hc
    simp only [zero_add] at he
    rw [← mass_range, ← mass_add c j 0 j n (Nat.zero_le _) hj] at he
    have hem : mass c j j n = 0 := by
      apply sum_eq_zero
      intro i hi
      rw [Nat.sub_eq_zero_of_le (mem_Ico.mp hi).1, zero_mul]
    rw [hem, add_zero] at he
    rwa [greedyFill, hd]
  have he := mass_credit f x n hx
  rw [← hn1, ← hz, ← mass_add f x 0 l n (Nat.zero_le _) hl] at he
  have hex : x * z = (B+1)*z+j*z := Nat.add_mul _ _ _
  rw [hex] at he
  change (B+1)*z - (gradeNum d w t u L g k - greedyFill c d z) ≤ _ at hval
  have hlow : greedyFill c d z ≤ gradeNum d w t u L g k := greedyFill_le_gradeNum ..
  change mass c x l n ≤ _ + mass c j 0 j + mass r x l n
  omega

end
end Koala7000.Plucker.Sliced
