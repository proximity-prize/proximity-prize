import ProximityPrize.SubmissionLower.Finish14Joint

/-! Arithmetic for a partition of the seed slots by contact width. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000

namespace RelaySum66
open Finset
open scoped BigOperators

abbrev Table := List (ℕ × ℕ)
def blocks (w : ℕ) := (w+1337)/1338
def slots (b : ℕ) : Table → ℕ → ℕ → ℕ
  | [], y, k => y+1-(blocks b+k)
  | (x,a)::T, y, k => (y-x) + if k < blocks (a-b) then slots b T x k else 0

def Excludes (E : ℕ → ℕ → Prop) : Table → Prop
  | [] => True
  | (x,a)::T => (¬ E x a) ∧ Excludes E T

theorem excluded_cons {E : ℕ → ℕ → Prop} {x a : ℕ} {T : Table}
    (h : ¬E x a) (t : Excludes E T) : Excludes E ((x,a)::T) := And.intro h t

theorem slots_le {E : ℕ → ℕ → Prop} {T : Table} {y k b m : ℕ}
    (used : Excludes E T) (cap : m ≤ y) (low : b+1338*k ≤ 1338*m)
    (hit : ∀ x a, m ≤ x → a ≤ b+1338*k → E x a) :
    y+1-m ≤ slots b T y k := by
  induction T generalizing y with
  | nil => simp only [slots,blocks]; omega
  | cons p T ih =>
    rcases p with ⟨x,a⟩
    change (¬ E x a) ∧ Excludes E T at used
    rw [slots]
    by_cases hm : m ≤ x
    · have h : b+1338*k < a := Nat.lt_of_not_ge (fun ha => used.1 (hit x a hm ha))
      rw [if_pos (show k < blocks (a-b) by unfold blocks; omega)]
      have := ih used.2 hm
      omega
    · omega

def weight (flat : Bool) (k : ℕ) := if flat then 1 else (1135-k)^2
def s2 (n : ℕ) := n*(n+1)*(2*n+1)/6
def s3 (n : ℕ) := (n*(n+1))^2/4
private theorem square_id (n : ℕ) :
    6 * (∑ i ∈ range n, (i+1)^2) = n*(n+1)*(2*n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, Nat.mul_add, ih]
    ring
private theorem cube_id (n : ℕ) :
    4 * (∑ i ∈ range n, (i+1)^3) = (n*(n+1))^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, Nat.mul_add, ih]
    ring

private theorem reverse_slice (p n : ℕ) (hn : n ≤ 1135) :
    (∑ i ∈ range n, (1135-i)^p) =
      (∑ i ∈ range 1135, (i+1)^p) - ∑ i ∈ range (1135-n), (i+1)^p := by
  have h := sum_range_add (fun i : ℕ => (i+1)^p) (1135-n) n
  rw [Nat.sub_add_cancel hn] at h
  rw [h, Nat.add_sub_cancel_left]
  rw [← sum_range_reflect (fun i : ℕ => (1135-i)^p) n]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  exact congrArg (· ^ p) (by omega)

def count (flat : Bool) (n : ℕ) :=
  if flat then n else s2 1135 - s2 (1135-n)
def index (flat : Bool) (n : ℕ) :=
  if flat then n*(n-1)/2 else 1135 * count false n - (s3 1135 - s3 (1135-n))

theorem count_eq (flat : Bool) (n : ℕ) (hn : flat = true ∨ n ≤ 1135) :
    count flat n = ∑ k ∈ range n, weight flat k := by
  cases flat with
  | true => simp [count,weight]
  | false =>
    have h : n ≤ 1135 := hn.resolve_left (by decide)
    simp only [count, weight, Bool.false_eq_true, if_false]
    rw [reverse_slice 2 n h]
    have eq (v : ℕ) : s2 v = ∑ i ∈ range v, (i+1)^2 := by
      unfold s2
      rw [← square_id]
      omega
    rw [eq,eq]

theorem index_eq (flat : Bool) (n : ℕ) (hn : flat = true ∨ n ≤ 1135) :
    index flat n = ∑ k ∈ range n, k * weight flat k := by
  cases flat with
  | true => simp [index,weight,Finset.sum_range_id]
  | false =>
    have h : n ≤ 1135 := hn.resolve_left (by decide)
    have eq (v : ℕ) : s3 v = ∑ i ∈ range v, (i+1)^3 := by
      unfold s3
      rw [← cube_id]
      omega
    simp only [index, Bool.false_eq_true, if_false]
    rw [eq,eq,← reverse_slice 3 n h,count_eq _ _ hn, mul_sum]
    have he : (∑ k ∈ range n, 1135 * weight false k) =
        (∑ k ∈ range n, k * weight false k) + ∑ k ∈ range n, (1135-k)^3 := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i hi => ?_
      have : i ≤ 1135 := (mem_range.mp hi).le.trans h
      change 1135 * (1135-i)^2 = i*(1135-i)^2 + (1135-i)^3
      calc
        _ = (i+(1135-i))*(1135-i)^2 := by rw [Nat.add_sub_of_le this]
        _ = _ := by ring
    rw [he, Nat.add_sub_cancel]

def total (flat : Bool) (b : ℕ) : Table → ℕ → ℕ → ℕ
  | [], y, n =>
    let z := y+1-blocks b
    let v := min n z
    z * count flat v - index flat v
  | (x,a)::T, y, n =>
    (y-x)*count flat n + total flat b T x (min n (blocks (a-b)))

private theorem truncate (f : ℕ → ℕ) (n m : ℕ) (hf : ∀ i, m ≤ i → f i = 0) :
    (∑ i ∈ range n, f i) = ∑ i ∈ range (min n m), f i := by
  symm
  apply sum_subset (range_mono (min_le_left _ _))
  intro i hi nh
  have := mem_range.mp hi
  have hn : ¬ i < min n m := fun h => nh (mem_range.mpr h)
  exact hf i (by omega)

theorem total_eq (flat : Bool) (b : ℕ) (T : Table) (y n : ℕ)
    (hn : flat = true ∨ n ≤ 1135) :
    total flat b T y n = ∑ k ∈ range n, slots b T y k * weight flat k := by
  induction T generalizing y n with
  | nil =>
    let z := y+1-blocks b
    have hd : flat = true ∨ min n z ≤ 1135 := hn.imp_right (fun h => (min_le_left _ _).trans h)
    have he : z * (∑ k ∈ range (min n z), weight flat k) =
        (∑ k ∈ range (min n z), slots b [] y k * weight flat k) +
          ∑ k ∈ range (min n z), k * weight flat k := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i hi => ?_
      have : i < z := lt_of_lt_of_le (mem_range.mp hi) (min_le_right _ _)
      rw [← add_mul]
      exact congrArg (· * weight flat i) (by simp only [slots]; unfold z at *; omega)
    change z * count flat (min n z) - index flat (min n z) = _
    rw [count_eq _ _ hd, index_eq _ _ hd, he, Nat.add_sub_cancel]
    symm
    apply truncate
    intro i hi
    rw [show slots b [] y i = 0 by simp only [slots]; unfold z at hi; omega, zero_mul]
  | cons p T ih =>
    rcases p with ⟨x,a⟩
    let m := blocks (a-b)
    have hd : flat = true ∨ min n m ≤ 1135 := hn.imp_right (fun h => (min_le_left _ _).trans h)
    rw [total, count_eq _ _ hn, ih _ _ hd, mul_sum]
    simp only [slots,add_mul,sum_add_distrib]
    congr 1
    symm
    rw [truncate (fun k => (if k < m then slots b T x k else 0) * weight flat k)
      n m (fun i hi => by rw [if_neg (Nat.not_lt.mpr hi),zero_mul])]
    apply sum_congr rfl
    intro i hi
    rw [if_pos (lt_of_lt_of_le (mem_range.mp hi) (min_le_right _ _))]

end RelaySum66
