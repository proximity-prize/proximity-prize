import ProximityPrize.SubmissionLower.Ranks85

/-! Average guaranteed seed rebate in the canonical block.
For each grade q, the tests are triples with 2m+j+s < v.
Their total s is at most v/4 times their count. Taking account of
the remaining exponent m improves this to (v+4)/8 for s−m. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Koala6985.Mean
open Finset
noncomputable section

def G (v:ℕ) := ∑ j ∈ range v, (v-j)
def H (v:ℕ) := ∑ j ∈ range v, ∑ s ∈ range (v-j), s
def A (v n:ℕ) := ∑ m ∈ range n, G (v-2*m)
def B (v n:ℕ) := ∑ m ∈ range n, H (v-2*m)
def E (v n:ℕ) := ∑ m ∈ range n, m * G (v-2*m)

private theorem half (v:ℕ) : 2 * G v = v*(v+1) := by
  induction v with
  | zero => simp [G]
  | succ v ih =>
    have h : G (v+1) = G v+(v+1) := by
      unfold G
      rw [sum_range_succ']
      simp
    rw [h,mul_add,ih]
    ring

private theorem indices (v:ℕ) : 2*(∑ s ∈ range (v+1), s) = v*(v+1) := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [sum_range_succ,mul_add,ih]
    ring

private theorem third (v:ℕ) : 3 * H v + G v = v*G v := by
  induction v with
  | zero => simp [G,H]
  | succ v ih =>
    have h : H (v+1) = H v + ∑ s ∈ range (v+1),s := by
      unfold H
      rw [sum_range_succ']
      simp
    rw [h]
    nlinarith only [ih,half v,indices v,half (v+1),
      congrArg (fun t:ℕ => v*t) (half v),congrArg (fun t:ℕ => v*t) (half (v+1))]

private theorem weighted (v n:ℕ) : 3*B v n + A v n + 2*E v n = v*A v n := by
  unfold A B E
  rw [mul_sum,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro m _
  rw [third,←mul_assoc,←add_mul]
  by_cases h:2*m ≤ v
  · rw [Nat.sub_add_cancel h]
  · simp [Nat.sub_eq_zero_of_le (le_of_not_ge h),G]

theorem totals (v n:ℕ) (h:v≤2*n):
    v*(v+1)*(v+2) ≤ 12*A v n ∧ 4*B v n ≤ v*A v n := by
  induction n generalizing v with
  | zero =>
    have : v=0:=by omega
    subst v
    simp [A,B]
  | succ n ih =>
    have a : A v (n+1)=A (v-2) n + G v:=by
      unfold A
      rw [sum_range_succ']
      simp only [Nat.mul_zero,Nat.sub_zero]
      exact congrArg (fun x => x+ G v) (sum_congr rfl
        (fun m _ => congrArg G (by omega)))
    have b : B v (n+1)=B (v-2) n + H v:=by
      unfold B
      rw [sum_range_succ']
      simp only [Nat.mul_zero,Nat.sub_zero]
      exact congrArg (fun x => x+ H v) (sum_congr rfl
        (fun m _ => congrArg H (by omega)))
    rw [a,b]
    by_cases h2 : v < 2
    · interval_cases v <;> simp [A,B,G,H,Nat.sub_eq_zero_of_le]
      all_goals omega
    obtain ⟨r,rfl⟩:∃ r, v=r+2:=⟨v-2,by omega⟩
    rw [Nat.add_sub_cancel]
    obtain ⟨ha,hb⟩:=ih r (by omega)
    constructor
    · nlinarith only [ha,half (r+2),Nat.zero_le r]
    · nlinarith only [ha,hb,half (r+2),third (r+2),
        congrArg (fun t:ℕ => r*t) (half (r+2)),Nat.zero_le r]

def floorSaving (v q J:ℕ) := ((8*q+7*v-4)/8-2*J) * (v*(v+1)*(v+2)/12)
def excess (v q J m j s:ℕ) := q+v+m-(2*J+s)
def slice (v q J m:ℕ) := ∑ j ∈ range (v-2*m), ∑ s ∈ range (v-2*m-j),excess v q J m j s
private theorem basic (v q J m:ℕ) :
    (q+v)*G (v-2*m) + m*G (v-2*m) ≤
      slice v q J m + 2*J*G (v-2*m) + H (v-2*m):=by
  simp only [G,H,slice,mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro j _
  let a:=v-2*m-j
  have cmp : (∑ _s ∈ range a, (q+v+m)) ≤
      ∑ s ∈ range a, (excess v q J m j s + 2*J+s):=
    sum_le_sum (fun s _ => by unfold excess; omega)
  rw [sum_const,sum_add_distrib,sum_add_distrib,sum_const,card_range,smul_eq_mul,smul_eq_mul,
    mul_comm a,mul_comm a,add_mul] at cmp
  exact cmp

theorem saving (v q J n:ℕ) (h:v≤2*n):
    floorSaving v q J ≤ ∑ m ∈ range n,slice v q J m := by
  have sum : (q+v)*A v n + E v n ≤
      (∑ m ∈ range n,slice v q J m) + 2*J*A v n + B v n := by
    simp only [A,E,B,mul_sum,←sum_add_distrib]
    exact sum_le_sum (fun m _ => basic v q J m)
  obtain ⟨ha,hb⟩:=totals v n h
  have he:= weighted v n
  unfold floorSaving
  by_cases hz : (8*q+7*v-4)/8 ≤ 2*J
  · rw [Nat.sub_eq_zero_of_le hz,zero_mul];omega
  refine le_trans (Nat.mul_le_mul_left _ (show v*(v+1)*(v+2)/12 ≤ A v n by omega)) ?_
  have hq : 8*((8*q+7*v-4)/8-2*J)+16*J+4 ≤ 8*q+7*v:=by omega
  nlinarith only [sum,hb,he,Nat.mul_le_mul_right (A v n) hq]

end
end Koala6985.Mean
