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

def slope (J a : ℕ) := 4*J+3*min J (2*J-a)
def gross (J a : ℕ) := J*(4*a+3*min J a)
def reserve (J : ℕ) := J*(4*J+3)
def savingRate (y q J v : ℕ) :=
  let a := q+v-J
  (4*gross J a-(4*reserve J+slope J a*y))/(16*J)
def floorSaving (v q J:ℕ) :=
  let y:=min q v
  savingRate y q J v * (y*(y+1)*(y+2)/12)
def excess (v q J _m _j s:ℕ) := Koala6986.Promote.gain v q J s
def slice (y v q J m:ℕ) := ∑ j ∈ range (y-2*m), ∑ s ∈ range (y-2*m-j),excess v q J m j s

private theorem chord (J a s:ℕ) (hs:s≤J):
    J*min J a ≤ J*min J (a-s) + min J (2*J-a)*s := by
  by_cases ha:a≤J
  · rw [min_eq_right ha,min_eq_right (by omega:a-s≤J),min_eq_left (by omega:J≤2*J-a)]
    nlinarith [Nat.mul_le_mul_left J (show a ≤ (a-s)+s by omega)]
  rw [min_eq_left (by omega:J≤a)]
  by_cases hb:J≤a-s
  · rw [min_eq_left hb]; omega
  rw [min_eq_right (by omega:a-s≤J),min_eq_right (by omega:2*J-a≤J)]
  nlinarith only [Nat.sub_add_cancel (by omega:s≤a),Nat.sub_add_cancel (by omega:a≤2*J),
    congrArg (fun x => J*x) (Nat.sub_add_cancel (by omega:s≤a)),
    congrArg (fun x => x*s) (Nat.sub_add_cancel (by omega:a≤2*J)),
    Nat.mul_le_mul (by omega:J≤a) (by omega:0≤J-s),
    Nat.mul_le_mul_left (a-J) hs,
    congrArg (fun x => x*s) (Nat.sub_add_cancel (by omega:J≤a)),
    congrArg (fun x => x*J) (Nat.sub_add_cancel (by omega:J≤a))]

private theorem pointwise (J a s:ℕ) (hs:s≤J) :
    gross J a ≤ 4*J*Koala6986.Promote.credit J (a-s)+reserve J+slope J a*s := by
  have ht : 4*a+3*min J (a-s) ≤ 4*Koala6986.Promote.credit J (a-s)+4*J+3+4*s := by
    unfold Koala6986.Promote.credit
    omega
  unfold gross reserve slope
  nlinarith only [Nat.mul_le_mul_left J ht,chord J a s hs]

private theorem basic (y v q J m:ℕ) (hy:y≤J) :
    gross J (q+v-J)*G (y-2*m) ≤
      4*J*slice y v q J m + reserve J*G (y-2*m) + slope J (q+v-J)*H (y-2*m):=by
  simp only [G,H,slice,mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro j _
  let a:=y-2*m-j
  have cmp : (∑ _s ∈ range a, gross J (q+v-J)) ≤
      ∑ s ∈ range a, (4*J*excess v q J m j s + reserve J+slope J (q+v-J)*s):=by
    apply sum_le_sum
    intro s hs
    have := mem_range.mp hs
    unfold a at this
    unfold excess Koala6986.Promote.gain
    rw [←Nat.sub_sub]
    exact pointwise J (q+v-J) s (by omega)
  rw [sum_const,sum_add_distrib,sum_add_distrib,sum_const,card_range,smul_eq_mul,smul_eq_mul,
    mul_comm a,mul_comm a] at cmp
  exact cmp

theorem saving (v q J n:ℕ) (h:min q v≤2*n) (hv:v≤J):
    floorSaving v q J ≤ ∑ m ∈ range n,slice (min q v) v q J m := by
  let y := min q v
  let a := q+v-J
  have sum : gross J a*A y n ≤
      4*J*(∑ m ∈ range n,slice y v q J m) + reserve J*A y n + slope J a*B y n := by
    simp only [A,B,mul_sum,←sum_add_distrib]
    exact sum_le_sum (fun m _ => basic y v q J m (by unfold y;omega))
  obtain ⟨ha,hb⟩:=totals y n h
  have hj : 0<J ∨ J=0:=by omega
  rcases hj with hj|rfl
  · refine le_trans (Nat.mul_le_mul_left _ (show y*(y+1)*(y+2)/12 ≤ A y n by omega)) ?_
    change savingRate y q J v * A y n ≤ _
    by_cases hz : 4*gross J a ≤ 4*reserve J+slope J a*y
    · have hzero:savingRate y q J v=0:=by
        dsimp only [savingRate]
        rw [Nat.sub_eq_zero_of_le hz]
        exact Nat.zero_div _
      rw [hzero,zero_mul];omega
    have hq : savingRate y q J v * (16*J) + (4*reserve J+slope J a*y) ≤ 4*gross J a:=by
      have hh := Nat.div_mul_le_self (4*gross J a-(4*reserve J+slope J a*y)) (16*J)
      change ((4*gross J a-(4*reserve J+slope J a*y))/(16*J)) * (16*J) + _ ≤ _
      omega
    apply Nat.le_of_mul_le_mul_left _ (show 0<16*J by omega)
    nlinarith only [sum,Nat.mul_le_mul_left (slope J a) hb,Nat.mul_le_mul_right (A y n) hq]
  · simp [floorSaving,savingRate]

end
end Koala6985.Mean
