import ProximityPrize.SubmissionLower.ContactComplete

set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace Koala29.Contact
open Finset

namespace Rows

def line (e M m l : ℕ) :=
  ∑ v ∈ range (min m l+1), (M-order e m l v)

def tail (u b : ℕ) := ∑ v ∈ range (u+1), (u-2*v-b)

private theorem positive (u b : ℕ) :
    (∑ v ∈ range (u+1), (b+u-2*v)) = (u+1)*b + tail u b := by
  have refl : ∑ v ∈ range (u+1), (2*v-(b+u)) = tail u b := by
    unfold tail
    rw [← sum_range_reflect (fun v => 2*v-(b+u))]
    exact sum_congr rfl fun v hv => by have := mem_range.mp hv; omega
  have lin : ∑ v ∈ range (u+1), 2*v = (u+1)*u := by
    clear refl
    induction u with
    | zero => simp
    | succ u ih => rw [sum_range_succ,ih]; ring
  have eqn : (∑ v ∈ range (u+1), (b+u-2*v)) + ∑ v ∈ range (u+1), 2*v =
      (∑ _v ∈ range (u+1), (b+u)) + ∑ v ∈ range (u+1), (2*v-(b+u)) := by
    rw [← sum_add_distrib,← sum_add_distrib]
    exact sum_congr rfl fun v _ => by omega
  rw [refl,lin,sum_const,card_range,Nat.nsmul_eq_mul,Nat.mul_add] at eqn
  omega

theorem line_eq {e : ℕ} (he : 0 < e) (j m l : ℕ) :
    line e (e*j) m l = (min m l+1)*(e*(j-l)) + tail (min m l) (e*((j-l)+(l-j))) := by
  have lm : min m l ≤ e*l := (min_le_right m l).trans (Nat.le_mul_of_pos_left _ he)
  unfold line order
  rw [Nat.mul_add e,Nat.mul_sub e j l,Nat.mul_sub e l j]
  by_cases hj : l ≤ j
  · have hb : e*l ≤ e*j := Nat.mul_le_mul_left _ hj
    rw [Nat.sub_eq_zero_of_le hb,add_zero,← positive]
    exact sum_congr rfl fun v _ => by omega
  · have hb : e*j ≤ e*l := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.sub_eq_zero_of_le hb,mul_zero,zero_add,zero_add]
    unfold tail
    exact sum_congr rfl fun v _ => by omega

/-- Rank lost by scaling distance to the centre row by e. -/
def miss (e u d : ℕ) := e * tail u d - tail u (e*d)

theorem loss_add {e : ℕ} (he : 0 < e) (u d : ℕ) :
    tail u (e*d) + miss e u d = e * tail u d := by
  have h : tail u (e*d) ≤ e*tail u d := by
    refine le_trans ?_ (Nat.le_mul_of_pos_left _ he)
    have := Nat.le_mul_of_pos_left d he
    exact sum_le_sum fun v _ => by omega
  exact Nat.add_sub_of_le h

theorem loss_mono {e : ℕ} (he : 0 < e) {u w : ℕ} (h : u ≤ w) (d : ℕ) :
    miss e u d ≤ miss e w d := by
  suffices e * tail u d + tail w (e*d) ≤ e * tail w d + tail u (e*d) by
    have h1 := loss_add he u d
    have h2 := loss_add he w d
    omega
  have fill (b : ℕ) : tail u b = ∑ v ∈ range (w+1), (u-2*v-b) := by
    refine sum_subset (range_mono (by omega)) fun v _ hv => ?_
    simp only [mem_range] at hv
    omega
  rw [fill,fill]
  unfold tail
  rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  have ed : d ≤ e*d := Nat.le_mul_of_pos_left d he
  have hm : (u-2*v-d) ≤ (w-2*v-d) := by omega
  have hmf := Nat.mul_le_mul_left e hm
  have hc := Nat.le_mul_of_pos_left ((w-2*v-d)-(u-2*v-d)) he
  rw [Nat.mul_sub] at hc
  omega

theorem loss_eq {e : ℕ} (he : 0 < e) {u d : ℕ} (h : u ≤ d) :
    miss e u d = 0 := by
  have h0 : tail u d = 0 := sum_eq_zero fun v _ => by omega
  simp [miss,h0]

def loss (e j m : ℕ) :=
  ∑ l ∈ range (j+m), miss e (min m l) ((j-l)+(l-j))

theorem rank_pad {e : ℕ} (he : 0 < e) (j m : ℕ) :
    rank e (e*j) m = ∑ l ∈ range (j+m), line e (e*j) m l := by
  have h := Nat.le_mul_of_pos_left j he
  symm
  refine sum_subset (range_mono (show j+m ≤ e*j+m by omega)) fun l _ hl => ?_
  simp only [mem_range] at hl
  have hl' : e*j+e*m ≤ e*l := by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
  have hm := Nat.le_mul_of_pos_left m he
  unfold line order
  exact sum_eq_zero fun v _ => by omega

theorem scale {e : ℕ} (he : 0 < e) (j m : ℕ) :
    rank e (e*j) m + loss e j m = e * rank 1 j m := by
  rw [rank_pad he]
  change _ = e * ∑ l ∈ range (j+m), line 1 j m l
  unfold loss
  rw [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_
  have h := line_eq (e:=1) (by decide) j m l
  simp only [one_mul] at h
  rw [line_eq he,h,add_assoc,loss_add he,mul_add,mul_left_comm]

theorem loss_shift {e : ℕ} (he : 0 < e) {j k m b : ℕ} (hj : j ≤ k) (hm : m ≤ b) :
    loss e j m ≤ loss e k b := by
  let f := fun l => miss e (min b l) ((k-l)+(l-k))
  calc
    _ ≤ ∑ l ∈ range (j+m), f (k-j+l) := by
      apply sum_le_sum
      intro l hl
      have h : (j-l)+(l-j) = (k-(k-j+l))+(k-j+l-k) := by omega
      rw [h]
      exact loss_mono he (by omega) _
    _ ≤ ∑ l ∈ range (k-j+(j+m)), f l := by
      rw [sum_range_add f (k-j) (j+m)]
      omega
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => Nat.zero_le _)

theorem loss_stable {e : ℕ} (he : 0 < e) {j m : ℕ} (hj : 2*m ≤ j) :
    loss e (j+1) m = loss e j m := by
  unfold loss
  rw [show j+1+m=j+m+1 by omega,sum_range_succ']
  have h0 : miss e (min m 0) (j+1-0+(0-(j+1))) = 0 := loss_eq he (by omega)
  rw [h0,add_zero]
  exact sum_congr rfl fun l _ => by
    rw [show j+1-(l+1)+(l+1-(j+1))=j-l+(l-j) by omega]
    by_cases h : m ≤ l
    · rw [min_eq_left h,min_eq_left (show m ≤ l+1 by omega)]
    rw [loss_eq he (show min m (l+1) ≤ j-l+(l-j) by omega),
        loss_eq he (show min m l ≤ j-l+(l-j) by omega)]

theorem padTo {e : ℕ} (he : 0 < e) {M P : ℕ} (m : ℕ) (h : M ≤ P) :
    rank e M m = ∑ l ∈ range (P+m), line e M m l := by
  refine sum_subset (range_mono (show M+m ≤ P+m by omega)) fun l _ hl => ?_
  simp only [mem_range] at hl
  have hh := Nat.le_mul_of_pos_left l he
  unfold order
  exact sum_eq_zero fun v _ => by omega

theorem rank_mono {e : ℕ} (he : 0 < e) {M P : ℕ} (m : ℕ) (h : M ≤ P) :
    rank e M m ≤ rank e P m := by
  rw [padTo he m h]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => Nat.sub_le_sub_right h _

theorem convex {e : ℕ} (he : 0 < e) (M m : ℕ) :
    rank e M m + e * rank e M m ≤ rank e (M+e) m + e * rank e (M-1) m := by
  rw [padTo he m (show M ≤ M+e by omega),padTo he m (show M-1 ≤ M+e by omega)]
  change _ ≤ (∑ l ∈ range (M+e+m), line e (M+e) m l) + _
  rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun l _ => ?_
  unfold line
  rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  by_cases h : M ≤ order e m l v
  · simp [Nat.sub_eq_zero_of_le h]
  rw [show M+e-order e m l v = M-order e m l v+e by omega,
      show M-order e m l v = M-1-order e m l v+1 by omega]
  exact le_of_eq (by ring)

theorem rank_step {e : ℕ} (he : 0 < e) {j m : ℕ} (hj : 2*m ≤ j) :
    rank e (e*j) m + rank 1 j m ≤ rank e (e*j-1) m + rank 1 (j+1) m := by
  have hop := scale he (j+1) m
  rw [loss_stable he hj,Nat.mul_add,Nat.mul_one] at hop
  have lhs := scale he j m
  have h := convex he (e*j) m
  apply Nat.le_of_mul_le_mul_left _ he
  rw [Nat.mul_add,Nat.mul_add]
  omega

end Rows
open Rows

/-- Discount the local graph multiples inside a block of multiplicity e.
    One additional order may be lost only when the entire Z coefficient vanishes. -/
theorem rank_charge {e j k m b A B s c : ℕ}
    (he : 0 < e) (hk : k ≤ j) (hm : b ≤ m) (hwide : 2*b ≤ k)
    (hab : B ≤ A) (hc : c ≤ 1) (hs : e*k ≤ s+c) :
    rank e (e*j) m * A + e*rank 1 k b * B + c*rank 1 k b * B ≤
      e*rank 1 j m * A + rank e s b * B + c*rank 1 (k+1) b * B := by
  have hmain : rank e (e*k) b + c*rank 1 k b ≤ rank e s b + c*rank 1 (k+1) b := by
    rcases Nat.eq_zero_or_pos c with h|h
    · subst c
      simp only [zero_mul,add_zero]
      exact rank_mono he b (by omega)
    have hc' : c = 1 := by omega
    subst c
    simp only [one_mul]
    exact (rank_step he hwide).trans (Nat.add_le_add_right (rank_mono he b (by omega)) _)
  have hprice := Nat.mul_le_mul_right B hmain
  rw [Nat.add_mul,Nat.add_mul] at hprice
  have hbar := Nat.mul_le_mul (loss_shift he hk hm) hab
  have h1 := congrArg (· * A) (scale he j m)
  have h2 := congrArg (· * B) (scale he k b)
  simp only [Nat.add_mul] at h1 h2
  omega

end Koala29.Contact
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 12000

namespace Koala29.Contact
open Finset

def tri (u : ℕ) := u*(u+1)/2

private theorem tri_sum {u j : ℕ} (hu : u ≤ j) :
    ∑ l ∈ range j, (u-l) = tri u := by
  have ht : ∑ l ∈ range u, (u-l) = tri u := by
    clear hu
    induction u with
    | zero => simp [tri]
    | succ u ih =>
      rw [sum_range_succ']
      simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero,ih]
      unfold tri
      rw [show (u+1)*(u+1+1)=u*(u+1)+2*(u+1) by ring]
      omega
  refine Eq.trans ?_ ht
  exact (sum_subset (range_mono hu) fun l _ hl => by
    simp only [mem_range] at hl; omega).symm

private def entry (j m v l : ℕ) :=
  if v ≤ l then j-order 1 m l v else 0

private theorem row_swap (j m l : ℕ) :
    (∑ v ∈ range (min m l+1), (j-order 1 m l v)) =
      ∑ v ∈ range (m+1), entry j m v l := by
  refine Eq.trans (b:=∑ v ∈ range (min m l+1), entry j m v l) ?_ ?_
  · exact sum_congr rfl fun v hv => by
      have := mem_range.mp hv
      rw [entry,if_pos (show v ≤ l by omega)]
  refine sum_subset (range_mono (by omega)) fun v hv hlo => ?_
  simp only [mem_range] at hv hlo
  rw [entry,if_neg (by omega)]

private theorem col_swap {v m : ℕ} (j : ℕ) (hv : v ≤ m) :
    (∑ l ∈ range (j+m), entry j m v l) = (m-v)*(j-2*v)+tri (j-2*v) := by
  rw [add_comm j m,sum_range_add]
  have ht : ∑ l ∈ range m, entry j m v l = (m-v)*(j-2*v) := by
    have eq0 : ∑ l ∈ range v, entry j m v l = 0 :=
      sum_eq_zero fun l hl => by rw [entry,if_neg (not_le.mpr (mem_range.mp hl))]
    have eq1 : (∑ l ∈ range (m-v), entry j m v (v+l)) =
        ∑ _l ∈ range (m-v), (j-2*v) := by
      exact sum_congr rfl fun l hl => by
        have := mem_range.mp hl
        rw [entry,if_pos (by omega),order,one_mul,min_eq_right (by omega)]
        omega
    have eqn := sum_range_add (entry j m v) v (m-v)
    rw [Nat.add_sub_of_le hv,eq0,eq1,zero_add,sum_const,card_range,Nat.nsmul_eq_mul] at eqn
    exact eqn
  rw [ht]
  apply congrArg (fun x : ℕ => (m-v)*(j-2*v)+x)
  refine Eq.trans ?_ (tri_sum (show j-2*v ≤ j by omega))
  exact sum_congr rfl fun l _ => by
    rw [entry,if_pos (by omega),order,one_mul,min_eq_left (by omega)]
    omega

theorem rank_one (j m : ℕ) :
    rank 1 j m = ∑ v ∈ range (m+1), ((m-v)*(j-2*v)+tri (j-2*v)) := by
  unfold rank
  simp_rw [row_swap]
  rw [sum_comm]
  exact sum_congr rfl fun v hv => col_swap j (Nat.le_of_lt_succ (mem_range.mp hv))

theorem test : rank 1 91 33 = 103802 := by
  rw [rank_one]
  decide +kernel

end Koala29.Contact
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1000000
namespace Koala29.Contact
open Finset

def size (m d : ℕ) := ∑ i ∈ range (d+1), (min m i+1)
def mass (m d : ℕ) := ∑ i ∈ range (d+1), ((min m i+1)*i)
def volume (k U m : ℕ) := ∑ i ∈ range (U/k+1), ((min m i+1)*(U+1-k*i))

theorem volume_form (k U m : ℕ) :
    volume k U m + mass m (U/k)*k = size m (U/k)*(U+1) := by
  unfold volume size mass
  rw [sum_mul,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have hm : k*i ≤ U := le_trans (Nat.mul_le_mul_left k
    (Nat.le_of_lt_succ (mem_range.mp hi))) (by rw [mul_comm]; exact Nat.div_mul_le_self _ _)
  rw [Nat.mul_assoc (min m i+1) i k,mul_comm i k,← Nat.mul_add,
      Nat.sub_add_cancel (show k*i ≤ U+1 by omega)]

theorem size5 : (size 33 124, mass 33 124) = (3689,257516) := by decide +kernel

end Koala29.Contact

set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
namespace Koala29.Contact
open Finset

/-- Compare actual seed degrees with their respective upper bounds,
    after accounting for the common graph multiples on both sides. -/
theorem enlarge {A B a b r s z L J D G W C : ℕ}
    (hw : J ≤ W) (ha : a ≤ r) (hb : b ≤ s)
    (hc : L + J*((A-r)*(B-s)) + D*(A*(B+z)) <
      G + W*((A-r)*(B-s)) + C*((A-r)+(B-s))) :
    L + J*((A-a)*(B-b)) + D*((A-a)*(B-b+z)) <
      G + W*((A-a)*(B-b)) + C*((A-a)+(B-b)) := by
  have hm := Nat.mul_le_mul_left (W-J)
    (Nat.mul_le_mul (show A-r ≤ A-a by omega) (show B-s ≤ B-b by omega))
  rw [Nat.sub_mul W J,Nat.sub_mul W J] at hm
  have hm1 := Nat.mul_le_mul_right ((A-r)*(B-s)) hw
  have hm2 := Nat.mul_le_mul_right ((A-a)*(B-b)) hw
  have hp := Nat.mul_le_mul_left D
    (Nat.mul_le_mul (show A-a ≤ A by omega) (show B-b+z ≤ B+z by omega))
  have hq := Nat.mul_le_mul_left C (show A-r+(B-s) ≤ A-a+(B-b) by omega)
  omega

def reserve (h E G J S A B a b g d r w t p v c : ℕ) :=
    262144*r*A*B + h*p*((A+g)*B+(B+g)*A) +
      (J+t*S)*((A-a)*(B-b)) + E*c*((A-a)*(B-b+d)) <
    G*A*B + (262144*w+2*h*v)*((A-a)*(B-b)) + h*v*d*((A-a)+(B-b))

namespace Q5
theorem physical (s : ℕ) (hs : s ≤ 6) :
    101332 ≤ rank 1 (91-s) 32 + 2376*s := by
  have hx : s = 0 ∨
    s = 1 ∨
    s = 2 ∨
    s = 3 ∨
    s = 4 ∨
    s = 5 ∨
    s = 6 := by omega
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rw [rank_one] <;> decide +kernel

theorem ranks :
    rank 1 91 33 = 103802 ∧ rank 1 122 33 = 199189 ∧
    rank 1 117 32 = 177463 ∧ rank 1 118 32 = 180829 := by
  simp only [rank_one]
  decide +kernel

theorem counts {h x : ℕ} (hl : 968 ≤ h) (hu : h ≤ 1211) (hx : x ≤ 470000) :
    let k := (131071+h)
    let U := (16225754+244*h)
    let V := U+34-5*k
    volume k U 33 + 257516*k = 3689*(U+1) ∧
    volume k (V-x) 32 + 3375*x + 230164*k ≤ 3432*(V+1) := by
  intro k U V
  have hk : 0 < k := by unfold k; omega
  constructor
  · have h1 : 124 ≤ U/k := (Nat.le_div_iff_mul_le hk).mpr (by unfold U k; omega)
    have h2 : U/k < 125 := (Nat.div_lt_iff_lt_mul hk).mpr (by unfold U k; omega)
    have h := volume_form k U 33
    rw [show U/k=124 by omega,
        show mass 33 124 = 257516 by decide +kernel,
        show size 33 124 = 3689 by decide +kernel] at h
    exact h
  have h1 : 116 ≤ (V-x)/k := (Nat.le_div_iff_mul_le hk).mpr (by unfold V U k; omega)
  have h2 : (V-x)/k < 120 := (Nat.div_lt_iff_lt_mul hk).mpr (by unfold V U k; omega)
  have h := volume_form k (V-x) 32
  have hh : (V-x)/k=116 ∨ (V-x)/k=117 ∨ (V-x)/k=118 ∨ (V-x)/k=119 := by omega
  rcases hh with he|he|he|he
  · rw [he,show mass 32 116 = 218482 by decide +kernel,
        show size 32 116 = 3333 by decide +kernel] at h
    unfold V U k at *
    omega
  · rw [he,show mass 32 117 = 222343 by decide +kernel,
        show size 32 117 = 3366 by decide +kernel] at h
    unfold V U k at *
    omega
  · rw [he,show mass 32 118 = 226237 by decide +kernel,
        show size 32 118 = 3399 by decide +kernel] at h
    unfold V U k at *
    omega
  · rw [he,show mass 32 119 = 230164 by decide +kernel,
        show size 32 119 = 3432 by decide +kernel] at h
    unfold V U k at *
    omega

theorem reserve80 {h x E S a b : ℕ}
    (hl : 968 ≤ h) (hu : h ≤ 1211) (he : E ≤ 2*h)
    (ha : a ≤ 11000) (hb : b ≤ 80) (hs : 50*S+71*E ≤ 50*(2*262144+3*(131071+h)+800)+71*x)
    (ht : S ≤ 6*262144) :
    let k := (131071+h)
    let U := (16225754+244*h)
    let V := U+34-5*k
    reserve h E (volume k U 33) (volume k (V-min x 470000) 32) S
      1065353216 12123 a b 157 151 103802 101332 2376 199189 177463 3366 := by
  intro k U V
  have hG := counts hl hu (min_le_right x 470000)
  dsimp only at hG
  unfold reserve
  unfold V U k
  apply enlarge (r:=11000) (s:=80) _ ha hb
  all_goals omega

theorem bill80 {a b : ℕ} (ha : a ≤ 11000) (hb : b ≤ 80) :
    1065353215+33*a < 2130706433 ∧
    2305*(1065353215+33*a+2130706433*(12122+33*b))+256+2130706433*2900*b <
      730*100000000000000 := by omega

theorem reserve100 {h x E S a b : ℕ}
    (hl : 968 ≤ h) (hu : h ≤ 1211) (he : E ≤ 2*h)
    (ha : a ≤ 11000) (hb : b ≤ 100) (hs : 50*S+71*E ≤ 50*(2*262144+3*(131071+h)+800)+71*x)
    (ht : S ≤ 6*262144) :
    let k := (131071+h)
    let U := (16225754+244*h)
    let V := U+34-5*k
    reserve h E (volume k U 33) (volume k (V-min x 470000) 32) S
      1065353216 16528 a b 157 151 103802 101332 2376 199189 177463 3366 := by
  intro k U V
  have hG := counts hl hu (min_le_right x 470000)
  dsimp only at hG
  unfold reserve
  unfold V U k
  apply enlarge (r:=11000) (s:=100) _ ha hb
  all_goals omega

theorem bill100 {a b : ℕ} (ha : a ≤ 11000) (hb : b ≤ 100) :
    1065353215+33*a < 2130706433 ∧
    2305*(1065353215+33*a+2130706433*(16527+33*b))+256+2130706433*2900*b <
      980*100000000000000 := by omega
end Q5

namespace Q6
theorem physical (s : ℕ) (hs : s ≤ 7) :
    228748 ≤ rank 1 (112-s) 52 + 4346*s := by
  have hx : s = 0 ∨
    s = 1 ∨
    s = 2 ∨
    s = 3 ∨
    s = 4 ∨
    s = 5 ∨
    s = 6 ∨
    s = 7 := by omega
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rw [rank_one] <;> decide +kernel

theorem ranks :
    rank 1 112 53 = 232479 ∧ rank 1 150 53 = 447939 ∧
    rank 1 144 52 = 403118 ∧ rank 1 145 52 = 409425 := by
  simp only [rank_one]
  decide +kernel

theorem counts {h x : ℕ} (hl : 968 ≤ h) (hu : h ≤ 1211) (hx : x ≤ 530000) :
    let k := (131071+h)
    let U := (19970159+300*h)
    let V := U+54-6*k
    volume k U 53 + 611370*k = 6885*(U+1) ∧
    volume k (V-x) 52 + 6310*x + 553108*k ≤ 6466*(V+1) := by
  intro k U V
  have hk : 0 < k := by unfold k; omega
  constructor
  · have h1 : 153 ≤ U/k := (Nat.le_div_iff_mul_le hk).mpr (by unfold U k; omega)
    have h2 : U/k < 154 := (Nat.div_lt_iff_lt_mul hk).mpr (by unfold U k; omega)
    have h := volume_form k U 53
    rw [show U/k=153 by omega,
        show mass 53 153 = 611370 by decide +kernel,
        show size 53 153 = 6885 by decide +kernel] at h
    exact h
  have h1 : 143 ≤ (V-x)/k := (Nat.le_div_iff_mul_le hk).mpr (by unfold V U k; omega)
  have h2 : (V-x)/k < 148 := (Nat.div_lt_iff_lt_mul hk).mpr (by unfold V U k; omega)
  have h := volume_form k (V-x) 52
  have hh : (V-x)/k=143 ∨ (V-x)/k=144 ∨ (V-x)/k=145 ∨ (V-x)/k=146 ∨ (V-x)/k=147 := by omega
  rcases hh with he|he|he|he|he
  · rw [he,show mass 52 143 = 522262 by decide +kernel,
        show size 52 143 = 6254 by decide +kernel] at h
    unfold V U k at *
    omega
  · rw [he,show mass 52 144 = 529894 by decide +kernel,
        show size 52 144 = 6307 by decide +kernel] at h
    unfold V U k at *
    omega
  · rw [he,show mass 52 145 = 537579 by decide +kernel,
        show size 52 145 = 6360 by decide +kernel] at h
    unfold V U k at *
    omega
  · rw [he,show mass 52 146 = 545317 by decide +kernel,
        show size 52 146 = 6413 by decide +kernel] at h
    unfold V U k at *
    omega
  · rw [he,show mass 52 147 = 553108 by decide +kernel,
        show size 52 147 = 6466 by decide +kernel] at h
    unfold V U k at *
    omega

theorem reserve24 {h x E S a b : ℕ}
    (hl : 968 ≤ h) (hu : h ≤ 1211) (he : E ≤ 2*h)
    (ha : a ≤ 11000) (hb : b ≤ 24) (hs : 20*S+29*E ≤ 20*(3*262144+327700)+29*x)
    (ht : S ≤ 7*262144) :
    let k := (131071+h)
    let U := (19970159+300*h)
    let V := U+54-6*k
    reserve h E (volume k U 53) (volume k (V-min x 530000) 52) S
      1065353216 8175 a b 206 199 232479 228748 4346 447939 403118 6307 := by
  intro k U V
  have hG := counts hl hu (min_le_right x 530000)
  dsimp only at hG
  unfold reserve
  unfold V U k
  apply enlarge (r:=11000) (s:=24) _ ha hb
  all_goals omega

theorem bill24 {a b : ℕ} (ha : a ≤ 11000) (hb : b ≤ 24) :
    1065353215+53*a < 2130706433 ∧
    3763*(1065353215+53*a+2130706433*(8174+53*b))+418+2130706433*5000*b <
      760*100000000000000 := by omega
end Q6

end Koala29.Contact
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1200000
namespace Koala29.Contact
open Finset

variable {ι : Type*} {m n j k q e u c a b h r w t p v g d E L M X S A B G J : ℕ}

theorem physical_total (z : Finset ι) (s price : ι → ℕ)
    (hN : z.card = 262144) (hS : ∑ i ∈ z, s i = S)
    (ht : ∀ i ∈ z, w ≤ rank 1 (M-s i) m + t*s i)
    (hw : ∀ i ∈ z, price i + rank 1 (M-s i) m * B = r*A) :
    (∑ i ∈ z, price i) + 262144*w*B ≤ 262144*r*A + t*S*B := by
  have aux (i : ι) (hi : i ∈ z) : price i + w*B ≤ r*A + t*s i*B := by
    have hp := Nat.mul_le_mul_right B (ht i hi)
    rw [Nat.add_mul] at hp
    have hc := hw i hi
    omega
  have htot := sum_le_sum aux
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,← sum_mul,
      ← mul_sum,hS,hN,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul,
      ← Nat.mul_assoc,← Nat.mul_assoc] at htot
  exact htot

theorem pole_charge {s price : ℕ}
    (he : 0 < e) (hj : j=k+q) (hw : 2*m ≤ k)
    (hn : m ≤ n) (hab : B ≤ A) (hu : u ≤ 1)
    (hs : s ≤ e*q+u)
    (hp : rank 1 j n = p) (hv : rank 1 k m = v) (hc : rank 1 (k+1) m = v+c)
    (hr : price + rank e (e*j-s) m * B = rank e (e*j) n * A) :
    price + e*v*B ≤ e*p*A + u*c*B := by
  have hsum : e*j=e*k+e*q := by rw [hj,Nat.mul_add]
  have hx := rank_charge (j:=j) (s:=e*j-s) he (by omega : k ≤ j) hn hw hab hu (by omega)
  rw [← hr,hp,hv,hc,Nat.mul_add u,Nat.add_mul] at hx
  omega

theorem pole_total (z : Finset ι) (mult flag price : ι → ℕ)
    (hh : ∑ i ∈ z, mult i = h) (hf : ∑ i ∈ z, flag i = E)
    (hs : ∀ i ∈ z, price i + mult i*v*B ≤ mult i*p*A + flag i*c*B) :
    (∑ i ∈ z, price i) + h*v*B ≤ h*p*A + E*c*B := by
  have htot := sum_le_sum hs
  simp only [sum_add_distrib,← sum_mul,hh,hf] at htot
  exact htot

theorem enough {E₁ E₂ X₁ X₂ : ℕ}
    (hb : B-b ≤ A-a) (he : E₁+E₂=E)
    (hC : reserve h E G J S A B a b g d r w t p v c)
    (hX : X + 262144*w*((A-a)*(B-b)) ≤ 262144*r*(A*B) + t*S*((A-a)*(B-b)))
    (hY : X₁ + h*v*((A-a+d)*(B-b)) ≤ h*p*((A+g)*B) + E₁*c*((A-a+d)*(B-b)))
    (hZ : X₂ + h*v*((A-a)*(B-b+d)) ≤ h*p*((B+g)*A) + E₂*c*((A-a)*(B-b+d))) :
    X + X₁ + X₂ + J*((A-a)*(B-b)) < G*A*B := by
  have hm : (A-a+d)*(B-b) ≤ (A-a)*(B-b+d) := by
    rw [add_mul,mul_add,mul_comm d]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hb) _
  have heq : E*c*((A-a)*(B-b+d)) =
      E₁*c*((A-a)*(B-b+d)) + E₂*c*((A-a)*(B-b+d)) := by rw [← he];ring
  have he1 := Nat.mul_le_mul_left (E₁*c) hm
  have hwhole : (262144*w+2*h*v)*((A-a)*(B-b)) + h*v*d*((A-a)+(B-b)) =
      262144*w*((A-a)*(B-b)) + h*v*((A-a+d)*(B-b)) + h*v*((A-a)*(B-b+d)) := by ring
  have hstart : 262144*r*A*B + h*p*((A+g)*B+(B+g)*A) =
      262144*r*(A*B) + h*p*((A+g)*B) + h*p*((B+g)*A) := by ring
  unfold reserve at hC
  rw [hstart,heq,add_assoc (G*A*B),hwhole,add_mul J] at hC
  omega

end Koala29.Contact

set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
namespace Koala29.Contact
open Finset
variable {h x E S : ℕ}

theorem volume_mono (k m : ℕ) {u v : ℕ} (h : u ≤ v) :
    volume k u m ≤ volume k v m := by
  unfold volume
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (range_mono (Nat.add_le_add_right (Nat.div_le_div_right h) 1)) (fun _ _ _ => Nat.zero_le _))
  exact sum_le_sum fun i _ => Nat.mul_le_mul_left _ (by omega)

theorem Q5.pure (hl : 968 ≤ h) (hu : h ≤ 1211) (he : E ≤ 2*h)
    (ht : S ≤ 6*262144)
    (hx : 4*S ≤ 4*262144+15*(131071+h)+7*x) :
    50*S+71*E ≤ 50*(2*262144+3*(131071+h)+800)+71*x := by omega

theorem Q6.pure (hl : 968 ≤ h) (hu : h ≤ 1211) (he : E ≤ 2*h)
    (ht : S ≤ 7*262144)
    (hx : 5*S ≤ 5*262144+24*(131071+h)+9*x) :
    20*S+29*E ≤ 20*(3*262144+327700)+29*x := by omega

end Koala29.Contact

set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1700000
set_option maxRecDepth 15000
set_option Elab.async false
namespace Koala29.Contact.Q5
open Finset
theorem counts15 {h x : ℕ} (hl : 1004 ≤ h) (hu : h ≤ 1165) (hx : x ≤ 470000) :
    let k := (131071+h)
    let U := (16226664+244*h)
    let V := U+34-5*k
    volume k U 33 + 257516*k = 3689*(U+1) ∧
    volume k (V-x) 32 + 3375*x + 230164*k ≤ 3432*(V+1) := by
  intro k U V
  have hk : 0 < k := by unfold k; omega
  constructor
  · have h1 : 124 ≤ U/k := (Nat.le_div_iff_mul_le hk).mpr (by unfold U k; omega)
    have h2 : U/k < 125 := (Nat.div_lt_iff_lt_mul hk).mpr (by unfold U k; omega)
    have h := volume_form k U 33
    rw [show U/k=124 by omega,
        show mass 33 124 = 257516 by decide +kernel,
        show size 33 124 = 3689 by decide +kernel] at h
    exact h
  have h1 : 116 ≤ (V-x)/k := (Nat.le_div_iff_mul_le hk).mpr (by unfold V U k; omega)
  have h2 : (V-x)/k < 120 := (Nat.div_lt_iff_lt_mul hk).mpr (by unfold V U k; omega)
  have h := volume_form k (V-x) 32
  have hh : (V-x)/k=116 ∨ (V-x)/k=117 ∨ (V-x)/k=118 ∨ (V-x)/k=119 := by omega
  rcases hh with he|he|he|he
  · rw [he,show mass 32 116 = 218482 by decide +kernel,
        show size 32 116 = 3333 by decide +kernel] at h
    unfold V U k at *
    omega
  · rw [he,show mass 32 117 = 222343 by decide +kernel,
        show size 32 117 = 3366 by decide +kernel] at h
    unfold V U k at *
    omega
  · rw [he,show mass 32 118 = 226237 by decide +kernel,
        show size 32 118 = 3399 by decide +kernel] at h
    unfold V U k at *
    omega
  · rw [he,show mass 32 119 = 230164 by decide +kernel,
        show size 32 119 = 3432 by decide +kernel] at h
    unfold V U k at *
    omega

theorem renew80 {h x E S a b : ℕ}
    (hl : 1004 ≤ h) (hu : h ≤ 1165) (he : E ≤ 2*h)
    (ha : a ≤ 11000) (hb : b ≤ 80) (hs : 50*S+71*E ≤ 50*(2*262144+3*(131071+h)+1018)+71*x)
    (ht : S ≤ 6*262144) :
    let k := (131071+h)
    let U := (16226664+244*h)
    let V := U+34-5*k
    reserve h E (volume k U 33) (volume k (V-min x 470000) 32) S
      1065353216 12123 a b 157 151 103802 101332 2376 199189 177463 3366 := by
  intro k U V
  have hG := counts15 hl hu (min_le_right x 470000)
  dsimp only at hG
  unfold reserve
  unfold V U k
  apply enlarge (r:=11000) (s:=80) _ ha hb
  all_goals omega

theorem renew100 {h x E S a b : ℕ}
    (hl : 1004 ≤ h) (hu : h ≤ 1165) (he : E ≤ 2*h)
    (ha : a ≤ 11000) (hb : b ≤ 100) (hs : 50*S+71*E ≤ 50*(2*262144+3*(131071+h)+1018)+71*x)
    (ht : S ≤ 6*262144) :
    let k := (131071+h)
    let U := (16226664+244*h)
    let V := U+34-5*k
    reserve h E (volume k U 33) (volume k (V-min x 470000) 32) S
      1065353216 16528 a b 157 151 103802 101332 2376 199189 177463 3366 := by
  intro k U V
  have hG := counts15 hl hu (min_le_right x 470000)
  dsimp only at hG
  unfold reserve
  unfold V U k
  apply enlarge (r:=11000) (s:=100) _ ha hb
  all_goals omega


theorem low_rate {h x E S : ℕ} (hu : h ≤ 1165) (he : E ≤ 2*h)
    (hs : S+E ≤ 2*262144+3*(131071+h)+x) :
    50*S+71*E ≤ 50*(2*262144+3*(131071+h)+1018)+71*x := by omega
end Koala29.Contact.Q5
