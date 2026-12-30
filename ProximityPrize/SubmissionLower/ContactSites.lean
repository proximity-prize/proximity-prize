import ProximityPrize.SubmissionLower.ContactPolar
import ProximityPrize.SubmissionLower.ContactRational
set_option Elab.async false
set_option linter.all false

section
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
set_option maxHeartbeats 1700000
set_option maxRecDepth 15000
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
end

section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala29.Contact
open Polynomial Finset
open scoped Classical Polynomial
variable {e c d H q : ℕ} {K : Type} [Field K] {R : Type} [CommRing R]

structure Chart (K : Type) [Field K] where
  beta : K
  c : ℕ
  d : ℕ
  N₀ : K[X]
  N₁ : K[X]
  D₀ : K[X]
  D₁ : K[X]

namespace Chart
variable (p : Chart K)

def lift (x : K) (g : K[X]) : Space K := (taylor x g).map MvPolynomial.C
def bind (P Q : K[X]) := lift p.beta P + seed K p.c p.d * lift p.beta Q
def center : Center K :=
  ⟨lift p.beta X,p.bind p.N₀ p.N₁,p.bind p.D₀ p.D₁,
    p.bind p.N₀.derivative p.N₁.derivative * p.bind p.D₀ p.D₁ -
      p.bind p.N₀ p.N₁ * p.bind p.D₀.derivative p.D₁.derivative⟩

def N (s t : K) := p.N₀ + C (s^p.c*t^p.d)*p.N₁
def D (s t : K) := p.D₀ + C (s^p.c*t^p.d)*p.D₁

theorem lift_bounded (x : K) (g : K[X]) (e : ℕ) :
    Bounded e 0 0 0 (lift x g) := by
  unfold lift
  generalize taylor x g = v
  induction v using Polynomial.induction_on' with
  | add P Q hP hQ => rw [Polynomial.map_add]; exact hP.add hQ
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,Polynomial.map_mul,map_C,Polynomial.map_pow,map_X]
    have h := (bounded_scalar a e).mul ((bounded_X K e).pow n)
    rw [show algebraMap K (Space K) a = C (MvPolynomial.C a) by rfl] at h
    simpa only [mul_zero,zero_add] using h

theorem bind_bounded (P Q : K[X]) (e : ℕ) :
    Bounded e 0 p.c p.d (p.bind P Q) := by
  exact ((lift_bounded _ _ _).mono le_rfl (Nat.zero_le _) (Nat.zero_le _)).add
    ((bounded_seed _ _ _ _).mul (lift_bounded _ _ _))

theorem fits (e : ℕ) : p.center.Fits e p.c p.d := by
  refine ⟨lift_bounded _ _ _,p.bind_bounded _ _ _,p.bind_bounded _ _ _,?_⟩
  rw [two_mul,two_mul]
  exact Submodule.sub_mem _ ((p.bind_bounded _ _ _).mul (p.bind_bounded _ _ _))
    ((p.bind_bounded _ _ _).mul (p.bind_bounded _ _ _))

theorem emit_lift (φ : K[X] →+* R) (u v : R) (s t x : K) (g : K[X]) :
    emit φ u v s t (lift x g) = φ (taylor x g) := by
  have h : (emit φ u v s t).comp (Polynomial.mapRingHom MvPolynomial.C) = φ := by
    apply Polynomial.ringHom_ext
    · intro w
      simp [emit]
    simp
  exact RingHom.congr_fun h _

theorem emit_bind (φ : K[X] →+* R) (u v : R) (s t : K) (P Q : K[X]) :
    emit φ u v s t (p.bind P Q) =
      φ (taylor p.beta (P + C (s^p.c*t^p.d)*Q)) := by
  simp [bind,emit_lift,taylor_mul]

theorem time (φ : K[X] →+* R) (u v : R) (s t : K) :
    emit φ u v s t p.center.x = φ (X+C p.beta) := by
  simp only [center,emit_lift,taylor_X]

theorem first (φ : K[X] →+* R) (u v : R) (s t : K) :
    emit φ u v s t p.center.N = φ (taylor p.beta (p.N s t)) :=
  p.emit_bind _ _ _ _ _ _ _

theorem den (φ : K[X] →+* R) (u v : R) (s t : K) :
    emit φ u v s t p.center.D = φ (taylor p.beta (p.D s t)) :=
  p.emit_bind _ _ _ _ _ _ _

theorem wronskian (φ : K[X] →+* R) (u v : R) (s t : K) :
    emit φ u v s t p.center.W =
      φ (taylor p.beta ((p.N s t).derivative*p.D s t-p.N s t*(p.D s t).derivative)) := by
  simp only [center,map_sub,map_mul,emit_bind,N,D,derivative_add,derivative_C_mul,derivative_mul,derivative_C,zero_mul,mul_zero,zero_add,add_zero,taylor_mul]

theorem values (s t : K) (M : ℕ) :
    Values p.center p.beta s t (p.N s t) (p.D s t) M :=
  ⟨fun u v => p.time _ u v _ _,fun u v => p.first _ u v _ _,
   fun u v => p.den _ u v _ _,fun u v => p.wronskian _ u v _ _⟩

def frame (s t : K) : Polar.Frame K :=
  ⟨X+C p.beta,taylor p.beta (p.N s t),taylor p.beta (p.D s t),
    taylor p.beta ((p.N s t).derivative*p.D s t-p.N s t*(p.D s t).derivative),s,t⟩

theorem fixed (s t : K) : (p.frame s t).Fixed p.center :=
  ⟨fun v => p.time C X v s t,fun v => p.first C X v s t,
    fun v => p.den C X v s t,fun v => p.wronskian C X v s t⟩

theorem dry {s t : K} (h : (p.D s t).eval p.beta ≠ 0) :
    constantCoeff p.center.D ≠ 0 := by
  intro hz
  have hh := Polar.atU_test ![0,0,s,t] p.center.D
  change Polar.atU 0 (Polar.test s t (Polar.cc 0) p.center.D) = _ at hh
  have hD : Polar.test s t (Polar.cc 0) p.center.D = C (taylor p.beta (p.D s t)) :=
    p.den C X (Polar.cc 0) s t
  rw [hz,map_zero,hD,Polar.atU_C,taylor_eval,zero_add] at hh
  exact h hh

theorem time_zero : constantCoeff p.center.x = MvPolynomial.C p.beta := by
  simp [center,lift,taylor_X]

end Chart
end Koala29.Contact
end

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Koala29.Contact.Chart
open Polynomial
open scoped Classical Polynomial
variable {e q H k U m A B a b : ℕ} {K : Type} [Field K] {F : Global K}
variable {p : Chart K}

structure Datum (p : Chart K) (F : Global K) (e q H k U m A B a b : ℕ) : Prop where
  prim : ¬ MvPolynomial.X (0:Fin 5) - MvPolynomial.C p.beta ∣ F
  regular : (p.D 0 0).eval p.beta ≠ 0
  he : 0 < e
  hc : (e:K) ≠ 0
  hq : 0 < q
  floor : H ≤ U/k+m
  hA : a ≤ A
  hB : b ≤ B
  inside : Within H 1 a b F
  jet : ∀ i ∈ F.support, i 1+i 2 ≤ q

theorem order_pick {G : Space K} (n : ℕ) (h : ¬ X^(n+1) ∣ G) :
    ∃ i, orderAt G i := by
  induction n with
  | zero => exact ⟨0,by simp,h⟩
  | succ n ih =>
    by_cases hd : X^(n+1) ∣ G
    · exact ⟨n+1,hd,h⟩
    exact ih hd

namespace Datum
variable (h : Datum p F e q H k U m A B a b)
include h

theorem ready : Polar.Ready p.center F p.beta e H q :=
  ⟨p.dry h.regular,p.time_zero,fun s t => ⟨p.frame s t,p.fixed s t,rfl,rfl⟩,
   h.hc,h.he,h.hq,fun i hi => (h.inside i hi).1,h.jet,fun i hi => (h.inside i hi).2.1⟩

variable [Infinite K]

theorem exists_order : ∃ s, orderAt (p.center.pull e H F) s := by
  apply order_pick (e*q+1)
  intro hd
  have := h.ready.order h.prim hd
  omega

def localOrder := h.exists_order.choose

theorem order_upper : h.localOrder ≤ e*q+1 :=
  h.ready.order h.prim h.exists_order.choose_spec.1

theorem order_regular
    (hf : ¬ MvPolynomial.X (0:Fin 5)-MvPolynomial.C p.beta ∣ (F-Polar.freeze 2 0 F)) :
    h.localOrder ≤ e*q :=
  h.ready.regular hf h.exists_order.choose_spec.1

def node (M : ℕ) : Node F H k U m A B a b :=
  ⟨e,M,p.c,p.d,h.localOrder,p.center,h.he,p.fits _,h.exists_order.choose_spec,
    Nat.add_le_add (Nat.mul_le_mul_right p.c h.floor) h.hA,
    Nat.add_le_add (Nat.mul_le_mul_right p.d h.floor) h.hB⟩

theorem hits (M : ℕ) {s t : K} {g : K[X]} (hd : (p.D s t).eval p.beta ≠ 0)
    (hy : (X-C p.beta)^e ∣ p.D s t*g-p.N s t) :
    (h.node M).hits p.beta s t g :=
  ⟨h.hc,p.N s t,p.D s t,p.values s t M,hd,hy⟩

end Datum
end Koala29.Contact.Chart
end

set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace Koala29.Contact.Chart
open Polynomial
open scoped Classical Polynomial
variable {e q H k U m A B a b : ℕ} {K : Type} [Field K] {F : Global K}
variable {β r s t : K} {g h C₀ C₁ O : K[X]} {i : Fin 2}

def ordinary (β r : K) : Chart K := ⟨β,0,0,C r,0,1,0⟩

def side (i : Fin 2) (s t : K) : K := if i=0 then s else t

def pole (β : K) (i : Fin 2) (C₀ C₁ O : K[X]) : Chart K :=
  ⟨β,if i=0 then 1 else 0,if i=0 then 0 else 1,0,-O,C₀,C₁⟩

theorem ordinary_regular (β r : K) : ((ordinary β r).D 0 0).eval (ordinary β r).beta ≠ 0 := by
  simp [D,ordinary]

theorem ordinary_hit [Infinite K] (hd : (ordinary β r).Datum F 1 q H k U m A B a b)
    (M : ℕ) (hy : g.eval β = r) :
    (hd.node M).hits β s t g := by
  refine hd.hits M ?_ ?_
  · simp [D,ordinary]
  simp only [D,N,ordinary,pow_one,mul_zero,add_zero,one_mul]
  exact Polynomial.dvd_iff_isRoot.mpr (by simp [Polynomial.IsRoot,hy])

theorem pole_den (β : K) (i : Fin 2) (C₀ C₁ O : K[X]) (s t : K) :
    (pole β i C₀ C₁ O).D s t = C₀ + C (side i s t)*C₁ := by
  unfold D pole side
  split <;> simp

theorem pole_num (β : K) (i : Fin 2) (C₀ C₁ O : K[X]) (s t : K) :
    (pole β i C₀ C₁ O).N s t = -(C (side i s t)*O) := by
  unfold N pole side
  split <;> simp

theorem pole_regular (hh : IsCoprime (O*C₀) h) (hb : h.eval β = 0) :
    ((pole β i C₀ C₁ O).D 0 0).eval (pole β i C₀ C₁ O).beta ≠ 0 := by
  rw [pole_den]
  have hz : side i (0:K) 0=0 := by simp [side]
  rw [hz,map_zero,zero_mul,add_zero]
  change C₀.eval β ≠ 0
  intro hc
  obtain ⟨u,v,hv⟩ := hh
  have ht := congrArg (Polynomial.eval β) hv
  simp [hc,hb] at ht

theorem pole_hit [Infinite K] (hd : (pole β i C₀ C₁ O).Datum F e q H k U m A B a b)
    (M : ℕ) (hb : h.eval β = 0) (hp : (X-C β)^e ∣ h)
    (hc : IsCoprime (C₀+C (side i s t)*C₁) h)
    (hr : h ∣ (C₀+C (side i s t)*C₁)*g+C (side i s t)*O) :
    (hd.node M).hits β s t g := by
  refine hd.hits M ?_ ?_
  · rw [pole_den]
    change (C₀+C (side i s t)*C₁).eval β ≠ 0
    intro hz
    obtain ⟨u,v,hv⟩ := hc
    have ht := congrArg (Polynomial.eval β) hv
    rw [eval_add,eval_mul,eval_mul,hz,hb,eval_one] at ht
    simp at ht
  rw [pole_den,pole_num,sub_neg_eq_add]
  exact hp.trans hr

end Koala29.Contact.Chart
end

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
noncomputable section
namespace Koala29.Contact
open Finset Polynomial
open scoped Classical Polynomial
variable {K : Type} [Field K] {F : Global K}
variable {e q H k U m A B a b M g d r p v c j : ℕ}

/-- Count just those roots where the whole Z part vanishes. -/
def exceptionAt (F : Global K) (β : K) :=
  if MvPolynomial.X (0:Fin 5)-MvPolynomial.C β ∣ (F-Polar.freeze 2 0 F) then 1 else 0

theorem exceptionAt_le (F : Global K) (β : K) : exceptionAt F β ≤ 1 := by
  unfold exceptionAt; split <;> omega

/-- The exact price identity is supplied by Node.price_eq. -/
def ExactCharge (f : Node F H k U m A B a b → ℕ) : Prop :=
  ∀ n, f n + rank n.e (n.M-n.s) (m-1) *
    (((U/k+m)*n.c+A-(H*n.c+a))*((U/k+m)*n.d+B-(H*n.d+b))) =
      rank n.e n.M m * (((U/k+m)*n.c+A)*((U/k+m)*n.d+B))

variable [Infinite K] {x : Chart K} (u : x.Datum F e q H k U m A B a b)
variable {f : Node F H k U m A B a b → ℕ}

theorem Chart.Datum.control (u : x.Datum F e q H k U m A B a b) :
    u.localOrder ≤ e*q + exceptionAt F x.beta := by
  unfold exceptionAt
  split
  · exact u.order_upper
  · rw [add_zero]; exact u.order_regular ‹_›

theorem Chart.Datum.ordinary_price (u : x.Datum F 1 q H k U m A B a b)
    (hx : x.c=0) (hy : x.d=0) (hf : ExactCharge f) (hr : rank 1 M m = r) :
    f (u.node M) + rank 1 (M-u.localOrder) (m-1) * ((A-a)*(B-b)) = r*(A*B) := by
  have hh := hf (u.node M)
  simp only [Chart.Datum.node,hx,hy,mul_zero,zero_add,hr] at hh ⊢
  exact hh

theorem Chart.Datum.pole_price (u : x.Datum F e q H k U m A B a b)
    (hf : ExactCharge f) (hg : U/k+m=g) (hd : g=H+d)
    (hj : j=(j-q)+q) (hw : 2*(m-1) ≤ j-q)
    (hp : rank 1 j m = p) (hv : rank 1 (j-q) (m-1) = v)
    (hc : rank 1 (j-q+1) (m-1) = v+c) :
    f (u.node (e*j)) + e*v*((A-a+d*x.c)*(B-b+d*x.d)) ≤
      e*p*((A+g*x.c)*(B+g*x.d)) +
      exceptionAt F x.beta*c*((A-a+d*x.c)*(B-b+d*x.d)) := by
  have ha := u.hA
  have hb := u.hB
  have ia : A+g*x.c-(H*x.c+a) = A-a+d*x.c := by rw [hd,add_mul];omega
  have ib : B+g*x.d-(H*x.d+b) = B-b+d*x.d := by rw [hd,add_mul];omega
  have hsize : (A-a+d*x.c)*(B-b+d*x.d) ≤ (A+g*x.c)*(B+g*x.d) :=
    Nat.mul_le_mul (by omega) (by omega)
  refine pole_charge u.he hj hw (Nat.sub_le m 1) hsize (exceptionAt_le F x.beta)
    u.control hp hv hc ?_
  have hh := hf (u.node (e*j))
  simp only [Chart.Datum.node,hg,add_comm (g*x.c) A,add_comm (g*x.d) B,ia,ib] at hh
  exact hh

end Koala29.Contact
end

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
noncomputable section
namespace Koala29.Contact
open Polynomial Finset
open scoped Polynomial Classical

structure Side (K J : Type) [Field K] [Fintype J] (h : ℕ) where
  block : K[X]
  offset : K[X]
  constant : K[X]
  slope : K[X]
  det : IsCoprime (offset*constant) block
  β : J → K
  e : J → ℕ
  pos : ∀ t, 0 < e t
  cast : ∀ t, (e t:K) ≠ 0
  factor : ∀ t, (X-C (β t))^(e t) ∣ block
  weight : ∑ t, e t = h

structure Sites (K I J R : Type) [Field K] [Fintype I] [Fintype J] [Fintype R] (h : ℕ) where
  x : I → K
  r : I → K
  left : Side K J h
  right : Side K R h
  size : Fintype.card I = 262144
  separate : Function.Injective (Sum.elim x (Sum.elim left.β right.β))

structure Window {K : Type} [Field K] (F : Global K) (q H k U m A B a b : ℕ) : Prop where
  prim : ∀ β, ¬ MvPolynomial.X (0:Fin 5)-MvPolynomial.C β ∣ F
  hq : 0 < q
  floor : H ≤ U/k+m
  hA : a ≤ A
  hB : b ≤ B
  inside : Within H 1 a b F
  jet : ∀ i ∈ F.support, i 1+i 2 ≤ q

variable {K I J R : Type} [Field K] [Fintype I] [Fintype J] [Fintype R]
variable {F : Global K} {q H k U m A B a b h : ℕ}

namespace Side
variable (w : Side K J h)

def center (i : Fin 2) (z : J) :=
  Chart.pole (w.β z) i w.constant w.slope w.offset

theorem root (z : J) : w.block.eval (w.β z) = 0 := by
  have hx : X-C (w.β z) ∣ w.block := (dvd_pow_self _ (w.pos z).ne').trans (w.factor z)
  exact dvd_iff_isRoot.mp hx

def marks (s : K) (g : K[X]) :=
  IsCoprime (w.constant+C s*w.slope) w.block ∧
  w.block ∣ (w.constant+C s*w.slope)*g+C s*w.offset

theorem data (d : Window F q H k U m A B a b) (i : Fin 2) (z : J) :
    (w.center i z).Datum F (w.e z) q H k U m A B a b :=
  ⟨d.prim _,Chart.pole_regular w.det (w.root z),w.pos z,w.cast z,d.hq,d.floor,
    d.hA,d.hB,d.inside,d.jet⟩

theorem hit [Infinite K] (d : Window F q H k U m A B a b) (i : Fin 2) (z : J) (j : ℕ)
    {s t : K} {g : K[X]} (h : w.marks (Chart.side i s t) g) :
    ((w.data d i z).node (w.e z*j)).hits (w.β z) s t g :=
  Chart.pole_hit (w.data d i z) _ (w.root z) (w.factor z) h.1 h.2

def faults (F : Global K) := ∑ z, exceptionAt F (w.β z)
theorem faults_le (F : Global K) : w.faults F ≤ h := by
  exact (sum_le_sum (s:=univ) (f:=fun z => exceptionAt F (w.β z))
    (fun z _ => (exceptionAt_le F _).trans (w.pos z))).trans w.weight.le
end Side

namespace Sites
variable (z : Sites K I J R h)

def atSite : I ⊕ (J ⊕ R) → K := Sum.elim z.x (Sum.elim z.left.β z.right.β)
def faults (F : Global K) := z.left.faults F + z.right.faults F
theorem faults_le (F : Global K) : z.faults F ≤ 2*h := by
  rw [two_mul]; exact Nat.add_le_add (z.left.faults_le F) (z.right.faults_le F)

theorem data (d : Window F q H k U m A B a b) (i : I) :
    (Chart.ordinary (z.x i) (z.r i)).Datum F 1 q H k U m A B a b :=
  ⟨d.prim _,Chart.ordinary_regular _ _,by decide,by simp,d.hq,d.floor,
    d.hA,d.hB,d.inside,d.jet⟩

variable [Infinite K] (d : Window F q H k U m A B a b)

def contact (d : Window F q H k U m A B a b) :=
  ∑ i, (z.data d i).localOrder

theorem contact_le (d : Window F q H k U m A B a b) :
    z.contact d ≤ (q+1)*262144 := by
  have hbound : ∑ i, (z.data d i).localOrder ≤ ∑ _ : I, (q+1) :=
    sum_le_sum fun i _ => by simpa only [one_mul] using (z.data d i).order_upper
  simpa only [contact,sum_const,card_univ,z.size,Nat.nsmul_eq_mul,mul_comm 262144] using hbound

def nodes (d : Window F q H k U m A B a b) (M j : ℕ) :
    I ⊕ (J ⊕ R) → Node F H k U m A B a b :=
  Sum.elim (fun i => (z.data d i).node M)
    (Sum.elim (fun i => (z.left.data d 0 i).node (z.left.e i*j))
              (fun i => (z.right.data d 1 i).node (z.right.e i*j)))

def marked (T : ℕ) (s t : K) (g : K[X]) :=
  (∃ u : Finset I, T ≤ u.card ∧ ∀ i ∈ u, g.eval (z.x i) = z.r i) ∧
  z.left.marks s g ∧ z.right.marks t g

theorem hits (d : Window F q H k U m A B a b) (M j : ℕ)
    {T : ℕ} {s t : K} {g : K[X]} (hgood : z.marked T s t g)
    (hU : U < M*T+2*h*j) :
    ∃ u : Finset (I ⊕ (J ⊕ R)), Set.InjOn z.atSite u ∧
      (∀ i ∈ u, (z.nodes d M j i).hits (z.atSite i) s t g) ∧
      U < ∑ i ∈ u, (z.nodes d M j i).M := by
  obtain ⟨⟨u,hu,hphys⟩,hl,hr⟩ := hgood
  refine ⟨u.disjSum (univ.disjSum univ),z.separate.injOn,?_,?_⟩
  · rintro (i|i|i) hi
    · exact Chart.ordinary_hit (z.data d i) M (hphys i (by simpa using hi))
    · exact z.left.hit d 0 i j (s:=s) (t:=t) hl
    · exact z.right.hit d 1 i j (s:=s) (t:=t) hr
  rw [sum_disjSum,sum_disjSum]
  simp only [nodes,Sum.elim_inl,Sum.elim_inr,Chart.Datum.node,sum_const,Nat.nsmul_eq_mul,
    ← sum_mul,z.left.weight,z.right.weight]
  have := Nat.mul_le_mul_left M hu
  rw [mul_comm u.card]
  rw [two_mul,add_mul] at hU
  omega
end Sites
end Koala29.Contact
end

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 14000
noncomputable section
namespace Koala29.Contact
open Polynomial Finset
open scoped Polynomial Classical
variable {K I J R : Type} [Field K] [Fintype I] [Fintype J] [Fintype R] {h : ℕ}

abbrev RootsOf (P : K[X]) := ↥(P.roots.toFinset)

def Side.fromRoots (P C₀ C₁ O : K[X]) (hP : P.Splits) (hd : P.natDegree = h)
    (ho : IsCoprime (O*C₀) P)
    (hn : ∀ n : ℕ, 0<n → n≤h → (n:K) ≠ 0) :
    Side K (RootsOf P) h := by
  have hlen : P.roots.card=h := hP.natDegree_eq_card_roots.symm.trans hd
  have hp (t : RootsOf P) : 0 < P.roots.count t.val :=
    Multiset.count_pos.mpr (Multiset.mem_toFinset.mp t.property)
  refine ⟨P,O,C₀,C₁,ho,Subtype.val,fun t => P.roots.count t.val,hp,?_,?_,?_⟩
  · intro t
    exact hn _ (hp t) ((Multiset.count_le_card _ _).trans hlen.le)
  · intro t
    rw [Polynomial.count_roots]
    exact pow_rootMultiplicity_dvd P t.val
  rw [Finset.sum_coe_sort P.roots.toFinset (fun t => P.roots.count t)]
  exact (Multiset.toFinset_sum_count_eq P.roots).trans hlen

theorem sum_inj {x : I → K} {y : J → K} (hx : Function.Injective x)
    (hy : Function.Injective y) (hn : ∀ i j, x i ≠ y j) :
    Function.Injective (Sum.elim x y) := by
  rintro (i|i) (j|j) h
  · exact congrArg Sum.inl (hx h)
  · exact (hn i j h).elim
  · exact (hn j i h.symm).elim
  · exact congrArg Sum.inr (hy h)

theorem Side.distinct (L : Side K J h) (P : Side K R h) (hsep : IsCoprime L.block P.block)
    (i : J) (j : R) : L.β i ≠ P.β j := by
  intro h
  have hr := P.root j
  rw [← h] at hr
  obtain ⟨u,v,hv⟩ := hsep
  have he := congrArg (Polynomial.eval (L.β i)) hv
  simp [L.root i,hr] at he

def Sites.fromSides (x r : I → K) (L : Side K J h) (P : Side K R h)
    (hi : Fintype.card I = 262144)
    (hx : Function.Injective x)
    (hl : Function.Injective L.β) (hp : Function.Injective P.β)
    (hs : IsCoprime L.block P.block)
    (h₁ : ∀ i, L.block.eval (x i) ≠ 0) (h₂ : ∀ i, P.block.eval (x i) ≠ 0) :
    Sites K I J R h := by
  refine ⟨x,r,L,P,hi,sum_inj hx (sum_inj hl hp (L.distinct P hs)) ?_⟩
  rintro i (j|j) he
  · apply h₁ i
    rw [he]
    exact L.root j
  · apply h₂ i
    rw [he]
    exact P.root j

end Koala29.Contact
end

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 14000
noncomputable section
namespace Koala29.Contact.Sites
open Finset
open scoped Classical
variable {K I J R : Type} [Field K] [Infinite K] [Fintype I] [Fintype J] [Fintype R]
variable {F : Global K} {q H k U m A B a b h : ℕ}
variable {g d r w t p v c G V j M : ℕ}

theorem total_price (z : Sites K I J R h)
    (u : Window F q H k U m A B a b) (f : Node F H k U m A B a b → ℕ) (hf : ExactCharge f)
    (hb : B-b ≤ A-a) (hg : U/k+m=g) (hd : g=H+d)
    (hj : j=(j-q)+q) (hw : 2*(m-1) ≤ j-q)
    (hr : rank 1 M m = r) (hp : rank 1 j m = p)
    (hv : rank 1 (j-q) (m-1) = v) (hc : rank 1 (j-q+1) (m-1) = v+c)
    (hs : ∀ s ≤ q+1, w ≤ rank 1 (M-s) (m-1) + t*s)
    (hC : reserve h (z.faults F) G V (z.contact u) A B a b g d r w t p v c) :
    V*(A-a)*(B-b) + ∑ i, f (z.nodes u M j i) < G*A*B := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,add_comm (V*(A-a)*(B-b)),← add_assoc,
      mul_assoc V]
  refine enough hb (E₁:=z.left.faults F) (E₂:=z.right.faults F) rfl hC ?_ ?_ ?_
  · refine physical_total univ (fun i => (z.data u i).localOrder)
      (fun i => f ((z.data u i).node M)) ?_ rfl (m:=m-1) (M:=M) ?_ ?_
    · rw [card_univ,z.size]
    · intro i _
      exact hs _ (by simpa only [one_mul] using (z.data u i).order_upper)
    exact fun i _ => (z.data u i).ordinary_price rfl rfl hf hr
  · refine pole_total univ z.left.e (fun i => exceptionAt F (z.left.β i))
      (fun i => f ((z.left.data u 0 i).node (z.left.e i*j))) z.left.weight rfl ?_
    intro i _
    have h0 := (z.left.data u 0 i).pole_price hf hg hd hj hw hp hv hc
    have h1 : (z.left.center 0 i).c=1 := rfl
    have h2 : (z.left.center 0 i).d=0 := rfl
    simp only [h1,h2,mul_one,mul_zero,add_zero] at h0
    exact h0
  · refine pole_total univ z.right.e (fun i => exceptionAt F (z.right.β i))
      (fun i => f ((z.right.data u 1 i).node (z.right.e i*j))) z.right.weight rfl ?_
    intro i _
    have h0 := (z.right.data u 1 i).pole_price hf hg hd hj hw hp hv hc
    have h1 : (z.right.center 1 i).c=0 := rfl
    have h2 : (z.right.center 1 i).d=1 := rfl
    simp only [h1,h2,mul_one,mul_zero,add_zero] at h0
    rw [mul_comm A] at h0
    exact h0
end Koala29.Contact.Sites
end

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 15000
noncomputable section
namespace Koala29.Contact
open Finset
open scoped Classical
variable {K I J R : Type} [Field K] [Infinite K] [Fintype I] [Fintype J] [Fintype R]
variable {F : Global K} {q H k U m A B a b h x Y : ℕ}

def Sites.affordable (z : Sites K I J R h)
    (u : Window F q H k U m A B a b) (M j Y : ℕ) :=
  ∀ f : Node F H k U m A B a b → ℕ, ExactCharge f →
    volume k (U-Y+m) (m-1)*(A-a)*(B-b) + ∑ i, f (z.nodes u M j i) < volume k U m*A*B

namespace Q5
theorem floorreserve {h : ℕ} (hl : 968 ≤ h) (hu : h ≤ 1211) : (16225754+244*h)/(131071+h)=124 := by
  have hk : 0 < (131071+h) := by omega
  have h1 : 124 ≤ (16225754+244*h)/(131071+h) := (Nat.le_div_iff_mul_le hk).mpr (by omega)
  have h2 : (16225754+244*h)/(131071+h) < 125 := (Nat.div_lt_iff_lt_mul hk).mpr (by omega)
  omega

theorem costreserve_80 (z : Sites K I J R h)
    (u : Window F 5 6 (131071+h) (16225754+244*h) 33 1065353216 12123 a b)
    (hl : 968 ≤ h) (hu : h ≤ 1211) (ha : a ≤ 11000) (hb : b ≤ 80)
    (hx : 5*(131071+h)-1+x ≤ Y)
    (hs : 50*z.contact u+71*z.faults F ≤ 50*(2*262144+3*(131071+h)+800)+71*x) :
    z.affordable u 91 122 Y := by
  intro f hf
  obtain ⟨hr,hp,hv,hc⟩ := ranks
  have hU : (16225754+244*h)/(131071+h)+33=157 := by rw [floorreserve hl hu]
  have hC := reserve80 hl hu (z.faults_le F) ha hb hs (z.contact_le u)
  dsimp only at hC
  have hz := z.total_price u f hf (by omega) hU (by decide : 157=6+151)
    (M:=91) (j:=122) (c:=3366) (by decide) (by decide) hr hp hv hc physical hC
  refine lt_of_le_of_lt ?_ hz
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_right
  exact volume_mono _ _ (by omega)

theorem costreserve_100 (z : Sites K I J R h)
    (u : Window F 5 6 (131071+h) (16225754+244*h) 33 1065353216 16528 a b)
    (hl : 968 ≤ h) (hu : h ≤ 1211) (ha : a ≤ 11000) (hb : b ≤ 100)
    (hx : 5*(131071+h)-1+x ≤ Y)
    (hs : 50*z.contact u+71*z.faults F ≤ 50*(2*262144+3*(131071+h)+800)+71*x) :
    z.affordable u 91 122 Y := by
  intro f hf
  obtain ⟨hr,hp,hv,hc⟩ := ranks
  have hU : (16225754+244*h)/(131071+h)+33=157 := by rw [floorreserve hl hu]
  have hC := reserve100 hl hu (z.faults_le F) ha hb hs (z.contact_le u)
  dsimp only at hC
  have hz := z.total_price u f hf (by omega) hU (by decide : 157=6+151)
    (M:=91) (j:=122) (c:=3366) (by decide) (by decide) hr hp hv hc physical hC
  refine lt_of_le_of_lt ?_ hz
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_right
  exact volume_mono _ _ (by omega)
end Q5
namespace Q5
theorem floorrenew {h : ℕ} (hl : 1004 ≤ h) (hu : h ≤ 1165) : (16226664+244*h)/(131071+h)=124 := by
  have hk : 0 < (131071+h) := by omega
  have h1 : 124 ≤ (16226664+244*h)/(131071+h) := (Nat.le_div_iff_mul_le hk).mpr (by omega)
  have h2 : (16226664+244*h)/(131071+h) < 125 := (Nat.div_lt_iff_lt_mul hk).mpr (by omega)
  omega

theorem costrenew_80 (z : Sites K I J R h)
    (u : Window F 5 6 (131071+h) (16226664+244*h) 33 1065353216 12123 a b)
    (hl : 1004 ≤ h) (hu : h ≤ 1165) (ha : a ≤ 11000) (hb : b ≤ 80)
    (hx : 5*(131071+h)-1+x ≤ Y)
    (hs : 50*z.contact u+71*z.faults F ≤ 50*(2*262144+3*(131071+h)+1018)+71*x) :
    z.affordable u 91 122 Y := by
  intro f hf
  obtain ⟨hr,hp,hv,hc⟩ := ranks
  have hU : (16226664+244*h)/(131071+h)+33=157 := by rw [floorrenew hl hu]
  have hC := renew80 hl hu (z.faults_le F) ha hb hs (z.contact_le u)
  dsimp only at hC
  have hz := z.total_price u f hf (by omega) hU (by decide : 157=6+151)
    (M:=91) (j:=122) (c:=3366) (by decide) (by decide) hr hp hv hc physical hC
  refine lt_of_le_of_lt ?_ hz
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_right
  exact volume_mono _ _ (by omega)

theorem costrenew_100 (z : Sites K I J R h)
    (u : Window F 5 6 (131071+h) (16226664+244*h) 33 1065353216 16528 a b)
    (hl : 1004 ≤ h) (hu : h ≤ 1165) (ha : a ≤ 11000) (hb : b ≤ 100)
    (hx : 5*(131071+h)-1+x ≤ Y)
    (hs : 50*z.contact u+71*z.faults F ≤ 50*(2*262144+3*(131071+h)+1018)+71*x) :
    z.affordable u 91 122 Y := by
  intro f hf
  obtain ⟨hr,hp,hv,hc⟩ := ranks
  have hU : (16226664+244*h)/(131071+h)+33=157 := by rw [floorrenew hl hu]
  have hC := renew100 hl hu (z.faults_le F) ha hb hs (z.contact_le u)
  dsimp only at hC
  have hz := z.total_price u f hf (by omega) hU (by decide : 157=6+151)
    (M:=91) (j:=122) (c:=3366) (by decide) (by decide) hr hp hv hc physical hC
  refine lt_of_le_of_lt ?_ hz
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_right
  exact volume_mono _ _ (by omega)
end Q5
namespace Q6
theorem floorreserve {h : ℕ} (hl : 968 ≤ h) (hu : h ≤ 1211) : (19970159+300*h)/(131071+h)=153 := by
  have hk : 0 < (131071+h) := by omega
  have h1 : 153 ≤ (19970159+300*h)/(131071+h) := (Nat.le_div_iff_mul_le hk).mpr (by omega)
  have h2 : (19970159+300*h)/(131071+h) < 154 := (Nat.div_lt_iff_lt_mul hk).mpr (by omega)
  omega

theorem costreserve_24 (z : Sites K I J R h)
    (u : Window F 6 7 (131071+h) (19970159+300*h) 53 1065353216 8175 a b)
    (hl : 968 ≤ h) (hu : h ≤ 1211) (ha : a ≤ 11000) (hb : b ≤ 24)
    (hx : 6*(131071+h)-1+x ≤ Y)
    (hs : 20*z.contact u+29*z.faults F ≤ 20*(3*262144+327700)+29*x) :
    z.affordable u 112 150 Y := by
  intro f hf
  obtain ⟨hr,hp,hv,hc⟩ := ranks
  have hU : (19970159+300*h)/(131071+h)+53=206 := by rw [floorreserve hl hu]
  have hC := reserve24 hl hu (z.faults_le F) ha hb hs (z.contact_le u)
  dsimp only at hC
  have hz := z.total_price u f hf (by omega) hU (by decide : 206=7+199)
    (M:=112) (j:=150) (c:=6307) (by decide) (by decide) hr hp hv hc physical hC
  refine lt_of_le_of_lt ?_ hz
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_right
  exact volume_mono _ _ (by omega)
end Q6
end Koala29.Contact
end

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Koala29.Contact
open Finset MvPolynomial
open scoped Classical
variable {K I J R E τ : Type} [Field K] [Infinite K] [Field E] [Fintype I] [Fintype J] [Fintype R]
variable {F : Global K} {q H k U m A B a b h M j p T : ℕ}

theorem Window.of_prime (hF : Prime F) (hz : degreeOf 2 F=1)
    (hq : F.support.sup Koala29.Contact.jet = q+1) (ha : degreeOf 3 F ≤ A) (hb : degreeOf 4 F ≤ B)
    (hv : q+2 ≤ U/k+m) :
    Window F (q+1) (q+2) k U m A B (degreeOf 3 F) (degreeOf 4 F) := by
  refine ⟨horizontal hF hz,Nat.succ_pos _,hv,ha,hb,(split_form hz hq.le le_rfl le_rfl).1,?_⟩
  exact fun i hi => (Finset.le_sup (f:=Koala29.Contact.jet) hi).trans hq.le

theorem Sites.price_graph (z : Sites K I J R h)
    (u : Window F (q+1) (q+2) k U m A B (degreeOf 3 F) (degreeOf 4 F))
    (hF : Prime F) (hz : degreeOf 2 F=1) (hq : F.support.sup Koala29.Contact.jet = q+1)
    (hp : z.affordable u M j (altitude k F))
    (hk : 0<k) (hm : 0<m) (hA : 0<A) (hB : 0<B)
    (hwidth : A-1+m*degreeOf 3 F < p)
    (φ : Polynomial K →+* E) (hφ : Function.Injective φ)
    (Δ : Finset τ) (g : τ → Polynomial K) (s : τ → K)
    (hg : ∀ t ∈ Δ, (g t).natDegree ≤ k)
    (hon : ∀ t ∈ Δ, sample (g t) (s t) (s t ^ p) F = 0)
    (hits : ∀ t ∈ Δ, z.marked T (s t) (s t ^ p) (g t)) (hU : U < M*T+2*h*j)
    {w : ℚ} (hquote : Quote Δ (fun t => ![φ (Polynomial.C (s t)),φ (g t)]) w) (hw : 0 ≤ w)
    (hmax : w * (↑(U/k+m*q)) ≤ 1/50) :
    Δ.card ≤ (9*(U/k+m*q)+1)*(A-1+m*degreeOf 3 F+p*(B-1+m*degreeOf 4 F))+(U/k+m*q) := by
  obtain ⟨hw',he,hP,hQ,hne⟩ := split_form hz hq.le (le_refl (degreeOf 3 F)) (le_refl (degreeOf 4 F))
  have hprice := hp (fun n => n.price) (fun n => n.price_eq hw' hm)
  apply hquote.price hw hmax
  exact curve (z.nodes u M j) φ hφ hk hm hA hB hF hz he hP hQ hne hw' hprice
    hwidth Δ g s z.atSite hg hon (fun t ht => z.hits u M j (hits t ht) hU)

def Sites.atOrder (z : Sites K I J R h) (F : Global K) (H : ℕ) (r : I → ℕ) :=
  ∀ i, orderAt ((Chart.ordinary (z.x i) (z.r i)).center.pull 1 H F) (r i)

theorem Sites.hasOrder (z : Sites K I J R h) (u : Window F q H k U m A B a b) :
    z.atOrder F H (fun i => (z.data u i).localOrder) :=
  fun i => (z.data u i).exists_order.choose_spec

end Koala29.Contact
end

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000
noncomputable section
namespace Koala29.Contact
open Finset MvPolynomial
open scoped Classical
variable {K I J R E τ : Type} [Field K] [Infinite K] [Field E] [Fintype I] [Fintype J] [Fintype R]
variable {F : Global K} {h x : ℕ}

namespace Q5

theorem graph_reserve_80 (z : Sites K I J R h)
    (hl : 968 ≤ h) (hu : h ≤ 1211) (hF : Prime F)
    (hz : degreeOf 2 F=1) (hq : F.support.sup jet=5)
    (ha : degreeOf 3 F ≤ 11000) (hb : degreeOf 4 F ≤ 80)
    (hx : 5*(131071+h)-1+x ≤ altitude (131071+h) F)
    (hs : ∀ r : I → ℕ, z.atOrder F 6 r → 50*(∑ i, r i)+71*z.faults F ≤ 50*(2*262144+3*(131071+h)+800)+71*x)
    (φ : Polynomial K →+* E) (hφ : Function.Injective φ)
    (Δ : Finset τ) (g : τ → Polynomial K) (s : τ → K)
    (hg : ∀ t ∈ Δ, (g t).natDegree ≤ (131071+h))
    (hon : ∀ t ∈ Δ, sample (g t) (s t) (s t ^ 2130706433) F = 0)
    (hits : ∀ t ∈ Δ, z.marked 178305 (s t) (s t ^ 2130706433) (g t))
    {w : ℚ} (hquote : Quote Δ (fun t => ![φ (Polynomial.C (s t)),φ (g t)]) w)
    (hw : 0 ≤ w) (hmax : w * 256 ≤ 1/50) :
    Δ.card + 2130706433*2900*degreeOf 4 F < 730*100000000000000 := by
  have hh := floorreserve hl hu
  have u := Window.of_prime (q:=4) (A:=1065353216) (B:=12123)
    (k:=(131071+h)) (U:=(16225754+244*h)) (m:=33) hF hz hq (by omega) (by omega) (by omega)
  have hcost := costreserve_80 z u hl hu ha hb hx (hs _ (z.hasOrder u))
  obtain ⟨hwide,hfee⟩ := bill80 ha hb
  have hh' : (16225754+244*h)/(131071+h)+33*4=256 := by omega
  have hc := z.price_graph (q:=4) u hF hz hq hcost (by omega) (by decide)
    (by decide) (by decide) hwide φ hφ Δ g s hg hon hits (by omega)
    hquote hw (by rw [hh'];norm_num;exact hmax)
  rw [hh'] at hc
  omega

theorem graph_reserve_100 (z : Sites K I J R h)
    (hl : 968 ≤ h) (hu : h ≤ 1211) (hF : Prime F)
    (hz : degreeOf 2 F=1) (hq : F.support.sup jet=5)
    (ha : degreeOf 3 F ≤ 11000) (hb : degreeOf 4 F ≤ 100)
    (hx : 5*(131071+h)-1+x ≤ altitude (131071+h) F)
    (hs : ∀ r : I → ℕ, z.atOrder F 6 r → 50*(∑ i, r i)+71*z.faults F ≤ 50*(2*262144+3*(131071+h)+800)+71*x)
    (φ : Polynomial K →+* E) (hφ : Function.Injective φ)
    (Δ : Finset τ) (g : τ → Polynomial K) (s : τ → K)
    (hg : ∀ t ∈ Δ, (g t).natDegree ≤ (131071+h))
    (hon : ∀ t ∈ Δ, sample (g t) (s t) (s t ^ 2130706433) F = 0)
    (hits : ∀ t ∈ Δ, z.marked 178305 (s t) (s t ^ 2130706433) (g t))
    {w : ℚ} (hquote : Quote Δ (fun t => ![φ (Polynomial.C (s t)),φ (g t)]) w)
    (hw : 0 ≤ w) (hmax : w * 256 ≤ 1/50) :
    Δ.card + 2130706433*2900*degreeOf 4 F < 980*100000000000000 := by
  have hh := floorreserve hl hu
  have u := Window.of_prime (q:=4) (A:=1065353216) (B:=16528)
    (k:=(131071+h)) (U:=(16225754+244*h)) (m:=33) hF hz hq (by omega) (by omega) (by omega)
  have hcost := costreserve_100 z u hl hu ha hb hx (hs _ (z.hasOrder u))
  obtain ⟨hwide,hfee⟩ := bill100 ha hb
  have hh' : (16225754+244*h)/(131071+h)+33*4=256 := by omega
  have hc := z.price_graph (q:=4) u hF hz hq hcost (by omega) (by decide)
    (by decide) (by decide) hwide φ hφ Δ g s hg hon hits (by omega)
    hquote hw (by rw [hh'];norm_num;exact hmax)
  rw [hh'] at hc
  omega
end Q5

namespace Q5

theorem graph_renew_80 (z : Sites K I J R h)
    (hl : 1004 ≤ h) (hu : h ≤ 1165) (hF : Prime F)
    (hz : degreeOf 2 F=1) (hq : F.support.sup jet=5)
    (ha : degreeOf 3 F ≤ 11000) (hb : degreeOf 4 F ≤ 80)
    (hx : 5*(131071+h)-1+x ≤ altitude (131071+h) F)
    (hs : ∀ r : I → ℕ, z.atOrder F 6 r → 50*(∑ i, r i)+71*z.faults F ≤ 50*(2*262144+3*(131071+h)+1018)+71*x)
    (φ : Polynomial K →+* E) (hφ : Function.Injective φ)
    (Δ : Finset τ) (g : τ → Polynomial K) (s : τ → K)
    (hg : ∀ t ∈ Δ, (g t).natDegree ≤ (131071+h))
    (hon : ∀ t ∈ Δ, sample (g t) (s t) (s t ^ 2130706433) F = 0)
    (hits : ∀ t ∈ Δ, z.marked 178315 (s t) (s t ^ 2130706433) (g t))
    {w : ℚ} (hquote : Quote Δ (fun t => ![φ (Polynomial.C (s t)),φ (g t)]) w)
    (hw : 0 ≤ w) (hmax : w * 256 ≤ 1/50) :
    Δ.card + 2130706433*2900*degreeOf 4 F < 730*100000000000000 := by
  have hh := floorrenew hl hu
  have u := Window.of_prime (q:=4) (A:=1065353216) (B:=12123)
    (k:=(131071+h)) (U:=(16226664+244*h)) (m:=33) hF hz hq (by omega) (by omega) (by omega)
  have hcost := costrenew_80 z u hl hu ha hb hx (hs _ (z.hasOrder u))
  obtain ⟨hwide,hfee⟩ := bill80 ha hb
  have hh' : (16226664+244*h)/(131071+h)+33*4=256 := by omega
  have hc := z.price_graph (q:=4) u hF hz hq hcost (by omega) (by decide)
    (by decide) (by decide) hwide φ hφ Δ g s hg hon hits (by omega)
    hquote hw (by rw [hh'];norm_num;exact hmax)
  rw [hh'] at hc
  omega

theorem graph_renew_100 (z : Sites K I J R h)
    (hl : 1004 ≤ h) (hu : h ≤ 1165) (hF : Prime F)
    (hz : degreeOf 2 F=1) (hq : F.support.sup jet=5)
    (ha : degreeOf 3 F ≤ 11000) (hb : degreeOf 4 F ≤ 100)
    (hx : 5*(131071+h)-1+x ≤ altitude (131071+h) F)
    (hs : ∀ r : I → ℕ, z.atOrder F 6 r → 50*(∑ i, r i)+71*z.faults F ≤ 50*(2*262144+3*(131071+h)+1018)+71*x)
    (φ : Polynomial K →+* E) (hφ : Function.Injective φ)
    (Δ : Finset τ) (g : τ → Polynomial K) (s : τ → K)
    (hg : ∀ t ∈ Δ, (g t).natDegree ≤ (131071+h))
    (hon : ∀ t ∈ Δ, sample (g t) (s t) (s t ^ 2130706433) F = 0)
    (hits : ∀ t ∈ Δ, z.marked 178315 (s t) (s t ^ 2130706433) (g t))
    {w : ℚ} (hquote : Quote Δ (fun t => ![φ (Polynomial.C (s t)),φ (g t)]) w)
    (hw : 0 ≤ w) (hmax : w * 256 ≤ 1/50) :
    Δ.card + 2130706433*2900*degreeOf 4 F < 980*100000000000000 := by
  have hh := floorrenew hl hu
  have u := Window.of_prime (q:=4) (A:=1065353216) (B:=16528)
    (k:=(131071+h)) (U:=(16226664+244*h)) (m:=33) hF hz hq (by omega) (by omega) (by omega)
  have hcost := costrenew_100 z u hl hu ha hb hx (hs _ (z.hasOrder u))
  obtain ⟨hwide,hfee⟩ := bill100 ha hb
  have hh' : (16226664+244*h)/(131071+h)+33*4=256 := by omega
  have hc := z.price_graph (q:=4) u hF hz hq hcost (by omega) (by decide)
    (by decide) (by decide) hwide φ hφ Δ g s hg hon hits (by omega)
    hquote hw (by rw [hh'];norm_num;exact hmax)
  rw [hh'] at hc
  omega
end Q5

namespace Q6

theorem graph_reserve_24 (z : Sites K I J R h)
    (hl : 968 ≤ h) (hu : h ≤ 1211) (hF : Prime F)
    (hz : degreeOf 2 F=1) (hq : F.support.sup jet=6)
    (ha : degreeOf 3 F ≤ 11000) (hb : degreeOf 4 F ≤ 24)
    (hx : 6*(131071+h)-1+x ≤ altitude (131071+h) F)
    (hs : ∀ r : I → ℕ, z.atOrder F 7 r → 20*(∑ i, r i)+29*z.faults F ≤ 20*(3*262144+327700)+29*x)
    (φ : Polynomial K →+* E) (hφ : Function.Injective φ)
    (Δ : Finset τ) (g : τ → Polynomial K) (s : τ → K)
    (hg : ∀ t ∈ Δ, (g t).natDegree ≤ (131071+h))
    (hon : ∀ t ∈ Δ, sample (g t) (s t) (s t ^ 2130706433) F = 0)
    (hits : ∀ t ∈ Δ, z.marked 178305 (s t) (s t ^ 2130706433) (g t))
    {w : ℚ} (hquote : Quote Δ (fun t => ![φ (Polynomial.C (s t)),φ (g t)]) w)
    (hw : 0 ≤ w) (hmax : w * 418 ≤ 1/50) :
    Δ.card + 2130706433*5000*degreeOf 4 F < 760*100000000000000 := by
  have hh := floorreserve hl hu
  have u := Window.of_prime (q:=5) (A:=1065353216) (B:=8175)
    (k:=(131071+h)) (U:=(19970159+300*h)) (m:=53) hF hz hq (by omega) (by omega) (by omega)
  have hcost := costreserve_24 z u hl hu ha hb hx (hs _ (z.hasOrder u))
  obtain ⟨hwide,hfee⟩ := bill24 ha hb
  have hh' : (19970159+300*h)/(131071+h)+53*5=418 := by omega
  have hc := z.price_graph (q:=5) u hF hz hq hcost (by omega) (by decide)
    (by decide) (by decide) hwide φ hφ Δ g s hg hon hits (by omega)
    hquote hw (by rw [hh'];norm_num;exact hmax)
  rw [hh'] at hc
  omega
end Q6

end Koala29.Contact
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 15000
noncomputable section
namespace Koala29.Contact
open Polynomial Finset
open scoped Classical Polynomial
variable {K I J R : Type} [Field K] [Fintype I] [Fintype J] [Fintype R]
variable {F : Global K} {h H q : ℕ} {s : I → ℕ} {z : Sites K I J R h}

theorem Chart.ordinary_center (β r : K) :
    (Chart.ordinary β r).center = Rational.ordinaryCenter β r := by
  simp [Chart.ordinary,Chart.center,Chart.bind,Chart.lift,Rational.ordinaryCenter,taylor_X]

theorem Sites.atOrder.rows (ho : z.atOrder F H s)
    (hz : MvPolynomial.degreeOf 2 F=1) (i : I) (v : Polar.R (Rational.Param K)) :
    Polar.t _ ^ (s i) ∣ Polar.sample 1
      (Rational.shift (z.x i) (z.r i) (Rational.bi K (layer 0 F)))
      (Rational.shift (z.x i) (z.r i) (Rational.bi K (layer 1 F))) v := by
  have hd := (ho i).1
  rw [Chart.ordinary_center] at hd
  simpa only [Polar.sample,Polar.t,Polar.dilate,Nat.sub_self,pow_zero,one_mul,pow_one,
    Rational.dilate_apply] using Rational.local_divides hz hd v

theorem Sites.atOrder.upper [Infinite K] (ho : z.atOrder F (q+1) s)
    (hz : MvPolynomial.degreeOf 2 F=1) (hF : Prime F)
    (hq : F.support.sup jet=q) (i : I) : s i ≤ q+1 := by
  have hjet : ∀ j ∈ F.support, j 1+j 2 ≤ q :=
    fun _ hj => (le_sup (f:=jet) hj).trans hq.le
  have hpos : 0 < q := by
    have h : MvPolynomial.degreeOf 2 F ≤ q := MvPolynomial.degreeOf_le_iff.mpr <|
      fun j hj => (Nat.le_add_left _ _).trans (hjet j hj)
    omega
  have hwhole : Within (q+1) 1 (MvPolynomial.degreeOf 3 F) (MvPolynomial.degreeOf 4 F) F := by
    intro j hj
    have hz' := (MvPolynomial.monomial_le_degreeOf 2 hj).trans hz.le
    have := hjet j hj
    exact ⟨by omega,hz',MvPolynomial.monomial_le_degreeOf 3 hj,
      MvPolynomial.monomial_le_degreeOf 4 hj⟩
  have d : Window F q (q+1) 1 (q+1) 0 (MvPolynomial.degreeOf 3 F) (MvPolynomial.degreeOf 4 F)
      (MvPolynomial.degreeOf 3 F) (MvPolynomial.degreeOf 4 F) :=
    ⟨horizontal hF hz,hpos,by simp,le_rfl,le_rfl,hwhole,hjet⟩
  have e := z.data d i
  simpa only [one_mul] using e.ready.order e.prim (ho i).1

end Koala29.Contact
end
end
