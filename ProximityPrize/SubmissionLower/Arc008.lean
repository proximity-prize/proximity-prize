-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Arc007
set_option linter.all false

set_option Elab.async false
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false

/- AsterRayPhase71 -/
section
/-! Extract along the remaining ray and a fixed origin. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

variable {k : ℕ}

theorem fetch_both (δ : Bool) (hl : 0<l) (hp : 0<p) (d k n m c : ℕ)
    {xs : List (List Note)} (hx : xs.length ≤ p) :
    fetch δ n m (arc δ l c ^ (d+1) * ((ridge δ p xs).val * arc δ 0 p ^ (k+1))) =
      if n%l=0 ∧ c*(n/l)≤m then
        tone (amplify (chooseFast d (n/l))
          (toneAt k ((m-c*(n/l))/p) xs ((m-c*(n/l))%p))) else 0 := by
  rw [arc_extract δ hl,sum_eq_single_of_mem (n/l)
    (mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_self _ _)))]
  · rw [fetch_move,fetch_ridge δ hp _ _ _ hx,tone_amplify,rise_fast]
    have hh := Nat.mod_add_div n l
    split_ifs <;> first | omega | rfl | rw [mul_zero]
  intro u _ hu
  have he : l*u≠n := by
    rintro rfl
    exact hu (Nat.mul_div_cancel_left _ hl).symm
  rw [fetch_move,fetch_ridge δ hp _ _ _ hx]
  split_ifs <;> first | omega | rw [mul_zero]

structure Channel where
  slope : ℕ
  order : ℕ
  period : ℕ
  power : ℕ
  table : List (List Note)

namespace Channel
def valid (x : Channel) := 0<x.period ∧ x.table.length ≤ x.period

def value (δ : Bool) (l : ℕ) (x : Channel) :=
  arc δ l x.slope^(x.order+1) *
    ((ridge δ x.period x.table).val * arc δ 0 x.period^(x.power+1))

def calcAt (n m : ℕ) (x : Channel) :=
  let s := x.slope*n
  let b := m-s
  if s≤m then amplify (chooseFast x.order n)
    (toneAt x.power (b/x.period) x.table (b%x.period)) else quiet

theorem tap (δ : Bool) (hl : 0<l) (n m : ℕ) {x : Channel} (hx : x.valid) :
    fetch δ n m (value δ l x) =
      if n%l=0 then tone (calcAt (n/l) m x) else 0 := by
  rw [value,fetch_both δ hl hx.1 _ _ _ _ _ hx.2]
  unfold calcAt
  dsimp only
  split_ifs <;> first | rfl | omega

end Channel
end Aster71.Biv
end
end

/- AsterRayCollection71 -/
section
/-! Group the rational summands by the residue of the first argument. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

def openChannels (δ : Bool) (l : ℕ) : List Channel → Series
  | [] => 0
  | x::xs => x.value δ l+openChannels δ l xs

def applyChannels (n m : ℕ) : List Channel → Note
  | [] => quiet
  | x::xs => blend (x.calcAt n m) (applyChannels n m xs)

def clean (xs : List Channel) : Bool :=
  xs.all fun x => decide (0<x.period) && decide (x.table.length≤x.period)

theorem fetch_channels (δ : Bool) (hl : 0<l) (n m : ℕ) {xs : List Channel}
    (h : clean xs=true) :
    fetch δ n m (openChannels δ l xs) =
      if n%l=0 then tone (applyChannels (n/l) m xs) else 0 := by
  induction xs with
  | nil => simp only [openChannels,map_zero,applyChannels,tone_zero,ite_self]
  | cons x xs ih =>
    simp only [clean,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [openChannels,map_add,Channel.tap δ hl _ _ h.1,ih h.2,applyChannels,tone_blend]
    split <;> simp

theorem fetch_shift (δ : Bool) (hl : 0<l) (hr : r<l) (n m : ℕ) {xs : List Channel}
    (h : clean xs=true) :
    fetch δ n m (move δ r 0 * openChannels δ l xs) =
      if n%l=r then tone (applyChannels (n/l) m xs) else 0 := by
  rw [fetch_move,Nat.sub_zero,fetch_channels δ hl _ _ h]
  by_cases he : n%l=r
  · subst r
    have hz : n-n%l=l*(n/l) := by have := Nat.mod_add_div n l;omega
    rw [ite_eq_left (And.intro (Nat.mod_le n l) (Nat.zero_le m)),hz,Nat.mul_mod_right,
      Nat.mul_div_cancel_left _ hl,ite_eq_left rfl,ite_eq_left rfl]
  rw [ite_eq_right he]
  split
  · rename_i hh
    apply ite_eq_right
    intro hh'
    have heq : r+l*((n-r)/l)=n := by have := Nat.mod_add_div (n-r) l;omega
    apply he
    conv_lhs => rw [←heq]
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]
  rfl

abbrev Network := ℕ → List Channel

def flow (δ : Bool) (l : ℕ) (T : Network) :=
  ∑ r ∈ range l,move δ r 0 * openChannels δ l (T r)

def report (l : ℕ) (T : Network) (n m : ℕ) :=
  applyChannels (n/l) m (T (n%l))

theorem fetch_flow (δ : Bool) (hl : 0<l) (n m : ℕ) {T : Network}
    (h : ∀ r<l,clean (T r)=true) :
    fetch δ n m (flow δ l T) = tone (report l T n m) := by
  rw [flow,map_sum,report,sum_eq_single_of_mem (n%l) (mem_range.mpr (Nat.mod_lt n hl))]
  · rw [fetch_shift δ hl (Nat.mod_lt n hl) _ _ (h _ (Nat.mod_lt n hl)),ite_eq_left rfl]
  intro r hr he
  rw [fetch_shift δ hl (mem_range.mp hr) _ _ (h _ (mem_range.mp hr)),ite_eq_right (Ne.symm he)]

end Aster71.Biv
end
end

/- AsterRayRatio71 -/
section
/-! Raise a geometric factor to a common period before clearing denominators. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

variable {δ : Bool}

def axis (δ : Bool) (i j : ℕ) := Stamp.one.sub (token δ i j)

theorem axis_val (δ : Bool) (i j : ℕ) : (axis δ i j).val=1-move δ i j := by
  rw [axis,Stamp.val_sub,Stamp.val_one,token_val]

theorem move_pow (δ : Bool) (i j n : ℕ) :
    move δ i j ^ n = move δ (i*n) (j*n) := by
  cases δ <;> exact rune_pow _ _ _

def ratio (δ : Bool) (p : ℕ) : ℕ → Stamp
  | 0 => Stamp.one
  | n+1 => Stamp.one.add ((token δ 0 p).mul (ratio δ p n))

theorem ratio_eq (δ : Bool) (p n : ℕ) :
    (ratio δ p n).val * (1-move δ 0 p) = 1-move δ 0 p^(n+1) := by
  induction n with
  | zero => rw [ratio,Stamp.val_one,one_mul,pow_one]
  | succ n ih =>
    rw [ratio,Stamp.val_add,Stamp.val_one,Stamp.val_mul,token_val,add_mul,
      mul_assoc,ih,pow_succ _ (n+1)]
    ring

theorem grow (δ : Bool) (hp : 0<p) (hq : p*(n+1)=q) :
    arc δ 0 p * (axis δ 0 q).val = (ratio δ p n).val := by
  have hh := ratio_eq δ p n
  rw [move_pow,Nat.zero_mul,hq] at hh
  rw [axis_val,←hh,mul_left_comm,arc_inv δ (by omega),mul_one]

def promote (δ : Bool) (q p j : ℕ) :=
  ((ratio δ p (q/p-1)).pow (j+1)).mul ((axis δ 0 q).pow (5-j))

theorem grow_pow (δ : Bool) (hp : 0<p) (hq : p*(q/p-1+1)=q) (hj : j≤5) :
    arc δ 0 p ^ (j+1) * (axis δ 0 q).val^6 = (promote δ q p j).val := by
  rw [promote,Stamp.val_mul,Stamp.val_pow,Stamp.val_pow,←grow δ hp hq,mul_pow,
    mul_assoc,←pow_add,show j+1+(5-j)=6 by omega]

def repeatPoint (δ : Bool) (l c n : ℕ) := List.replicate n (pt δ l c)

theorem basket_rep (δ : Bool) (l c n : ℕ) :
    basket (repeatPoint δ l c n) = arc δ l c ^ n := by
  induction n with
  | zero => rw [repeatPoint,List.replicate_zero,basket,pow_zero]
  | succ n ih =>
    rw [pow_succ',←ih,repeatPoint,List.replicate_succ,basket]
    rfl

end Aster71.Biv
end
end

/- AsterRayFrame71 -/
section
/-! A common denominator for all partial fractions in the given table. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

structure Frame where
  rev : Bool
  period : ℕ
  base : ℕ
  rays : List Ray

namespace Frame

def divisor (F : Frame) :=
  ((axis F.rev 0 F.base).pow 6).mul (denominator F.rays)

def points (F : Frame) (x : Channel) :=
  repeatPoint F.rev F.period x.slope (x.order+1)

def numerator (F : Frame) (x : Channel) :=
  ((ridge F.rev x.period x.table).mul (promote F.rev F.base x.period x.power)).mul
    (denominator (leftover F.rays (F.points x)))

def okay (F : Frame) (x : Channel) : Bool :=
  (0<x.period && x.table.length≤x.period) &&
    (x.period*(F.base/x.period-1+1)==F.base && x.power≤5) && cover F.rays (F.points x)

theorem cleared (F : Frame) {x : Channel} (h : F.okay x=true) :
    (F.numerator x).val=x.value F.rev F.period * F.divisor.val := by
  simp only [okay,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  rw [numerator,Stamp.val_mul,Stamp.val_mul,←cover_eq h.2,points,basket_rep,divisor,
    Stamp.val_mul,Stamp.val_pow,←grow_pow F.rev h.1.1.1 h.1.2.1 h.1.2.2,Channel.value]
  ring

theorem all_clean (F : Frame) {xs : List Channel} (h : xs.all F.okay=true) : clean xs=true := by
  simp only [clean,List.all_eq_true] at *
  intro x hx
  have hh := h x hx
  simp only [okay,Bool.and_eq_true] at hh ⊢
  exact hh.1.1

theorem all_cleared (F : Frame) {xs : List Channel} (h : xs.all F.okay=true) :
    (Stamp.total F.numerator xs).val=openChannels F.rev F.period xs * F.divisor.val := by
  induction xs with
  | nil => rw [Stamp.total,Stamp.val_zero,openChannels,zero_mul]
  | cons x xs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    rw [Stamp.total,Stamp.val_add,F.cleared h.1,ih h.2,openChannels,add_mul]

def expand (F : Frame) (T : Network) : ℕ → Stamp
  | 0 => Stamp.zero
  | n+1 => (expand F T n).add ((token F.rev n 0).mul (Stamp.total F.numerator (T n)))

theorem expand_eq (F : Frame) {T : Network} (h : ∀ r<n,(T r).all F.okay=true) :
    (F.expand T n).val =
      (∑ r ∈ range n,move F.rev r 0 * openChannels F.rev F.period (T r))*F.divisor.val := by
  induction n with
  | zero => rw [expand,Stamp.val_zero,sum_range_zero,zero_mul]
  | succ n ih =>
    rw [expand,Stamp.val_add,Stamp.val_mul,token_val,F.all_cleared (h n (by omega)),
      ih (fun r hr => h r (by omega)),sum_range_succ,add_mul,mul_assoc]

end Frame
end Aster71.Biv
end
end

/- AsterRayVerify71 -/
section
/-! Turn two small closed numerical checks into a uniform evaluation theorem. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

namespace Frame

variable {F : Frame} {A : Series} {D : List Ray}

def valid (F : Frame) (T : Network) (D : List Ray) : Bool :=
  (0<F.period && 0<F.base) &&
    (D.all (fun p => decide (0<p.1+p.2)) && F.rays.all (fun p => decide (0<p.1+p.2))) &&
    (List.range F.period).all (fun r => (T r).all F.okay)

def passes (F : Frame) (T : Network) (L : Lot D A) : Bool :=
  (((F.expand T F.period).mul (denominator D)).sub (L.num.mul F.divisor)).sigil.good

theorem divisor_inv (hq : 0<F.base) (hd : F.rays.all (fun p => decide (0<p.1+p.2))=true) :
    (arc F.rev 0 F.base^6 * basket F.rays) * F.divisor.val=1 := by
  rw [divisor,Stamp.val_mul,Stamp.val_pow,axis_val,mul_mul_mul_comm,basket_inv hd,mul_one,
    ←mul_pow,arc_inv _ (by omega),one_pow]

theorem cancel_aux {X₀ Y₀ P Q : Series} (h : P*Q=1) (he : X₀*Q=Y₀*Q) : X₀=Y₀ := by
  calc
    _ = X₀*(P*Q) := by rw [h,mul_one]
    _ = Y₀*(P*Q) := by rw [mul_left_comm,he,mul_left_comm]
    _ = _ := by rw [h,mul_one]

theorem read {T : Network} {L : Lot D A} (h : F.valid T D=true) (he : F.passes T L=true)
    (n m : ℕ) :
    fetch F.rev n m A=tone (report F.period T n m) := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hl,hq⟩,hd,hf⟩,ha⟩ := h
  have hv : ∀ r<F.period,(T r).all F.okay=true :=
    fun _ hr => List.all_eq_true.mp ha _ (List.mem_range.mpr hr)
  have hp := Stamp.eq (x:=(F.expand T F.period).mul (denominator D))
    (y:=L.num.mul F.divisor) he
  rw [Stamp.val_mul,F.expand_eq hv,Stamp.val_mul,L.valid,mul_right_comm A] at hp
  have hh : flow F.rev F.period T=A :=
    cancel_aux (divisor_inv hq hf) (cancel_aux (basket_inv hd) hp)
  rw [←hh,fetch_flow F.rev hl n m (fun _ hr => F.all_clean (hv _ hr))]

end Frame

def mainGrid : Frame := ⟨true,4,6,[(0,4),(0,4),(0,4),(3,4),(3,4),(4,4)]⟩
def tailGrid : Frame := ⟨false,6,20,[(6,0),(6,3),(6,4),(6,8),(6,9),(6,12)]⟩

end Aster71.Biv
end
end

/- AsterRayWeighted71 -/
section
/-! A separable weighted sum on all width sheets. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

def partialStrand (w i : ℕ) (v : ℕ → ℤ) :=
  ∑ t ∈ range (w+1),(v t:Series)*rune (i*t) 0

theorem agree_strand (hi : 0< i) (w : ℕ) (v : ℕ → ℤ) :
    Agree w (strand i 0 v) (partialStrand w i v) := by
  intro n hn m
  have hp : Past i 0 n m (w+1) :=
    Or.inl (lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_left (w+1) hi))
  simp only [picked hp,partialStrand,map_sum,pick_int,Nat.zero_mul]

def weighted (f g h : ℕ → ℤ) :=
  geo 1 0 * strand 3 0 h * strand 2 0 g * strand 1 0 f

theorem pick_weighted (w : ℕ) (f g h : ℕ → ℤ) :
    pick w 0 (weighted f g h) =
      ∑ x ∈ sheets w,f x.1*g x.2.1*h x.2.2.1 := by
  have he := (((agree_geo (by decide : 0<1) w 0).mul
    (agree_strand (by decide : 0<3) w h)).mul (agree_strand (by decide : 0<2) w g)).mul
      (agree_strand (by decide : 0<1) w f)
  rw [weighted,he w le_rfl,sheets,face,sum_filter]
  simp only [partialStrand,partialGeo,sum_mul,mul_sum,map_sum,cube,sum_product,high,zero_mul]
  refine sum_congr rfl fun b _ => sum_congr rfl fun c _ =>
    sum_congr rfl fun d _ => sum_congr rfl fun s _ => ?_
  have hh (a b c d : Series) (e f g : ℤ) :
      d*((g:Series)*c)*((f:Series)*b)*((e:Series)*a)=((e*f*g:ℤ):Series)*(a*b*c*d) := by
    rw [Int.cast_mul,Int.cast_mul]
    ring
  rw [hh,pick_int,rune_mul,rune_mul,rune_mul,pick_rune]
  simp

def weight (a : ℕ) (v : ℕ) := (v:ℤ)^a
def mixed (a b c : ℕ) := weighted (weight a) (weight b) (weight c)

theorem pick_mixed (w a b c : ℕ) :
    pick w 0 (mixed a b c) =
      ∑ x ∈ sheets w,(x.1:ℤ)^a*(x.2.1:ℤ)^b*(x.2.2.1:ℤ)^c := pick_weighted _ _ _ _

end Aster71.Biv
end
end

/- AsterEulerRec71 -/
section
/-! First differences give denominator recurrences for the first three moments. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

def orderSum (i d : ℕ) := strand i 0 (weight d)

theorem order_zero (i : ℕ) : orderSum i 0=geo i 0 := by
  rw [orderSum,geo,show weight 0=fun _ => 1 by ext;simp [weight]]

theorem increment (hi : 0< i) (v w : ℕ → ℤ) (h : ∀ t,v (t+1)=v t+w t) :
    strand i 0 v * (1-rune i 0) = (v 0:Series)+rune i 0 * strand i 0 w := by
  have hv := strand_step (show 0< i+0 by omega) v
  simp only [h,strand_plus] at hv
  rw [mul_sub,mul_one,sub_eq_iff_eq_add]
  exact hv.trans (by ring)

theorem order_one (hi : 0< i) :
    orderSum i 1 * (1-rune i 0) = rune i 0 * orderSum i 0 := by
  rw [orderSum,increment hi _ (weight 0) (by intro t;simp [weight]),orderSum]
  simp [weight]

theorem order_two (hi : 0< i) :
    orderSum i 2 * (1-rune i 0) = rune i 0 * (2 * orderSum i 1+orderSum i 0) := by
  have he (t : ℕ) : weight 2 (t+1)=weight 2 t+(2*weight 1 t+weight 0 t) := by
    simp [weight]
    ring
  rw [orderSum,increment hi _ _ he,strand_plus,strand_scale,orderSum,orderSum]
  simp [weight]

theorem order_three (hi : 0< i) :
    orderSum i 3 * (1-rune i 0) =
      rune i 0 * (3 * orderSum i 2+3*orderSum i 1+orderSum i 0) := by
  have he (t : ℕ) :
      weight 3 (t+1)=weight 3 t+(3*weight 2 t+3*weight 1 t+weight 0 t) := by
    simp [weight]
    ring
  rw [orderSum,increment hi _ _ he,strand_plus,strand_plus,strand_scale,strand_scale,
    orderSum,orderSum,orderSum]
  simp [weight]

end Aster71.Biv
end
end

/- AsterEulerNum71 -/
section
/-! Explicit polynomial numerators for one-variable power sums. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

def euler (i : ℕ) : ℕ → Stamp
  | 0 => Stamp.one
  | 1 => Stamp.lone i 0
  | 2 => (Stamp.lone i 0).add ((Stamp.lone i 0).pow 2)
  | _ =>
    let x := Stamp.lone i 0
    (x.add ((Stamp.raw 0 0 4 0).mul (x.pow 2))).add (x.pow 3)

theorem euler_zero (hi : 0< i) : orderSum i 0 * (1-rune i 0)=1 := by
  rw [order_zero,geo_inv (by omega)]

theorem euler_one (hi : 0< i) :
    orderSum i 1 * (1-rune i 0)^2 = rune i 0 := by
  rw [sq,←mul_assoc,order_one hi,mul_assoc,euler_zero hi,mul_one]

theorem euler_two (hi : 0< i) :
    orderSum i 2 * (1-rune i 0)^3 = rune i 0 + rune i 0^2 := by
  rw [pow_succ',←mul_assoc,order_two hi,mul_assoc,add_mul,mul_assoc (2:Series),
    euler_one hi,show orderSum i 0*(1-rune i 0)^2 = 1-rune i 0 by
      rw [sq,←mul_assoc,euler_zero hi,one_mul]]
  ring

theorem euler_three (hi : 0< i) :
    orderSum i 3 * (1-rune i 0)^4 = rune i 0 + 4*rune i 0^2 + rune i 0^3 := by
  rw [pow_succ',←mul_assoc,order_three hi,mul_assoc,add_mul,add_mul,
    mul_assoc (3:Series),euler_two hi,mul_assoc (3:Series),
    show orderSum i 1*(1-rune i 0)^3=rune i 0*(1-rune i 0) by
      rw [pow_succ,←mul_assoc,euler_one hi],
    show orderSum i 0*(1-rune i 0)^3=(1-rune i 0)^2 by
      rw [pow_succ',←mul_assoc,euler_zero hi,one_mul]]
  ring

theorem euler_eq (hi : 0< i) (ha : a≤3) :
    orderSum i a * (1-rune i 0)^(a+1)=(euler i a).val := by
  rcases (show a=0 ∨ a=1 ∨ a=2 ∨ a=3 by omega) with rfl|rfl|rfl|rfl
  · rw [pow_one,euler_zero hi,euler,Stamp.val_one]
  · exact euler_one hi
  · rw [euler,Stamp.val_add,Stamp.val_lone,Stamp.val_pow,Stamp.val_lone];exact euler_two hi
  simp only [euler,Stamp.val_add,Stamp.val_mul,Stamp.val_raw,Stamp.val_lone,Stamp.val_pow,
    Nat.cast_ofNat,Nat.cast_zero,sub_zero,rune_zero,mul_one]
  exact euler_three hi

end Aster71.Biv
end
end

/- AsterEulerMix71 -/
section
/-! Uniform normalization for all mixed moments through degree three. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

def kernelM (d : ℕ) :=
  (((Stamp.diff 1 0).pow (d+1)).mul ((Stamp.diff 2 0).pow (d+1))).mul
    (((Stamp.diff 3 0).pow (d+1)).mul (Stamp.diff 1 0))

def inverseM (d : ℕ) :=
  (geo 1 0^(d+1)*geo 2 0^(d+1)) * (geo 3 0^(d+1)*geo 1 0)

theorem inverseM_eq (d : ℕ) : inverseM d * (kernelM d).val = 1 := by
  have he (i : ℕ) (h : 0< i) : geo i 0^(d+1)*(1-rune i 0)^(d+1)=1 := by
    rw [←mul_pow,geo_inv (by omega),one_pow]
  simp only [inverseM,kernelM,Stamp.val_mul,Stamp.val_pow,Stamp.val_diff]
  rw [mul_mul_mul_comm,mul_mul_mul_comm (geo 1 0^_),mul_mul_mul_comm (geo 3 0^_),
    he 1 (by decide),he 2 (by decide),he 3 (by decide),geo_inv (by decide),mul_one,mul_one]

def chunk (i a d : ℕ) := (euler i a).mul ((Stamp.diff i 0).pow (d-a))

theorem chunk_eq (hi : 0< i) (ha : a≤d) (hd : d≤3) :
    (chunk i a d).val=orderSum i a*(1-rune i 0)^(d+1) := by
  rw [chunk,Stamp.val_mul,Stamp.val_pow,Stamp.val_diff,←euler_eq hi (ha.trans hd),
    mul_assoc,←pow_add,show a+1+(d-a)=d+1 by omega]

def mixNum (d a b c : ℕ) :=
  ((chunk 1 a d).mul (chunk 2 b d)).mul (chunk 3 c d)

theorem mix_num (hd : d≤3) (ha : a≤d) (hb : b≤d) (hc : c≤d) :
    (mixNum d a b c).val=mixed a b c*(kernelM d).val := by
  rw [mixNum,Stamp.val_mul,Stamp.val_mul,chunk_eq (by decide) ha hd,chunk_eq (by decide) hb hd,
    chunk_eq (by decide) hc hd]
  change _ = geo 1 0 * orderSum 3 c * orderSum 2 b * orderSum 1 a * _
  simp only [kernelM,Stamp.val_mul,Stamp.val_pow,Stamp.val_diff]
  have hh : geo 1 0*(1-rune 1 0)=1 := geo_inv (by decide)
  calc
    _ = (geo 1 0*(1-rune 1 0))*((orderSum 1 a*(1-rune 1 0)^(d+1))*
          (orderSum 2 b*(1-rune 2 0)^(d+1))*(orderSum 3 c*(1-rune 3 0)^(d+1))) := by
            rw [hh,one_mul]
    _ = _ := by ring

end Aster71.Biv
end
end

/- AsterPowerBundle71 -/
section
/-! Integral multinomial expansions for the first three moments. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

structure Moment (d : ℕ) where
  val : Series
  num : Stamp
  valid : num.val=val*(kernelM d).val

def Moment.add (x y : Moment d) : Moment d :=
  ⟨x.val+y.val,x.num.add y.num,by rw [Stamp.val_add,x.valid,y.valid,add_mul]⟩

theorem pick_add_mom (x y : Moment d) (w : ℕ) :
    pick w 0 (x.add y).val = pick w 0 x.val + pick w 0 y.val := map_add _ _ _

def dot (d a b c n : ℕ) (h : d≤3 ∧ a≤d ∧ b≤d ∧ c≤d) : Moment d :=
  ⟨(n:Series)*mixed a b c,(Stamp.raw 0 0 n 0).mul (mixNum d a b c),by
    rw [Stamp.val_mul,Stamp.val_raw,mix_num h.1 h.2.1 h.2.2.1 h.2.2.2,
      Nat.cast_zero,sub_zero,rune_zero,mul_one,mul_assoc]⟩

theorem pick_dot (w d a b c n : ℕ) (h : d≤3 ∧ a≤d ∧ b≤d ∧ c≤d) :
    pick w 0 (dot d a b c n h).val =
      ∑ x ∈ sheets w,(n:ℤ)*((x.1:ℤ)^a*(x.2.1:ℤ)^b*(x.2.2.1:ℤ)^c) := by
  have hh := pick_int w 0 (n:ℤ) (mixed a b c)
  rw [Int.cast_natCast,pick_mixed,mul_sum] at hh
  exact hh

def moment : (d : ℕ) → Moment d
  | 0 => (dot 0 0 0 0 1 (by decide))
  | 1 => (((dot 1 1 0 0 1 (by decide)).add
      (dot 1 0 1 0 1 (by decide))).add
      (dot 1 0 0 1 1 (by decide)))
  | 2 => ((((((dot 2 2 0 0 1 (by decide)).add
      (dot 2 1 1 0 2 (by decide))).add
      (dot 2 1 0 1 2 (by decide))).add
      (dot 2 0 2 0 1 (by decide))).add
      (dot 2 0 1 1 2 (by decide))).add
      (dot 2 0 0 2 1 (by decide)))
  | 3 => ((((((((((dot 3 3 0 0 1 (by decide)).add
      (dot 3 2 1 0 3 (by decide))).add
      (dot 3 2 0 1 3 (by decide))).add
      (dot 3 1 2 0 3 (by decide))).add
      (dot 3 1 1 1 6 (by decide))).add
      (dot 3 1 0 2 3 (by decide))).add
      (dot 3 0 3 0 1 (by decide))).add
      (dot 3 0 2 1 3 (by decide))).add
      (dot 3 0 1 2 3 (by decide))).add
      (dot 3 0 0 3 1 (by decide)))
  | _ => ⟨0,Stamp.zero,by rw [Stamp.val_zero,zero_mul]⟩

def prefixDegree (x : Cell) := x.1+x.2.1+x.2.2.1

theorem pick_moment (hd : d≤3) (w : ℕ) :
    pick w 0 (moment d).val = ∑ x ∈ sheets w,(prefixDegree x:ℤ)^d := by
  rcases (show d=0 ∨ d=1 ∨ d=2 ∨ d=3 by omega) with rfl|rfl|rfl|rfl
  all_goals
    simp only [moment,pick_add_mom,pick_dot,←sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    simp only [prefixDegree,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    ring

end Aster71.Biv
end
end

/- AsterPowerTable71 -/
section
/-! The four width moments via constant-size residue calculations. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

def powerTable : ℕ → List (List Note)
  | 0 => [
      [(1,0),(19,0),(16,0)],
      [(2,0),(23,0),(11,0)],
      [(4,0),(25,0),(7,0)],
      [(7,0),(25,0),(4,0)],
      [(11,0),(23,0),(2,0)],
      [(16,0),(19,0),(1,0)]]
  | 1 => [
      [(0,0),(65,0),(245,0),(86,0)],
      [(1,0),(97,0),(244,0),(54,0)],
      [(4,0),(134,0),(227,0),(31,0)],
      [(10,0),(173,0),(197,0),(16,0)],
      [(21,0),(208,0),(160,0),(7,0)],
      [(38,0),(236,0),(119,0),(3,0)]]
  | 2 => [
      [(0,0),(231,0),(2408,0),(2993,0),(488,0)],
      [(1,0),(410,0),(2857,0),(2574,0),(278,0)],
      [(6,0),(672,0),(3203,0),(2096,0),(143,0)],
      [(20,0),(1019,0),(3410,0),(1605,0),(66,0)],
      [(53,0),(1443,0),(3442,0),(1157,0),(25,0)],
      [(116,0),(1922,0),(3299,0),(774,0),(9,0)]]
  | 3 => [
      [(0,0),(935,0),(21805,0),(63501,0),(35053,0),(2906,0)],
      [(1,0),(1919,0),(29469,0),(64505,0),(26812,0),(1494,0)],
      [(10,0),(3612,0),(37805,0),(62609,0),(19479,0),(685,0)],
      [(46,0),(6249,0),(46193,0),(58073,0),(13359,0),(280,0)],
      [(153,0),(10090,0),(53777,0),(51465,0),(8624,0),(91,0)],
      [(404,0),(15262,0),(59829,0),(43477,0),(5201,0),(27,0)]]
  | _ => []

def rightM (d : ℕ) := ridge true 6 (powerTable d)
def passesM (d : ℕ) :=
  (((rightM d).mul (kernelM d)).sub
    ((moment d).num.mul ((Stamp.diff 6 0).pow (d+3+1)))).sigil.good

theorem checkedM (hd : d≤3) : passesM d=true ∧ (powerTable d).length ≤ 6 := by
  rcases (show d=0 ∨ d=1 ∨ d=2 ∨ d=3 by omega) with rfl|rfl|rfl|rfl <;> decide +kernel

theorem moment_formula (hd : d≤3) :
    (rightM d).val * geo 6 0^(d+3+1) = (moment d).val := by
  have he := Stamp.eq (x:=(rightM d).mul (kernelM d))
    (y:=(moment d).num.mul ((Stamp.diff 6 0).pow (d+3+1))) (checkedM hd).1
  rw [Stamp.val_mul,Stamp.val_mul,(moment d).valid,Stamp.val_pow,Stamp.val_diff,
    mul_right_comm (moment d).val] at he
  have hh := Frame.cancel_aux (inverseM_eq d) he
  rw [hh,mul_assoc,←mul_pow,mul_comm (1-rune 6 0),geo_inv (by decide),one_pow,mul_one]

def unsigned (x : Note) := x.1-x.2

theorem unsigned_eq {x : Note} (h : tone x=(n:ℤ)) : unsigned x=n := by
  unfold unsigned
  unfold tone at h
  omega

def momentN (d w : ℕ) := unsigned (toneAt (d+3) (w/6) (powerTable d) (w%6))

theorem moment_eq (hd : d≤3) (w : ℕ) :
    (∑ x ∈ sheets w,prefixDegree x ^ d) = momentN d w := by
  symm
  apply unsigned_eq
  have hg := fetch_ridge true (by decide : 0<6) (d+3) 0 w (checkedM hd).2
  rw [ite_eq_left rfl] at hg
  change pick w 0 ((rightM d).val*geo 6 0^(d+3+1))=_ at hg
  rw [moment_formula hd,pick_moment hd] at hg
  rw [←hg,Nat.cast_sum]
  simp only [Nat.cast_pow]

end Aster71.Biv
end
end

/- AsterRayMainNet71 -/
section
/-! Partial fraction certificate for the main series. -/
set_option maxHeartbeats 10000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

def mainLane0 : List Channel := [
  ⟨0,2,6,3,[
    [(16,0),(304,0),(256,0)],
    [(32,0),(368,0),(176,0)],
    [(64,0),(400,0),(112,0)],
    [(112,0),(400,0),(64,0)],
    [(176,0),(368,0),(32,0)],
    [(256,0),(304,0),(16,0)]]⟩,
  ⟨0,1,6,4,[
    [(0,22),(0,656),(0,914),(8,0)],
    [(0,48),(0,850),(0,712),(26,0)],
    [(0,104),(0,998),(0,512),(30,0)],
    [(0,194),(0,1088),(0,326),(24,0)],
    [(0,326),(0,1096),(0,178),(16,0)],
    [(0,504),(0,1010),(0,80),(10,0)]]⟩,
  ⟨0,0,6,5,[
    [(6,0),(567,0),(2558,0),(1589,0),(104,0)],
    [(17,0),(855,0),(2698,0),(1205,0),(49,0)],
    [(46,0),(1198,0),(2699,0),(862,0),(19,0)],
    [(101,0),(1580,0),(2561,0),(576,0),(6,0)],
    [(199,0),(1959,0),(2308,0),(357,0),(1,0)],
    [(352,0),(2303,0),(1964,0),(205,0)]]⟩,
  ⟨3,1,3,4,[
    [(0,0),(0,20),(0,44),(0,8)],
    [(0,2),(0,34),(0,34),(0,2)],
    [(0,8),(0,44),(0,20)]]⟩,
  ⟨3,0,3,5,[
    [(0,0),(4,0),(0,37),(0,52),(0,5)],
    [(1,0),(0,1),(0,56),(0,33),(0,1)],
    [(3,0),(0,16),(0,61),(0,16)]]⟩,
  ⟨4,0,2,5,[
    [(0,0),(0,1),(0,4),(0,3)],
    [(0,0),(0,3),(0,4),(0,1)]]⟩]

def mainLane1 : List Channel := [
  ⟨0,2,6,3,[
    [(16,0),(304,0),(256,0)],
    [(32,0),(368,0),(176,0)],
    [(64,0),(400,0),(112,0)],
    [(112,0),(400,0),(64,0)],
    [(176,0),(368,0),(32,0)],
    [(256,0),(304,0),(16,0)]]⟩,
  ⟨0,1,6,4,[
    [(0,18),(0,584),(0,926),(0,56)],
    [(0,40),(0,766),(0,760),(0,18)],
    [(0,88),(0,914),(0,584),(2,0)],
    [(0,166),(0,1016),(0,410),(8,0)],
    [(0,282),(0,1048),(0,262),(8,0)],
    [(0,440),(0,998),(0,152),(6,0)]]⟩,
  ⟨0,0,6,5,[
    [(3,0),(451,0),(2441,0),(1787,0),(142,0)],
    [(10,0),(702,0),(2650,0),(1392,0),(70,0)],
    [(30,0),(1017,0),(2723,0),(1025,0),(29,0)],
    [(70,0),(1384,0),(2654,0),(706,0),(10,0)],
    [(145,0),(1769,0),(2455,0),(453,0),(2,0)],
    [(266,0),(2144,0),(2144,0),(270,0)]]⟩,
  ⟨3,1,3,4,[
    [(0,0),(0,8),(0,50),(0,14)],
    [(0,0),(0,22),(0,46),(0,4)],
    [(0,2),(0,38),(0,32)]]⟩,
  ⟨3,0,6,5,[
    [(0,0),(0,32),(0,744),(0,1616),(0,480),(0,8)],
    [(0,0),(0,67),(0,977),(0,1519),(0,315),(0,2)],
    [(0,0),(0,128),(0,1208),(0,1352),(0,192)],
    [(0,1),(0,225),(0,1403),(0,1147),(0,104)],
    [(0,4),(0,360),(0,1552),(0,912),(0,52)],
    [(0,12),(0,537),(0,1625),(0,683),(0,23)]]⟩,
  ⟨4,0,2,5,[
    [(0,0),(0,0),(0,2),(0,6)],
    [(0,0),(0,0),(0,6),(0,2)]]⟩]

def mainLane2 : List Channel := [
  ⟨0,2,6,3,[
    [(16,0),(304,0),(256,0)],
    [(32,0),(368,0),(176,0)],
    [(64,0),(400,0),(112,0)],
    [(112,0),(400,0),(64,0)],
    [(176,0),(368,0),(32,0)],
    [(256,0),(304,0),(16,0)]]⟩,
  ⟨0,1,6,4,[
    [(0,14),(0,512),(0,938),(0,120)],
    [(0,32),(0,682),(0,808),(0,62)],
    [(0,72),(0,830),(0,656),(0,26)],
    [(0,138),(0,944),(0,494),(0,8)],
    [(0,238),(0,1000),(0,346)],
    [(0,376),(0,986),(0,224),(2,0)]]⟩,
  ⟨0,0,6,5,[
    [(1,0),(352,0),(2303,0),(1972,0),(196,0)],
    [(5,0),(568,0),(2569,0),(1580,0),(102,0)],
    [(18,0),(853,0),(2708,0),(1199,0),(46,0)],
    [(46,0),(1199,0),(2708,0),(853,0),(18,0)],
    [(102,0),(1580,0),(2569,0),(568,0),(5,0)],
    [(196,0),(1972,0),(2303,0),(352,0),(1,0)]]⟩,
  ⟨3,1,3,4,[
    [(0,0),(0,2),(0,44),(0,26)],
    [(0,0),(0,10),(0,52),(0,10)],
    [(0,0),(0,26),(0,44),(0,2)]]⟩,
  ⟨3,0,3,5,[
    [(0,0),(0,1),(0,25),(0,52),(0,12)],
    [(0,0),(0,4),(0,41),(0,41),(0,4)],
    [(0,0),(0,12),(0,52),(0,25),(0,1)]]⟩,
  ⟨4,0,6,5,[
    [(0,0),(0,6),(0,336),(0,1107),(0,480),(0,15)],
    [(0,0),(0,15),(0,480),(0,1107),(0,336),(0,6)],
    [(0,0),(0,37),(0,635),(0,1050),(0,221),(0,1)],
    [(0,0),(0,72),(0,801),(0,936),(0,135)],
    [(0,0),(0,135),(0,936),(0,801),(0,72)],
    [(0,1),(0,221),(0,1050),(0,635),(0,37)]]⟩]

def mainLane3 : List Channel := [
  ⟨0,2,6,3,[
    [(16,0),(304,0),(256,0)],
    [(32,0),(368,0),(176,0)],
    [(64,0),(400,0),(112,0)],
    [(112,0),(400,0),(64,0)],
    [(176,0),(368,0),(32,0)],
    [(256,0),(304,0),(16,0)]]⟩,
  ⟨0,1,6,4,[
    [(0,10),(0,440),(0,950),(0,184)],
    [(0,24),(0,598),(0,856),(0,106)],
    [(0,56),(0,746),(0,728),(0,54)],
    [(0,110),(0,872),(0,578),(0,24)],
    [(0,194),(0,952),(0,430),(0,8)],
    [(0,312),(0,974),(0,296),(0,2)]]⟩,
  ⟨0,0,6,5,[
    [(0,0),(270,0),(2144,0),(2144,0),(266,0)],
    [(2,0),(453,0),(2455,0),(1769,0),(145,0)],
    [(10,0),(706,0),(2654,0),(1384,0),(70,0)],
    [(29,0),(1025,0),(2723,0),(1017,0),(30,0)],
    [(70,0),(1392,0),(2650,0),(702,0),(10,0)],
    [(142,0),(1787,0),(2441,0),(451,0),(3,0)]]⟩,
  ⟨3,1,3,4,[
    [(0,0),(0,0),(0,32),(0,38),(0,2)],
    [(0,0),(0,4),(0,46),(0,22)],
    [(0,0),(0,14),(0,50),(0,8)]]⟩,
  ⟨3,0,6,5,[
    [(0,0),(0,23),(0,683),(0,1625),(0,537),(0,12)],
    [(0,0),(0,52),(0,912),(0,1552),(0,360),(0,4)],
    [(0,0),(0,104),(0,1147),(0,1403),(0,225),(0,1)],
    [(0,0),(0,192),(0,1352),(0,1208),(0,128)],
    [(0,2),(0,315),(0,1519),(0,977),(0,67)],
    [(0,8),(0,480),(0,1616),(0,744),(0,32)]]⟩,
  ⟨4,0,2,5,[
    [(0,0),(0,0),(0,0),(0,2),(0,6)],
    [(0,0),(0,0),(0,0),(0,6),(0,2)]]⟩]

def mainNet : Network
  | 0 => mainLane0
  | 1 => mainLane1
  | 2 => mainLane2
  | 3 => mainLane3
  | _ => []

theorem main_valid : mainGrid.valid mainNet dMain=true := by decide +kernel
theorem main_passed : mainGrid.passes mainNet lotMain=true := by decide +kernel

end Aster71.Biv
end
end

/- AsterRayTailNet71 -/
section
/-! Partial fraction certificate for the tail series. -/
set_option maxHeartbeats 10000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

def tailLane0 : List Channel := [
  ⟨0,0,4,5,[
    [(0,0),(11,0),(75,0),(41,0),(1,0)],
    [(0,0),(24,0),(80,0),(24,0)],
    [(1,0),(41,0),(75,0),(11,0)],
    [(4,0),(60,0),(60,0),(4,0)]]⟩,
  ⟨3,0,10,5,[
    [(0,0),(0,549),(0,10804),(0,21894),(0,6604),(0,149)],
    [(0,0),(0,853),(0,12663),(0,21193),(0,5213),(0,78)],
    [(0,0),(0,1277),(0,14532),(0,20142),(0,4012),(0,37)],
    [(0,2),(0,1842),(0,16347),(0,18787),(0,3007),(0,15)],
    [(0,8),(0,2573),(0,18028),(0,17198),(0,2188),(0,5)],
    [(0,23),(0,3484),(0,19509),(0,15439),(0,1544),(0,1)],
    [(0,53),(0,4588),(0,20718),(0,13588),(0,1053)],
    [(0,107),(0,5887),(0,21597),(0,11717),(0,692)],
    [(0,197),(0,7372),(0,22102),(0,9892),(0,437)],
    [(0,338),(0,9023),(0,22203),(0,8173),(0,263)]]⟩,
  ⟨4,0,20,5,[
    [(0,0),(6934,0),(165864,0),(396404,0),(145864,0),(4934,0)],
    [(0,0),(8797,0),(181537,0),(394307,0),(131587,0),(3772,0)],
    [(0,0),(11039,0),(197644,0),(390434,0),(118044,0),(2839,0)],
    [(1,0),(13711,0),(214061,0),(384841,0),(105286,0),(2100,0)],
    [(3,0),(16871,0),(230646,0),(377606,0),(93351,0),(1523,0)],
    [(9,0),(20569,0),(247259,0),(368819,0),(82264,0),(1080,0)],
    [(21,0),(24862,0),(263742,0),(358592,0),(72037,0),(746,0)],
    [(44,0),(29799,0),(279939,0),(347049,0),(62669,0),(500,0)],
    [(83,0),(35431,0),(295686,0),(334326,0),(54151,0),(323,0)],
    [(146,0),(41801,0),(310821,0),(320571,0),(46461,0),(200,0)],
    [(242,0),(48949,0),(325184,0),(305934,0),(39574,0),(117,0)],
    [(383,0),(56907,0),(338617,0),(290577,0),(33452,0),(64,0)],
    [(582,0),(65704,0),(350964,0),(274664,0),(28054,0),(32,0)],
    [(857,0),(75351,0),(362091,0),(258351,0),(23336,0),(14,0)],
    [(1226,0),(85861,0),(371856,0),(241806,0),(19246,0),(5,0)],
    [(1713,0),(97224,0),(380149,0),(225179,0),(15734,0),(1,0)],
    [(2342,0),(109432,0),(386852,0),(208632,0),(12742,0)],
    [(3144,0),(122449,0),(391889,0),(192299,0),(10219,0)],
    [(4151,0),(136236,0),(395186,0),(176316,0),(8111,0)],
    [(5401,0),(150731,0),(396701,0),(160801,0),(6366,0)]]⟩,
  ⟨8,0,20,5,[
    [(0,0),(0,3772),(0,131587),(0,394307),(0,181537),(0,8797)],
    [(0,0),(0,4934),(0,145864),(0,396404),(0,165864),(0,6934)],
    [(0,0),(0,6366),(0,160801),(0,396701),(0,150731),(0,5401)],
    [(0,0),(0,8111),(0,176316),(0,395186),(0,136236),(0,4151)],
    [(0,0),(0,10219),(0,192299),(0,391889),(0,122449),(0,3144)],
    [(0,0),(0,12742),(0,208632),(0,386852),(0,109432),(0,2342)],
    [(0,1),(0,15734),(0,225179),(0,380149),(0,97224),(0,1713)],
    [(0,5),(0,19246),(0,241806),(0,371856),(0,85861),(0,1226)],
    [(0,14),(0,23336),(0,258351),(0,362091),(0,75351),(0,857)],
    [(0,32),(0,28054),(0,274664),(0,350964),(0,65704),(0,582)],
    [(0,64),(0,33452),(0,290577),(0,338617),(0,56907),(0,383)],
    [(0,117),(0,39574),(0,305934),(0,325184),(0,48949),(0,242)],
    [(0,200),(0,46461),(0,320571),(0,310821),(0,41801),(0,146)],
    [(0,323),(0,54151),(0,334326),(0,295686),(0,35431),(0,83)],
    [(0,500),(0,62669),(0,347049),(0,279939),(0,29799),(0,44)],
    [(0,746),(0,72037),(0,358592),(0,263742),(0,24862),(0,21)],
    [(0,1080),(0,82264),(0,368819),(0,247259),(0,20569),(0,9)],
    [(0,1523),(0,93351),(0,377606),(0,230646),(0,16871),(0,3)],
    [(0,2100),(0,105286),(0,384841),(0,214061),(0,13711),(0,1)],
    [(0,2839),(0,118044),(0,390434),(0,197644),(0,11039)]]⟩,
  ⟨9,0,10,5,[
    [(0,0),(78,0),(5213,0),(21193,0),(12663,0),(853,0)],
    [(0,0),(149,0),(6604,0),(21894,0),(10804,0),(549,0)],
    [(0,0),(263,0),(8173,0),(22203,0),(9023,0),(338,0)],
    [(0,0),(437,0),(9892,0),(22102,0),(7372,0),(197,0)],
    [(0,0),(692,0),(11717,0),(21597,0),(5887,0),(107,0)],
    [(0,0),(1053,0),(13588,0),(20718,0),(4588,0),(53,0)],
    [(1,0),(1544,0),(15439,0),(19509,0),(3484,0),(23,0)],
    [(5,0),(2188,0),(17198,0),(18028,0),(2573,0),(8,0)],
    [(15,0),(3007,0),(18787,0),(16347,0),(1842,0),(2,0)],
    [(37,0),(4012,0),(20142,0),(14532,0),(1277,0)]]⟩,
  ⟨12,0,4,5,[
    [(0,0),(0,0),(0,0),(0,24),(0,80),(0,24)],
    [(0,0),(0,0),(0,1),(0,41),(0,75),(0,11)],
    [(0,0),(0,0),(0,4),(0,60),(0,60),(0,4)],
    [(0,0),(0,0),(0,11),(0,75),(0,41),(0,1)]]⟩]

def tailLane1 : List Channel := [
  ⟨0,0,4,5,[
    [(0,0),(11,0),(75,0),(41,0),(1,0)],
    [(0,0),(24,0),(80,0),(24,0)],
    [(1,0),(41,0),(75,0),(11,0)],
    [(4,0),(60,0),(60,0),(4,0)]]⟩,
  ⟨3,0,10,5,[
    [(0,0),(0,437),(0,9892),(0,22102),(0,7372),(0,197)],
    [(0,0),(0,692),(0,11717),(0,21597),(0,5887),(0,107)],
    [(0,0),(0,1053),(0,13588),(0,20718),(0,4588),(0,53)],
    [(0,1),(0,1544),(0,15439),(0,19509),(0,3484),(0,23)],
    [(0,5),(0,2188),(0,17198),(0,18028),(0,2573),(0,8)],
    [(0,15),(0,3007),(0,18787),(0,16347),(0,1842),(0,2)],
    [(0,37),(0,4012),(0,20142),(0,14532),(0,1277)],
    [(0,78),(0,5213),(0,21193),(0,12663),(0,853)],
    [(0,149),(0,6604),(0,21894),(0,10804),(0,549)],
    [(0,263),(0,8173),(0,22203),(0,9023),(0,338)]]⟩,
  ⟨4,0,20,5,[
    [(0,0),(5867,0),(155732,0),(396802,0),(155732,0),(5867,0)],
    [(0,0),(7504,0),(171059,0),(395899,0),(141009,0),(4529,0)],
    [(0,0),(9486,0),(186896,0),(393196,0),(126976,0),(3446,0)],
    [(0,0),(11866,0),(203121,0),(388741,0),(113691,0),(2581,0)],
    [(1,0),(14694,0),(219614,0),(382584,0),(101209,0),(1898,0)],
    [(4,0),(18027,0),(236227,0),(374817,0),(89557,0),(1368,0)],
    [(11,0),(21919,0),(252814,0),(365534,0),(78759,0),(963,0)],
    [(26,0),(26421,0),(269221,0),(354851,0),(68821,0),(660,0)],
    [(53,0),(31586,0),(285286,0),(342896,0),(59741,0),(438,0)],
    [(99,0),(37459,0),(300849,0),(329809,0),(51504,0),(280,0)],
    [(171,0),(44087,0),(315742,0),(315742,0),(44087,0),(171,0)],
    [(280,0),(51504,0),(329809,0),(300849,0),(37459,0),(99,0)],
    [(438,0),(59741,0),(342896,0),(285286,0),(31586,0),(53,0)],
    [(660,0),(68821,0),(354851,0),(269221,0),(26421,0),(26,0)],
    [(963,0),(78759,0),(365534,0),(252814,0),(21919,0),(11,0)],
    [(1368,0),(89557,0),(374817,0),(236227,0),(18027,0),(4,0)],
    [(1898,0),(101209,0),(382584,0),(219614,0),(14694,0),(1,0)],
    [(2581,0),(113691,0),(388741,0),(203121,0),(11866,0)],
    [(3446,0),(126976,0),(393196,0),(186896,0),(9486,0)],
    [(4529,0),(141009,0),(395899,0),(171059,0),(7504,0)]]⟩,
  ⟨8,0,20,5,[
    [(0,0),(0,2581),(0,113691),(0,388741),(0,203121),(0,11866)],
    [(0,0),(0,3446),(0,126976),(0,393196),(0,186896),(0,9486)],
    [(0,0),(0,4529),(0,141009),(0,395899),(0,171059),(0,7504)],
    [(0,0),(0,5867),(0,155732),(0,396802),(0,155732),(0,5867)],
    [(0,0),(0,7504),(0,171059),(0,395899),(0,141009),(0,4529)],
    [(0,0),(0,9486),(0,186896),(0,393196),(0,126976),(0,3446)],
    [(0,0),(0,11866),(0,203121),(0,388741),(0,113691),(0,2581)],
    [(0,1),(0,14694),(0,219614),(0,382584),(0,101209),(0,1898)],
    [(0,4),(0,18027),(0,236227),(0,374817),(0,89557),(0,1368)],
    [(0,11),(0,21919),(0,252814),(0,365534),(0,78759),(0,963)],
    [(0,26),(0,26421),(0,269221),(0,354851),(0,68821),(0,660)],
    [(0,53),(0,31586),(0,285286),(0,342896),(0,59741),(0,438)],
    [(0,99),(0,37459),(0,300849),(0,329809),(0,51504),(0,280)],
    [(0,171),(0,44087),(0,315742),(0,315742),(0,44087),(0,171)],
    [(0,280),(0,51504),(0,329809),(0,300849),(0,37459),(0,99)],
    [(0,438),(0,59741),(0,342896),(0,285286),(0,31586),(0,53)],
    [(0,660),(0,68821),(0,354851),(0,269221),(0,26421),(0,26)],
    [(0,963),(0,78759),(0,365534),(0,252814),(0,21919),(0,11)],
    [(0,1368),(0,89557),(0,374817),(0,236227),(0,18027),(0,4)],
    [(0,1898),(0,101209),(0,382584),(0,219614),(0,14694),(0,1)]]⟩,
  ⟨9,0,10,5,[
    [(0,0),(23,0),(3484,0),(19509,0),(15439,0),(1544,0),(1,0)],
    [(0,0),(53,0),(4588,0),(20718,0),(13588,0),(1053,0)],
    [(0,0),(107,0),(5887,0),(21597,0),(11717,0),(692,0)],
    [(0,0),(197,0),(7372,0),(22102,0),(9892,0),(437,0)],
    [(0,0),(338,0),(9023,0),(22203,0),(8173,0),(263,0)],
    [(0,0),(549,0),(10804,0),(21894,0),(6604,0),(149,0)],
    [(0,0),(853,0),(12663,0),(21193,0),(5213,0),(78,0)],
    [(0,0),(1277,0),(14532,0),(20142,0),(4012,0),(37,0)],
    [(2,0),(1842,0),(16347,0),(18787,0),(3007,0),(15,0)],
    [(8,0),(2573,0),(18028,0),(17198,0),(2188,0),(5,0)]]⟩,
  ⟨12,0,4,5,[
    [(0,0),(0,0),(0,0),(0,4),(0,60),(0,60),(0,4)],
    [(0,0),(0,0),(0,0),(0,11),(0,75),(0,41),(0,1)],
    [(0,0),(0,0),(0,0),(0,24),(0,80),(0,24)],
    [(0,0),(0,0),(0,1),(0,41),(0,75),(0,11)]]⟩]

def tailLane2 : List Channel := [
  ⟨0,0,4,5,[
    [(0,0),(11,0),(75,0),(41,0),(1,0)],
    [(0,0),(24,0),(80,0),(24,0)],
    [(1,0),(41,0),(75,0),(11,0)],
    [(4,0),(60,0),(60,0),(4,0)]]⟩,
  ⟨3,0,10,5,[
    [(0,0),(0,338),(0,9023),(0,22203),(0,8173),(0,263)],
    [(0,0),(0,549),(0,10804),(0,21894),(0,6604),(0,149)],
    [(0,0),(0,853),(0,12663),(0,21193),(0,5213),(0,78)],
    [(0,0),(0,1277),(0,14532),(0,20142),(0,4012),(0,37)],
    [(0,2),(0,1842),(0,16347),(0,18787),(0,3007),(0,15)],
    [(0,8),(0,2573),(0,18028),(0,17198),(0,2188),(0,5)],
    [(0,23),(0,3484),(0,19509),(0,15439),(0,1544),(0,1)],
    [(0,53),(0,4588),(0,20718),(0,13588),(0,1053)],
    [(0,107),(0,5887),(0,21597),(0,11717),(0,692)],
    [(0,197),(0,7372),(0,22102),(0,9892),(0,437)]]⟩,
  ⟨4,0,20,5,[
    [(0,0),(4934,0),(145864,0),(396404,0),(165864,0),(6934,0)],
    [(0,0),(6366,0),(160801,0),(396701,0),(150731,0),(5401,0)],
    [(0,0),(8111,0),(176316,0),(395186,0),(136236,0),(4151,0)],
    [(0,0),(10219,0),(192299,0),(391889,0),(122449,0),(3144,0)],
    [(0,0),(12742,0),(208632,0),(386852,0),(109432,0),(2342,0)],
    [(1,0),(15734,0),(225179,0),(380149,0),(97224,0),(1713,0)],
    [(5,0),(19246,0),(241806,0),(371856,0),(85861,0),(1226,0)],
    [(14,0),(23336,0),(258351,0),(362091,0),(75351,0),(857,0)],
    [(32,0),(28054,0),(274664,0),(350964,0),(65704,0),(582,0)],
    [(64,0),(33452,0),(290577,0),(338617,0),(56907,0),(383,0)],
    [(117,0),(39574,0),(305934,0),(325184,0),(48949,0),(242,0)],
    [(200,0),(46461,0),(320571,0),(310821,0),(41801,0),(146,0)],
    [(323,0),(54151,0),(334326,0),(295686,0),(35431,0),(83,0)],
    [(500,0),(62669,0),(347049,0),(279939,0),(29799,0),(44,0)],
    [(746,0),(72037,0),(358592,0),(263742,0),(24862,0),(21,0)],
    [(1080,0),(82264,0),(368819,0),(247259,0),(20569,0),(9,0)],
    [(1523,0),(93351,0),(377606,0),(230646,0),(16871,0),(3,0)],
    [(2100,0),(105286,0),(384841,0),(214061,0),(13711,0),(1,0)],
    [(2839,0),(118044,0),(390434,0),(197644,0),(11039,0)],
    [(3772,0),(131587,0),(394307,0),(181537,0),(8797,0)]]⟩,
  ⟨8,0,20,5,[
    [(0,0),(0,1713),(0,97224),(0,380149),(0,225179),(0,15734),(0,1)],
    [(0,0),(0,2342),(0,109432),(0,386852),(0,208632),(0,12742)],
    [(0,0),(0,3144),(0,122449),(0,391889),(0,192299),(0,10219)],
    [(0,0),(0,4151),(0,136236),(0,395186),(0,176316),(0,8111)],
    [(0,0),(0,5401),(0,150731),(0,396701),(0,160801),(0,6366)],
    [(0,0),(0,6934),(0,165864),(0,396404),(0,145864),(0,4934)],
    [(0,0),(0,8797),(0,181537),(0,394307),(0,131587),(0,3772)],
    [(0,0),(0,11039),(0,197644),(0,390434),(0,118044),(0,2839)],
    [(0,1),(0,13711),(0,214061),(0,384841),(0,105286),(0,2100)],
    [(0,3),(0,16871),(0,230646),(0,377606),(0,93351),(0,1523)],
    [(0,9),(0,20569),(0,247259),(0,368819),(0,82264),(0,1080)],
    [(0,21),(0,24862),(0,263742),(0,358592),(0,72037),(0,746)],
    [(0,44),(0,29799),(0,279939),(0,347049),(0,62669),(0,500)],
    [(0,83),(0,35431),(0,295686),(0,334326),(0,54151),(0,323)],
    [(0,146),(0,41801),(0,310821),(0,320571),(0,46461),(0,200)],
    [(0,242),(0,48949),(0,325184),(0,305934),(0,39574),(0,117)],
    [(0,383),(0,56907),(0,338617),(0,290577),(0,33452),(0,64)],
    [(0,582),(0,65704),(0,350964),(0,274664),(0,28054),(0,32)],
    [(0,857),(0,75351),(0,362091),(0,258351),(0,23336),(0,14)],
    [(0,1226),(0,85861),(0,371856),(0,241806),(0,19246),(0,5)]]⟩,
  ⟨9,0,10,5,[
    [(0,0),(5,0),(2188,0),(17198,0),(18028,0),(2573,0),(8,0)],
    [(0,0),(15,0),(3007,0),(18787,0),(16347,0),(1842,0),(2,0)],
    [(0,0),(37,0),(4012,0),(20142,0),(14532,0),(1277,0)],
    [(0,0),(78,0),(5213,0),(21193,0),(12663,0),(853,0)],
    [(0,0),(149,0),(6604,0),(21894,0),(10804,0),(549,0)],
    [(0,0),(263,0),(8173,0),(22203,0),(9023,0),(338,0)],
    [(0,0),(437,0),(9892,0),(22102,0),(7372,0),(197,0)],
    [(0,0),(692,0),(11717,0),(21597,0),(5887,0),(107,0)],
    [(0,0),(1053,0),(13588,0),(20718,0),(4588,0),(53,0)],
    [(1,0),(1544,0),(15439,0),(19509,0),(3484,0),(23,0)]]⟩,
  ⟨12,0,4,5,[
    [(0,0),(0,0),(0,0),(0,0),(0,24),(0,80),(0,24)],
    [(0,0),(0,0),(0,0),(0,1),(0,41),(0,75),(0,11)],
    [(0,0),(0,0),(0,0),(0,4),(0,60),(0,60),(0,4)],
    [(0,0),(0,0),(0,0),(0,11),(0,75),(0,41),(0,1)]]⟩]

def tailLane3 : List Channel := [
  ⟨0,0,4,5,[
    [(0,0),(11,0),(75,0),(41,0),(1,0)],
    [(0,0),(24,0),(80,0),(24,0)],
    [(1,0),(41,0),(75,0),(11,0)],
    [(4,0),(60,0),(60,0),(4,0)]]⟩,
  ⟨3,0,10,5,[
    [(0,0),(0,263),(0,8173),(0,22203),(0,9023),(0,338)],
    [(0,0),(0,437),(0,9892),(0,22102),(0,7372),(0,197)],
    [(0,0),(0,692),(0,11717),(0,21597),(0,5887),(0,107)],
    [(0,0),(0,1053),(0,13588),(0,20718),(0,4588),(0,53)],
    [(0,1),(0,1544),(0,15439),(0,19509),(0,3484),(0,23)],
    [(0,5),(0,2188),(0,17198),(0,18028),(0,2573),(0,8)],
    [(0,15),(0,3007),(0,18787),(0,16347),(0,1842),(0,2)],
    [(0,37),(0,4012),(0,20142),(0,14532),(0,1277)],
    [(0,78),(0,5213),(0,21193),(0,12663),(0,853)],
    [(0,149),(0,6604),(0,21894),(0,10804),(0,549)]]⟩,
  ⟨4,0,20,5,[
    [(0,0),(4151,0),(136236,0),(395186,0),(176316,0),(8111,0)],
    [(0,0),(5401,0),(150731,0),(396701,0),(160801,0),(6366,0)],
    [(0,0),(6934,0),(165864,0),(396404,0),(145864,0),(4934,0)],
    [(0,0),(8797,0),(181537,0),(394307,0),(131587,0),(3772,0)],
    [(0,0),(11039,0),(197644,0),(390434,0),(118044,0),(2839,0)],
    [(1,0),(13711,0),(214061,0),(384841,0),(105286,0),(2100,0)],
    [(3,0),(16871,0),(230646,0),(377606,0),(93351,0),(1523,0)],
    [(9,0),(20569,0),(247259,0),(368819,0),(82264,0),(1080,0)],
    [(21,0),(24862,0),(263742,0),(358592,0),(72037,0),(746,0)],
    [(44,0),(29799,0),(279939,0),(347049,0),(62669,0),(500,0)],
    [(83,0),(35431,0),(295686,0),(334326,0),(54151,0),(323,0)],
    [(146,0),(41801,0),(310821,0),(320571,0),(46461,0),(200,0)],
    [(242,0),(48949,0),(325184,0),(305934,0),(39574,0),(117,0)],
    [(383,0),(56907,0),(338617,0),(290577,0),(33452,0),(64,0)],
    [(582,0),(65704,0),(350964,0),(274664,0),(28054,0),(32,0)],
    [(857,0),(75351,0),(362091,0),(258351,0),(23336,0),(14,0)],
    [(1226,0),(85861,0),(371856,0),(241806,0),(19246,0),(5,0)],
    [(1713,0),(97224,0),(380149,0),(225179,0),(15734,0),(1,0)],
    [(2342,0),(109432,0),(386852,0),(208632,0),(12742,0)],
    [(3144,0),(122449,0),(391889,0),(192299,0),(10219,0)]]⟩,
  ⟨8,0,20,5,[
    [(0,0),(0,1080),(0,82264),(0,368819),(0,247259),(0,20569),(0,9)],
    [(0,0),(0,1523),(0,93351),(0,377606),(0,230646),(0,16871),(0,3)],
    [(0,0),(0,2100),(0,105286),(0,384841),(0,214061),(0,13711),(0,1)],
    [(0,0),(0,2839),(0,118044),(0,390434),(0,197644),(0,11039)],
    [(0,0),(0,3772),(0,131587),(0,394307),(0,181537),(0,8797)],
    [(0,0),(0,4934),(0,145864),(0,396404),(0,165864),(0,6934)],
    [(0,0),(0,6366),(0,160801),(0,396701),(0,150731),(0,5401)],
    [(0,0),(0,8111),(0,176316),(0,395186),(0,136236),(0,4151)],
    [(0,0),(0,10219),(0,192299),(0,391889),(0,122449),(0,3144)],
    [(0,0),(0,12742),(0,208632),(0,386852),(0,109432),(0,2342)],
    [(0,1),(0,15734),(0,225179),(0,380149),(0,97224),(0,1713)],
    [(0,5),(0,19246),(0,241806),(0,371856),(0,85861),(0,1226)],
    [(0,14),(0,23336),(0,258351),(0,362091),(0,75351),(0,857)],
    [(0,32),(0,28054),(0,274664),(0,350964),(0,65704),(0,582)],
    [(0,64),(0,33452),(0,290577),(0,338617),(0,56907),(0,383)],
    [(0,117),(0,39574),(0,305934),(0,325184),(0,48949),(0,242)],
    [(0,200),(0,46461),(0,320571),(0,310821),(0,41801),(0,146)],
    [(0,323),(0,54151),(0,334326),(0,295686),(0,35431),(0,83)],
    [(0,500),(0,62669),(0,347049),(0,279939),(0,29799),(0,44)],
    [(0,746),(0,72037),(0,358592),(0,263742),(0,24862),(0,21)]]⟩,
  ⟨9,0,10,5,[
    [(0,0),(0,0),(1277,0),(14532,0),(20142,0),(4012,0),(37,0)],
    [(0,0),(2,0),(1842,0),(16347,0),(18787,0),(3007,0),(15,0)],
    [(0,0),(8,0),(2573,0),(18028,0),(17198,0),(2188,0),(5,0)],
    [(0,0),(23,0),(3484,0),(19509,0),(15439,0),(1544,0),(1,0)],
    [(0,0),(53,0),(4588,0),(20718,0),(13588,0),(1053,0)],
    [(0,0),(107,0),(5887,0),(21597,0),(11717,0),(692,0)],
    [(0,0),(197,0),(7372,0),(22102,0),(9892,0),(437,0)],
    [(0,0),(338,0),(9023,0),(22203,0),(8173,0),(263,0)],
    [(0,0),(549,0),(10804,0),(21894,0),(6604,0),(149,0)],
    [(0,0),(853,0),(12663,0),(21193,0),(5213,0),(78,0)]]⟩,
  ⟨12,0,4,5,[
    [(0,0),(0,0),(0,0),(0,0),(0,4),(0,60),(0,60),(0,4)],
    [(0,0),(0,0),(0,0),(0,0),(0,11),(0,75),(0,41),(0,1)],
    [(0,0),(0,0),(0,0),(0,0),(0,24),(0,80),(0,24)],
    [(0,0),(0,0),(0,0),(0,1),(0,41),(0,75),(0,11)]]⟩]

def tailLane4 : List Channel := [
  ⟨0,0,4,5,[
    [(0,0),(11,0),(75,0),(41,0),(1,0)],
    [(0,0),(24,0),(80,0),(24,0)],
    [(1,0),(41,0),(75,0),(11,0)],
    [(4,0),(60,0),(60,0),(4,0)]]⟩,
  ⟨3,0,10,5,[
    [(0,0),(0,197),(0,7372),(0,22102),(0,9892),(0,437)],
    [(0,0),(0,338),(0,9023),(0,22203),(0,8173),(0,263)],
    [(0,0),(0,549),(0,10804),(0,21894),(0,6604),(0,149)],
    [(0,0),(0,853),(0,12663),(0,21193),(0,5213),(0,78)],
    [(0,0),(0,1277),(0,14532),(0,20142),(0,4012),(0,37)],
    [(0,2),(0,1842),(0,16347),(0,18787),(0,3007),(0,15)],
    [(0,8),(0,2573),(0,18028),(0,17198),(0,2188),(0,5)],
    [(0,23),(0,3484),(0,19509),(0,15439),(0,1544),(0,1)],
    [(0,53),(0,4588),(0,20718),(0,13588),(0,1053)],
    [(0,107),(0,5887),(0,21597),(0,11717),(0,692)]]⟩,
  ⟨4,0,20,5,[
    [(0,0),(3446,0),(126976,0),(393196,0),(186896,0),(9486,0)],
    [(0,0),(4529,0),(141009,0),(395899,0),(171059,0),(7504,0)],
    [(0,0),(5867,0),(155732,0),(396802,0),(155732,0),(5867,0)],
    [(0,0),(7504,0),(171059,0),(395899,0),(141009,0),(4529,0)],
    [(0,0),(9486,0),(186896,0),(393196,0),(126976,0),(3446,0)],
    [(0,0),(11866,0),(203121,0),(388741,0),(113691,0),(2581,0)],
    [(1,0),(14694,0),(219614,0),(382584,0),(101209,0),(1898,0)],
    [(4,0),(18027,0),(236227,0),(374817,0),(89557,0),(1368,0)],
    [(11,0),(21919,0),(252814,0),(365534,0),(78759,0),(963,0)],
    [(26,0),(26421,0),(269221,0),(354851,0),(68821,0),(660,0)],
    [(53,0),(31586,0),(285286,0),(342896,0),(59741,0),(438,0)],
    [(99,0),(37459,0),(300849,0),(329809,0),(51504,0),(280,0)],
    [(171,0),(44087,0),(315742,0),(315742,0),(44087,0),(171,0)],
    [(280,0),(51504,0),(329809,0),(300849,0),(37459,0),(99,0)],
    [(438,0),(59741,0),(342896,0),(285286,0),(31586,0),(53,0)],
    [(660,0),(68821,0),(354851,0),(269221,0),(26421,0),(26,0)],
    [(963,0),(78759,0),(365534,0),(252814,0),(21919,0),(11,0)],
    [(1368,0),(89557,0),(374817,0),(236227,0),(18027,0),(4,0)],
    [(1898,0),(101209,0),(382584,0),(219614,0),(14694,0),(1,0)],
    [(2581,0),(113691,0),(388741,0),(203121,0),(11866,0)]]⟩,
  ⟨8,0,20,5,[
    [(0,0),(0,660),(0,68821),(0,354851),(0,269221),(0,26421),(0,26)],
    [(0,0),(0,963),(0,78759),(0,365534),(0,252814),(0,21919),(0,11)],
    [(0,0),(0,1368),(0,89557),(0,374817),(0,236227),(0,18027),(0,4)],
    [(0,0),(0,1898),(0,101209),(0,382584),(0,219614),(0,14694),(0,1)],
    [(0,0),(0,2581),(0,113691),(0,388741),(0,203121),(0,11866)],
    [(0,0),(0,3446),(0,126976),(0,393196),(0,186896),(0,9486)],
    [(0,0),(0,4529),(0,141009),(0,395899),(0,171059),(0,7504)],
    [(0,0),(0,5867),(0,155732),(0,396802),(0,155732),(0,5867)],
    [(0,0),(0,7504),(0,171059),(0,395899),(0,141009),(0,4529)],
    [(0,0),(0,9486),(0,186896),(0,393196),(0,126976),(0,3446)],
    [(0,0),(0,11866),(0,203121),(0,388741),(0,113691),(0,2581)],
    [(0,1),(0,14694),(0,219614),(0,382584),(0,101209),(0,1898)],
    [(0,4),(0,18027),(0,236227),(0,374817),(0,89557),(0,1368)],
    [(0,11),(0,21919),(0,252814),(0,365534),(0,78759),(0,963)],
    [(0,26),(0,26421),(0,269221),(0,354851),(0,68821),(0,660)],
    [(0,53),(0,31586),(0,285286),(0,342896),(0,59741),(0,438)],
    [(0,99),(0,37459),(0,300849),(0,329809),(0,51504),(0,280)],
    [(0,171),(0,44087),(0,315742),(0,315742),(0,44087),(0,171)],
    [(0,280),(0,51504),(0,329809),(0,300849),(0,37459),(0,99)],
    [(0,438),(0,59741),(0,342896),(0,285286),(0,31586),(0,53)]]⟩,
  ⟨9,0,10,5,[
    [(0,0),(0,0),(692,0),(11717,0),(21597,0),(5887,0),(107,0)],
    [(0,0),(0,0),(1053,0),(13588,0),(20718,0),(4588,0),(53,0)],
    [(0,0),(1,0),(1544,0),(15439,0),(19509,0),(3484,0),(23,0)],
    [(0,0),(5,0),(2188,0),(17198,0),(18028,0),(2573,0),(8,0)],
    [(0,0),(15,0),(3007,0),(18787,0),(16347,0),(1842,0),(2,0)],
    [(0,0),(37,0),(4012,0),(20142,0),(14532,0),(1277,0)],
    [(0,0),(78,0),(5213,0),(21193,0),(12663,0),(853,0)],
    [(0,0),(149,0),(6604,0),(21894,0),(10804,0),(549,0)],
    [(0,0),(263,0),(8173,0),(22203,0),(9023,0),(338,0)],
    [(0,0),(437,0),(9892,0),(22102,0),(7372,0),(197,0)]]⟩,
  ⟨12,0,4,5,[
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,24),(0,80),(0,24)],
    [(0,0),(0,0),(0,0),(0,0),(0,1),(0,41),(0,75),(0,11)],
    [(0,0),(0,0),(0,0),(0,0),(0,4),(0,60),(0,60),(0,4)],
    [(0,0),(0,0),(0,0),(0,0),(0,11),(0,75),(0,41),(0,1)]]⟩]

def tailLane5 : List Channel := [
  ⟨0,0,4,5,[
    [(0,0),(11,0),(75,0),(41,0),(1,0)],
    [(0,0),(24,0),(80,0),(24,0)],
    [(1,0),(41,0),(75,0),(11,0)],
    [(4,0),(60,0),(60,0),(4,0)]]⟩,
  ⟨3,0,10,5,[
    [(0,0),(0,149),(0,6604),(0,21894),(0,10804),(0,549)],
    [(0,0),(0,263),(0,8173),(0,22203),(0,9023),(0,338)],
    [(0,0),(0,437),(0,9892),(0,22102),(0,7372),(0,197)],
    [(0,0),(0,692),(0,11717),(0,21597),(0,5887),(0,107)],
    [(0,0),(0,1053),(0,13588),(0,20718),(0,4588),(0,53)],
    [(0,1),(0,1544),(0,15439),(0,19509),(0,3484),(0,23)],
    [(0,5),(0,2188),(0,17198),(0,18028),(0,2573),(0,8)],
    [(0,15),(0,3007),(0,18787),(0,16347),(0,1842),(0,2)],
    [(0,37),(0,4012),(0,20142),(0,14532),(0,1277)],
    [(0,78),(0,5213),(0,21193),(0,12663),(0,853)]]⟩,
  ⟨4,0,20,5,[
    [(0,0),(2839,0),(118044,0),(390434,0),(197644,0),(11039,0)],
    [(0,0),(3772,0),(131587,0),(394307,0),(181537,0),(8797,0)],
    [(0,0),(4934,0),(145864,0),(396404,0),(165864,0),(6934,0)],
    [(0,0),(6366,0),(160801,0),(396701,0),(150731,0),(5401,0)],
    [(0,0),(8111,0),(176316,0),(395186,0),(136236,0),(4151,0)],
    [(0,0),(10219,0),(192299,0),(391889,0),(122449,0),(3144,0)],
    [(0,0),(12742,0),(208632,0),(386852,0),(109432,0),(2342,0)],
    [(1,0),(15734,0),(225179,0),(380149,0),(97224,0),(1713,0)],
    [(5,0),(19246,0),(241806,0),(371856,0),(85861,0),(1226,0)],
    [(14,0),(23336,0),(258351,0),(362091,0),(75351,0),(857,0)],
    [(32,0),(28054,0),(274664,0),(350964,0),(65704,0),(582,0)],
    [(64,0),(33452,0),(290577,0),(338617,0),(56907,0),(383,0)],
    [(117,0),(39574,0),(305934,0),(325184,0),(48949,0),(242,0)],
    [(200,0),(46461,0),(320571,0),(310821,0),(41801,0),(146,0)],
    [(323,0),(54151,0),(334326,0),(295686,0),(35431,0),(83,0)],
    [(500,0),(62669,0),(347049,0),(279939,0),(29799,0),(44,0)],
    [(746,0),(72037,0),(358592,0),(263742,0),(24862,0),(21,0)],
    [(1080,0),(82264,0),(368819,0),(247259,0),(20569,0),(9,0)],
    [(1523,0),(93351,0),(377606,0),(230646,0),(16871,0),(3,0)],
    [(2100,0),(105286,0),(384841,0),(214061,0),(13711,0),(1,0)]]⟩,
  ⟨8,0,20,5,[
    [(0,0),(0,383),(0,56907),(0,338617),(0,290577),(0,33452),(0,64)],
    [(0,0),(0,582),(0,65704),(0,350964),(0,274664),(0,28054),(0,32)],
    [(0,0),(0,857),(0,75351),(0,362091),(0,258351),(0,23336),(0,14)],
    [(0,0),(0,1226),(0,85861),(0,371856),(0,241806),(0,19246),(0,5)],
    [(0,0),(0,1713),(0,97224),(0,380149),(0,225179),(0,15734),(0,1)],
    [(0,0),(0,2342),(0,109432),(0,386852),(0,208632),(0,12742)],
    [(0,0),(0,3144),(0,122449),(0,391889),(0,192299),(0,10219)],
    [(0,0),(0,4151),(0,136236),(0,395186),(0,176316),(0,8111)],
    [(0,0),(0,5401),(0,150731),(0,396701),(0,160801),(0,6366)],
    [(0,0),(0,6934),(0,165864),(0,396404),(0,145864),(0,4934)],
    [(0,0),(0,8797),(0,181537),(0,394307),(0,131587),(0,3772)],
    [(0,0),(0,11039),(0,197644),(0,390434),(0,118044),(0,2839)],
    [(0,1),(0,13711),(0,214061),(0,384841),(0,105286),(0,2100)],
    [(0,3),(0,16871),(0,230646),(0,377606),(0,93351),(0,1523)],
    [(0,9),(0,20569),(0,247259),(0,368819),(0,82264),(0,1080)],
    [(0,21),(0,24862),(0,263742),(0,358592),(0,72037),(0,746)],
    [(0,44),(0,29799),(0,279939),(0,347049),(0,62669),(0,500)],
    [(0,83),(0,35431),(0,295686),(0,334326),(0,54151),(0,323)],
    [(0,146),(0,41801),(0,310821),(0,320571),(0,46461),(0,200)],
    [(0,242),(0,48949),(0,325184),(0,305934),(0,39574),(0,117)]]⟩,
  ⟨9,0,10,5,[
    [(0,0),(0,0),(338,0),(9023,0),(22203,0),(8173,0),(263,0)],
    [(0,0),(0,0),(549,0),(10804,0),(21894,0),(6604,0),(149,0)],
    [(0,0),(0,0),(853,0),(12663,0),(21193,0),(5213,0),(78,0)],
    [(0,0),(0,0),(1277,0),(14532,0),(20142,0),(4012,0),(37,0)],
    [(0,0),(2,0),(1842,0),(16347,0),(18787,0),(3007,0),(15,0)],
    [(0,0),(8,0),(2573,0),(18028,0),(17198,0),(2188,0),(5,0)],
    [(0,0),(23,0),(3484,0),(19509,0),(15439,0),(1544,0),(1,0)],
    [(0,0),(53,0),(4588,0),(20718,0),(13588,0),(1053,0)],
    [(0,0),(107,0),(5887,0),(21597,0),(11717,0),(692,0)],
    [(0,0),(197,0),(7372,0),(22102,0),(9892,0),(437,0)]]⟩,
  ⟨12,0,4,5,[
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,4),(0,60),(0,60),(0,4)],
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,11),(0,75),(0,41),(0,1)],
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,24),(0,80),(0,24)],
    [(0,0),(0,0),(0,0),(0,0),(0,1),(0,41),(0,75),(0,11)]]⟩]

def tailNet : Network
  | 0 => tailLane0
  | 1 => tailLane1
  | 2 => tailLane2
  | 3 => tailLane3
  | 4 => tailLane4
  | 5 => tailLane5
  | _ => []

theorem tail_valid : tailGrid.valid tailNet dTail=true := by decide +kernel
theorem tail_passed : tailGrid.passes tailNet lotTail=true := by decide +kernel

end Aster71.Biv
end
end

/- AsterSlots71 -/
section
/-! Allocate the available third-derivative factors among the seven elementary identities. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tickets
open Koala73.Pivot7101 Finset
variable {a b c d e f h i j l k m n p q r s t u w x y z : ℕ}
  {R : Type*} [CommRing R] {J : Jet R}

structure Fits (a b c s e k : ℕ) : Prop where
  gain : k ≤ 3*a
  third : k ≤ 2*a+e
  slack : k ≤ 3*s
  pair : k ≤ 2*s+e
  space : k ≤ s+b+c
  stock : k ≤ s+b+e
  light : 4*k ≤ 6*s+3*b
  tight : 3*k ≤ 4*s+2*b+e

structure Reserve (a b c s k j n l u : ℕ) : Prop where
  value : k = 3*j+2*n+l
  used : j+n+l ≤ a
  need : u ≤ k
  saving : k ≤ s+u
  singles : u ≤ 2*j+n
  plain : u ≤ b+c
  doubles : u ≤ b+j
  joint : 2*u ≤ 2*j+b+n

theorem slots (h : Fits a b c s e k) :
    ∃ j n l u, j ≤ e ∧ Reserve a b c s k j n l u := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := h
  let j := max (max (k-2*a) (k-2*s)) (max (k-s-b) (3*k-4*s-2*b))
  have hj : j ≤ e := by unfold j;omega
  have hg : 3*j ≤ k := by unfold j;omega
  have ha : k ≤ 2*a+j := by unfold j;omega
  have hs : k ≤ 2*s+j := by unfold j;omega
  have hb : k ≤ s+b+j := by unfold j;omega
  have hc : 3*k ≤ 4*s+2*b+j := by unfold j;omega
  let n := (k-3*j)/2
  let l := k-3*j-2*n
  let u := k-s
  refine ⟨j,n,l,u,hj,?_⟩
  constructor <;> simp only [u,l,n] <;> omega

theorem distribute (h : Reserve a b c s k j n l u) :
    ∃ r x y h z,r ≤ n ∧ x+y+h+z=j ∧ r+2*x+y ≤ b ∧ h ≤ c ∧ r+2*x+y+h=u := by
  obtain ⟨_,_,_,_,h₁,h₂,h₃,h₄⟩ := h
  let r := min (min n b) u
  let v := u-r
  have hr : r ≤ n ∧ r ≤ b ∧ r ≤ u := by unfold r;omega
  have hv : v ≤ 2*j := by unfold v r;omega
  have hs : v ≤ b-r+c := by unfold v;omega
  let x := v-j
  have hx : 2*x ≤ b-r := by unfold x v r;omega
  let d := min c (v-2*x)
  let y := v-2*x-d
  let z := j-x-d-y
  refine ⟨r,x,y,d,z,hr.1,?_⟩
  have he : r+v=u := by unfold v;omega
  simp only [z,y,d]
  have hx' : x = v-j := rfl
  omega

end Aster71.Tickets
end
end

end
