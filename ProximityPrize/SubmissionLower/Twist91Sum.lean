import ProximityPrize.SubmissionLower.Twist91Slices
import ProximityPrize.SubmissionLower.FourthLead91

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Koala6979.Proof04
variable [regime97:ContactRegime87]
noncomputable section
open Part23 MvPolynomial Finset Module
namespace Twisted
variable {k:Type*} [Field k]

theorem rx97:rx 1≤rx 0:=by
  change capIndex97 regime97.tier ≤ capTotal97 regime97.tier
  exact (tier_bounds99 _).1

theorem price_shift (p q r x y:Caps 2) :
    L91 p q r (x+y)=L91 p q r x + L91 p q r y := by
  simp only [L91,Pi.add_apply,Nat.cast_add]
  ring

theorem price_scale (p q r x:Caps 2) (n:ℕ) :
    L91 p q r (n • x)=n*L91 p q r x := by
  simp only [L91,Pi.smul_apply,smul_eq_mul,Nat.cast_mul]
  ring

def root (p q r:Caps 2) := anchor93 p q r

theorem shift_sq (t p q r:Caps 2) (ht:t 1+6≤t 0) (hp:p 1≤p 0) (hq:q 1≤q 0+1) (hr:r 1≤r 0)
    (l:ℕ) :
    sq count4 (t+(6*l) • p) (6 • q) (6 • r) =
    sq count4 t (6 • q) (6 • r) + (l:ℝ)*(L91 p q r t + root p q r) +
      3*l*((l:ℝ)-1)*L91 p q r p := by
  induction l with
  | zero=>simp
  | succ l ih =>
    let z:=t+(6*l) • p
    have hz:z 1+6≤z 0:=by
      have := Nat.mul_le_mul_left (6*l) hp
      change t 1 + 6*l*p 1 + 6 ≤ t 0 + 6*l*p 0
      omega
    have h := affineCube93 z p q r hz hp hq hr
    change cube count4 z (6 • p) (6 • q) (6 • r) = L91 p q r z+root p q r at h
    have e:cube count4 z (6 • p) (6 • q) (6 • r) =
        cube count4 z (6 • q) (6 • r) (6 • p) := by
      unfold cube sq
      rw [show z+6 • r+6 • p+6 • q=z+6 • p+6 • q+6 • r by ac_rfl,
        show z+6 • r+6 • q=z+6 • q+6 • r by ac_rfl,
        show z+6 • r+6 • p=z+6 • p+6 • r by ac_rfl]
      ring
    rw [e,cube] at h
    unfold z at h
    rw [price_shift,price_scale,ih] at h
    rw [Nat.mul_succ,add_smul,←add_assoc]
    push_cast at h ⊢
    linarith only [h]

theorem price_base {b j N:ℕ} (hj:7≤j) (hjb:j≤b+1) (h:ℕ) (hh:h≤N)
    (p q r:Caps 2) :
    L91 p q r (base b j N h) = N*L91 p q r (tx b j) +
      L91 p q r ![6*b,0] - h * L91 p q r ![1,4] -
      ((2*h-N:ℕ):ℝ)*L91 p q r (step b j) := by
  have he:base b j N h + h • (![1,4]:Caps 2) + (2*h-N) • step b j =
      N • tx b j + (![6*b,0]:Caps 2):=by
    obtain ⟨hb,hk⟩:=(packed hj hjb N).2 h hh
    change h+(2*h+N-2*N)*(b-2)≤N*(b-1)+6*b at hb
    change 4*h+(2*h+N-2*N)*(j-6)≤N*(j-2) at hk

    have ez:2*h+N-2*N=2*h-N:=by omega
    funext i
    fin_cases i
    · change N*(b-1)+6*b-(h+(2*h+N-2*N)*(b-2))+h*1+(2*h-N)*(b-2)=N*(b-1)+6*b
      rw [ez] at hb ⊢
      omega
    · change N*(j-2)-(4*h+(2*h+N-2*N)*(j-6))+h*4+(2*h-N)*(j-6)=N*(j-2)+0
      rw [ez] at hk ⊢
      omega
  have hm:=congrArg (L91 p q r) he
  rw [price_shift,price_shift,price_shift,price_scale,price_scale,price_scale] at hm
  linarith only [hm]

theorem sum_y (n:ℕ) : ∑ h∈range (n+1),(h:ℝ)=n*((n:ℝ)+1)/2:=by
  induction n with
  | zero=>simp
  | succ n ih =>
    rw [sum_range_succ,ih]
    push_cast
    ring

theorem sum_e (l:ℕ) : ∑ h∈range (6*l+1),((2*h-6*l:ℕ):ℝ)=3*l*(3*(l:ℝ)+1):=by
  rw [show 6*l+1=3*l+(3*l+1) by omega,sum_range_add]
  have z : ∑ h∈range (3*l),((2*h-6*l:ℕ):ℝ)=0:=by
    refine sum_eq_zero fun h hh=>?_
    rw [mem_range] at hh
    simp [show 2*h-6*l=0 by omega]
  rw [z,zero_add,show 3*(l:ℝ)*(3*l+1)=2*∑ h∈range (3*l+1),(h:ℝ) by
    rw [sum_y];push_cast;ring,mul_sum]
  refine sum_congr rfl fun h hh=>?_
  rw [show 2*(3*l+h)-6*l=2*h by omega]
  push_cast
  rfl

def start0 (b j:ℕ) : ℝ :=
  ∑h∈range 6, sq count4 (front b j h) (q6 b j) u6

def start1 (b j:ℕ) : ℝ :=
  ∑h∈range 6, (L91 (tx b j) (qx b j) rx (front b j h)+root (tx b j) (qx b j) rx)

theorem front_sum {b j:ℕ} (hj:7≤j) (hjb:j≤b+1) (l:ℕ) :
    (∑h∈range 6, sq count4 (front b j h+(6*l) • tx b j) (q6 b j) u6) =
      start0 b j + l * start1 b j +
        6 * (3*l*((l:ℝ)-1)*L91 (tx b j) (qx b j) rx (tx b j)) := by
  rw [start0,start1,mul_sum,←sum_add_distrib,
    show ∀x:ℝ,6*x=∑_h∈range 6,x from fun x=>by simp,←sum_add_distrib]
  refine sum_congr rfl fun h hh=>?_
  rw [mem_range] at hh
  exact shift_sq (front b j h) (tx b j) (qx b j) rx (show 6*(j+1)-4*h+6≤12*b-h by omega)
    (show j-2≤b-1 by omega) hjb rx97 l

def c0 (b j:ℕ) : ℝ :=
  L91 (px b j) (qx b j) rx ![6*b,0]+root (px b j) (qx b j) rx

theorem tail_sum {b j:ℕ} (hj:7≤j) (hjb:j≤b+1) (l:ℕ) :
    (∑h∈range (6*l+1),cube count4 (base b j (6*l) h) (6 • px b j) (q6 b j) u6) =
      let F:=L91 (px b j) (qx b j) rx
      (6*(l:ℝ)+1)*(6*l*F (tx b j)+c0 b j) -
       (6*l*(6*l+1)/2)*F ![1,4] - 3*l*(3*l+1)*F (step b j) := by
  let F:=L91 (px b j) (qx b j) rx
  let a:=6*l*F (tx b j)+c0 b j
  change _ = (6*(l:ℝ)+1)*a - (6*l*(6*l+1)/2)*F ![1,4] - 3*l*(3*l+1)*F (step b j)
  rw [show (6*(l:ℝ)+1)*a=∑_h∈range (6*l+1),a by simp,
    show (6*(l:ℝ)*(6*l+1)/2)=∑h∈range (6*l+1),(h:ℝ) by rw [sum_y];push_cast;rfl,
    ←sum_e,Finset.sum_mul,Finset.sum_mul,←sum_sub_distrib,←sum_sub_distrib]
  refine sum_congr rfl fun h hh=>?_
  have hi:=Nat.le_of_lt_succ (mem_range.mp hh)

  have e:=affineCube93 (base b j (6*l) h) (px b j) (qx b j) rx (wideCone93 hj hjb h hi)
    (show j-3≤b-1 by omega) hjb rx97
  change _ = L91 (px b j) (qx b j) rx (base b j (6*l) h) + root (px b j) (qx b j) rx at e
  rw [price_base hj hjb h hi] at e
  unfold q6 u6
  rw [e]
  unfold a c0 F
  push_cast
  ring

def rem0 (b j:ℕ) := start0 b j + c0 b j
def rem1 (b j:ℕ) :=
  let F:=L91 (px b j) (qx b j) rx
  start1 b j -18*L91 (tx b j) (qx b j) rx (tx b j) +
    6*c0 b j+6*F (tx b j) - 3*F ![1,4] - 3*F (step b j)
theorem bill_eq {b j:ℕ} (hj:7≤j) (hjb:j≤b+1) (l:ℕ) :
    bill b j (6*l) = (l:ℝ)^2*lead91 b j + l*rem1 b j+rem0 b j := by
  rw [split_bill hj hjb,front_sum hj hjb,tail_sum hj hjb]
  simp only [rem0,rem1,lead91,px,qx,rx,step,tx]
  ring

















end Twisted

end
end Koala6979.Proof04

