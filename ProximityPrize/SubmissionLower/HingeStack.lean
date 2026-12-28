-- Pure-Nat evaluators and cached cornerB4 over iwantaname21's 71.12 submission be9d010b
-- (commit 31573dfd5); all mathematical statements preserved identically.
import ProximityPrize.SubmissionLower.HingeFaces
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false

section HingeStack
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
namespace Aster71.Hinge
open Finset Contact
variable {a w k p m d n R P : ℕ}

def tail (a m P R : ℕ) := ∑ d ∈ range (R+1), tailLoss a m P (R-d)

theorem change_d (hw : w = 2*P+R) (hk : (3*k≤w ∧ k+2≤P ∧ 2*R≤P ∧ R+2≤P)) (hr : R≤k)
    (ha : 2*w≤a) (hm : 3*w≤2*m) (hm' : m≤a) (hd : d≤R) :
    6*((face a w k P m d:ℤ) - face a w k (P-1) m d + tailLoss a m P (R-d)) =
      sumPoly m (P-d:ℕ) (R-d:ℕ) ((R-d:ℕ)+1:ℤ) := by
  have h := low_change (C:=P-d) (R:=R-d) (E:=k-d) (a:=a) (m:=m) (d:=d)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : d≤P)] at h
  have hx := signed_layer (C:=P-d) (R:=R-d) (m:=m) (by omega) (by omega)
  have hf := face_eq (C:=P-d) (R:=R-d) (d:=d) (w:=w) (a:=a) (by omega) (by omega) k m
  have hg := face_eq (C:=P-d-1) (R:=R-d+2) (d:=d) (w:=w) (a:=a) (by omega) (by omega) k m
  rw [Nat.sub_add_cancel (by omega : d≤P)] at hf
  rw [show P-d-1+d=P-1 by omega] at hg
  rw [hf,hg,←hx]
  omega

theorem series_step (hp : R≤P) (hn : n≤R+1) (m : ℕ) :
    2*(∑ d ∈ range n, sumPoly m (P-d:ℕ) (R-d:ℕ) ((R-d:ℕ)+1:ℤ)) =
    partialPoly m P R n := by
  induction n with
  | zero => simp [partialPoly]
  | succ n ih =>
    rw [sum_range_succ,mul_add,ih (by omega),Nat.cast_sub (show n≤P by omega),
      Nat.cast_sub (show n≤R by omega),Nat.cast_succ]
    unfold partialPoly stepPoly sumPoly
    ring

theorem series_full (hp : R≤P) (m : ℕ) :
    2*(∑ d ∈ range (R+1),sumPoly m (P-d:ℕ) (R-d:ℕ) ((R-d:ℕ)+1:ℤ)) =
    stepPoly m P R := by
  rw [series_step hp le_rfl,partialPoly,Nat.cast_add,Nat.cast_one]
  unfold stepPoly
  ring

theorem change_p (hw : w = 2*P+R) (hk : (3*k≤w ∧ k+2≤P ∧ 2*R≤P ∧ R+2≤P)) (hr : R≤k)
    (ha : 2*w≤a) (hm : 3*w≤2*m) (hm' : m≤a) :
    12*((bill a w k P m:ℤ)-bill a w k (P-1) m+tail a m P R) = stepPoly m P R := by
  let g := fun d => (face a w k P m d:ℤ) - face a w k (P-1) m d
  have hs : (∑ d ∈ range (R+1),g d) = ∑ d ∈ range (k+1),g d := by
    refine sum_subset (range_mono (by omega)) ?_
    intro d hd he
    simp only [mem_range] at hd he
    unfold g
    rw [unrestricted (by omega) (by omega),unrestricted (by omega) (by omega),sub_self]
  have hu : (bill a w k P m:ℤ)-bill a w k (P-1) m = ∑ d ∈ range (R+1),g d := by
    rw [hs,bill,bill,Nat.cast_sum,Nat.cast_sum,←sum_sub_distrib]
  rw [hu,tail,Nat.cast_sum,←sum_add_distrib,←series_full (by omega : R≤P) m,show (12:ℤ)=2*6 by rfl,
    mul_assoc,mul_sum (range (R+1)) _ (6:ℤ)]
  exact congrArg ((2:ℤ)*·) (sum_congr rfl fun d hd => change_d hw hk hr ha hm hm'
    (Nat.le_of_lt_succ (mem_range.mp hd)))

def correction (a w p m : ℕ) :=
  ∑ i ∈ range (w/2-p), tail a m (p+1+i) (w-2*(p+1+i))

def refund (w p m : ℕ) :=
  ∑ i ∈ range (w/2-p), stepPoly m (p+1+i:ℕ) (w-2*(p+1+i):ℕ)

structure Scope (a w k p m : ℕ) : Prop where
  size : 2*w≤a
  lo : 3*w≤2*m
  hi : m≤a
  room : (3*(k+1)≤w ∧ k+2≤p ∧ 2*w≤5*p+4)
  cut : 2*p≤w
  depth : w≤2*p+k

theorem bill_run (h : Scope a w k p m) (hn : n≤w/2-p) :
    12*((bill a w k (p+n) m:ℤ)-bill a w k p m+
        ∑ i ∈ range n,(tail a m (p+1+i) (w-2*(p+1+i)):ℤ)) =
      ∑ i ∈ range n,stepPoly m (p+1+i:ℕ) (w-2*(p+1+i):ℕ) := by
  rcases h with ⟨ha,hm,hm',hk,hp,hr⟩
  induction n with
  | zero => simp
  | succ n ih =>
    specialize ih (by omega)
    have h := change_p (P:=p+1+n) (R:=w-2*(p+1+n)) (k:=k)
      (by omega : w=_) (by exact ⟨by omega,by omega,by omega,by omega⟩) (by omega) ha hm hm'
    rw [show p+1+n-1=p+n by omega] at h
    rw [sum_range_succ,sum_range_succ,show p+n.succ=p+1+n by omega]
    omega

theorem bill_closed (h : Scope a w k p m) :
    12*(bill a w k p m:ℤ) = 12*cost a w k m - refund w p m + 12*correction a w p m := by
  have he := bill_run h (n:=w/2-p) le_rfl
  rcases h with ⟨ha,hm,hm',hk,hp,hr⟩
  rw [show p+(w/2-p)=w/2 by omega,last_bill (by omega)] at he
  unfold refund correction
  rw [Nat.cast_sum]
  omega

end Aster71.Hinge
end HingeStack

section HingeFast
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Aster71.Hinge
open Finset
variable {a w p n m k P R : ℕ}

def atEnd (w p : ℕ) (g : ℤ → ℤ) : ℤ :=
  g ((w:ℤ)-2*p-2) - g ((w:ℤ)-2*(w/2:ℕ)-2)

theorem boundary (f : ℕ → ℕ → ℤ) (g : ℤ → ℤ) (s : ℤ)
    (hf : ∀ P R : ℕ, w=2*P+R → s*f P R = g R - g ((R:ℤ)-2)) (hp : 2*p≤w) :
    s*(∑ i ∈ range (w/2-p),f (p+1+i) (w-2*(p+1+i))) = atEnd w p g := by
  have h : ∀ n≤w/2-p, s*(∑ i ∈ range n,f (p+1+i) (w-2*(p+1+i))) =
      g ((w:ℤ)-2*p-2)-g ((w:ℤ)-2*(p+n:ℕ)-2) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      rw [sum_range_succ,mul_add,ih (by omega),hf _ _ (by omega),
        show ((w-2*(p+1+n):ℕ):ℤ)=(w:ℤ)-2*(p+n:ℕ)-2 by omega,
        show (w:ℤ)-2*(p+n:ℕ)-2-2=(w:ℤ)-2*(p+(n+1):ℕ)-2 by omega]
      omega
  specialize h (w/2-p) le_rfl
  rw [show p+(w/2-p)=w/2 by omega] at h
  exact h

def antiderivative (w m r : ℤ) : ℤ :=
  (r+2)*(r+4)*(40*m^2*r+60*m^2+10*m*r^2-40*m*r*w+60*m*r-60*m*w+60*m+
    28*r^3-30*r^2*w+97*r^2+20*r*w^2-60*r*w+54*r+30*w^2)

/-- The polynomial at the lower endpoint vanishes at -2. At -1 the
remaining term is quadratic. Both cases use a single final subtraction. -/
def residualFee (w p m : ℕ) : ℤ :=
  if 2*(p+1)≤w then
    let r := w-2*(p+1)
    let a := (r+2)*(r+4)
    let u := w%2
    let positive := a*(40*m*m*r+60*m*m+10*m*r*r+60*m*r+60*m+28*r*r*r+
      97*r*r+20*r*w*w+54*r+30*w*w) + u*60*m*w
    let negative := a*(40*m*r*w+60*m*w+30*r*r*w+60*r*w) +
      u*15*(4*m*m+2*m+2*w*w+6*w+3)
    (positive:ℤ)-negative
  else 0

theorem residualFee_eq (hp : 2*p≤w) (m : ℕ) :
    residualFee w p m = atEnd w p (antiderivative w m) := by
  unfold residualFee atEnd
  split
  next hk =>
    dsimp only
    rw [show (w:ℤ)-2*(p:ℤ)-2 = ↑(w-2*(p+1)) by omega,
      show (w:ℤ)-2*↑(w/2:ℕ)-2=↑(w%2)-2 by omega]
    unfold antiderivative
    rcases (show w%2=0 ∨ w%2=1 by omega) with h|h <;> rw [h] <;> push_cast <;> ring
  next hk =>
    rw [show p=w/2 by omega,sub_self]

def resPos (w p m : ℕ) : ℕ :=
  if (2 * (p + 1)).ble w then
    let r := w - 2 * (p + 1)
    let a := (r + 2) * (r + 4)
    let u := w % 2
    a * (40*m*m*r + 60*m*m + 10*m*r*r + 60*m*r + 60*m + 28*r*r*r +
      97*r*r + 20*r*w*w + 54*r + 30*w*w) + u * 60 * m * w
  else 0

def resNeg (w p m : ℕ) : ℕ :=
  if (2 * (p + 1)).ble w then
    let r := w - 2 * (p + 1)
    let a := (r + 2) * (r + 4)
    let u := w % 2
    a * (40*m*r*w + 60*m*w + 30*r*r*w + 60*r*w) +
      u * 15 * (4*m*m + 2*m + 2*w*w + 6*w + 3)
  else 0

theorem residualFee_eq_sub (w p m : ℕ) :
    residualFee w p m = (resPos w p m : ℤ) - (resNeg w p m : ℤ) := by
  unfold residualFee resPos resNeg
  by_cases h : 2 * (p + 1) ≤ w
  · simp [h, Nat.ble_eq_true_of_le h]
  · have hb : (2 * (p + 1)).ble w = false := by cases hc : (2 * (p + 1)).ble w <;> first | rfl | exact absurd (Nat.ble_eq.mp hc) h
    simp [h, hb]

def rebate (w p m : ℕ) := residualFee w p m / 80

theorem rebate_eq (hp : 2*p≤w) (m : ℕ) : rebate w p m = refund w p m := by
  have h : 80*refund w p m=atEnd w p (antiderivative w m) := by
    exact boundary (fun P R => stepPoly m P R) _ _ (by
      intro P R he
      rw [he]
      push_cast
      unfold stepPoly antiderivative
      ring) hp
  rw [rebate,residualFee_eq hp,←h]
  omega

theorem rebate_mul80 (hp : 2*p≤w) (m : ℕ) :
    80 * rebate w p m = (resPos w p m : ℤ) - (resNeg w p m : ℤ) := by
  have h : 80 * refund w p m = atEnd w p (antiderivative w m) :=
    boundary (fun P R => stepPoly m P R) _ _ (by
      intro P R he; rw [he]; push_cast; unfold stepPoly antiderivative; ring) hp
  rw [rebate_eq hp, h, ← residualFee_eq hp, residualFee_eq_sub]

def tower (w p : ℕ) := ∑ i ∈ range (w/2-p),triangle (w-2*(p+1+i)+1)
def rowPoly (r : ℤ) := (r+2)*(r+4)*(2*r+3)
def rowTotal (w p : ℕ) : ℤ :=
  if 2*(p+1)≤w then
    let r := w-2*(p+1)
    (↑((r+2)*(r+4)*(2*r+3)):ℤ) - ↑(3*(w%2))
  else 0

theorem rowTotal_eq (hp : 2*p≤w) : rowTotal w p = atEnd w p rowPoly := by
  unfold rowTotal atEnd
  split
  next hk =>
    dsimp only
    rw [show (w:ℤ)-2*(p:ℤ)-2 = ↑(w-2*(p+1)) by omega,
      show (w:ℤ)-2*↑(w/2:ℕ)-2=↑(w%2)-2 by omega]
    unfold rowPoly
    rcases (show w%2=0 ∨ w%2=1 by omega) with h|h <;> rw [h] <;> push_cast <;> ring
  next hk =>
    rw [show p=w/2 by omega,sub_self]

def rows (w p : ℕ) : ℕ :=
  if (2 * (p + 1)).ble w then
    let r := w - 2 * (p + 1)
    ((r + 2) * (r + 4) * (2 * r + 3) - 3 * (w % 2)) / 24
  else 0
def tri (n : ℕ) := n*(n+1)/2

theorem tri_eq (n : ℕ) : tri n = triangle n := by
  unfold tri
  have := triangle_twice n
  omega

theorem rows_eq (hp : 2*p≤w) : rows w p = tower w p := by
  have h : 24*(tower w p:ℤ) = atEnd w p rowPoly := by
    rw [tower,Nat.cast_sum]
    refine boundary (fun _ R => (triangle (R+1):ℤ)) _ _ ?_ hp
    intro P R _
    have hu : 2*(triangle (R+1):ℤ) = ((R:ℤ)+1)*(R+1+1) := by
      exact_mod_cast triangle_twice (R+1)
    rw [show (24:ℤ)=12*2 by rfl,mul_assoc,hu]
    unfold rowPoly
    ring
  have hrt : rowTotal w p = 24 * (tower w p : ℤ) := by rw [rowTotal_eq hp, h]
  unfold rows
  unfold rowTotal at hrt
  by_cases hk : 2 * (p + 1) ≤ w
  · rw [if_pos (Nat.ble_eq_true_of_le hk)]
    rw [if_pos hk] at hrt
    dsimp only at hrt ⊢
    set r := w - 2 * (p + 1)
    have hge : 3 * (w % 2) ≤ (r + 2) * (r + 4) * (2 * r + 3) := by
      have h24 : 24 ≤ (r + 2) * (r + 4) * (2 * r + 3) :=
        Nat.mul_le_mul (Nat.mul_le_mul (by omega : 2 ≤ r + 2) (by omega : 4 ≤ r + 4)) (by omega : 3 ≤ 2 * r + 3)
      omega
    have hnat : (r + 2) * (r + 4) * (2 * r + 3) - 3 * (w % 2) = 24 * tower w p := by omega
    rw [hnat, Nat.mul_div_cancel_left _ (by decide)]
  · rw [if_neg (by simp [Nat.ble_eq, hk])]
    rw [if_neg hk] at hrt
    omega
end Aster71.Hinge
end HingeFast

section HingeShift
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace Aster71.Hinge
open Finset
variable {a w p n m k P R v r j b t x z : ℕ}

theorem tail_mono {f g : ℕ → ℕ → ℕ} (C : ℕ)
    (h : ∀ d t, d≤R → t≤R-d → f d t ≤ g d t + C) :
    (∑ d ∈ range (R+1),∑ t ∈ range (R-d+1), f d t) ≤
      (∑ d ∈ range (R+1),∑ t ∈ range (R-d+1),g d t) + triangle (R+1)*C := by
  rw [triangle,sum_mul,←sum_add_distrib]
  refine sum_le_sum fun d hd => ?_
  rw [mem_range] at hd
  have he : (R+1-d)*C=∑ _ ∈ range (R-d+1), C := by
    rw [sum_const,card_range,smul_eq_mul,show R+1-d=R-d+1 by omega]
  rw [he,←sum_add_distrib]
  exact sum_le_sum fun t ht => h d t (by omega) (Nat.le_of_lt_succ (mem_range.mp ht))

theorem tail_max (hv : m+P+R≤a+v) :
    tail a m P R ≤ triangle (R+1)*triangle (v-1) := by
  have h : tail a m P R ≤ (∑ d ∈ range (R+1), ∑ _t ∈ range (R-d+1),(0:ℕ)) +
      triangle (R+1)*triangle (v-1) := by
    unfold tail tailLoss
    refine tail_mono _ fun d t _ _ => ?_
    rw [zero_add]
    exact (loss_mono _ (by omega : m+P+(R-d)-(a+2*t) ≤ v)).trans (budget_loss ..)
  simpa only [sum_const_zero,zero_add] using h

theorem tail_shift (hv : m+P+R≤a+v) (hp : 3≤P) (hb : b≤a) (hj : j≤m) :
    tail a m P R ≤ tail (a-b) (m-j) (P-3) R + triangle (R+1)*(v*(j+3-b)) := by
  unfold tail tailLoss
  refine tail_mono _ fun d t _ _ => ?_
  refine (loss_lip _ _ _).trans (Nat.add_le_add_left ?_ _)
  exact Nat.mul_le_mul (by omega) (by omega)

def peak (a w p m : ℕ) := m+w-(a+p+1)

theorem three_shift (hp : 3≤p) (hw : 2*p≤w) (hb : b≤a) (hj : j≤m) :
    correction a w p m ≤ correction (a-b) (w-6) (p-3) (m-j) +
      tower w p * (peak a w p m*(j+3-b)) := by
  rw [correction,correction,tower,show (w-6)/2-(p-3)=w/2-p by omega,sum_mul,
    ←sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [mem_range] at hi
  rw [show w-6-2*(p-3+1+i)=w-2*(p+1+i) by omega,
    show p-3+1+i=p+1+i-3 by omega]
  exact tail_shift (by unfold peak;omega) (by omega) hb hj

theorem two_shift (hp : 2≤p) (hw : 2*(p+1)≤w) (hb : b≤a) (hj : j≤m) :
    correction a w p m ≤ correction (a-b) (w-6) (p-2) (m-j) +
      tower w p * (peak a w p m*(j+3-b)) +
      triangle (w-2*(p+1)+1) * triangle (peak a w p m-1) := by
  have h := three_shift (p:=p+1) (by omega) hw hb hj
  rw [show p+1-3=p-2 by omega] at h
  have h₁ : correction a w p m = correction a w (p+1) m + tail a m (p+1) (w-2*(p+1)) := by
    unfold correction
    rw [show w/2-p=w/2-(p+1)+1 by omega,sum_range_succ']
    simp only [Nat.add_zero, Nat.add_assoc, Nat.add_comm 1, Nat.add_left_comm 1]
  have h₂ : tower w (p+1)≤tower w p := by
    unfold tower
    rw [show w/2-p=w/2-(p+1)+1 by omega,sum_range_succ']
    refine le_trans ?_ (Nat.le_add_right _ _)
    refine sum_le_sum fun i _ => ?_
    rw [show p+1+(i+1)=p+1+1+i by omega]
  rw [h₁]
  refine Nat.add_le_add (h.trans (Nat.add_le_add_left ?_ _)) (tail_max (by unfold peak;omega))
  exact Nat.mul_le_mul h₂ (Nat.mul_le_mul_right _ (by unfold peak;omega))

end Aster71.Hinge
end HingeShift

section HingePay
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace Aster71.Hinge
open Finset Contact
variable {a w p n m k e b r j δ : ℕ}

def budgetTail (a w p m b r j : ℕ) :=
  let v := peak a w p m
  rows w p * (v*(j+3-b)) +
    (if r=2 then tri (w-2*(p+1)+1)*tri (v-1) else 0)

theorem both (hp : 3≤p) (hw : 2*(p+1)≤w) (hb : b≤a) (hj : j≤m) (hr : r=2 ∨ r=3) :
    correction a w p m ≤ correction (a-b) (w-6) (p-r) (m-j) + budgetTail a w p m b r j := by
  simp only [budgetTail,rows_eq (by omega : 2*p≤w),tri_eq]
  rcases hr with rfl | rfl
  · rw [if_pos rfl,←Nat.add_assoc]
    exact two_shift (by omega) hw hb hj
  · rw [if_neg (by decide : ¬ (3:ℕ)=2),Nat.add_zero]
    exact three_shift hp (by omega) hb hj

def allowed (a w k p m : ℕ) : Bool :=
  (2*w).ble a && (3*w).ble (2*m) && m.ble a &&
  (3*(k+1)).ble w && (k+2).ble p && (2*w).ble (5*p+4) &&
  (2*p).ble w && w.ble (2*p+k)

theorem allowed_scope (h : allowed a w k p m=true) : Scope a w k p m := by
  simp only [allowed, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨ha,hm⟩,hu⟩,hk1⟩,hk2⟩,hk3⟩,hp⟩,hr⟩ := h
  exact ⟨ha,hm,hu,⟨hk1,hk2,hk3⟩,hp,hr⟩

def value (a w k p m : ℕ) := 12*Trim.price a w k m - rebate w p m

theorem bill_value (h : Scope a w k p m) :
    12*(bill a w k p m:ℤ) =
    value a w k p m + 12*correction a w p m - 12*Trim.errorFix a w k m := by
  rw [bill_closed h,value,rebate_eq h.cut]
  rcases h with ⟨ha,hm,hu,hk,hp,hr⟩
  rw [Trim.price_eq ha (by omega) (by omega) (by omega)]
  ring

def penalty (a w k m b j : ℕ) :=
  Trim.changeFee (w-3*(k+1)) (w-6-3*(k-2+1)) (Trim.arg w m a k)
    (Trim.arg (w-6) (m-j) (a-b) (k-2))

theorem error_shift (b j : ℕ) (hw : 6≤w) (hk : 2≤k) (a m : ℕ) :
    Trim.errorFix (a-b) (w-6) (k-2) (m-j) ≤ Trim.errorFix a w k m + penalty a w k m b j := by
  unfold Trim.errorFix penalty
  exact Trim.change_bound (by omega) (by omega)

def approved (a w k p b r m δ j : ℕ) : Bool :=
  let a' := a - b
  let w' := w - 6
  let k' := k - 2
  let p' := p - r
  let m' := m - j
  allowed a w k p m && allowed a' w' k' p' m' &&
  b.ble a && j.ble m && (2 : ℕ).ble k && (3 : ℕ).ble p && (2 * (p + 1)).ble w &&
  (r.beq 2 || r.beq 3) &&
  (960 * (Trim.pricePos a w k m + Trim.priceNeg a' w' k' m' + penalty a w k m b j + budgetTail a w p m b r j) +
    resNeg w p m + resPos w' p' m').ble
    (960 * (δ + Trim.pricePos a' w' k' m' + Trim.priceNeg a w k m) +
      resPos w p m + resNeg w' p' m')

theorem approved_le (h : approved a w k p b r m δ j = true) :
    bill a w k p m ≤ δ + bill (a-b) (w-6) (k-2) (p-r) (m-j) := by
  simp only [approved, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h₁,h₂⟩,hb⟩,hj⟩,hk⟩,hp⟩,hw⟩,hr⟩,hg⟩ := h
  have s₁ := allowed_scope h₁
  have s₂ := allowed_scope h₂
  have x := bill_value s₁
  have y := bill_value s₂
  have hr₁ := rebate_mul80 s₁.cut m
  have hr₂ := rebate_mul80 s₂.cut (m - j)
  have hp₁ := Trim.price_eq_sub a w k m
  have hp₂ := Trim.price_eq_sub (a - b) (w - 6) (k - 2) (m - j)
  have hv₁ : 80 * value a w k p m = 960 * ((Trim.pricePos a w k m : ℤ) - Trim.priceNeg a w k m) -
      ((resPos w p m : ℤ) - resNeg w p m) := by
    unfold value; rw [hp₁]; linarith only [hr₁]
  have hv₂ : 80 * value (a - b) (w - 6) (k - 2) (p - r) (m - j) =
      960 * ((Trim.pricePos (a - b) (w - 6) (k - 2) (m - j) : ℤ) - Trim.priceNeg (a - b) (w - 6) (k - 2) (m - j)) -
      ((resPos (w - 6) (p - r) (m - j) : ℤ) - resNeg (w - 6) (p - r) (m - j)) := by
    unfold value; rw [hp₂]; linarith only [hr₂]
  have u := both hp hw hb hj hr
  have v := error_shift b j (by omega : 6≤w) hk a m
  omega

def test (a w k p b r m e δ j : ℕ) := approved a w k p b r (m-e*j) δ j

theorem checked {e : ℕ} (h : test a w k p b r m e δ j = true) :
    bill a w k p (m-e*j) ≤ δ + bill (a-b) (w-6) (k-2) (p-r) (m-(e+1)*j) := by
  rw [Nat.add_mul,one_mul,Nat.sub_add_eq]
  exact approved_le h
end Aster71.Hinge
end HingePay
