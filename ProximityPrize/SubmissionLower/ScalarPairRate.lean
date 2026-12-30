import ProximityPrize.SubmissionLower.Slateord6_19
import ProximityPrize.SubmissionLower.Arc037
import ProximityPrize.SubmissionLower.ScalarGrid
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

section
namespace Aster71.Hinge.Four
open Finset Contact
variable {a w p n m k P R v r j b t x z e δ d : ℕ}
theorem tail_shift (hv : m+P+R≤a+v) (hp : 2≤P) (hb : b≤a) (hj : j≤m) :
    tail a m P R ≤ tail (a-b) (m-j) (P-2) R + triangle (R+1)*(v*(j+2-b)) := by
  unfold tail tailLoss
  refine tail_mono _ fun d t _ _ => ?_
  refine (loss_lip _ _ _).trans (Nat.add_le_add_left ?_ _)
  exact Nat.mul_le_mul (by omega) (by omega)

theorem wide_shift (hp : 2≤p) (hw : 2*p≤w) (hb : b≤a) (hj : j≤m) :
    correction a w p m ≤ correction (a-b) (w-4) (p-2) (m-j) +
      tower w p * (peak a w p m*(j+2-b)) := by
  rw [correction,correction,tower,show (w-4)/2-(p-2)=w/2-p by omega,sum_mul,
    ←sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [mem_range] at hi
  rw [show w-4-2*(p-2+1+i)=w-2*(p+1+i) by omega,
    show p-2+1+i=p+1+i-2 by omega]
  exact tail_shift (by unfold peak;omega) (by omega) hb hj

theorem narrow_shift (hp : 1≤p) (hw : 2*(p+1)≤w) (hb : b≤a) (hj : j≤m) :
    correction a w p m ≤ correction (a-b) (w-4) (p-1) (m-j) +
      tower w p * (peak a w p m*(j+2-b)) +
      triangle (w-2*(p+1)+1) * triangle (peak a w p m-1) := by
  have h := wide_shift (p:=p+1) (by omega) hw hb hj
  rw [show p+1-2=p-1 by omega] at h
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

def budgetTail (a w p m b r j : ℕ) :=
  let v := peak a w p m
  rows w p * (v*(j+2-b)) +
    (if r=1 then tri (w-2*(p+1)+1)*tri (v-1) else 0)

theorem both (hp : 2≤p) (hw : 2*(p+1)≤w) (hb : b≤a) (hj : j≤m) (hr : r=1 ∨ r=2) :
    correction a w p m ≤ correction (a-b) (w-4) (p-r) (m-j) + budgetTail a w p m b r j := by
  simp only [budgetTail,rows_eq (by omega : 2*p≤w),tri_eq]
  rcases hr with rfl | rfl
  · rw [if_pos rfl,←Nat.add_assoc]
    exact narrow_shift (by omega) hw hb hj
  · rw [if_neg (by decide : ¬ (2:ℕ)=1),Nat.add_zero]
    exact wide_shift hp (by omega) hb hj

def penalty (a w k m b j : ℕ) :=
  Trim.changeFee (w-3*(k+1)) (w-4-3*(k-1+1)) (Trim.arg w m a k)
    (Trim.arg (w-4) (m-j) (a-b) (k-1))

theorem error_shift (b j : ℕ) (hw : 4≤w) (hk : 1≤k) (a m : ℕ) :
    Trim.errorFix (a-b) (w-4) (k-1) (m-j) ≤ Trim.errorFix a w k m + penalty a w k m b j := by
  unfold Trim.errorFix penalty
  exact Trim.change_bound (by omega) (by omega)


theorem change_dW (hw : w = 2*P+R) (hk : 3*k≤w ∧ k+2≤P ∧ 2*R≤P ∧ R+2≤P) (hr : R≤k)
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

theorem change_pW (hw : w = 2*P+R) (hk : 3*k≤w ∧ k+2≤P ∧ 2*R≤P ∧ R+2≤P) (hr : R≤k)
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
  exact congrArg ((2:ℤ)*·) (sum_congr rfl fun d hd => change_dW hw hk hr ha hm hm'
    (Nat.le_of_lt_succ (mem_range.mp hd)))

structure ScopeW (a w k p m : ℕ) : Prop where
  size : 2*w≤a
  lo : 3*w≤2*m
  hi : m≤a
  room : 3*(k+1)≤w ∧ k+2≤p ∧ 2*w≤5*p+4
  cut : 2*p≤w
  depth : w≤2*p+k

theorem bill_runW (h : ScopeW a w k p m) (hn : n≤w/2-p) :
    12*((bill a w k (p+n) m:ℤ)-bill a w k p m+
        ∑ i ∈ range n,(tail a m (p+1+i) (w-2*(p+1+i)):ℤ)) =
      ∑ i ∈ range n,stepPoly m (p+1+i:ℕ) (w-2*(p+1+i):ℕ) := by
  rcases h with ⟨ha,hm,hm',hk,hp,hr⟩
  induction n with
  | zero => simp
  | succ n ih =>
    specialize ih (by omega)
    have h := change_pW (P:=p+1+n) (R:=w-2*(p+1+n)) (k:=k)
      (by omega : w=_) (by exact ⟨by omega,by omega,by omega,by omega⟩) (by omega) ha hm hm'
    rw [show p+1+n-1=p+n by omega] at h
    rw [sum_range_succ,sum_range_succ,show p+n.succ=p+1+n by omega]
    omega

theorem bill_closedW (h : ScopeW a w k p m) :
    12*(bill a w k p m:ℤ) = 12*cost a w k m - refund w p m + 12*correction a w p m := by
  have he := bill_runW h (n:=w/2-p) le_rfl
  rcases h with ⟨ha,hm,hm',hk,hp,hr⟩
  rw [show p+(w/2-p)=w/2 by omega,last_bill (by omega)] at he
  unfold refund correction
  rw [Nat.cast_sum]
  omega

def allowedW (a w k p m : ℕ) : Bool :=
  decide (2*w≤a ∧ 3*w≤2*m ∧ m≤a ∧ (3*(k+1)≤w ∧ k+2≤p ∧ 2*w≤5*p+4) ∧ 2*p≤w ∧ w≤2*p+k)

theorem allowedW_scope (h : allowedW a w k p m=true) : ScopeW a w k p m := by
  simp only [allowedW,decide_eq_true_eq] at h
  obtain ⟨ha,hm,hu,hk,hp,hr⟩ := h
  exact ⟨ha,hm,hu,hk,hp,hr⟩

theorem bill_valueW (h : ScopeW a w k p m) :
    12*(bill a w k p m:ℤ) =
    value a w k p m + 12*correction a w p m - 12*Trim.errorFix a w k m := by
  rw [bill_closedW h,value,rebate_eq h.cut]
  rcases h with ⟨ha,hm,hu,hk,hp,hr⟩
  rw [Trim.price_eq ha (by omega) (by omega) (by omega)]
  ring

theorem high_dW (hw : w=2*P+R) (ha : 2*w≤a) (hm : a+2*w≤m) (hr : R≤k) (hk : 3*k≤w ∧ k+2≤P ∧ 2*R≤P ∧ R+2≤P)
    (hd : d≤R) :
    6*((face a w k P m d:ℤ)-face a w k (P-1) m d - ridge a m P (R-d)) =
      strip a P (R-d:ℕ) d := by
  have h := high_change (C:=P-d) (R:=R-d) (k:=k-d) (d:=d) (a:=a) (m:=m)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have hf := face_eq (C:=P-d) (R:=R-d) (d:=d) (w:=w) (a:=a) (by omega) (by omega) k m
  have hg := face_eq (C:=P-d-1) (R:=R-d+2) (d:=d) (w:=w) (a:=a) (by omega) (by omega) k m
  rw [Nat.sub_add_cancel (by omega : d≤P)] at h hf
  rw [show P-d-1+d=P-1 by omega] at hg
  rw [hf,hg,h]

theorem high_pW (hw : w=2*P+R) (ha : 2*w≤a) (hm : a+2*w≤m) (hr : R≤k) (hk : 3*k≤w ∧ k+2≤P ∧ 2*R≤P ∧ R+2≤P) :
    bill a w k P m = bill a w k (P-1) m + ∑ d ∈ range (R+1),ridge a m P (R-d) := by
  let g := fun d => (face a w k P m d:ℤ) - face a w k (P-1) m d
  have hs : (∑ d ∈ range (R+1),g d) = ∑ d ∈ range (k+1),g d := by
    refine sum_subset (range_mono (by omega)) ?_
    intro d hd he
    simp only [mem_range] at hd he
    unfold g
    rw [unrestricted (by omega) (by omega),unrestricted (by omega) (by omega),sub_self]
  have hu : (bill a w k P m:ℤ)-bill a w k (P-1) m = ∑ d ∈ range (R+1),g d := by
    rw [hs,bill,bill,Nat.cast_sum,Nat.cast_sum,←sum_sub_distrib]
  have hv : 6*((bill a w k P m:ℤ)-bill a w k (P-1) m -
      (∑ d ∈ range (R+1),ridge a m P (R-d) : ℕ))=0 := by
    rw [hu,Nat.cast_sum,←sum_sub_distrib,mul_sum,←strip_zero R a P]
    exact sum_congr rfl fun d hd => high_dW hw ha hm hr hk (Nat.le_of_lt_succ (mem_range.mp hd))
  omega

theorem balancedW (ha : 2*w≤a) (hm : a+2*w≤m) (hk : 3*k≤w ∧ k+2≤p ∧ 2*w≤5*p+4)
    (hp : 2*p≤w) (hr : w≤2*p+k) (h : cost a w k m ≤ columns a w k 1 m) :
    bill a w k p m ≤ space a w k p 1 m := by
  have aux : ∀ n, p≤n → 2*n≤w →
      (bill a w k n m≤space a w k n 1 m ↔ bill a w k p m≤space a w k p 1 m) := by
    intro n hn
    induction n,hn using Nat.le_induction with
    | base => exact fun _ => Iff.rfl
    | succ n hn ih =>
      intro he
      have hw : w=2*(n+1)+(w-2*(n+1)) := by omega
      have h₁ := high_pW (k:=k) hw ha hm (by omega) (by exact ⟨by omega,by omega,by omega,by omega⟩)
      have h₂ := space_step (a:=a) (k:=k) hw (by omega) (by omega) (by omega) m
      rw [h₁,h₂,Nat.add_le_add_iff_right,Nat.add_sub_cancel]
      exact ih (by omega)
  apply (aux (w/2) (by omega) (by omega)).mp
  rw [last_bill (by omega),space,pool_full]
  exact h

def approved (a w k p b r m δ j : ℕ) : Bool :=
  allowedW a w k p m && allowedW (a-b) (w-4) (k-1) (p-r) (m-j) &&
    decide (b≤a ∧ j≤m ∧ 1≤k ∧ 2≤p ∧ 2*(p+1)≤w ∧ (r=1 ∨ r=2) ∧
      value a w k p m + 12*(penalty a w k m b j + budgetTail a w p m b r j : ℕ) ≤
      12*(δ:ℤ) + value (a-b) (w-4) (k-1) (p-r) (m-j))

theorem approved_le (h : approved a w k p b r m δ j = true) :
    bill a w k p m ≤ δ + bill (a-b) (w-4) (k-1) (p-r) (m-j) := by
  simp only [approved,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨h₁,h₂⟩,hb,hj,hk,hp,hw,hr,hg⟩ := h
  have x := bill_valueW (allowedW_scope h₁)
  have y := bill_valueW (allowedW_scope h₂)
  have u := both hp hw hb hj hr
  have v := error_shift b j (by omega : 4≤w) hk a m
  omega

end Aster71.Hinge.Four
end

section
noncomputable section
namespace Aster71.Bevel.Four
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)


open Swell Biv
variable {L₀ L₁ t₀ δ Y₀ Y₁ X₀ : ℕ}

def bulkTest (b u a w z p t₀ r₀ m j δ : ℕ) : Bool :=
  decide (t₀=1 ∧ u=4 ∧ 3*z≤w ∧ 3*(z-1)≤w-4) && Hinge.Four.approved a w z p b r₀ m δ j

theorem bulkTest_sound (hh : bulkTest b u a w z p t₀ r₀ m j δ=true) :
    bulk a w z p m ≤ δ + bulk (a-b) (w-u) (z-t₀) (p-r₀) (m-j) := by
  simp only [bulkTest,Bool.and_eq_true,decide_eq_true_eq] at hh
  obtain ⟨⟨rfl,rfl,hz,hk⟩,hh⟩ := hh
  rw [bulk,bulk,←Hinge.bill_eq hz,←Hinge.bill_eq hk]
  exact Hinge.Four.approved_le hh

def rebateTest (b u a w z p t₀ r₀ Y₀ Y₁ m j δ : ℕ) :=
  let out := fastLine (a-b) (w-u) Y₁ (m-j) + shock a w z Y₀ m (a-b) (w-u) (z-t₀) Y₁ (m-j)
  let income := fastLine a w Y₀ m + δ
  decide (out ≤ income) && bulkTest b u a w z p t₀ r₀ m j (income-out)

theorem rebate_sound (hc : Y₁≤Y₀) (h : Fits a w z p Y₀ m)
    (h' : Fits (a-b) (w-u) (z-t₀) (p-r₀) Y₁ (m-j))
    (he : rebateTest b u a w z p t₀ r₀ Y₀ Y₁ m j δ=true) :
    bill a w z p (a+w-Y₀) m ≤
    δ + bill (a-b) (w-u) (z-t₀) (p-r₀) (a-b+(w-u)-Y₁) (m-j) := by
  simp only [rebateTest,Bool.and_eq_true,decide_eq_true_eq,fastLine_eq] at he
  have hb := bulkTest_sound he.2
  rw [add_comm δ]
  refine compare_bill (d:=m-j+(w-u)+a+4*z-(m+w+(a-b)+4*(z-t₀)))
    (X₀:=m-j+(w-u)+Y₁-(a-b+4*(z-t₀))) hc h h' (by omega) (by omega) ?_
  unfold bulk at hb
  unfold shock at he hb
  omega


variable {B : ℕ}

def trim (B : ℕ) (a w z p y r t j : ℕ) :=
  min y (min (a-B-t) (min ((a+4*p-t-w)/3)
    (min ((a-B+4*(p-r)-(t-j)-(w-4))/3)
      (min (a+2*(z+p)-t-w) (a-B+2*(z-1+(p-r))-(t-j)-(w-4))))))

def clipped (B : ℕ) (a w z p y l r t j δ : ℕ) :=
  let h := trim B a w z p y r t j
  let v := h+l-(B+4)
  decide ((B+4)≤h+l ∧ v≤h) &&
    checksFit a w z p h t && checksFit (a-B) (w-4) (z-1) (p-r) v (t-j) &&
    rebateTest B 4 a w z p 1 r h v t j δ

def bare (w t j : ℕ) := 2*t < 3*w ∨ 2*(t-j) < 3*(w-4)
instance (w t j : ℕ) : Decidable (bare w t j) := by unfold bare; infer_instance

def testOne (B : ℕ) (a w z p y l r t j δ : ℕ) :=
  if bare w t j then Flat.testOrder B 4 a w y l t j δ else clipped B a w z p y l r t j δ

def extra (_a _w _z _p _y _l _r _t _j : ℕ) := (0:ℕ)

def need (B : ℕ) :=
  max (262144*158+2795889*(B-2)+241*(131071*(B-2)))
    (max (262144*318+2795889*min (B-3) 5+241*(131071*(B-3)))
      (262144*397+2795889*min (B-4) 4+241*(131071*(B-4))))

def coupon (B : ℕ) (rare : Bool) (j : ℕ) : ℕ :=
  if rare then 160*(B+4-j) else B-2-j

def base (B : ℕ) (rare : Bool) : ℕ :=
  if rare then 160*(B+4)*262144-need B else if B=10 then 262142 else 262144

def rate (B : ℕ) (rare : Bool) : ℕ :=
  if rare then 241 else if B=10 then 2 else 1

def credit (B : ℕ) (rare : Bool) (_l _r i : ℕ) : ℕ :=
  base B rare-rate B rare*(i-131071*B)

def tariff (B : ℕ) (rare : Bool) (f i δ : ℕ) : ℕ :=
  δ+rate B rare*f*(i-131071*B)

variable {rare : Bool}


def hotTestW (a w z p m : ℕ) :=
  if w≤z then decide (w≤a ∧ w≤2*p+1) && hot a w m
  else decide (m≤a+2*w ∧ (w≤2*p+1 ∨ (2*p≤w ∧ (3*z≤w ∧ z+2≤p ∧ 2*w≤5*p+4) ∧ w≤2*p+z))) &&
    hotC a w z

theorem hotTestW_sound (hh : hotTestW a w z p m=true) :
    ∃ n, m≤n ∧ DoubleCut.BalancedC a w z p n := by
  unfold hotTestW at hh
  split at hh
  next hz =>
    rw [Bool.and_eq_true,decide_eq_true_eq] at hh
    obtain ⟨n,hm,hb⟩ := hot_sound hh.1.1 hh.2
    exact ⟨n,hm,full_balance hh.1.2 hz hb⟩
  rw [Bool.and_eq_true,decide_eq_true_eq] at hh
  obtain ⟨⟨hm,hp⟩,hc⟩ := hh
  have h := hotC_sound hc
  refine ⟨_,hm,?_⟩
  rcases hp with hp|⟨h₁,h₂,h₃⟩
  · exact crop_balance hp h
  simp only [hotC,decide_eq_true_eq] at hc
  refine ⟨le_rfl,?_⟩
  rw [DoubleCut.amount,←Hinge.bill_eq (by omega)]
  exact Hinge.Four.balancedW hc.1 le_rfl h₂ h₁ h₃ h.2

def checkAt (B : ℕ) (rare : Bool) (a w z p y l r m e U f j : ℕ) :=
  decide (B≤a ∧ 4≤w ∧ 1≤z ∧ r≤p ∧ l≤a+w-y ∧ coupon B rare 0*f≤U) &&
  Flat.hotTest (a-B) (w-4) m && hotTestW (a-B) (w-4) (z-1) (p-r) m &&
  testOne B a w z p y l r (m-e*j) j (U-coupon B rare j*f)

def meter (B : ℕ) (rare : Bool) (a w z p y l r m e U f : ℕ) :=
  Flat.check (fun j =>
    let x := extra a w z p y l r (m-e*j) j
    checkAt B rare (a+x) w z p (y+x) l r m e U f j) (B+5)

def height (B : ℕ) (a w z p y r t j : ℕ) :=
  if bare w t j then Flat.localCap B 4 a w y t else a+w-trim B a w z p y r t j

def column (w z t j : ℕ) := if bare w t j then w-4 else z

def localRank [CharP k 2130706433] (B : ℕ) (H : Form k) (α β : k) (a w z p y d N t g h l : ℕ) :=
  finrank k ((stock k a w z p (a+w-y) d N).map (modTestC H α β (a-B) (w-4) g h l t))

theorem local_fee_at [CharP k 2130706433] (hH : H ∈ frame k B 4 1 r l)
    (hu : Raw.index H=4) (h : checkAt B rare a w z p Y₀ l r m e n f j=true)
    (hp : Precision α β H j) (hj : j≤(B+4)) (d N : ℕ) :
    localRank B H α β a w z p Y₀ d N (m-e*j) (column w (z-1) (m-e*j) j) (column w (p-r) (m-e*j) j) (height B a w z p Y₀ r (m-e*j) j-l) + coupon B rare j*f ≤ n := by
  simp only [checkAt,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hb,hw,hz,hr,hl,hn⟩,ht⟩,hc⟩,he⟩ := h
  have hpay := Nat.mul_le_mul_right f (show coupon B rare j≤coupon B rare 0 by unfold coupon; split_ifs <;> omega)
  suffices hh : localRank B H α β a w z p Y₀ d N (m-e*j) (column w (z-1) (m-e*j) j) (column w (p-r) (m-e*j) j) (height B a w z p Y₀ r (m-e*j) j-l) ≤ n-coupon B rare j*f by omega
  unfold testOne at he
  unfold column height
  by_cases h0 : bare w (m-e*j) j
  · simp only [if_pos h0] at he ⊢
    unfold localRank
    obtain ⟨t,ht,hB⟩ := Flat.hotTest_sound ht
    simp only [Flat.testOrder,Bool.and_eq_true,decide_eq_true_eq] at he
    obtain ⟨⟨hy,hi,hv⟩,hs⟩ := he
    have hc' : a+w-Y₀ ≤ Flat.localCap B 4 a w Y₀ (m-e*j) :=
      Nat.sub_le_sub_left (min_le_left ..) _
    have hb' : H ∈ frame k B 4 4 4 l :=
      joint_box.mpr ⟨(joint_box.mp hH).1, hu.le, (index_caps H).1.trans hu.le,
        (index_caps H).2.trans hu.le,(joint_box.mp hH).2.2.2.2⟩
    have hl' : stock k a w z p (a+w-Y₀) d N ≤
        frame k a w w w (Flat.localCap B 4 a w Y₀ (m-e*j)) := by
      intro P hP
      obtain ⟨h₁,h₂,_,_,h₅⟩ := joint_box.mp (stock_le hP)
      exact joint_box.mpr ⟨h₁,h₂,(index_caps P).1.trans h₂,(index_caps P).2.trans h₂,h₅.trans hc'⟩
    have hx := modTest_boundC hb' hb hw hw hw (hl.trans hc') hp hB
      (show m-e*j-j ≤ t by omega) _ hl'
    apply Nat.le_of_add_le_add_right
    refine hx.trans ?_
    unfold Flat.localCap
    rw [show a+w-Flat.localTrim B 4 a w Y₀ (m-e*j)-l =
        a-B+(w-4)-(Flat.localTrim B 4 a w Y₀ (m-e*j)+l-(B+4)) by omega]
    exact Flat.step_sound (Flat.plain_of hi) (Flat.plain_of hv) hs
  simp only [if_neg h0] at he ⊢
  unfold localRank
  obtain ⟨t,hm,hB⟩ := hotTestW_sound hc
  simp only [clipped,Bool.and_eq_true,decide_eq_true_eq] at he
  obtain ⟨⟨⟨⟨hy,hs⟩,hi⟩,hv⟩,he⟩ := he
  have hc' : a+w-Y₀ ≤ a+w-trim B a w z p Y₀ r (m-e*j) j :=
    Nat.sub_le_sub_left (min_le_left ..) _
  have hl' : stock k a w z p (a+w-Y₀) d N ≤
      frame k a w z p (a+w-trim B a w z p Y₀ r (m-e*j) j) := by
    intro P hP
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := joint_box.mp (stock_le hP)
    exact joint_box.mpr ⟨h₁,h₂,h₃,h₄,h₅.trans hc'⟩
  have hx := modTest_boundC hH hb hw hz hr (hl.trans hc') hp hB
    (show m-e*j-j ≤ t by omega) _ hl'
  apply Nat.le_of_add_le_add_right
  refine hx.trans ?_
  rw [show a+w-trim B a w z p Y₀ r (m-e*j) j-l =
    a-B+(w-4)-(trim B a w z p Y₀ r (m-e*j) j+l-(B+4)) by omega]
  exact rebate_sound hs (fit_sound hi) (fit_sound hv) he

theorem local_fee [CharP k 2130706433] (hH : H ∈ frame k B 4 1 r l)
    (hu : Raw.index H=4) (h : meter B rare a w z p Y₀ l r m e n f=true)
    (hp : Precision α β H j) (hj : j≤(B+4)) (d N : ℕ) :
    let x := extra a w z p Y₀ l r (m-e*j) j
    finrank k ((stock k a w z p (a+w-Y₀) d N).map
      (modTestC H α β (a+x-B) (w-4) (column w (z-1) (m-e*j) j)
        (column w (p-r) (m-e*j) j) (height B (a+x) w z p (Y₀+x) r (m-e*j) j-l) (m-e*j))) +
        coupon B rare j*f ≤ n := by
  let x := extra a w z p Y₀ l r (m-e*j) j
  have hc : checkAt B rare (a+x) w z p (Y₀+x) l r m e n f j=true :=
    by unfold meter at h; have h₀ := Flat.checked h (by omega : j<(B+5)); exact h₀
  have he := local_fee_at hH hu hc hp hj d N
  have hi : stock k a w z p (a+w-Y₀) d N ≤ stock k (a+x) w z p (a+x+w-(Y₀+x)) d N := by
    intro F hF
    refine stock_mem.mpr fun u hu => ?_
    obtain ⟨ht,hh⟩ := stock_mem.mp hF u hu
    obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := tile.mp ht
    exact ⟨tile.mpr ⟨h₀.trans (Nat.le_add_right ..),h₁,h₂,h₃,by omega⟩,hh⟩
  unfold localRank at he
  exact le_trans (Nat.add_le_add_right (Submodule.finrank_mono (Submodule.map_mono hi)) _) he

variable {ι : Type} [Fintype ι] {pin msg : ι → k} {μ : ι → ℕ} [CharP k 2130706433]

theorem level_credit (hc : Fintype.card ι=262144)
    (hs : 160*(∑ i,μ i) ≤ need B + 241*(j-131071*B)) (l r : ℕ) :
    credit B true l r j ≤ ∑ i,coupon B true (μ i) := by
  have h (i : ι) : 160*(B+4) ≤ 160*μ i+coupon B true (μ i) := by
    change 160*(B+4) ≤ 160*μ i+160*(B+4-μ i)
    omega
  have hh := sum_le_sum (s:=univ) fun i _ => h i
  simp only [sum_const,card_univ,hc,smul_eq_mul,sum_add_distrib,←mul_sum] at hh
  change 160*(B+4)*262144-need B-241*(j-131071*B) ≤ _
  omega

theorem nine_credit (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hx : x∈H.support) (ht : Finsupp.weight slope x=topSlope H)
    (hd : x.degree=9) (hw : x 0<7) (l r : ℕ) :
    credit 9 false l r (altitude 131071 H) ≤ ∑ i,coupon 9 false (μ i) := by
  change 262144-1*(altitude 131071 H-1179639) ≤ ∑ i,(7-μ i)
  have := crest_bound hi hc hp hx ht hw 131071
  omega

theorem nine_peak (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hb : H.totalDegree=9) (hu : Raw.index H=4) (hs : 13 ≤ topSlope H) (l r : ℕ) :
    credit 9 false l r (altitude 131071 H) ≤ ∑ i,coupon 9 false (μ i) := by
  have hn : H ≠ 0 := by intro h;rw [h,totalDegree_zero] at hb;omega
  obtain ⟨x,hx,he⟩ := H.support.exists_mem_eq_sup (support_nonempty.mpr hn)
    (fun y => Finsupp.weight slope y)
  have ht : Finsupp.weight slope x = topSlope H := he.symm
  have ha : x.degree ≤ H.totalDegree := le_totalDegree hx
  have hw : ord x ≤ Raw.index H := Finset.le_sup (f:=fun x : Shape => ord x) hx
  have hz := hs.trans_eq ht.symm
  have hd := deg_eq x
  rw [slope_eq] at hz
  rw [ord_eq] at hw
  exact nine_credit hi hc hp hx ht (by omega) (by omega) l r

theorem crest_credit (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hx : x∈H.support) (ht : Finsupp.weight slope x=topSlope H)
    (hd : x.degree=9 ∧ x 0≤6 ∨ x.degree=10 ∧ x 0≤7)
    (l r : ℕ) :
    credit 10 false l r (altitude 131071 H) ≤ ∑ i,coupon 10 false (μ i) := by
  change 262142-2*(altitude 131071 H-1310710) ≤ ∑ i,(8-μ i)
  rcases hd with ⟨hd,hw⟩|⟨hd,hw⟩
  · let v := fun i => if x 0 < μ i then 1 else (0:ℕ)
    have hv (i : ι) : 2 ≤ (8-μ i)+2*v i := by unfold v;split <;> omega
    have hh := sum_le_sum (s:=univ) fun i _ => hv i
    simp only [sum_const,card_univ,hc,smul_eq_mul,sum_add_distrib,←mul_sum] at hh
    have hr := roots_bound (J:=univ) (μ:=v) hi (mem_support_iff.mp hx) (fun i _ => by
      unfold v
      split
      · rw [pow_one];exact peak_zero (hp i).divides hx ht ‹_›
      rw [pow_zero];exact one_dvd _)
    have hz := Raw.ceiling 131071 H x hx
    omega
  have := crest_bound hi hc hp hx ht (by omega : x 0 < 8) 131071
  omega

theorem slope_credit (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hb : H.totalDegree=10) (hu : Raw.index H=4) (hs : 13 ≤ topSlope H) (l r : ℕ) :
    credit 10 false l r (altitude 131071 H) ≤ ∑ i,coupon 10 false (μ i) := by
  have hn : H ≠ 0 := by intro h;rw [h,totalDegree_zero] at hb;omega
  obtain ⟨x,hx,he⟩ := H.support.exists_mem_eq_sup (support_nonempty.mpr hn)
    (fun y => Finsupp.weight slope y)
  have ht : Finsupp.weight slope x = topSlope H := he.symm
  refine crest_credit hi hc hp hx ht ?_ l r
  have ha : x.degree ≤ H.totalDegree := le_totalDegree hx
  have hw : ord x ≤ Raw.index H := Finset.le_sup (f:=fun x : Shape => ord x) hx
  have hz := hs.trans_eq ht.symm
  rw [slope_eq,deg_eq] at hz
  rw [deg_eq] at ha ⊢
  rw [ord_eq] at hw
  omega

theorem cap_four (hu : Raw.index H = 4) : Clipped.endWeight H ≤ 1 := by
  refine Finset.sup_le fun x hx => ?_
  have hh : Contact.ord x ≤ 4 := (show Contact.ord x ≤ Raw.index H from
    Finset.le_sup (f:=Finsupp.weight Fin.val) hx).trans hu.le
  rw [Clipped.tag_eq]
  rw [ord_eq] at hh
  omega
theorem topPair_cases (hu : Raw.index H = 4) (htop : Clipped.endWeight H = 1) :
    DoubleCut.topPair H = 1 ∨ DoubleCut.topPair H = 2 := by
  have hlo : 1 ≤ DoubleCut.topPair H := by
    rw [←htop]
    refine Finset.sup_le fun x hx => ?_
    have hj : Finsupp.weight DoubleCut.tag x ≤ DoubleCut.topPair H :=
      Finset.le_sup (f:=Finsupp.weight DoubleCut.tag) hx
    rw [Clipped.tag_eq]
    rw [DoubleCut.tag_eq] at hj
    omega
  have hhi : DoubleCut.topPair H ≤ 2 := by
    refine Finset.sup_le fun x hx => ?_
    have hh : Contact.ord x ≤ 4 := (show Contact.ord x ≤ Raw.index H from
      Finset.le_sup (f:=Finsupp.weight Fin.val) hx).trans hu.le
    rw [DoubleCut.tag_eq]
    rw [ord_eq] at hh
    omega
  omega



def advantage (B : ℕ) (a w z p y l r N i δ : ℕ) :=
  δ + volume (a-B) (w-4) (z-1) (p-r) (a+w-y-l) 131071 (N-i) <
    volume a w z p (a+w-y) 131071 N

def ticket (B : ℕ) (rare : Bool) (a w z p y l r m e U f i δ : ℕ) :=
  meter B rare a w z p y l r m e U f && decide (
    262144*U ≤ δ + base B rare*f)

theorem separate (hh : Raw.Atom R H) (hi : Function.Injective pin)
    (hp : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (hb : H.totalDegree=B) (hu : Raw.index H=4) (ht : Clipped.endWeight H=1)
    (hr : DoubleCut.topPair H=r) (hs : topSlope H=l)
    (hP : credit B rare l r (altitude 131071 H) ≤ ∑ i,coupon B rare (μ i))
    (hm : ticket B rare a w z p Y₀ l r m e n f (altitude 131071 H) δ=true)
    (hg : advantage B a w z p Y₀ l r q (altitude 131071 H) (tariff B rare f (altitude 131071 H) δ)) :
    ∃ F ∈ physical k a w w 131071 q,¬H ∣ F ∧ congruent pin msg (fun i => m-e*μ i) H F := by
  have hf : H ∈ frame k B 4 1 r l :=
    joint_box.mpr ⟨hb.le,hu.le,ht.le,hr.le,hs.le⟩
  rw [ticket,Bool.and_eq_true,decide_eq_true_eq] at hm
  have h₀ : volume a w z p (a+w-Y₀) 131071 q ≤ tariff B rare f (altitude 131071 H) δ +
      finrank k (reserveC pin msg (fun i => m-e*μ i) H a w z p (a+w-Y₀) 131071 q) := by
    let col₁ i := column w (z-1) (m-e*μ i) (μ i)
    let col₂ i := column w (p-r) (m-e*μ i) (μ i)
    let dx i := extra a w z p Y₀ l r (m-e*μ i) (μ i)
    let col₃ i := height B (a+dx i) w z p (Y₀+dx i) r (m-e*μ i) (μ i)-l
    let g (i : ι) := modTestC H (pin i) (msg i) (a+dx i-B) (w-4) (col₁ i) (col₂ i) (col₃ i) (m-e*μ i)
    let T (i : ι) := Image (pin i) (m-e*μ i) ⧸ shadowC H (pin i) (msg i)
      (a+dx i-B) (w-4) (col₁ i) (col₂ i) (col₃ i) (m-e*μ i)
    let _ : ∀ i,AddCommGroup (T i) := fun i => by unfold T;infer_instance
    let _ : ∀ i,Module k (T i) := fun i => by unfold T;infer_instance
    let S := stock k a w z p (a+w-Y₀) 131071 q
    have ha := simultaneous (V:=stock k a w z p (a+w-Y₀) 131071 q)
      (W:=reserveC pin msg (fun i => m-e*μ i) H a w z p (a+w-Y₀) 131071 q) (P:=T) g (by
        intro F hF ha
        refine in_reserveC.mpr ⟨hF,fun i => ?_⟩
        obtain ⟨G,_,hg⟩ := modTest_zeroC.mp (ha i)
        exact ⟨G,hg⟩)
    rw [stock_dim] at ha
    refine ha.trans (Nat.add_le_add_right ?_ _)
    have hlocal : (∑ i,finrank k (S.map (g i))) + (∑ i,coupon B rare (μ i))*f ≤ 262144*n := by
      rw [sum_mul,←sum_add_distrib,←hc,←card_univ,←smul_eq_mul,←sum_const]
      refine sum_le_sum fun i _ => local_fee hf hu hm.1 (hp i) ?_ 131071 q
      have := contact_bound hh (hp i).divides
      omega
    have hsum := Nat.mul_le_mul_right f hP
    have hnum := hm.2
    change (∑ i,finrank k (S.map (g i))) ≤ tariff B rare f (altitude 131071 H) δ
    have hbase : base B rare ≤ credit B rare l r (altitude 131071 H) +
        rate B rare*(altitude 131071 H-131071*B) := by unfold credit;omega
    have hfee := Nat.mul_le_mul_right f hbase
    rw [Nat.add_mul,show rate B rare*(altitude 131071 H-131071*B)*f =
      rate B rare*f*(altitude 131071 H-131071*B) by ring] at hfee
    unfold tariff
    omega
  by_contra! h
  have he : reserveC pin msg (fun i => m-e*μ i) H a w z p (a+w-Y₀) 131071 q ≤
      multipleC H a w z p (a+w-Y₀) 1 r l 131071 q := by
    intro F hF
    obtain ⟨hS,hc⟩ := in_reserveC.mp hF
    apply factor_physicalC (.inl ht) (.inl hr) (.inl hs) hS
    by_contra hn
    exact h F (stock_full hS) hn hc
  have h₁ := (Submodule.finrank_mono (R:=k) (M:=Form k) he).trans (multiple_dimC ..)
  rw [hb,hu] at h₁
  exact (show ¬ volume a w z p (a+w-Y₀) 131071 q ≤ _ from Nat.not_le.mpr hg)
    (h₀.trans (Nat.add_le_add_left h₁ _))



theorem restoreW (hp : 2*p≤w) (hk : 3*z≤w ∧ z+2≤p ∧ 2*w≤5*p+4) (hw : w≤2*p+z) (ha : w≤a)
    (f : Shape → ℕ) :
    DoubleCut.agg a w z (w/2) f = DoubleCut.agg a w z p f +
      ∑ i ∈ range (w/2-p), Hinge.band a (p+1+i) (w-2*(p+1+i)) f := by
  have h : ∀ n≤w/2-p, DoubleCut.agg a w z (p+n) f = DoubleCut.agg a w z p f +
      ∑ i ∈ range n, Hinge.band a (p+1+i) (w-2*(p+1+i)) f := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      have hu := Hinge.pool_step (k:=z) (P:=p+1+n) (R:=w-2*(p+1+n))
        (by omega : w=_) ha (by omega) (by constructor <;> omega) f
      rw [show p+1+n-1=p+n by omega] at hu
      rw [sum_range_succ,←Nat.add_assoc (DoubleCut.agg a w z p f),←ih (by omega),show p+n.succ=p+1+n by omega]
      exact hu
  specialize h (w/2-p) le_rfl
  rwa [Nat.add_sub_of_le (by omega : p≤w/2)] at h

theorem layer_countW (hp : 2*p≤w) (hk : 3*z≤w ∧ z+2≤p ∧ 2*w≤5*p+4) (hw : w≤2*p+z) (ha : w≤a)
    (f : Shape → ℕ) (g : ℤ → ℤ) (M : ℤ) (hM : 0<M)
    (h : ∀ P R : ℕ, w=2*P+R → p<P → M*(Hinge.band a P R f:ℤ)=g R-g ((R:ℤ)-2)) :
    DoubleCut.agg a w z p f = DoubleCut.agg a w z (w/2) f - DoubleCut.removed w p g M := by
  rw [restoreW hp hk hw ha]
  have H : ∀ n≤w/2-p, M*(∑ i ∈ range n,(Hinge.band a (p+1+i) (w-2*(p+1+i)) f:ℤ)) =
      g ((w:ℤ)-2*p-2)-g ((w:ℤ)-2*(p+n:ℕ)-2) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      rw [sum_range_succ,mul_add,ih (by omega),h _ _ (by omega) (by omega),
        show ((w-2*(p+1+n):ℕ):ℤ)=(w:ℤ)-2*(p+n:ℕ)-2 by omega,
        show (w:ℤ)-2*(p+n:ℕ)-2-2=(w:ℤ)-2*(p+(n+1):ℕ)-2 by omega]
      omega
  specialize H (w/2-p) le_rfl
  rw [show p+(w/2-p)=w/2 by omega,←Nat.cast_sum] at H
  rw [DoubleCut.removed,Hinge.atEnd,←H,Int.mul_ediv_cancel_left _ (ne_of_gt hM),Int.toNat_natCast,
    Nat.add_sub_cancel]

theorem fastCount_eqW (hp : 2*p≤w) (hk : 3*z≤w ∧ z+2≤p ∧ 2*w≤5*p+4) (hw : w≤2*p+z) (hf : Clipped.Fits a w z) :
    DoubleCut.count a w z p = DoubleCut.fastCount a w z p := by
  have he (p : ℕ) : DoubleCut.count a w z p = DoubleCut.agg a w z p DoubleCut.faceCount := by
    simp [DoubleCut.agg,DoubleCut.faceCount,DoubleCut.count]
  rw [he,layer_countW hp hk hw hf.tall DoubleCut.faceCount (DoubleCut.arcCount a w) 96 (by decide) ?_,
    ←he,(DoubleCut.core_count a w z),hf.massC]
  · rfl
  · intro P R hu hc
    rw [hu]
    have := hf.tall
    exact DoubleCut.arcCount_eq (by omega) (by omega)

theorem fastDegree_eqW (hp : 2*p≤w) (hk : 3*z≤w ∧ z+2≤p ∧ 2*w≤5*p+4) (hw : w≤2*p+z) (hf : Clipped.Fits a w z) :
    DoubleCut.degree a w z p = DoubleCut.fastDegree a w z p := by
  have he (p : ℕ) : DoubleCut.degree a w z p = DoubleCut.agg a w z p DoubleCut.faceDegree := rfl
  rw [he,layer_countW hp hk hw hf.tall DoubleCut.faceDegree (DoubleCut.arcDegree a w) 1920 (by decide) ?_,
    ←he,(DoubleCut.core_degree a w z),hf.fullC]
  · rfl
  · intro P R hu hc
    rw [hu]
    have := hf.tall
    exact DoubleCut.arcDegree_eq (by omega) (by omega)

inductive ModelW (a w z p : ℕ) : Prop
  | plain (ha : w≤a) (hp : w≤2*p+1) (hz : w≤z)
  | cropped (hp : w≤2*p+1) (hf : Clipped.Fits a w z)
  | both (hp : 2*p≤w) (hk : 3*z≤w ∧ z+2≤p ∧ 2*w≤5*p+4) (hw : w≤2*p+z) (hf : Clipped.Fits a w z)

def modelTestW (a w z p : ℕ) : Bool :=
  if w≤z then decide (w≤a ∧ w≤2*p+1)
  else fitsTest a w z && decide (w≤2*p+1 ∨ (2*p≤w ∧ (3*z≤w ∧ z+2≤p ∧ 2*w≤5*p+4) ∧ w≤2*p+z))

theorem modelTestW_sound (hh : modelTestW a w z p=true) : ModelW a w z p := by
  unfold modelTestW at hh
  split at hh
  next h =>
    rw [decide_eq_true_eq] at hh
    exact .plain hh.1 hh.2 h
  rw [Bool.and_eq_true,decide_eq_true_eq] at hh
  obtain ⟨h,hp|⟨h₁,h₂,h₃⟩⟩ := hh
  · exact .cropped hp (fits_sound h)
  exact .both h₁ h₂ h₃ (fits_sound h)

theorem baseCount_eqW (h : ModelW a w z p) : baseCount a w z p = DoubleCut.count a w z p := by
  cases h with
  | plain ha hp hz => exact baseCount_eq (.plain ha hp hz)
  | cropped hp hf => exact baseCount_eq (.cropped hp hf)
  | both hp hk hw hf =>
    unfold baseCount
    by_cases he : w≤2*p+1
    · have : p=w/2 := by omega
      subst p
      have := hf.deep
      rw [if_pos he,if_neg (by omega : ¬w≤z),←hf.massC,←DoubleCut.core_count]
    rw [if_neg he,if_pos hw,fastCount_eqW hp hk hw hf]

theorem baseDegree_eqW (h : ModelW a w z p) : baseDegree a w z p = DoubleCut.degree a w z p := by
  cases h with
  | plain ha hp hz => exact baseDegree_eq (.plain ha hp hz)
  | cropped hp hf => exact baseDegree_eq (.cropped hp hf)
  | both hp hk hw hf =>
    unfold baseDegree
    by_cases he : w≤2*p+1
    · have : p=w/2 := by omega
      subst p
      have := hf.deep
      rw [if_pos he,if_neg (by omega : ¬w≤z),←hf.fullC,←DoubleCut.core_degree]
    rw [if_neg he,if_pos hw,fastDegree_eqW hp hk hw hf]

theorem valueCount_eqW (hf : Fit a w z p (a+w-L)) (hm : ModelW a w z p) :
    valueCount a w z p L = count a w z p L := by
  have he := loss_eq hf (item 1 0 0 0)
  simp only [item,zero_mul,zero_add,one_mul,add_zero,first_eq,sum_const,smul_eq_mul,mul_one] at he
  rw [valueCount,baseCount_eqW hm,fastRows_eq hf.tall hf.narrow,DoubleCut.count,count,tiles_eq a w z p L]
  conv at he =>
    rhs
    arg 2
    change sumRows a w (a+w-L) (item 1 0 0 0)
  omega

theorem valueDegree_eqW (hf : Fit a w z p (a+w-L)) (hm : ModelW a w z p) :
    valueDegree a w z p L = degree a w z p L := by
  have he := loss_eq hf (item 0 1 0 0)
  simp only [item,zero_mul,zero_add,one_mul,add_zero,first_eq,sum_const,smul_eq_mul,mul_one] at he
  rw [valueDegree,baseDegree_eqW hm,fastRows_eq hf.tall hf.narrow,DoubleCut.degree,degree,tiles_eq a w z p L]
  conv at he =>
    rhs
    arg 2
    change sumRows a w (a+w-L) (item 0 1 0 0)
  omega

def shapeTest (a w z p l : ℕ) :=
  modelTestW a w z p && checksFit a w z p (a+w-l) 0

theorem columns (ha : 131071*a≤n) (hb : shapeTest a w z p l=true) :
    volume a w z p l 131071 n + 131071*valueDegree a w z p l =
    n*valueCount a w z p l := by
  rw [shapeTest,Bool.and_eq_true] at hb
  have hf := (fit_sound hb.2).toFit
  have hm := modelTestW_sound hb.1
  rw [valueDegree_eqW hf hm,valueCount_eqW hf hm,degree,count,volume,mul_sum,←sum_add_distrib]
  have he := sum_congr (s₁:=tiles a w z p l) (s₂:=tiles a w z p l) rfl
    (f:=fun x : Shape => n-131071*x.degree+131071*x.degree) (g:=fun _ => n)
    (fun x hx => Nat.sub_add_cancel ((Nat.mul_le_mul_left 131071 (tile.mp hx).1).trans ha))
  rw [he,sum_const,smul_eq_mul,mul_comm]

def volumeTest (B : ℕ) (a w z p y l r N i δ : ℕ) :=
  let L := a+w-y
  shapeTest a w z p L && shapeTest (a-B) (w-4) (z-1) (p-r) (L-l) &&
  decide (131071*a≤N ∧ 131071*(a-B)≤N-i ∧
    δ+(N-i)*valueCount (a-B) (w-4) (z-1) (p-r) (L-l)+131071*valueDegree a w z p L <
    N*valueCount a w z p L + 131071*valueDegree (a-B) (w-4) (z-1) (p-r) (L-l))

theorem volume_sound (h : volumeTest B a w z p Y₀ l r n i δ=true) :
    advantage B a w z p Y₀ l r n i δ := by
  simp only [volumeTest,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hf,hg⟩,ha,hb,h⟩ := h
  have h₁ := columns ha hf
  have h₂ := columns hb hg
  unfold advantage
  omega
end Aster71.Bevel.Four
end
end
