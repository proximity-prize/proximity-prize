import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import ProximityPrize.SubmissionLower.FS16FastScalar17
set_option Elab.async false

/- CroppedDifference -/
set_option linter.all false
section
set_option linter.all false
set_option Elab.async false
/-! Compare two correction terms before taking an upper bound. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace FS16Aster71.Trim
open Finset Biv Contact
variable {n k x y r R K a b w v z j d : ℕ}

def pulse (x : ℕ) := if x=0 then 0 else 1

theorem series_pulse (n k x : ℕ) :
    576*series 2 k (series 4 n (series 3 n (series 1 n pulse))) x ≤ (x+10)^4 := by
  have h₀ : pulse 0 = 0 := rfl
  have h₁ (x : ℕ) : 1 * series 1 n pulse x ≤ (x+1)^1 := by
    simpa using series_est (p:=1) (n:=0) (s:=0) (c:=1) (f:=pulse) h₀
      (fun i => by simp [pulse]; split <;> decide) (fun t => by simp) n x
  have h₂ (x : ℕ) : 6 * series 3 n (series 1 n pulse) x ≤ (x+4)^2 := by
    simpa only [Nat.add_assoc] using series_est (p:=3) (series_zero h₀ 1 n) h₁
      (fun t => by ring_nf; omega) n x
  have h₃ (x : ℕ) : 72 * series 4 n (series 3 n (series 1 n pulse)) x ≤ (x+8)^3 := by
    simpa only [Nat.add_assoc] using series_est (p:=4) (series_zero (series_zero h₀ 1 n) 3 n) h₂
      (fun t => by ring_nf; omega) n x
  simpa only [Nat.add_assoc] using series_est (p:=2)
    (series_zero (series_zero (series_zero h₀ 1 n) 3 n) 4 n) h₃
    (fun t => by ring_nf; omega) k x

def cellLoss (R x e p q z : ℕ) :=
  let u := R-(3*p+2*q+2*z)
  let h := x-(2*e+4*p+3*q+z)
  if 3*p+2*q+2*z ≤ R then h+(if 0 < u then h-2*u else 0) else 0

theorem one_cell (hr : r ≤ R) (hd : y+2*(R-r) ≤ x+d) (e p q z : ℕ) :
    cellLoss r y e p q z ≤ cellLoss R x e p q z +
      2*d*pulse (y-2*e-4*p-3*q-1*z) := by
  by_cases hh : y-2*e-4*p-3*q-1*z = 0
  · rw [hh,show pulse 0=0 from rfl]
    simp only [cellLoss,mul_zero,add_zero]
    split_ifs <;> omega
  rw [show pulse (y-2*e-4*p-3*q-1*z) = 1 by simp only [pulse,if_neg hh],mul_one]
  simp only [cellLoss]
  split_ifs <;> omega

private theorem sum_extend {f g : ℕ → ℕ} (hr : r ≤ R)
    (h : ∀ i, f i ≤ g i) : ∑ i ∈ range (r+1), f i ≤ ∑ i ∈ range (R+1), g i := by
  refine (sum_le_sum (s:=range (r+1)) (fun i _ => h i)).trans ?_
  exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (by intros; omega)

theorem compare_loss (hr : r ≤ R) (hk : k ≤ K) (hd : y+2*(R-r) ≤ x+d) :
    correction r k y ≤ correction R K x + d*(y+10)^4/288 := by
  have h : correction r k y ≤ correction R K x +
      2*d*series 2 (K+1) (series 4 (R+1) (series 3 (R+1) (series 1 (R+1) pulse))) y := by
    change (∑ e ∈ range (k+1), ∑ p ∈ range (r+1), ∑ q ∈ range (r+1),
      ∑ z ∈ range (r+1), cellLoss r y e p q z) ≤
      (∑ e ∈ range (K+1), ∑ p ∈ range (R+1), ∑ q ∈ range (R+1),
      ∑ z ∈ range (R+1), cellLoss R x e p q z) + _
    simp only [series,mul_sum,← sum_add_distrib]
    exact sum_extend hk fun e => sum_extend hr fun p =>
      sum_extend hr fun q => sum_extend hr fun z => one_cell hr hd e p q z
  apply h.trans
  apply Nat.add_le_add_left
  rw [Nat.le_div_iff_mul_le (by decide)]
  apply le_trans _ (Nat.mul_le_mul_left d (series_pulse (R+1) (K+1) y))
  exact le_of_eq (by ring)

def changeFee (R r x y : ℕ) :=
  if y = 0 then 0 else min (error y) ((y + 2*(R-r)-x)*(y+10)^4/288)

theorem change_bound (hr : r ≤ R) (hk : k ≤ K) :
    correction r k y ≤ correction R K x + changeFee R r x y := by
  unfold changeFee
  split
  · subst y
    simp [correction]
  have h := compare_loss (x:=x) (y:=y) (d:=y+2*(R-r)-x) hr hk (by omega)
  have := correction_le r k y
  omega

def testStep (a w k b u m e δ j : ℕ) : Bool :=
  let v := m-e*j
  let z := m-(e+1)*j
  pass a w k v && pass (a-b) (w-u) (k-2) z && decide (
    w-u-3*(k-2+1) ≤ w-3*(k+1) ∧
    price a w k v + (changeFee (w-3*(k+1)) (w-u-3*(k-2+1))
      (arg w v a k) (arg (w-u) z (a-b) (k-2)) : ℤ) ≤ (δ:ℤ) + price (a-b) (w-u) (k-2) z)

theorem checked_step {m e δ u : ℕ} (h : testStep a w k b u m e δ j = true) :
    cost a w k (m-e*j) ≤ δ + cost (a-b) (w-u) (k-2) (m-(e+1)*j) := by
  simp only [testStep,pass,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨ha,hb,hc,hd⟩,⟨hi,hj,hl,hn⟩⟩,hr,hp⟩ := h
  have h₁ := price_eq ha hb hc hd
  have h₂ := price_eq hi hj hl hn
  have h₃ := change_bound (x:=arg w (m-e*j) a k)
    (y:=arg (w-u) (m-(e+1)*j) (a-b) (k-2)) hr (Nat.sub_le k 2)
  unfold errorFix at h₁ h₂
  omega

def testStepAt (t a w k b u m e δ j : ℕ) : Bool :=
  let v := m-e*j
  let z := m-(e+1)*j
  pass a w k v && pass (a-b) (w-u) (k-t) z && decide (
    w-u-3*(k-t+1) ≤ w-3*(k+1) ∧
    price a w k v + (changeFee (w-3*(k+1)) (w-u-3*(k-t+1))
      (arg w v a k) (arg (w-u) z (a-b) (k-t)) : ℤ) ≤ (δ:ℤ) + price (a-b) (w-u) (k-t) z)

theorem checked_stepAt {m e δ u t : ℕ} (h : testStepAt t a w k b u m e δ j = true) :
    cost a w k (m-e*j) ≤ δ + cost (a-b) (w-u) (k-t) (m-(e+1)*j) := by
  simp only [testStepAt,pass,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨ha,hb,hc,hd⟩,⟨hi,hj,hl,hn⟩⟩,hr,hp⟩ := h
  have h₁ := price_eq ha hb hc hd
  have h₂ := price_eq hi hj hl hn
  have h₃ := change_bound (x:=arg w (m-e*j) a k)
    (y:=arg (w-u) (m-(e+1)*j) (a-b) (k-t)) hr (Nat.sub_le k t)
  unfold errorFix at h₁ h₂
  omega

end FS16Aster71.Trim
end

/- HingeFaces -/
set_option linter.all false
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 12000
namespace FS16Aster71.Hinge
open Finset Contact
open scoped Classical
variable {a w k p m d c b i s f e j C R P : ℕ}

/-- Outside the removed triangle the additional cap follows from the weight. -/
theorem redundant (hs : s+b≤2*f+1) (h : Tickets.Fits i b c s e j) :
    Tickets.Fits i b c s (min e f) j ∧ j ≤ i+f+min e f ∧
    j ≤ s+f+min e f ∧ 2*j ≤ 2*s+b+f+min e f := by
  rcases h with ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩
  have hx : j≤3*f+1 := by omega
  have hy : 2*j≤2*s+b+2*f := by omega
  have hz : 2*j≤2*s+b+f+e := by
    by_cases h : b+e≤f
    · omega
    omega
  refine ⟨⟨h₁,?_,h₃,?_,h₅,?_,h₇,?_⟩,?_,?_,?_⟩ <;> omega

theorem saturation (hs : s+b≤2*f+1) (i c e : ℕ) :
    Tickets.pairedGain i b c s e f = Tickets.gain i b c s e := by
  obtain ⟨⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩,h₉,h₁₀,h₁₁⟩ :=
    redundant hs (Tickets.gain_fits i b c s e)
  apply le_antisymm
  · refine le_trans (min_le_left _ _) ?_
    unfold Tickets.gain Tickets.limit
    gcongr <;> exact min_le_left _ _
  · simp only [Tickets.pairedGain,le_min_iff]
    refine ⟨?_,⟨h₉,h₁₀⟩,Nat.le_div_iff_mul_le (by decide : 0<2) |>.mpr (by omega)⟩
    generalize Tickets.gain i b c s e = y at *
    simp only [Tickets.gain,Tickets.limit,le_min_iff]
    exact ⟨⟨h₁,h₂⟩,⟨⟨h₃,h₄⟩,⟨h₅,h₆⟩⟩,
      (Nat.le_div_iff_mul_le (by decide : 0<4)).mpr (by omega),
      (Nat.le_div_iff_mul_le (by decide : 0<3)).mpr (by omega)⟩

def face (a w k p m d : ℕ) :=
  ∑ c ∈ range ((w-3*d)/2+1), if c+d≤p then
    ∑ b ∈ range (w-3*d-2*c+1), ∑ i ∈ range (a+1-(b+c+d)),
      Tickets.Joint.fee w k p m i b c d else 0

def bill (a w k p m : ℕ) := ∑ d ∈ range (k+1),face a w k p m d

theorem unrestricted (hd : 3*d≤w) (h : w<2*(p+1)+d) (a k m : ℕ) :
    face a w k p m d = Trim.layerCost a w k m d := by
  let g := fun b c => ∑ i ∈ range (a+1-(b+c+d)), Tickets.fee w k m i b c d
  unfold face Trim.layerCost
  rw [Trim.lines_eq (w-3*d) g]
  refine sum_congr rfl fun c hc => ?_
  rw [mem_range] at hc
  rw [if_pos (show c+d≤p by omega)]
  refine sum_congr rfl fun b hb => sum_congr rfl fun i _ => ?_
  rw [mem_range] at hb
  change Tickets.Joint.fee _ _ _ _ _ _ _ _ = Tickets.fee _ _ _ _ _ _ _
  unfold Tickets.Joint.fee Tickets.Joint.saved Tickets.fee Tickets.saved
  rw [saturation (by omega : w-(b+2*c+3*d)+b ≤ 2*(p-(c+d))+1)]

theorem last_bill (hk : 3*k≤w) (a m : ℕ) :
    bill a w k (w/2) m = cost a w k m := by
  rw [bill,Trim.sum_layers (by omega : k≤w/3)]
  refine sum_congr rfl fun d hd => ?_
  rw [mem_range] at hd
  exact unrestricted (by omega) (by omega) _ _ _

theorem face_eq (hw : w=2*C+R+3*d) (ha : w≤a) (k m : ℕ) :
    face a w k (C+d) m d = total a m C R (k-d) d := by
  rw [face,←sum_filter]
  have hf : (range ((w-3*d)/2+1)).filter (fun c => c+d≤C+d) = range (C+1) := by
    ext c
    rw [mem_filter,mem_range,mem_range];omega
  rw [hf,total]
  refine sum_nbij' (fun c => C-c) (fun f => C-f) ?_ ?_ ?_ ?_ ?_
  · intro c _;rw [mem_range];omega
  · intro f _;rw [mem_range];omega
  · intro c hc;rw [mem_range] at hc;omega
  · intro f hf';rw [mem_range] at hf';omega
  · intro c hc
    rw [mem_range] at hc
    rw [slice,show w-3*d-2*c=R+2*(C-c) by omega, show C-(C-c)=c by omega]
    refine sum_congr rfl fun b hb => ?_
    rw [mem_range] at hb
    rw [show a+1-(b+c+d)=a-b-c-d+1 by omega]
    refine sum_congr rfl fun i _ => ?_
    rw [active_eq,show C-(C-c)=c by omega]
    unfold Tickets.Joint.fee Tickets.Joint.saved
    rw [show w-(b+2*c+3*d)=R+2*(C-c)-b by omega,
      show C+d-(c+d)=C-c by omega,Nat.sub_add_eq]

end FS16Aster71.Hinge
end

/- HingeStack -/
set_option linter.all false
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false

section HingeStack
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
namespace FS16Aster71.Hinge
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

end FS16Aster71.Hinge
end HingeStack

section HingeFast
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace FS16Aster71.Hinge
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

def rows (w p : ℕ) := (rowTotal w p / 24).toNat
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
  rw [rows,rowTotal_eq hp,←h]
  omega
end FS16Aster71.Hinge
end HingeFast

section HingeShift
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace FS16Aster71.Hinge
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

end FS16Aster71.Hinge
end HingeShift

section HingePay
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace FS16Aster71.Hinge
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
  decide (2*w≤a ∧ 3*w≤2*m ∧ m≤a ∧ (3*(k+1)≤w ∧ k+2≤p ∧ 2*w≤5*p+4) ∧ 2*p≤w ∧ w≤2*p+k)

theorem allowed_scope (h : allowed a w k p m=true) : Scope a w k p m := by
  simp only [allowed,decide_eq_true_eq] at h
  obtain ⟨ha,hm,hu,hk,hp,hr⟩ := h
  exact ⟨ha,hm,hu,hk,hp,hr⟩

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
  allowed a w k p m && allowed (a-b) (w-6) (k-2) (p-r) (m-j) &&
    decide (b≤a ∧ j≤m ∧ 2≤k ∧ 3≤p ∧ 2*(p+1)≤w ∧ (r=2 ∨ r=3) ∧
      value a w k p m + 12*(penalty a w k m b j + budgetTail a w p m b r j : ℕ) ≤
      12*(δ:ℤ) + value (a-b) (w-6) (k-2) (p-r) (m-j))

theorem approved_le (h : approved a w k p b r m δ j = true) :
    bill a w k p m ≤ δ + bill (a-b) (w-6) (k-2) (p-r) (m-j) := by
  simp only [approved,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨h₁,h₂⟩,hb,hj,hk,hp,hw,hr,hg⟩ := h
  have x := bill_value (allowed_scope h₁)
  have y := bill_value (allowed_scope h₂)
  have u := both hp hw hb hj hr
  have v := error_shift b j (by omega : 6≤w) hk a m
  omega

def test (a w k p b r m e δ j : ℕ) := approved a w k p b r (m-e*j) δ j

theorem checked {e : ℕ} (h : test a w k p b r m e δ j = true) :
    bill a w k p (m-e*j) ≤ δ + bill (a-b) (w-6) (k-2) (p-r) (m-(e+1)*j) := by
  rw [Nat.add_mul,one_mul,Nat.sub_add_eq]
  exact approved_le h
end FS16Aster71.Hinge
end HingePay
end

/- HingeCrest -/
set_option linter.all false
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false

section HingeCrest
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace FS16Aster71.Hinge
open Finset
variable {a w p m k P R C d t n : ℕ}

def units (a m P b : ℕ) :=
  ∑ i ∈ range (a-b-P+1), (m-(i+b+P))

def ridge (a m P R : ℕ) :=
  ∑ b ∈ range (R+1),units a m P b

theorem ridge_eq (a m P R : ℕ) :
    ridge a m P R = ∑ t ∈ range (R+1),units a m P (R-t) := by
  unfold ridge
  refine sum_nbij' (fun b => R-b) (fun t => R-t) ?_ ?_ ?_ ?_ ?_
  · intro b _;rw [mem_range];omega
  · intro t _;rw [mem_range];omega
  · intro b hb;rw [mem_range] at hb;omega
  · intro t ht;rw [mem_range] at ht;omega
  · intro b hb;rw [mem_range] at hb;rw [show R-(R-b)=b by omega]

theorem high_head (hp : R≤P) (ha : P+2*R≤a) (hm : a+2*R≤m) (ht : t≤R) :
    head a m P R t = units a m P (R-t) +
      (a-(R-t)-P+1)*(P+R-2*t) + triangle t := by
  have hz : 2*t≤P+R := by omega
  have h₁ := sum_triangle t (a-(R-t)-P+1)
  rw [show t-(a-(R-t)-P+1)=0 by omega, show triangle 0=0 by simp [triangle],Nat.add_zero] at h₁
  rw [←h₁]
  have h₂ : (a-(R-t)-P+1)*(P+R-2*t) =
      ∑ _i ∈ range (a-(R-t)-P+1),(P+R-2*t) := by simp
  rw [h₂,head,units,←sum_add_distrib,←sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi;omega

def spread (a P R d t : ℤ) :=
  2*(a+1-P-R+t)*(P+R-2*t)+t*(t+1)-2*(P-d+R-t)*(a+1-P-t)

theorem high_row (hc : R≤C) (ha : 2*(2*C+R+3*d)≤a)
    (hm : a+2*(2*C+R+3*d)≤m) (ht : t≤R) :
    2*((head a m (C+d) R t:ℤ) - units a m (C+d) (R-t) -
      (∑ i ∈ range (C+R-t), payout a m (C+d) R (i+1) t : ℕ)) =
      spread a (C+d:ℕ) R d t := by
  have hb : (∑ i ∈ range (C+R-t), payout a m (C+d) R (i+1) t) =
      (C+R-t)*(a+1-(C+d)-t) := by
    have h := sum_congr (s₁:=range (C+R-t)) (s₂:=range (C+R-t)) rfl
      (f:=fun i => payout a m (C+d) R (i+1) t)
      (g:=fun _ => a+1-(C+d)-t) (by
        intro i hi;rw [mem_range] at hi;unfold payout;omega)
    rw [h,sum_const,card_range,smul_eq_mul]
  have hu : 2*(triangle t:ℤ) = (t:ℤ)*(t+1) := by exact_mod_cast triangle_twice t
  rw [hb,high_head (by omega) (by omega) (by omega) ht,spread]
  push_cast [Nat.cast_sub (show R≥t by omega),Nat.cast_sub (show t≤C+R by omega),
    Nat.cast_sub (show C+d≤a+1 by omega),Nat.cast_sub (show R-t≤a by omega),
    Nat.cast_sub (show C+d≤a-(R-t) by omega),Nat.cast_sub (show 2*t≤C+d+R by omega),
    Nat.cast_sub (show t≤a+1-(C+d) by omega)]
  linear_combination hu

def piece (a P R d n : ℤ) :=
  n*(-6*P*R-6*P*d+9*P*n-9*P-6*R^2+12*R*n-12*R+6*a*d-3*a*n+3*a-3*d*n+9*d-5*n^2+6*n-1)

def strip (a P R d : ℤ) :=
  (R+1)*(3*P*R-6*P*d+R^2-3*R*a-3*R*d-4*R+6*a*d+6*d)

theorem spread_sum (a P R d n : ℕ) :
    3*(∑ t ∈ range n, spread a P R d t) = piece a P R d n := by
  induction n with
  | zero => simp [piece]
  | succ n ih =>
    rw [sum_range_succ,mul_add,ih,Nat.cast_succ]
    unfold spread piece;ring

theorem high_change (hc : 2≤C) (hr : R≤k) (he : k≤C)
    (ha : 2*(2*C+R+3*d)≤a) (hm : a+2*(2*C+R+3*d)≤m) :
    6*((total a m C R k d:ℤ)-total a m (C-1) (R+2) k d - ridge a m (C+d) R) =
      strip a (C+d:ℕ) R d := by
  have h := total_step hc hr he ha (by omega : 3*(2*C+R+3*d)≤2*m)
  rw [before_formula hr he,origin_total] at h
  have hs := spread_sum a (C+d) R d (R+1)
  have hs' : piece a (C+d:ℕ) R d (R+1:ℕ)=strip a (C+d:ℕ) R d := by
    rw [Nat.cast_add (m:=R),Nat.cast_one];unfold piece strip;ring
  rw [hs'] at hs
  have ht : 2*((∑ t ∈ range (R+1),head a m (C+d) R t : ℕ) -
      (ridge a m (C+d) R:ℤ) - (countAt a m C R d:ℤ)) =
      ∑ t ∈ range (R+1),spread a (C+d:ℕ) R d t := by
    rw [ridge_eq,countAt]
    simp only [Nat.cast_sum,←sum_sub_distrib,mul_sum]
    refine sum_congr rfl fun t th => ?_
    rw [mem_range] at th
    simpa only [Nat.cast_sum] using high_row (hr.trans he) ha hm (t:=t) (by omega)
  unfold countAt at ht
  omega
end FS16Aster71.Hinge
end HingeCrest

section HingePool
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace FS16Aster71.Hinge
open Finset Contact Koala73.Geometry Koala73.Geometry.FS16Halyard71 Koala73.Loom Koala73.Pivot7101
open scoped Classical
variable {a w k p m d c b i R P : ℕ} {x : Shape}

noncomputable def pool (a w k p : ℕ) := (Contact.entries a w k).filter fun x => x 2+x 3≤p

theorem inside : x ∈ pool a w k p ↔ x.degree≤a ∧ ord x≤w ∧ x 3≤k ∧ x 2+x 3≤p := by
  rw [pool,mem_filter,entry];tauto

theorem pool_full (a w k : ℕ) : pool a w k (w/2) = Contact.entries a w k := by
  ext x; rw [inside,entry,ord_eq];omega

noncomputable def charge (w k p m : ℕ) (x : Shape) :=
  Tickets.Joint.fee w k p m (x 0) (x 1) (x 2) (x 3)

theorem bill_eq (hk : 3*k≤w) (a p m : ℕ) :
    bill a w k p m = ∑ x ∈ pool a w k p, charge w k p m x := by
  let g := fun b c d => if c+d≤p then
    ∑ i ∈ range (a+1-(b+c+d)),Tickets.Joint.fee w k p m i b c d else 0
  have h : Contact.rows w k g = ∑ x ∈ pool a w k p, charge w k p m x := by
    rw [pool,sum_filter]
    refine Contact.rows_eq fun b c d _ _ => ?_
    have he : ∀ i, vec i b c d 2+vec i b c d 3=c+d := fun _ => rfl
    simp only [g,he]
    by_cases ht : c+d≤p
    · simp only [ht,ite_true]; rfl
    · simp only [ht,ite_false,sum_const_zero]
  rw [←h]
  simp only [Contact.rows,loop_eq,←sum_filter]
  have hf : (range (w/3+1)).filter (fun d => d≤k)=range (k+1) := by
    ext d;rw [mem_filter,mem_range,mem_range];omega
  rw [hf,bill]
  refine sum_congr rfl fun d _ => sum_congr rfl fun c _ => ?_
  simp only [g]
  split <;> simp_all only [ite_true,ite_false,sum_const_zero]

noncomputable def band (a P R : ℕ) (f : Shape → ℕ) :=
  ∑ d ∈ range (R+1), ∑ b ∈ range (R-d+1), ∑ i ∈ range (a-b-P+1),
    f (vec i b (P-d) d)

theorem pool_step (hw : w=2*P+R) (ha : w≤a) (hr : R≤k) (hk : 3*k≤w ∧ k<P) (f : Shape → ℕ) :
    (∑ x ∈ pool a w k P,f x) =
      (∑ x ∈ pool a w k (P-1), f x) + band a P R f := by
  let s := (Contact.entries a w k).filter fun x => x 2+x 3=P
  have hs : pool a w k P=pool a w k (P-1) ∪ s := by
    ext x
    by_cases hx : x ∈ Contact.entries a w k <;> simp only [s,mem_filter,mem_union,pool,hx,true_and,false_and,or_self] <;> omega
  have hd : Disjoint (pool a w k (P-1)) s := by
    rw [disjoint_left]
    intro x hx hy
    have hx' := (inside.mp hx).2.2.2
    have hy' := (mem_filter.mp hy).2
    omega
  rw [hs,sum_union hd]
  congr 1
  let g := fun b c d => if c+d=P then ∑ i ∈ range (a+1-(b+c+d)), f (vec i b c d) else 0
  have h : Contact.rows w k g = ∑ x ∈ s,f x := by
    rw [show s=(Contact.entries a w k).filter (fun x => x 2+x 3=P) from rfl,sum_filter]
    refine Contact.rows_eq fun b c d _ _ => ?_
    have he : ∀ i, vec i b c d 2+vec i b c d 3=c+d := fun _ => rfl
    simp only [g,he]
    split <;> simp_all only [ite_true,ite_false,sum_const_zero]
  rw [←h]
  simp only [Contact.rows,loop_eq,←sum_filter]
  have hf : (range (w/3+1)).filter (fun d => d≤k)=range (k+1) := by
    ext d;rw [mem_filter,mem_range,mem_range];omega
  rw [hf,band]
  let F := fun d => ∑ c ∈ range ((w-3*d)/2+1),∑ b ∈ range (w-3*d-2*c+1),g b c d
  have hh : (∑ d ∈ range (R+1),F d) = ∑ d ∈ range (k+1),F d := by
    refine sum_subset (range_mono (by omega)) ?_
    intro d hd' he
    rw [mem_range] at hd'
    simp only [mem_range] at he
    refine sum_eq_zero fun c hc => sum_eq_zero fun b _ => ?_
    rw [mem_range] at hc
    exact if_neg (by omega : ¬ c+d=P)
  rw [←hh]
  refine sum_congr rfl fun d hd' => ?_
  rw [mem_range] at hd'
  unfold F
  rw [sum_eq_single_of_mem (P-d) (mem_range.mpr (by omega)) (by
    intro c _ hc
    exact sum_eq_zero fun b _ => if_neg (by omega : ¬ c+d=P))]
  rw [show w-3*d-2*(P-d)=R-d by omega]
  refine sum_congr rfl fun b hb => ?_
  rw [mem_range] at hb
  simp only [g,if_pos (by omega : P-d+d=P),show a+1-(b+(P-d)+d)=a-b-P+1 by omega]

noncomputable def space (a w k p e n : ℕ) := ∑ x ∈ pool a w k p, (n-e*x.degree)

theorem space_step (hw : w=2*P+R) (ha : w≤a) (hr : R≤k) (hk : 3*k≤w ∧ k<P) (m : ℕ) :
    space a w k P 1 m = space a w k (P-1) 1 m +
      ∑ d ∈ range (R+1),ridge a m P (R-d) := by
  rw [space,space,pool_step hw ha hr hk,band]
  refine congrArg (_+·) (sum_congr rfl fun d hd =>
    sum_congr rfl fun b _ => sum_congr rfl fun i _ => ?_)
  rw [mem_range] at hd
  rw [one_mul,deg_eq]
  change m-(i+b+(P-d)+d) = m-(i+b+P)
  omega
end FS16Aster71.Hinge
end HingePool

section HingeBalance
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace FS16Aster71.Hinge
open Finset Contact
variable {a w p m k P R C d t n : ℕ}

def primitive (a P R n : ℤ) :=
  n*(-n+R+1)*(-n+R+2)*(3*P-3*a-n+R-3)

theorem strip_sum (hn : n≤R+1) (a P : ℕ) :
    ∑ d ∈ range n, strip a P (R-d:ℕ) d = primitive a P R n := by
  induction n with
  | zero => simp [primitive]
  | succ n ih =>
    rw [sum_range_succ,ih (by omega),Nat.cast_sub (by omega : n≤R),Nat.cast_succ]
    unfold primitive strip;ring

theorem strip_zero (R a P : ℕ) :
    ∑ d ∈ range (R+1), strip a P (R-d:ℕ) d = 0 := by
  rw [strip_sum le_rfl,Nat.cast_add,Nat.cast_one]
  unfold primitive;ring

theorem high_d (hw : w=2*P+R) (ha : 2*w≤a) (hm : a+2*w≤m) (hr : R≤k) (hk : (3*k≤w ∧ k+2≤P ∧ 2*R≤P ∧ R+2≤P))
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

theorem high_p (hw : w=2*P+R) (ha : 2*w≤a) (hm : a+2*w≤m) (hr : R≤k) (hk : (3*k≤w ∧ k+2≤P ∧ 2*R≤P ∧ R+2≤P)) :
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
    exact sum_congr rfl fun d hd => high_d hw ha hm hr hk (Nat.le_of_lt_succ (mem_range.mp hd))
  omega

theorem balanced (ha : 2*w≤a) (hm : a+2*w≤m) (hk : (3*k≤w ∧ k+2≤p ∧ 2*w≤5*p+4))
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
      have h₁ := high_p (k:=k) hw ha hm (by omega) (by exact ⟨by omega,by omega,by omega,by omega⟩)
      have h₂ := space_step (a:=a) (k:=k) hw (by omega) (by omega) (by omega) m
      rw [h₁,h₂,Nat.add_le_add_iff_right,Nat.add_sub_cancel]
      exact ih (by omega)
  apply (aux (w/2) (by omega) (by omega)).mp
  rw [last_bill (by omega),space,pool_full]
  exact h

end FS16Aster71.Hinge
end HingeBalance
end

/- Arc022 -/
set_option linter.all false
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.


set_option linter.all false
set_option Elab.async false
section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/- AsterDilation71 -/
section
/-! Diagonal dilations reveal the exact powers of the local variable carried by each jet monomial. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

def dilation (α : k) (r : ℕ) : Form k →ₐ[Polynomial k] Form k :=
  aeval fun i : Coord => lineX α^(i.val+r)*xx i

theorem dilated (α : k) (r : ℕ) (i : Coord) :
    dilation α r (xx i) = lineX α^(i.val+r)*xx i := aeval_X _ _

theorem dilation_stable (α : k) (r : ℕ) : Stable (dilation α r) := by
  intro i
  rw [dilated,lineX,←map_pow]
  exact coeff_box _ (var_box i)

theorem ord_sum (x : Shape) (r : ℕ) :
    ∑ i : Coord,(i.val+r)*x i = ord x + r*x.degree := by
  rw [ord_eq,deg_eq]
  simp [Fin.sum_univ_succ]
  ring

theorem dilation_mono (α : k) (r : ℕ) (x : Shape) (P : Polynomial k) :
    dilation α r (monomial x P) = monomial x (localX α^(ord x+r*x.degree)*P) := by
  rw [←C_mul_monomial,monomial_eq,Finsupp.prod_fintype _ _ (by simp),map_mul,
    algHom_C,algebraMap_eq,map_prod]
  simp_rw [map_pow (dilation α r),dilated,mul_pow,←pow_mul]
  rw [prod_mul_distrib,Finset.prod_pow_eq_pow_sum,ord_sum,lineX,map_pow]
  ring

theorem dilation_coeff (α : k) (r : ℕ) (F : Form k) (x : Shape) :
    (dilation α r F).coeff x = localX α^(ord x+r*x.degree)*F.coeff x := by
  conv => lhs;rw [F.as_sum,map_sum,MvPolynomial.coeff_sum]
  simp_rw [dilation_mono,MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split
  · rfl
  next h => rw [notMem_support_iff.mp h,mul_zero]

end FS16Aster71.Contact
end
end

/- AsterRowChange71 -/
section
/-! Successive differences convert ordinary jet coordinates to a triangular basis over the coefficient ring. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {A B : Polynomial k}

def delta (β : k) : Form k →ₐ[Polynomial k] Form k :=
  aeval ![xx 0+cc (Polynomial.C β),xx 0-xx 1,cc 2*(xx 2-xx 1),cc 6*(xx 2-xx 3)]

def recover (β : k) (A B : Polynomial k) : Form k →ₐ[Polynomial k] Form k :=
  let T := xx 0-cc (Polynomial.C β)
  aeval ![T,T-xx 1,T-xx 1+cc A*xx 2,T-xx 1+cc A*xx 2-cc B*xx 3]

theorem var_down (i : Coord) (h : i.val ≤ w) : (xx i : Form k) ∈ box k 1 w w :=
  box_mono le_rfl h h (var_box i)

theorem delta_stable (β : k) : Stable (delta β) := by
  intro i
  rw [delta,aeval_X]
  fin_cases i
  · exact Submodule.add_mem _ (var_box 0) (const_box _)
  · exact Submodule.sub_mem _ (var_down 0 (by decide)) (var_box 1)
  · exact coeff_box 2 (Submodule.sub_mem _ (var_box 2) (var_down 1 (by decide)))
  exact coeff_box 6 (Submodule.sub_mem _ (var_down 2 (by decide)) (var_box 3))

theorem recover_stable (β : k) (A B : Polynomial k) : Stable (recover β A B) := by
  have ht (w : ℕ) : xx 0-cc (Polynomial.C β) ∈ box k 1 w w :=
    Submodule.sub_mem _ (var_down 0 (Nat.zero_le _)) (const_box _)
  have h₁ (w : ℕ) (h : 1 ≤ w) : xx 0-cc (Polynomial.C β)-xx 1 ∈ box k 1 w w :=
    Submodule.sub_mem _ (ht w) (var_down 1 h)
  have h₂ (w : ℕ) (h : 2 ≤ w) :
      xx 0-cc (Polynomial.C β)-xx 1+cc A*xx 2 ∈ box k 1 w w :=
    Submodule.add_mem _ (h₁ w (by omega)) (coeff_box _ (var_down 2 h))
  intro i
  unfold recover
  rw [aeval_X]
  fin_cases i
  · exact ht 0
  · exact h₁ 1 le_rfl
  · exact h₂ 2 le_rfl
  exact Submodule.sub_mem _ (h₂ 3 (by decide)) (coeff_box _ (var_box 3))

end FS16Aster71.Contact
end
end

/- AsterPerturb71 -/
section
/-! The diagonal perturbation is obtained by shifting the locator jets. Clearing the factorials gives integral identities. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {M N : Type} [CommRing M] [CommRing N] {T B C₀ : M} {v₁ v₂ : Coord → M}

def defect (T B : M) (v : Coord → M) : M :=
  6*(v 0-B-T*v 1)+3*T^2*v 2-T^3*v 3

def moves (T B : M) (v : Coord → M) := T^4 ∣ defect T B v

def tick (v : Coord → M) : Coord → M := ![0,v 0,2*v 1,3*v 2]

theorem moves.add (h₁ : moves T B v₁) (h₂ : moves T C₀ v₂) :
    moves T (B+C₀) (v₁+v₂) := by
  have he : defect T (B+C₀) (v₁+v₂) = defect T B v₁ + defect T C₀ v₂ := by
    simp only [defect,Pi.add_apply]
    ring
  rw [moves,he]
  exact dvd_add h₁ h₂

theorem moves.scale (h₁ : moves T B v₁) (a : M) :
    moves T (a*B) (fun i => a*v₁ i) := by
  have he : defect T (a*B) (fun i => a*v₁ i) = a*defect T B v₁ := by
    unfold defect;ring
  rw [moves,he]
  exact dvd_mul_of_dvd_right h₁ a

theorem moves.map (h₁ : moves T B v₁) (φ : M →+* N) :
    moves (φ T) (φ B) (fun i => φ (v₁ i)) := by
  simpa only [moves,defect,map_mul,map_pow,map_sub,map_add,map_ofNat] using
    (map_dvd φ (show T^4 ∣ defect T B v₁ from h₁))

theorem moves.shift (h : moves T 0 v₁) : moves T 0 (tick v₁) := by
  have he : defect T 0 (tick v₁) = -T*defect T 0 v₁-T^4*v₁ 3 := by
    simp only [defect,tick,Matrix.cons_val]
    ring
  rw [moves,he]
  exact dvd_sub (dvd_mul_of_dvd_right h _) (dvd_mul_right ..)

def state (P : Polynomial k) : Coord → Polynomial k :=
  ![P,Polynomial.derivative P,Polynomial.derivative (Polynomial.derivative P),
      Polynomial.derivative (Polynomial.derivative (Polynomial.derivative P))]

theorem state_add (P Q : Polynomial k) : state (P+Q) = state P + state Q := by
  ext i : 1
  fin_cases i <;> simp [state]

theorem state_mul (P : Polynomial k) : state (P*Polynomial.X) =
    (fun i => Polynomial.X*state P i) + tick (state P) := by
  ext i : 1
  fin_cases i <;> simp [state,tick,Polynomial.derivative_mul] <;> ring

theorem state_moves (α : k) (P : Polynomial k) :
    moves (localX α) (Polynomial.C (P.eval α)) (state P) := by
  induction P using Polynomial.induction_on with
  | C x => simp [moves,defect,state]
  | add P Q hp hq =>
    rw [Polynomial.eval_add,state_add,map_add]
    exact hp.add hq
  | monomial n x hp =>
    generalize he : Polynomial.C x*Polynomial.X^n = P at hp
    rw [pow_succ,←mul_assoc,he,Polynomial.eval_mul,Polynomial.eval_X,state_mul]
    have h : defect (localX α) (Polynomial.C (P.eval α * α)) ((fun i => Polynomial.X*state P i) + tick (state P)) =
        Polynomial.C α*defect (localX α) (Polynomial.C (P.eval α)) (state P) - localX α^4*state P 3 := by
      simp only [defect,tick,Matrix.cons_val,Pi.add_apply,localX,map_mul]
      ring
    rw [moves,h]
    exact dvd_sub (dvd_mul_of_dvd_right hp _) (dvd_mul_right ..)

end FS16Aster71.Contact
end
end

/- AsterFollow71 -/
section
/-! Every trajectory satisfying the fourth-order identity factors through the local substitution. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {M : Type} [CommRing M] {T B : M} {v₁ : Coord → M}

theorem moves.output (h : moves T B v₁) (hu : IsUnit (6:M)) :
    ∃ y : Coord → M,v₁ 0 = B+(T*y 0 + T^2*y 1 + T^3*y 2 + T^4*y 3) ∧
      v₁ 1=y 0 ∧ v₁ 2= -2*y 1 ∧ v₁ 3 = 6*y 2 := by
  obtain ⟨q,hq⟩ := h
  obtain ⟨u,he⟩ := isUnit_iff_exists_inv.mp hu
  unfold defect at hq
  refine ⟨![v₁ 1,-3*u*v₁ 2,u*v₁ 3,u*q],?_,rfl,?_,?_⟩
  · simp only [Matrix.cons_val]
    linear_combination u*hq - (v₁ 0-B-T*v₁ 1)*he
  · simp only [Matrix.cons_val]
    linear_combination -(v₁ 2)*he
  simp only [Matrix.cons_val]
  linear_combination -(v₁ 3)*he

theorem six_unit [CharP k 2130706433] (φ : Polynomial k →+* M) : IsUnit (6:M) := by
  have hh : (6:k) ≠ 0 := by
    simpa using (CharP.cast_eq_zero_iff k 2130706433 6).not.mpr (by decide)
  simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr hh).map (φ.comp Polynomial.C)

theorem moves.follow [CharP k 2130706433] (φ : Polynomial k →+* M)
    (h : moves (φ (localX α)) (φ (Polynomial.C β)) v₁) :
    ∃ y : Coord → M,∀ F : Form k,eval₂Hom φ v₁ F = eval₂Hom φ y (tube α β F) := by
  obtain ⟨y,h₁,h₂,h₃,h₄⟩ := h.output (six_unit φ)
  refine ⟨y,fun F => ?_⟩
  induction F using MvPolynomial.induction_on with
  | C p => rw [tube_C,eval₂Hom_C,eval₂Hom_C]
  | add P Q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | mul_X P i ih =>
    rw [map_mul,map_mul,map_mul,ih,tube_X,eval₂Hom_X']
    congr 1
    fin_cases i <;> simp [lead,lineX,eval₂Hom_C,eval₂Hom_X',h₁,h₂,h₃,h₄]

theorem moves.passes [CharP k 2130706433] (φ : Polynomial k →+* M)
    (h : moves (φ (localX α)) (φ (Polynomial.C β)) v₁)
    (he : lineX α^m ∣ tube α β F) :
    φ (localX α)^m ∣ eval₂Hom φ v₁ F := by
  obtain ⟨y,hy⟩ := h.follow φ
  rw [hy]
  simpa only [lineX,map_pow,eval₂Hom_C] using map_dvd (eval₂Hom φ y) he

end FS16Aster71.Contact
end
end

/- AsterRowInverse71 -/
section
/-! The change of basis is invertible whenever 6 is invertible. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

structure Scales (k : Type) [Field k] where
  A : Polynomial k
  B : Polynomial k
  left : 2*A=1
  right : 6*B=1

theorem scales_exist (k : Type) [Field k] [CharP k 2130706433] : Nonempty (Scales k) := by
  obtain ⟨B,hB⟩ := (six_unit (RingHom.id (Polynomial k))).exists_right_inv
  refine ⟨⟨3*B,B,?_,hB⟩⟩
  linear_combination hB

variable (s₀ : Scales k)

theorem Scales.two : 2*cc s₀.A=1 := by
  simpa only [map_mul,map_one,map_ofNat] using congrArg cc s₀.left
theorem Scales.six : 6*cc s₀.B=1 := by
  simpa only [map_mul,map_one,map_ofNat] using congrArg cc s₀.right

theorem delta_recover (β : k) (F : Form k) :
    delta β (recover β s₀.A s₀.B F) = F := by
  have he : (delta β).comp (recover β s₀.A s₀.B) = AlgHom.id _ _ := by
    ext i : 1
    fin_cases i <;> simp [delta,recover,map_ofNat]
    all_goals first | ring1 | linear_combination (xx 2-xx 1)*s₀.two | linear_combination (xx 2-xx 1)*s₀.two-(xx 2-xx 3)*s₀.six
  exact DFunLike.congr_fun he F

theorem recover_delta (β : k) (F : Form k) :
    recover β s₀.A s₀.B (delta β F) = F := by
  have he : (recover β s₀.A s₀.B).comp (delta β) = AlgHom.id _ _ := by
    ext i : 1
    fin_cases i <;> simp [delta,recover,map_ofNat]
    all_goals first | linear_combination xx 2*s₀.two | linear_combination xx 3*s₀.six
  exact DFunLike.congr_fun he F

end FS16Aster71.Contact
end
end

/- AsterShear71 -/
section
/-! Output shearing turns contact of a scaled input into coefficientwise divisibility. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

def shear (α : k) : Form k →ₐ[Polynomial k] Form k :=
  aeval ![xx 0-lineX α*xx 1,xx 1-lineX α*xx 2,xx 2-lineX α*xx 3,xx 3]

theorem carries (f : Form k →ₐ[Polynomial k] Form k) (h : lineX α^m ∣ F) :
    lineX α^m ∣ f F := by
  obtain ⟨G,rfl⟩ := h
  refine ⟨f G,?_⟩
  rw [map_mul,map_pow,lineX,algHom_C,algebraMap_eq]

theorem shear_dilation (α β : k) (F : Form k) :
    shear α (tube α β (dilation α 0 F)) = dilation α 1 (delta β F) := by
  have he : (shear α).comp ((tube α β).comp (dilation α 0)) =
      (dilation α 1).comp (delta β) := by
    ext i : 1
    fin_cases i <;> simp [shear,dilation,tube,delta,lead,lineX,map_ofNat] <;> ring
  exact DFunLike.congr_fun he F

theorem scaled_dvd (h : lineX α^m ∣ tube α β (dilation α 0 F)) :
    lineX α^m ∣ dilation α 1 (delta β F) := by
  rw [←shear_dilation]
  exact carries _ h

theorem line_coeff : lineX α^m ∣ F ↔ ∀ x,localX α^m ∣ F.coeff x := by
  rw [lineX,←map_pow,C_dvd_iff_dvd_coeff]

theorem scaled_coeff (h : lineX α^m ∣ dilation α 1 F) (x : Shape) :
    localX α^(m-x.degree-ord x) ∣ F.coeff x := by
  have hh := line_coeff.mp h x
  rw [dilation_coeff,one_mul] at hh
  by_cases h₁ : m ≤ ord x+x.degree
  · rw [show m-x.degree-ord x=0 by omega,pow_zero]
    exact one_dvd _
  have he : m=(ord x+x.degree)+(m-x.degree-ord x) := by omega
  rw [he,pow_add] at hh
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero α))).mp hh

end FS16Aster71.Contact
end
end

/- AsterScaleClear71 -/
section
/-! Clear the negative index powers in a general input. The resulting scaled input remains inside both caps. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

theorem clear_index (α : k) (hF : F ∈ box k a w w) :
    ∃ G ∈ box k a w w,dilation α 0 G = lineX α^w*F := by
  let g (x : Shape) := localX α^(w-ord x)*F.coeff x
  let G := ∑ x ∈ F.support,monomial x (g x)
  have he (x : Shape) : G.coeff x = g x := by
    simp only [G,MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    split
    · rfl
    next h => dsimp only [g];rw [notMem_support_iff.mp h,mul_zero]
  have hz (x : Shape) (hx : x ∉ F.support) : G.coeff x = 0 := by
    rw [he];dsimp only [g];rw [notMem_support_iff.mp hx,mul_zero]
  refine ⟨G,mem_box.mpr (fun x hx => mem_box.mp hF x (by
    by_contra hh;exact mem_support_iff.mp hx (hz _ hh))),?_⟩
  ext x : 1
  rw [dilation_coeff,zero_mul,add_zero,lineX,←map_pow,MvPolynomial.coeff_C_mul]
  by_cases hx : x ∈ F.support
  · have hi := (entry.mp (mem_box.mp hF x hx)).2.1
    rw [he];dsimp only [g];rw [←mul_assoc,←pow_add,Nat.add_sub_of_le hi]
  rw [hz _ hx,notMem_support_iff.mp hx,mul_zero,mul_zero]

theorem drop_scaled (hF : F ∈ box k a w w) (h : lineX α^(m+w) ∣ dilation α 1 F) :
    lineX α^(m-a) ∣ F := by
  rw [line_coeff]
  intro x
  by_cases hx : x ∈ F.support
  · obtain ⟨hd,hi,_⟩ := entry.mp (mem_box.mp hF x hx)
    exact (pow_dvd_pow _ (by omega)).trans (scaled_coeff h x)
  rw [notMem_support_iff.mp hx]
  exact dvd_zero _

theorem cancel_line (h : lineX α^m ∣ lineX α^w*F) : lineX α^(m-w) ∣ F := by
  by_cases hw : w ≤ m
  · have hh : lineX α^w*lineX α^(m-w) ∣ lineX α^w*F := by
      rw [←pow_add,Nat.add_sub_of_le hw]
      exact h
    exact (mul_dvd_mul_iff_left (pow_ne_zero _ (lineX_ne _))).mp hh
  rw [Nat.sub_eq_zero_of_le (le_of_not_ge hw),pow_zero]
  exact one_dvd _

end FS16Aster71.Contact
end
end

/- AsterContactCeiling71 -/
section
/-! No primitive polynomial can have local contact exceeding the sum of its two jet caps. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

theorem line_prime (α : k) : Prime (lineX α) :=
  (MvPolynomial.prime_C_iff Coord).mpr (Polynomial.prime_X_sub_C _)

theorem misses_line (hH : Atom R H) (α : k) : ¬lineX α ∣ H := by
  intro he
  have hh := ((line_prime α).associated_of_dvd hH.prime he).symm.dvd
  have hd := degree_factor (lineX_ne _) hh
  rw [lineX,totalDegree_C] at hd
  exact hH.degree_pos.not_ge hd

variable [CharP k 2130706433]

theorem contact_clear (hF : F ∈ box k a w w) (hf : lineX α^m ∣ tube α β F) :
    lineX α^(m-a-w) ∣ F := by
  obtain ⟨s₀⟩ := scales_exist k
  obtain ⟨G,hG,he⟩ := clear_index α hF
  have hh : lineX α^(m+w) ∣ tube α β (dilation α 0 G) := by
    rw [he,map_mul,map_pow,lineX,tube_C,add_comm,pow_add]
    exact mul_dvd_mul dvd_rfl hf
  have hd := drop_scaled ((delta_stable β).in_box hG) (scaled_dvd hh)
  have hx := carries (recover β s₀.A s₀.B) hd
  rw [recover_delta] at hx
  have hg := carries (dilation α 0) hx
  rw [he] at hg
  exact cancel_line hg

theorem contact_bound (hH : Atom R H) (hh : lineX α^m ∣ tube α β H) :
    m ≤ H.totalDegree+Raw.index H := by
  have hb := contact_clear (full_box.mpr ⟨le_rfl,le_rfl⟩) hh
  by_contra hn
  exact misses_line hH α ((dvd_pow_self _ (by omega)).trans hb)

end FS16Aster71.Contact
end
end

/- AsterInputPair71 -/
section
/-! At large precision a short coefficient vector and a second scaled vector give independent columns. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

def rest (m : ℕ) (x : Shape) := m-x.degree-ord x

theorem series_box {g : Shape → ℕ} (hf : F ∈ seriesSpace k (entries a w w) g) :
    F ∈ box k a w w :=
  mem_box.mpr fun x hx => (series_mem.mp hf x hx).1

theorem series_zero {g : Shape → ℕ} (hf : F ∈ seriesSpace k (entries a w w) g)
    (hh : ∀ x ∈ F.support,localX α^(g x) ∣ F.coeff x) : F = 0 := by
  by_contra hn
  obtain ⟨x,hx⟩ := support_nonempty.mpr hn
  have hd := Polynomial.natDegree_le_of_dvd (hh x hx) (mem_support_iff.mp hx)
  rw [Polynomial.natDegree_pow,localX,Polynomial.natDegree_X_sub_C,mul_one] at hd
  exact (series_mem.mp hf x hx).2.not_ge hd

def normalized (α β : k) (s₀ : Scales k) : Form k →ₐ[Polynomial k] Form k :=
  (dilation α 0).comp (recover β s₀.A s₀.B)

theorem normal_box (α β : k) (s₀ : Scales k) (hF : F ∈ box k a w w) :
    normalized α β s₀ F ∈ box k a w w :=
  (dilation_stable α 0).in_box ((recover_stable β s₀.A s₀.B).in_box hF)

theorem normal_dvd (α β : k) (s₀ : Scales k) (F : Form k) (x : Shape) :
    localX α^(ord x) ∣ (normalized α β s₀ F).coeff x := by
  rw [normalized,AlgHom.comp_apply,dilation_coeff,zero_mul,add_zero]
  exact dvd_mul_right ..

variable [CharP k 2130706433]

theorem pair_unique (s₀ : Scales k) (hm : a+2*w ≤ m)
    (hf : F ∈ seriesSpace k (entries a w w) ord)
    (hg : G ∈ seriesSpace k (entries a w w) (rest m))
    (hh : lineX α^m ∣ tube α β (F+normalized α β s₀ G)) : F=0 ∧ G=0 := by
  have hb := contact_clear (Submodule.add_mem _ (series_box hf)
    (normal_box α β s₀ (series_box hg))) hh
  have he : F=0 := by
    refine series_zero (α:=α) hf fun x hx => ?_
    have hw := (entry.mp (series_mem.mp hf _ hx).1).2.1
    have hd : localX α^(ord x) ∣ (F+normalized α β s₀ G).coeff x :=
      (pow_dvd_pow _ (by omega)).trans (line_coeff.mp hb x)
    rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply] at hd
    exact (dvd_add_left (normal_dvd _ _ _ _ _)).mp hd
  rw [he,zero_add,normalized,AlgHom.comp_apply] at hh
  have hx := scaled_dvd hh
  rw [delta_recover] at hx
  exact ⟨he,series_zero hg (fun x _ => scaled_coeff hx x)⟩

end FS16Aster71.Contact
end
end

/- AsterHighPrecision71 -/
section
/-! An injective linear map at high precision gives the required lower bound with one unit of loss per ordinary jet degree. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

abbrev Paired (k : Type) [Field k] (a w m : ℕ) :=
  seriesSpace k (entries a w w) ord × seriesSpace k (entries a w w) (rest m)

def register (α β : k) (s₀ : Scales k) (a w m : ℕ) :
    Paired k a w m →ₗ[k] Form k where
  toFun v := v.1.val+normalized α β s₀ v.2.val
  map_add' x y := by
    simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add,map_add,add_add_add_comm]
  map_smul' c x := by
    simp only [Prod.smul_fst,Prod.smul_snd,Submodule.coe_smul_of_tower,inner_smul,
      map_mul,algHom_C,algebraMap_eq,RingHom.id_apply,mul_add]

theorem register_apply (α β : k) (s₀ : Scales k) (v : Paired k a w m) :
    register α β s₀ a w m v = v.1.val+normalized α β s₀ v.2.val := rfl

theorem paired_dim (k : Type) [Field k] (hm : a+2*w ≤ m) :
    finrank k (Paired k a w m) = columns a w w 1 m := by
  letI : Module.Free k (seriesSpace k (entries a w w) ord) := Module.Free.of_divisionRing k (seriesSpace k (entries a w w) ord)
  letI : Module.Free k (seriesSpace k (entries a w w) (rest m)) := Module.Free.of_divisionRing k (seriesSpace k (entries a w w) (rest m))
  unfold Paired
  rw [Module.finrank_prod,series_dim,series_dim,←sum_add_distrib,columns]
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨hd,hi,_⟩ := entry.mp hx
  rw [rest,one_mul]
  omega

theorem high_lower [CharP k 2130706433] (α β : k) (hm : a+2*w ≤ m) :
    columns a w w 1 m ≤ finrank k (rangeAt α β a w w m) := by
  obtain ⟨s₀⟩ := scales_exist k
  let f := (channel α β m).comp (register α β s₀ a w m)
  have hf : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v h
    have h₁ : register α β s₀ a w m v ∈ LinearMap.ker (channel α β m) :=
      LinearMap.mem_ker.mpr h
    obtain ⟨he,hg⟩ := pair_unique s₀ hm v.1.property v.2.property (channel_ker.mp h₁)
    exact Prod.ext (Subtype.ext he) (Subtype.ext hg)
  have hs : LinearMap.range f ≤ rangeAt α β a w w m := by
    rintro _ ⟨v,rfl⟩
    exact ⟨register α β s₀ a w m v,Submodule.add_mem _ (series_box v.1.property)
      (normal_box _ _ _ (series_box v.2.property)),rfl⟩
  have h := Submodule.finrank_mono hs
  rw [LinearMap.finrank_range_of_inj hf,paired_dim k hm] at h
  exact h

end FS16Aster71.Contact
end
end

/- AsterHighColumns71 -/
section
/-! A numerical first moment certificate at high precision makes the selected columns a basis. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

def Balanced (a w n : ℕ) :=
  a+2*w ≤ n ∧ cost a w w n ≤ columns a w w 1 n

def columnList (α : k) (a w m : ℕ) (j : ↥(shifted a w w m)) :=
  col α m j.val.1 j.val.2

theorem project_smaller (hm : m ≤ n) (h : project α n F = project α n G) :
    project α m F = project α m G := by
  rw [←sub_eq_zero,←map_sub,project_zero] at h ⊢
  exact (pow_dvd_pow _ hm).trans h

theorem loss_inc (hm : m ≤ n) (w : ℕ) (x : Shape) : loss w w m x ≤ loss w w n x :=
  Nat.sub_le_sub_right hm _

variable [CharP k 2130706433]

theorem Balanced.full (h : Balanced a w n) (α β : k) :
    rangeAt α β a w w n = selected α a w w n :=
  Submodule.eq_of_le_of_finrank_le (upper ..)
    ((selected_bound ..).trans (h.2.trans (high_lower α β h.1)))

theorem Balanced.free (h : Balanced a w n) (α : k) :
    LinearIndependent k (columnList α a w n) := by
  apply linearIndependent_iff_card_le_finrank_span.mpr
  change Fintype.card ↥(shifted a w w n) ≤ finrank k (selected α a w w n)
  rw [Fintype.card_coe,card_shifted,←h.full α α]
  exact h.2.trans (high_lower α α h.1)

theorem Balanced.smaller (h : Balanced a w n) (hm : m ≤ n) (α β : k) :
    rangeAt α β a w w m = selected α a w w m := by
  apply le_antisymm (upper ..)
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  obtain ⟨hx,hi⟩ := mem_sigma.mp j.property
  have hc := col_mem hx ((mem_range.mp hi).trans_le (loss_inc hm _ _)) α
  rw [←h.full α β] at hc
  obtain ⟨F,hF,he⟩ := hc
  exact ⟨F,hF,project_smaller hm he⟩

end FS16Aster71.Contact
end
end

/- AsterCarryColumns71 -/
section
/-! Lift a relation at small precision by multiplying every term by the identical local power. -/
set_option maxHeartbeats 350000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

def liftColumn (a w : ℕ) (hm : m ≤ n) (j : ↥(shifted a w w m)) :
    ↥(shifted a w w n) :=
  ⟨⟨j.val.1,n-m+j.val.2⟩,by
    obtain ⟨hx,hi⟩ := mem_sigma.mp j.property
    refine mem_sigma.mpr ⟨hx,mem_range.mpr ?_⟩
    have hh := mem_range.mp hi
    change n-m+j.val.2 < loss w w n j.val.1
    unfold loss Tickets.fee at hh ⊢
    omega⟩

theorem column_inj (a w : ℕ) (hm : m ≤ n) :
    Function.Injective (liftColumn a w hm) := by
  rintro ⟨⟨x,i⟩,hi⟩ ⟨⟨y,j⟩,hj⟩ he
  have hx : x=y := congrArg (fun j => j.val.1) he
  have hy : n-m+i=n-m+j := congrArg (fun j => j.val.2) he
  subst y
  obtain rfl := Nat.add_left_cancel hy
  rfl

def colForm (α : k) (x : Shape) (i : ℕ) :=
  (unitJet α).raw i (x 0) (x 1) (x 2) (x 3)

theorem colForm_add (α : k) (x : Shape) (i j : ℕ) :
    colForm α x (i+j) = lineX α^i*colForm α x j := by
  simp only [colForm,unitJet,Jet.raw,pow_add,mul_assoc]

theorem project_rows {ι : Type} [Fintype ι] (α : k) (n : ℕ) (c : ι → k) (u : ι → Form k) :
    (∑ i,c i • project α n (u i)) = 0 ↔ lineX α^n ∣ ∑ i,c i • u i := by
  rw [←project_zero,map_sum]
  simp only [map_smul]

theorem carry_eq (α : k) (hm : m ≤ n) (j : ↥(shifted a w w m)) :
    columnList α a w n (liftColumn a w hm j) =
      project α n (lineX α^(n-m)*colForm α j.val.1 j.val.2) := by
  rw [←colForm_add]
  rfl

theorem lift_relation (hm : m ≤ n) (c : ↥(shifted a w w m) → k)
    (hc : ∑ j, c j • columnList α a w m j = 0) :
    ∑ j, c j • columnList α a w n (liftColumn a w hm j) = 0 := by
  let u (j : ↥(shifted a w w m)) := colForm α j.val.1 j.val.2
  have h₀ := (project_rows α m c u).mp hc
  simp_rw [carry_eq]
  apply (project_rows α n c (fun j => lineX α^(n-m)*u j)).mpr
  simp_rw [←mul_smul_comm,←mul_sum]
  have hh := mul_dvd_mul (dvd_rfl (a:=lineX α^(n-m))) h₀
  rw [←pow_add,Nat.sub_add_cancel hm] at hh
  exact hh

end FS16Aster71.Contact
end
end

/- AsterBalancedRank71 -/
section
/-! Exact local rank at every precision below the balancing certificate. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable [CharP k 2130706433]

theorem Balanced.independent (h : Balanced a w n) (hm : m ≤ n) (α : k) :
    LinearIndependent k (columnList α a w m) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  exact Fintype.linearIndependent_iff.mp
    ((h.free α).comp _ (column_inj a w hm)) c (lift_relation hm c hc)

theorem Balanced.rank (h : Balanced a w n) (hm : m ≤ n) (α β : k) :
    finrank k (rangeAt α β a w w m) = cost a w w m := by
  rw [h.smaller hm]
  have he := finrank_span_eq_card (h.independent hm α)
  rw [Fintype.card_coe,card_shifted] at he
  exact he

end FS16Aster71.Contact
end
end

/- AsterPrecision71 -/
section
/-! Exact local contact orders of a primitive equation and cancellation in products. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

structure Precision (α β : k) (H : Form k) (j : ℕ) : Prop where
  divides : lineX α^j ∣ tube α β H
  next : ¬lineX α^(j+1) ∣ tube α β H

theorem precision_exists [CharP k 2130706433] (hH : Atom R H) (α β : k) :
    ∃ j,Precision α β H j := by
  have h : ∃ j : ℕ,¬lineX α^(j+1) ∣ tube α β H :=
    ⟨H.totalDegree+Raw.index H,fun hh => (Nat.lt_succ_self _).not_ge (contact_bound hH hh)⟩
  refine ⟨Nat.find h,?_,Nat.find_spec h⟩
  generalize he : Nat.find h = j
  cases j with
  | zero => rw [pow_zero];exact one_dvd _
  | succ j =>
    by_contra hn
    have ht := Nat.find_min' h hn
    omega

theorem Precision.cancel (h : Precision α β H j) :
    lineX α^m ∣ tube α β (H*G) ↔ lineX α^(m-j) ∣ tube α β G := by
  rw [map_mul]
  constructor
  · intro hx
    obtain ⟨Q,hQ⟩ := h.divides
    have hn : ¬lineX α ∣ Q := by
      intro hv
      exact h.next (by rw [hQ,pow_succ];exact mul_dvd_mul dvd_rfl hv)
    rw [hQ,mul_assoc] at hx
    exact (line_prime α).pow_dvd_of_dvd_mul_left _ hn (cancel_line hx)
  intro hx
  have hh : m ≤ j+(m-j) := by omega
  exact (pow_dvd_pow _ hh).trans (by rw [pow_add];exact mul_dvd_mul h.divides hx)

theorem Precision.cancel_power (h : Precision α β H j) (e : ℕ) :
    lineX α^m ∣ tube α β (H^e*G) ↔ lineX α^(m-e*j) ∣ tube α β G := by
  induction e generalizing m with
  | zero => rw [pow_zero,one_mul,zero_mul,Nat.sub_zero]
  | succ e ih =>
    rw [pow_succ',mul_assoc,h.cancel,ih,Nat.succ_mul,add_comm (e*j),Nat.sub_sub]

end FS16Aster71.Contact
end
end

/- AsterQuotientRank71 -/
section
/-! Elementary dimension identities for local subquotients, allowing an infinite-dimensional polynomial domain. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {M N L : Type} [AddCommGroup M] [Module k M]
  [AddCommGroup N] [Module k N] [AddCommGroup L] [Module k L]

theorem same_rank (V : Submodule k M) (f : M →ₗ[k] N) (g : M →ₗ[k] L)
    (h : ∀ x,f x = 0 ↔ g x = 0) :
    finrank k (V.map f) = finrank k (V.map g) := by
  have he : LinearMap.ker f = LinearMap.ker g := by
    ext x
    rw [LinearMap.mem_ker,LinearMap.mem_ker]
    exact h x
  rw [←LinearMap.range_domRestrict,←LinearMap.range_domRestrict,
    ←(f.domRestrict V).quotKerEquivRange.finrank_eq,
    ←(g.domRestrict V).quotKerEquivRange.finrank_eq,LinearMap.ker_domRestrict,
    LinearMap.ker_domRestrict,he]

theorem cut_by {V W : Submodule k M} [Module.Finite k V] (h : W ≤ V) :
    finrank k (V.map W.mkQ)+finrank k W = finrank k V := by
  have ht := (W.mkQ.domRestrict V).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,Submodule.ker_mkQ,
    ←Submodule.finrank_map_subtype_eq,Submodule.map_comap_eq,Submodule.range_subtype,
    inf_eq_right.mpr h] at ht
  exact ht

theorem cut_domain (V : Submodule k M) (f : M →ₗ[k] N) (W : Submodule k N)
    [Module.Finite k (V.map f)] (h : W ≤ V.map f) :
    finrank k (V.map (W.mkQ.comp f))+finrank k W = finrank k (V.map f) := by
  rw [Submodule.map_comp]
  exact cut_by h

end FS16Aster71.Contact
end
end

/- AsterLocalQuotient71 -/
section
/-! Factor the local contact test by all multiples of the fixed equation with the residual jet caps. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

def shadow (H : Form k) (α β : k) (a w m : ℕ) : Submodule k (Image α m) :=
  (box k a w w).map ((channel α β m).comp (LinearMap.mulLeft k H))

def modTest (H : Form k) (α β : k) (a w m : ℕ) :=
  (shadow H α β a w m).mkQ.comp (channel α β m)

theorem shadow_le (hb : H ∈ box k b u u) (ha : b ≤ a) (hw : u ≤ w) :
    shadow H α β (a-b) (w-u) m ≤ rangeAt α β a w w m := by
  rintro _ ⟨F,hF,rfl⟩
  refine ⟨H*F,?_,rfl⟩
  have hg := mul_box hb hF
  rwa [Nat.add_sub_of_le ha,Nat.add_sub_of_le hw] at hg

theorem channel_zero : channel α β m F = 0 ↔ lineX α^m ∣ tube α β F := by
  rw [←channel_ker,LinearMap.mem_ker]

theorem modTest_zero : modTest H α β a w m F = 0 ↔
    ∃ G ∈ box k a w w,lineX α^m ∣ tube α β (F-H*G) := by
  rw [modTest,LinearMap.comp_apply,←LinearMap.mem_ker,Submodule.ker_mkQ]
  constructor
  · rintro ⟨G,hG,he⟩
    refine ⟨G,hG,?_⟩
    rw [←channel_zero,map_sub,sub_eq_zero]
    exact he.symm
  rintro ⟨G,hG,he⟩
  rw [←channel_zero,map_sub,sub_eq_zero] at he
  exact ⟨G,hG,he.symm⟩

theorem shadow_dim (hp : Precision α β H j) (a w m : ℕ) :
    finrank k (shadow H α β a w m) = finrank k (rangeAt α β a w w (m-j)) := by
  apply same_rank
  intro F
  change channel α β m (H*F) = 0 ↔ channel α β (m-j) F = 0
  rw [channel_zero,channel_zero,hp.cancel]

theorem modTest_bound [CharP k 2130706433] (hb : H ∈ box k b u u) (ha : b ≤ a)
    (hw : u ≤ w) (hp : Precision α β H j) (hB : Balanced (a-b) (w-u) n) (hm : m-j ≤ n)
    (P : Submodule k (Form k)) (hP : P ≤ box k a w w) :
    finrank k (P.map (modTest H α β (a-b) (w-u) m)) + cost (a-b) (w-u) (w-u) (m-j)
      ≤ cost a w w m := by
  let f := channel α β m
  let V := shadow H α β (a-b) (w-u) m
  have hl : V ≤ (box k a w w).map f := shadow_le hb ha hw
  have h₁ : Module.Finite k ((box k a w w).map f) := finite_rangeAt
  have hg := cut_domain _ f _ hl
  rw [show finrank k V = cost (a-b) (w-u) (w-u) (m-j) from
    (shadow_dim hp _ _ m).trans (hB.rank hm α β)] at hg
  have h₂ : Module.Finite k ((box k a w w).map (V.mkQ.comp f)) := by
    rw [Submodule.map_comp]
    infer_instance
  change finrank k (P.map (V.mkQ.comp f)) + _ ≤ _
  refine (Nat.add_le_add_right (Submodule.finrank_mono (Submodule.map_mono hP)) _).trans ?_
  exact hg.le.trans (upper_dim ..)

end FS16Aster71.Contact
end
end

/- AsterBannerSplit71 -/
section
/-! Take the residue and quotient of each scalar coefficient without changing either jet cap. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable {F G H R : Form k} {P Q S : Labels k} {D : Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

open MvPolynomial
def repaint (f : Polynomial k → Polynomial k) (F : Form k) :=
  ∑ x ∈ F.support,monomial x (f (F.coeff x))

theorem repaint_coeff (f : Polynomial k → Polynomial k) (hf : f 0=0) (F : Form k) (x : Shape) :
    (repaint f F).coeff x=f (F.coeff x) := by
  rw [repaint,coeff_sum]
  by_cases hx : x ∈ F.support
  · simp [coeff_monomial,hx]
  rw [notMem_support_iff.mp hx,hf]
  refine sum_eq_zero fun y hy => ?_
  rw [coeff_monomial,ite_eq_right (by intro h;subst y;contradiction)]

theorem repaint_box (f : Polynomial k → Polynomial k) (hf : f 0=0)
    (hF : F ∈ box k a w w) : repaint f F ∈ box k a w w := by
  refine mem_box.mpr fun x hx => mem_box.mp hF x ?_
  by_contra he
  exact mem_support_iff.mp hx (by rw [repaint_coeff f hf,notMem_support_iff.mp he,hf])

theorem divide_form (hD : 0<D.natDegree) (hF : F ∈ box k a w w) :
    ∃ G ∈ physical k a w w 0 D.natDegree,∃ R ∈ box k a w w,F=G+cc D*R := by
  have hd : (0:Polynomial k)%D=0 := by simp
  have hq : (0:Polynomial k)/D=0 := by simp
  refine ⟨repaint (· % D) F,(thin_column hD).mpr ⟨repaint_box _ hd hF,fun x => ?_⟩,
    repaint (· / D) F,repaint_box _ hq hF,?_⟩
  · rw [repaint_coeff _ hd]
    exact Polynomial.natDegree_mod_lt _ hD.ne'
  ext x : 1
  rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,MvPolynomial.coeff_C_mul,repaint_coeff _ hd,repaint_coeff _ hq]
  exact (EuclideanDomain.mod_add_div _ _).symm

end FS16Aster71.Banner
end
end

/- AsterBannerDivide71 -/
section
/-! Split every allowed label polynomial into a low residue and a multiple with the same caps. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable {F G H R : Form k} {P Q S : Labels k} {D : Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

theorem collect_low {R : Type} [CommRing R] [Algebra k R] {V : Submodule k R}
    (v : Fin (l+1) → V) (hi : i < l+1) :
    (collect l V v).coeff i=(v ⟨i,hi⟩).val :=
  Polynomial.ofFn_coeff_eq_val_of_lt _ hi

theorem collect_high {R : Type} [CommRing R] [Algebra k R] {V : Submodule k R}
    (v : Fin (l+1) → V) (hi : l+1 ≤ i) :
    (collect l V v).coeff i=0 := Polynomial.ofFn_coeff_eq_zero_of_ge _ hi

theorem divide_labels (hD : 0<D.natDegree) (hP : P ∈ rack k l a w) :
    ∃ Q ∈ slab k l a w D.natDegree,∃ S ∈ rack k l a w,P=Q+LC (cc D)*S := by
  obtain ⟨hd,h⟩ := in_rack.mp hP
  have hp (i : Fin (l+1)) := divide_form hD (h i.val)
  choose G hG R hR he using hp
  let v (i : Fin (l+1)) : physical k a w w 0 D.natDegree := ⟨G i,hG i⟩
  let z (i : Fin (l+1)) : box k a w w := ⟨R i,hR i⟩
  refine ⟨collect l _ v,⟨v,rfl⟩,collect l _ z,⟨z,rfl⟩,?_⟩
  apply Polynomial.ext
  intro i
  rw [Polynomial.coeff_add,Polynomial.coeff_C_mul]
  rcases lt_or_ge i (l+1) with hi|hi
  · rw [collect_low v hi,collect_low z hi]
    exact he ⟨i,hi⟩
  rw [collect_high v hi,collect_high z hi,mul_zero,add_zero]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

theorem rack_product (hF : F ∈ box k b u u) (hP : P ∈ rack k l a w) :
    LC F * P ∈ rack k l (b+a) (u+w) := by
  obtain ⟨hd,h⟩ := in_rack.mp hP
  refine in_rack.mpr ⟨(Polynomial.natDegree_C_mul_le ..).trans hd,fun i => ?_⟩
  rw [Polynomial.coeff_C_mul]
  exact mul_box hF (h i)

theorem rack_const (D : Polynomial k) (hP : P ∈ rack k l a w) :
    LC (cc D) * P ∈ rack k l a w := by
  have hc : cc D ∈ box k 0 0 0 := by
    rw [full_box,Raw.index]
    simp
  simpa only [zero_add] using rack_product hc hP

end FS16Aster71.Banner
end
end

/- AsterBannerLines71 -/
section
/-! The homogeneous fractional-linear transformation preserves each rack. -/
set_option maxHeartbeats 150000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable {F G H R : Form k} {P Q S : Labels k} {D : Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

variable {A B : Polynomial k}

def line (A B : Polynomial k) := LC (cc A)*LV+LC (cc B)

theorem line_deg (A B : Polynomial k) : (line A B).natDegree≤1 :=
  Polynomial.natDegree_add_le_of_degree_le
    ((Polynomial.natDegree_C_mul_le ..).trans Polynomial.natDegree_X_le) (by simp)

theorem rack_c (hF : F ∈ box k a w w) : LC F ∈ rack k 0 a w := by
  refine in_rack.mpr ⟨by simp,fun i => ?_⟩
  cases i with
  | zero => rw [Polynomial.coeff_C_zero];exact hF
  | succ i => rw [Polynomial.coeff_C_succ];exact zero_mem _

theorem rack_x (hP : P ∈ rack k l a w) : P*LV ∈ rack k (l+1) a w := by
  obtain ⟨hd,hf⟩ := in_rack.mp hP
  refine in_rack.mpr ⟨(Polynomial.natDegree_mul_le).trans
    (Nat.add_le_add hd Polynomial.natDegree_X_le),fun i => ?_⟩
  cases i with
  | zero => rw [Polynomial.coeff_mul_X_zero];exact zero_mem _
  | succ i => rw [Polynomial.coeff_mul_X];exact hf i

theorem rack_line (hP : P ∈ rack k l a w) (A B : Polynomial k) :
    P*line A B ∈ rack k (l+1) a w := by
  have h₁ := rack_const A (rack_x hP)
  have h₂ := rack_const B hP
  rw [line,mul_add,mul_left_comm P (LC (cc A)) LV,mul_comm P (LC (cc B))]
  have h₃ : rack k l a w ≤ rack k (l+1) a w := palette_mono (Nat.le_succ l) le_rfl
  exact Submodule.add_mem _ h₁ (h₃ h₂)

theorem rack_line_pow (hP : P ∈ rack k l a w) (A B : Polynomial k) (i : ℕ) :
    P*line A B^i ∈ rack k (l+i) a w := by
  induction i with
  | zero => rwa [pow_zero,mul_one,add_zero]
  | succ i ih =>
    rw [pow_succ,←mul_assoc,←Nat.add_assoc]
    exact rack_line ih A B

theorem polar_rack (hP : P ∈ rack k l a w) (A B C D : Polynomial k) :
    polar l (line A B) (line C D) P ∈ rack k l a w := by
  obtain ⟨hd,hf⟩ := in_rack.mp hP
  rw [polar_sum hd]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hx := rack_line_pow (rack_line_pow (rack_c (hf i)) A B i) C D (l-i)
  rwa [zero_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))] at hx

theorem polar_line (x y : Labels k) (A B : Polynomial k) :
    polar 1 x y (line A B)=LC (cc A)*x+LC (cc B)*y := by
  rw [line,map_add,polar_C_mul,polar_X,polar_C,pow_one]

end FS16Aster71.Banner
end
end

/- AsterBannerAxis71 -/
section
/-! The inverse pole transformation and its homogeneous determinant identity. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable {F G H R : Form k} {P Q S : Labels k} {D : Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

structure Axis (k : Type) [Field k] where
  base : Polynomial k
  grad : Polynomial k
  unit : Polynomial k
  anchor : k

namespace Axis
variable (A : Axis k)

def numerator := line (-A.unit) (Polynomial.C A.anchor*A.unit)
def denominator := line A.grad A.base
def inverseNum := line (-A.base) (Polynomial.C A.anchor*A.unit)
def inverseDen := line A.grad A.unit

def determinant := A.unit*(A.base+Polynomial.C A.anchor*A.grad)

def swap (l : ℕ) : Labels k →ₗ[k] Labels k :=
  (polar l A.inverseNum A.inverseDen).restrictScalars k

theorem stable (P : Labels k) (hp : P∈rack k l a w) : A.swap l P ∈ rack k l a w :=
  polar_rack hp _ _ _ _

theorem back_num :
    polar 1 A.numerator A.denominator A.inverseNum = LC (cc A.determinant)*LV := by
  rw [inverseNum,polar_line,numerator,denominator,line,line,determinant]
  simp only [map_mul,map_neg,map_add]
  ring

theorem back_den :
    polar 1 A.numerator A.denominator A.inverseDen = LC (cc A.determinant) := by
  rw [inverseDen,polar_line,numerator,denominator,line,line,determinant]
  simp only [map_mul,map_neg,map_add]
  ring

theorem back (hp : P.natDegree≤l) :
    polar l A.numerator A.denominator (A.swap l P) = LC (cc A.determinant)^l*P := by
  change polar l A.numerator A.denominator (polar l A.inverseNum A.inverseDen P)=_
  have hu : A.inverseNum.natDegree≤1 := line_deg ..
  have hv : A.inverseDen.natDegree≤1 := line_deg ..
  rw [polar_comp hp hu hv,A.back_num,A.back_den,polar_scaled hp]

theorem back_sub (hp : P.natDegree≤l) (Q : Labels k) (H : Form k) :
    polar l A.numerator A.denominator (A.swap l P-LC H*Q) =
      LC (cc A.determinant)^l*P-LC H*polar l A.numerator A.denominator Q := by
  rw [map_sub,A.back hp,polar_C_mul]

end Axis
end FS16Aster71.Banner
end
end

/- AsterBannerBadge71 -/
section
/-! Coefficient orders in one label parameter over an arbitrary commutative ring. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}

variable {R : Type} [CommRing R] {P Q x y u v : Polynomial R}
local notation "CV" => Polynomial.C (R:=R)
local notation "XV" => (Polynomial.X : Polynomial R)

variable {D : R}

def Badge (D : R) (n : ℕ) (P : Polynomial R) :=
  ∀ i,D^(n-i) ∣ P.coeff i

namespace Badge

theorem zero (P : Polynomial R) : Badge D 0 P := by
  intro i
  rw [Nat.zero_sub,pow_zero]
  exact one_dvd _

theorem weaken (h : Badge D m P) (hn : n≤m) : Badge D n P :=
  fun i => (pow_dvd_pow D (Nat.sub_le_sub_right hn i)).trans (h i)

theorem one (h : D ∣ P.coeff 0) : Badge D 1 P := by
  intro i
  cases i with
  | zero => rwa [Nat.sub_zero,pow_one]
  | succ i => rw [show 1-(i+1)=0 by omega,pow_zero];exact one_dvd _

theorem mul (h : Badge D m P) (g : Badge D n Q) : Badge D (m+n) (P*Q) := by
  intro i
  rw [Polynomial.coeff_mul]
  refine Finset.dvd_sum fun x hx => ?_
  have he := mem_antidiagonal.mp hx
  have hh := mul_dvd_mul (h x.1) (g x.2)
  rw [←pow_add] at hh
  exact (pow_dvd_pow D (by omega)).trans hh

theorem pow (h : Badge D 1 P) (i : ℕ) : Badge D i (P^i) := by
  induction i with
  | zero => exact zero _
  | succ i ih => rw [pow_succ];exact ih.mul h

theorem right (h : Badge D n P) (Q : Polynomial R) : Badge D n (P*Q) :=
  h.mul (zero Q)

theorem of_dvd (h : CV D^n ∣ P) : Badge D n P := by
  intro i
  rw [←map_pow,Polynomial.C_dvd_iff_dvd_coeff] at h
  exact (pow_dvd_pow D (Nat.sub_le n i)).trans (h i)

theorem sum {ι : Type} {s : Finset ι} {p : ι → Polynomial R}
    (h : ∀ i∈s,Badge D n (p i)) : Badge D n (∑ i∈s,p i) := by
  intro j
  rw [Polynomial.finsetSum_coeff]
  exact Finset.dvd_sum fun i hi => h i hi j

end Badge
end FS16Aster71.Banner
end
end

/- AsterBannerContact71 -/
section
/-! Contact in the translated label, with powers of one common pole polynomial. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable {F G H R : Form k} {P Q S : Labels k} {D : Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

def conditions (D : Polynomial k) (b : ℕ) (P : Labels k) :=
  ∀ i < b,cc D^(b-i) ∣ (Polynomial.taylor (xx 0) P).coeff i

def atPole (D : Polynomial k) (b : ℕ) : Submodule k (Labels k) where
  carrier := {P | conditions D b P}
  zero_mem' := by
    intro i hi
    rw [map_zero,Polynomial.coeff_zero]
    exact dvd_zero _
  add_mem' := by
    intro P Q hP hQ i hi
    rw [map_add,Polynomial.coeff_add]
    exact dvd_add (hP i hi) (hQ i hi)
  smul_mem' := by
    intro c P hP i hi
    rw [LinearMap.map_smul_of_tower,Polynomial.coeff_smul,Algebra.smul_def]
    exact dvd_mul_of_dvd_right (hP i hi) _

theorem at_iff : P ∈ atPole D b ↔
    ∀ i < b,cc D^(b-i) ∣ (Polynomial.taylor (xx 0) P).coeff i := Iff.rfl

theorem pole_zero (D : Polynomial k) : atPole D 0=⊤ := by
  apply top_unique
  exact fun _ _ i hi => (Nat.not_lt_zero _ hi).elim

theorem pole_mul (hP : P ∈ atPole D b) (F : Form k) : LC F*P ∈ atPole D b := by
  intro i hi
  rw [Polynomial.taylor_mul,Polynomial.taylor_C,Polynomial.coeff_C_mul]
  exact dvd_mul_of_dvd_right (hP i hi) _

theorem pole_shift (hD : D≠0) :
    LC (cc D)*P ∈ atPole D (b+1) ↔ P ∈ atPole D b := by
  have hd : cc D ≠ 0 := MvPolynomial.C_ne_zero.mpr hD
  constructor
  · intro h i hi
    have he := h i (by omega)
    rw [Polynomial.taylor_mul,Polynomial.taylor_C,Polynomial.coeff_C_mul,
      show b+1-i=b-i+1 by omega,pow_succ'] at he
    exact (mul_dvd_mul_iff_left hd).mp he
  intro h i hi
  rw [Polynomial.taylor_mul,Polynomial.taylor_C,Polynomial.coeff_C_mul]
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|he
  · rw [show i+1-i=1 by omega,pow_one]
    exact dvd_mul_right _ _
  rw [show b+1-i=b-i+1 by omega,pow_succ']
  exact mul_dvd_mul_left _ (h i he)

def tangent (k : Type) [Field k] : Labels k :=
  Polynomial.X - Polynomial.C (MvPolynomial.X (σ:=Fin 4) (R:=Polynomial k) 0)

theorem tangent_mem (D : Polynomial k) (b : ℕ) (P : Labels k) :
    tangent k ^ b * P ∈ atPole D b := by
  intro i hi
  rw [tangent,Polynomial.taylor_mul,Polynomial.taylor_pow,Polynomial.taylor_X_sub_C,
    Polynomial.X_pow_dvd_iff.mp (dvd_mul_right _ _) i hi]
  exact dvd_zero _

end FS16Aster71.Banner
end
end

/- AsterBannerBadgeLift71 -/
section
/-! Pulling the translated contact back through any trial substitution. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable {F G H R : Form k} {P Q S : Labels k} {D : Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

variable {T : Type} [CommRing T] {f₀ : Labels k →+* Polynomial T} {δ : T}

theorem pole_badge (hD : f₀ (LC (cc D))=Polynomial.C δ)
    (hp : P ∈ atPole D a) (hl : P.natDegree≤l) (x y : Labels k)
    (hx : δ ∣ (f₀ (x-LC (xx 0)*y)).coeff 0) :
    Badge δ a (f₀ (polar l x y P)) := by
  have ht : (Polynomial.taylor (xx 0) P).natDegree≤l := by
    rw [Polynomial.natDegree_taylor]
    exact hl
  rw [←translated hl (xx 0),polar_sum ht,map_sum]
  refine Badge.sum fun i hi => ?_
  rw [map_mul,map_mul,map_pow,map_pow]
  have hu := (Badge.one hx).pow i
  have hc : Badge δ (a-i) (f₀ (LC ((Polynomial.taylor (xx 0) P).coeff i))) := by
    by_cases he : i<a
    · have hg := map_dvd f₀ (map_dvd LC (hp i he))
      rw [map_pow,map_pow,hD] at hg
      exact Badge.of_dvd hg
    rw [Nat.sub_eq_zero_of_le (le_of_not_gt he)]
    exact Badge.zero _
  exact ((hc.mul hu).weaken (by omega)).right _

namespace Axis
variable (A : Axis k)

def gapLine := A.numerator-LC (xx 0)*A.denominator

theorem lift (hD : f₀ (LC (cc D))=Polynomial.C δ)
    (hp : P ∈ rack k l a w) (hq : Q.natDegree≤l)
    (hc : A.swap l P-LC H*Q ∈ atPole D a) (hx : δ ∣ (f₀ A.gapLine).coeff 0) :
    Badge δ a (f₀ (LC (cc A.determinant)^l*P-LC H*polar l A.numerator A.denominator Q)) := by
  have hl : (A.swap l P-LC H*Q).natDegree≤l :=
    (Polynomial.natDegree_sub_le ..).trans
      (max_le (in_rack.mp (A.stable P hp)).1 ((Polynomial.natDegree_C_mul_le ..).trans hq))
  have he := pole_badge hD hc hl A.numerator A.denominator hx
  rw [A.back_sub (in_rack.mp hp).1 Q H] at he
  exact he

end Axis
end FS16Aster71.Banner
end
end

/- AsterBannerLabel71 -/
section
/-! The Taylor coefficient at a physical label and its substitution law. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable {F G H R : Form k} {P Q S : Labels k} {D : Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

variable {T : Type} [CommRing T]

def atLabel (z : k) (i : ℕ) : Labels k →ₗ[Form k] Form k :=
  (Polynomial.lcoeff _ i).comp (Polynomial.taylor (cc (Polynomial.C z)))

theorem label_eq (z : k) (i : ℕ) (P : Labels k) :
    atLabel z i P=(Polynomial.taylor (cc (Polynomial.C z)) P).coeff i := rfl

theorem label_mul (z : k) (i : ℕ) (F : Form k) (P : Labels k) :
    atLabel z i (LC F*P)=F*atLabel z i P := by
  rw [label_eq,Polynomial.taylor_mul,Polynomial.taylor_C,Polynomial.coeff_C_mul,label_eq]

theorem label_line (z : k) (A B : Polynomial k) :
    atLabel z 0 (line A B)=cc (A*Polynomial.C z+B) := by
  rw [label_eq,Polynomial.taylor_coeff_zero,line,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_C,Polynomial.eval_C,Polynomial.eval_X,map_add,map_mul]

def labelRead (z : k) (φ : Form k →+* T) : Labels k →+* Polynomial T :=
  (Polynomial.mapRingHom φ).comp (Polynomial.taylorAlgHom (cc (Polynomial.C z))).toRingHom

theorem read_at (z : k) (φ : Form k →+* T) (P : Labels k) (i : ℕ) :
    (labelRead z φ P).coeff i=φ (atLabel z i P) :=
  Polynomial.coeff_map (p:=Polynomial.taylor (cc (Polynomial.C z)) P) φ i

theorem read_const (z : k) (φ : Form k →+* T) (F : Form k) :
    labelRead z φ (LC F)=Polynomial.C (φ F) := by
  change (Polynomial.taylor _ (LC F)).map φ=_
  rw [Polynomial.taylor_C,Polynomial.map_C]

namespace Axis
variable (A : Axis k)

def factorAt (z : k) := A.grad*Polynomial.C z + A.base

theorem label_gap (z : k) :
    atLabel z 0 A.gapLine=cc ((Polynomial.C A.anchor-Polynomial.C z)*A.unit)-xx 0*cc (A.factorAt z) := by
  rw [gapLine,map_sub,label_mul,numerator,denominator,label_line,label_line,factorAt]
  congr 2
  ring

end Axis
end FS16Aster71.Banner
end
end

end
end

/- CroppedRank -/
set_option linter.all false
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false

section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Clipped
open FS16Aster71.Contact MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)


def tag (i : Coord) := if i = 3 then 1 else 0

theorem tag_eq (x : Shape) : Finsupp.weight tag x = x 3 := by
  rw [Finsupp.weight_eq_sum]
  simp [smul_eq_mul,tag]

theorem caps : F ∈ box k a w l ↔ F ∈ box k a w w ∧ WeightCap tag l F := by
  constructor
  · intro hF
    constructor
    · refine mem_box.mpr fun x hx => ?_
      obtain ⟨hd,hw,_⟩ := entry.mp (mem_box.mp hF x hx)
      exact entry.mpr ⟨hd,hw,by rw [ord_eq] at hw;omega⟩
    · intro x hx
      rw [tag_eq]
      exact (entry.mp (mem_box.mp hF x hx)).2.2
  · rintro ⟨hf,hg⟩
    refine mem_box.mpr fun x hx => ?_
    obtain ⟨hd,hw,_⟩ := entry.mp (mem_box.mp hf x hx)
    exact entry.mpr ⟨hd,hw,by rw [← tag_eq];exact hg x hx⟩

theorem stable_cap {g : Form k →ₐ[Polynomial k] Form k}
    (hg : Contact.Stable g) (hF : F ∈ box k a w l) : g F ∈ box k a w l := by
  rw [caps] at hF ⊢
  refine ⟨hg.in_box hF.1,hF.2.substitute g.toRingHom (fun c => ?_) (fun i => ?_)⟩
  · exact (show g (cc c) = cc c from algHom_C ..).symm ▸ WeightCap.const c
  · intro x hx
    obtain ⟨hd,hw,_⟩ := entry.mp (mem_box.mp (hg i) x hx)
    rw [tag_eq]
    rw [ord_eq] at hw
    rw [deg_eq] at hd
    by_cases hi : i = 3
    · rw [tag, if_pos hi]; omega
    have hi' : i.val ≤ 2 := (by decide : ∀ j : Fin 4, j ≠ 3 → j.val ≤ 2) i hi
    rw [tag, if_neg hi]
    omega

theorem product (hF : F ∈ box k a w l) (hG : G ∈ box k b u z) :
    F*G ∈ box k (a+b) (w+u) (l+z) := by
  rw [caps] at hF hG ⊢
  exact ⟨mul_box hF.1 hG.1,hF.2.mul hG.2⟩

theorem series_cap {g : Shape → ℕ} (hf : F ∈ seriesSpace k (Contact.entries a w l) g) :
    F ∈ box k a w l :=
  mem_box.mpr fun x hx => (series_mem.mp hf x hx).1

theorem relax {g : Shape → ℕ} (hf : F ∈ seriesSpace k (Contact.entries a w l) g) :
    F ∈ seriesSpace k (Contact.entries a w w) g :=
  series_mem.mpr fun x hx => ⟨mem_box.mp (caps.mp (series_cap hf)).1 _ hx,(series_mem.mp hf _ hx).2⟩

theorem normal_cap (α β : k) (s₀ : Scales k) (hF : F ∈ box k a w l) :
    normalized α β s₀ F ∈ box k a w l :=
  stable_cap (g:=dilation α 0) (dilation_stable α 0)
    (stable_cap (g:=recover β s₀.A s₀.B) (recover_stable β s₀.A s₀.B) hF)

end FS16Aster71.Clipped
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Clipped
open FS16Aster71.Contact MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

abbrev PairedC (k : Type) [Field k] (a w z m : ℕ) :=
  seriesSpace k (Contact.entries a w z) ord × seriesSpace k (Contact.entries a w z) (rest m)

def registerC (α β : k) (s₀ : Scales k) (a w z m : ℕ) :
    PairedC k a w z m →ₗ[k] Form k where
  toFun v := v.1.val+normalized α β s₀ v.2.val
  map_add' x y := by
    simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add,map_add,add_add_add_comm]
  map_smul' c x := by
    simp only [Prod.smul_fst,Prod.smul_snd,Submodule.coe_smul_of_tower,inner_smul,
      map_mul,algHom_C,algebraMap_eq,RingHom.id_apply,mul_add]

theorem register_applyC (α β : k) (s₀ : Scales k) (v : PairedC k a w z m) :
    registerC α β s₀ a w z m v = v.1.val+normalized α β s₀ v.2.val := rfl

theorem paired_dimC (k : Type) [Field k] (z : ℕ) (hm : a+2*w ≤ m) :
    finrank k (PairedC k a w z m) = columns a w z 1 m := by
  letI : Module.Free k (seriesSpace k (Contact.entries a w z) ord) := Module.Free.of_divisionRing k (seriesSpace k (Contact.entries a w z) ord)
  letI : Module.Free k (seriesSpace k (Contact.entries a w z) (rest m)) := Module.Free.of_divisionRing k (seriesSpace k (Contact.entries a w z) (rest m))
  unfold PairedC
  rw [Module.finrank_prod,series_dim,series_dim,←sum_add_distrib,columns]
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨hd,hi,_⟩ := entry.mp hx
  rw [rest,one_mul]
  omega

theorem high_lowerC [CharP k 2130706433] (α β : k) (z : ℕ) (hm : a+2*w ≤ m) :
    columns a w z 1 m ≤ finrank k (rangeAt α β a w z m) := by
  obtain ⟨s₀⟩ := scales_exist k
  let f := (channel α β m).comp (registerC α β s₀ a w z m)
  have hf : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v h
    have h₁ : registerC α β s₀ a w z m v ∈ LinearMap.ker (channel α β m) :=
      LinearMap.mem_ker.mpr h
    obtain ⟨he,hg⟩ := pair_unique s₀ hm (relax v.1.property) (relax v.2.property) (channel_ker.mp h₁)
    exact Prod.ext (Subtype.ext he) (Subtype.ext hg)
  have hs : LinearMap.range f ≤ rangeAt α β a w z m := by
    rintro _ ⟨v,rfl⟩
    exact ⟨registerC α β s₀ a w z m v,Submodule.add_mem _ (series_cap v.1.property)
      (normal_cap _ _ _ (series_cap v.2.property)),rfl⟩
  have h := Submodule.finrank_mono hs
  rw [LinearMap.finrank_range_of_inj hf,paired_dimC k z hm] at h
  exact h

end FS16Aster71.Clipped
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Clipped
open FS16Aster71.Contact MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

def BalancedC (a w z n : ℕ) :=
  a+2*w ≤ n ∧ cost a w z n ≤ columns a w z 1 n

def columnListC (α : k) (a w z m : ℕ) (j : ↥(shifted a w z m)) :=
  col α m j.val.1 j.val.2

theorem loss_incC (hm : m ≤ n) (w z : ℕ) (x : Shape) : loss w z m x ≤ loss w z n x :=
  Nat.sub_le_sub_right hm _

variable [CharP k 2130706433]

theorem BalancedC.full (h : BalancedC a w z n) (α β : k) :
    rangeAt α β a w z n = Contact.selected α a w z n :=
  Submodule.eq_of_le_of_finrank_le (Contact.upper ..)
    ((Contact.selected_bound ..).trans (h.2.trans (high_lowerC α β z h.1)))

theorem BalancedC.free (h : BalancedC a w z n) (α : k) :
    LinearIndependent k (columnListC α a w z n) := by
  apply linearIndependent_iff_card_le_finrank_span.mpr
  change Fintype.card ↥(shifted a w z n) ≤ finrank k (Contact.selected α a w z n)
  rw [Fintype.card_coe,card_shifted,←h.full α α]
  exact h.2.trans (high_lowerC α α z h.1)

theorem BalancedC.smaller (h : BalancedC a w z n) (hm : m ≤ n) (α β : k) :
    rangeAt α β a w z m = Contact.selected α a w z m := by
  apply le_antisymm (Contact.upper ..)
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  obtain ⟨hx,hi⟩ := mem_sigma.mp j.property
  have hc := col_mem hx ((mem_range.mp hi).trans_le (loss_incC hm _ _ _)) α
  rw [←h.full α β] at hc
  obtain ⟨F,hF,he⟩ := hc
  exact ⟨F,hF,project_smaller hm he⟩

def liftColumnC (a w z : ℕ) (hm : m ≤ n) (j : ↥(shifted a w z m)) :
    ↥(shifted a w z n) :=
  ⟨⟨j.val.1,n-m+j.val.2⟩,by
    obtain ⟨hx,hi⟩ := mem_sigma.mp j.property
    refine mem_sigma.mpr ⟨hx,mem_range.mpr ?_⟩
    have hh := mem_range.mp hi
    change n-m+j.val.2 < loss w z n j.val.1
    unfold loss Tickets.fee at hh ⊢
    omega⟩

theorem column_injC (a w z : ℕ) (hm : m ≤ n) :
    Function.Injective (liftColumnC a w z hm) := by
  rintro ⟨⟨x,i⟩,hi⟩ ⟨⟨y,j⟩,hj⟩ he
  have hx : x=y := congrArg (fun j => j.val.1) he
  have hy : n-m+i=n-m+j := congrArg (fun j => j.val.2) he
  subst y
  obtain rfl := Nat.add_left_cancel hy
  rfl

theorem carry_eqC (α : k) (hm : m ≤ n) (j : ↥(shifted a w z m)) :
    columnListC α a w z n (liftColumnC a w z hm j) =
      project α n (lineX α^(n-m)*colForm α j.val.1 j.val.2) := by
  rw [←colForm_add]
  rfl

theorem lift_relationC (hm : m ≤ n) (c : ↥(shifted a w z m) → k)
    (hc : ∑ j, c j • columnListC α a w z m j = 0) :
    ∑ j, c j • columnListC α a w z n (liftColumnC a w z hm j) = 0 := by
  let u (j : ↥(shifted a w z m)) := colForm α j.val.1 j.val.2
  have h₀ := (project_rows α m c u).mp hc
  simp_rw [carry_eqC]
  apply (project_rows α n c (fun j => lineX α^(n-m)*u j)).mpr
  simp_rw [←mul_smul_comm,←mul_sum]
  have hh := mul_dvd_mul (dvd_rfl (a:=lineX α^(n-m))) h₀
  rw [←pow_add,Nat.sub_add_cancel hm] at hh
  exact hh

theorem BalancedC.independent (h : BalancedC a w z n) (hm : m ≤ n) (α : k) :
    LinearIndependent k (columnListC α a w z m) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  exact Fintype.linearIndependent_iff.mp
    ((h.free α).comp _ (column_injC a w z hm)) c (lift_relationC hm c hc)

theorem BalancedC.rank (h : BalancedC a w z n) (hm : m ≤ n) (α β : k) :
    finrank k (rangeAt α β a w z m) = cost a w z m := by
  rw [h.smaller hm]
  have he := finrank_span_eq_card (h.independent hm α)
  rw [Fintype.card_coe,card_shifted] at he
  exact he

end FS16Aster71.Clipped
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Clipped
open FS16Aster71.Contact MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

def shadowC (H : Form k) (α β : k) (a w z m : ℕ) : Submodule k (Image α m) :=
  (box k a w z).map ((channel α β m).comp (LinearMap.mulLeft k H))

def modTestC (H : Form k) (α β : k) (a w z m : ℕ) :=
  (shadowC H α β a w z m).mkQ.comp (channel α β m)

theorem shadow_leC (hb : H ∈ box k b u 2) (ha : b ≤ a) (hw : u ≤ w) (hz : 2 ≤ z) :
    shadowC H α β (a-b) (w-u) (z-2) m ≤ rangeAt α β a w z m := by
  rintro _ ⟨F,hF,rfl⟩
  refine ⟨H*F,?_,rfl⟩
  have hg := product hb hF
  rwa [Nat.add_sub_of_le ha,Nat.add_sub_of_le hw,Nat.add_sub_of_le hz] at hg

theorem modTest_zeroC : modTestC H α β a w z m F = 0 ↔
    ∃ G ∈ box k a w z,lineX α^m ∣ tube α β (F-H*G) := by
  rw [modTestC,LinearMap.comp_apply,←LinearMap.mem_ker,Submodule.ker_mkQ]
  constructor
  · rintro ⟨G,hG,he⟩
    refine ⟨G,hG,?_⟩
    rw [←channel_zero,map_sub,sub_eq_zero]
    exact he.symm
  rintro ⟨G,hG,he⟩
  rw [←channel_zero,map_sub,sub_eq_zero] at he
  exact ⟨G,hG,he.symm⟩

theorem shadow_dimC (hp : Precision α β H j) (a w z m : ℕ) :
    finrank k (shadowC H α β a w z m) = finrank k (rangeAt α β a w z (m-j)) := by
  apply same_rank
  intro F
  change channel α β m (H*F) = 0 ↔ channel α β (m-j) F = 0
  rw [channel_zero,channel_zero,hp.cancel]

theorem modTest_boundC [CharP k 2130706433] (hb : H ∈ box k b u 2) (ha : b ≤ a)
    (hw : u ≤ w) (hz : 2 ≤ z) (hp : Precision α β H j) (hB : BalancedC (a-b) (w-u) (z-2) n) (hm : m-j ≤ n)
    (P : Submodule k (Form k)) (hP : P ≤ box k a w z) :
    finrank k (P.map (modTestC H α β (a-b) (w-u) (z-2) m)) + cost (a-b) (w-u) (z-2) (m-j)
      ≤ cost a w z m := by
  let f := channel α β m
  let V := shadowC H α β (a-b) (w-u) (z-2) m
  have hl : V ≤ (box k a w z).map f := shadow_leC hb ha hw hz
  have h₁ : Module.Finite k ((box k a w z).map f) := finite_rangeAt
  have hg := cut_domain _ f _ hl
  rw [show finrank k V = cost (a-b) (w-u) (z-2) (m-j) from
    (shadow_dimC hp _ _ _ m).trans (hB.rank hm α β)] at hg
  have h₂ : Module.Finite k ((box k a w z).map (V.mkQ.comp f)) := by
    rw [Submodule.map_comp]
    infer_instance
  change finrank k (P.map (V.mkQ.comp f)) + _ ≤ _
  refine (Nat.add_le_add_right (Submodule.finrank_mono (Submodule.map_mono hP)) _).trans ?_
  exact hg.le.trans (upper_dim ..)

end FS16Aster71.Clipped
end
end
end

/- DoubleCell -/
set_option linter.all false
section
set_option linter.all false
set_option Elab.async false
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.DoubleCut
open FS16Aster71.Contact Koala73.Geometry.FS16Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



open Hinge (pool inside charge space)
def tag (i : Coord) : ℕ := if i=2 ∨ i=3 then 1 else 0

theorem tag_eq (x : Shape) : Finsupp.weight tag x = x 2+x 3 := by
  rw [Finsupp.weight_eq_sum]
  simp [smul_eq_mul,tag,Fin.sum_univ_succ]

def cell (k : Type) [Field k] (a w z q₀ : ℕ) : Submodule k (Form k) :=
  (restrictSupport (Polynomial k) (↑(Hinge.pool a w z q₀) : Set Shape)).restrictScalars k

theorem member : F ∈ cell k a w z q₀ ↔ ∀ x ∈ F.support,x ∈ Hinge.pool a w z q₀ :=
  mem_restrictSupport_iff (Polynomial k)

theorem caps : F ∈ cell k a w z q₀ ↔ F ∈ box k a w z ∧ WeightCap tag q₀ F := by
  constructor
  · intro hf
    constructor
    · exact mem_box.mpr fun x hx => (Finset.mem_filter.mp (member.mp hf x hx)).1
    intro x hx
    rw [tag_eq]
    exact (Finset.mem_filter.mp (member.mp hf x hx)).2
  · rintro ⟨hf,hg⟩
    exact member.mpr fun x hx => Finset.mem_filter.mpr ⟨mem_box.mp hf x hx,
      by rw [←tag_eq];exact hg x hx⟩

theorem stable_cap {g : Form k →ₐ[Polynomial k] Form k}
    (hg : Contact.Stable g) (hF : F ∈ cell k a w z q₀) : g F ∈ cell k a w z q₀ := by
  rw [caps] at hF ⊢
  refine ⟨Clipped.stable_cap hg hF.1,hF.2.substitute g.toRingHom (fun c => ?_) (fun i => ?_)⟩
  · exact (show g (cc c) = cc c from algHom_C ..).symm ▸ WeightCap.const c
  · intro x hx
    obtain ⟨hd,hw,_⟩ := entry.mp (mem_box.mp (hg i) x hx)
    rw [tag_eq]
    rw [ord_eq] at hw
    rw [deg_eq] at hd
    by_cases hi : i=2 ∨ i=3
    · rw [tag, if_pos hi];omega
    have hi' : i.val ≤ 1 := (by decide : ∀ j : Fin 4, ¬(j=2 ∨ j=3) → j.val≤1) i hi
    rw [tag, if_neg hi];omega

theorem product (hF : F ∈ cell k a w z q₀) (hG : G ∈ cell k b u l r₀) :
    F*G ∈ cell k (a+b) (w+u) (z+l) (q₀+r₀) := by
  rw [caps] at hF hG ⊢
  exact ⟨Clipped.product hF.1 hG.1,hF.2.mul hG.2⟩

theorem series_cap {g : Shape → ℕ} (hf : F ∈ seriesSpace k (Hinge.pool a w z q₀) g) :
    F ∈ cell k a w z q₀ :=
  member.mpr fun x hx => (series_mem.mp hf x hx).1

theorem relax {g : Shape → ℕ} (hf : F ∈ seriesSpace k (Hinge.pool a w z q₀) g) :
    F ∈ seriesSpace k (Contact.entries a w w) g :=
  Clipped.relax (series_mem.mpr fun x hx =>
    ⟨mem_box.mp (caps.mp (series_cap hf)).1 _ hx,(series_mem.mp hf _ hx).2⟩)

theorem normal_cap (α β : k) (s₀ : Scales k) (hF : F ∈ cell k a w z q₀) :
    normalized α β s₀ F ∈ cell k a w z q₀ :=
  stable_cap (g:=dilation α 0) (dilation_stable α 0)
    (stable_cap (g:=recover β s₀.A s₀.B) (recover_stable β s₀.A s₀.B) hF)


end FS16Aster71.DoubleCut
end
end
end

/- BevelUpper -/
set_option linter.all false
section
set_option linter.all false
set_option Elab.async false
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Bevel
open FS16Aster71.Contact Koala73.Geometry.FS16Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



/-- The weight of X₀ is one. The other three coordinates each have weight two.
Within degree n the new inequality forces a common factor in the translated forms. -/
def slope (i : Coord) : ℕ := if i = 0 then 1 else 2

theorem slope_eq (x : Shape) : Finsupp.weight slope x = x.degree+(x 1+x 2+x 3) := by
  rw [Finsupp.weight_eq_sum,deg_eq]
  simp [smul_eq_mul,slope,Fin.sum_univ_succ]
  ring

def offset (L n : ℕ) := 2*n-L
def tiles (a w l q₀ L : ℕ) := (Hinge.pool a w l q₀).filter fun x => Finsupp.weight slope x ≤ L

theorem tile : x ∈ tiles n w l q₀ L ↔ x.degree ≤ n ∧ ord x ≤ w ∧ x 3 ≤ l ∧
    x 2+x 3 ≤ q₀ ∧ x.degree+(x 1+x 2+x 3) ≤ L := by
  rw [tiles,mem_filter,Hinge.inside,slope_eq]
  tauto

def charge (w l q₀ L m : ℕ) (x : Shape) :=
  let i := offset L x.degree
  Tickets.Joint.fee w l q₀ (m-i) (x 0-i) (x 1) (x 2) (x 3)

def bill (n w l q₀ L m : ℕ) := ∑ x ∈ tiles n w l q₀ L,charge w l q₀ L m x
def keys (n w l q₀ L m : ℕ) := (tiles n w l q₀ L).sigma (fun x => range (charge w l q₀ L m x))
theorem keys_card (m : ℕ) : (keys n w l q₀ L m).card = bill n w l q₀ L m := by
  simp [keys,card_sigma,bill]

def targets (α : k) (n w l q₀ L m : ℕ) : Submodule k (Image α m) :=
  Submodule.span k (Set.range fun j : ↥(keys n w l q₀ L m) => col α m j.val.1 j.val.2)

instance finite_targets : Module.Finite k (targets α n w l q₀ L m) :=
  Module.Finite.span_of_finite _ (Set.finite_range _)

theorem targets_bound (α : k) (m : ℕ) :
    finrank k (targets α n w l q₀ L m) ≤ bill n w l q₀ L m := by
  rw [targets,←keys_card,←Fintype.card_coe]
  refine (finrank_span_le_card _).trans ?_
  rw [Set.toFinset_card]
  exact Fintype.card_range_le _

theorem key_mem (hx : x ∈ tiles n w l q₀ L) (hi : i < charge w l q₀ L m x) (α : k) :
    col α m x i ∈ targets α n w l q₀ L m :=
  Submodule.subset_span (Set.mem_range.mpr
    ⟨⟨⟨x,i⟩,mem_sigma.mpr ⟨hx,mem_range.mpr hi⟩⟩,rfl⟩)

theorem raw_tile (α : k) (h m : ℕ) (ha : a+b+c+d ≤ n) (hw : b+2*c+3*d ≤ w)
    (hd : d ≤ l) (hc : c+d ≤ q₀) (htop : a+b+c+d+(b+c+d) ≤ L) : project α m ((unitJet α).raw h a b c d) ∈ targets α n w l q₀ L m := by

  let q := a+b+c+d
  let i := offset L q
  have hi : i ≤ a := by
    unfold i offset q
    omega
  let J := unitJet α
  let U := (targets α n w l q₀ L m).comap (project α m)
  let V := U.comap ((homogeneousComponent q).restrictScalars k)
  let coveredSubspace := V.comap (LinearMap.mulLeft k (J.u^i))
  have raw (h a b c d : ℕ) : J.u^i * J.raw h a b c d = J.raw h (i+a) b c d := by
    simp only [Jet.raw,pow_add]
    ring
  have hz : ∀ v, J.t^(m-i) ∣ v → v ∈ coveredSubspace := by
    intro v hv
    change project α m (homogeneousComponent q (J.u^i * v)) ∈ targets α n w l q₀ L m
    have hh : project α m (homogeneousComponent q (J.u^i * v)) = 0 := by
      rw [project_zero]
      have hh : J.t^m ∣ J.u^i * v := by
        refine (pow_dvd_pow _ (show m ≤ i+(m-i) by omega)).trans ?_
        rw [pow_add]
        exact mul_dvd_mul (pow_dvd_pow_of_dvd (contact α).first _) hv
      change lineX α^m ∣ _ at hh
      rw [lineX,←map_pow,C_dvd_iff_dvd_coeff] at hh ⊢
      intro x
      rw [coeff_homogeneousComponent]
      split
      · exact hh x
      exact dvd_zero _
    rw [hh]
    exact Submodule.zero_mem _
  have hs : ∀ h a b c d,b+2*c+3*d ≤ w → d ≤ l → c+d ≤ q₀ →
      h < Tickets.Joint.fee w l q₀ (m-i) a b c d →
      J.raw h a b c d ∈ coveredSubspace := by
    intro h a b c d hw hd hc hh
    change project α m (homogeneousComponent q (J.u^i * J.raw h a b c d)) ∈ targets α n w l q₀ L m
    rw [raw,homogeneousComponent_of_mem (raw_hom ..)]
    split
    · rename_i he
      have heq : i+a+b+c+d = q := by omega
      refine key_mem (x:=vec (i+a) b c d) (tile.mpr ?_) ?_ α
      · have he' : i+a+b+c+d+(b+c+d) ≤ L := by
          have hi' : i = 2*q-L := rfl
          omega
        have hq : q ≤ n := ha
        rw [deg_eq,ord_eq]
        exact ⟨show i+a+b+c+d ≤ n by omega,hw,hd,hc,he'⟩
      rw [charge,deg_eq]
      change h < Tickets.Joint.fee w l q₀ (m-offset L (i+a+b+c+d)) (i+a-offset L (i+a+b+c+d)) b c d
      rw [heq,show offset L q = i by rfl,Nat.add_sub_cancel_left]
      exact hh
    rw [map_zero]
    exact Submodule.zero_mem _
  have hh := Tickets.Joint.reduce (h:=h) (a:=a-i) (contact α) hz hs hw hd hc
  change project α m (homogeneousComponent q (J.u^i * J.raw h (a-i) b c d)) ∈ targets α n w l q₀ L m at hh
  rw [raw,Nat.add_sub_of_le hi] at hh
  rwa [homogeneousComponent_eq_self (raw_hom ..)] at hh

theorem raw_times (α : k) (h m : ℕ) (ha : a+b+c+d ≤ n) (hw : b+2*c+3*d ≤ w)
    (hd : d ≤ l) (hc : c+d ≤ q₀) (htop : a+b+c+d+(b+c+d) ≤ L) (P : Polynomial k) :
    project α m (cc P*(unitJet α).raw h a b c d) ∈ targets α n w l q₀ L m := by
  induction P using Polynomial.induction_on generalizing h with
  | C x =>
    rw [←inner_smul,map_smul]
    exact Submodule.smul_mem _ _ (raw_tile α h m ha hw hd hc htop)
  | add P Q ih ih' =>
    rw [map_add,add_mul,map_add]
    exact Submodule.add_mem _ (ih h) (ih' h)
  | monomial i x ih =>
    rw [pow_succ,←mul_assoc,map_mul cc]
    have he (Q : Form k) : Q*cc Polynomial.X*(unitJet α).raw h a b c d =
        Q*(unitJet α).raw (h+1) a b c d + α • (Q*(unitJet α).raw h a b c d) := by
      rw [raw_succ,inner_smul,lineX,localX,map_sub]
      ring
    rw [he,map_add,map_smul]
    exact Submodule.add_mem _ (ih _) (Submodule.smul_mem _ _ (ih _))

theorem shifted_times (α β : k) (m : ℕ) (ha : a+b+c+d ≤ n) (hw : b+2*c+3*d ≤ w)
    (hd : d ≤ l) (hc : c+d ≤ q₀) (htop : a+b+c+d+(b+c+d) ≤ L) (P : Polynomial k) :
    project α m (cc P*(cc (Polynomial.C β)+lead α)^a*(xx 0)^b*(-xx 1)^c*(xx 2)^d) ∈
      targets α n w l q₀ L m := by
  rw [add_comm _ (lead α),add_pow,mul_sum,sum_mul,sum_mul,sum_mul,map_sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hi' : i ≤ a := Nat.le_of_lt_succ (mem_range.mp hi)
  have ht := raw_times (L:=L) α 0 m (a:=i) (by omega : i+b+c+d ≤ n) hw hd hc
    (by omega)
    (P*Polynomial.C β^(a-i)*(a.choose i:Polynomial k))
  rw [map_mul cc,map_mul cc,map_pow cc,map_natCast cc] at ht
  simp only [unitJet,Jet.raw,pow_zero,one_mul] at ht
  convert ht using 2
  ring

theorem mono_tile (α β : k) (m : ℕ) (hx : x ∈ tiles n w l q₀ L) (P : Polynomial k) :
    channel α β m (monomial x P) ∈ targets α n w l q₀ L m := by
  obtain ⟨ha,hw,hl,hc,htop⟩ := tile.mp hx
  rw [deg_eq] at ha
  rw [ord_eq] at hw
  rw [deg_eq] at htop
  change project α m (tube α β (monomial x P)) ∈ _
  rw [mono_eq]
  simp only [map_mul (tube α β),map_pow (tube α β),tube_C,tube_X,Matrix.cons_val]
  have ht := shifted_times α β m ha hw hl hc htop (P*2^(x 2)*6^(x 3))
  rw [map_mul cc,map_mul cc,map_pow cc,map_pow cc,map_ofNat cc,map_ofNat cc] at ht
  change project α m (cc P * (cc (Polynomial.C β)+lead α)^(x 0) * xx 0^(x 1) *
    (-2*xx 1)^(x 2)*(6*xx 2)^(x 3)) ∈ _
  rw [show -2*xx 1=2*(-xx 1) by ring,mul_pow,mul_pow]
  convert ht using 2
  ring


def frame (k : Type) [Field k] (a w z q₀ L : ℕ) : Submodule k (Form k) :=
  (restrictSupport (Polynomial k) (↑(tiles a w z q₀ L) : Set Shape)).restrictScalars k

theorem member : F ∈ frame k a w z q₀ L ↔ ∀ x ∈ F.support,x ∈ tiles a w z q₀ L :=
  mem_restrictSupport_iff (Polynomial k)

theorem caps : F ∈ frame k a w z q₀ L ↔ F ∈ DoubleCut.cell k a w z q₀ ∧ WeightCap slope L F := by
  constructor
  · intro hf
    exact ⟨DoubleCut.member.mpr fun x hx => (mem_filter.mp (member.mp hf x hx)).1,
      fun x hx => (mem_filter.mp (member.mp hf x hx)).2⟩
  · rintro ⟨hf,hg⟩
    exact member.mpr fun x hx => mem_filter.mpr ⟨DoubleCut.member.mp hf x hx,hg x hx⟩

theorem stable_cap {g : Form k →ₐ[Polynomial k] Form k}
    (hg : Contact.Stable g) (hF : F ∈ frame k a w z q₀ L) : g F ∈ frame k a w z q₀ L := by
  rw [caps] at hF ⊢
  refine ⟨DoubleCut.stable_cap hg hF.1,hF.2.substitute g.toRingHom (fun c => ?_) (fun i => ?_)⟩
  · exact (show g (cc c) = cc c from algHom_C ..).symm ▸ WeightCap.const c
  · intro x hx
    obtain ⟨hd,hw,_⟩ := entry.mp (mem_box.mp (hg i) x hx)
    rw [slope_eq,deg_eq,slope]
    rw [ord_eq] at hw
    rw [deg_eq] at hd
    split
    · subst i
      change _ ≤ 0 at hw
      omega
    omega

theorem product (hF : F ∈ frame k a w z q₀ L) (hG : G ∈ frame k b u l r₀ s) :
    F*G ∈ frame k (a+b) (w+u) (z+l) (q₀+r₀) (L+s) := by
  rw [caps] at hF hG ⊢
  exact ⟨DoubleCut.product hF.1 hG.1,hF.2.mul hG.2⟩

def area (α β : k) (a w l q₀ L m : ℕ) : Submodule k (Image α m) :=
  (frame k a w l q₀ L).map (channel α β m)

theorem area_le (α β : k) (a w l q₀ L m : ℕ) :
    area α β a w l q₀ L m ≤ targets α a w l q₀ L m := by
  rintro _ ⟨F,hF,rfl⟩
  rw [F.as_sum,map_sum]
  exact Submodule.sum_mem _ fun x hx => mono_tile α β m (member.mp hF x hx) _

instance area_finite : Module.Finite k (area α β a w l q₀ L m) :=
  Module.Finite.of_injective (Submodule.inclusion (area_le ..))
    (Submodule.inclusion_injective _)

theorem area_bound (α β : k) (a w l q₀ L m : ℕ) :
    finrank k (area α β a w l q₀ L m) ≤ bill a w l q₀ L m :=
  (Submodule.finrank_mono (area_le ..)).trans (targets_bound ..)


end FS16Aster71.Bevel
end
end
end

/- BevelTag -/
set_option linter.all false
section
set_option linter.all false
set_option Elab.async false
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Bevel
open FS16Aster71.Contact Koala73.Geometry.FS16Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)




variable {Y₀ A : ℕ}

structure Fit (a w z p Y₀ : ℕ) : Prop where
  tall : 2*w ≤ a
  narrow : 2*Y₀ ≤ w
  third : Y₀ ≤ 2*z
  pair : Y₀ ≤ p

structure Fits (a w z p Y₀ m : ℕ) : Prop extends Fit a w z p Y₀ where
  first : m+Y₀ ≤ a
  second : m+w+3*Y₀ ≤ a+4*p
  last : m+w+Y₀ ≤ a+2*(z+p)

abbrev Quad := Σ _i : ℕ, Σ _j : ℕ, Σ _d : ℕ, ℕ

/-- Consecutive shelves near the top, indexed by degree gap, excess derivative
index, final exponent and spare derivative index. -/
@[irreducible] def board (w Y₀ : ℕ) : Finset Quad :=
  (range Y₀).sigma fun i => (range (Y₀-i)).sigma fun j =>
    (range (j/2+1)).sigma fun d => range (w+d-2*j+1)

def point (a w i j d s : ℕ) : Shape :=
  vec (a-w-i+s+j) (w+d-2*j-s) (j-2*d) d
def display (a w : ℕ) (v : Quad) := point a w v.1 v.2.1 v.2.2.1 v.2.2.2
def readOff (a w : ℕ) (x : Shape) : Quad :=
  ⟨a-x.degree,x 2+2*x 3,x 3,w-ord x⟩

theorem board_iff : ⟨i,j,d,s⟩ ∈ board w Y₀ ↔
    i < Y₀ ∧ j < Y₀-i ∧ d < j/2+1 ∧ s < w+d-2*j+1 := by
  unfold board
  simp only [mem_sigma,mem_range]

theorem info (h : Fit a w z p Y₀) (hi : i < Y₀) (hj : j < Y₀-i)
    (hd : d < j/2+1) (hs : s < w+d-2*j+1) :
    (point a w i j d s).degree = a-i ∧ ord (point a w i j d s)=w-s ∧
    point a w i j d s 1+point a w i j d s 2+point a w i j d s 3=w-s-j := by
  have ha := h.tall
  have hw := h.narrow
  rw [deg_eq,ord_eq]
  change a-w-i+s+j+(w+d-2*j-s)+(j-2*d)+d=a-i ∧
    w+d-2*j-s+2*(j-2*d)+3*d=w-s ∧ w+d-2*j-s+(j-2*d)+d=w-s-j
  omega

theorem read_display (h : Fit a w z p Y₀) {v : Quad} (hv : v ∈ board w Y₀) :
    readOff a w (display a w v) = v := by
  rcases v with ⟨i,j,d,s⟩
  obtain ⟨hi,hj,hd,hs⟩ := board_iff.mp hv
  obtain ⟨ha,hw,_⟩ := info h hi hj hd hs
  have h₁ := h.tall
  have h₂ := h.narrow
  change readOff a w (point a w i j d s) = _
  rw [readOff,ha,hw]
  change (⟨a-(a-i),j-2*d+2*d,d,w-(w-s)⟩ : Quad) = _
  rw [show a-(a-i)=i by omega,show j-2*d+2*d=j by omega,show w-(w-s)=s by omega]

theorem display_inj (h : Fit a w z p Y₀) : Set.InjOn (display a w) (↑(board w Y₀)) := by
  intro i hi j hj he
  exact (read_display h hi).symm.trans ((congrArg _ he).trans (read_display h hj))

theorem board_inside (h : Fit a w z p Y₀) :
    (board w Y₀).image (display a w) ⊆ Hinge.pool a w z p := by
  intro x hx
  obtain ⟨⟨i,j,d,s⟩,hv,rfl⟩ := mem_image.mp hx
  obtain ⟨hi,hj,hd,hs⟩ := board_iff.mp hv
  obtain ⟨ha,hw,_⟩ := info h hi hj hd hs
  refine Hinge.inside.mpr ⟨ha.trans_le (Nat.sub_le ..),hw.trans_le (Nat.sub_le ..),?_,?_⟩
  · change d ≤ z
    have := h.third
    omega
  · change j-2*d+d ≤ p
    have := h.pair
    omega

theorem covered (h : Fit a w z p Y₀) (hx : x ∈ Hinge.pool a w z p)
    (hh : a-x.degree+(x 2+2*x 3)<Y₀) : x ∈ (board w Y₀).image (display a w) := by
  obtain ⟨ha,hw,_⟩ := Hinge.inside.mp hx
  have h₁ := h.tall
  have h₂ := h.narrow
  rw [ord_eq] at hw
  refine mem_image.mpr ⟨readOff a w x,?_,?_⟩
  · rw [readOff,board_iff,ord_eq]
    omega
  simp only [readOff,display,point]
  rw [deg_eq,ord_eq]
  rw [deg_eq] at ha hh
  have he : vec (x 0) (x 1) (x 2) (x 3) = x := by
    ext t
    fin_cases t <;> rfl
  refine Eq.trans ?_ he
  congr 1 <;> omega

theorem kept_iff (h : Fit a w z p Y₀) (hi : i < Y₀) (hj : j < Y₀-i)
    (hd : d < j/2+1) (hs : s < w+d-2*j+1) :
    point a w i j d s ∈ tiles a w z p (a+w-Y₀) ↔ Y₀-i-j ≤ s := by
  have hv : point a w i j d s ∈ Hinge.pool a w z p :=
    board_inside h (mem_image.mpr ⟨⟨i,j,d,s⟩,board_iff.mpr ⟨hi,hj,hd,hs⟩,rfl⟩)
  obtain ⟨h₁,h₂,h₃⟩ := info h hi hj hd hs
  rw [tiles,mem_filter,and_iff_right hv,slope_eq,h₁,h₃]
  have := h.tall
  have := h.narrow
  omega

end FS16Aster71.Bevel
end
end
end
