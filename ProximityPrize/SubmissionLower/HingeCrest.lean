import ProximityPrize.SubmissionLower.CroppedFee
import ProximityPrize.SubmissionLower.HingeFrame
import ProximityPrize.SubmissionLower.JointReduce
set_option linter.all false
set_option Elab.async false

section AgMerge_CroppedDifference
/-! Compare two correction terms before taking an upper bound. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace Aster71.Trim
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

def testStepPre (pA pB : TrimPre) (k m e δ j : ℕ) : Bool :=
  match pA, pB with
  | ⟨a, w, _, nA, aSubA, Km0A, Km1A, KKn0A⟩, ⟨a', w', _, nB, aSubB, Km0B, Km1B, KKn0B⟩ =>
    let v := m - e * j
    let z := m - (e + 1) * j
    Nat.ble (4 * w) (3 * v) && Nat.ble (3 * w) (2 * v + k) &&
    Nat.ble (4 * w') (3 * z) && Nat.ble (3 * w') (2 * z + (k - 2)) &&
    let f1 := costFast a w v + (v * Km0A + Km1A)
    let f2 := costFast aSubA nA v + KKn0A
    let g1 := costFast a' w' z + (z * Km0B + Km1B)
    let g2 := costFast aSubB nB z + KKn0B
    Nat.ble (f1 + g2 + changeFee nA nB (arg w v a k) (arg w' z a' (k - 2))) (g1 + f2 + δ)

def testStep (a w k b u m e δ j : ℕ) : Bool :=
  Nat.ble (2 * w) a && Nat.ble (3 * (k + 1)) w &&
  Nat.ble (2 * (w - u)) (a - b) && Nat.ble (3 * (k - 2 + 1)) (w - u) &&
  Nat.ble (w - u - 3 * (k - 2 + 1)) (w - 3 * (k + 1)) &&
  testStepPre (makeTrimPre a w k) (makeTrimPre (a - b) (w - u) (k - 2)) k m e δ j

theorem testStepPre_imp {m e δ u : ℕ}
    (ha : 2 * w ≤ a) (hb : 3 * (k + 1) ≤ w)
    (hi : 2 * (w - u) ≤ a - b) (hj : 3 * (k - 2 + 1) ≤ w - u)
    (hr : w - u - 3 * (k - 2 + 1) ≤ w - 3 * (k + 1))
    (h : testStepPre (makeTrimPre a w k) (makeTrimPre (a - b) (w - u) (k - 2)) k m e δ j = true) :
    testStep a w k b u m e δ j = true := by
  unfold testStep
  simp only [Bool.and_eq_true, Nat.ble_eq]
  exact ⟨⟨⟨⟨⟨ha, hb⟩, hi⟩, hj⟩, hr⟩, h⟩

theorem checked_step {m e δ u : ℕ} (h : testStep a w k b u m e δ j = true) :
    cost a w k (m-e*j) ≤ δ + cost (a-b) (w-u) (k-2) (m-(e+1)*j) := by
  unfold testStep testStepPre makeTrimPre at h
  dsimp only at h
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨ha, hb⟩, hi⟩, hj⟩, hr⟩, ⟨⟨⟨hc, hd⟩, hl⟩, hn⟩, hle⟩ := h
  have h₁ := price_eq ha hb hc hd
  have h₂ := price_eq hi hj hl hn
  have h₃ := change_bound (x:=arg w (m-e*j) a k)
    (y:=arg (w-u) (m-(e+1)*j) (a-b) (k-2)) hr (Nat.sub_le k 2)
  have hf := trimPiecesPre_eq a w k (m-e*j)
  have hg := trimPiecesPre_eq (a-b) (w-u) (k-2) (m-(e+1)*j)
  simp only [trimPiecesPre, makeTrimPre] at hf hg
  unfold errorFix at h₁ h₂
  omega

end Aster71.Trim
end AgMerge_CroppedDifference

section AgMerge_HingeFaces
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 12000
namespace Aster71.Hinge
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

end Aster71.Hinge
end AgMerge_HingeFaces

section AgMerge_HingeStack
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

structure HingeSide where
  a : ℕ
  w : ℕ
  n : ℕ
  aSub : ℕ
  C2 : ℕ
  C1 : ℕ
  C0 : ℕ
  D2 : ℕ
  D1 : ℕ
  D0 : ℕ

def makeSide (a w k p : ℕ) : HingeSide :=
  let K := k + 1
  let n := w - 3 * K
  let t := Biv.momentN 0 n
  let m1 := Biv.momentN 1 n
  match Nat.ble (2 * (p + 1)) w with
  | true =>
    let r := w - 2 * (p + 1)
    let aa := (r + 2) * (r + 4)
    let u := w % 2
    let P2 := aa * (40 * r + 60)
    let P1 := aa * (10 * r * r + 60 * r + 60) + u * 60 * w
    let P0 := aa * (28 * r * r * r + 97 * r * r + 20 * r * w * w + 54 * r + 30 * w * w)
    let N2 := u * 60
    let N1 := aa * (40 * r * w + 60 * w) + u * 30
    let N0 := aa * (30 * r * r * w + 60 * r * w) + u * 15 * (2 * w * w + 6 * w + 3)
    ⟨a, w, n, a - K, N2, 960 * K * t + N1, 960 * K * m1 + N0, P2, P1, 960 * K * ((K + n) * t) + P0⟩
  | false =>
    ⟨a, w, n, a - K, 0, 960 * K * t, 960 * K * m1, 0, 0, 960 * K * ((K + n) * t)⟩

def evalSide (s : HingeSide) (m : ℕ) : ℕ × ℕ :=
  match s with
  | ⟨a, w, n, aSub, C2, C1, C0, D2, D1, D0⟩ =>
    (960 * Biv.costFast a w m + (C2 * m + C1) * m + C0,
     960 * Biv.costFast aSub n m + (D2 * m + D1) * m + D0)

theorem evalSide_value (hp : 2 * p ≤ w) (m : ℕ) :
    ((evalSide (makeSide a w k p) m).1 : ℤ) - (evalSide (makeSide a w k p) m).2 =
    80 * value a w k p m := by
  have h80 : 80 * rebate w p m = residualFee w p m := by
    have h : 80 * refund w p m = atEnd w p (antiderivative w m) := by
      exact boundary (fun P R => stepPoly m P R) _ _ (by
        intro P R he
        rw [he]
        push_cast
        unfold stepPoly antiderivative
        ring) hp
    rw [← rebate_eq hp, ← residualFee_eq hp] at h
    exact h
  have hdiff :
      ((evalSide (makeSide a w k p) m).1 : ℤ) - (evalSide (makeSide a w k p) m).2 =
      960 * Trim.price a w k m - residualFee w p m := by
    unfold evalSide makeSide Trim.price residualFee
    dsimp only
    by_cases h : 2 * (p + 1) ≤ w
    · rw [Nat.ble_eq.mpr h, if_pos h]
      dsimp only
      push_cast
      ring
    · have hf : Nat.ble (2 * (p + 1)) w = false := by
        cases hq : Nat.ble (2 * (p + 1)) w
        · rfl
        · exact absurd (Nat.ble_eq.mp hq) h
      rw [hf, if_neg h]
      dsimp only
      push_cast
      ring
  unfold value
  omega

structure HingePre where
  sA : HingeSide
  sB : HingeSide
  k : ℕ
  p : ℕ
  b : ℕ
  r : ℕ
  rowsWP : ℕ
  triWP : ℕ
  staticOK : Bool

def makeHingePre (a w k p b r : ℕ) : HingePre :=
  let a' := a - b
  let w' := w - 6
  let k' := k - 2
  let p' := p - r
  let ok :=
    Nat.ble (2 * w) a && decide (3*(k+1)≤w ∧ k+2≤p ∧ 2*w≤5*p+4) && Nat.ble (2 * p) w && Nat.ble w (2 * p + k) &&
    Nat.ble (2 * w') a' && decide (3*(k'+1)≤w' ∧ k'+2≤p' ∧ 2*w'≤5*p'+4) && Nat.ble (2 * p') w' && Nat.ble w' (2 * p' + k') &&
    Nat.ble b a && Nat.ble 2 k && Nat.ble 3 p && Nat.ble (2 * (p + 1)) w && (Nat.beq r 2 || Nat.beq r 3)
  ⟨makeSide a w k p, makeSide a' w' k' p', k, p, b, r, rows w p,
   match Nat.beq r 2 with | true => tri (w - 2 * (p + 1) + 1) | false => 0, ok⟩

def approvedPre (hp : HingePre) (m δ j : ℕ) : Bool :=
  match hp with
  | ⟨sA, sB, k, p, b, r, rowsWP, triWP, _⟩ =>
    let m' := m - j
    Nat.ble j m &&
    Nat.ble (3 * sA.w) (2 * m) && Nat.ble m sA.a &&
    Nat.ble (3 * sB.w) (2 * m') && Nat.ble m' sB.a &&
    match evalSide sA m, evalSide sB m' with
    | (f1, f2), (g1, g2) =>
      let v := m + sA.w - (sA.a + p + 1)
      let pen := Trim.changeFee sA.n sB.n (Trim.arg sA.w m sA.a k) (Trim.arg sB.w m' sB.a (k - 2))
      let bt := rowsWP * (v * (j + 3 - b)) + (match Nat.beq r 2 with | true => triWP * tri (v - 1) | false => 0)
      Nat.ble (f1 + g2 + 960 * (pen + bt)) (g1 + f2 + 960 * δ)

theorem approvedPre_sound (hs : (makeHingePre a w k p b r).staticOK = true)
    (h : approvedPre (makeHingePre a w k p b r) m δ j = true) :
    approved a w k p b r m δ j = true := by
  unfold makeHingePre at hs
  dsimp only at hs
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq, decide_eq_true_eq] at hs
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩ := hs
  unfold approvedPre makeHingePre at h
  dsimp only at h
  have haA : (makeSide a w k p).a = a := by unfold makeSide; cases Nat.ble (2*(p+1)) w <;> rfl
  have hwA : (makeSide a w k p).w = w := by unfold makeSide; cases Nat.ble (2*(p+1)) w <;> rfl
  have hnA : (makeSide a w k p).n = w - 3 * (k + 1) := by unfold makeSide; cases Nat.ble (2*(p+1)) w <;> rfl
  have haB : (makeSide (a-b) (w-6) (k-2) (p-r)).a = a - b := by unfold makeSide; cases Nat.ble (2*(p-r+1)) (w-6) <;> rfl
  have hwB : (makeSide (a-b) (w-6) (k-2) (p-r)).w = w - 6 := by unfold makeSide; cases Nat.ble (2*(p-r+1)) (w-6) <;> rfl
  have hnB : (makeSide (a-b) (w-6) (k-2) (p-r)).n = w - 6 - 3 * (k - 2 + 1) := by unfold makeSide; cases Nat.ble (2*(p-r+1)) (w-6) <;> rfl
  rw [haA, hwA, hnA, haB, hwB, hnB] at h
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨hj, hm1⟩, hm2⟩, hm3⟩, hm4⟩, hle⟩ := h
  have hvA := evalSide_value (a:=a) (k:=k) h3 m
  have hvB := evalSide_value (a:=a-b) (k:=k-2) h7 (m-j)
  have hleZ : ((evalSide (makeSide a w k p) m).1 : ℤ) +
      (evalSide (makeSide (a - b) (w - 6) (k - 2) (p - r)) (m - j)).2 +
      960 * (↑(penalty a w k m b j) + ↑(budgetTail a w p m b r j)) ≤
      (evalSide (makeSide (a - b) (w - 6) (k - 2) (p - r)) (m - j)).1 +
      (evalSide (makeSide a w k p) m).2 + 960 * (δ : ℤ) := by
    have h0 := Int.ofNat_le.mpr hle
    rcases h13 with rfl | rfl <;>
    · simp only [Nat.beq, ↓reduceIte] at h0
      simp only [penalty, Trim.changeFee, budgetTail, peak, rows_eq h3, tri_eq] at h0 ⊢
      push_cast at h0 ⊢
      omega
  unfold approved allowed
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨h1, hm1, hm2, h2, h3, h4⟩, ⟨h5, hm3, hm4, h6, h7, h8⟩⟩,
    h9, hj, h10, h11, h12, h13, ?_⟩
  omega
end Aster71.Hinge
end HingePay
end AgMerge_HingeStack

set_option autoImplicit false

section HingeCrest
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Aster71.Hinge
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
end Aster71.Hinge
end HingeCrest

section HingePool
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace Aster71.Hinge
open Finset Contact Koala73.Geometry Koala73.Geometry.Halyard71 Koala73.Loom Koala73.Pivot7101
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
end Aster71.Hinge
end HingePool

section HingeBalance
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Aster71.Hinge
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

end Aster71.Hinge
end HingeBalance
