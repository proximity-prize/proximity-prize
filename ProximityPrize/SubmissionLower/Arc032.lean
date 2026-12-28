-- Optimized pure-Nat kernel evaluators over iwantaname21's 71.12 submission be9d010b
-- (commit 31573dfd5); all mathematical definitions and exported theorems preserved.
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Arc031
set_option linter.all false
set_option Elab.async false
section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/- AsterFloorCount71 -/
section
/-! Exact occupancy with a prescribed number of initial rows at the unshifted rate. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
variable {a b u v i j m n l r t z s y w d c : ℕ} {W V : Trial}

/-- Evaluate a long prefix in residue classes, by the same quartic
formula as for the tail. Keep direct addition on short prefixes. -/
def headI (a w b u z : ℕ) : PairN :=
  cond (Nat.ble z 24) (totalN (fun i => debitI a w ((i + 1) * b) ((i + 1) * u)) z)
    (tailI a w b u z)

theorem headI_eq (hb : 0 < b) (hu : 0 < u) (a w z : ℕ) :
    amt (headI a w b u z) =
    ∑ i ∈ range z, amt (debitI a w ((i+1)*b) ((i+1)*u)) := by
  unfold headI
  cases Nat.ble z 24
  · rw [cond_false, tailI_eq hb hu, mul_sum]
    exact sum_congr rfl (fun _ _ => (debitI_eq ..).symm)
  · rw [cond_true]; exact amt_total _ _

def floorN (a w b u r t z : ℕ) : PairN :=
  plusN (headI a w b u z)
    (tailI (a-z*b) (w-z*u) (b+r) (u+t) (a-z))

def occI (a w b u r t z : ℕ) :=
  let x := floorN a w b u r t z
  (x.1-x.2)/864

theorem roomAt_tail (ha : z*b ≤ a) (hw : z*u ≤ w) (r t i : ℕ) :
    roomAt a w b u r t z (z+i+1) =
      debit (a-z*b) (w-z*u) ((i+1)*(b+r)) ((i+1)*(u+t)) := by
  rw [roomAt,show z+i+1-z=i+1 by omega,
    show (i+1)*r+(z+i+1)*b=z*b+(i+1)*(b+r) by ring,
    show (i+1)*t+(z+i+1)*u=z*u+(i+1)*(u+t) by ring]
  unfold debit
  simp only [show z*b+(i+1)*(b+r) ≤ a ↔ (i+1)*(b+r) ≤ a-z*b by omega,
    show z*u+(i+1)*(u+t) ≤ w ↔ (i+1)*(u+t) ≤ w-z*u by omega,
    Nat.sub_add_eq]

theorem floorN_eq (hb : 0 < b) (hu : 0 < u) (ha : z*b ≤ a) (hw : z*u ≤ w) (r t : ℕ) :
    amt (floorN a w b u r t z) = 864*occupancy a w b u r t z a := by
  have hz := (Nat.le_mul_of_pos_right z hb).trans ha
  have he : ∀ f : ℕ → ℕ,∑ i ∈ range a,f i = (∑ i ∈ range z,f i)+
      ∑ j ∈ range (a-z),f (z+j) := fun f => by
    rw [←sum_range_add,Nat.add_sub_of_le hz]
  rw [floorN,amt_plus,headI_eq hb hu,tailI_eq (by omega) (by omega),occupancy,he]
  simp only [Nat.cast_add,Nat.cast_sum,mul_add,roomAt_tail ha hw]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [debitI_eq,roomAt,Nat.sub_eq_zero_of_le (show i+1 ≤ z from hi)]
  simp

theorem occI_eq (hb : 0 < b) (hu : 0 < u) (ha : z*b ≤ a) (hw : z*u ≤ w) (r t : ℕ) :
    occI a w b u r t z = occupancy a w b u r t z a := by
  have he := floorN_eq hb hu ha hw r t
  unfold amt at he
  unfold occI
  dsimp only
  omega

end Aster71.Tests
end
end

/- AsterPowerCount71 -/
section
/-! Five evaluations suffice for each truncated cubic or quartic cost. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
variable {a b u v i j m n l r t z s y w d c : ℕ} {W V : Trial}

variable {k : ℕ}

/-- Sum a positive part by telescoping two natural polynomials. The last
argument of each polynomial stays nonnegative, including the zero term. -/
private theorem sum_endpoints (P Q : ℕ → ℕ) (d : ℕ) (hd : 0 < d) (hk : 0 < k)
    (z n m : ℕ) (hm : 0 < m)
    (step : ∀ x, P (x+k) + Q x = Q (x+k) + P x + d*x^m) :
    (P (z+k) + Q (z+k-min n (z/k+1)*k) -
        (Q (z+k) + P (z+k-min n (z/k+1)*k))) / d =
      ∑ i ∈ range n,(z-i*k)^m := by
  have total (l : ℕ) (hl : l ≤ z/k+1) :
      P (z+k) + Q (z+k-l*k) =
        Q (z+k) + P (z+k-l*k) + d*(∑ i ∈ range l,(z-i*k)^m) := by
    induction l with
    | zero => simp [add_comm]
    | succ l ih =>
      have he := ih (by omega)
      have hz : l*k ≤ z := (Nat.le_div_iff_mul_le hk).mp (by omega)
      have hb := step (z-l*k)
      rw [show z+k-l*k=z-l*k+k by omega] at he
      rw [show z+k-(l+1)*k=z-l*k by rw [Nat.add_mul,one_mul]; omega,
          sum_range_succ, Nat.mul_add]
      omega
  have hh := total (min n (z/k+1)) (min_le_right ..)
  rw [hh,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ hd]
  refine sum_subset (range_mono (min_le_left ..)) fun i hi hn => ?_
  rw [mem_range] at hi hn
  have hx : z < i*k := by
    rw [← not_le, ← Nat.le_div_iff_mul_le hk]
    omega
  rw [Nat.sub_eq_zero_of_le hx.le, zero_pow hm.ne']

def fourthPos (k x : ℕ) := 6*x^5+10*k^2*x^3
def fourthNeg (k x : ℕ) := 15*k*x^4+k^4*x
def thirdPos (k x : ℕ) := x^4+k^2*x^2
def thirdNeg (k x : ℕ) := 2*k*x^3

def power4 (z k n : ℕ) : ℕ :=
  let x := z + k
  let lim := z / k + 1
  let steps := natMin n lim
  let y := x - steps * k
  let x2 := x * x
  let y2 := y * y
  let k2 := k * k
  let k4 := k2 * k2
  let fpX := x * (6 * (x2 * x2) + 10 * k2 * x2)
  let fnX := 15 * k * (x2 * x2) + k4 * x
  let fpY := y * (6 * (y2 * y2) + 10 * k2 * y2)
  let fnY := 15 * k * (y2 * y2) + k4 * y
  (fpX + fnY - (fnX + fpY)) / (30 * k)

def power3 (z k n : ℕ) : ℕ :=
  let x := z + k
  let lim := z / k + 1
  let steps := natMin n lim
  let y := x - steps * k
  let x2 := x * x
  let y2 := y * y
  let k2 := k * k
  let tpX := x2 * (x2 + k2)
  let tnX := 2 * k * (x2 * x)
  let tpY := y2 * (y2 + k2)
  let tnY := 2 * k * (y2 * y)
  (tpX + tnY - (tnX + tpY)) / (4 * k)

theorem power4_eq (hk : 0 < k) (z n : ℕ) :
    power4 z k n = ∑ i ∈ range n, (z - i * k) ^ 4 := by
  have hfp (t : ℕ) : t * (6 * (t * t * (t * t)) + 10 * (k * k) * (t * t)) = fourthPos k t := by
    unfold fourthPos; ring
  have hfn (t : ℕ) : 15 * k * (t * t * (t * t)) + k * k * (k * k) * t = fourthNeg k t := by
    unfold fourthNeg; ring
  unfold power4; dsimp only; rw [natMin_eq, hfp, hfn, hfp, hfn]
  apply sum_endpoints _ _ _ (by omega) hk _ _ _ (by decide)
  intro x; unfold fourthPos fourthNeg; ring

theorem power3_eq (hk : 0 < k) (z n : ℕ) :
    power3 z k n = ∑ i ∈ range n, (z - i * k) ^ 3 := by
  have htp (t : ℕ) : t * t * (t * t + k * k) = thirdPos k t := by
    unfold thirdPos; ring
  have htn (t : ℕ) : 2 * k * (t * t * t) = thirdNeg k t := by
    unfold thirdNeg; ring
  unfold power3; dsimp only; rw [natMin_eq, htp, htn, htp, htn]
  apply sum_endpoints _ _ _ (by omega) hk _ _ _ (by decide)
  intro x; unfold thirdPos thirdNeg; ring

def powerI (z k n m : ℕ) :=
  cond (Nat.beq m 4 && Nat.blt 0 k) (power4 z k n)
    (cond (Nat.beq m 3 && Nat.blt 0 k) (power3 z k n)
      (let g := series (natMin n (z / k + 1)) (fun i => ((z - i * k) ^ m, 0))
       g.1 - g.2))

theorem powerI_eq (hk : 0 < k) (hm : m = 3 ∨ m = 4) (z n : ℕ) :
    powerI z k n m = ∑ i ∈ range n, (z - i * k) ^ m := by
  have hkt : Nat.blt 0 k = true := by rw [Nat.blt_eq]; exact hk
  rcases hm with rfl | rfl
  · simp only [powerI, hkt, show Nat.beq 3 4 = false from rfl, show Nat.beq 3 3 = true from rfl,
      Bool.false_and, Bool.true_and, cond_false, cond_true]
    exact power3_eq hk z n
  · simp only [powerI, hkt, show Nat.beq 4 4 = true from rfl, Bool.true_and, cond_true]
    exact power4_eq hk z n

theorem powerI_score (hk : 0 < k) (hm : m=3 ∨ m=4) (z n : ℕ) :
    (powerI z k n m:ℚ) = powers z k n m := by
  rw [powerI_eq hk hm,powers,Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.cast_pow]
  by_cases h : i*k ≤ z
  · rw [Nat.cast_sub h,Nat.cast_mul,max_eq_right]
    exact sub_nonneg.mpr (by exact_mod_cast h)
  rw [Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero,max_eq_left]
  exact sub_nonpos.mpr (by exact_mod_cast (show z ≤ i*k by omega))

end Aster71.Tests
end
end

/- AsterPowerScale71 -/
section
/-! Clear the denominator of the translated quartic. This covers centers to the left of zero. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
variable {a b u v i j m n l r t z s y w d c : ℕ} {W V : Trial}

variable {f q k : ℕ}

theorem cast_pospart (a b : ℕ) :
    ((a-b:ℕ):ℚ) = max 0 ((a:ℚ)-b) := by
  by_cases he : b ≤ a
  · rw [Nat.cast_sub he,max_eq_right (sub_nonneg.mpr (by exact_mod_cast he))]
  rw [Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero,
    max_eq_left (sub_nonpos.mpr (by exact_mod_cast (show a ≤ b by omega)))]

theorem powerI_scale (hk : 0 < k) (hf : 0 < f) (z q n : ℕ) :
    (powerI (z*f-q) (k*f) n 4:ℚ) =
      powers (z-(q:ℚ)/f) k n 4 * (f:ℚ)^4 := by
  have hf' : (0:ℚ)<f := by exact_mod_cast hf
  rw [powerI_eq (Nat.mul_pos hk hf) (Or.inr rfl),powers,sum_mul,Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.cast_pow,←Nat.sub_add_eq,cast_pospart,←mul_pow,max_mul_of_nonneg _ _ hf'.le,
    zero_mul]
  push_cast
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ hf'.ne']
  congr 2
  ring

def normI (h : ℕ) := 17280 * (h * h)

theorem gross_score (hk : 0 < k) (h z n : ℕ) :
    gross h z k n = (powerI z k n 4:ℚ)/normI h := by
  rw [gross,←powerI_score hk (Or.inr rfl),normI]
  push_cast; ring

theorem gross_shift (hk : 0 < k) (hf : 0 < f) (h z q n : ℕ) :
    gross h (z-(q:ℚ)/(2*f)) k n =
      (powerI (z*(2*f)-q) (k*(2*f)) n 4:ℚ)/(normI h*(2*f:ℚ)^4) := by
  have hf' : (0:ℚ)<f := by exact_mod_cast hf
  rw [gross,powerI_scale hk (show 0<2*f by omega),normI]
  push_cast
  rw [mul_div_mul_right _ _ (by positivity : (2*(f:ℚ))^4 ≠ 0)]
  ring

end Aster71.Tests
end
end

/- AsterCostBand71 -/
section
/-! One-unit rounding brackets for the costs and centered costs. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
variable {a b u v i j m n l r t z s y w d c : ℕ} {W V : Trial}

variable {f q k h : ℕ}

def Step (n : ℕ) (x : ℚ) := (n:ℚ) ≤ x ∧ x ≤ (n:ℚ)+1

theorem band_div (a : ℕ) (hb : 0 < b) : Step (a/b) ((a:ℚ)/b) := by
  have hb' : (0:ℚ) < b := by exact_mod_cast hb
  constructor
  · rw [le_div_iff₀ hb']
    exact_mod_cast Nat.div_mul_le_self a b
  rw [div_le_iff₀ hb']
  have h₁ : a < (a/b+1)*b := by
    by_contra! hn
    have := (Nat.le_div_iff_mul_le hb).mpr hn
    omega
  exact_mod_cast h₁.le

def grossI (h z k n : ℕ) := power4 z k n / normI h

def rawI (h z k f q n : ℕ) :=
  power4 z k n * f / (normI h * q)

def centerI (h z k f q n : ℕ) :=
  let f2 := 2 * f
  power4 (z * f2 - q) (k * f2) n / (normI h * (16 * (f * f * f)) * q)

theorem normI_pos (hh : 0 < h) : 0 < normI h := by unfold normI; positivity

private theorem power4_eq_powerI (hk : 0 < k) (z n : ℕ) :
    power4 z k n = powerI z k n 4 := by
  rw [power4_eq hk, powerI_eq hk (Or.inr rfl)]

private theorem power3_eq_powerI (hk : 0 < k) (z n : ℕ) :
    power3 z k n = powerI z k n 3 := by
  rw [power3_eq hk, powerI_eq hk (Or.inl rfl)]

theorem grossI_ok (hh : 0 < h) (hk : 0 < k) (z n : ℕ) :
    Step (grossI h z k n) (gross h z k n) := by
  rw [grossI, power4_eq_powerI hk, gross_score hk]
  exact band_div _ (normI_pos hh)

theorem rawI_ok (hh : 0 < h) (hk : 0 < k) (hf : 0 < f) (hq : 0 < q) (z n : ℕ) :
    Step (rawI h z k f q n) (gross h z k n/((q:ℚ)/f)) := by
  rw [rawI, power4_eq_powerI hk, gross_score hk]
  rw [div_div_eq_mul_div,div_mul_eq_mul_div,div_div]
  have he := band_div (powerI z k n 4*f) (Nat.mul_pos (normI_pos hh) hq)
  simpa only [Nat.cast_mul] using he

theorem centerI_ok (hh : 0 < h) (hk : 0 < k) (hf : 0 < f) (hq : 0 < q) (z n : ℕ) :
    Step (centerI h z k f q n) (basic h z k ((q:ℚ)/f) n) := by
  rw [centerI, basic, div_div, show (q:ℚ)/(f*2)=(q:ℚ)/(2*f) by ring, gross_shift hk hf]
  have hx := normI_pos hh
  have hkf : 0 < k * (2 * f) := Nat.mul_pos hk (by omega)
  have hf' : (0 : ℚ) < f := by exact_mod_cast hf
  have hrew : ((powerI (z * (2 * f) - q) (k * (2 * f)) n 4 : ℚ) / (normI h * (2 * (f : ℚ)) ^ 4)) /
      ((q : ℚ) / f) =
      (power4 (z * (2 * f) - q) (k * (2 * f)) n : ℚ) /
        ((normI h * (16 * (f * f * f)) * q : ℕ) : ℚ) := by
    rw [power4_eq_powerI hkf]
    push_cast
    field_simp [hf'.ne']
    ring
  rw [hrew]
  exact band_div _ (by positivity)

end Aster71.Tests
end
end

/- AsterPay71 -/
section
/-! Reserve the rounded base payment, then spend the residual allowance on singular samples. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
variable {a b u v i j m n l r t z s y w d c : ℕ} {W V : Trial}

variable {A f κ k h : ℕ} {x : ℚ}

def premI (h z k n : ℕ) :=
  (z * power3 z k n - power4 z k n) / (4320 * k * (h * h)) + 1

theorem premI_ok (hh : 0 < h) (hk : 0 < k) (z n : ℕ) :
    premium h z k n ≤ premI h z k n := by
  have hden : 4320 * k * (h * h) = 6 * 720 * k * h ^ 2 := by ring
  have he := (band_div (z * powerI z k n 3 - powerI z k n 4)
    (show 0 < 6 * 720 * k * h ^ 2 by positivity)).2
  rw [premI, power3_eq_powerI hk, power4_eq_powerI hk, hden, Nat.cast_add, Nat.cast_one]
  refine le_trans ?_ he
  rw [premium, ← powerI_score hk (Or.inl rfl), ← powerI_score hk (Or.inr rfl),
    cast_pospart, Nat.cast_mul]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact div_le_div_of_nonneg_right (le_max_right ..) (by positivity)

def budget := 958046336881653099561

theorem budget_lt : (budget:ℚ) < longSum := by norm_num [budget,longSum]

def pay (A a κ d f : ℕ) := (budget-A-a-2)*d/(κ*f)

theorem pay_ok (hd : 0 < d) (hf : 0 < f) (ha : A+a+2 ≤ budget)
    (hx : Step a x) (κ : ℕ) :
    (A:ℚ)+x+κ*pay A a κ d f/((d:ℚ)/f) < longSum := by
  have hd' : (0:ℚ) < d := by exact_mod_cast hd
  have ht : pay A a κ d f*(κ*f) ≤ (budget-A-a-2)*d := Nat.div_mul_le_self ..
  have he : (pay A a κ d f:ℚ)*(κ*f) ≤ ((budget-A-a-2:ℕ):ℚ)*d := by exact_mod_cast ht
  have ht' : (κ:ℚ)*pay A a κ d f/((d:ℚ)/f) ≤ ((budget-A-a-2:ℕ):ℚ) := by
    rw [div_div_eq_mul_div,div_le_iff₀ hd']
    linarith only [he]
  have ha' : (A:ℚ)+a+2+((budget-A-a-2:ℕ):ℚ) = (budget:ℚ) := by
    exact_mod_cast (show A+a+2+(budget-A-a-2)=budget by omega)
  linarith only [ha',hx.2,ht',budget_lt]

end Aster71.Tests
end
end

/- AsterCenterCheck71 -/
section
/-! A single integer test covers either excess estimate from the centered quartic. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
variable {a b u v i j m n l r t z s y w d c : ℕ} {W V : Trial}

variable {A f κ k h p q : ℕ} {x y : ℚ}

def premiumOK (b p t q d : ℕ) :=
  p ≤ t ∨ p^2*q ≤ 4*b*t*d

instance : Decidable (premiumOK b p t q d) := by unfold premiumOK;infer_instance

theorem premiumOK.sound (ht : premiumOK b p t q d) (hf : 0 < f)
    (hp : x ≤ p) (hx : 0 ≤ x) (hb : Step b y) :
    x ≤ t ∨ x^2*((q:ℚ)/f) ≤ 4*y*t*((d:ℚ)/f) := by
  rcases ht with ht|ht
  · left;exact hp.trans (by exact_mod_cast ht)
  right
  rw [←mul_div_assoc,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have ht' : (p:ℚ)^2*q ≤ 4*(b:ℚ)*t*d := by exact_mod_cast ht
  exact (mul_le_mul_of_nonneg_right (sq_le_sq₀ hx (hx.trans hp) |>.mpr hp)
    (Nat.cast_nonneg q)).trans (ht'.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hb.1 (by norm_num)) (Nat.cast_nonneg t)) (Nat.cast_nonneg d)))

def centeredI (A h k c z d f κ n : ℕ) :=
  let g := k+c
  let q := c*f+d
  let b := centerI h z g f q n
  A+b+2 ≤ budget ∧ premiumOK b (premI h z g n) (pay A b κ d f) q d

instance : Decidable (centeredI A h k c z d f κ n) := by
  unfold centeredI;dsimp only;infer_instance

theorem add_ratio (hf : 0 < f) (c d : ℕ) :
    (((c*f+d:ℕ):ℚ)/f) = c+(d:ℚ)/f := by
  push_cast
  rw [add_div,mul_div_cancel_right₀ _ (by positivity)]

theorem centeredI.sound (hg : centeredI A h k c z d f κ n) (hh : 0 < h)
    (hk : 0 < k) (hd : 0 < d) (hf : 0 < f) (m : ℕ) :
    Valid h k c z ((d:ℚ)/f) n m A κ longSum := by
  obtain ⟨ha,hp⟩ := hg
  have hb := centerI_ok hh (show 0 < k+c by omega) hf (show 0 < c*f+d by omega) z n
  have ht := hp.sound hf (premI_ok hh (show 0 < k+c by omega) z n)
    (premium_pos (by positivity) z h n) hb
  rw [add_ratio hf,Nat.cast_add] at ht hb
  have hr : 0 < (d:ℚ)/f := by positivity
  intro J
  exact (centered_bound (Nat.cast_nonneg c) hr (by positivity : 0 < (h:ℚ)) (by positivity)
    (Nat.cast_nonneg _) ht m).valid hr (pay_ok hd hf ha hb κ)

end Aster71.Tests
end
end

/- AsterSplitTest71 -/
section
/-! Test a singular multiplicity directly, or pay for the entire tail with one comparison. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
variable {a b u v i j m n l r t z s y w d c : ℕ} {W V : Trial}

variable {A f κ k h p q e : ℕ} {x y : ℚ}

theorem surcharge (hx : Step u x) (hy : Step v y)
    (he : d*(u+1) ≤ d*(e*v)+p) :
    d*(x-e*y) ≤ (p:ℚ) := by
  have he' : (d:ℚ)*(u+1) ≤ d*(e*v)+p := by exact_mod_cast he
  have h₁ := mul_le_mul_of_nonneg_left hx.2 (Nat.cast_nonneg (α:=ℚ) d)
  have h₂ := mul_le_mul_of_nonneg_left hy.1 (show 0 ≤ (d:ℚ)*e by positivity)
  linarith only [he',h₁,h₂]

def insideI (a h k c z d f n t e : ℕ) :=
  d*(a+1) ≤ d*(e*rawI h z (k+e*c) f (c*f+e*d) n)+t*c*e*(e-1)*f

def outsideI (h k c z d f n t e : ℕ) :=
  d*(grossI h z (k+c) n+1) ≤
    d*grossI h z (k+e*c) n+t*c*(c*f+d)*e*(e-1)

instance : Decidable (insideI a h k c z d f n t e) := by unfold insideI;infer_instance
instance : Decidable (outsideI h k c z d f n t e) := by unfold outsideI;infer_instance

theorem insideI.sound (hg : insideI (rawI h z (k+c) f (c*f+d) n) h k c z d f n t e)
    (hh : 0 < h) (hk : 0 < k) (hd : 0 < d) (hf : 0 < f) (he : 2 ≤ e) :
    (d:ℚ)/f*(gross h z (k+c) n/(c+(d:ℚ)/f)-e*gross h z (k+e*c) n/(c+e*((d:ℚ)/f))) ≤
      (t:ℚ)*c*e*((e:ℚ)-1) := by
  have hi := surcharge (rawI_ok hh (show 0<k+c by omega) hf (show 0<c*f+d by omega) z n)
    (rawI_ok hh (show 0<k+e*c by omega) hf (show 0<c*f+e*d by positivity) z n)
    (d:=d) (e:=e) (p:=t*c*e*(e-1)*f) hg
  rw [add_ratio hf,add_ratio hf] at hi
  push_cast [Nat.cast_sub (show 1≤e by omega)] at hi
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  simpa only [←mul_div_assoc] using hi

theorem outsideI.sound (hg : outsideI h k c z d f n t e) (hh : 0 < h)
    (hk : 0 < k) (hf : 0 < f) (he : 2 ≤ e) :
    (d:ℚ)/f*(gross h z (k+c) n-gross h z (k+e*c) n) ≤
      (t:ℚ)*c*(c+(d:ℚ)/f)*e*((e:ℚ)-1) := by
  have hg' := hg
  unfold outsideI at hg'
  have hi := surcharge (grossI_ok hh (show 0<k+c by omega) z n)
    (grossI_ok hh (show 0<k+e*c by omega) z n)
    (d:=d) (e:=1) (p:=t*c*(c*f+d)*e*(e-1)) (by simpa using hg')
  push_cast [Nat.cast_sub (show 1≤e by omega)] at hi
  rw [one_mul] at hi
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  refine hi.trans_eq ?_
  have hf' : (0:ℚ) < f := by exact_mod_cast hf
  field_simp

end Aster71.Tests
end
end

/- AsterValidCheck71 -/
section
/-! Integer certificate for a full endpoint, with either centered or split bounds. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
variable {a b u v i j m n l r t z s y w d c : ℕ} {W V : Trial}

variable {A f κ k h : ℕ}

def splitI (A h k c z d f κ n m l : ℕ) :=
  let b := rawI h z (k+c) f (c*f+d) n
  let t := pay A b κ d f
  0 < c ∧ 2 ≤ m ∧ A+b+2 ≤ budget ∧
    check (fun i => decide (insideI b h k c z d f n t (i+2))) (m-2) = true ∧
    (m ≤ l → outsideI h k c z d f n t m)

instance : Decidable (splitI A h k c z d f κ n m l) := by unfold splitI;dsimp only;infer_instance

theorem splitI.sound (hg : splitI A h k c z d f κ n m l) (hh : 0 < h)
    (hk : 0 < k) (hd : 0 < d) (hf : 0 < f) :
    Valid h k c z ((d:ℚ)/f) n l A κ longSum := by
  obtain ⟨hc,hm,ha,hi,ho⟩ := hg
  have hb := rawI_ok hh (show 0<k+c by omega) hf (show 0<c*f+d by omega) z n
  rw [add_ratio hf,Nat.cast_add] at hb
  have hr : 0 < (d:ℚ)/f := by positivity
  intro J
  refine (split_bound (by positivity : (0:ℚ)<c) hr (by positivity : (0:ℚ)<h) hm
    (Nat.cast_nonneg (pay A (rawI h z (k+c) f (c*f+d) n) κ d f))
    ?_ ?_).valid hr (pay_ok hd hf ha hb κ)
  · intro e he he'
    obtain ⟨i,rfl⟩ : ∃ i,e=i+2 := ⟨e-2,by omega⟩
    exact insideI.sound (of_decide_eq_true (checked hi (show i<m-2 by omega))) hh hk hd hf he
  exact fun hm' => (ho hm').sound hh hk hf hm

def validI (A h k c z d f κ n l j : ℕ) :=
  0 < h ∧ 0 < k ∧ 0 < d ∧ 0 < f ∧
    (if j ≤ 2 then centeredI A h k c z d f κ n else splitI A h k c z d f κ n (j-2) l)

instance : Decidable (validI A h k c z d f κ n l j) := by unfold validI;infer_instance

theorem validI.sound (hg : validI A h k c z d f κ n l j) :
    Valid h k c z ((d:ℚ)/f) n l A κ longSum := by
  obtain ⟨hh,hk,hd,hf,he⟩ := hg
  split at he
  · exact centeredI.sound he hh hk hd hf l
  exact splitI.sound he hh hk hd hf

end Aster71.Tests
end
end

/- AsterErrorBound71 -/
section
/-! Clearing the two denominators in the common endpoint error margin. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
variable {a b u v i j m n l r t z s y w d c : ℕ} {W V : Trial}

variable {f κ p q ε : ℕ}

theorem density_eq (n f : ℕ) : density f n = (↑(720*n:ℕ):ℚ)/f := by
  rw [density,div_mul_eq_mul_div,Nat.cast_mul,Nat.cast_ofNat]

theorem marginI (hf : 0 < f) (hq : 0 < q)
    (hh : 117300*y*p*(2*(720*n)+κ*f) ≤ ε^2*f*(q*2*f)) :
    117300*(y:ℚ)*(p/q)*min (density f n+κ/2) (2*density f n+κ/6) ≤ (ε:ℚ)^2*f := by
  have he : 117300*(y:ℚ)*p*(2*(720*n)+κ*f) ≤ (ε:ℚ)^2*f*(q*2*f) := by exact_mod_cast hh
  have hf' : (0:ℚ) < f := by exact_mod_cast hf
  have hq' : (0:ℚ) < q := by exact_mod_cast hq
  refine le_trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)) ?_
  rw [density_eq,Nat.cast_mul,Nat.cast_ofNat]
  field_simp
  linarith only [he]

theorem horizontalI (hq : 0 < q) (hh : 144503*20*q ≤ p*s) :
    ((144500+3:ℕ):ℚ)*20 ≤ (p:ℚ)/q*s := by
  have hq' : (0:ℚ) < q := by exact_mod_cast hq
  rw [div_mul_eq_mul_div,le_div_iff₀ hq']
  exact_mod_cast hh

theorem verticalI (hq : 0 < q) (hh : 63003*q ≤ p*v) :
    ((63000+3:ℕ):ℚ) ≤ (p:ℚ)/q*v := by
  have hq' : (0:ℚ) < q := by exact_mod_cast hq
  rw [div_mul_eq_mul_div,le_div_iff₀ hq']
  exact_mod_cast hh

end Aster71.Tests
end
end

/- AsterGateCheck71 -/
section
/-! Endpoint test using only natural operations. The occupation and all row payments are evaluated internally. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
variable {a b u v i j m n l r t z s y w d c : ℕ} {W V : Trial}

variable {f κ p q ε : ℕ}

variable {L₀ : ℕ}

def gateI (b u r t z n m L₀ s f κ ε p q j : ℕ) :=
  let k := mv b u s b u
  let c := mv b u s r t
  let y := mv b u s 144503 63003
  0 < b ∧ 0 < u ∧ z*b ≤ 144500 ∧ z*u ≤ 63000 ∧
    33*vRate u ≤ s ∧ 40*b ≤ s+40 ∧ k ≤ κ ∧
    0 < q ∧ 144503*20*q ≤ p*s ∧ 63003*q ≤ p*vRate u ∧
    117300*y*p*(2*(720*n)+κ*f) ≤ ε^2*f*(q*2*f) ∧
    validI (occI 144500 63000 b u r t z) (hv b u s) k c (y+ε+z*c) (720*n) f κ (depthBound 144500 r z L₀) m j

instance : Decidable (gateI b u r t z n m L₀ s f κ ε p q j) := by
  unfold gateI;dsimp only;infer_instance

theorem gateI.sound (hg : gateI b u r t z n m L₀ s f κ ε p q j) :
    Gate 144500 63000 b u r t z n m L₀ s f κ ε ((p:ℚ)/q) longSum := by
  obtain ⟨hb,hu,ha,hw,hs,hb',hk,hq,hh,ht,he,hg'⟩ := hg
  refine ⟨by exact_mod_cast hs,by exact_mod_cast hb',?_,?_,
    horizontalI hq hh,verticalI hq ht,?_,?_,le_rfl⟩
  · rw [←hv_eq hs]
    exact_mod_cast hg'.1
  · rw [←mv_eq hs]
    exact_mod_cast hk
  · rw [←mv_eq hs]
    exact marginI hg'.2.2.2.1 hq he
  rw [←hv_eq hs,←mv_eq hs,←mv_eq hs,←mv_eq hs,density_eq,
    ←occI_eq hb hu ha hw]
  have hh' : Valid (hv b u s) (mv b u s b u) (mv b u s r t)
      (↑(mv b u s 144503 63003+ε+z*mv b u s r t:ℕ)) ((↑(720*n:ℕ):ℚ)/f)
      (depthBound 144500 r z L₀) m (occI 144500 63000 b u r t z) κ longSum := validI.sound hg'
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hh' ⊢
  intro J
  exact hh'

end Aster71.Tests
end
end

/- AsterWindowTest71 -/
section
/-! Width windows share an error radius and a singular budget. The short-scale test is needed at only the left endpoint. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
variable {a b u v i j m n l r t z s y w d c : ℕ} {W V : Trial}

structure Window where
  lo : ℕ
  hi : ℕ
  left : ℕ
  right : ℕ
  eps : ℕ
  first : ℕ
  last : ℕ

variable {D : Window} {f : ℕ}

def windowI (D : Window) (u r t z n f : ℕ) :=
  let κ := max (mv D.lo u D.left D.lo u) (mv D.hi u D.right D.hi u)
  let s := min D.left D.right
  let v := vRate u
  let p := max (144503*20*v) (63003*s)
  let q := s*v
  D.hi ≤ 229 ∧ 0 < D.eps ∧
    gateI D.lo u r t z n D.hi D.lo D.left f κ D.eps p q D.first ∧
    gateI D.hi u r t z n D.hi D.lo D.right f κ D.eps p q D.last

instance : Decidable (windowI D u r t z n f) := by
  unfold windowI;dsimp only;infer_instance

theorem windowI.sound (h : windowI D u r t z n f) (hu : 3 ≤ u) (hl : D.lo ≤ b) (hv : b ≤ D.hi) :
    Licensed 144500 63000 b u r t z n f longSum := by
  obtain ⟨ha,hb,h₁,h₂⟩ := h
  exact Licensed.between h₁.1 h₁.sound h₂.sound (by positivity) (by positivity) hu ha hl hv

/-- If the initial segment already exhausts a box, later
shifts have no effect on its occupancy. -/
theorem occupancy_unshifted {a w b u z : ℕ}
    (h : ¬ (z*b ≤ a ∧ z*u ≤ w)) (r t n : ℕ) :
    occupancy a w b u r t z n = occupancy a w b u 0 0 0 n := by
  refine sum_congr rfl fun i _ => ?_
  by_cases h₁ : i+1 ≤ z
  · simp [roomAt,Nat.sub_eq_zero_of_le h₁]
  have hb := Nat.mul_le_mul_right b (le_of_not_ge h₁)
  have hu := Nat.mul_le_mul_right u (le_of_not_ge h₁)
  have hp : ¬ ((i+1-z)*r+(i+1)*b ≤ a ∧ (i+1-z)*t+(i+1)*u ≤ w) := by omega
  have hq : ¬ ((i+1)*b ≤ a ∧ (i+1)*u ≤ w) := by omega
  unfold roomAt debit
  rw [if_neg hp]
  simp only [Nat.mul_zero,Nat.zero_add,if_neg hq]

private theorem cheapArc032 (l : ℕ) (hi : l*46307 < 16716185893380249392) : l*46313 < 16738904776322511996 := by
  have ha : l < 360986155297909 := by
    exact lt_of_not_ge (fun h => hi.not_ge ((show 16716185893380249392 ≤ 360986155297909*46307 by decide).trans (Nat.mul_le_mul_right _ h)))
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (show l ≤ 360986155297908 from Nat.le_of_lt_succ ha)) (by decide)

def light (l u r t z : ℕ) :=
  0 < l ∧ 0 < u ∧
    (if z*l ≤ 7619 ∧ z*u ≤ 3284 then occI 7619 3284 l u r t z
     else occI 7619 3284 l u 0 0 0)*46307 < 16716185893380249392

instance : Decidable (light l u r t z) := by unfold light;infer_instance

theorem light.sound (h : light l u r t z) (hl : l ≤ b) :
    (occupancy 7619 3284 b u r t z 7619:ℚ) < shortSum := by
  obtain ⟨hb,hu,hh⟩ := h
  replace hh := cheapArc032 _ hh
  refine lt_of_le_of_lt (Nat.cast_le.mpr (occupancy_width hl ..)) ?_
  split at hh
  · rename_i ha
    rw [←occI_eq hb hu ha.1 ha.2,shortSum,lt_div_iff₀ (by norm_num)]
    exact_mod_cast hh
  · rename_i ha
    rw [occupancy_unshifted ha,←occI_eq hb hu (by simp) (by simp),shortSum,
        lt_div_iff₀ (by norm_num)]
    exact_mod_cast hh


theorem fee_mono (h : b ≤ v) (u : ℕ) : fee b u b u ≤ fee v u v u := by
  unfold fee mv originRate
  dsimp only
  gcongr

end Aster71.Tests
end
end

/- AsterWindowRows71 -/
section
/-! Coverage of consecutive width windows for one index, in the original field or after conjugation. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
variable {a b u v i j m n l r t z s y w d c : ℕ} {W V : Trial}

variable {D : Window} {foreign : Bool} {L : List Window}

def prize (W : Trial) (foreign : Bool) (u : ℕ) := W.price (if foreign then 2*u else u)

def testI (W : Trial) (foreign : Bool) (u : ℕ) (D : Window) :=
  let n := prize W foreign u
  if foreign = true ∧ D.first=0 then Below D.hi u D.hi u n
  else if foreign = false ∧ light D.lo u W.r W.t W.z then
    windowI D u W.r W.t W.z n (tierFee u)
  else windowI D u W.r W.t W.z n (117300^2)

instance : Decidable (testI W foreign u D) := by unfold testI;dsimp only;infer_instance

def allowed (W : Trial) (foreign : Bool) (u b : ℕ) :=
  let n := prize W foreign u
  if foreign then discard b u < n ∨ Plain b u W.r W.t W.z n
  else Afford b u W.r W.t W.z n

theorem testI.sound (h : testI W foreign u D)
    (hu : 3 ≤ u) (hl : D.lo ≤ b) (hv : b ≤ D.hi) : allowed W foreign u b := by
  unfold testI at h
  dsimp only at h
  split at h
  · rename_i hh
    rw [allowed,hh.1]
    left
    exact Below.sound (lt_of_le_of_lt (fee_mono hv u) (by simpa [hh.1] using
      (show fee D.hi u D.hi u < 720*prize W foreign u from h)))
  split at h
  · rename_i hh
    rw [hh.1] at h ⊢
    exact Or.inr ⟨hh.2.sound hl,by exact h.sound hu hl hv⟩
  have he : Plain b u W.r W.t W.z (prize W foreign u) := by
    simpa only [Plain,Nat.cast_pow,Nat.cast_ofNat] using h.sound hu hl hv
  cases foreign
  · exact Or.inl he
  exact Or.inr he

/-! O(1) Faulhaber upper bound `occUpperCPS` for `occI` with exact fallback. -/

@[inline] def withAP (x0 d n : ℕ) (k : ℕ → ℕ → ℕ → ℕ → ℕ) : ℕ :=
  let m := n - 1
  let s1 := m * n / 2
  let s2 := m * n * (2 * m + 1) / 6
  let s3 := s1 * s1
  let s4 := s2 * (3 * m * n - 1) / 5
  let x2 := x0 * x0
  let x3 := x2 * x0
  let d2 := d * d
  let d3 := d2 * d
  k (x0 * n + d * s1)
    (x2 * n + 2 * x0 * d * s1 + d2 * s2)
    (x3 * n + 3 * x2 * d * s1 + 3 * x0 * d2 * s2 + d3 * s3)
    (x2 * x2 * n + 4 * x3 * d * s1 + 6 * x2 * d2 * s2 + 4 * x0 * d3 * s3 + d2 * d2 * s4)

def addClipUpper (kind a b p q n pos neg : ℕ) (k : ℕ → ℕ → ℕ) : ℕ :=
  let lo := enter a b p q
  let hi := leave a b p q n
  cond (Nat.ble hi lo) (k pos neg) (
    let len := hi - lo
    let x0 := cond (Nat.ble q p) (a + lo * p - (b + lo * q)) (a + (hi - 1) * p - (b + (hi - 1) * q))
    let d := cond (Nat.ble q p) (p - q) (q - p)
    withAP x0 d len fun X1 X2 X3 X4 =>
      cond (Nat.beq kind 1)
        (k (pos + 18 * X4 + 144 * X3 + 360 * X2 + 288 * X1 + 54 * len) neg)
        (cond (Nat.beq kind 2)
          (k (pos + 36 * X2 + 72 * X1) (neg + 9 * X4 + 18 * X3))
          (k (pos + 2 * X4 + 72 * X1 + 64 * len) (neg + 8 * X3 + 12 * X2))))

def addTailUpper (a w b u n pos neg : ℕ) (k : ℕ → ℕ → ℕ) : ℕ :=
  let len := natMin n (natMin (a / b) (w / u))
  cond (Nat.beq len 0) (k pos neg) (
    let aa := a - b
    let ww := w - u
    let m := len - 1
    let a0 := aa - m * b
    let w0 := ww - m * u
    let s1 := m * len / 2
    let s2 := m * len * (2 * m + 1) / 6
    let s3 := s1 * s1
    let s4 := s2 * (3 * m * len - 1) / 5
    let w02 := w0 * w0
    let w03 := w02 * w0
    let u2 := u * u
    let u3 := u2 * u
    let W1 := w0 * len + u * s1
    let W2 := w02 * len + 2 * w0 * u * s1 + u2 * s2
    let W3 := w03 * len + 3 * w02 * u * s1 + 3 * w0 * u2 * s2 + u3 * s3
    let W4 := w02 * w02 * len + 4 * w03 * u * s1 + 6 * w02 * u2 * s2 + 4 * w0 * u3 * s3 + u2 * u2 * s4
    let AW0 := a0 * len + b * s1
    let AW1 := a0 * W1 + b * (w0 * s1 + u * s2)
    let AW2 := a0 * W2 + b * (w02 * s1 + 2 * w0 * u * s2 + u2 * s3)
    let AW3 := a0 * W3 + b * (w03 * s1 + 3 * w02 * u * s2 + 3 * w0 * u2 * s3 + u3 * s4)
    let pos0 := pos + 24 * AW3 + 252 * AW2 + 792 * AW1 + 864 * AW0 + 478 * W1 + 864 * len
    let neg0 := neg + 11 * W4 + 94 * W3 + 132 * W2
    addClipUpper 1 ww (aa + 1) b u len pos0 neg0 fun pos1 neg1 =>
      addClipUpper 2 ww (2 * (aa + 1)) (2 * b) u len pos1 neg1 fun pos2 neg2 =>
        addClipUpper 3 ww (3 * (aa + 1)) (3 * b) u len pos2 neg2 k)

def occUpperCPS (a w b u r t z : ℕ) : ℕ :=
  addTailUpper a w b u z 0 0 fun p1 n1 =>
    addTailUpper (a - z * b) (w - z * u) (b + r) (u + t) (a - z) p1 n1 fun p2 n2 =>
      (p2 - n2) / 864

private theorem faul1_mul2 (m : ℕ) :
    2 * ∑ j ∈ range (m + 1), j = m * (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, Nat.mul_add, ih]; ring

private theorem faul1_eq (m : ℕ) :
    ∑ j ∈ range (m + 1), j = m * (m + 1) / 2 := by
  rw [← faul1_mul2 m, Nat.mul_div_cancel_left _ (by decide)]

private theorem faul2_mul6 (m : ℕ) :
    6 * ∑ j ∈ range (m + 1), j ^ 2 = m * (m + 1) * (2 * m + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, Nat.mul_add, ih]; ring

private theorem faul2_eq (m : ℕ) :
    ∑ j ∈ range (m + 1), j ^ 2 = m * (m + 1) * (2 * m + 1) / 6 := by
  rw [← faul2_mul6 m, Nat.mul_div_cancel_left _ (by decide)]

private theorem faul3_mul4 (m : ℕ) :
    4 * ∑ j ∈ range (m + 1), j ^ 3 = (m * (m + 1)) * (m * (m + 1)) := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, Nat.mul_add, ih]; ring

private theorem faul3_eq (m : ℕ) :
    ∑ j ∈ range (m + 1), j ^ 3 = (m * (m + 1) / 2) * (m * (m + 1) / 2) := by
  have h1 : 2 * (m * (m + 1) / 2) = m * (m + 1) := by rw [← faul1_eq m, faul1_mul2 m]
  have h4 := faul3_mul4 m
  have h4' : 4 * ((m * (m + 1) / 2) * (m * (m + 1) / 2)) = (m * (m + 1)) * (m * (m + 1)) := by
    calc 4 * ((m * (m + 1) / 2) * (m * (m + 1) / 2))
        = (2 * (m * (m + 1) / 2)) * (2 * (m * (m + 1) / 2)) := by ring
      _ = (m * (m + 1)) * (m * (m + 1)) := by rw [h1]
  omega

private theorem faul4_mul30 (t : ℕ) :
    (30 : ℤ) * ∑ j ∈ range (t + 1), (j : ℤ) ^ 4 =
      (t : ℤ) * (t + 1) * (2 * t + 1) * (3 * t * (t + 1) - 1) := by
  induction t with
  | zero => simp
  | succ t ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring

private theorem faul4_eq (m : ℕ) :
    ∑ j ∈ range (m + 1), j ^ 4 =
      (m * (m + 1) * (2 * m + 1) / 6) * (3 * m * (m + 1) - 1) / 5 := by
  cases m with
  | zero => simp
  | succ m =>
    have hge : 1 ≤ 3 * (m + 1) * (m + 1 + 1) := Nat.succ_le_of_lt (by positivity)
    have h2 : 6 * ((m + 1) * (m + 1 + 1) * (2 * (m + 1) + 1) / 6) =
        (m + 1) * (m + 1 + 1) * (2 * (m + 1) + 1) := by
      rw [← faul2_eq (m + 1), faul2_mul6 (m + 1)]
    have h30z := faul4_mul30 (m + 1)
    have h5 : 5 * ∑ j ∈ range (m + 1 + 1), j ^ 4 =
        ((m + 1) * (m + 1 + 1) * (2 * (m + 1) + 1) / 6) * (3 * (m + 1) * (m + 1 + 1) - 1) := by
      have hs2z : (6 : ℤ) * ((m + 1) * (m + 1 + 1) * (2 * (m + 1) + 1) / 6 : ℕ) =
          (m + 1 : ℤ) * (m + 1 + 1) * (2 * (m + 1) + 1) := by exact_mod_cast h2
      have hcast : (∑ j ∈ range (m + 1 + 1), j ^ 4 : ℕ) =
          (∑ j ∈ range (m + 1 + 1), (j : ℤ) ^ 4) := by push_cast; rfl
      have h5z : (30 : ℤ) * (∑ j ∈ range (m + 1 + 1), j ^ 4 : ℕ) =
          (6 : ℤ) * (((m + 1) * (m + 1 + 1) * (2 * (m + 1) + 1) / 6 : ℕ) *
            (3 * (m + 1) * (m + 1 + 1) - 1 : ℕ)) := by
        rw [hcast, h30z, Nat.cast_sub hge, ← mul_assoc, hs2z]
        push_cast; ring
      omega
    rw [← h5, Nat.mul_div_cancel_left _ (by decide)]

private theorem withAP_eq (x0 d m : ℕ) (k : ℕ → ℕ → ℕ → ℕ → ℕ) :
    withAP x0 d (m + 1) k =
      k (∑ j ∈ range (m + 1), (x0 + j * d))
        (∑ j ∈ range (m + 1), (x0 + j * d) ^ 2)
        (∑ j ∈ range (m + 1), (x0 + j * d) ^ 3)
        (∑ j ∈ range (m + 1), (x0 + j * d) ^ 4) := by
  unfold withAP; simp only [Nat.add_sub_cancel]
  have hs1 := (faul1_eq m).symm
  have hs2 := (faul2_eq m).symm
  have hs3 := (faul3_eq m).symm
  have hs4 := (faul4_eq m).symm
  have hc (c : ℕ) : c * (m + 1) = ∑ _j ∈ range (m + 1), c := by simp [mul_comm]
  congr 1
  · rw [hs1, hc x0]; simp only [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun j _ => by ring
  · rw [hs2, hs1, hc (x0 * x0)]; simp only [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun j _ => by ring
  · rw [hs3, hs2, hs1, hc (x0 * x0 * x0)]; simp only [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun j _ => by ring
  · rw [hs4, hs3, hs2, hs1, hc (x0 * x0 * (x0 * x0))]; simp only [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun j _ => by ring

private theorem grade_le (r : ℕ) :
    gradeA (r % 6) ≤ 864 ∧ gradeB (r % 6) ≤ 478 ∧ gradeC (r % 6) ≤ 864 := by
  have hr : r % 6 < 6 := Nat.mod_lt r (by decide)
  generalize r % 6 = t at hr
  interval_cases t <;> decide

private theorem coefD_le (r : ℕ) : coefD (r % 6) ≤ 64 := by
  have hr : r % 6 < 6 := Nat.mod_lt r (by decide)
  generalize r % 6 = t at hr
  interval_cases t <;> decide

private theorem sourceN_le (A W : ℕ) :
    amt (sourceN A W) ≤
      (24 * A * W ^ 3 + 252 * A * W ^ 2 + 792 * A * W + 864 * A + 478 * W + 864 : ℤ) -
      (11 * W ^ 4 + 94 * W ^ 3 + 132 * W ^ 2) := by
  rw [amt_source]
  obtain ⟨hA, hB, hC⟩ := grade_le W
  have hA' : (gradeA (W % 6) : ℤ) ≤ 864 := by exact_mod_cast hA
  have hB' : (gradeB (W % 6) : ℤ) ≤ 478 := by exact_mod_cast hB
  have hC' : (gradeC (W % 6) : ℤ) ≤ 864 := by exact_mod_cast hC
  have h1 : (A : ℤ) * (gradeA (W % 6) : ℤ) ≤ (A : ℤ) * 864 :=
    mul_le_mul_of_nonneg_left hA' (Nat.cast_nonneg A)
  have h2 : (W : ℤ) * (gradeB (W % 6) : ℤ) ≤ (W : ℤ) * 478 :=
    mul_le_mul_of_nonneg_left hB' (Nat.cast_nonneg W)
  linarith

private theorem adjOne_le (x : ℕ) :
    amt (adjOne x) ≤ (18 * (x : ℤ) ^ 4 + 144 * x ^ 3 + 360 * x ^ 2 + 288 * x + 54) := by
  rw [amt_one]
  have hm : ((x % 2 : ℕ) : ℤ) ≤ 1 := by exact_mod_cast (show x % 2 ≤ 1 by omega)
  have : 18 * (x : ℤ) * (x + 2) ^ 2 * (x + 4) =
      18 * (x : ℤ) ^ 4 + 144 * x ^ 3 + 360 * x ^ 2 + 288 * x := by ring
  linarith

private theorem neg_adjTwo_le (x : ℕ) :
    -amt (adjTwo x) ≤ (36 * (x : ℤ) ^ 2 + 72 * x) - (9 * x ^ 4 + 18 * x ^ 3) := by
  rw [amt_two]
  have hp : (0 : ℤ) ≤ 27 * (x % 2 : ℕ) * (1 + 2 * x) := by positivity
  have : 9 * (x : ℤ) * (x - 2) * (x + 2) ^ 2 =
      9 * (x : ℤ) ^ 4 + 18 * x ^ 3 - 36 * x ^ 2 - 72 * x := by ring
  linarith

private theorem adjThree_le (x : ℕ) :
    amt (adjThree x) ≤ (2 * (x : ℤ) ^ 4 + 72 * x + 64) - (8 * x ^ 3 + 12 * x ^ 2) := by
  rw [amt_three]
  have hD := coefD_le x
  have hm : (0 : ℤ) ≤ 32 * (x % 3 : ℕ) * x := by positivity
  linarith

private theorem addClipUpper_spec (kind a b p q n pos neg : ℕ) (k : ℕ → ℕ → ℕ)
    {x y : ℕ → ℕ} (hxy : ∀ i : ℕ, i < n → x i + (b + i * q) = y i + (a + i * p))
    (hk : kind = 1 ∨ kind = 2 ∨ kind = 3) :
    ∃ dp dn, addClipUpper kind a b p q n pos neg k = k (pos + dp) (neg + dn) ∧
      (kind = 1 → ∑ i ∈ range n, amt (adjust adjOne (x i) (y i)) ≤ (dp : ℤ) - dn) ∧
      (kind = 2 → -∑ i ∈ range n, amt (adjust adjTwo (x i) (y i)) ≤ (dp : ℤ) - dn) ∧
      (kind = 3 → ∑ i ∈ range n, amt (adjust adjThree (x i) (y i)) ≤ (dp : ℤ) - dn) := by
  unfold addClipUpper; dsimp only
  set lo := enter a b p q
  set hi := leave a b p q n
  have hc : ∀ i : ℕ, lo ≤ i → i < hi → i < n ∧ b + i * q ≤ a + i * p :=
    fun i h1 h2 => (clip a b p q i n).mp ⟨h1, h2⟩
  have hzero : ∀ (f : ℕ → PairN) (i : ℕ), i < n → ¬(lo ≤ i ∧ i < hi) →
      amt (adjust f (x i) (y i)) = 0 := by
    intro f i hn hni
    rw [clip] at hni
    have := hxy i hn
    rw [adjust, ble_false (by omega)]; rfl
  by_cases hle : hi ≤ lo
  · refine ⟨0, 0, by simp [Nat.ble_eq.mpr hle], ?_, ?_, ?_⟩ <;>
    · intro _
      have hz : ∀ f : ℕ → PairN, ∑ i ∈ range n, amt (adjust f (x i) (y i)) = 0 := fun f =>
        sum_eq_zero fun i hi' => hzero f i (mem_range.mp hi') (by omega)
      simp [hz]
  · rw [ble_false hle, cond_false]
    have hlt : lo < hi := by omega
    obtain ⟨m, hm⟩ : ∃ m, hi - lo = m + 1 := ⟨hi - lo - 1, by omega⟩
    rw [hm]
    have hsum_eq : ∀ f : ℕ → PairN,
        ∑ i ∈ range n, amt (adjust f (x i) (y i)) =
        ∑ i ∈ range (m + 1), amt (f (a + (lo + i) * p - (b + (lo + i) * q))) := by
      intro f
      rw [← sum_interval (hi := hi) (lo := lo) (fun i h1 h2 => (hc i h1 h2).1) (hzero f), hm]
      refine sum_congr rfl fun i hi' => ?_
      rw [mem_range] at hi'
      obtain ⟨hn, he⟩ := hc (lo + i) (by omega) (by omega)
      have hh := hxy (lo + i) hn
      rw [adjust, show Nat.ble (y (lo + i)) (x (lo + i)) = true from by rw [Nat.ble_eq]; omega,
        cond_true, show x (lo + i) - y (lo + i) = a + (lo + i) * p - (b + (lo + i) * q) by omega]
    set x0 := cond (Nat.ble q p) (a + lo * p - (b + lo * q)) (a + (hi - 1) * p - (b + (hi - 1) * q))
    set d := cond (Nat.ble q p) (p - q) (q - p)
    have hseq : ∀ f : ℕ → PairN,
        ∑ i ∈ range (m + 1), amt (f (a + (lo + i) * p - (b + (lo + i) * q))) =
        ∑ j ∈ range (m + 1), amt (f (x0 + j * d)) := by
      intro f
      by_cases hqp : q ≤ p
      · have hx0 : x0 = a + lo * p - (b + lo * q) := by simp [x0, Nat.ble_eq.mpr hqp]
        have hd : d = p - q := by simp [d, Nat.ble_eq.mpr hqp]
        refine sum_congr rfl fun j hj => ?_
        rw [mem_range] at hj
        have hlo := (hc lo le_rfl hlt).2
        have harg : a + (lo + j) * p - (b + (lo + j) * q) = x0 + j * d := by
          rw [hx0, hd]
          have h1 : j * q ≤ j * p := Nat.mul_le_mul_left j hqp
          have h2 : j * (p - q) = j * p - j * q := Nat.mul_sub_left_distrib j p q
          rw [Nat.add_mul, Nat.add_mul, h2]; omega
        rw [harg]
      · have hx0 : x0 = a + (hi - 1) * p - (b + (hi - 1) * q) := by simp [x0, ble_false hqp]
        have hd : d = q - p := by simp [d, ble_false hqp]
        rw [← sum_range_reflect (fun i => amt (f (a + (lo + i) * p - (b + (lo + i) * q)))) (m + 1)]
        refine sum_congr rfl fun j hj => ?_
        rw [mem_range] at hj
        have hhi := (hc (hi - 1) (by omega) (by omega)).2
        have hlo_eq : lo + (m + 1 - 1 - j) = hi - 1 - j := by omega
        have harg : a + (lo + (m + 1 - 1 - j)) * p - (b + (lo + (m + 1 - 1 - j)) * q) = x0 + j * d := by
          rw [hlo_eq, hx0, hd]
          have hjhi : j ≤ hi - 1 := by omega
          have h1 : j * p ≤ j * q := Nat.mul_le_mul_left j (by omega)
          have h2 : j * (q - p) = j * q - j * p := Nat.mul_sub_left_distrib j q p
          have h3 : (hi - 1 - j) * p + j * p = (hi - 1) * p := by rw [← Nat.add_mul, Nat.sub_add_cancel hjhi]
          have h4 : (hi - 1 - j) * q + j * q = (hi - 1) * q := by rw [← Nat.add_mul, Nat.sub_add_cancel hjhi]
          omega
        rw [harg]
    rw [withAP_eq x0 d m]
    set S1 : ℕ := ∑ j ∈ range (m + 1), (x0 + j * d)
    set S2 : ℕ := ∑ j ∈ range (m + 1), (x0 + j * d) ^ 2
    set S3 : ℕ := ∑ j ∈ range (m + 1), (x0 + j * d) ^ 3
    set S4 : ℕ := ∑ j ∈ range (m + 1), (x0 + j * d) ^ 4
    have hS1 : (∑ j ∈ range (m + 1), ((x0 + j * d : ℕ) : ℤ)) = (S1 : ℤ) := by
      simp only [S1, Nat.cast_sum]
    have hS2 : (∑ j ∈ range (m + 1), ((x0 + j * d : ℕ) : ℤ) ^ 2) = (S2 : ℤ) := by
      simp only [S2, Nat.cast_sum, Nat.cast_pow]
    have hS3 : (∑ j ∈ range (m + 1), ((x0 + j * d : ℕ) : ℤ) ^ 3) = (S3 : ℤ) := by
      simp only [S3, Nat.cast_sum, Nat.cast_pow]
    have hS4 : (∑ j ∈ range (m + 1), ((x0 + j * d : ℕ) : ℤ) ^ 4) = (S4 : ℤ) := by
      simp only [S4, Nat.cast_sum, Nat.cast_pow]
    rcases hk with rfl | rfl | rfl
    · refine ⟨18 * S4 + 144 * S3 + 360 * S2 + 288 * S1 + 54 * (m + 1), 0,
        by simp only [show Nat.beq 1 1 = true from rfl, cond_true]; congr 1; omega, ?_, by omega, by omega⟩
      intro _; rw [hsum_eq, hseq]
      calc ∑ j ∈ range (m + 1), amt (adjOne (x0 + j * d))
          ≤ ∑ j ∈ range (m + 1), (18 * ((x0 + j * d : ℕ) : ℤ) ^ 4 + 144 * ((x0 + j * d : ℕ) : ℤ) ^ 3 +
              360 * ((x0 + j * d : ℕ) : ℤ) ^ 2 + 288 * ((x0 + j * d : ℕ) : ℤ) + 54) :=
            sum_le_sum fun j _ => adjOne_le (x0 + j * d)
        _ = _ := by
            simp only [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul, hS1, hS2, hS3, hS4]
            push_cast; ring
    · refine ⟨36 * S2 + 72 * S1, 9 * S4 + 18 * S3,
        by simp only [show Nat.beq 2 1 = false from rfl, show Nat.beq 2 2 = true from rfl,
            cond_false, cond_true]; congr 1 <;> omega, by omega, ?_, by omega⟩
      intro _; rw [hsum_eq, hseq, ← sum_neg_distrib]
      calc ∑ j ∈ range (m + 1), -amt (adjTwo (x0 + j * d))
          ≤ ∑ j ∈ range (m + 1), ((36 * ((x0 + j * d : ℕ) : ℤ) ^ 2 + 72 * ((x0 + j * d : ℕ) : ℤ)) -
              (9 * ((x0 + j * d : ℕ) : ℤ) ^ 4 + 18 * ((x0 + j * d : ℕ) : ℤ) ^ 3)) :=
            sum_le_sum fun j _ => neg_adjTwo_le (x0 + j * d)
        _ = _ := by
            simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, hS1, hS2, hS3, hS4]
            push_cast; ring
    · refine ⟨2 * S4 + 72 * S1 + 64 * (m + 1), 8 * S3 + 12 * S2,
        by simp only [show Nat.beq 3 1 = false from rfl, show Nat.beq 3 2 = false from rfl,
            cond_false]; congr 1 <;> omega, by omega, by omega, ?_⟩
      intro _; rw [hsum_eq, hseq]
      calc ∑ j ∈ range (m + 1), amt (adjThree (x0 + j * d))
          ≤ ∑ j ∈ range (m + 1), ((2 * ((x0 + j * d : ℕ) : ℤ) ^ 4 + 72 * ((x0 + j * d : ℕ) : ℤ) + 64) -
              (8 * ((x0 + j * d : ℕ) : ℤ) ^ 3 + 12 * ((x0 + j * d : ℕ) : ℤ) ^ 2)) :=
            sum_le_sum fun j _ => adjThree_le (x0 + j * d)
        _ = _ := by
            simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul, hS1, hS2, hS3, hS4]
            push_cast; ring

private theorem addTailUpper_spec (hb : 0 < b) (hu : 0 < u) (a w n pos neg : ℕ) (k : ℕ → ℕ → ℕ) :
    ∃ dp dn, addTailUpper a w b u n pos neg k = k (pos + dp) (neg + dn) ∧
      amt (tailI a w b u n) ≤ (dp : ℤ) - dn := by
  simp only [addTailUpper]
  set len := natMin n (natMin (a / b) (w / u))
  have hlen_eq : len = min n (min (a / b) (w / u)) := by simp [len, natMin_eq]
  cases hlen : len with
  | zero =>
    refine ⟨0, 0, by simp, ?_⟩
    have htail : tailI a w b u n = running (a - b) (w - u) b u 0 := by
      simp only [tailI, natMin_eq, ← hlen_eq, hlen]
    rw [htail, amt_running (fun _ h => by omega) (fun _ h => by omega)]
    simp
  | succ m =>
    have hb0 : Nat.beq (m + 1) 0 = false := beq_false (Nat.succ_ne_zero m)
    rw [hb0, cond_false]; simp only [Nat.add_sub_cancel]
    have hm_le_ab : m + 1 ≤ a / b := by
      have : len ≤ a / b := by rw [hlen_eq]; exact (min_le_right ..).trans (min_le_left ..)
      omega
    have hm_le_wu : m + 1 ≤ w / u := by
      have : len ≤ w / u := by rw [hlen_eq]; exact (min_le_right ..).trans (min_le_right ..)
      omega
    have hab : (m + 1) * b ≤ a := (Nat.le_div_iff_mul_le hb).mp hm_le_ab
    have hwu : (m + 1) * u ≤ w := (Nat.le_div_iff_mul_le hu).mp hm_le_wu
    set aa := a - b
    set ww := w - u
    have ha : ∀ i : ℕ, i < m + 1 → i * b ≤ aa := fun i hi => by
      have : (i + 1) * b ≤ (m + 1) * b := Nat.mul_le_mul_right b hi
      rw [Nat.add_mul, one_mul] at this; omega
    have hw : ∀ i : ℕ, i < m + 1 → i * u ≤ ww := fun i hi => by
      have : (i + 1) * u ≤ (m + 1) * u := Nat.mul_le_mul_right u hi
      rw [Nat.add_mul, one_mul] at this; omega
    have htail_eq : amt (tailI a w b u n) = ∑ i ∈ range (m + 1), amt (rubric (aa - i * b) (ww - i * u)) := by
      have h1 : tailI a w b u n = running aa ww b u (m + 1) := by
        simp only [tailI, natMin_eq, ← hlen_eq, hlen, aa, ww]
      rw [h1, amt_running ha hw]
    -- Source upper bound
    set a0 := aa - m * b
    set w0 := ww - m * u
    set s1 := m * (m + 1) / 2
    set s2 := m * (m + 1) * (2 * m + 1) / 6
    set s3 := s1 * s1
    set s4 := s2 * (3 * m * (m + 1) - 1) / 5
    set W1 := w0 * (m + 1) + u * s1
    set W2 := w0 * w0 * (m + 1) + 2 * w0 * u * s1 + u * u * s2
    set W3 := w0 * w0 * w0 * (m + 1) + 3 * (w0 * w0) * u * s1 + 3 * w0 * (u * u) * s2 + u * u * u * s3
    set W4 := w0 * w0 * (w0 * w0) * (m + 1) + 4 * (w0 * w0 * w0) * u * s1 +
        6 * (w0 * w0) * (u * u) * s2 + 4 * w0 * (u * u * u) * s3 + u * u * (u * u) * s4
    set AW0 := a0 * (m + 1) + b * s1
    set AW1 := a0 * W1 + b * (w0 * s1 + u * s2)
    set AW2 := a0 * W2 + b * (w0 * w0 * s1 + 2 * w0 * u * s2 + u * u * s3)
    set AW3 := a0 * W3 + b * (w0 * w0 * w0 * s1 + 3 * (w0 * w0) * u * s2 + 3 * w0 * (u * u) * s3 + u * u * u * s4)
    set dp0 := 24 * AW3 + 252 * AW2 + 792 * AW1 + 864 * AW0 + 478 * W1 + 864 * (m + 1)
    set dn0 := 11 * W4 + 94 * W3 + 132 * W2
    have hsrc : ∑ i ∈ range (m + 1), amt (sourceN (aa - i * b) (ww - i * u)) ≤ (dp0 : ℤ) - dn0 := by
      rw [← sum_range_reflect (fun i => amt (sourceN (aa - i * b) (ww - i * u))) (m + 1)]
      have harg : ∀ j ∈ range (m + 1),
          amt (sourceN (aa - (m + 1 - 1 - j) * b) (ww - (m + 1 - 1 - j) * u)) =
          amt (sourceN (a0 + j * b) (w0 + j * u)) := by
        intro j hj; rw [mem_range] at hj
        have hmb : m * b ≤ aa := ha m (by omega)
        have hmu : m * u ≤ ww := hw m (by omega)
        have hjb : (m - j) * b + j * b = m * b := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        have hju : (m - j) * u + j * u = m * u := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        congr 1; congr 1 <;> simp only [a0, w0, Nat.add_sub_cancel] <;> omega
      rw [sum_congr rfl harg]
      calc ∑ j ∈ range (m + 1), amt (sourceN (a0 + j * b) (w0 + j * u))
          ≤ ∑ j ∈ range (m + 1),
              ((24 * ((a0 + j * b : ℕ) : ℤ) * ((w0 + j * u : ℕ) : ℤ) ^ 3 +
                252 * ((a0 + j * b : ℕ) : ℤ) * ((w0 + j * u : ℕ) : ℤ) ^ 2 +
                792 * ((a0 + j * b : ℕ) : ℤ) * ((w0 + j * u : ℕ) : ℤ) +
                864 * ((a0 + j * b : ℕ) : ℤ) + 478 * ((w0 + j * u : ℕ) : ℤ) + 864) -
               (11 * ((w0 + j * u : ℕ) : ℤ) ^ 4 + 94 * ((w0 + j * u : ℕ) : ℤ) ^ 3 +
                132 * ((w0 + j * u : ℕ) : ℤ) ^ 2)) :=
            sum_le_sum fun j _ => sourceN_le (a0 + j * b) (w0 + j * u)
        _ = (dp0 : ℤ) - dn0 := by
            have hz1 : (∑ j ∈ range (m + 1), (j : ℤ)) = s1 := by
              rw [← Nat.cast_sum, faul1_eq]
            have hz2 : (∑ j ∈ range (m + 1), (j : ℤ) ^ 2) = s2 := by
              have : (∑ j ∈ range (m + 1), (j : ℤ) ^ 2) = ((∑ j ∈ range (m + 1), j ^ 2 : ℕ) : ℤ) := by
                push_cast; rfl
              rw [this, faul2_eq]
            have hz3 : (∑ j ∈ range (m + 1), (j : ℤ) ^ 3) = s3 := by
              have : (∑ j ∈ range (m + 1), (j : ℤ) ^ 3) = ((∑ j ∈ range (m + 1), j ^ 3 : ℕ) : ℤ) := by
                push_cast; rfl
              rw [this, faul3_eq]
            have hz4 : (∑ j ∈ range (m + 1), (j : ℤ) ^ 4) = s4 := by
              have : (∑ j ∈ range (m + 1), (j : ℤ) ^ 4) = ((∑ j ∈ range (m + 1), j ^ 4 : ℕ) : ℤ) := by
                push_cast; rfl
              rw [this, faul4_eq]
            have hexp : ∀ j ∈ range (m + 1),
                ((24 * ((a0 + j * b : ℕ) : ℤ) * ((w0 + j * u : ℕ) : ℤ) ^ 3 +
                  252 * ((a0 + j * b : ℕ) : ℤ) * ((w0 + j * u : ℕ) : ℤ) ^ 2 +
                  792 * ((a0 + j * b : ℕ) : ℤ) * ((w0 + j * u : ℕ) : ℤ) +
                  864 * ((a0 + j * b : ℕ) : ℤ) + 478 * ((w0 + j * u : ℕ) : ℤ) + 864) -
                 (11 * ((w0 + j * u : ℕ) : ℤ) ^ 4 + 94 * ((w0 + j * u : ℕ) : ℤ) ^ 3 +
                  132 * ((w0 + j * u : ℕ) : ℤ) ^ 2)) =
                (24 * a0 * w0 ^ 3 + 252 * a0 * w0 ^ 2 + 792 * a0 * w0 + 864 * a0 + 478 * w0 + 864 -
                  11 * w0 ^ 4 - 94 * w0 ^ 3 - 132 * w0 ^ 2) +
                (24 * (3 * a0 * w0 ^ 2 * u + b * w0 ^ 3) + 252 * (2 * a0 * w0 * u + b * w0 ^ 2) +
                  792 * (a0 * u + b * w0) + 864 * b + 478 * u -
                  44 * w0 ^ 3 * u - 282 * w0 ^ 2 * u - 264 * w0 * u) * (j : ℤ) +
                (24 * (3 * a0 * w0 * u ^ 2 + 3 * b * w0 ^ 2 * u) + 252 * (a0 * u ^ 2 + 2 * b * w0 * u) +
                  792 * b * u - 66 * w0 ^ 2 * u ^ 2 - 282 * w0 * u ^ 2 - 132 * u ^ 2) * (j : ℤ) ^ 2 +
                (24 * (a0 * u ^ 3 + 3 * b * w0 * u ^ 2) + 252 * b * u ^ 2 -
                  44 * w0 * u ^ 3 - 94 * u ^ 3) * (j : ℤ) ^ 3 +
                (24 * b * u ^ 3 - 11 * u ^ 4) * (j : ℤ) ^ 4 := fun j _ => by push_cast; ring
            rw [sum_congr rfl hexp]
            simp only [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul,
              hz1, hz2, hz3, hz4]
            simp only [dp0, dn0, AW3, AW2, AW1, AW0, W4, W3, W2, W1]
            push_cast; ring
    have hx1 : ∀ i : ℕ, i < m + 1 → ww - i * u + (aa + 1 + i * u) = (aa - i * b + 1) + (ww + i * b) := by
      intro i hi; have := ha i hi; have := hw i hi; omega
    have hxt (t : ℕ) : ∀ i : ℕ, i < m + 1 →
        ww - i * u + (t * (aa + 1) + i * u) = t * (aa - i * b + 1) + (ww + i * (t * b)) := by
      intro i hi
      have h1 := Nat.sub_add_cancel (hw i hi)
      have h2 := congrArg (fun v => t * v) (Nat.sub_add_cancel (ha i hi))
      linarith only [h1, h2]
    have hpos0_eq : pos + 24 * AW3 + 252 * AW2 + 792 * AW1 + 864 * AW0 + 478 * W1 + 864 * (m + 1) =
        pos + dp0 := by simp only [dp0]; omega
    have hneg0_eq : neg + 11 * W4 + 94 * W3 + 132 * W2 = neg + dn0 := by simp only [dn0]; omega
    obtain ⟨dp1, dn1, heq1, hle1, _, _⟩ :=
      addClipUpper_spec 1 ww (aa + 1) b u (m + 1) (pos + dp0) (neg + dn0)
        (fun pos1 neg1 => addClipUpper 2 ww (2 * (aa + 1)) (2 * b) u (m + 1) pos1 neg1
          (fun pos2 neg2 => addClipUpper 3 ww (3 * (aa + 1)) (3 * b) u (m + 1) pos2 neg2 k))
        hx1 (Or.inl rfl)
    obtain ⟨dp2, dn2, heq2, _, hle2, _⟩ :=
      addClipUpper_spec 2 ww (2 * (aa + 1)) (2 * b) u (m + 1) (pos + dp0 + dp1) (neg + dn0 + dn1)
        (fun pos2 neg2 => addClipUpper 3 ww (3 * (aa + 1)) (3 * b) u (m + 1) pos2 neg2 k)
        (hxt 2) (Or.inr (Or.inl rfl))
    obtain ⟨dp3, dn3, heq3, _, _, hle3⟩ :=
      addClipUpper_spec 3 ww (3 * (aa + 1)) (3 * b) u (m + 1)
        (pos + dp0 + dp1 + dp2) (neg + dn0 + dn1 + dn2) k
        (hxt 3) (Or.inr (Or.inr rfl))
    refine ⟨dp0 + dp1 + dp2 + dp3, dn0 + dn1 + dn2 + dn3, ?_, ?_⟩
    · change addClipUpper 1 ww (aa + 1) b u (m + 1)
          (pos + 24 * AW3 + 252 * AW2 + 792 * AW1 + 864 * AW0 + 478 * W1 + 864 * (m + 1))
          (neg + 11 * W4 + 94 * W3 + 132 * W2) _ = _
      rw [hpos0_eq, hneg0_eq, heq1, heq2, heq3]
      congr 1 <;> omega
    · rw [htail_eq]
      have hrub : ∑ i ∈ range (m + 1), amt (rubric (aa - i * b) (ww - i * u)) =
          (∑ i ∈ range (m + 1), amt (sourceN (aa - i * b) (ww - i * u))) +
          (∑ i ∈ range (m + 1), amt (adjust adjOne (ww - i * u) (aa - i * b + 1))) +
          (-∑ i ∈ range (m + 1), amt (adjust adjTwo (ww - i * u) (2 * (aa - i * b + 1)))) +
          (∑ i ∈ range (m + 1), amt (adjust adjThree (ww - i * u) (3 * (aa - i * b + 1)))) := by
        simp only [rubric, amt_plus, amt_flip, sum_add_distrib, sum_neg_distrib]
        ring
      rw [hrub]
      have h1 := hle1 rfl
      have h2 := hle2 rfl
      have h3 := hle3 rfl
      push_cast
      linarith

theorem occI_le_occUpperCPS {a w b u r t z : ℕ}
    (hb : 0 < b) (hu : 0 < u) (ha : z * b ≤ a) (hw : z * u ≤ w) :
    occI a w b u r t z ≤ occUpperCPS a w b u r t z := by
  unfold occUpperCPS
  obtain ⟨dp1, dn1, heq1, hle1⟩ :=
    addTailUpper_spec hb hu a w z 0 0
      (fun p1 n1 => addTailUpper (a - z * b) (w - z * u) (b + r) (u + t) (a - z) p1 n1
        (fun p2 n2 => (p2 - n2) / 864))
  obtain ⟨dp2, dn2, heq2, hle2⟩ :=
    addTailUpper_spec (show 0 < b + r by omega) (show 0 < u + t by omega)
      (a - z * b) (w - z * u) (a - z) (0 + dp1) (0 + dn1) (fun p2 n2 => (p2 - n2) / 864)
  rw [heq1, heq2]
  have hhead : amt (headI a w b u z) = amt (tailI a w b u z) := by
    rw [headI_eq hb hu, tailI_eq hb hu, mul_sum]
    exact sum_congr rfl fun _ _ => debitI_eq ..
  have hfl : amt (floorN a w b u r t z) = (864 * occI a w b u r t z : ℕ) := by
    rw [occI_eq hb hu ha hw, floorN_eq hb hu ha hw]; push_cast; rfl
  have hsum : ((864 * occI a w b u r t z : ℕ) : ℤ) ≤ ((dp1 + dp2 : ℕ) : ℤ) - ((dn1 + dn2 : ℕ) : ℤ) := by
    rw [← hfl, floorN, amt_plus, hhead]
    push_cast; linarith
  have hnat : 864 * occI a w b u r t z ≤ (0 + dp1 + dp2) - (0 + dn1 + dn2) := by omega
  have hdiv := Nat.div_le_div_right (c := 864) hnat
  rwa [Nat.mul_div_cancel_left _ (by decide)] at hdiv

private theorem pay_anti {A A' b κ d f : ℕ} (h : A ≤ A') :
    pay A' b κ d f ≤ pay A b κ d f := by
  unfold pay
  exact Nat.div_le_div_right (Nat.mul_le_mul_right _ (by omega))

private theorem premiumOK_mono {b p t t' q d : ℕ} (ht : t ≤ t')
    (h : premiumOK b p t q d) : premiumOK b p t' q d := by
  rcases h with h | h
  · exact Or.inl (h.trans ht)
  · exact Or.inr (h.trans (Nat.mul_le_mul_right d (Nat.mul_le_mul_left (4 * b) ht)))

private theorem insideI_mono {a h k c z d f n t t' e : ℕ} (ht : t ≤ t')
    (hi : insideI a h k c z d f n t e) : insideI a h k c z d f n t' e := by
  unfold insideI at hi ⊢
  exact hi.trans (Nat.add_le_add_left (Nat.mul_le_mul_right f
    (Nat.mul_le_mul_right (e - 1) (Nat.mul_le_mul_right e (Nat.mul_le_mul_right c ht)))) _)

private theorem outsideI_mono {h k c z d f n t t' e : ℕ} (ht : t ≤ t')
    (ho : outsideI h k c z d f n t e) : outsideI h k c z d f n t' e := by
  unfold outsideI at ho ⊢
  exact ho.trans (Nat.add_le_add_left (Nat.mul_le_mul_right (e - 1)
    (Nat.mul_le_mul_right e (Nat.mul_le_mul_right (c * f + d) (Nat.mul_le_mul_right c ht)))) _)

private theorem validI_anti {A A' h k c z d f κ n l j : ℕ} (hAA : A ≤ A')
    (hv : validI A' h k c z d f κ n l j) : validI A h k c z d f κ n l j := by
  obtain ⟨hh, hk, hd, hf, hb⟩ := hv
  refine ⟨hh, hk, hd, hf, ?_⟩
  by_cases hj : j ≤ 2
  · rw [if_pos hj] at hb ⊢
    obtain ⟨h1, h2⟩ := hb
    exact ⟨by omega, premiumOK_mono (pay_anti hAA) h2⟩
  · rw [if_neg hj] at hb ⊢
    obtain ⟨hc, hm, h1, h2, h3⟩ := hb
    refine ⟨hc, hm, by omega, ?_, fun hml => outsideI_mono (pay_anti hAA) (h3 hml)⟩
    have hloop : ∀ r : ℕ,
        check (fun i => decide (insideI (rawI h z (k + c) f (c * f + d) n) h k c z d f n
          (pay A' (rawI h z (k + c) f (c * f + d) n) κ d f) (i + 2))) r = true →
        check (fun i => decide (insideI (rawI h z (k + c) f (c * f + d) n) h k c z d f n
          (pay A (rawI h z (k + c) f (c * f + d) n) κ d f) (i + 2))) r = true := by
      intro r; induction r with
      | zero => intro x; exact x
      | succ r ih =>
        intro hx; rw [check, Bool.and_eq_true] at hx ⊢
        exact ⟨decide_eq_true (insideI_mono (pay_anti hAA) (of_decide_eq_true hx.1)), ih hx.2⟩
    exact hloop _ h2

def tierFeeFast (u : ℕ) : ℕ :=
  cond (Nat.ble 15 u && Nat.ble u 98)
    (cond (Nat.ble 85 u) 6102549800
      (cond (Nat.ble 51 u) 6123710484
        (cond (Nat.ble 30 u) 6353337468 6929241644)))
    7660000000

private theorem tierFeeFast_eq (u : ℕ) : tierFeeFast u = tierFee u := by
  unfold tierFeeFast tierFee Trace.price Trace.buffer Trace.pulse vRate
  by_cases h1 : 15 ≤ u ∧ u ≤ 98
  · have hb : (Nat.ble 15 u && Nat.ble u 98) = true := by
      rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq]; exact h1
    rw [hb, cond_true, if_pos h1]
    by_cases h85 : 85 ≤ u
    · rw [Nat.ble_eq.mpr h85, cond_true]; split_ifs <;> omega
    · rw [ble_false h85, cond_false]
      by_cases h51 : 51 ≤ u
      · rw [Nat.ble_eq.mpr h51, cond_true]; split_ifs <;> omega
      · rw [ble_false h51, cond_false]
        by_cases h30 : 30 ≤ u
        · rw [Nat.ble_eq.mpr h30, cond_true]; split_ifs <;> omega
        · rw [ble_false h30, cond_false]; split_ifs <;> omega
  · have hb : (Nat.ble 15 u && Nat.ble u 98) = false :=
      Bool.eq_false_iff.mpr fun ht => by
        rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at ht; exact h1 ht
    rw [hb, cond_false, if_neg h1]

def hvFast (b u s : ℕ) : ℕ :=
  let v := 2 * u - 5
  (120 * b * v + 18 * u * s - 220 * u * v) * (v * v)

private theorem hvFast_eq (b u s : ℕ) : hvFast b u s = hv b u s := by
  unfold hvFast hv vRate; dsimp only; ring

def belowFast (b u a w n : ℕ) : Bool :=
  let v := 2 * u - 5
  let s := natMax (33 * v) (40 * (b - 1))
  let m := v * (20 * v * (6 * u * a + 6 * w * b) + 12 * u * w * s - 220 * u * w * v)
  Nat.blt (13759290000 * m) (720 * n)

theorem belowFast_sound {b u a w n : ℕ} (h : belowFast b u a w n = true) :
    Below b u a w n := by
  unfold belowFast at h; dsimp only at h
  rw [Nat.blt_eq, natMax_eq] at h
  unfold Below fee mv originRate vRate; dsimp only
  simpa [show 117300 ^ 2 = 13759290000 by decide] using h

def lightUpper (l u r t z : ℕ) : Bool :=
  Nat.blt 0 l && Nat.blt 0 u &&
    Nat.blt (cond (Nat.ble (z * l) 7619 && Nat.ble (z * u) 3284)
      (occUpperCPS 7619 3284 l u r t z) (occUpperCPS 7619 3284 l u 0 0 0) * 46307)
      16716185893380249392

private theorem lightUpper_sound {l u r t z : ℕ} (h : lightUpper l u r t z = true) :
    light l u r t z := by
  unfold lightUpper at h
  simp only [Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨hl, hu⟩, hc⟩ := h
  refine ⟨hl, hu, ?_⟩
  by_cases hz : z * l ≤ 7619 ∧ z * u ≤ 3284
  · rw [Nat.ble_eq.mpr hz.1, Nat.ble_eq.mpr hz.2, Bool.true_and, cond_true] at hc
    rw [if_pos hz]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (occI_le_occUpperCPS hl hu hz.1 hz.2)) hc
  · have hzf : (Nat.ble (z * l) 7619 && Nat.ble (z * u) 3284) = false :=
      Bool.eq_false_iff.mpr fun ht => by
        rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at ht; exact hz ht
    rw [hzf, cond_false] at hc
    rw [if_neg hz]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (occI_le_occUpperCPS hl hu (by simp) (by simp))) hc

def lightFast (l u r t z : ℕ) : Bool :=
  Nat.blt 0 l && Nat.blt 0 u &&
    Nat.blt (cond (Nat.ble (z * l) 7619 && Nat.ble (z * u) 3284)
      (occI 7619 3284 l u r t z) (occI 7619 3284 l u 0 0 0) * 46307) 16716185893380249392

private theorem lightFast_sound {l u r t z : ℕ} (h : lightFast l u r t z = true) :
    light l u r t z := by
  unfold lightFast at h
  simp only [Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨hl, hu⟩, hc⟩ := h
  refine ⟨hl, hu, ?_⟩
  by_cases hz : z * l ≤ 7619 ∧ z * u ≤ 3284
  · rw [Nat.ble_eq.mpr hz.1, Nat.ble_eq.mpr hz.2, Bool.true_and, cond_true] at hc
    rw [if_pos hz]; exact hc
  · have hzf : (Nat.ble (z * l) 7619 && Nat.ble (z * u) 3284) = false :=
      Bool.eq_false_iff.mpr fun ht => by
        rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at ht; exact hz ht
    rw [hzf, cond_false] at hc
    rw [if_neg hz]; exact hc

def premiumOKFast (b p t q d : ℕ) : Bool :=
  Nat.ble p t || Nat.ble (p * p * q) (4 * b * t * d)

private theorem premiumOKFast_sound {b p t q d : ℕ} (h : premiumOKFast b p t q d = true) :
    premiumOK b p t q d := by
  unfold premiumOKFast at h
  rw [Bool.or_eq_true, Nat.ble_eq, Nat.ble_eq] at h
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (by simpa [sq] using h)

def centeredIFast (A h k c z d f κ n : ℕ) : Bool :=
  let g := k + c
  let q := c * f + d
  let b := centerI h z g f q n
  Nat.ble (A + b + 2) budget && premiumOKFast b (premI h z g n) (pay A b κ d f) q d

private theorem centeredIFast_sound {A h k c z d f κ n : ℕ}
    (h1 : centeredIFast A h k c z d f κ n = true) :
    centeredI A h k c z d f κ n := by
  unfold centeredIFast at h1; dsimp only at h1
  rw [Bool.and_eq_true, Nat.ble_eq] at h1
  exact ⟨h1.1, premiumOKFast_sound h1.2⟩

def insideIFast (a h k c z d f n t e : ℕ) : Bool :=
  Nat.ble (d * (a + 1)) (d * (e * rawI h z (k + e * c) f (c * f + e * d) n) + t * c * e * (e - 1) * f)

def outsideIFast (h k c z d f n t e : ℕ) : Bool :=
  Nat.ble (d * (grossI h z (k + c) n + 1))
    (d * grossI h z (k + e * c) n + t * c * (c * f + d) * e * (e - 1))

private theorem insideLoop_sound {a h k c z d f n t m : ℕ}
    (h1 : check (fun i => insideIFast a h k c z d f n t (i + 2)) m = true) :
    check (fun i => decide (insideI a h k c z d f n t (i + 2))) m = true := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [check, Bool.and_eq_true] at h1 ⊢
    exact ⟨decide_eq_true (Nat.ble_eq.mp h1.1), ih h1.2⟩

def splitIFast (A h k c z d f κ n m l : ℕ) : Bool :=
  let b := rawI h z (k + c) f (c * f + d) n
  let t := pay A b κ d f
  Nat.blt 0 c && Nat.ble 2 m && Nat.ble (A + b + 2) budget &&
    check (fun i => insideIFast b h k c z d f n t (i + 2)) (m - 2) &&
    (Nat.blt l m || outsideIFast h k c z d f n t m)

private theorem splitIFast_sound {A h k c z d f κ n m l : ℕ}
    (h1 : splitIFast A h k c z d f κ n m l = true) :
    splitI A h k c z d f κ n m l := by
  unfold splitIFast at h1; dsimp only at h1
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq] at h1
  obtain ⟨⟨⟨⟨hc, hm⟩, ha⟩, hi⟩, ho⟩ := h1
  refine ⟨hc, hm, ha, ?_, ?_⟩
  · exact insideLoop_sound hi
  · intro hml
    rcases ho with hlt | hout
    · omega
    · unfold outsideIFast at hout; rw [Nat.ble_eq] at hout; exact hout

def validIFast (A h k c z d f κ n l j : ℕ) : Bool :=
  Nat.blt 0 h && Nat.blt 0 k && Nat.blt 0 d && Nat.blt 0 f &&
    cond (Nat.ble j 2) (centeredIFast A h k c z d f κ n) (splitIFast A h k c z d f κ n (j - 2) l)

private theorem validIFast_sound {A h k c z d f κ n l j : ℕ}
    (h1 : validIFast A h k c z d f κ n l j = true) :
    validI A h k c z d f κ n l j := by
  unfold validIFast at h1
  simp only [Bool.and_eq_true, Nat.blt_eq] at h1
  obtain ⟨⟨⟨⟨hh, hk⟩, hd⟩, hf⟩, hb⟩ := h1
  refine ⟨hh, hk, hd, hf, ?_⟩
  by_cases hj : j ≤ 2
  · have hjb : Nat.ble j 2 = true := by rw [Nat.ble_eq]; exact hj
    rw [hjb, cond_true] at hb
    rw [if_pos hj]
    exact centeredIFast_sound hb
  · rw [ble_false hj, cond_false] at hb
    rw [if_neg hj]
    exact splitIFast_sound hb

def gateIFast (b u r t z n m L₀ s f κ ε p q j : ℕ) : Bool :=
  let v := 2 * u - 5
  let v20 := 20 * v
  let k := v * (v20 * (6 * u * b + 6 * u * b) + 12 * u * u * s - 220 * u * u * v)
  let c := v * (v20 * (6 * u * r + 6 * t * b) + 12 * u * t * s - 220 * u * t * v)
  let y := v * (v20 * (6 * u * 144503 + 6 * 63003 * b) + 12 * u * 63003 * s - 220 * u * 63003 * v)
  let hv0 := hvFast b u s
  let z0 := y + ε + z * c
  let d0 := 720 * n
  let dep := depthBound 144500 r z L₀
  Nat.blt 0 b && Nat.blt 0 u && Nat.ble (z * b) 144500 && Nat.ble (z * u) 63000 &&
    Nat.ble (33 * v) s && Nat.ble (40 * b) (s + 40) && Nat.ble k κ &&
    Nat.blt 0 q && Nat.ble (2890060 * q) (p * s) && Nat.ble (63003 * q) (p * v) &&
    Nat.ble (117300 * y * p * (1440 * n + κ * f)) (ε * ε * f * (q * 2 * f)) &&
    (validIFast (occUpperCPS 144500 63000 b u r t z) hv0 k c z0 d0 f κ dep m j ||
     validIFast (occI 144500 63000 b u r t z) hv0 k c z0 d0 f κ dep m j)

private theorem gateIFast_sound {b u r t z n m L₀ s f κ ε p q j : ℕ}
    (h : gateIFast b u r t z n m L₀ s f κ ε p q j = true) :
    gateI b u r t z n m L₀ s f κ ε p q j := by
  unfold gateIFast at h; dsimp only at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hb, hu⟩, hzb⟩, hzu⟩, hsv⟩, h40⟩, hk⟩, hq⟩, hp1⟩, hp2⟩, hmarg⟩, hv⟩ := h
  unfold gateI mv vRate; dsimp only
  refine ⟨hb, hu, hzb, hzu, hsv, h40, hk, hq, ?_, hp2, ?_, ?_⟩
  · simpa [Nat.mul_assoc] using hp1
  · simpa [sq, show 2 * (720 * n) = 1440 * n by omega] using hmarg
  · rw [← hvFast_eq]
    rcases hv with hvu | hve
    · exact validI_anti (occI_le_occUpperCPS hb hu hzb hzu) (validIFast_sound hvu)
    · exact validIFast_sound hve

def windowIFast (D : Window) (u r t z n f : ℕ) : Bool :=
  let v := 2 * u - 5
  let k1 := mv D.lo u D.left D.lo u
  let k2 := mv D.hi u D.right D.hi u
  let κ := natMax k1 k2
  let s := natMin D.left D.right
  let p := natMax (2890060 * v) (63003 * s)
  let q := s * v
  Nat.ble D.hi 229 && Nat.blt 0 D.eps &&
    gateIFast D.lo u r t z n D.hi D.lo D.left f κ D.eps p q D.first &&
    gateIFast D.hi u r t z n D.hi D.lo D.right f κ D.eps p q D.last

private theorem windowIFast_sound {D : Window} {u r t z n f : ℕ}
    (h : windowIFast D u r t z n f = true) :
    windowI D u r t z n f := by
  unfold windowIFast at h; dsimp only at h
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, natMax_eq, natMin_eq] at h
  obtain ⟨⟨⟨hhi, heps⟩, hg1⟩, hg2⟩ := h
  unfold windowI vRate; dsimp only
  refine ⟨hhi, heps, ?_, ?_⟩
  · simpa [show 144503 * 20 * (2 * u - 5) = 2890060 * (2 * u - 5) by omega] using gateIFast_sound hg1
  · simpa [show 144503 * 20 * (2 * u - 5) = 2890060 * (2 * u - 5) by omega] using gateIFast_sound hg2

def testIFast (W : Trial) (foreign : Bool) (u : ℕ) (D : Window) : Bool :=
  let n := W.c * cond foreign (2 * u) u * 1000000000000
  cond (foreign && Nat.beq D.first 0)
    (belowFast D.hi u D.hi u n)
    (cond (Bool.not foreign && lightUpper D.lo u W.r W.t W.z)
      (windowIFast D u W.r W.t W.z n (tierFeeFast u))
      (windowIFast D u W.r W.t W.z n 13759290000 ||
        (Bool.not foreign && lightFast D.lo u W.r W.t W.z &&
          windowIFast D u W.r W.t W.z n (tierFeeFast u))))

private theorem testIFast_sound {W : Trial} {foreign : Bool} {u b : ℕ} {D : Window}
    (h : testIFast W foreign u D = true)
    (hu : 3 ≤ u) (hl : D.lo ≤ b) (hv : b ≤ D.hi) : allowed W foreign u b := by
  have hn : W.c * cond foreign (2 * u) u * 1000000000000 = prize W foreign u := by
    cases foreign <;> rfl
  unfold testIFast at h; dsimp only at h
  rw [hn] at h
  cases foreign
  · simp only [Bool.false_and, cond_false, Bool.not_false, Bool.true_and] at h
    cases hlu : lightUpper D.lo u W.r W.t W.z
    · rw [hlu, cond_false, Bool.or_eq_true] at h
      rcases h with hplain | hlit
      · have hw : windowI D u W.r W.t W.z (prize W false u) (117300 ^ 2) := by
          simpa [show 117300 ^ 2 = 13759290000 by decide] using windowIFast_sound hplain
        have he : Plain b u W.r W.t W.z (prize W false u) := by
          simpa only [Plain, Nat.cast_pow, Nat.cast_ofNat] using hw.sound hu hl hv
        exact Or.inl he
      · rw [Bool.and_eq_true] at hlit
        have hw := windowIFast_sound hlit.2
        rw [tierFeeFast_eq] at hw
        exact Or.inr ⟨(lightFast_sound hlit.1).sound hl, hw.sound hu hl hv⟩
    · rw [hlu, cond_true] at h
      have hw := windowIFast_sound h
      rw [tierFeeFast_eq] at hw
      exact Or.inr ⟨(lightUpper_sound hlu).sound hl, hw.sound hu hl hv⟩
  · simp only [Bool.true_and, Bool.not_true, Bool.false_and, cond_false, Bool.or_false] at h
    by_cases hf : D.first = 0
    · rw [Nat.beq_eq.mpr hf, cond_true] at h
      rw [allowed]; simp only [ite_true]
      left
      exact Below.sound (lt_of_le_of_lt (fee_mono hv u) (belowFast_sound h))
    · rw [beq_false hf, cond_false] at h
      have hw : windowI D u W.r W.t W.z (prize W true u) (117300 ^ 2) := by
        simpa [show 117300 ^ 2 = 13759290000 by decide] using windowIFast_sound h
      have he : Plain b u W.r W.t W.z (prize W true u) := by
        simpa only [Plain, Nat.cast_pow, Nat.cast_ofNat] using hw.sound hu hl hv
      exact Or.inr he

def coverI (W : Trial) (foreign : Bool) (u v : ℕ) : ℕ → List Window → Bool
  | l, [] => Nat.blt v l
  | l, D :: L => Nat.ble D.lo l && testIFast W foreign u D && coverI W foreign u v (D.hi + 1) L

theorem covered (h : coverI W foreign u v l L = true)
    (hu : 3 ≤ u) (hl : l ≤ b) (hv : b ≤ v) : allowed W foreign u b := by
  induction L generalizing l with
  | nil =>
    rw [coverI, Nat.blt_eq] at h
    omega
  | cons D L ih =>
    rw [coverI, Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq] at h
    rcases le_or_gt b D.hi with he | he
    · exact testIFast_sound h.1.2 hu (h.1.1.trans hl) he
    exact ih h.2 he

end Aster71.Tests
end
end

/- AsterWindowScan71 -/
section
/-! Index scans certify the two price obligations for a complete trial. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
variable {a b u v i j m n l r t z s y w d c : ℕ} {W V : Trial}

variable {foreign : Bool} {L M : List (List Window)}

def weightI (foreign : Bool) (u : ℕ) := if foreign then 2*u else u
def upperI (W : Trial) (foreign : Bool) := if foreign then (229-W.r)/2 else 229-W.r
def lowerI (W : Trial) (foreign : Bool) (u : ℕ) :=
  if foreign then (u+2)/3 else max ((u+2)/3) (W.limit u+1)

def scanI (W : Trial) (foreign : Bool) : ℕ → List (List Window) → Bool
  | i,[] => decide (98 < weightI foreign i+W.t)
  | i,L::M => coverI W foreign i (upperI W foreign) (lowerI W foreign i) L &&
    scanI W foreign (i+1) M

def scanChunk (W : Trial) (foreign : Bool) (stop : ℕ) : ℕ → List (List Window) → Bool
  | i,[] => decide (i=stop)
  | i,L::M => coverI W foreign i (upperI W foreign) (lowerI W foreign i) L &&
    scanChunk W foreign stop (i+1) M

theorem scanJoin {j : ℕ}
    (h : scanChunk W foreign j i L=true) (g : scanI W foreign j M=true) :
    scanI W foreign i (L++M)=true := by
  induction L generalizing i with
  | nil =>
    rw [scanChunk,decide_eq_true_eq] at h
    rwa [List.nil_append,h]
  | cons x xs ih =>
    rw [scanChunk,Bool.and_eq_true] at h
    rw [List.cons_append,scanI,Bool.and_eq_true]
    exact ⟨h.1,ih h.2⟩

theorem scan_ok (h : scanI W foreign i L = true)
    (hi : i ≤ u) (hu : 3 ≤ u) (hw : weightI foreign u + W.t ≤ 98)
    (hl : lowerI W foreign u ≤ b) (hv : b ≤ upperI W foreign) :
    allowed W foreign u b := by
  induction L generalizing i with
  | nil =>
    rw [scanI,decide_eq_true_eq] at h
    unfold weightI at hw h
    split_ifs at hw h <;> omega
  | cons L M ih =>
    rw [scanI,Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hi with rfl|he
    · exact covered h.1 hu hl hv
    exact ih h.2 he

def scans (W : Trial) (L M : List (List Window)) :=
  decide (0 < W.c) && scanI W false 3 L && scanI W true 3 M

theorem verify_trial (hp : trials.all checkProjection = true) (hw : W ∈ trials) (h : scans W L M = true) : W.Checked := by
  simp only [scans,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.1,complete_projection hp hw,?_,?_⟩
  · rintro b u ⟨hu,he,hb,ht⟩ hl
    exact scan_ok h.1.2 hu hu ht (b:=b)
      (by simp [lowerI];omega) (by simp [upperI];omega)
  intro b u hu he hb ht
  exact scan_ok h.2 hu hu ht (b:=b)
    (by simp [lowerI];omega) (by simp [upperI];omega)

end Aster71.Tests
end
end

end
