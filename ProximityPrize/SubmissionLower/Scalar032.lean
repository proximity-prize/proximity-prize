-- Adapted from the Koala 71.01 proof for the scalar case of 71.08. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Scalar031

open Aster71

set_option Elab.async true
section
set_option autoImplicit false
set_option Elab.async true
set_option linter.unusedSectionVars false

/- AsterFloorCount71 -/
section
/-! Exact occupancy with a prescribed number of initial rows at the unshifted rate. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Scalar7108.Tests
open Aster71.Layers
open Aster71.Census
open Layers Raw Census Finset
variable {a b u v i j m n l r t z s y w d c : ℕ} {W V : Trial}

def floorN (a w b u r t z : ℕ) : PairN :=
  plusN (totalN (fun i => debitI a w ((i+1)*b) ((i+1)*u)) z)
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
  rw [floorN,amt_plus,amt_total,tailI_eq (by omega) (by omega),occupancy,he]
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

end Scalar7108.Tests
end
end

/- AsterPowerCount71 -/
section
/-! Five evaluations suffice for each truncated cubic or quartic cost. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Scalar7108.Tests
open Aster71.Layers
open Aster71.Census
open Layers Raw Census Finset
variable {a b u v i j m n l r t z s y w d c : ℕ} {W V : Trial}

variable {k : ℕ}

def powerI (z k n m : ℕ) :=
  let x := series (min n (z/k+1)) (fun i => ((z-i*k)^m,0))
  x.1-x.2

theorem powerI_eq (hk : 0 < k) (hm : m=3 ∨ m=4) (z n : ℕ) :
    powerI z k n m = ∑ i ∈ range n,(z-i*k)^m := by
  let l := min n (z/k+1)
  let f : ℕ → PairN := fun i => ((z-i*k)^m,0)
  have hi (i : ℕ) : i<l ↔ i<n ∧ i*k ≤ z := by
    unfold l
    rw [lt_min_iff,Nat.lt_succ_iff,Nat.le_div_iff_mul_le hk]
  have hf : Fourth l (fun i => amt (f i)) := by
    apply Fourth.transfer (g:=fun i => ((z:ℤ)-i*k)^m)
    · intro i _
      rcases hm with rfl|rfl <;> push_cast <;> ring
    intro i hj
    simp only [amt,f,Nat.cast_zero,sub_zero,Nat.cast_pow,Nat.cast_sub ((hi i).mp hj).2,
      Nat.cast_mul]
  have he := amt_series hf
  simp only [amt,f,Nat.cast_zero,sub_zero,←Nat.cast_sum] at he
  change (series l f).1-(series l f).2 = _
  refine Eq.trans (show (series l f).1-(series l f).2 = ∑ i ∈ range l,(z-i*k)^m by
    unfold f at *
    omega) ?_
  refine sum_subset (range_mono (min_le_left ..)) fun i hin hn => ?_
  rw [mem_range] at hin hn
  rw [hi] at hn
  rw [Nat.sub_eq_zero_of_le (by omega),zero_pow (by omega)]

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

end Scalar7108.Tests
end
end

/- AsterPowerScale71 -/
section
/-! Clear the denominator of the translated quartic. This covers centers to the left of zero. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Scalar7108.Tests
open Aster71.Layers
open Aster71.Census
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

def normI (h : ℕ) := 24*720*h^2

theorem gross_score (hk : 0 < k) (h z n : ℕ) :
    gross h z k n = (powerI z k n 4:ℚ)/normI h := by
  rw [gross,←powerI_score hk (Or.inr rfl),normI]
  norm_num

theorem gross_shift (hk : 0 < k) (hf : 0 < f) (h z q n : ℕ) :
    gross h (z-(q:ℚ)/(2*f)) k n =
      (powerI (z*(2*f)-q) (k*(2*f)) n 4:ℚ)/(normI h*(2*f:ℚ)^4) := by
  have hf' : (0:ℚ)<f := by exact_mod_cast hf
  rw [gross,powerI_scale hk (show 0<2*f by omega),normI]
  push_cast
  rw [mul_div_mul_right _ _ (by positivity : (2*(f:ℚ))^4 ≠ 0)]
  norm_num

end Scalar7108.Tests
end
end

/- AsterCostBand71 -/
section
/-! One-unit rounding brackets for the costs and centered costs. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Scalar7108.Tests
open Aster71.Layers
open Aster71.Census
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

def grossI (h z k n : ℕ) := powerI z k n 4 / normI h

def rawI (h z k f q n : ℕ) :=
  powerI z k n 4*f/(normI h*q)

def centerI (h z k f q n : ℕ) :=
  powerI (z*(2*f)-q) (k*(2*f)) n 4*f/(normI h*(2*f)^4*q)

theorem normI_pos (hh : 0 < h) : 0 < normI h := by unfold normI; positivity

theorem grossI_ok (hh : 0 < h) (hk : 0 < k) (z n : ℕ) :
    Step (grossI h z k n) (gross h z k n) := by
  rw [grossI,gross_score hk]
  exact band_div _ (normI_pos hh)

theorem rawI_ok (hh : 0 < h) (hk : 0 < k) (hf : 0 < f) (hq : 0 < q) (z n : ℕ) :
    Step (rawI h z k f q n) (gross h z k n/((q:ℚ)/f)) := by
  rw [rawI,gross_score hk]
  rw [div_div_eq_mul_div,div_mul_eq_mul_div,div_div]
  have he := band_div (powerI z k n 4*f) (Nat.mul_pos (normI_pos hh) hq)
  simpa only [Nat.cast_mul] using he

theorem centerI_ok (hh : 0 < h) (hk : 0 < k) (hf : 0 < f) (hq : 0 < q) (z n : ℕ) :
    Step (centerI h z k f q n) (basic h z k ((q:ℚ)/f) n) := by
  rw [centerI,basic,div_div,show (q:ℚ)/(f*2)=(q:ℚ)/(2*f) by ring,
    gross_shift hk hf]
  have hx := normI_pos hh
  rw [div_div_eq_mul_div,div_mul_eq_mul_div,div_div]
  have he := band_div (powerI (z*(2*f)-q) (k*(2*f)) n 4*f)
    (show 0 < normI h*(2*f)^4*q by positivity)
  simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using he

end Scalar7108.Tests
end
end

/- AsterPay71 -/
section
/-! Reserve the rounded base payment, then spend the residual allowance on singular samples. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Scalar7108.Tests
open Aster71.Layers
open Aster71.Census
open Layers Raw Census Finset
variable {a b u v i j m n l r t z s y w d c : ℕ} {W V : Trial}

variable {A f κ k h : ℕ} {x : ℚ}

def premI (h z k n : ℕ) :=
  (z*powerI z k n 3-powerI z k n 4)/(6*720*k*h^2)+1

theorem premI_ok (hh : 0 < h) (hk : 0 < k) (z n : ℕ) :
    premium h z k n ≤ premI h z k n := by
  have he := (band_div (z*powerI z k n 3-powerI z k n 4)
    (show 0 < 6*720*k*h^2 by positivity)).2
  rw [premI,Nat.cast_add,Nat.cast_one]
  refine le_trans ?_ he
  rw [premium,←powerI_score hk (Or.inl rfl),←powerI_score hk (Or.inr rfl),
    cast_pospart,Nat.cast_mul]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact div_le_div_of_nonneg_right (le_max_right ..) (by positivity)

def budget := 2491987912671329099750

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

end Scalar7108.Tests
end
end

/- AsterCenterCheck71 -/
section
/-! A single integer test covers either excess estimate from the centered quartic. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Scalar7108.Tests
open Aster71.Layers
open Aster71.Census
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

end Scalar7108.Tests
end
end

/- AsterSplitTest71 -/
section
/-! Test a singular multiplicity directly, or pay for the entire tail with one comparison. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Scalar7108.Tests
open Aster71.Layers
open Aster71.Census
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

end Scalar7108.Tests
end
end

/- AsterValidCheck71 -/
section
/-! Integer certificate for a full endpoint, with either centered or split bounds. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Scalar7108.Tests
open Aster71.Layers
open Aster71.Census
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

end Scalar7108.Tests
end
end

/- AsterErrorBound71 -/
section
/-! Clearing the two denominators in the common endpoint error margin. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Scalar7108.Tests
open Aster71.Layers
open Aster71.Census
open Layers Raw Census Finset
variable {a b u v i j m n l r t z s y w d c : ℕ} {W V : Trial}

variable {f κ p q ε : ℕ}

theorem density_eq (n f : ℕ) : density f n = (↑(720*n:ℕ):ℚ)/f := by
  rw [density,div_mul_eq_mul_div,Nat.cast_mul,Nat.cast_ofNat]

theorem marginI (hf : 0 < f) (hq : 0 < q)
    (hh : 117120*y*p*(2*(720*n)+κ*f) ≤ ε^2*f*(q*2*f)) :
    117120*(y:ℚ)*(p/q)*(density f n+κ/2) ≤ (ε:ℚ)^2*f := by
  have he : 117120*(y:ℚ)*p*(2*(720*n)+κ*f) ≤ (ε:ℚ)^2*f*(q*2*f) := by exact_mod_cast hh
  have hf' : (0:ℚ) < f := by exact_mod_cast hf
  have hq' : (0:ℚ) < q := by exact_mod_cast hq
  rw [density_eq,Nat.cast_mul,Nat.cast_ofNat]
  field_simp
  linarith only [he]

theorem horizontalI (hq : 0 < q) (hh : 148216*20*q ≤ p*s) :
    ((148213+3:ℕ):ℚ)*20 ≤ (p:ℚ)/q*s := by
  have hq' : (0:ℚ) < q := by exact_mod_cast hq
  rw [div_mul_eq_mul_div,le_div_iff₀ hq']
  exact_mod_cast hh

theorem verticalI (hq : 0 < q) (hh : 63003*q ≤ p*v) :
    ((63000+3:ℕ):ℚ) ≤ (p:ℚ)/q*v := by
  have hq' : (0:ℚ) < q := by exact_mod_cast hq
  rw [div_mul_eq_mul_div,le_div_iff₀ hq']
  exact_mod_cast hh

end Scalar7108.Tests
end
end

/- AsterGateCheck71 -/
section
/-! Endpoint test using only natural operations. The occupation and all row payments are evaluated internally. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Scalar7108.Tests
open Aster71.Layers
open Aster71.Census
open Layers Raw Census Finset
variable {a b u v i j m n l r t z s y w d c : ℕ} {W V : Trial}

variable {f κ p q ε : ℕ}

def gateI (b u r t z n m s f κ ε p q j : ℕ) :=
  let k := mv b u s b u
  let c := mv b u s r t
  let y := mv b u s 148216 63003
  0 < b ∧ 0 < u ∧ z*b ≤ 148213 ∧ z*u ≤ 63000 ∧
    33*vRate u ≤ s ∧ 40*b ≤ s+40 ∧ k ≤ κ ∧
    0 < q ∧ 148216*20*q ≤ p*s ∧ 63003*q ≤ p*vRate u ∧
    117120*y*p*(2*(720*n)+κ*f) ≤ ε^2*f*(q*2*f) ∧
    validI (occI 148213 63000 b u r t z) (hv b u s) k c (y+ε+z*c) (720*n) f κ 148213 m j

instance : Decidable (gateI b u r t z n m s f κ ε p q j) := by
  unfold gateI;dsimp only;infer_instance

theorem gateI.sound (hg : gateI b u r t z n m s f κ ε p q j) :
    Gate 148213 63000 b u r t z n m s f κ ε ((p:ℚ)/q) longSum := by
  obtain ⟨hb,hu,ha,hw,hs,hb',hk,hq,hh,ht,he,hg'⟩ := hg
  refine ⟨by exact_mod_cast hs,by exact_mod_cast hb',?_,?_,
    horizontalI hq hh,verticalI hq ht,?_,?_⟩
  · rw [←hv_eq hs]
    exact_mod_cast hg'.1
  · rw [←mv_eq hs]
    exact_mod_cast hk
  · rw [←mv_eq hs]
    exact marginI hg'.2.2.2.1 hq he
  rw [←hv_eq hs,←mv_eq hs,←mv_eq hs,←mv_eq hs,density_eq,
    ←occI_eq hb hu ha hw]
  have hh' : Valid (hv b u s) (mv b u s b u) (mv b u s r t)
      (↑(mv b u s 148216 63003+ε+z*mv b u s r t:ℕ)) ((↑(720*n:ℕ):ℚ)/f)
      148213 m (occI 148213 63000 b u r t z) κ longSum := validI.sound hg'
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hh' ⊢
  intro J
  exact hh'

end Scalar7108.Tests
end
end

/- AsterWindowTest71 -/
section
/-! Width windows share an error radius and a singular budget. The short-scale test is needed at only the left endpoint. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Scalar7108.Tests
open Aster71.Layers
open Aster71.Census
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
  let p := max (148216*20*v) (63003*s)
  let q := s*v
  D.hi ≤ 209 ∧ 0 < D.eps ∧
    gateI D.lo u r t z n D.hi D.left f κ D.eps p q D.first ∧
    gateI D.hi u r t z n D.hi D.right f κ D.eps p q D.last

instance : Decidable (windowI D u r t z n f) := by
  unfold windowI;dsimp only;infer_instance

theorem windowI.sound (h : windowI D u r t z n f) (hu : 3 ≤ u) (hl : D.lo ≤ b) (hv : b ≤ D.hi) :
    Licensed 148213 63000 b u r t z n f longSum := by
  obtain ⟨ha,hb,h₁,h₂⟩ := h
  exact Licensed.between h₁.sound h₂.sound (by positivity) (by positivity) hu ha hl hv

def light (l u r t z : ℕ) :=
  0 < l ∧ 0 < u ∧ z*l ≤ 7619 ∧ z*u ≤ 3284 ∧
    occI 7619 3284 l u r t z*47321 < 43759412291240387069

instance : Decidable (light l u r t z) := by unfold light;infer_instance

theorem light.sound (h : light l u r t z) (hl : l ≤ b) :
    (occupancy 7619 3284 b u r t z 7619:ℚ) < shortSum := by
  obtain ⟨hb,hu,ha,hw,hh⟩ := h
  refine lt_of_le_of_lt (Nat.cast_le.mpr (occupancy_width hl ..)) ?_
  rw [←occI_eq hb hu ha hw,shortSum,lt_div_iff₀ (by norm_num)]
  exact_mod_cast hh

theorem fee_mono (h : b ≤ v) (u : ℕ) : fee b u b u ≤ fee v u v u := by
  unfold fee mv originRate
  dsimp only
  gcongr

end Scalar7108.Tests
end
end

/- AsterWindowRows71 -/
section
/-! Coverage of consecutive width windows for one index, in the original field or after conjugation. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Scalar7108.Tests
open Aster71.Layers
open Aster71.Census
open Layers Raw Census Finset
variable {a b u v i j m n l r t z s y w d c : ℕ} {W V : Trial}

variable {D : Window} {foreign : Bool} {L : List Window}

def prize (W : Trial) (foreign : Bool) (u : ℕ) := W.price (if foreign then 2*u else u)

def testI (W : Trial) (foreign : Bool) (u : ℕ) (D : Window) :=
  let n := prize W foreign u
  if foreign = true ∧ D.first=0 then Below D.hi u D.hi u n
  else if foreign = false ∧ light D.lo u W.r W.t W.z then
    windowI D u W.r W.t W.z n 7766000000
  else windowI D u W.r W.t W.z n (117120^2)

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
    exact Or.inr ⟨hh.2.sound hl,h.sound hu hl hv⟩
  have he : Plain b u W.r W.t W.z (prize W foreign u) := by
    simpa only [Plain,Nat.cast_pow,Nat.cast_ofNat] using h.sound hu hl hv
  cases foreign
  · exact Or.inl he
  exact Or.inr he

def coverI (W : Trial) (foreign : Bool) (u v : ℕ) : ℕ → List Window → Bool
  | l,[] => decide (v < l)
  | l,D::L => decide (D.lo ≤ l ∧ testI W foreign u D) && coverI W foreign u v (D.hi+1) L

theorem covered (h : coverI W foreign u v l L = true)
    (hu : 3 ≤ u) (hl : l ≤ b) (hv : b ≤ v) : allowed W foreign u b := by
  induction L generalizing l with
  | nil =>
    have := of_decide_eq_true (show decide (v < l) = true from h)
    omega
  | cons D L ih =>
    rw [coverI,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases le_or_gt b D.hi with he|he
    · exact h.1.2.sound hu (h.1.1.trans hl) he
    exact ih h.2 he

end Scalar7108.Tests
end
end

/- AsterWindowScan71 -/
section
/-! Index scans certify the two price obligations for a complete trial. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Scalar7108.Tests
open Aster71.Layers
open Aster71.Census
open Layers Raw Census Finset
variable {a b u v i j m n l r t z s y w d c : ℕ} {W V : Trial}

variable {foreign : Bool} {L M : List (List Window)}

def weightI (foreign : Bool) (u : ℕ) := if foreign then 2*u else u
def upperI (W : Trial) (foreign : Bool) := if foreign then (92-W.r)/2 else 92-W.r
def lowerI (W : Trial) (foreign : Bool) (u : ℕ) :=
  if foreign then (u+2)/3 else max ((u+2)/3) (W.limit u+1)

def scanI (W : Trial) (foreign : Bool) : ℕ → List (List Window) → Bool
  | i,[] => decide (36 < weightI foreign i+W.t)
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
    (hi : i ≤ u) (hu : 3 ≤ u) (hw : weightI foreign u + W.t ≤ 36)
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

end Scalar7108.Tests
end
end

end

section
set_option maxHeartbeats 9000000
set_option maxRecDepth 32000
noncomputable section
namespace Scalar7108.Tests
open Aster71.Layers
open Aster71.Census
open Layers Raw Census Finset
theorem projection_checked : trials.all checkProjection = true := by decide +kernel
private def primary0g0 : List (List Window) := [
  [⟨15,24,560,920,690240535,1,1⟩,⟨25,92,960,3640,1369133840,1,1⟩],
  [⟨11,11,400,400,366887736,1,1⟩,⟨12,52,440,2040,1437268935,1,1⟩,⟨53,92,2080,3640,1917957535,1,1⟩],
  [⟨5,10,165,360,541122860,1,1⟩,⟨11,92,400,3640,2470394622,1,1⟩],
  [⟨2,24,231,920,1832109092,1,1⟩,⟨25,92,960,3640,3029480690,1,1⟩]]
private theorem primary0g0_ok : scanChunk primary false 7 3 primary0g0 = true := by decide +kernel
private def primary0g4 : List (List Window) := [
  [⟨3,47,297,1840,3049416941,1,1⟩,⟨48,92,1880,3640,3597418279,1,1⟩],
  [⟨3,92,363,3640,4986475405,1,1⟩],
  [⟨3,92,429,3640,5692246056,1,1⟩],
  [⟨4,92,495,3640,6414684230,1,1⟩]]
private theorem primary0g4_ok : scanChunk primary false 11 7 primary0g4 = true := by decide +kernel
private def primary0g8 : List (List Window) := [
  [⟨4,92,561,3640,7155503687,1,1⟩],
  [⟨4,92,627,3640,7916292486,1,1⟩],
  [⟨5,92,693,3640,8698519228,1,1⟩],
  [⟨5,92,759,3640,9503537452,1,1⟩]]
private theorem primary0g8_ok : scanChunk primary false 15 11 primary0g8 = true := by decide +kernel
private def primary0g12 : List (List Window) := [
  [⟨5,92,825,3640,10332589535,1,1⟩],
  [⟨6,92,891,3640,11186810666,1,1⟩],
  [⟨6,92,957,3640,12067233081,1,1⟩],
  [⟨6,92,1023,3640,12974790605,1,1⟩]]
private theorem primary0g12_ok : scanChunk primary false 19 15 primary0g12 = true := by decide +kernel
private def primary0g16 : List (List Window) := [
  [⟨7,92,1089,3640,13910323449,1,1⟩],
  [⟨7,92,1155,3640,14874583194,1,1⟩],
  [⟨7,92,1221,3640,15868237866,1,1⟩],
  [⟨8,92,1287,3640,16891877029,1,1⟩]]
private theorem primary0g16_ok : scanChunk primary false 23 19 primary0g16 = true := by decide +kernel
private def primary0g20 : List (List Window) := [
  [⟨8,92,1353,3640,17946016823,1,1⟩],
  [⟨8,92,1419,3640,19031104880,1,1⟩],
  [⟨9,92,1485,3640,20147525072,1,1⟩],
  [⟨9,92,1551,3640,21295602061,1,1⟩]]
private theorem primary0g20_ok : scanChunk primary false 27 23 primary0g20 = true := by decide +kernel
private def primary0g24 : List (List Window) := [
  [⟨9,92,1617,3640,22475605612,1,1⟩],
  [⟨10,92,1683,3640,23687754660,1,1⟩],
  [⟨10,92,1749,3640,24932221125,1,1⟩],
  [⟨10,92,1815,3640,26209133466,1,1⟩]]
private theorem primary0g24_ok : scanChunk primary false 31 27 primary0g24 = true := by decide +kernel
private def primary0g28 : List (List Window) := [
  [⟨11,92,1881,3640,27518579976,1,1⟩],
  [⟨11,92,1947,3640,28860611834,1,1⟩],
  [⟨11,92,2013,3640,30235245906,1,1⟩],
  [⟨12,92,2079,3640,31642467327,1,1⟩]]
private theorem primary0g28_ok : scanChunk primary false 35 31 primary0g28 = true := by decide +kernel
private def primary0g32 : List (List Window) := [
  [⟨12,92,2145,3640,33082231858,1,1⟩],
  [⟨12,92,2211,3640,34554468046,1,1⟩]]
private theorem primary0g32_ok : scanChunk primary false 37 35 primary0g32 = true := by decide +kernel
def primary0 : List (List Window) := (primary0g0++(primary0g4++(primary0g8++(primary0g12++(primary0g16++(primary0g20++(primary0g24++(primary0g28++(primary0g32++[])))))))))
private def primary1g0 : List (List Window) := [
  [⟨1,46,33,1800,1,0,0⟩],
  [⟨2,46,99,1800,1,0,0⟩],
  [⟨2,46,165,1800,1,0,0⟩],
  [⟨2,46,231,1800,1,0,0⟩]]
private theorem primary1g0_ok : scanChunk primary true 7 3 primary1g0 = true := by decide +kernel
private def primary1g4 : List (List Window) := [
  [⟨3,46,297,1800,1,0,0⟩],
  [⟨3,46,363,1800,1,0,0⟩],
  [⟨3,46,429,1800,1,0,0⟩],
  [⟨4,46,495,1800,1,0,0⟩]]
private theorem primary1g4_ok : scanChunk primary true 11 7 primary1g4 = true := by decide +kernel
private def primary1g8 : List (List Window) := [
  [⟨4,46,561,1800,1,0,0⟩],
  [⟨4,46,627,1800,1,0,0⟩],
  [⟨5,46,693,1800,1,0,0⟩],
  [⟨5,46,759,1800,1,0,0⟩]]
private theorem primary1g8_ok : scanChunk primary true 15 11 primary1g8 = true := by decide +kernel
private def primary1g12 : List (List Window) := [
  [⟨5,46,825,1800,1,0,0⟩],
  [⟨6,46,891,1800,1,0,0⟩],
  [⟨6,46,957,1800,1,0,0⟩],
  [⟨6,46,1023,1800,1,0,0⟩]]
private theorem primary1g12_ok : scanChunk primary true 19 15 primary1g12 = true := by decide +kernel
def primary1 : List (List Window) := (primary1g0++(primary1g4++(primary1g8++(primary1g12++[]))))
theorem scan_primary : scans primary primary0 primary1 = true := by
  rw [scans,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,(scanJoin primary0g0_ok (scanJoin primary0g4_ok (scanJoin primary0g8_ok (scanJoin primary0g12_ok (scanJoin primary0g16_ok (scanJoin primary0g20_ok (scanJoin primary0g24_ok (scanJoin primary0g28_ok (scanJoin primary0g32_ok (by decide +kernel))))))))))⟩,(scanJoin primary1g0_ok (scanJoin primary1g4_ok (scanJoin primary1g8_ok (scanJoin primary1g12_ok (by decide +kernel)))))⟩
private def backup0g0 : List (List Window) := [
  [⟨1,6,33,200,196276738,5,5⟩,⟨7,90,240,3560,682303499,5,5⟩],
  [⟨2,46,99,1800,814353025,5,5⟩,⟨47,90,1840,3560,961034393,5,5⟩],
  [⟨2,90,165,3560,1490681604,5,5⟩],
  [⟨2,90,231,3560,1848721876,5,5⟩]]
private theorem backup0g0_ok : scanChunk backup false 7 3 backup0g0 = true := by decide +kernel
private def backup0g4 : List (List Window) := [
  [⟨3,90,297,3560,2225410109,5,5⟩],
  [⟨3,90,363,3560,2623981142,5,5⟩],
  [⟨3,90,429,3560,3047224520,5,5⟩],
  [⟨4,90,495,3560,3497525544,5,5⟩]]
private theorem backup0g4_ok : scanChunk backup false 11 7 backup0g4 = true := by decide +kernel
private def backup0g8 : List (List Window) := [
  [⟨4,90,561,3560,3976900711,5,5⟩],
  [⟨4,90,627,3560,4487034281,5,6⟩],
  [⟨5,90,693,3560,5029315956,5,6⟩],
  [⟨5,90,759,3560,5604878132,5,7⟩]]
private theorem backup0g8_ok : scanChunk backup false 15 11 backup0g8 = true := by decide +kernel
private def backup0g12 : List (List Window) := [
  [⟨5,90,825,3560,6214631232,5,8⟩],
  [⟨6,90,891,3560,6859296042,5,8⟩],
  [⟨6,90,957,3560,7539432540,5,9⟩],
  [⟨6,90,1023,3560,8255465027,5,10⟩]]
private theorem backup0g12_ok : scanChunk backup false 19 15 backup0g12 = true := by decide +kernel
private def backup0g16 : List (List Window) := [
  [⟨7,90,1089,3560,9007703718,5,11⟩],
  [⟨7,90,1155,3560,9796363029,5,12⟩],
  [⟨7,90,1221,3560,10621576960,5,12⟩],
  [⟨8,90,1287,3560,11483411919,5,12⟩]]
private theorem backup0g16_ok : scanChunk backup false 23 19 backup0g16 = true := by decide +kernel
private def backup0g20 : List (List Window) := [
  [⟨8,90,1353,3560,12381877388,5,12⟩],
  [⟨8,90,1419,3560,13316934745,5,12⟩],
  [⟨9,90,1485,3560,14288504562,5,12⟩],
  [⟨9,90,1551,3560,15296472626,6,12⟩]]
private theorem backup0g20_ok : scanChunk backup false 27 23 backup0g20 = true := by decide +kernel
private def backup0g24 : List (List Window) := [
  [⟨9,90,1617,3560,16340694912,6,12⟩],
  [⟨10,90,1683,3560,17421001685,6,12⟩],
  [⟨10,90,1749,3560,18537200895,7,12⟩],
  [⟨10,90,1815,3560,19689080977,7,12⟩]]
private theorem backup0g24_ok : scanChunk backup false 31 27 backup0g24 = true := by decide +kernel
private def backup0g28 : List (List Window) := [
  [⟨11,90,1881,3560,20876413181,8,12⟩],
  [⟨11,90,1947,3560,22098953489,8,12⟩],
  [⟨11,90,2013,3560,23356444218,8,12⟩]]
private theorem backup0g28_ok : scanChunk backup false 34 31 backup0g28 = true := by decide +kernel
def backup0 : List (List Window) := (backup0g0++(backup0g4++(backup0g8++(backup0g12++(backup0g16++(backup0g20++(backup0g24++(backup0g28++[]))))))))
private def backup1g0 : List (List Window) := [
  [⟨1,45,33,1760,1,0,0⟩],
  [⟨2,45,99,1760,1,0,0⟩],
  [⟨2,45,165,1760,1,0,0⟩],
  [⟨2,45,231,1760,1,0,0⟩]]
private theorem backup1g0_ok : scanChunk backup true 7 3 backup1g0 = true := by decide +kernel
private def backup1g4 : List (List Window) := [
  [⟨3,45,297,1760,1,0,0⟩],
  [⟨3,45,363,1760,1,0,0⟩],
  [⟨3,45,429,1760,1,0,0⟩],
  [⟨4,45,495,1760,1,0,0⟩]]
private theorem backup1g4_ok : scanChunk backup true 11 7 backup1g4 = true := by decide +kernel
private def backup1g8 : List (List Window) := [
  [⟨4,45,561,1760,1,0,0⟩],
  [⟨4,45,627,1760,1,0,0⟩],
  [⟨5,45,693,1760,1,0,0⟩],
  [⟨5,45,759,1760,1,0,0⟩]]
private theorem backup1g8_ok : scanChunk backup true 15 11 backup1g8 = true := by decide +kernel
private def backup1g12 : List (List Window) := [
  [⟨5,45,825,1760,1,0,0⟩],
  [⟨6,45,891,1760,1,0,0⟩]]
private theorem backup1g12_ok : scanChunk backup true 17 15 backup1g12 = true := by decide +kernel
def backup1 : List (List Window) := (backup1g0++(backup1g4++(backup1g8++(backup1g12++[]))))
theorem scan_backup : scans backup backup0 backup1 = true := by
  rw [scans,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,(scanJoin backup0g0_ok (scanJoin backup0g4_ok (scanJoin backup0g8_ok (scanJoin backup0g12_ok (scanJoin backup0g16_ok (scanJoin backup0g20_ok (scanJoin backup0g24_ok (scanJoin backup0g28_ok (by decide +kernel)))))))))⟩,(scanJoin backup1g0_ok (scanJoin backup1g4_ok (scanJoin backup1g8_ok (scanJoin backup1g12_ok (by decide +kernel)))))⟩
private def corner0g0 : List (List Window) := [
  [⟨1,11,33,400,254708108,5,5⟩,⟨12,83,440,3280,606789441,5,5⟩],
  [⟨2,83,99,3280,1021206299,5,5⟩],
  [⟨2,83,165,3280,1327798984,5,5⟩],
  [⟨2,83,231,3280,1648581617,5,5⟩]]
private theorem corner0g0_ok : scanChunk corner false 7 3 corner0g0 = true := by decide +kernel
private def corner0g4 : List (List Window) := [
  [⟨3,83,297,3280,1987065400,5,5⟩],
  [⟨3,83,363,3280,2346252352,5,5⟩],
  [⟨3,83,429,3280,2728708970,5,5⟩],
  [⟨4,83,495,3280,3136607628,5,5⟩]]
private theorem corner0g4_ok : scanChunk corner false 11 7 corner0g4 = true := by decide +kernel
private def corner0g8 : List (List Window) := [
  [⟨4,83,561,3280,3571763966,5,6⟩],
  [⟨4,83,627,3280,4035675390,5,6⟩],
  [⟨5,83,693,3280,4529560092,5,7⟩],
  [⟨5,83,759,3280,5054394892,5,7⟩]]
private theorem corner0g8_ok : scanChunk corner false 15 11 corner0g8 = true := by decide +kernel
private def corner0g12 : List (List Window) := [
  [⟨5,83,825,3280,5610950458,5,8⟩],
  [⟨6,83,891,3280,6199823007,5,9⟩],
  [⟨6,83,957,3280,6821462105,5,9⟩],
  [⟨6,83,1023,3280,7476194575,5,10⟩]]
private theorem corner0g12_ok : scanChunk corner false 19 15 corner0g12 = true := by decide +kernel
private def corner0g16 : List (List Window) := [
  [⟨7,83,1089,3280,8164244740,5,11⟩],
  [⟨7,83,1155,3280,8885751381,5,12⟩],
  [⟨7,83,1221,3280,9640781829,5,12⟩],
  [⟨8,83,1287,3280,10429343604,5,12⟩]]
private theorem corner0g16_ok : scanChunk corner false 23 19 corner0g16 = true := by decide +kernel
private def corner0g20 : List (List Window) := [
  [⟨8,83,1353,3280,11251393987,5,12⟩],
  [⟨8,83,1419,3280,12106847881,5,12⟩],
  [⟨9,83,1485,3280,12995584254,6,12⟩],
  [⟨9,83,1551,3280,13917451416,6,12⟩]]
private theorem corner0g20_ok : scanChunk corner false 27 23 corner0g20 = true := by decide +kernel
private def corner0g24 : List (List Window) := [
  [⟨9,83,1617,3280,14872271341,6,12⟩],
  [⟨10,83,1683,3280,15859843210,7,12⟩],
  [⟨10,83,1749,3280,16879946325,7,12⟩],
  [⟨10,83,1815,3280,17932342494,8,12⟩]]
private theorem corner0g24_ok : scanChunk corner false 31 27 corner0g24 = true := by decide +kernel
private def corner0g28 : List (List Window) := [
  [⟨11,83,1881,3280,19016777997,8,12⟩],
  [⟨11,83,1947,3280,20132985208,9,12⟩]]
private theorem corner0g28_ok : scanChunk corner false 33 31 corner0g28 = true := by decide +kernel
def corner0 : List (List Window) := (corner0g0++(corner0g4++(corner0g8++(corner0g12++(corner0g16++(corner0g20++(corner0g24++(corner0g28++[]))))))))
private def corner1g0 : List (List Window) := [
  [⟨1,41,33,1600,1,0,0⟩],
  [⟨2,41,99,1600,1,0,0⟩],
  [⟨2,41,165,1600,1,0,0⟩],
  [⟨2,41,231,1600,1,0,0⟩]]
private theorem corner1g0_ok : scanChunk corner true 7 3 corner1g0 = true := by decide +kernel
private def corner1g4 : List (List Window) := [
  [⟨3,41,297,1600,1,0,0⟩],
  [⟨3,41,363,1600,1,0,0⟩],
  [⟨3,41,429,1600,1,0,0⟩],
  [⟨4,41,495,1600,1,0,0⟩]]
private theorem corner1g4_ok : scanChunk corner true 11 7 corner1g4 = true := by decide +kernel
private def corner1g8 : List (List Window) := [
  [⟨4,41,561,1600,1,0,0⟩],
  [⟨4,41,627,1600,1,0,0⟩],
  [⟨5,41,693,1600,1,0,0⟩],
  [⟨5,41,759,1600,1,0,0⟩]]
private theorem corner1g8_ok : scanChunk corner true 15 11 corner1g8 = true := by decide +kernel
private def corner1g12 : List (List Window) := [
  [⟨5,41,825,1600,1,0,0⟩],
  [⟨6,41,891,1600,1,0,0⟩]]
private theorem corner1g12_ok : scanChunk corner true 17 15 corner1g12 = true := by decide +kernel
def corner1 : List (List Window) := (corner1g0++(corner1g4++(corner1g8++(corner1g12++[]))))
theorem scan_corner : scans corner corner0 corner1 = true := by
  rw [scans,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,(scanJoin corner0g0_ok (scanJoin corner0g4_ok (scanJoin corner0g8_ok (scanJoin corner0g12_ok (scanJoin corner0g16_ok (scanJoin corner0g20_ok (scanJoin corner0g24_ok (scanJoin corner0g28_ok (by decide +kernel)))))))))⟩,(scanJoin corner1g0_ok (scanJoin corner1g4_ok (scanJoin corner1g8_ok (scanJoin corner1g12_ok (by decide +kernel)))))⟩

theorem complete : Complete := by
  intro W hw
  have hi := hw
  simp [trials] at hi
  rcases hi with rfl|rfl|rfl
  · exact verify_trial projection_checked hw scan_primary
  · exact verify_trial projection_checked hw scan_backup
  · exact verify_trial projection_checked hw scan_corner

end Scalar7108.Tests
end
end
