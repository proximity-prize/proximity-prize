-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.AsterPack03171

set_option Elab.async false
section
set_option autoImplicit false
set_option Elab.async false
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

def budget := 18086409084382586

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
    (hh : 116600*y*p*(2*(720*n)+κ*f) ≤ ε^2*f*(q*2*f)) :
    116600*(y:ℚ)*(p/q)*(density f n+κ/2) ≤ (ε:ℚ)^2*f := by
  have he : 116600*(y:ℚ)*p*(2*(720*n)+κ*f) ≤ (ε:ℚ)^2*f*(q*2*f) := by exact_mod_cast hh
  have hf' : (0:ℚ) < f := by exact_mod_cast hf
  have hq' : (0:ℚ) < q := by exact_mod_cast hq
  rw [density_eq,Nat.cast_mul,Nat.cast_ofNat]
  field_simp
  linarith only [he]

theorem horizontalI (hq : 0 < q) (hh : 15693*20*q ≤ p*s) :
    ((15690+3:ℕ):ℚ)*20 ≤ (p:ℚ)/q*s := by
  have hq' : (0:ℚ) < q := by exact_mod_cast hq
  rw [div_mul_eq_mul_div,le_div_iff₀ hq']
  exact_mod_cast hh

theorem verticalI (hq : 0 < q) (hh : 6766*q ≤ p*v) :
    ((6763+3:ℕ):ℚ) ≤ (p:ℚ)/q*v := by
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

def gateI (b u r t z n m s f κ ε p q j : ℕ) :=
  let k := mv b u s b u
  let c := mv b u s r t
  let y := mv b u s 15693 6766
  0 < b ∧ 0 < u ∧ z*b ≤ 15690 ∧ z*u ≤ 6763 ∧
    33*vRate u ≤ s ∧ 40*b ≤ s+40 ∧ k ≤ κ ∧
    0 < q ∧ 15693*20*q ≤ p*s ∧ 6766*q ≤ p*vRate u ∧
    116600*y*p*(2*(720*n)+κ*f) ≤ ε^2*f*(q*2*f) ∧
    validI (occI 15690 6763 b u r t z) (hv b u s) k c (y+ε+z*c) (720*n) f κ 15690 m j

instance : Decidable (gateI b u r t z n m s f κ ε p q j) := by
  unfold gateI;dsimp only;infer_instance

theorem gateI.sound (hg : gateI b u r t z n m s f κ ε p q j) :
    Gate 15690 6763 b u r t z n m s f κ ε ((p:ℚ)/q) longSum := by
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
      (↑(mv b u s 15693 6766+ε+z*mv b u s r t:ℕ)) ((↑(720*n:ℕ):ℚ)/f)
      15690 m (occI 15690 6763 b u r t z) κ longSum := validI.sound hg'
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
  let p := max (15693*20*v) (6766*s)
  let q := s*v
  D.hi ≤ 180 ∧ 0 < D.eps ∧
    gateI D.lo u r t z n D.hi D.left f κ D.eps p q D.first ∧
    gateI D.hi u r t z n D.hi D.right f κ D.eps p q D.last

instance : Decidable (windowI D u r t z n f) := by
  unfold windowI;dsimp only;infer_instance

theorem windowI.sound (h : windowI D u r t z n f) (hu : 3 ≤ u) (hl : D.lo ≤ b) (hv : b ≤ D.hi) :
    Licensed 15690 6763 b u r t z n f longSum := by
  obtain ⟨ha,hb,h₁,h₂⟩ := h
  exact Licensed.between h₁.sound h₂.sound (by positivity) (by positivity) hu ha hl hv

def light (l u r t z : ℕ) :=
  0 < l ∧ 0 < u ∧ z*l ≤ 7509 ∧ z*u ≤ 3237 ∧
    occI 7509 3237 l u r t z*15506 < 6967410954897760491

instance : Decidable (light l u r t z) := by unfold light;infer_instance

theorem light.sound (h : light l u r t z) (hl : l ≤ b) :
    (occupancy 7509 3237 b u r t z 7509:ℚ) < shortSum := by
  obtain ⟨hb,hu,ha,hw,hh⟩ := h
  refine lt_of_le_of_lt (Nat.cast_le.mpr (occupancy_width hl ..)) ?_
  rw [←occI_eq hb hu ha hw,shortSum,lt_div_iff₀ (by norm_num)]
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
    windowI D u W.r W.t W.z n 7700000000
  else windowI D u W.r W.t W.z n (116600^2)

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
def upperI (W : Trial) (foreign : Bool) := if foreign then (180-W.r)/2 else 180-W.r
def lowerI (W : Trial) (foreign : Bool) (u : ℕ) :=
  if foreign then (u+2)/3 else max ((u+2)/3) (W.limit u+1)

def scanI (W : Trial) (foreign : Bool) : ℕ → List (List Window) → Bool
  | i,[] => decide (75 < weightI foreign i+W.t)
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
    (hi : i ≤ u) (hu : 3 ≤ u) (hw : weightI foreign u + W.t ≤ 75)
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

theorem verify_trial (hw : W ∈ trials) (h : scans W L M = true) : W.Checked := by
  simp only [scans,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.1,complete_projection hw,?_,?_⟩
  · rintro b u ⟨hu,he,hb,ht⟩ hl
    exact scan_ok h.1.2 hu hu ht (b:=b)
      (by simp [lowerI];omega) (by simp [upperI];omega)
  intro b u hu he hb ht
  exact scan_ok h.2 hu hu ht (b:=b)
    (by simp [lowerI];omega) (by simp [upperI];omega)

end Aster71.Tests
end
end

/- AsterWindowsMain71 -/
section
/-! All width intervals for the trial at rate 248, offsets 0 and 0, initial row count 0. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
variable {a b u v i j m n l r t z s y w d c : ℕ} {W V : Trial}

private def local_primary_part0 : List (List Window) := [
  [⟨35,40,1360,1560,171719110,1,1⟩,⟨41,45,1600,1760,182346529,1,1⟩,⟨46,90,1800,3560,259078410,1,1⟩,⟨91,180,3600,7160,367283904,1,1⟩],
  [⟨32,32,1240,1240,214835135,1,1⟩,⟨33,33,1280,1280,218224183,1,1⟩,⟨34,35,1320,1360,224849421,1,1⟩,⟨36,46,1400,1800,258274885,1,1⟩,⟨47,91,1840,3600,364460811,1,1⟩,⟨92,180,3640,7160,513723985,1,1⟩],
  [⟨30,30,1160,1160,267694060,1,1⟩,⟨31,35,1200,1360,289389007,1,1⟩,⟨36,46,1400,1800,332191845,1,1⟩,⟨47,91,1840,3600,468431027,1,1⟩,⟨92,180,3640,7160,660509058,1,1⟩]]
private theorem local_primary_part0_ok : scanChunk primary false 6 3 local_primary_part0=true := by decide +kernel
private def local_primary_part1 : List (List Window) := [
  [⟨27,27,1040,1040,310844276,1,1⟩,⟨28,30,1080,1160,327762888,1,1⟩,⟨31,35,1200,1360,354183050,1,1⟩,⟨36,46,1400,1800,406357926,1,1⟩,⟨47,91,1840,3600,572783523,1,1⟩,⟨92,180,3640,7160,808277933,1,1⟩],
  [⟨24,25,920,960,354336636,1,1⟩,⟨26,47,1000,1840,486090861,1,1⟩,⟨48,91,1880,3600,677715464,1,1⟩,⟨92,180,3640,7160,957459968,1,1⟩],
  [⟨20,20,760,760,367043922,1,1⟩,⟨21,25,800,960,410016616,1,1⟩,⟨26,47,1000,1840,561823751,1,1⟩,⟨48,91,1880,3600,783372365,1,1⟩,⟨92,180,3640,7160,1108409032,1,1⟩],
  [⟨15,25,572,960,478578719,1,1⟩,⟨26,47,1000,1840,638024040,1,1⟩,⟨48,91,1880,3600,889876583,1,1⟩,⟨92,180,3640,7160,1261442526,1,1⟩]]
private theorem local_primary_part1_ok : scanChunk primary false 10 6 local_primary_part1=true := by decide +kernel
private def local_primary_part2 : List (List Window) := [
  [⟨7,9,735,735,427092960,1,1⟩,⟨10,15,735,660,442092881,1,1⟩,⟨16,26,660,1000,547043893,1,1⟩,⟨27,48,1040,1880,722298097,1,1⟩,⟨49,92,1920,3640,1002900159,1,1⟩,⟨93,180,3680,7160,1416855398,1,1⟩],
  [⟨4,48,833,1880,800365452,1,1⟩,⟨49,92,1920,3640,1112051526,1,1⟩,⟨93,180,3680,7160,1574925870,1,1⟩],
  [⟨4,92,931,3640,1222372635,1,1⟩,⟨93,180,3680,7160,1735917956,1,1⟩],
  [⟨5,92,1029,3640,1333955226,1,1⟩,⟨93,180,3680,7160,1900082644,1,1⟩],
  [⟨5,92,1127,3640,1446886450,1,1⟩,⟨93,180,3680,7160,2067658471,1,1⟩],
  [⟨5,180,1225,7160,2238871843,1,1⟩],
  [⟨6,180,1323,7160,2413937249,1,1⟩],
  [⟨6,180,1421,7160,2593057445,1,1⟩],
  [⟨6,180,1519,7160,2776423658,1,1⟩],
  [⟨7,180,1617,7160,2964215811,1,1⟩]]
private theorem local_primary_part2_ok : scanChunk primary false 20 10 local_primary_part2=true := by decide +kernel
private def local_primary_part3 : List (List Window) := [
  [⟨7,180,1715,7160,3156602792,1,1⟩],
  [⟨7,180,1813,7160,3353742753,1,1⟩],
  [⟨8,180,1911,7160,3555783440,1,1⟩],
  [⟨8,180,2009,7160,3762862557,1,1⟩],
  [⟨8,180,2107,7160,3975108149,1,1⟩],
  [⟨9,180,2205,7160,4192638999,1,1⟩],
  [⟨9,180,2303,7160,4415565041,1,1⟩],
  [⟨9,180,2401,7160,4643987778,1,1⟩],
  [⟨10,180,2499,7160,4878000696,1,1⟩],
  [⟨10,180,2597,7160,5117689680,1,1⟩],
  [⟨10,180,2695,7160,5363133426,1,1⟩],
  [⟨11,180,2793,7160,5614403841,1,1⟩],
  [⟨11,180,2891,7160,5871566427,1,1⟩],
  [⟨11,95,2989,3760,4015521130,1,1⟩,⟨96,180,3800,7160,6134680663,1,1⟩],
  [⟨12,180,3087,7160,6403800361,2,1⟩],
  [⟨12,180,3185,7160,6678974016,2,1⟩],
  [⟨12,180,3283,7160,6960245133,2,1⟩],
  [⟨13,180,3381,7160,7247652539,2,1⟩],
  [⟨13,180,3479,7160,7541230686,2,1⟩]]
private theorem local_primary_part3_ok : scanChunk primary false 39 20 local_primary_part3=true := by decide +kernel
private def local_primary_part4 : List (List Window) := [
  [⟨13,180,3577,7160,7841009922,2,2⟩],
  [⟨14,180,3675,7160,8147016762,2,2⟩],
  [⟨14,180,3773,7160,8459274131,2,2⟩],
  [⟨14,180,3871,7160,8777801603,2,2⟩],
  [⟨15,180,3969,7160,9102615611,2,2⟩],
  [⟨15,180,4067,7160,9433729655,2,2⟩],
  [⟨15,180,4165,7160,9771154496,2,2⟩],
  [⟨16,180,4263,7160,10114898324,2,2⟩],
  [⟨16,180,4361,7160,10464966933,2,2⟩],
  [⟨16,180,4459,7160,10821363867,2,2⟩],
  [⟨17,180,4557,7160,11184090571,2,2⟩],
  [⟨17,180,4655,7160,11553146516,2,2⟩],
  [⟨17,180,4753,7160,11928529329,2,2⟩],
  [⟨18,180,4851,7160,12310234904,2,2⟩],
  [⟨18,180,4949,7160,12698257510,2,2⟩],
  [⟨18,180,5047,7160,13092589889,2,2⟩],
  [⟨19,180,5145,7160,13493223349,2,2⟩],
  [⟨19,180,5243,7160,13900147849,2,2⟩],
  [⟨19,180,5341,7160,14313352073,2,2⟩],
  [⟨20,180,5439,7160,14732823511,2,2⟩]]
private theorem local_primary_part4_ok : scanChunk primary false 59 39 local_primary_part4=true := by decide +kernel
private def local_primary_part5 : List (List Window) := [
  [⟨20,180,5537,7160,15158548521,2,2⟩],
  [⟨20,180,5635,7160,15590512393,2,2⟩],
  [⟨21,180,5733,7160,16028699406,2,2⟩],
  [⟨21,180,5831,7160,16473092886,2,2⟩],
  [⟨21,180,5929,7160,16923675252,2,2⟩],
  [⟨22,180,6027,7160,17380428062,2,2⟩],
  [⟨22,180,6125,7160,17843332058,2,2⟩],
  [⟨22,180,6223,7160,18312367205,2,2⟩],
  [⟨23,180,6321,7160,18787512728,2,2⟩],
  [⟨23,180,6419,7160,19268747146,2,2⟩],
  [⟨23,180,6517,7160,19756048303,2,2⟩],
  [⟨24,180,6615,7160,20249393397,2,2⟩],
  [⟨24,180,6713,7160,20748759010,2,2⟩],
  [⟨24,180,6811,7160,21254121130,2,2⟩],
  [⟨25,180,6909,7160,21765455175,2,2⟩],
  [⟨25,180,7007,7160,22282736017,2,2⟩],
  [⟨25,180,7105,7160,22805937999,2,2⟩]]
private theorem local_primary_part5_ok : scanChunk primary false 76 59 local_primary_part5=true := by decide +kernel
def local_primary : List (List Window) := (local_primary_part0++(local_primary_part1++(local_primary_part2++(local_primary_part3++(local_primary_part4++(local_primary_part5++[]))))))

private def remote_primary_part0 : List (List Window) := [
  [⟨1,90,0,0,0,0,0⟩],
  [⟨2,90,0,0,0,0,0⟩],
  [⟨2,90,0,0,0,0,0⟩],
  [⟨2,90,0,0,0,0,0⟩],
  [⟨3,90,0,0,0,0,0⟩],
  [⟨3,90,0,0,0,0,0⟩],
  [⟨3,90,0,0,0,0,0⟩],
  [⟨4,90,0,0,0,0,0⟩],
  [⟨4,90,0,0,0,0,0⟩],
  [⟨4,90,0,0,0,0,0⟩],
  [⟨5,90,0,0,0,0,0⟩],
  [⟨5,90,0,0,0,0,0⟩],
  [⟨5,90,0,0,0,0,0⟩],
  [⟨6,90,0,0,0,0,0⟩],
  [⟨6,90,0,0,0,0,0⟩],
  [⟨6,90,0,0,0,0,0⟩],
  [⟨7,90,0,0,0,0,0⟩],
  [⟨7,90,0,0,0,0,0⟩],
  [⟨7,90,0,0,0,0,0⟩],
  [⟨8,90,0,0,0,0,0⟩]]
private theorem remote_primary_part0_ok : scanChunk primary true 23 3 remote_primary_part0=true := by decide +kernel
private def remote_primary_part1 : List (List Window) := [
  [⟨8,90,0,0,0,0,0⟩],
  [⟨8,90,0,0,0,0,0⟩],
  [⟨9,90,0,0,0,0,0⟩],
  [⟨9,90,0,0,0,0,0⟩],
  [⟨9,90,0,0,0,0,0⟩],
  [⟨10,90,0,0,0,0,0⟩],
  [⟨10,90,0,0,0,0,0⟩],
  [⟨10,90,0,0,0,0,0⟩],
  [⟨11,90,0,0,0,0,0⟩],
  [⟨11,90,0,0,0,0,0⟩],
  [⟨11,90,0,0,0,0,0⟩],
  [⟨12,90,0,0,0,0,0⟩],
  [⟨12,90,0,0,0,0,0⟩],
  [⟨12,90,0,0,0,0,0⟩],
  [⟨13,90,0,0,0,0,0⟩]]
private theorem remote_primary_part1_ok : scanChunk primary true 38 23 remote_primary_part1=true := by decide +kernel
def remote_primary : List (List Window) := (remote_primary_part0++(remote_primary_part1++[]))

set_option maxHeartbeats 9000000 in
theorem scan_primary : scans primary local_primary remote_primary = true := by
  rw [scans,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,(scanJoin local_primary_part0_ok (scanJoin local_primary_part1_ok (scanJoin local_primary_part2_ok (scanJoin local_primary_part3_ok (scanJoin local_primary_part4_ok (scanJoin (M:=[]) local_primary_part5_ok (by decide +kernel)))))))⟩,(scanJoin remote_primary_part0_ok (scanJoin (M:=[]) remote_primary_part1_ok (by decide +kernel)))⟩

end Aster71.Tests
end
end

/- AsterWindows7671 -/
section
/-! All width intervals for the trial at rate 76, offsets 17 and 8, initial row count 4. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
variable {a b u v i j m n l r t z s y w d c : ℕ} {W V : Trial}

private def local_trial76_part0 : List (List Window) := [
  [⟨1,11,49,400,48470695,1,1⟩,⟨12,21,440,800,68233175,1,1⟩,⟨22,41,840,1600,96281447,1,1⟩,⟨42,82,1640,3240,136880794,1,1⟩,⟨83,163,3280,6480,193558436,1,1⟩],
  [⟨2,163,147,6480,271383523,4,1⟩],
  [⟨2,163,245,6480,350237142,1,1⟩],
  [⟨2,163,343,6480,430757009,1,1⟩],
  [⟨3,163,441,6480,513452745,1,1⟩],
  [⟨3,163,539,6480,598773798,1,1⟩],
  [⟨3,163,637,6480,687128044,1,1⟩],
  [⟨4,163,735,6480,778887967,1,1⟩],
  [⟨4,163,833,6480,874393217,1,1⟩],
  [⟨4,163,931,6480,973952137,1,1⟩],
  [⟨5,163,1029,6480,1077843130,1,1⟩],
  [⟨5,163,1127,6480,1186316141,1,1⟩],
  [⟨5,163,1225,6480,1299594317,1,2⟩],
  [⟨6,163,1323,6480,1417875801,1,2⟩],
  [⟨6,163,1421,6480,1541335628,1,2⟩],
  [⟨6,163,1519,6480,1670127647,1,2⟩]]
private theorem local_trial76_part0_ok : scanChunk trial76 false 19 3 local_trial76_part0=true := by decide +kernel
private def local_trial76_part1 : List (List Window) := [
  [⟨7,163,1617,6480,1804386424,1,2⟩],
  [⟨7,163,1715,6480,1944229077,1,2⟩],
  [⟨7,163,1813,6480,2089757028,1,2⟩],
  [⟨8,163,1911,6480,2241057626,1,2⟩],
  [⟨8,163,2009,6480,2398205659,1,2⟩],
  [⟨8,163,2107,6480,2561264724,1,2⟩],
  [⟨9,163,2205,6480,2730288477,2,2⟩],
  [⟨9,163,2303,6480,2905321753,2,2⟩],
  [⟨9,163,2401,6480,3086401566,2,2⟩],
  [⟨10,163,2499,6480,3273558002,2,2⟩],
  [⟨10,163,2597,6480,3466815012,2,2⟩],
  [⟨10,163,2695,6480,3666191111,2,2⟩],
  [⟨11,163,2793,6480,3871699995,2,2⟩],
  [⟨11,163,2891,6480,4083351086,2,2⟩],
  [⟨11,163,2989,6480,4301150010,2,2⟩],
  [⟨12,163,3087,6480,4525099014,2,2⟩],
  [⟨12,163,3185,6480,4755197343,2,2⟩],
  [⟨12,163,3283,6480,4991441557,2,2⟩],
  [⟨13,163,3381,6480,5233825818,2,2⟩],
  [⟨13,163,3479,6480,5482342140,2,2⟩]]
private theorem local_trial76_part1_ok : scanChunk trial76 false 39 19 local_trial76_part1=true := by decide +kernel
private def local_trial76_part2 : List (List Window) := [
  [⟨13,163,3577,6480,5736980609,2,2⟩],
  [⟨14,163,3675,6480,5997729576,2,2⟩],
  [⟨14,163,3773,6480,6264575825,2,2⟩],
  [⟨14,163,3871,6480,6537504725,2,2⟩],
  [⟨15,163,3969,6480,6816500357,2,2⟩],
  [⟨15,163,4067,6480,7101545636,2,2⟩],
  [⟨15,163,4165,6480,7392622408,2,2⟩],
  [⟨16,163,4263,6480,7689711544,2,2⟩],
  [⟨16,163,4361,6480,7992793015,2,2⟩],
  [⟨16,163,4459,6480,8301845968,2,2⟩],
  [⟨17,163,4557,6480,8616848786,2,2⟩],
  [⟨17,163,4655,6480,8937779141,2,2⟩],
  [⟨17,163,4753,6480,9264614048,2,2⟩],
  [⟨18,163,4851,6480,9597329904,2,2⟩],
  [⟨18,163,4949,6480,9935902530,2,2⟩],
  [⟨18,163,5047,6480,10280307204,2,2⟩],
  [⟨19,163,5145,6480,10630518690,2,2⟩],
  [⟨19,163,5243,6480,10986511268,2,2⟩],
  [⟨19,163,5341,6480,11348258758,2,2⟩],
  [⟨20,163,5439,6480,11715734539,2,2⟩]]
private theorem local_trial76_part2_ok : scanChunk trial76 false 59 39 local_trial76_part2=true := by decide +kernel
private def local_trial76_part3 : List (List Window) := [
  [⟨20,163,5537,6480,12088911572,2,2⟩],
  [⟨20,163,5635,6480,12467762414,5,2⟩],
  [⟨21,163,5733,6480,12852259234,5,2⟩],
  [⟨21,163,5831,6480,13242373829,5,2⟩],
  [⟨21,163,5929,6480,13638077633,5,2⟩],
  [⟨22,163,6027,6480,14039341729,5,2⟩],
  [⟨22,163,6125,6480,14446136861,5,2⟩],
  [⟨22,163,6223,6480,14858433436,5,2⟩],
  [⟨23,163,6321,6480,15276201542,5,2⟩]]
private theorem local_trial76_part3_ok : scanChunk trial76 false 68 59 local_trial76_part3=true := by decide +kernel
def local_trial76 : List (List Window) := (local_trial76_part0++(local_trial76_part1++(local_trial76_part2++(local_trial76_part3++[]))))

private def remote_trial76_part0 : List (List Window) := [
  [⟨1,81,0,0,0,0,0⟩],
  [⟨2,81,0,0,0,0,0⟩],
  [⟨2,81,0,0,0,0,0⟩],
  [⟨2,81,0,0,0,0,0⟩],
  [⟨3,81,0,0,0,0,0⟩],
  [⟨3,81,0,0,0,0,0⟩],
  [⟨3,81,0,0,0,0,0⟩],
  [⟨4,81,0,0,0,0,0⟩],
  [⟨4,81,0,0,0,0,0⟩],
  [⟨4,81,0,0,0,0,0⟩],
  [⟨5,81,0,0,0,0,0⟩],
  [⟨5,81,0,0,0,0,0⟩],
  [⟨5,81,0,0,0,0,0⟩],
  [⟨6,81,0,0,0,0,0⟩],
  [⟨6,81,0,0,0,0,0⟩],
  [⟨6,81,0,0,0,0,0⟩],
  [⟨7,81,0,0,0,0,0⟩],
  [⟨7,81,0,0,0,0,0⟩],
  [⟨7,81,0,0,0,0,0⟩],
  [⟨8,81,0,0,0,0,0⟩]]
private theorem remote_trial76_part0_ok : scanChunk trial76 true 23 3 remote_trial76_part0=true := by decide +kernel
private def remote_trial76_part1 : List (List Window) := [
  [⟨8,81,0,0,0,0,0⟩],
  [⟨8,81,0,0,0,0,0⟩],
  [⟨9,81,0,0,0,0,0⟩],
  [⟨9,81,0,0,0,0,0⟩],
  [⟨9,81,2401,3200,1434709388,1,1⟩],
  [⟨10,81,2499,3200,1508806344,1,1⟩],
  [⟨10,81,2597,3200,1584684912,1,1⟩],
  [⟨10,81,2695,3200,1662352279,1,1⟩],
  [⟨11,81,2793,3200,1741813142,1,1⟩],
  [⟨11,81,2891,3200,1823069871,1,1⟩],
  [⟨11,81,2989,3200,1906122655,1,1⟩]]
private theorem remote_trial76_part1_ok : scanChunk trial76 true 34 23 remote_trial76_part1=true := by decide +kernel
def remote_trial76 : List (List Window) := (remote_trial76_part0++(remote_trial76_part1++[]))

set_option maxHeartbeats 9000000 in
theorem scan_trial76 : scans trial76 local_trial76 remote_trial76 = true := by
  rw [scans,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,(scanJoin local_trial76_part0_ok (scanJoin local_trial76_part1_ok (scanJoin local_trial76_part2_ok (scanJoin (M:=[]) local_trial76_part3_ok (by decide +kernel)))))⟩,(scanJoin remote_trial76_part0_ok (scanJoin (M:=[]) remote_trial76_part1_ok (by decide +kernel)))⟩

end Aster71.Tests
end
end

/- AsterWindows7871 -/
section
/-! All width intervals for the trial at rate 78, offsets 13 and 5, initial row count 2. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
variable {a b u v i j m n l r t z s y w d c : ℕ} {W V : Trial}

private def local_trial78_part0 : List (List Window) := [
  [⟨7,11,240,400,27811948,1,1⟩,⟨12,21,440,800,69124943,1,1⟩,⟨22,42,840,1640,98746113,1,1⟩,⟨43,84,1680,3320,140367660,1,1⟩,⟨85,167,3360,6640,198491725,1,1⟩],
  [⟨2,43,147,1680,79408605,4,1⟩,⟨44,84,1720,3320,196617075,1,1⟩,⟨85,167,3360,6640,278293264,1,1⟩],
  [⟨2,167,245,6640,359146046,4,1⟩],
  [⟨2,167,343,6640,441703576,1,1⟩],
  [⟨3,167,441,6640,526488189,1,1⟩],
  [⟨3,167,539,6640,613960680,1,1⟩],
  [⟨3,167,637,6640,704539360,1,1⟩],
  [⟨4,167,735,6640,798606383,1,2⟩],
  [⟨4,167,833,6640,896510350,1,2⟩],
  [⟨4,167,931,6640,998567862,1,2⟩],
  [⟨5,167,1029,6640,1105064905,1,2⟩],
  [⟨5,167,1127,6640,1216258359,1,2⟩],
  [⟨5,167,1225,6640,1332377673,1,2⟩],
  [⟨6,167,1323,6640,1453626711,1,2⟩]]
private theorem local_trial78_part0_ok : scanChunk trial78 false 17 3 local_trial78_part0=true := by decide +kernel
private def local_trial78_part1 : List (List Window) := [
  [⟨6,167,1421,6640,1580185672,1,2⟩],
  [⟨6,167,1519,6640,1712213056,1,2⟩],
  [⟨7,167,1617,6640,1849847610,1,2⟩],
  [⟨7,167,1715,6640,1993210203,1,2⟩],
  [⟨7,167,1813,6640,2142405615,4,2⟩],
  [⟨8,167,1911,6640,2297524205,4,2⟩],
  [⟨8,167,2009,6640,2458643453,4,2⟩],
  [⟨8,167,2107,6640,2625829368,4,2⟩],
  [⟨9,167,2205,6640,2799137765,4,2⟩],
  [⟨9,167,2303,6640,2978615414,2,2⟩],
  [⟨9,167,2401,6640,3164301067,2,2⟩],
  [⟨10,167,2499,6640,3356226374,2,2⟩],
  [⟨10,167,2597,6640,3554416694,2,2⟩],
  [⟨10,167,2695,6640,3758891813,2,2⟩],
  [⟨11,167,2793,6640,3969666580,2,2⟩],
  [⟨11,167,2891,6640,4186751462,2,2⟩],
  [⟨11,167,2989,6640,4410153036,2,2⟩],
  [⟨12,167,3087,6640,4639874424,2,2⟩],
  [⟨12,167,3185,6640,4875915667,2,2⟩],
  [⟨12,167,3283,6640,5118274062,2,2⟩]]
private theorem local_trial78_part1_ok : scanChunk trial78 false 37 17 local_trial78_part1=true := by decide +kernel
private def local_trial78_part2 : List (List Window) := [
  [⟨13,167,3381,6640,5366944451,2,2⟩],
  [⟨13,167,3479,6640,5621919481,2,2⟩],
  [⟨13,167,3577,6640,5883189828,2,2⟩],
  [⟨14,167,3675,6640,6150744395,2,2⟩],
  [⟨14,167,3773,6640,6424570486,2,2⟩],
  [⟨14,167,3871,6640,6704653961,2,2⟩],
  [⟨15,167,3969,6640,6990979370,2,2⟩],
  [⟨15,167,4067,6640,7283530074,2,2⟩],
  [⟨15,167,4165,6640,7582288346,2,2⟩],
  [⟨16,167,4263,6640,7887235468,2,2⟩],
  [⟨16,167,4361,6640,8198351811,2,2⟩],
  [⟨16,167,4459,6640,8515616908,2,2⟩],
  [⟨17,167,4557,6640,8839009520,2,2⟩],
  [⟨17,167,4655,6640,9168507688,2,2⟩],
  [⟨17,167,4753,6640,9504088790,2,2⟩],
  [⟨18,167,4851,6640,9845729581,2,2⟩],
  [⟨18,167,4949,6640,10193406235,2,2⟩],
  [⟨18,167,5047,6640,10547094380,6,2⟩],
  [⟨19,167,5145,6640,10906769129,6,2⟩],
  [⟨19,167,5243,6640,11272405111,6,2⟩]]
private theorem local_trial78_part2_ok : scanChunk trial78 false 57 37 local_trial78_part2=true := by decide +kernel
private def local_trial78_part3 : List (List Window) := [
  [⟨19,167,5341,6640,11643976492,6,2⟩],
  [⟨20,167,5439,6640,12021456999,7,2⟩],
  [⟨20,167,5537,6640,12404819941,7,2⟩],
  [⟨20,167,5635,6640,12794038226,7,2⟩],
  [⟨21,167,5733,6640,13189084376,7,8⟩],
  [⟨21,167,5831,6640,13589930541,8,8⟩],
  [⟨21,167,5929,6640,13996548516,8,8⟩],
  [⟨22,167,6027,6640,14408909746,8,9⟩],
  [⟨22,167,6125,6640,14826985338,8,9⟩],
  [⟨22,167,6223,6640,15250746075,9,9⟩],
  [⟨23,167,6321,6640,15680162415,9,10⟩],
  [⟨23,167,6419,6640,16115204506,10,10⟩],
  [⟨23,167,6517,6640,16555842188,10,11⟩],
  [⟨24,167,6615,6640,17002045001,11,11⟩]]
private theorem local_trial78_part3_ok : scanChunk trial78 false 71 57 local_trial78_part3=true := by decide +kernel
def local_trial78 : List (List Window) := (local_trial78_part0++(local_trial78_part1++(local_trial78_part2++(local_trial78_part3++[]))))

private def remote_trial78_part0 : List (List Window) := [
  [⟨1,83,0,0,0,0,0⟩],
  [⟨2,83,0,0,0,0,0⟩],
  [⟨2,83,0,0,0,0,0⟩],
  [⟨2,83,0,0,0,0,0⟩],
  [⟨3,83,0,0,0,0,0⟩],
  [⟨3,83,0,0,0,0,0⟩],
  [⟨3,83,0,0,0,0,0⟩],
  [⟨4,83,0,0,0,0,0⟩],
  [⟨4,83,0,0,0,0,0⟩],
  [⟨4,83,0,0,0,0,0⟩],
  [⟨5,83,0,0,0,0,0⟩],
  [⟨5,83,0,0,0,0,0⟩],
  [⟨5,83,0,0,0,0,0⟩],
  [⟨6,83,0,0,0,0,0⟩],
  [⟨6,83,0,0,0,0,0⟩],
  [⟨6,83,0,0,0,0,0⟩],
  [⟨7,83,0,0,0,0,0⟩],
  [⟨7,83,0,0,0,0,0⟩],
  [⟨7,83,0,0,0,0,0⟩],
  [⟨8,83,0,0,0,0,0⟩]]
private theorem remote_trial78_part0_ok : scanChunk trial78 true 23 3 remote_trial78_part0=true := by decide +kernel
private def remote_trial78_part1 : List (List Window) := [
  [⟨8,83,0,0,0,0,0⟩],
  [⟨8,83,0,0,0,0,0⟩],
  [⟨9,83,0,0,0,0,0⟩],
  [⟨9,83,0,0,0,0,0⟩],
  [⟨9,83,2401,3280,1471265614,1,1⟩],
  [⟨10,83,2499,3280,1547302735,1,1⟩],
  [⟨10,83,2597,3280,1625177140,1,1⟩],
  [⟨10,83,2695,3280,1704897014,1,1⟩],
  [⟨11,83,2793,3280,1786468006,1,1⟩],
  [⟨11,83,2891,3280,1869893388,1,1⟩],
  [⟨11,83,2989,3280,1955174214,1,1⟩],
  [⟨12,83,3087,3280,2042309458,1,1⟩],
  [⟨12,83,3185,3280,2131296147,1,1⟩]]
private theorem remote_trial78_part1_ok : scanChunk trial78 true 36 23 remote_trial78_part1=true := by decide +kernel
def remote_trial78 : List (List Window) := (remote_trial78_part0++(remote_trial78_part1++[]))

set_option maxHeartbeats 9000000 in
theorem scan_trial78 : scans trial78 local_trial78 remote_trial78 = true := by
  rw [scans,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,(scanJoin local_trial78_part0_ok (scanJoin local_trial78_part1_ok (scanJoin local_trial78_part2_ok (scanJoin (M:=[]) local_trial78_part3_ok (by decide +kernel)))))⟩,(scanJoin remote_trial78_part0_ok (scanJoin (M:=[]) remote_trial78_part1_ok (by decide +kernel)))⟩

end Aster71.Tests
end
end

/- AsterWindows8071 -/
section
/-! All width intervals for the trial at rate 80, offsets 12 and 5, initial row count 1. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
variable {a b u v i j m n l r t z s y w d c : ℕ} {W V : Trial}

private def local_trial80_part0 : List (List Window) := [
  [⟨8,8,280,280,23658346,1,1⟩,⟨9,9,320,320,44582194,1,1⟩,⟨10,11,360,400,49729741,1,1⟩,⟨12,21,440,800,70005352,1,1⟩,⟨22,42,840,1640,100003490,1,1⟩,⟨43,84,1680,3320,142154163,1,1⟩,⟨85,168,3360,6680,201620599,1,1⟩],
  [⟨2,22,147,840,57117360,4,1⟩,⟨23,43,880,1680,141869184,1,1⟩,⟨44,85,1720,3360,200305291,1,1⟩,⟨86,168,3400,6680,282659805,1,1⟩],
  [⟨2,168,245,6680,364741358,4,1⟩],
  [⟨2,168,343,6680,448520330,1,1⟩],
  [⟨3,168,441,6680,534519296,1,1⟩],
  [⟨3,168,539,6680,623199158,1,1⟩],
  [⟨3,168,637,6680,714978549,1,1⟩],
  [⟨4,168,735,6680,810240283,1,2⟩],
  [⟨4,168,833,6680,909333986,1,2⟩],
  [⟨4,168,931,6680,1012577623,1,2⟩],
  [⟨5,168,1029,6680,1120258844,1,2⟩]]
private theorem local_trial80_part0_ok : scanChunk trial80 false 14 3 local_trial80_part0=true := by decide +kernel
private def local_trial80_part1 : List (List Window) := [
  [⟨5,168,1127,6680,1232636430,1,2⟩],
  [⟨5,168,1225,6680,1349941918,1,2⟩],
  [⟨6,168,1323,6680,1472381379,1,2⟩],
  [⟨6,168,1421,6680,1600137293,1,2⟩],
  [⟨6,168,1519,6680,1733370465,1,2⟩],
  [⟨7,168,1617,6680,1872221930,1,2⟩],
  [⟨7,168,1715,6680,2016814799,1,2⟩],
  [⟨7,168,1813,6680,2167256021,4,2⟩],
  [⟨8,168,1911,6680,2323638036,4,2⟩],
  [⟨8,168,2009,6680,2486040300,4,2⟩],
  [⟨8,168,2107,6680,2654530691,4,2⟩],
  [⟨9,168,2205,6680,2829166777,4,2⟩],
  [⟨9,168,2303,6680,3009996970,2,2⟩],
  [⟨9,168,2401,6680,3197061548,2,2⟩],
  [⟨10,168,2499,6680,3390393580,2,2⟩],
  [⟨10,168,2597,6680,3590019738,2,2⟩],
  [⟨10,168,2695,6680,3795961023,2,2⟩],
  [⟨11,168,2793,6680,4008233405,2,2⟩],
  [⟨11,168,2891,6680,4226848385,2,2⟩],
  [⟨11,168,2989,6680,4451813493,2,2⟩]]
private theorem local_trial80_part1_ok : scanChunk trial80 false 34 14 local_trial80_part1=true := by decide +kernel
private def local_trial80_part2 : List (List Window) := [
  [⟨12,168,3087,6680,4683132730,2,2⟩],
  [⟨12,168,3185,6680,4920806945,2,2⟩],
  [⟨12,168,3283,6680,5164834181,2,2⟩],
  [⟨13,168,3381,6680,5415209968,2,2⟩],
  [⟨13,168,3479,6680,5671927587,2,2⟩],
  [⟨13,168,3577,6680,5934978300,2,2⟩],
  [⟨14,168,3675,6680,6204351552,2,2⟩],
  [⟨14,168,3773,6680,6480035148,2,2⟩],
  [⟨14,168,3871,6680,6762015414,2,2⟩],
  [⟨15,168,3969,6680,7050277331,2,2⟩],
  [⟨15,168,4067,6680,7344804661,2,2⟩],
  [⟨15,168,4165,6680,7645580052,2,2⟩],
  [⟨16,168,4263,6680,7952585134,2,2⟩],
  [⟨16,168,4361,6680,8265800606,2,2⟩],
  [⟨16,168,4459,6680,8585206307,2,2⟩],
  [⟨17,168,4557,6680,8910781284,2,2⟩],
  [⟨17,168,4655,6680,9242503851,2,2⟩],
  [⟨17,168,4753,6680,9580351641,2,2⟩],
  [⟨18,168,4851,6680,9924301650,2,2⟩],
  [⟨18,168,4949,6680,10274330283,2,2⟩]]
private theorem local_trial80_part2_ok : scanChunk trial80 false 54 34 local_trial80_part2=true := by decide +kernel
private def local_trial80_part3 : List (List Window) := [
  [⟨18,168,5047,6680,10630413386,2,2⟩],
  [⟨19,168,5145,6680,10992526281,2,2⟩],
  [⟨19,168,5243,6680,11360643795,6,2⟩],
  [⟨19,168,5341,6680,11734740285,6,2⟩],
  [⟨20,168,5439,6680,12114789663,7,2⟩],
  [⟨20,168,5537,6680,12500765414,7,2⟩],
  [⟨20,168,5635,6680,12892640616,7,2⟩],
  [⟨21,168,5733,6680,13290387959,7,2⟩],
  [⟨21,168,5831,6680,13693979753,8,8⟩],
  [⟨21,168,5929,6680,14103387949,8,8⟩],
  [⟨22,168,6027,6680,14518584145,8,9⟩],
  [⟨22,168,6125,6680,14939539600,8,9⟩],
  [⟨22,168,6223,6680,15366225242,9,9⟩],
  [⟨23,168,6321,6680,15798611674,9,10⟩],
  [⟨23,168,6419,6680,16236669186,10,10⟩],
  [⟨23,168,6517,6680,16680367759,10,11⟩],
  [⟨24,168,6615,6680,17129677072,11,11⟩]]
private theorem local_trial80_part3_ok : scanChunk trial80 false 71 54 local_trial80_part3=true := by decide +kernel
def local_trial80 : List (List Window) := (local_trial80_part0++(local_trial80_part1++(local_trial80_part2++(local_trial80_part3++[]))))

private def remote_trial80_part0 : List (List Window) := [
  [⟨1,84,0,0,0,0,0⟩],
  [⟨2,84,0,0,0,0,0⟩],
  [⟨2,84,0,0,0,0,0⟩],
  [⟨2,84,0,0,0,0,0⟩],
  [⟨3,84,0,0,0,0,0⟩],
  [⟨3,84,0,0,0,0,0⟩],
  [⟨3,84,0,0,0,0,0⟩],
  [⟨4,84,0,0,0,0,0⟩],
  [⟨4,84,0,0,0,0,0⟩],
  [⟨4,84,0,0,0,0,0⟩],
  [⟨5,84,0,0,0,0,0⟩],
  [⟨5,84,0,0,0,0,0⟩],
  [⟨5,84,0,0,0,0,0⟩],
  [⟨6,84,0,0,0,0,0⟩],
  [⟨6,84,0,0,0,0,0⟩],
  [⟨6,84,0,0,0,0,0⟩],
  [⟨7,84,0,0,0,0,0⟩],
  [⟨7,84,0,0,0,0,0⟩],
  [⟨7,84,0,0,0,0,0⟩],
  [⟨8,84,0,0,0,0,0⟩]]
private theorem remote_trial80_part0_ok : scanChunk trial80 true 23 3 remote_trial80_part0=true := by decide +kernel
private def remote_trial80_part1 : List (List Window) := [
  [⟨8,84,0,0,0,0,0⟩],
  [⟨8,84,0,0,0,0,0⟩],
  [⟨9,84,0,0,0,0,0⟩],
  [⟨9,84,0,0,0,0,0⟩],
  [⟨9,84,2401,3320,1495735695,1,1⟩],
  [⟨10,84,2499,3320,1572901872,1,1⟩],
  [⟨10,84,2597,3320,1651928424,1,1⟩],
  [⟨10,84,2695,3320,1732824229,1,1⟩],
  [⟨11,84,2793,3320,1815595601,1,1⟩],
  [⟨11,84,2891,3320,1900246460,1,1⟩],
  [⟨11,84,2989,3320,1986778478,1,1⟩],
  [⟨12,84,3087,3320,2075191227,1,1⟩],
  [⟨12,84,3185,3320,2165482311,1,1⟩]]
private theorem remote_trial80_part1_ok : scanChunk trial80 true 36 23 remote_trial80_part1=true := by decide +kernel
def remote_trial80 : List (List Window) := (remote_trial80_part0++(remote_trial80_part1++[]))

set_option maxHeartbeats 9000000 in
theorem scan_trial80 : scans trial80 local_trial80 remote_trial80 = true := by
  rw [scans,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,(scanJoin local_trial80_part0_ok (scanJoin local_trial80_part1_ok (scanJoin local_trial80_part2_ok (scanJoin (M:=[]) local_trial80_part3_ok (by decide +kernel)))))⟩,(scanJoin remote_trial80_part0_ok (scanJoin (M:=[]) remote_trial80_part1_ok (by decide +kernel)))⟩

end Aster71.Tests
end
end

/- AsterWindows8871 -/
section
/-! All width intervals for the trial at rate 88, offsets 12 and 8, initial row count 4. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
variable {a b u v i j m n l r t z s y w d c : ℕ} {W V : Trial}

private def local_trial88_part0 : List (List Window) := [
  [⟨1,11,49,400,52156732,1,1⟩,⟨12,21,440,800,73421492,1,1⟩,⟨22,42,840,1640,104882364,1,1⟩,⟨43,84,1680,3320,149086253,1,1⟩,⟨85,168,3360,6680,211443503,1,1⟩],
  [⟨2,85,147,3360,210040047,1,1⟩,⟨86,168,3400,6680,296338506,1,1⟩],
  [⟨2,168,245,6680,382203725,1,1⟩],
  [⟨2,168,343,6680,469682934,1,1⟩],
  [⟨3,168,441,6680,559284258,1,1⟩],
  [⟨3,168,539,6680,651454943,1,1⟩],
  [⟨3,168,637,6680,746602017,1,1⟩],
  [⟨4,168,735,6680,845099187,1,1⟩],
  [⟨4,168,833,6680,947289552,1,1⟩],
  [⟨4,168,931,6680,1053487046,1,1⟩],
  [⟨5,168,1029,6680,1163977564,1,1⟩],
  [⟨5,168,1127,6680,1279020147,1,1⟩],
  [⟨5,168,1225,6680,1398848293,1,1⟩],
  [⟨6,168,1323,6680,1523671436,1,1⟩],
  [⟨6,168,1421,6680,1653676514,1,2⟩]]
private theorem local_trial88_part0_ok : scanChunk trial88 false 18 3 local_trial88_part0=true := by decide +kernel
private def local_trial88_part1 : List (List Window) := [
  [⟨6,168,1519,6680,1789029618,1,2⟩],
  [⟨7,168,1617,6680,1929877652,1,2⟩],
  [⟨7,168,1715,6680,2076349970,1,2⟩],
  [⟨7,168,1813,6680,2228559959,1,2⟩],
  [⟨8,168,1911,6680,2386606555,1,2⟩],
  [⟨8,168,2009,6680,2550575653,1,2⟩],
  [⟨8,168,2107,6680,2720541421,1,2⟩],
  [⟨9,168,2205,6680,2896567514,1,2⟩],
  [⟨9,168,2303,6680,3078708169,2,2⟩],
  [⟨9,168,2401,6680,3267009209,2,2⟩],
  [⟨10,168,2499,6680,3461508943,2,2⟩],
  [⟨10,168,2597,6680,3662238973,2,2⟩],
  [⟨10,168,2695,6680,3869224920,2,2⟩],
  [⟨11,168,2793,6680,4082487065,2,2⟩],
  [⟨11,168,2891,6680,4302040924,2,2⟩],
  [⟨11,168,2989,6680,4527897759,2,2⟩],
  [⟨12,168,3087,6680,4760065029,2,2⟩],
  [⟨12,168,3185,6680,4998546789,2,2⟩],
  [⟨12,168,3283,6680,5243344045,2,2⟩],
  [⟨13,168,3381,6680,5494455066,2,2⟩]]
private theorem local_trial88_part1_ok : scanChunk trial88 false 38 18 local_trial88_part1=true := by decide +kernel
private def local_trial88_part2 : List (List Window) := [
  [⟨13,168,3479,6680,5751875663,2,2⟩],
  [⟨13,168,3577,6680,6015599436,2,2⟩],
  [⟨14,168,3675,6680,6285617984,2,2⟩],
  [⟨14,168,3773,6680,6561921106,2,2⟩],
  [⟨14,168,3871,6680,6844496963,2,2⟩],
  [⟨15,168,3969,6680,7133332233,2,2⟩],
  [⟨15,168,4067,6680,7428412245,2,2⟩],
  [⟨15,168,4165,6680,7729721093,2,2⟩],
  [⟨16,168,4263,6680,8037241746,2,2⟩],
  [⟨16,168,4361,6680,8350956138,2,2⟩],
  [⟨16,168,4459,6680,8670845252,2,2⟩],
  [⟨17,168,4557,6680,8996889194,2,2⟩],
  [⟨17,168,4655,6680,9329067257,2,2⟩],
  [⟨17,168,4753,6680,9667357983,2,2⟩],
  [⟨18,168,4851,6680,10011739212,2,2⟩],
  [⟨18,168,4949,6680,10362188128,2,2⟩],
  [⟨18,168,5047,6680,10718681304,2,2⟩],
  [⟨19,168,5145,6680,11081194737,2,2⟩],
  [⟨19,168,5243,6680,11449703880,2,2⟩],
  [⟨19,168,5341,6680,11824183676,2,2⟩]]
private theorem local_trial88_part2_ok : scanChunk trial88 false 58 38 local_trial88_part2=true := by decide +kernel
private def local_trial88_part3 : List (List Window) := [
  [⟨20,168,5439,6680,12204608577,2,2⟩],
  [⟨20,168,5537,6680,12590952578,2,2⟩],
  [⟨20,168,5635,6680,12983189229,2,2⟩],
  [⟨21,168,5733,6680,13381291659,2,2⟩],
  [⟨21,168,5831,6680,13785232592,2,2⟩],
  [⟨21,168,5929,6680,14194984365,2,2⟩],
  [⟨22,168,6027,6680,14610518936,2,2⟩],
  [⟨22,168,6125,6680,15031807901,2,2⟩],
  [⟨22,168,6223,6680,15458822505,6,2⟩],
  [⟨23,168,6321,6680,15891533648,6,2⟩]]
private theorem local_trial88_part3_ok : scanChunk trial88 false 68 58 local_trial88_part3=true := by decide +kernel
def local_trial88 : List (List Window) := (local_trial88_part0++(local_trial88_part1++(local_trial88_part2++(local_trial88_part3++[]))))

private def remote_trial88_part0 : List (List Window) := [
  [⟨1,84,0,0,0,0,0⟩],
  [⟨2,84,0,0,0,0,0⟩],
  [⟨2,84,0,0,0,0,0⟩],
  [⟨2,84,0,0,0,0,0⟩],
  [⟨3,84,0,0,0,0,0⟩],
  [⟨3,84,0,0,0,0,0⟩],
  [⟨3,84,0,0,0,0,0⟩],
  [⟨4,84,0,0,0,0,0⟩],
  [⟨4,84,0,0,0,0,0⟩],
  [⟨4,84,0,0,0,0,0⟩],
  [⟨5,84,0,0,0,0,0⟩],
  [⟨5,84,0,0,0,0,0⟩],
  [⟨5,84,0,0,0,0,0⟩],
  [⟨6,84,0,0,0,0,0⟩],
  [⟨6,84,0,0,0,0,0⟩],
  [⟨6,84,0,0,0,0,0⟩],
  [⟨7,84,0,0,0,0,0⟩],
  [⟨7,84,0,0,0,0,0⟩],
  [⟨7,84,0,0,0,0,0⟩],
  [⟨8,84,0,0,0,0,0⟩]]
private theorem remote_trial88_part0_ok : scanChunk trial88 true 23 3 remote_trial88_part0=true := by decide +kernel
private def remote_trial88_part1 : List (List Window) := [
  [⟨8,84,0,0,0,0,0⟩],
  [⟨8,84,0,0,0,0,0⟩],
  [⟨9,84,0,0,0,0,0⟩],
  [⟨9,84,0,0,0,0,0⟩],
  [⟨9,84,0,0,0,0,0⟩],
  [⟨10,84,2499,3320,1622829199,1,1⟩],
  [⟨10,84,2597,3320,1703091926,1,1⟩],
  [⟨10,84,2695,3320,1785188918,1,1⟩],
  [⟨11,84,2793,3320,1869127939,1,1⟩],
  [⟨11,84,2891,3320,1954914353,1,1⟩],
  [⟨11,84,2989,3320,2042551266,1,1⟩]]
private theorem remote_trial88_part1_ok : scanChunk trial88 true 34 23 remote_trial88_part1=true := by decide +kernel
def remote_trial88 : List (List Window) := (remote_trial88_part0++(remote_trial88_part1++[]))

set_option maxHeartbeats 9000000 in
theorem scan_trial88 : scans trial88 local_trial88 remote_trial88 = true := by
  rw [scans,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,(scanJoin local_trial88_part0_ok (scanJoin local_trial88_part1_ok (scanJoin local_trial88_part2_ok (scanJoin (M:=[]) local_trial88_part3_ok (by decide +kernel)))))⟩,(scanJoin remote_trial88_part0_ok (scanJoin (M:=[]) remote_trial88_part1_ok (by decide +kernel)))⟩

end Aster71.Tests
end
end

/- AsterWindows9771 -/
section
/-! All width intervals for the trial at rate 97, offsets 6 and 9, initial row count 6. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
variable {a b u v i j m n l r t z s y w d c : ℕ} {W V : Trial}

private def local_trial97_part0 : List (List Window) := [
  [⟨1,11,49,400,54758671,1,1⟩,⟨12,22,440,840,78970242,1,1⟩,⟨23,44,880,1720,112755717,1,1⟩,⟨45,87,1760,3440,159317731,1,1⟩,⟨88,174,3480,6920,225929521,1,1⟩],
  [⟨2,88,147,3480,224374402,1,1⟩,⟨89,174,3520,6920,316572361,1,1⟩],
  [⟨2,174,245,6920,408170330,1,1⟩],
  [⟨2,174,343,6920,501383644,1,1⟩],
  [⟨3,174,441,6920,596729774,1,1⟩],
  [⟨3,174,539,6920,694663587,1,1⟩],
  [⟨3,174,637,6920,795599607,1,1⟩],
  [⟨4,174,735,6920,899919455,1,1⟩],
  [⟨4,174,833,6920,1007974740,1,1⟩],
  [⟨4,174,931,6920,1120088499,1,1⟩],
  [⟨5,174,1029,6920,1236556244,1,1⟩],
  [⟨5,174,1127,6920,1357647020,1,1⟩],
  [⟨5,174,1225,6920,1483604587,1,1⟩],
  [⟨6,174,1323,6920,1614648744,1,1⟩],
  [⟨6,174,1421,6920,1750976776,1,1⟩]]
private theorem local_trial97_part0_ok : scanChunk trial97 false 18 3 local_trial97_part0=true := by decide +kernel
private def local_trial97_part1 : List (List Window) := [
  [⟨6,174,1519,6920,1892764979,1,1⟩],
  [⟨7,174,1617,6920,2040170220,1,2⟩],
  [⟨7,174,1715,6920,2193331496,1,2⟩],
  [⟨7,174,1813,6920,2352371455,1,2⟩],
  [⟨8,174,1911,6920,2517397860,1,2⟩],
  [⟨8,174,2009,6920,2688504980,1,2⟩],
  [⟨8,174,2107,6920,2865774881,1,2⟩],
  [⟨9,174,2205,6920,3049278637,1,2⟩],
  [⟨9,174,2303,6920,3239077429,2,2⟩],
  [⟨9,174,2401,6920,3435223564,2,2⟩],
  [⟨10,174,2499,6920,3637761381,2,2⟩],
  [⟨10,174,2597,6920,3846728091,2,2⟩],
  [⟨10,174,2695,6920,4062154512,2,2⟩],
  [⟨11,174,2793,6920,4284065747,2,2⟩],
  [⟨11,174,2891,6920,4512481774,2,2⟩],
  [⟨11,174,2989,6920,4747417986,2,2⟩],
  [⟨12,174,3087,6920,4988885662,2,2⟩],
  [⟨12,174,3185,6920,5236892396,2,2⟩],
  [⟨12,174,3283,6920,5491442468,2,2⟩],
  [⟨13,174,3381,6920,5752537182,2,2⟩]]
private theorem local_trial97_part1_ok : scanChunk trial97 false 38 18 local_trial97_part1=true := by decide +kernel
private def local_trial97_part2 : List (List Window) := [
  [⟨13,174,3479,6920,6020175163,2,2⟩],
  [⟨13,174,3577,6920,6294352617,2,2⟩],
  [⟨14,174,3675,6920,6575063572,2,2⟩],
  [⟨14,174,3773,6920,6862300082,2,2⟩],
  [⟨14,174,3871,6920,7156052411,2,2⟩],
  [⟨15,174,3969,6920,7456309198,2,2⟩],
  [⟨15,174,4067,6920,7763057607,2,2⟩],
  [⟨15,174,4165,6920,8076283451,2,2⟩],
  [⟨16,174,4263,6920,8395971311,2,2⟩],
  [⟨16,174,4361,6920,8722104638,2,2⟩],
  [⟨16,174,4459,6920,9054665846,2,2⟩],
  [⟨17,174,4557,6920,9393636391,2,2⟩],
  [⟨17,174,4655,6920,9738996849,2,2⟩],
  [⟨17,174,4753,6920,10090726974,2,2⟩],
  [⟨18,174,4851,6920,10448805766,2,2⟩],
  [⟨18,174,4949,6920,10813211513,2,2⟩],
  [⟨18,174,5047,6920,11183921844,2,2⟩],
  [⟨19,174,5145,6920,11560913771,2,2⟩],
  [⟨19,174,5243,6920,11944163724,2,2⟩],
  [⟨19,174,5341,6920,12333647584,2,2⟩]]
private theorem local_trial97_part2_ok : scanChunk trial97 false 58 38 local_trial97_part2=true := by decide +kernel
private def local_trial97_part3 : List (List Window) := [
  [⟨20,174,5439,6920,12729340716,2,2⟩],
  [⟨20,174,5537,6920,13131217996,2,2⟩],
  [⟨20,174,5635,6920,13539253832,2,2⟩],
  [⟨21,174,5733,6920,13953422191,2,2⟩],
  [⟨21,174,5831,6920,14373696613,2,2⟩],
  [⟨21,174,5929,6920,14800050233,2,2⟩],
  [⟨22,174,6027,6920,15232455797,2,2⟩],
  [⟨22,174,6125,6920,15670885672,2,2⟩],
  [⟨22,174,6223,6920,16115311865,2,2⟩]]
private theorem local_trial97_part3_ok : scanChunk trial97 false 67 58 local_trial97_part3=true := by decide +kernel
def local_trial97 : List (List Window) := (local_trial97_part0++(local_trial97_part1++(local_trial97_part2++(local_trial97_part3++[]))))

private def remote_trial97_part0 : List (List Window) := [
  [⟨1,87,0,0,0,0,0⟩],
  [⟨2,87,0,0,0,0,0⟩],
  [⟨2,87,0,0,0,0,0⟩],
  [⟨2,87,0,0,0,0,0⟩],
  [⟨3,87,0,0,0,0,0⟩],
  [⟨3,87,0,0,0,0,0⟩],
  [⟨3,87,0,0,0,0,0⟩],
  [⟨4,87,0,0,0,0,0⟩],
  [⟨4,87,0,0,0,0,0⟩],
  [⟨4,87,0,0,0,0,0⟩],
  [⟨5,87,0,0,0,0,0⟩],
  [⟨5,87,0,0,0,0,0⟩],
  [⟨5,87,0,0,0,0,0⟩],
  [⟨6,87,0,0,0,0,0⟩],
  [⟨6,87,0,0,0,0,0⟩],
  [⟨6,87,0,0,0,0,0⟩],
  [⟨7,87,0,0,0,0,0⟩],
  [⟨7,87,0,0,0,0,0⟩],
  [⟨7,87,0,0,0,0,0⟩],
  [⟨8,87,0,0,0,0,0⟩]]
private theorem remote_trial97_part0_ok : scanChunk trial97 true 23 3 remote_trial97_part0=true := by decide +kernel
private def remote_trial97_part1 : List (List Window) := [
  [⟨8,87,0,0,0,0,0⟩],
  [⟨8,87,0,0,0,0,0⟩],
  [⟨9,87,0,0,0,0,0⟩],
  [⟨9,87,0,0,0,0,0⟩],
  [⟨9,87,0,0,0,0,0⟩],
  [⟨10,87,0,0,0,0,0⟩],
  [⟨10,87,2597,3440,1801052281,1,1⟩],
  [⟨10,87,2695,3440,1887110380,1,1⟩],
  [⟨11,87,2793,3440,1975071882,1,1⟩],
  [⟨11,87,2891,3440,2064944452,1,1⟩],
  [⟨11,87,2989,3440,2156733432,1,1⟩]]
private theorem remote_trial97_part1_ok : scanChunk trial97 true 34 23 remote_trial97_part1=true := by decide +kernel
def remote_trial97 : List (List Window) := (remote_trial97_part0++(remote_trial97_part1++[]))

set_option maxHeartbeats 9000000 in
theorem scan_trial97 : scans trial97 local_trial97 remote_trial97 = true := by
  rw [scans,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,(scanJoin local_trial97_part0_ok (scanJoin local_trial97_part1_ok (scanJoin local_trial97_part2_ok (scanJoin (M:=[]) local_trial97_part3_ok (by decide +kernel)))))⟩,(scanJoin remote_trial97_part0_ok (scanJoin (M:=[]) remote_trial97_part1_ok (by decide +kernel)))⟩

end Aster71.Tests
end
end

/- AsterWindows9971 -/
section
/-! All width intervals for the trial at rate 99, offsets 8 and 5, initial row count 1. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
variable {a b u v i j m n l r t z s y w d c : ℕ} {W V : Trial}

private def local_trial99_part0 : List (List Window) := [
  [⟨12,22,440,840,45187600,1,1⟩,⟨23,43,880,1680,112584770,1,1⟩,⟨44,86,1720,3400,160013356,1,1⟩,⟨87,172,3440,6840,226919358,1,1⟩],
  [⟨6,6,200,200,32035076,1,1⟩,⟨7,7,240,240,61517825,1,1⟩,⟨8,12,280,440,81931696,1,1⟩,⟨13,23,480,880,114715304,1,1⟩,⟨24,44,920,1720,159636929,1,1⟩,⟨45,87,1760,3440,225362858,1,1⟩,⟨88,172,3480,6840,317932804,1,1⟩],
  [⟨2,87,245,3440,290053213,4,1⟩,⟨88,172,3480,6840,409867158,1,1⟩],
  [⟨2,172,343,6840,503371526,4,1⟩],
  [⟨3,172,441,6840,598952530,1,1⟩],
  [⟨3,172,539,6840,697054975,1,1⟩],
  [⟨3,172,637,6840,798084311,1,1⟩],
  [⟨4,172,735,6840,902414168,1,1⟩],
  [⟨4,172,833,6840,1010389275,1,1⟩],
  [⟨4,172,931,6840,1122326876,1,1⟩]]
private theorem local_trial99_part0_ok : scanChunk trial99 false 13 3 local_trial99_part0=true := by decide +kernel
private def local_trial99_part1 : List (List Window) := [
  [⟨5,172,1029,6840,1238517727,1,2⟩],
  [⟨5,172,1127,6840,1359227077,1,2⟩],
  [⟨5,172,1225,6840,1484695755,1,2⟩],
  [⟨6,172,1323,6840,1615141396,1,2⟩],
  [⟨6,172,1421,6840,1750759784,1,2⟩],
  [⟨6,172,1519,6840,1891726280,1,2⟩],
  [⟨7,172,1617,6840,2038197284,1,2⟩],
  [⟨7,172,1715,6840,2190311712,1,2⟩],
  [⟨7,172,1813,6840,2348192438,1,2⟩],
  [⟨8,172,1911,6840,2511947690,1,2⟩],
  [⟨8,172,2009,6840,2681672384,4,2⟩],
  [⟨8,172,2107,6840,2857449367,4,2⟩],
  [⟨9,172,2205,6840,3039350585,4,2⟩],
  [⟨9,172,2303,6840,3227438150,4,2⟩],
  [⟨9,172,2401,6840,3421765329,2,2⟩],
  [⟨10,172,2499,6840,3622377438,2,2⟩],
  [⟨10,172,2597,6840,3829312650,2,2⟩],
  [⟨10,172,2695,6840,4042602734,2,2⟩],
  [⟨11,172,2793,6840,4262273706,2,2⟩],
  [⟨11,172,2891,6840,4488346429,2,2⟩]]
private theorem local_trial99_part1_ok : scanChunk trial99 false 33 13 local_trial99_part1=true := by decide +kernel
private def local_trial99_part2 : List (List Window) := [
  [⟨11,172,2989,6840,4720837136,2,2⟩],
  [⟨12,172,3087,6840,4959757905,2,2⟩],
  [⟨12,172,3185,6840,5205117080,2,2⟩],
  [⟨12,172,3283,6840,5456919650,2,2⟩],
  [⟨13,172,3381,6840,5715167577,2,2⟩],
  [⟨13,172,3479,6840,5979860102,2,2⟩],
  [⟨13,172,3577,6840,6250994005,2,2⟩],
  [⟨14,172,3675,6840,6528563841,2,2⟩],
  [⟨14,172,3773,6840,6812562153,2,2⟩],
  [⟨14,172,3871,6840,7102979654,2,2⟩],
  [⟨15,172,3969,6840,7399805399,2,2⟩],
  [⟨15,172,4067,6840,7703026927,2,2⟩],
  [⟨15,172,4165,6840,8012630397,2,2⟩],
  [⟨16,172,4263,6840,8328600704,2,2⟩],
  [⟨16,172,4361,6840,8650921584,2,2⟩],
  [⟨16,172,4459,6840,8979575705,2,2⟩],
  [⟨17,172,4557,6840,9314544758,2,2⟩],
  [⟨17,172,4655,6840,9655809521,2,2⟩],
  [⟨17,172,4753,6840,10003349936,2,2⟩],
  [⟨18,172,4851,6840,10357145160,2,2⟩]]
private theorem local_trial99_part2_ok : scanChunk trial99 false 53 33 local_trial99_part2=true := by decide +kernel
private def local_trial99_part3 : List (List Window) := [
  [⟨18,172,4949,6840,10717173625,2,2⟩],
  [⟨18,172,5047,6840,11083413084,2,2⟩],
  [⟨19,172,5145,6840,11455840650,2,2⟩],
  [⟨19,172,5243,6840,11834432841,2,2⟩],
  [⟨19,172,5341,6840,12219165610,2,2⟩],
  [⟨20,172,5439,6840,12610014380,2,2⟩],
  [⟨20,172,5537,6840,13006954066,2,2⟩],
  [⟨20,172,5635,6840,13409959107,2,2⟩],
  [⟨21,172,5733,6840,13819003484,2,2⟩],
  [⟨21,172,5831,6840,14234060742,2,2⟩],
  [⟨21,172,5929,6840,14655104008,2,2⟩],
  [⟨22,172,6027,6840,15082106007,7,2⟩],
  [⟨22,172,6125,6840,15515039078,8,2⟩],
  [⟨22,172,6223,6840,15953875188,8,2⟩],
  [⟨23,172,6321,6840,16398585942,8,2⟩],
  [⟨23,172,6419,6840,16849142593,9,2⟩],
  [⟨23,172,6517,6840,17305516057,9,2⟩],
  [⟨24,172,6615,6840,17767676914,9,2⟩]]
private theorem local_trial99_part3_ok : scanChunk trial99 false 71 53 local_trial99_part3=true := by decide +kernel
def local_trial99 : List (List Window) := (local_trial99_part0++(local_trial99_part1++(local_trial99_part2++(local_trial99_part3++[]))))

private def remote_trial99_part0 : List (List Window) := [
  [⟨1,86,0,0,0,0,0⟩],
  [⟨2,86,0,0,0,0,0⟩],
  [⟨2,86,0,0,0,0,0⟩],
  [⟨2,86,0,0,0,0,0⟩],
  [⟨3,86,0,0,0,0,0⟩],
  [⟨3,86,0,0,0,0,0⟩],
  [⟨3,86,0,0,0,0,0⟩],
  [⟨4,86,0,0,0,0,0⟩],
  [⟨4,86,0,0,0,0,0⟩],
  [⟨4,86,0,0,0,0,0⟩],
  [⟨5,86,0,0,0,0,0⟩],
  [⟨5,86,0,0,0,0,0⟩],
  [⟨5,86,0,0,0,0,0⟩],
  [⟨6,86,0,0,0,0,0⟩],
  [⟨6,86,0,0,0,0,0⟩],
  [⟨6,86,0,0,0,0,0⟩],
  [⟨7,86,0,0,0,0,0⟩],
  [⟨7,86,0,0,0,0,0⟩],
  [⟨7,86,0,0,0,0,0⟩],
  [⟨8,86,0,0,0,0,0⟩]]
private theorem remote_trial99_part0_ok : scanChunk trial99 true 23 3 remote_trial99_part0=true := by decide +kernel
private def remote_trial99_part1 : List (List Window) := [
  [⟨8,86,0,0,0,0,0⟩],
  [⟨8,86,0,0,0,0,0⟩],
  [⟨9,86,0,0,0,0,0⟩],
  [⟨9,86,0,0,0,0,0⟩],
  [⟨9,86,0,0,0,0,0⟩],
  [⟨10,86,0,0,0,0,0⟩],
  [⟨10,86,0,0,0,0,0⟩],
  [⟨10,86,2695,3400,1884736930,1,1⟩],
  [⟨11,86,2793,3400,1972086314,1,1⟩],
  [⟨11,86,2891,3400,2061306575,1,1⟩],
  [⟨11,86,2989,3400,2152403079,1,1⟩],
  [⟨12,86,3087,3400,2245379027,1,1⟩],
  [⟨12,86,3185,3400,2340235574,1,1⟩]]
private theorem remote_trial99_part1_ok : scanChunk trial99 true 36 23 remote_trial99_part1=true := by decide +kernel
def remote_trial99 : List (List Window) := (remote_trial99_part0++(remote_trial99_part1++[]))

set_option maxHeartbeats 9000000 in
theorem scan_trial99 : scans trial99 local_trial99 remote_trial99 = true := by
  rw [scans,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,(scanJoin local_trial99_part0_ok (scanJoin local_trial99_part1_ok (scanJoin local_trial99_part2_ok (scanJoin (M:=[]) local_trial99_part3_ok (by decide +kernel)))))⟩,(scanJoin remote_trial99_part0_ok (scanJoin (M:=[]) remote_trial99_part1_ok (by decide +kernel)))⟩

end Aster71.Tests
end
end

end
