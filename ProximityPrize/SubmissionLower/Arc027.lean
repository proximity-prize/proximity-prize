import ProximityPrize.SubmissionLower.Arc026
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.Finiteness.Subalgebra

set_option linter.all false
set_option Elab.async false

section UnitArc027
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/- AsterGaugeTranslate71 -/
section
/-! The gain over the coefficient minimum at a translated label lies in the degree interval. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

theorem taylor_ne (z : Φ) (hf : f≠0) : taylor z f ≠0 := by simpa using hf

theorem translate_plain (hz : Holds v z 0) (hf : f≠0) : score v 0 f≤score v 0 (taylor z f) := by
  refine le_score (taylor_ne z hf) fun i => ?_
  rw [zero_mul,sub_zero,taylor_coeff,eval_eq_sum_range]
  refine Holds.sum fun j _ => ?_
  rw [hasseDeriv_coeff]
  exact (((Holds.nat v _).mul (v.plain f _)).mul (hz.pow _)).mono (by simp)

theorem translated (hz : Holds v z 0) (hf : f≠0) : score v 0 (taylor z f)=score v 0 f := by
  apply le_antisymm _ (translate_plain hz hf)
  simpa only [taylor_taylor,neg_add_cancel,taylor_zero] using
    translate_plain hz.neg (taylor_ne z hf)

def gain (v : Scale Φ) (μ : ℚ) (z : Φ) (f : Polynomial Φ) :=
  score v μ (taylor z f)-score v 0 f

theorem gain_nonneg (hz : Holds v z 0) (hm : 0≤μ) (hf : f≠0) : 0≤gain v μ z f := by
  rw [gain,sub_nonneg,←translated hz hf]
  exact v.low hm (taylor_ne z hf)

theorem gain_le (hz : Holds v z 0) (hm : 0≤μ) (hf : f≠0) : gain v μ z f≤μ*f.natDegree := by
  have h := v.high hm (taylor_ne z hf)
  rw [natDegree_taylor,translated hz hf] at h
  exact sub_le_iff_le_add'.mpr h

theorem gain_mul (v : Scale Φ) (μ : ℚ) (z : Φ) (hf : f≠0) (hg : g≠0) :
    gain v μ z (f*g)=gain v μ z f+gain v μ z g := by
  unfold gain
  rw [taylor_mul,v.product μ (taylor_ne z hf) (taylor_ne z hg),v.product 0 hf hg]
  ring

theorem score_const (v : Scale Φ) (μ : ℚ) (hx : x≠0) : score v μ (C x)=v.val x := by
  have hn : C x≠0 := C_ne_zero.mpr hx
  obtain ⟨i,hi,he,_⟩ := v.first μ hn
  have hi₀ : i=0 := Nat.eq_zero_of_le_zero ((le_natDegree_of_ne_zero hi).trans_eq (natDegree_C _))
  simpa [hi₀] using he.symm

theorem gain_const (v : Scale Φ) (μ : ℚ) (z : Φ) (hx : x≠0) : gain v μ z (C x)=0 := by
  rw [gain,taylor_C,score_const v _ hx,score_const v _ hx,sub_self]

end Aster71.Gauge
end
end

/- AsterGaugeLog71 -/
section
/-! The ordinary and weighted Gauss orders decompose over the monic factors. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

theorem log_sum (L : Polynomial Φ→ℚ) (hm : ∀ f g,f≠0 → g≠0 → L (f*g)=L f+L g)
    (hh : h≠0) :
    L h=L (C h.leadingCoeff)+∑ f∈parts h,(copies h f:ℚ)*L f := by
  have hu : L 1=0 := by
    have he := hm 1 1 one_ne_zero one_ne_zero
    rw [one_mul] at he
    linarith
  have hf (f) (h₁ : f ∈ parts h) : f≠0 := (good hh h₁).1.ne_zero
  have hp (f : Polynomial Φ) (hn : f≠0) (i : ℕ) : L (f^i)=i*L f := by
    induction i with
    | zero => simp [hu]
    | succ i ih =>
      rw [pow_succ,hm _ _ (pow_ne_zero _ hn) hn,ih,Nat.cast_succ,add_mul,one_mul]
  have hm' (s : Finset (Polynomial Φ)) (hs : s⊆parts h) :
      (∏ f∈s,f^copies h f)≠0 := prod_ne_zero_iff.mpr fun f h₁ => pow_ne_zero _ (hf _ (hs h₁))
  have ha (s : Finset (Polynomial Φ)) (hs : s⊆parts h) :
      L (∏ f∈s,f^copies h f)=∑ f∈s,(copies h f:ℚ)*L f := by
    induction s using Finset.induction_on with
    | empty => simp [hu]
    | @insert f I hi ih =>
      have hn := hf f (hs (mem_insert_self ..))
      have hs' := (insert_subset_iff.mp hs).2
      rw [prod_insert hi,sum_insert hi,hm _ _ (pow_ne_zero _ hn) (hm' I hs'),ih hs',hp f hn]
  conv => lhs;rw [←rebuild h]
  rw [hm _ _ (C_ne_zero.mpr (leadingCoeff_ne_zero.mpr hh)) (hm' _ le_rfl),ha _ le_rfl]

theorem score_sum (v : Scale Φ) (hh : h≠0) :
    score v 0 h=v.val h.leadingCoeff+∑ f∈parts h,(copies h f:ℚ)*score v 0 f := by
  rw [log_sum (score v 0) (fun _ _ => v.product 0) hh,
    score_const v _ (leadingCoeff_ne_zero.mpr hh)]

theorem gain_sum (v : Scale Φ) (μ : ℚ) (z : Φ) (hh : h≠0) :
    gain v μ z h=∑ f∈parts h,(copies h f:ℚ)*gain v μ z f := by
  rw [log_sum (gain v μ z) (fun _ _ => gain_mul v μ z) hh,
    gain_const v _ _ (leadingCoeff_ne_zero.mpr hh),zero_add]

theorem monic_nonpos (v : Scale Φ) (hm : Monic f) : score v 0 f≤0 := by
  have hh := v.plain f f.natDegree
  rw [coeff_natDegree,hm.leadingCoeff] at hh
  exact (hh one_ne_zero).trans_eq v.one

end Aster71.Gauge
end
end

/- AsterGaugeRamp71 -/
section
/-! The discrete clipped ramp after a fractional displacement dominates its telescoping interpolation. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

def ramp (β : ℚ) (i : ℕ) := max 0 (β-i)
def stairs (β : ℚ) (n : ℕ) := ∑ i∈range n,ramp β i

theorem ramp_ge (β : ℚ) (i : ℕ) : 0 ≤ ramp β i := le_max_left _ _
theorem ramp_ge' (β : ℚ) (i : ℕ) : β-i ≤ ramp β i := le_max_right _ _

theorem ramp_zero (h : β≤n) : ramp β n=0 :=
  max_eq_left (sub_nonpos.mpr h)

theorem ramp_start (h : 0≤β) : ramp β 0=β := by simp [ramp,h]

theorem ramp_step (ha : 0≤α) (ha' : α≤1) (β : ℚ) (i : ℕ) :
    α*(ramp β i-ramp β (i+1)) ≤ ramp β i-ramp (β-α) i := by
  have h₁ := mul_le_mul_of_nonneg_left (ramp_ge' β i) (sub_nonneg.mpr ha')
  have h₂ := mul_le_mul_of_nonneg_left (ramp_ge' β (i+1)) ha
  rw [Nat.cast_add,Nat.cast_one] at h₂
  have h₃ : ramp (β-α) i ≤ (1-α)*ramp β i+α*ramp β (i+1) :=
    max_le (add_nonneg (mul_nonneg (sub_nonneg.mpr ha') (ramp_ge _ _))
      (mul_nonneg ha (ramp_ge _ _))) (by linarith only [h₁,h₂])
  linarith only [h₃]

theorem drop_stairs (ha : 0≤α) (ha' : α≤1) (hb : 0≤β) (hb' : β≤n) :
    α*β≤stairs β n-stairs (β-α) n := by
  have hx := sum_le_sum (s:=range n) (fun i _ => ramp_step ha ha' β i)
  rw [←mul_sum,sum_range_sub',ramp_start hb,ramp_zero hb',sub_zero,sum_sub_distrib] at hx
  exact hx

theorem stairs_mono (β : ℚ) (h : m≤n) : stairs β m≤stairs β n :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) (fun i _ _ => ramp_ge _ _)

theorem stairs_end (h : m≤n) : stairs m m=stairs m n := by
  apply sum_subset (range_mono h)
  intro i _ hi
  exact ramp_zero (by exact_mod_cast (not_lt.mp (mt mem_range.mpr hi)))

theorem stairs_split (hb : 0≤β) (m n : ℕ) :
    stairs (m+β) (m+n)=stairs m m+m*β+stairs β n := by
  have he (i : ℕ) (hi : i∈range m) : ramp (m+β) i=ramp m i+β := by
    have h : (i:ℚ)≤m := by exact_mod_cast (mem_range.mp hi).le
    rw [ramp,ramp,max_eq_right (by linarith),max_eq_right (by linarith)]
    ring
  have hh (i : ℕ) : ramp (m+β) (m+i)=ramp β i := by
    rw [ramp,ramp,Nat.cast_add,add_sub_add_left_eq_sub]
  rw [stairs,sum_range_add,sum_congr rfl he,sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  simp_rw [hh]
  rfl

end Aster71.Gauge
end
end

/- AsterGaugeRows71 -/
section
/-! Fractional ramp inequality and a valuation bound using a row and column potential. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

theorem ramp_add (h : i≤j) (α β : ℚ) :
    ramp (α+β) j ≤ ramp α (j-i)+ramp β i := by
  refine max_le (add_nonneg (ramp_ge _ _) (ramp_ge _ _)) ?_
  have h₁ := ramp_ge' α (j-i)
  rw [Nat.cast_sub h] at h₁
  linarith only [h₁,ramp_ge' β i]

theorem stairs_gap (ha : 0≤α) (ha' : α≤m) (hb : 0≤β) (hb' : β≤n) :
    ∃ c : ℕ,c≤m ∧ α*β≤stairs (c+β) (m+n)-stairs c m-stairs (β-(α-c)) n := by
  let c := ⌊α⌋₊
  have hc : (c:ℚ)≤α := Nat.floor_le ha
  have hcm : c≤m := by exact_mod_cast hc.trans ha'
  have h₁ := drop_stairs (sub_nonneg.mpr hc) (show α-c≤1 by
    have h : α<(c:ℚ)+1 := Nat.lt_floor_add_one α
    linarith) hb hb'
  have h₂ := stairs_mono (c+β) (Nat.add_le_add_right hcm n)
  rw [stairs_split hb] at h₂
  refine ⟨c,hcm,?_⟩
  rw [←stairs_end hcm]
  linarith only [h₁,h₂]

theorem det_rows (M : Matrix (Fin m) (Fin m) Φ) (r c : Fin m → ℚ)
    (h : ∀ i j,Holds v (M i j) (r i+c j)) :
    Holds v M.det ((∑ i,r i)+∑ i,c i) := by
  rw [Matrix.det_apply']
  apply Holds.sum
  intro σ _
  have hp := Holds.prod (I:=univ) (b₀:=fun i => M (σ i) i) (b₁:=fun i => r (σ i)+c i)
    (fun i _ => h (σ i) i)
  rw [sum_add_distrib,Equiv.sum_comp σ r] at hp
  exact ((Holds.int v _).mul hp).mono (by simp)

theorem row_total (α μ : ℚ) (m : ℕ) :
    (∑ i:Fin m, μ*ramp α i)=μ*stairs α m := by
  rw [←mul_sum,stairs,←Fin.sum_univ_eq_sum_range]

theorem col_total (α μ γ : ℚ) (m : ℕ) :
    (∑ i:Fin m,(γ-μ*ramp α i))=m*γ-μ*stairs α m := by
  rw [sum_sub_distrib,row_total,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

end Aster71.Gauge
end
end

/- AsterGaugeSylvester71 -/
section
/-! Weighted resultant estimates follow directly from shifted columns for fractional label costs. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

structure Prices (v : Scale Φ) (μ : ℚ) (f : Polynomial Φ) (m : ℕ) (q₀ α : ℚ) : Prop where
  low : 0≤α
  high : α≤m
  plain : ∀ i,Holds v (f.coeff i) q₀
  tilt : ∀ i,Holds v (f.coeff i) (q₀+μ*α-μ*i)

theorem Prices.column (hf : Prices v μ f m q₀ α) (hμ : 0≤μ) (β : ℚ) (h : i≤j) :
    Holds v (f.coeff (j-i)) (μ*ramp (α+β) j+(q₀-μ*ramp β i)) := by
  have he := mul_le_mul_of_nonneg_left (ramp_add h α β) hμ
  rw [mul_add] at he
  by_cases hi : α≤((j-i:ℕ):ℚ)
  · rw [ramp_zero hi] at he
    exact (hf.plain _).mono (by linarith)
  rw [show ramp α (j-i)=α-((j-i:ℕ):ℚ) from max_eq_right (sub_nonneg.mpr (le_of_not_ge hi))] at he
  exact (hf.tilt _).mono (by linarith)

theorem resultant_price (hf : Prices v μ f m q₀ α) (hg : Prices v μ g n q₁ β)
    (hμ : 0≤μ) :
    Holds v (resultant f g m n) (n*q₀+m*q₁+μ*(α*β)) := by
  obtain ⟨c,_,hc⟩ := stairs_gap hf.low hf.high hg.low hg.high
  let R := fun i:Fin (m+n) => μ*ramp (c+β) i
  let D : Fin (m+n) → ℚ := fun j:Fin (m+n) => j.addCases
    (fun u:Fin m => q₁-μ*ramp c u) (fun u:Fin n => q₀-μ*ramp (β-(α-c)) u)
  have h (i j : Fin (m+n)) : Holds v (sylvester f g m n i j) (R i+D j) := by
    unfold sylvester R D
    rw [Matrix.of_apply]
    induction j using Fin.addCases with
    | left j =>
      rw [Fin.addCases_left,Fin.addCases_left]
      split
      next hj => rw [add_comm (c:ℚ) β];exact hg.column hμ c hj.1
      exact Holds.zero _ _
    | right j =>
      rw [Fin.addCases_right,Fin.addCases_right]
      split
      next hj =>
        rw [show (c:ℚ)+β=α+(β-(α-c)) by ring]
        exact hf.column hμ _ hj.1
      exact Holds.zero _ _
  refine (det_rows _ R D h).mono ?_
  unfold R D
  rw [row_total,Fin.sum_univ_add]
  simp only [Fin.addCases_left,Fin.addCases_right,col_total]
  linarith only [mul_le_mul_of_nonneg_left hc hμ]

end Aster71.Gauge
end
end

/- AsterGaugePrices71 -/
section
/-! Prices after translation and after the derivative in the label variable. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

def lift (v : Scale Φ) (μ : ℚ) (z : Φ) (f : Polynomial Φ) :=
  gain v μ z f / μ

theorem gain_eq (hμ : 0<μ) (v : Scale Φ) (z : Φ) (f : Polynomial Φ) :
    μ*lift v μ z f=gain v μ z f := mul_div_cancel₀ _ hμ.ne'

theorem Prices.base (h : ∀ i,Holds v (f.coeff i) q₀) (hμ : 0≤μ) (m : ℕ) :
    Prices v μ f m q₀ 0 := by
  refine ⟨le_rfl,Nat.cast_nonneg _,h,fun i => (h i).mono ?_⟩
  rw [mul_zero,add_zero]
  exact sub_le_self _ (by positivity)

theorem price_shift (hz : Holds v z 0) (hμ : 0<μ) (hf : f≠0) :
    Prices v μ (taylor z f) f.natDegree (score v 0 f) (lift v μ z f) := by
  refine ⟨div_nonneg (gain_nonneg hz hμ.le hf) hμ.le,?_,?_,?_⟩
  · rw [lift,div_le_iff₀' hμ]
    exact gain_le hz hμ.le hf
  · intro i
    rw [←translated hz hf]
    exact v.plain _ _
  intro i
  rw [gain_eq hμ,gain,add_sub_cancel]
  exact v.coeff _ _ _

theorem Prices.derivative_form (hf : Prices v μ f m q₀ α) (hμ : 0<μ) :
    Prices v μ (derivative f) m q₀ (max 0 (α-1)) := by
  have hh (i : ℕ) {γ : ℚ} (hi : Holds v (f.coeff (i+1)) γ) :
      Holds v ((derivative f).coeff i) γ := by
    rw [coeff_derivative,←Nat.cast_succ]
    exact (hi.mul (Holds.nat _ _)).mono (by simp)
  refine ⟨le_max_left _ _,max_le (Nat.cast_nonneg _) (by linarith only [hf.high]),
    fun i => hh _ (hf.plain _),fun i => ?_⟩
  rcases le_total 0 (α-1) with he|he
  · rw [max_eq_right he]
    apply (hh i (hf.tilt _)).mono
    push_cast
    linarith
  rw [max_eq_left he,mul_zero,add_zero]
  exact (hh i (hf.plain _)).mono (sub_le_self _ (by positivity))

end Aster71.Gauge
end
end

/- AsterGaugePulse71 -/
section
/-! Gain on the pair and derivative resultants after translating the label. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

theorem lift_nonneg (hz : Holds v z 0) (hμ : 0<μ) (hf : f≠0) : 0≤lift v μ z f :=
  (price_shift hz hμ hf).low

theorem lift_sum (v : Scale Φ) (μ : ℚ) (z : Φ) (hh : h≠0) :
    lift v μ z h=∑ f∈parts h,(copies h f:ℚ)*lift v μ z f := by
  unfold lift
  rw [gain_sum v μ z hh,sum_div]
  exact sum_congr rfl fun f _ => by rw [mul_div_assoc]

def price (v : Scale Φ) (μ : ℚ) (z : Φ) (f g : Polynomial Φ) :=
  g.natDegree*score v 0 f+f.natDegree*score v 0 g+
    μ*(lift v μ z f*lift v μ z g-(if g=f then lift v μ z f else 0))

theorem pulse_price (hz : Holds v z 0) (hμ : 0<μ) (hf : f≠0) (hg : g≠0) :
    Holds v (pulse f g) (price v μ z f g) := by
  have h₁ := price_shift hz hμ hf
  have h₂ := price_shift hz hμ hg
  rw [pulse,←resultant_shift f (partner_degree f g) z,price,partner]
  by_cases he : f=g
  · subst g
    rw [ite_eq_left rfl,ite_eq_left rfl,taylor_derivative]
    refine (resultant_price h₁ (h₁.derivative_form hμ) hμ.le).mono ?_
    apply add_le_add_right
    rw [←mul_sub_one]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (le_max_right _ _) h₁.low) hμ.le
  rw [ite_eq_right he,ite_eq_right (Ne.symm he),sub_zero]
  exact resultant_price h₁ h₂ hμ.le

theorem simple_price (v : Scale Φ) (f g : Polynomial Φ) :
    Holds v (resultant f g) (g.natDegree*score v 0 f+f.natDegree*score v 0 g) := by
  simpa using resultant_price (Prices.base (v.plain f) (le_refl 0) f.natDegree)
    (Prices.base (v.plain g) (le_refl 0) g.natDegree) le_rfl

end Aster71.Gauge
end
end

/- AsterGaugePairSum71 -/
section
/-! The double sum is a square with just one diagonal correction at each factor. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

variable {ι : Type} {I : Finset ι} {b₀ : ι → Φ} {b₁ : ι → ℚ}

theorem rectangle (I : Finset ι) (a b : ι → ℚ) :
    (∑ i∈I, ∑ j∈I,a i*b j)=(∑ i∈I,a i)*(∑ j∈I,b j) := by
  simp_rw [←mul_sum]
  rw [sum_mul]

variable [DecidableEq ι]

theorem diagonal_tax (I : Finset ι) (a b : ι → ℚ) :
    (∑ i∈I, ∑ j∈I,(if j=i then a i*(a i*b i) else 0)) =
      ∑ i∈I,a i*(a i*b i) := by
  exact sum_congr rfl fun i hi => by rw [sum_ite_eq',ite_eq_left hi]

theorem pair_charge (I : Finset ι) (a b c d : ι → ℚ) (μ : ℚ) :
    (∑ i∈I,∑ j∈I, a i*a j*(d j*c i+d i*c j+μ*(b i*b j-(if j=i then b i else 0)))) =
      2*(∑ i∈I,a i*d i)*(∑ i∈I,a i*c i) +
        μ*((∑ i∈I,a i*b i)^2-∑ i∈I,a i*(a i*b i)) := by
  have he (i j : ι) :
      a i*a j*(d j*c i+d i*c j+μ*(b i*b j-(if j=i then b i else 0))) =
      (a i*c i)*(a j*d j)+(a i*d i)*(a j*c j)+
        μ*((a i*b i)*(a j*b j)-(if j=i then a i*(a i*b i) else 0)) := by
    by_cases hx : j=i
    · subst j
      rw [ite_eq_left rfl,ite_eq_left rfl]
      ring
    rw [ite_eq_right hx,ite_eq_right hx]
    ring
  simp_rw [he,sum_add_distrib,←mul_sum,sum_sub_distrib]
  rw [←sum_mul,←sum_mul,
    rectangle I (fun i => a i*b i) (fun j => a j*b j),diagonal_tax]
  ring

theorem units (h : Polynomial Φ) :
    (∑ f∈parts h,(copies h f:ℚ)*f.natDegree)=h.natDegree := by
  exact_mod_cast budget h

theorem total_price (v : Scale Φ) (μ : ℚ) (z : Φ) (hh : h≠0) :
    (∑ f∈parts h,∑ g∈parts h,((copies h f*copies h g:ℕ):ℚ)*price v μ z f g) =
      2*h.natDegree*(score v 0 h-v.val h.leadingCoeff)+
        μ*((lift v μ z h)^2-∑ f∈parts h,(copies h f:ℚ)*(copies h f*lift v μ z f)) := by
  simp only [Nat.cast_mul,price]
  rw [pair_charge (parts h) (fun f => (copies h f:ℚ)) (lift v μ z) (score v 0)
    (fun f => (f.natDegree:ℚ)) μ,units,←lift_sum _ _ _ hh,score_sum _ hh,add_sub_cancel_left]

end Aster71.Gauge
end
end

/- AsterGaugeRetain71 -/
section
/-! At a point free of high multiplicities the aggregate collision has the full target order. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

theorem total_nonpos (v : Scale Φ) (hh : h≠0) : score v 0 h-v.val h.leadingCoeff≤0 := by
  rw [score_sum v hh,add_sub_cancel_left]
  exact sum_nonpos fun _ hf =>
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (monic_nonpos v (good hh hf).2.1)

def free (v : Scale Φ) (μ : ℚ) (z : Φ) (h : Polynomial Φ) (a : ℕ) :=
  ∀ f∈parts h,0<lift v μ z f → copies h f≤a

theorem free.tax (ht : free v μ z h a) (hz : Holds v z 0) (hμ : 0<μ) (hh : h≠0) :
    (∑ f∈parts h,(copies h f:ℚ)*(copies h f*lift v μ z f)) ≤ a*lift v μ z h := by
  rw [lift_sum _ _ _ hh,mul_sum]
  apply sum_le_sum
  intro f hf
  rw [mul_left_comm (a:ℚ)]
  have hv := lift_nonneg hz hμ (good hh hf).1.ne_zero
  rcases hv.eq_or_lt with he|he
  · simp [←he]
  have h₁ := ht f hf he
  gcongr

theorem baseline (ht : free v μ z h a) (hz : Holds v z 0) (hμ : 0<μ) (hh : h≠0)
    (hl : h.natDegree≤l) :
    Holds v (collision h l) (2*l*score v 0 h+μ*((lift v μ z h)^2-a*lift v μ z h)) := by
  have hp : Holds v (cluster h)
      (∑ f∈parts h,∑ g∈parts h,((copies h f*copies h g:ℕ):ℚ)*price v μ z f g) := by
    unfold cluster
    refine Holds.prod fun f hf => Holds.prod fun g hg => ?_
    exact (pulse_price hz hμ (good hh hf).1.ne_zero (good hh hg).1.ne_zero).pow _
  rw [total_price _ _ _ hh] at hp
  refine (((Holds.self v h.leadingCoeff).pow (2*l)).mul hp).mono ?_
  have h₁ := mul_le_mul_of_nonneg_left (ht.tax hz hμ hh) hμ.le
  have h₂ := mul_le_mul_of_nonpos_right (show (h.natDegree:ℚ)≤l by exact_mod_cast hl)
    (total_nonpos v hh)
  push_cast
  linarith only [h₁,h₂]

theorem supporting (hu : 0≤ω) (hμ : 0≤μ) (ha : 0≤α) (hτ : α≤τ) (hl : τ≤γ)
    (hs : μ*τ≤ω+μ*β) :
    μ*τ*(τ-α) ≤ 2*γ*ω+μ*(β^2-α*β) := by
  have h₁ := mul_le_mul_of_nonneg_left hs (show 0≤2*τ-α by linarith)
  have h₂ := mul_le_mul_of_nonneg_right (show 2*τ-α≤2*γ by linarith) hu
  have h₃ := mul_nonneg hμ (sq_nonneg (τ-β))
  linarith only [h₁,h₂,h₃]

theorem retained (ht : free v μ z h a) (hz : Holds v z 0) (hμ : 0<μ) (hh : h≠0)
    (hl : h.natDegree≤l) (hu : 0≤score v 0 h) (ha : (a:ℚ)≤τ) (hl' : τ≤l)
    (hs : μ*τ≤score v μ (taylor z h)) :
    Holds v (collision h l) (μ*τ*(τ-a)) := by
  refine (baseline ht hz hμ hh hl).mono (supporting hu hμ.le (Nat.cast_nonneg _) ha hl' ?_)
  rw [gain_eq hμ,gain,add_sub_cancel]
  exact hs

end Aster71.Gauge
end
end

/- AsterGaugeSteady71 -/
section
/-! A derivation preserving the point and its order detects every positive label gain. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

def Steady (v : Scale Φ) (δ : Derivation ℤ Φ Φ) :=
  ∀ x q,Holds v x q → Holds v (δ x) q

theorem shift_fixed (hz : δ z=0) (f : Polynomial Φ) :
    taylor z (coeffDer δ f)=coeffDer δ (taylor z f) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add,map_add]
  | monomial n a =>
    induction n with
    | zero =>
      rw [←C_mul_X_pow_eq_monomial,pow_zero,mul_one,coeffDer_C,taylor_C,taylor_C,coeffDer_C]
    | succ n ih =>
      have hX : coeffDer δ Polynomial.X=0 := by ext i;rw [coeffDer_coeff,coeff_X];split <;> simp
      rw [mono_next,taylor_mul,Derivation.leibniz,Derivation.leibniz,
        smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,hX,mul_zero,zero_add,taylor_mul,ih,
        taylor_X,map_add _ Polynomial.X,hX,coeffDer_C,hz,map_zero,add_zero,mul_zero,zero_add]

theorem Prices.steady (hv : Steady v δ) (hf : Prices v μ f m q₀ α) :
    Prices v μ (coeffDer δ f) m q₀ α :=
  ⟨hf.low,hf.high,fun i => hv _ _ (hf.plain i),fun i => hv _ _ (hf.tilt i)⟩

theorem first_positive (hz : Holds v z 0) (hμ : 0<μ) (hf : f≠0) (hp : 0<f.natDegree)
    (ha : 0<lift v μ z f) :
    Prices v 1 (taylor z f) f.natDegree (score v 0 f) 1 := by
  have hh := price_shift hz hμ hf
  refine ⟨zero_le_one,by exact_mod_cast hp,hh.plain,fun i => ?_⟩
  rcases Nat.eq_zero_or_pos i with rfl|hi
  · intro hv
    have h₁ := hh.tilt 0 hv
    rw [Nat.cast_zero,mul_zero,sub_zero] at h₁ ⊢
    obtain ⟨j,hj,he,_⟩ := v.first 0 hf
    simp only [zero_mul,add_zero] at he
    rw [←he] at h₁ ⊢
    rw [one_mul]
    exact Scale.jump ((lt_add_of_pos_right _ (mul_pos hμ ha)).trans_le h₁)
  refine (hh.plain i).mono ?_
  have h₁ : (1:ℚ)≤ i := by exact_mod_cast hi
  linarith

theorem paired (hv : Steady v δ) (hz : Holds v z 0) (hc : δ z=0) (hμ : 0<μ)
    (hf : f≠0) (hp : 0<f.natDegree) (ha : 0<lift v μ z f) :
    Holds v (resultant f (coeffDer δ f) f.natDegree f.natDegree)
      (2*f.natDegree*score v 0 f+1) := by
  have h₁ := first_positive hz hμ hf hp ha
  rw [←resultant_shift f (show (coeffDer δ f).natDegree≤f.natDegree from turn_degree δ 1 _) z,
    shift_fixed hc]
  exact (resultant_price h₁ (h₁.steady hv) zero_le_one).mono (by linarith)

end Aster71.Gauge
end
end

/- AsterGaugeTrial71 -/
section
/-! A positive moving occurrence gains at least its multiplicity beyond the baseline resultant order. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

theorem Steady.turns (hv : Steady v δ) (hx : Holds v x α) (n : ℕ) :
    Holds v (δ^[n] x) α := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [Function.iterate_succ_apply'];exact hv _ _ ih

theorem basic_trial (hv : Steady v δ) (hu : 0≤score v 0 h) (f : Polynomial Φ) (l : ℕ) :
    Holds v (trial δ h f l) (l*score v 0 f) := by
  have hg (i : ℕ) : Holds v ((turn δ (copies h f) h).coeff i) 0 := by
    rw [turn_coeff]
    exact hv.turns ((v.plain h _).mono hu) _
  simpa [trial] using resultant_price (Prices.base (v.plain f) (le_refl 0) f.natDegree)
    (Prices.base hg (le_refl 0) l) le_rfl

theorem Scale.power (v : Scale Φ) (μ : ℚ) (hf : f≠0) (n : ℕ) :
    score v μ (f^n)=n*score v μ f := by
  induction n with
  | zero =>
    rw [pow_zero,←map_one (C (R:=Φ)),score_const _ _ one_ne_zero,v.one,Nat.cast_zero,zero_mul]
  | succ n ih =>
    rw [pow_succ,v.product _ (pow_ne_zero _ hf) hf,ih,Nat.cast_succ,add_mul,one_mul]

theorem rest_formula (v : Scale Φ) (hh : h≠0) (hf : f∈parts h) :
    ((rest h f).natDegree:ℚ)=h.natDegree-(copies h f:ℚ)*f.natDegree ∧
    score v 0 (rest h f)=score v 0 h-copies h f*score v 0 f := by
  have hf₀ := (good hh hf).1.ne_zero
  have hr := right_ne_zero_of_mul (show f^copies h f*rest h f≠0 by rw [Pool.join hf];exact hh)
  have hd := natDegree_mul (pow_ne_zero (copies h f) hf₀) hr
  have hs := v.product 0 (pow_ne_zero (copies h f) hf₀) hr
  rw [Pool.join hf,natDegree_pow] at hd
  rw [Pool.join hf,v.power _ hf₀] at hs
  exact ⟨eq_sub_of_add_eq' (by exact_mod_cast hd.symm),eq_sub_of_add_eq' hs.symm⟩

theorem strong_trial (hv : Steady v δ) (hz : Holds v z 0) (hc : δ z=0) (hμ : 0<μ)
    (hu : 0≤score v 0 h) (hh : h≠0) (hf : f∈parts h) (hl : h.natDegree≤l)
    (ha : 0<lift v μ z f) :
    Holds v (trial δ h f l) (l*score v 0 f+copies h f) := by
  have h₁ := paired hv hz hc hμ (good hh hf).1.ne_zero (size_pos hh hf) ha
  rw [trial_identity hh hf hl]
  refine ((((Holds.nat v _).pow _).mul (h₁.pow _)).mul (simple_price _ _ _)).mono ?_
  obtain ⟨hd,hs⟩ := rest_formula v hh hf
  rw [hd,hs]
  have h₂ := mul_nonneg (Nat.cast_nonneg (α:=ℚ) f.natDegree) hu
  have h₃ := mul_le_mul_of_nonpos_right (show (h.natDegree:ℚ)≤l by exact_mod_cast hl)
    (monic_nonpos v (good hh hf).2.1)
  linarith only [h₂,h₃]

end Aster71.Gauge
end
end

/- AsterGaugeMoving71 -/
section
/-! A large moving factor contributes the square of the multiplicity threshold. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

theorem moving_gain (hv : Steady v δ) (hz : Holds v z 0) (hc : δ z=0) (hμ : 0<μ)
    (hu : 0≤score v 0 h) (hh : h≠0) (hf : f∈parts h) (hl : h.natDegree≤l)
    (ha : 0<lift v μ z f) (hb : a≤copies h f) (he : coeffDer δ f≠0) :
    Holds v (moving δ h l a) (a^2:ℚ) := by
  have step (g) (hg : g ∈ parts h) :
      Holds v (trial δ h g l^quota δ h a g)
        (l*(copies h g*score v 0 g)+(if g=f then (a^2:ℚ) else 0)) := by
    by_cases hgf : g=f
    · subst g
      rw [quota,ite_eq_left he,min_eq_left hb,ite_eq_left rfl]
      refine ((strong_trial hv hz hc hμ hu hh hf hl ha).pow a).mono ?_
      have h₁ : (a:ℚ)≤copies h f := by exact_mod_cast hb
      have h₂ := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg a)
      have h₃ := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℚ) l)
        (monic_nonpos v (good hh hf).2.1)
      have h₄ := mul_le_mul_of_nonpos_right h₁ h₃
      linarith only [h₂,h₄]
    rw [ite_eq_right hgf,add_zero]
    refine ((basic_trial hv hu g l).pow (quota δ h a g)).mono ?_
    have h₁ : (quota δ h a g:ℚ)≤copies h g := by exact_mod_cast (quota_le δ h a g).1
    have h₂ := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℚ) l)
      (monic_nonpos v (good hh hg).2.1)
    rw [mul_left_comm (l:ℚ)]
    exact mul_le_mul_of_nonpos_right h₁ h₂
  have hs := Holds.prod step
  rw [sum_add_distrib,←mul_sum,sum_ite_eq',ite_eq_left hf] at hs
  refine (((Holds.self v h.leadingCoeff).pow l).mul hs).mono ?_
  have h₁ := mul_nonneg (Nat.cast_nonneg (α:=ℚ) l) hu
  rw [score_sum _ hh] at h₁
  linarith only [h₁]

end Aster71.Gauge
end
end

/- AsterGaugeDepth71 -/
section
/-! The least degree of a normal representative computes the intrinsic point order. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →+* Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

def Depth (φ : MvPolynomial Coord E →+* Φ) (u : Coord → E) (x : Φ) (n : ℕ) :=
  ∃ P a,φ P=x ∧ Leaf (RingHom.ker φ) u (Ideal.Quotient.mk _ P) a ∧ a.degree=n

namespace Depth

theorem exists_at (hm : Marked (RingHom.ker φ) u) (hp : φ P≠0) : ∃ n,Depth φ u (φ P) n := by
  have h : Ideal.Quotient.mk (RingHom.ker φ) P≠0 :=
    mt Ideal.Quotient.eq_zero_iff_mem.mp hp
  obtain ⟨a,ha⟩ := hm.leaf h
  exact ⟨_,P,a,rfl,ha,rfl⟩

theorem one (φ : MvPolynomial Coord E →+* Φ) (u : Coord → E) : Depth φ u 1 0 := by
  refine ⟨1,0,map_one _,?_,map_zero _⟩
  rw [map_one]
  exact Leaf.one u

theorem mul (hx : Depth φ u x m) (hy : Depth φ u y n) : Depth φ u (x*y) (m+n) := by
  obtain ⟨A,a,rfl,h₁,rfl⟩ := hx
  obtain ⟨B,b,rfl,h₂,rfl⟩ := hy
  exact ⟨A*B,a+b,map_mul ..,by rw [map_mul];exact h₁.mul h₂,map_add ..⟩

theorem ne (hx : Depth φ u x m) (hm : Marked (RingHom.ker φ) u) : x≠0 := by
  obtain ⟨A,a,rfl,h₁,_⟩ := hx
  exact fun h => h₁.ne hm (Ideal.Quotient.eq_zero_iff_mem.mpr h)

theorem same (hx : Depth φ u x m) (hy : Depth φ u x n)
    (hm : Marked (RingHom.ker φ) u) : m=n := by
  obtain ⟨A,a,rfl,h₁,rfl⟩ := hx
  obtain ⟨B,b,hb,h₂,rfl⟩ := hy
  have hh : Ideal.Quotient.mk (RingHom.ker φ) B=Ideal.Quotient.mk _ A :=
    Ideal.Quotient.eq.mpr (by rw [RingHom.mem_ker,map_sub,hb,sub_self])
  rw [hh] at h₂
  rw [h₁.unique h₂ hm]

theorem near (hx : Depth φ u (φ P) m) (hm : Marked (RingHom.ker φ) u) :
    Near φ u n P ↔ n≤m := by
  obtain ⟨A,a,ha,h₁,rfl⟩ := hx
  have hh : Ideal.Quotient.mk (RingHom.ker φ) A=Ideal.Quotient.mk _ P :=
    Ideal.Quotient.eq.mpr (by rw [RingHom.mem_ker,map_sub,ha,sub_self])
  rw [hh] at h₁
  constructor
  · rintro hp
    obtain ⟨B,hB,C₀,hC,rfl⟩ := Submodule.mem_sup.mp hp
    have he : Ideal.Quotient.mk (RingHom.ker φ) C₀=Ideal.Quotient.mk _ (B+C₀) := by
      rw [map_add,Ideal.Quotient.eq_zero_iff_mem.mpr hB,zero_add]
    have hn : C₀≠0 := fun he' => h₁.ne hm (by rw [←he,he',map_zero])
    obtain ⟨b,hb⟩ := Stem.of_ne (around_ne u hn)
    have h' := h₁.bound hm he hb
    have hn' : n≤b.degree := le_of_not_gt fun h => hb.nonzero (in_thick.mp hC _ h)
    exact hn'.trans (le_of_not_gt fun h => h'.not_gt (Finsupp.DegLex.lt_iff.mpr (.inl h)))
  intro hn
  obtain ⟨Q,hQ,hq⟩ := h₁.2
  have h₀ := RingHom.mem_ker.mp (Ideal.Quotient.eq.mp hQ)
  rw [map_sub,sub_eq_zero] at h₀
  exact near_of_equal h₀.symm (thick_anti u hn hq.thick)

end Depth
end Aster71.Gauge
end
end

/- AsterGaugeFraction71 -/
section
/-! Extend intrinsic order to rational functions by clearing a common denominator. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →+* Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

theorem Depth.plus (hx : Depth φ u x m) (hy : Depth φ u y n) (hz : Depth φ u (x+y) i)
    (hm : Marked (RingHom.ker φ) u) : min m n≤ i := by
  obtain ⟨A,hA⟩ : ∃ A,φ A=x := by obtain ⟨A,_,ha,_⟩ := hx;exact ⟨A,ha⟩
  obtain ⟨B,hB⟩ : ∃ B,φ B=y := by obtain ⟨B,_,hb,_⟩ := hy;exact ⟨B,hb⟩
  subst x y
  rw [←map_add] at hz
  exact (hz.near hm).mp (Ideal.add_mem _ ((hx.near hm).mpr (min_le_left _ _))
    ((hy.near hm).mpr (min_le_right _ _)))

def RationalDepth (φ : MvPolynomial Coord E →+* Φ) (u : Coord → E) (x : Φ) (α : ℚ) :=
  ∃ y m n,Depth φ u (x*y) m ∧ Depth φ u y n ∧ α=(m:ℚ)-n

theorem Depth.rational (hx : Depth φ u x m) : RationalDepth φ u x m :=
  ⟨1,m,0,by rw [mul_one];exact hx,Depth.one ..,by simp⟩

namespace RationalDepth
theorem exists_at (hm : Marked (RingHom.ker φ) u) (hφ : Fractions φ) (hx : x≠0) :
    ∃ α,RationalDepth φ u x α := by
  obtain ⟨A,B,hb,he⟩ := hφ x
  obtain ⟨m,hm₁⟩ := Depth.exists_at hm (show φ A≠0 by rw [he];exact mul_ne_zero hx hb)
  obtain ⟨n,hn⟩ := Depth.exists_at hm hb
  rw [he] at hm₁
  exact ⟨_,_,m,n,hm₁,hn,rfl⟩

theorem integral (hx : RationalDepth φ u x α) : ∃ i : ℤ,α=i := by
  obtain ⟨_,m,n,_,_,rfl⟩ := hx
  exact ⟨(m:ℤ)-n,by push_cast;rfl⟩

theorem same (hx : RationalDepth φ u x α) (hy : RationalDepth φ u x β)
    (hm : Marked (RingHom.ker φ) u) : α=β := by
  obtain ⟨s,m,n,h₀,h₁,rfl⟩ := hx
  obtain ⟨t,i,j,h₂,h₃,rfl⟩ := hy
  have h := h₀.mul h₃
  rw [mul_right_comm] at h
  have he := h.same (h₂.mul h₁) hm
  have h' : (m:ℚ)+j=i+n := by exact_mod_cast he
  linarith

theorem mul (hx : RationalDepth φ u x α) (hy : RationalDepth φ u y β) :
    RationalDepth φ u (x*y) (α+β) := by
  obtain ⟨s,m,n,h₀,h₁,rfl⟩ := hx
  obtain ⟨t,i,j,h₂,h₃,rfl⟩ := hy
  refine ⟨s*t,m+i,n+j,?_,h₁.mul h₃,by push_cast;ring⟩
  rw [mul_mul_mul_comm]
  exact h₀.mul h₂

theorem plus (hx : RationalDepth φ u x α) (hy : RationalDepth φ u y β)
    (hz : RationalDepth φ u (x+y) γ) (hm : Marked (RingHom.ker φ) u) : min α β ≤ γ := by
  obtain ⟨s,m,n,h₀,h₁,rfl⟩ := hx
  obtain ⟨t,i,j,h₂,h₃,rfl⟩ := hy
  obtain ⟨w,k,l,h₄,h₅,rfl⟩ := hz
  have hh := h₄.mul (h₁.mul h₃)
  rw [show (x+y)*w*(s*t)=x*s*(t*w)+y*t*(s*w) by ring] at hh
  have he := (h₀.mul (h₃.mul h₅)).plus (h₂.mul (h₁.mul h₅)) hh hm
  rcases min_le_iff.mp he with h|h
  · refine min_le_of_left_le ?_
    have : (m:ℚ)+(j+l)≤k+(n+j) := by exact_mod_cast h
    linarith
  refine min_le_of_right_le ?_
  have : (i:ℚ)+(n+l)≤k+(n+j) := by exact_mod_cast h
  linarith

end RationalDepth
end Aster71.Gauge
end
end

/- AsterGaugeLocal71 -/
section
/-! Intrinsic order at a smooth sample is a discrete valuation on the coordinate field. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →+* Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

structure Local (v : Scale Φ) (φ : MvPolynomial Coord E →+* Φ) (u : Coord → E) : Prop where
  marked : Marked (RingHom.ker φ) u
  exact_order : ∀ x n,Depth φ u x n → v.val x=n

theorem has_local (hφ : Fractions φ) (hm : Marked (RingHom.ker φ) u) :
    ∃ v,Local v φ u := by
  have ht (x : Φ) : ∃ α,(x=0 → α=0) ∧ (x≠0 → RationalDepth φ u x α) := by
    by_cases hx : x=0
    · exact ⟨0,fun _ => rfl,fun h => (h hx).elim⟩
    obtain ⟨α,ha⟩ := RationalDepth.exists_at hm hφ hx
    exact ⟨α,fun h => (hx h).elim,fun _ => ha⟩
  choose w hw₀ hw using ht
  have hi (x : Φ) : ∃ i : ℤ,w x=i := by
    by_cases hx : x=0
    · exact ⟨0,by rw [hw₀ x hx,Int.cast_zero]⟩
    exact (hw x hx).integral
  let v : Scale Φ := {
    val := w
    integral := hi
    times := fun x y hx hy =>
      (hw _ (mul_ne_zero hx hy)).same ((hw x hx).mul (hw y hy)) hm
    plus := fun x y hx hy hxy => (hw x hx).plus (hw y hy) (hw _ hxy) hm }
  exact ⟨v,hm,fun x _ h => (hw x (h.ne hm)).same h.rational hm⟩

namespace Local

theorem order (hv : Local v φ u) (hn : φ P≠0) : ∃ m : ℕ,v.val (φ P)=m ∧ Near φ u m P := by
  obtain ⟨m,hm⟩ := Depth.exists_at hv.marked hn
  exact ⟨m,hv.exact_order _ _ hm,(hm.near hv.marked).mpr le_rfl⟩

theorem iff_near (hv : Local v φ u) : Holds v (φ P) n ↔ Near φ u n P := by
  by_cases hn : φ P=0
  · exact iff_of_true (fun he => (he hn).elim)
      (Ideal.mem_sup_left (RingHom.mem_ker.mpr hn))
  obtain ⟨m,hm⟩ := Depth.exists_at hv.marked hn
  rw [hm.near hv.marked,Holds,hv.exact_order _ _ hm]
  simp [hn]

theorem positive (hv : Local v φ u) (P : MvPolynomial Coord E) : Holds v (φ P) 0 := by
  intro hn
  obtain ⟨m,he,_⟩ := hv.order hn
  rw [he]
  positivity

theorem unit (hv : Local v φ u) (hn : φ P≠0) (hu : MvPolynomial.eval u P ≠ 0) : v.val (φ P)=0 := by
  obtain ⟨m,he,hm⟩ := hv.order hn
  rw [he]
  suffices m=0 by simp [this]
  by_contra h
  have ht : P ∈ thick u 1 :=
    (sup_le hv.marked.incident (thick_anti u (Nat.pos_of_ne_zero h))) hm
  rw [thick_one,aeval_eq_eval] at ht
  exact hu ht

end Local
end Aster71.Gauge
end
end

/- AsterGaugePreserve71 -/
section
/-! A tangent polynomial derivation preserves the discrete order even on fractions. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →+* Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

namespace Local

theorem polynomial_derivative (hv : Local v φ u)
    (hd : ∀ P,δ (φ P)=φ (D P)) (ht : ∀ n,Tangent D (thick u n))
    (hn : φ P≠0) : Holds v (δ (φ P)) (v.val (φ P)) := by
  obtain ⟨m,he,hm⟩ := hv.order hn
  obtain ⟨A,hA,B,hB,heq⟩ := Submodule.mem_sup.mp hm
  rw [he,←heq,map_add,RingHom.mem_ker.mp hA,zero_add,hd,hv.iff_near]
  exact Ideal.mem_sup_right (ht m _ hB)

theorem steady (hv : Local v φ u) (hφ : Fractions φ)
    (hd : ∀ P,δ (φ P)=φ (D P)) (ht : ∀ n,Tangent D (thick u n)) :
    Steady v δ := by
  intro x q hx hn
  have hx' : x≠0 := fun he => hn (by rw [he,map_zero])
  obtain ⟨A,B,hb,he⟩ := hφ x
  have ha : φ A≠0 := by rw [he];exact mul_ne_zero hx' hb
  have h₁ := hv.polynomial_derivative hd ht ha
  have h₂ := hv.polynomial_derivative hd ht hb
  rw [show v.val (φ A)=v.val x+v.val (φ B) by rw [he,v.times _ _ hx' hb]] at h₁
  have h₃ := h₁.sub ((Holds.self v x).mul h₂)
  rw [he,δ.leibniz,smul_eq_mul,smul_eq_mul,add_sub_cancel_left] at h₃
  have h₄ := h₃ (mul_ne_zero hb hn)
  rw [v.times _ _ hb hn] at h₄
  linarith only [hx hx',h₄]

theorem constant {φ : MvPolynomial Coord E →ₐ[E] Φ}
    (hv : Local v φ.toRingHom u) (a : E) : Holds v (algebraMap E Φ a) 0 := by
  rw [←φ.commutes]
  exact hv.positive _

theorem germ {φ : MvPolynomial Coord E →ₐ[E] Φ}
    (hv : Local v φ.toRingHom u) (hx : x∈Sprig.germ φ u n) : Holds v x n := by
  obtain ⟨A,hA,rfl⟩ := hx
  exact hv.iff_near.mpr (Ideal.mem_sup_right hA)

end Local
end Aster71.Gauge
end
end

/- AsterGaugeTriangle71 -/
section
/-! Transfer the integer contact triangle on a rational label polynomial to a weighted Gauss order. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

open Sprig Banner

def slanted (φ : MvPolynomial Coord E →ₐ[E] Φ) (u : Coord → E)
    (μ τ : ℚ) (z : Φ) (h : Polynomial Φ) :=
  ∀ i j : ℕ,j+μ*i<μ*τ → h∈touch φ u z i (j+1)

theorem Scale.whole (hv : 0≤v.val x) : ∃ i : ℕ,v.val x=i := by
  obtain ⟨m,hm⟩ := v.integral x
  rw [hm] at hv ⊢
  have he : 0≤m := by exact_mod_cast hv
  exact ⟨m.toNat,by exact_mod_cast (Int.toNat_of_nonneg he).symm⟩

theorem Local.roof (hv : Local v φ.toRingHom u) (hh : h≠0)
    (hp : h∈Banner.roof φ l a b n) : 0≤score v 0 h := by
  refine le_score hh fun i => ?_
  obtain ⟨P,_,he⟩ := (mem_palette.mp hp).2 i
  rw [zero_mul,sub_zero,←he]
  exact hv.positive _

theorem Local.sloped (hv : Local v φ.toRingHom u) (hz : Holds v z 0)
    (hh : h≠0) (hu : 0≤score v 0 h) (hs : slanted φ u μ τ z h) :
    μ*τ≤score v μ (taylor z h) := by
  refine le_score (taylor_ne z hh) fun i hi => ?_
  have h₁ := hu.trans ((translate_plain hz hh).trans (v.plain _ i hi))
  obtain ⟨j,hj⟩ := Scale.whole h₁
  rw [hj,sub_le_iff_le_add]
  by_contra! he
  have h₂ := hv.germ (touch_iff.mp (hs i j he)) hi
  rw [hj] at h₂
  exact_mod_cast (Nat.not_succ_le_self j) (by exact_mod_cast h₂ : j+1≤j)

theorem slant_index {g h r e ε : ℕ} (hκ : 0<κ) (hg : (g:ℚ)≤κ) (hh : (h:ℚ)≤κ*μ)
    (hμ : 0≤μ) (hr : κ*(μ*τ)<r+1) (he : ε*(μ*τ)≤e)
    (ht : j+μ*i<μ*τ) : g*j+h*i≤r ∧ ε*j≤e := by
  have h₁ := mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg j)
  have h₂ := mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg i)
  have h₃ := mul_lt_mul_of_pos_left ht hκ
  have h₄ : (g:ℚ)*j+h*i<r+1 := by linarith only [h₁,h₂,h₃,hr]
  have h₅ : (ε:ℚ)*j≤e := (mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right (mul_nonneg hμ (Nat.cast_nonneg i))).trans ht.le)
      (Nat.cast_nonneg ε)).trans he
  exact ⟨Nat.le_of_lt_succ (by exact_mod_cast h₄),by exact_mod_cast h₅⟩

end Aster71.Gauge
end
end

/- AsterGaugeAlgebraic71 -/
section
/-! The sample valuation is trivial on every nonzero element algebraic over the base. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

namespace Local
theorem scalar (hv : Local v φ.toRingHom u) {a : E} (ha : a≠0) :
    v.val (algebraMap E Φ a)=0 := by
  have hn : algebraMap E Φ a≠0 := (map_ne_zero_iff _ (algebraMap E Φ).injective).mpr ha
  rw [←φ.commutes] at hn ⊢
  exact hv.unit (P:=MvPolynomial.C a) hn (by rw [MvPolynomial.eval_C];exact ha)

theorem alg_upper (hv : Local v φ.toRingHom u) (hx : IsAlgebraic E x) (hn : x≠0) :
    v.val x≤0 := by
  by_contra! hp
  let p := minpoly E x
  let t (j : ℕ) := algebraMap E Φ (p.coeff j)*x^j
  let I := range (p.natDegree+1)
  have he : ∑ j∈I,t j=0 := by
    rw [←minpoly.aeval E x,Polynomial.aeval_def,Polynomial.eval₂_eq_sum_range]
  have hh : Above v (∑ j∈I,t j) 0 := by rw [he];exact fun h => (h rfl).elim
  have ht (j) (_ : j∈I) (hj : j≠0) : Above v (t j) 0 := by
    intro hne
    exact (show (0:ℚ)<0+j*v.val x by have := Nat.pos_of_ne_zero hj;positivity).trans_le
      (((hv.constant _).mul ((Holds.self v x).pow j)) hne)
  have h₀ : (0:ℕ)∈I := mem_range.mpr (Nat.succ_pos _)
  have h₁ := Above.single h₀ hh ht
  have hc : p.coeff 0≠0 := minpoly.coeff_zero_ne_zero hx.isIntegral hn
  unfold t at h₁
  rw [pow_zero,mul_one] at h₁
  have h₂ := h₁ ((map_ne_zero_iff _ (algebraMap E Φ).injective).mpr hc)
  rw [hv.scalar hc] at h₂
  exact lt_irrefl _ h₂

theorem algebraic (hv : Local v φ.toRingHom u) (hx : IsAlgebraic E x) (hn : x≠0) :
    v.val x=0 := by
  have hi := hv.alg_upper hx.inv (inv_ne_zero hn)
  have he := v.times _ _ hn (inv_ne_zero hn)
  rw [mul_inv_cancel₀ hn,v.one] at he
  linarith only [he,hi,hv.alg_upper hx hn]

end Local
end Aster71.Gauge
end
end

/- AsterGaugeChoice71 -/
section
/-! Outside the label roots one of the two aggregate resultants carries the assigned charge. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

def Guarded (E : Type) [Field E] [Algebra E Φ] (δ : Derivation ℤ Φ Φ)
    (h : Polynomial Φ) (a : ℕ) :=
  ∀ f∈parts h,coeffDer δ f=0 → a<copies h f → ∀ i,IsAlgebraic E (f.coeff i)

theorem alg_eval (hf : ∀ i,IsAlgebraic E (f.coeff i)) (hz : IsAlgebraic E z) :
    IsAlgebraic E (f.eval z) := by
  rw [Polynomial.eval_eq_sum_range]
  exact (IsIntegral.sum _ fun i _ =>
    ((hf i).isIntegral.mul (hz.isIntegral.pow i))).isAlgebraic

theorem Local.no_gain (hv : Local v φ.toRingHom u) (hz : IsAlgebraic E z)
    (hμ : 0<μ) (hf : f≠0) (he : f.eval z≠0)
    (ha : ∀ i,IsAlgebraic E (f.coeff i)) : lift v μ z f≤0 := by
  have hu : 0≤score v 0 f := by
    refine le_score hf fun i hi => ?_
    rw [hv.algebraic (ha i) hi,zero_mul,sub_zero]
  have he₀ : (taylor z f).coeff 0≠0 := by rw [taylor_coeff_zero];exact he
  have hh := v.le_cost μ he₀
  rw [taylor_coeff_zero,hv.algebraic (alg_eval ha hz) he,Nat.cast_zero,mul_zero,add_zero] at hh
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hh.trans hu)) hμ.le

theorem Local.choice (hv : Local v φ.toRingHom u) (hd : Steady v δ) (hc : δ z=0)
    (hz : Holds v z 0) (hz' : IsAlgebraic E z) (hμ : 0<μ) (hh : h≠0)
    (hu : 0≤score v 0 h) (hl : h.natDegree≤l) (he : h.eval z≠0)
    (hm : Guarded E δ h a) (ha : (a:ℚ)≤τ) (hl' : τ≤l) (hs : slanted φ u μ τ z h) :
    Holds v (collision h l) (μ*τ*(τ-a)) ∨ Holds v (moving δ h l (a+1)) ((a+1:ℚ)^2) := by
  by_cases ht : free v μ z h a
  · exact Or.inl (retained ht hz hμ hh hl hu ha hl' (hv.sloped hz hh hu hs))
  unfold free at ht
  push Not at ht
  obtain ⟨f,hf,hg,hb⟩ := ht
  have hd' : coeffDer δ f≠0 := by
    intro hd₀
    have he' : f.eval z≠0 := by
      obtain ⟨r,hr⟩ := (good hh hf).2.2
      intro he₀
      exact he (by rw [hr,Polynomial.eval_mul,he₀,zero_mul])
    exact hg.not_ge (hv.no_gain hz' hμ (good hh hf).1.ne_zero he' (hm f hf hd₀ hb))
  right
  simpa only [Nat.cast_add,Nat.cast_one] using
    moving_gain hd hz hc hμ hu hh hf hl hg (show a+1≤copies h f from hb) hd'

end Aster71.Gauge
end
end

/- AsterDeckBase71 -/
section
/-! Two simultaneous degree caps on representatives in the coordinate field. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Deck
open Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

def sheet (φ : MvPolynomial Coord E →ₐ[E] Φ) (w₁ w₂ : Coord → ℕ) (a b : ℕ) :
    Submodule E Φ where
  carrier := {x | ∃ P,WeightCap w₁ a P ∧ WeightCap w₂ b P ∧ φ P=x}
  zero_mem' := ⟨0,WeightCap.zero,WeightCap.zero,map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨P,h₀,h₁,rfl⟩ ⟨Q,h₂,h₃,rfl⟩
    exact ⟨P+Q,h₀.add h₂,h₁.add h₃,map_add ..⟩
  smul_mem' := by
    rintro x _ ⟨P,h₀,h₁,rfl⟩
    refine ⟨MvPolynomial.C x*P,h₀.scal _,h₁.scal _,?_⟩
    rw [map_mul,Algebra.smul_def]
    exact congrArg (· * φ P) (φ.commutes x)

theorem frame : x∈sheet φ B₀.S B₀.T a b ↔ ∃ P∈B₀.frame E a b,φ P=x := by
  constructor
  · rintro ⟨P,h₁,h₂,rfl⟩
    exact ⟨P,B₀.mem_frame.mpr ⟨h₁,h₂⟩,rfl⟩
  rintro ⟨P,hP,rfl⟩
  exact ⟨P,(B₀.mem_frame.mp hP).1,(B₀.mem_frame.mp hP).2,rfl⟩

theorem wider (ha : a≤c) (hb : b≤d) : sheet φ w₁ w₂ a b≤sheet φ w₁ w₂ c d := by
  rintro _ ⟨P,h₁,h₂,rfl⟩
  exact ⟨P,h₁.mono ha,h₂.mono hb,rfl⟩

theorem one (φ : MvPolynomial Coord E →ₐ[E] Φ) (w₁ w₂ : Coord → ℕ) (a b : ℕ) :
    (1:Φ)∈sheet φ w₁ w₂ a b :=
  ⟨1,WeightCap.one.mono (Nat.zero_le _),WeightCap.one.mono (Nat.zero_le _),map_one _⟩

theorem combine (hx : x∈sheet φ w₁ w₂ a b) (hy : y∈sheet φ w₁ w₂ c d) :
    x*y∈sheet φ w₁ w₂ (a+c) (b+d) := by
  obtain ⟨P,h₁,h₂,rfl⟩ := hx
  obtain ⟨Q,h₃,h₄,rfl⟩ := hy
  exact ⟨P*Q,h₁.mul h₃,h₂.mul h₄,map_mul ..⟩

theorem mul (hS : S≤sheet φ w₁ w₂ a b) (hT : T≤sheet φ w₁ w₂ c d) :
    S*T≤sheet φ w₁ w₂ (a+c) (b+d) :=
  Submodule.mul_le.mpr fun _ hx _ hy => combine (hS hx) (hT hy)

theorem pow (hS : S≤sheet φ w₁ w₂ a b) (n : ℕ) :
    S^n≤sheet φ w₁ w₂ (n*a) (n*b) := by
  induction n with
  | zero => rw [pow_zero];exact Submodule.one_le.mpr (one ..)
  | succ n ih => rw [pow_succ,Nat.succ_mul,Nat.succ_mul];exact mul ih hS

theorem prod {ι : Type} {I : Finset ι} {S : ι → Submodule E Φ} {a b : ι → ℕ}
    (hS : ∀ i∈I,S i≤sheet φ w₁ w₂ (a i) (b i)) :
    (∏ i∈I,S i)≤sheet φ w₁ w₂ (∑ i∈I,a i) (∑ i∈I,b i) := by
  induction I using Finset.induction_on with
  | empty => rw [prod_empty];exact Submodule.one_le.mpr (one ..)
  | @insert i I hi ih =>
    rw [prod_insert hi,sum_insert hi,sum_insert hi]
    exact mul (hS i (mem_insert_self ..)) (ih fun j hj => hS j (mem_insert_of_mem hj))

end Aster71.Deck
end
end

/- AsterDeckClear71 -/
section
/-! A single polynomial denominator clears any finite family with a fixed loss in both weights. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Deck
open Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

open Koala73.Loom

theorem available (φ : MvPolynomial Coord E →ₐ[E] Φ) (w₁ w₂ : Coord → ℕ)
    (P : MvPolynomial Coord E) : ∃ c,φ P∈sheet φ w₁ w₂ c c :=
  ⟨max (weightedTotalDegree w₁ P) (weightedTotalDegree w₂ P),P,
    cap_equiv.mp (le_max_left ..),cap_equiv.mp (le_max_right ..),rfl⟩

def Clears (φ : MvPolynomial Coord E →ₐ[E] Φ) (w₁ w₂ : Coord → ℕ) (S : Submodule E Φ) :=
  ∃ c z,z≠0 ∧ z∈sheet φ w₁ w₂ c c ∧ ∀ x∈S,z*x∈sheet φ w₁ w₂ c c

theorem clears_single (hφ : Fractions φ.toRingHom) (x : Φ) :
    Clears φ w₁ w₂ (Submodule.span E {x}) := by
  obtain ⟨P,Q,hQ,he⟩ := hφ x
  change φ P=x*φ Q at he
  obtain ⟨a,hp⟩ := available φ w₁ w₂ P
  obtain ⟨b,hq⟩ := available φ w₁ w₂ Q
  refine ⟨a+b,φ Q,hQ,wider (Nat.le_add_left ..) (Nat.le_add_left ..) hq,?_⟩
  intro y hy
  obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hy
  rw [mul_smul_comm,mul_comm,←he]
  exact Submodule.smul_mem _ _ (wider (Nat.le_add_right ..) (Nat.le_add_right ..) hp)

theorem Clears.sup (hS : Clears φ w₁ w₂ S) (hT : Clears φ w₁ w₂ T) :
    Clears φ w₁ w₂ (S⊔T) := by
  obtain ⟨a,x,hx,ha,hs⟩ := hS
  obtain ⟨b,y,hy,hb,ht⟩ := hT
  refine ⟨a+b,x*y,mul_ne_zero hx hy,combine ha hb,?_⟩
  intro z hz
  obtain ⟨r,hr,s,hs',rfl⟩ := Submodule.mem_sup.mp hz
  rw [mul_add,mul_right_comm x y r,mul_assoc x y s]
  exact add_mem (combine (hs _ hr) hb) (combine ha (ht _ hs'))

theorem clears (hφ : Fractions φ.toRingHom) (hs : S.FG) : Clears φ w₁ w₂ S := by
  exact Submodule.fg_induction (motive:=fun S _ => Clears φ w₁ w₂ S)
    (clears_single hφ) (fun _ _ _ _ hx hy => hx.sup hy) S hs

theorem finite_spread (E : Type) [Field E] [Algebra E Φ] (h : Polynomial Φ) :
    (spread E h).FG := by
  refine (Submodule.fg_span_singleton _).mul ?_
  generalize parts h=I
  induction I using Finset.induction_on with
  | empty => rw [prod_empty,Submodule.one_eq_span];exact Submodule.fg_span_singleton _
  | @insert f I hi ih =>
    rw [prod_insert hi]
    exact ((Submodule.fg_span (Finsupp.finite_range f.coeff)).pow _).mul ih

end Aster71.Deck
end
end

end
end UnitArc027

section UnitFacet
set_option autoImplicit false

section Facet
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {f g h : Polynomial Φ} {a b c j k l m n : ℕ} {z : Φ}
variable {v : Scale Φ} {q₀ q₁ μ α β τ : ℚ}

-- A fixed row break at one keeps the two lowest terms of the diagonal resultant.
theorem rampResult (hf : Prices v μ f m q₀ α) (hg : Prices v μ g n q₁ β)
    (hμ : 0≤μ) (c : ℕ)
    (hc : τ≤stairs (c+β) (m+n)-stairs c m-stairs (β-(α-c)) n) :
    Holds v (resultant f g m n) (n*q₀+m*q₁+μ*τ) := by
  let R := fun i:Fin (m+n) => μ*ramp (c+β) i
  let D : Fin (m+n) → ℚ := fun j:Fin (m+n) => j.addCases
    (fun u:Fin m => q₁-μ*ramp c u) (fun u:Fin n => q₀-μ*ramp (β-(α-c)) u)
  have h (i j : Fin (m+n)) : Holds v (sylvester f g m n i j) (R i+D j) := by
    unfold sylvester R D
    rw [Matrix.of_apply]
    induction j using Fin.addCases with
    | left j =>
      rw [Fin.addCases_left,Fin.addCases_left]
      split
      next hj => rw [add_comm (c:ℚ) β];exact hg.column hμ c hj.1
      exact Holds.zero _ _
    | right j =>
      rw [Fin.addCases_right,Fin.addCases_right]
      split
      next hj =>
        rw [show (c:ℚ)+β=α+(β-(α-c)) by ring]
        exact hf.column hμ _ hj.1
      exact Holds.zero _ _
  refine (det_rows _ R D h).mono ?_
  unfold R D
  rw [row_total,Fin.sum_univ_add]
  simp only [Fin.addCases_left,Fin.addCases_right,col_total]
  linarith only [mul_le_mul_of_nonneg_left hc hμ]


theorem pulse_extra (hz : Holds v z 0) (hμ : 0<μ) (hf : f≠0)
    (hL : 1 ≤ lift v μ z f) :
    Holds v (pulse f f)
      (f.natDegree*score v 0 f+f.natDegree*score v 0 f+μ*(2*(lift v μ z f-1))) := by
  have h₁ := price_shift hz hμ hf
  have h₂ := h₁.derivative_form hμ
  rw [max_eq_right (sub_nonneg.mpr hL)] at h₂
  rw [pulse,←resultant_shift f (partner_degree f f) z,partner,ite_eq_left rfl,taylor_derivative]
  refine rampResult h₁ h₂ hμ.le 1 ?_
  have hn : 1 ≤ f.natDegree := by exact_mod_cast hL.trans h₁.high
  have hc := stairs_mono (lift v μ z f) (Nat.add_le_add hn hn)
  have he : stairs 0 f.natDegree=0 := by
    simpa [stairs] using (stairs_end (m:=0) (Nat.zero_le f.natDegree)).symm
  have hOne : stairs 1 f.natDegree=1 := by
    have h := (stairs_end hn).symm
    norm_num [stairs,sum_range_succ,ramp] at h
    exact h
  norm_num only [hOne,Nat.cast_one,sub_self,he,show (1:ℚ)+(lift v μ z f-1)=lift v μ z f by ring]
  norm_num [stairs,sum_range_succ,ramp,max_eq_right h₁.low,
    max_eq_right (sub_nonneg.mpr hL)] at hc ⊢
  linarith only [hc]

theorem pulse_plain (hz : Holds v z 0) (hμ : 0<μ) (hf : f≠0) :
    Holds v (pulse f f) (f.natDegree*score v 0 f+f.natDegree*score v 0 f) := by
  have h₁ := price_shift hz hμ hf
  rw [pulse,←resultant_shift f (partner_degree f f) z,partner,ite_eq_left rfl,taylor_derivative]
  refine (resultant_price h₁ (h₁.derivative_form hμ) hμ.le).mono ?_
  exact le_add_of_nonneg_right (mul_nonneg hμ.le (mul_nonneg h₁.low (le_max_left ..)))

-- The upper bound on what the diagonal can subtract is superadditive.
def taxCap (q x : ℚ) := min (x^2) (q^2+(x-q)^2)

theorem tax_add {q x y : ℚ} (_hq : 0≤q) (hx : 0≤x) (hy : 0≤y) :
    taxCap q x+taxCap q y≤taxCap q (x+y) := by
  unfold taxCap
  apply le_min
  · exact (add_le_add (min_le_left ..) (min_le_left ..)).trans
      (by nlinarith only [mul_nonneg hx hy])
  rcases le_total q x with h|h
  · exact (add_le_add (min_le_right ..) (min_le_left ..)).trans
      (by nlinarith only [mul_nonneg (sub_nonneg.mpr h) hy])
  rcases le_total q y with h'|h'
  · exact (add_le_add (min_le_left ..) (min_le_right ..)).trans
      (by nlinarith only [mul_nonneg hx (sub_nonneg.mpr h')])
  exact (add_le_add (min_le_left ..) (min_le_left ..)).trans
    (by nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h')])

theorem tax_sum {ι : Type} (I : Finset ι) (w : ι → ℚ) (q : ℚ) (hq : 0≤q)
    (hw : ∀ i ∈ I,0≤w i) :
    ∑ i ∈ I,taxCap q (w i) ≤ taxCap q (∑ i ∈ I,w i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [taxCap,sq_nonneg]
  | @insert i I hi ih =>
    have ht : ∀ j ∈ I,0≤w j := fun j hj => hw _ (mem_insert_of_mem hj)
    rw [sum_insert hi,sum_insert hi]
    exact (add_le_add le_rfl (ih ht)).trans
      (tax_add hq (hw _ (mem_insert_self ..)) (sum_nonneg ht))

end Aster71.Gauge
end
end Facet

section FacetPrice
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {f g h : Polynomial Φ} {a b c j k l m n : ℕ} {z : Φ}
variable {v : Scale Φ} {q₀ q₁ μ α β τ : ℚ}


-- Keep the ordinary product of pairwise resultants, but strengthen its diagonal.
theorem diagonalLift (hz : Holds v z 0) (hμ : 0<μ) (hf : f≠0)
    (hc : 0 < lift v μ z f → m≤a) :
    Holds v (pulse f f^(m*m))
      (((m*m:ℕ):ℚ)*price v μ z f f+μ*((m:ℚ)*(m*lift v μ z f)-taxCap a (m*lift v μ z f))) := by
  let x := (m:ℚ)*lift v μ z f
  have ha : (0:ℚ)≤a := Nat.cast_nonneg _
  have hl := lift_nonneg hz hμ hf
  have hn := Nat.cast_nonneg (α:=ℚ) m
  rcases le_total x (a:ℚ) with h|h
  · have hc' : taxCap a x=x^2 := min_eq_left (by nlinarith only [mul_nonneg ha (sub_nonneg.mpr h)])
    refine ((pulse_plain hz hμ hf).pow (m*m)).mono ?_
    rw [show taxCap a (m*lift v μ z f)=_ from hc',price,ite_eq_left rfl]
    unfold x
    push_cast
    exact le_of_eq (by ring)
  rcases hl.eq_or_lt with h₀|h₀
  · refine ((pulse_price hz hμ hf hf).pow (m*m)).mono ?_
    rw [←h₀,mul_zero,mul_zero,taxCap]
    simp
  have hm : (m:ℚ)≤a := by exact_mod_cast hc h₀
  have hc' : taxCap a x=(a:ℚ)^2+(x-a)^2 :=
    min_eq_right (by nlinarith only [mul_nonneg ha (sub_nonneg.mpr h)])
  rcases le_total ((a:ℚ)+m) x with hx|hx
  · refine ((pulse_price hz hμ hf hf).pow (m*m)).mono (add_le_of_nonpos_right
      (mul_nonpos_of_nonneg_of_nonpos hμ.le (sub_nonpos.mpr ?_)))
    rw [show taxCap a (m*lift v μ z f)=_ from hc']
    change (m:ℚ)*x≤_
    nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hx),
      mul_nonneg ha (sub_nonneg.mpr hm)]
  by_cases he : m=0
  · subst m
    refine ((pulse_price hz hμ hf hf).pow (0*0)).mono ?_
    simp [taxCap]
  have hL : 1≤lift v μ z f := by
    apply le_of_mul_le_mul_left _ (show (0:ℚ)<m by positivity)
    rw [mul_one]
    exact hm.trans h
  refine ((pulse_extra hz hμ hf hL).pow (m*m)).mono ?_
  rw [show taxCap a (m*lift v μ z f)=_ from hc',price,ite_eq_left rfl]
  have hd := mul_nonneg hμ.le (mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hx))
  unfold x at hd ⊢
  push_cast
  linarith only [hd]

theorem compressed (ht : free v μ z h a) (hz : Holds v z 0) (hμ : 0<μ) (hh : h≠0)
    (hl : h.natDegree≤l) :
    Holds v (collision h l)
      (2*l*score v 0 h+μ*(2*a*(lift v μ z h-a))) := by
  let wgt := fun f => (copies h f:ℚ)*lift v μ z f
  let adjFee := fun f => μ*(copies h f*wgt f-taxCap a (wgt f))
  have hp : Holds v (cluster h)
      (∑ f∈parts h,∑ g∈parts h,(((copies h f*copies h g:ℕ):ℚ)*price v μ z f g+
        (if g=f then adjFee f else 0))) := by
    unfold cluster
    refine Holds.prod fun f hf => Holds.prod fun g hg => ?_
    by_cases he : g=f
    · subst g
      rw [ite_eq_left rfl]
      exact diagonalLift hz hμ (good hh hf).1.ne_zero (ht f hf)
    rw [ite_eq_right he,add_zero]
    exact (pulse_price hz hμ (good hh hf).1.ne_zero (good hh hg).1.ne_zero).pow _
  have hdiag (f) (hf : f ∈ parts h) :
      (∑ g∈parts h,if g=f then adjFee f else 0)=adjFee f := by rw [sum_ite_eq',ite_eq_left hf]
  simp only [sum_add_distrib] at hp
  rw [sum_congr rfl hdiag,total_price _ _ _ hh] at hp
  refine (((Holds.self v h.leadingCoeff).pow (2*l)).mul hp).mono ?_
  have hx : (∑ f∈parts h,wgt f)=lift v μ z h := (lift_sum v μ z hh).symm
  have hd := tax_sum (parts h) wgt a (Nat.cast_nonneg _)
    (fun f hf => mul_nonneg (Nat.cast_nonneg _) (lift_nonneg hz hμ (good hh hf).1.ne_zero))
  rw [hx] at hd
  have h₁ := mul_le_mul_of_nonneg_left (hd.trans (min_le_right ..)) hμ.le
  have h₂ := mul_le_mul_of_nonpos_right (show (h.natDegree:ℚ)≤l by exact_mod_cast hl)
    (total_nonpos v hh)
  unfold adjFee wgt
  unfold wgt at h₁
  rw [←mul_sum,sum_sub_distrib]
  push_cast
  linarith only [h₁,h₂]

theorem strongRetained (ht : free v μ z h a) (hz : Holds v z 0) (hμ : 0<μ) (hh : h≠0)
    (hl : h.natDegree≤l) (hu : 0≤score v 0 h) (ha : (a:ℚ)≤τ) (hl' : τ≤l)
    (hs : μ*τ≤score v μ (taylor z h)) :
    Holds v (collision h l) (μ*(2*a)*(τ-a)) := by
  refine (compressed ht hz hμ hh hl).mono ?_
  have hw : μ*τ≤score v 0 h+μ*lift v μ z h := by rw [gain_eq hμ,gain,add_sub_cancel];exact hs
  have h₁ := mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α:=ℚ) a)
  have h₂ := mul_le_mul_of_nonneg_right (ha.trans hl') hu
  linarith only [h₁,h₂]

end Aster71.Gauge
end
end FacetPrice
end UnitFacet
