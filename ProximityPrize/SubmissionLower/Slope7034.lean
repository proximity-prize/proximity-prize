import ProximityPrize.SubmissionLower.Bootstrap7034
import ProximityPrize.SubmissionLower.Moments7034

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

namespace Koala7034

noncomputable section
open Finset
open Koala7000.TriNodeRank (triLayerIndex triLayerRank triLayerCount triCount triDegreeSum triIndexSum triRank)
open K1 (I)
open scoped BigOperators


structure SupportLine where
  m : ℤ
  p : ℤ
  q : ℤ

def plainCost (w : SupportLine) (l : ℤ) : ℤ :=
  83181*w.m + 178963*w.q + w.p*l

def richCost (w : SupportLine) (h l : ℤ) : ℤ :=
  262144*w.m - w.p*(178963-l+393213-2*h-1)

def poorCost (w : SupportLine) (l : ℤ) : ℤ :=
  262144*w.m - w.q*(262144+178963-l+131071-1)

def FlatCap (w : SupportLine) (t : ℕ → ℤ) (i : ℕ) : Prop :=
  t i ≤ w.m ∧ t i ≤ w.q+w.p*i
def RichCap (w : SupportLine) (t : ℕ → ℤ) (i : ℕ) : Prop :=
  t i ≤ w.m ∧ (i < 3 → t i ≤ w.m-w.p) ∧ (i < 2 → t i ≤ w.m-2*w.q) ∧ (i = 2 → t i ≤ w.m-w.q)

lemma size_I : Fintype.card I = 262144 := ProximityPrize.Benchmark.IRSProfile.card_index

lemma plain_upper {v : I → ℕ} {l : ℕ} {w : SupportLine} {t : ℕ → ℤ}
    (hn : 0 ≤ w.p) (hm : w.q ≤ w.m)
    (h : ∀ j, FlatCap w t (v j))
    (ha : ∃ A : Finset I, 178963 ≤ A.card ∧ ∑ i ∈ A, v i ≤ l) :
    (∑ j, t (v j)) ≤ plainCost w l := by
  classical
  obtain ⟨A,hc,hs⟩ := ha
  have hx : (∑ j, t (v j)) ≤
      ∑ j, (w.m + if j ∈ A then w.q-w.m+w.p*(v j : ℤ) else 0) := by
    refine sum_le_sum fun j _ => ?_
    split <;> have := h j <;> unfold FlatCap at this <;> omega
  rw [sum_add_distrib,←sum_filter,show univ.filter (· ∈ A) = A by ext;simp,
    sum_add_distrib,sum_const,sum_const,card_univ,size_I,←mul_sum,←Nat.cast_sum,
    nsmul_eq_mul,nsmul_eq_mul] at hx
  have hc' : (178963 : ℤ) ≤ A.card := by exact_mod_cast hc
  have hs' : (∑ i ∈ A, v i : ℕ) ≤ (l : ℤ) := by exact_mod_cast hs
  unfold plainCost
  push_cast at hx
  push_cast at hs'
  linarith only [hx,mul_le_mul_of_nonneg_right hc' (sub_nonneg.mpr hm),mul_le_mul_of_nonneg_left hs' hn]

lemma rich_upper {v : I → ℕ} {l h : ℕ} {w : SupportLine} {t : ℕ → ℤ}
    (hn : 0 ≤ w.p) (hcap : ∀ j, RichCap w t (v j)) (ha : HighPaid v h l) :
    (∑ j, t (v j)) ≤ richCost w h l := by
  classical
  obtain ⟨A,hc,hs⟩ := ha
  have hx : (∑ j, t (v j)) ≤
      ∑ j, (w.m - if j ∈ A then w.p*(1-(high (v j) : ℤ)) else 0) := by
    refine sum_le_sum fun j _ => ?_
    have hh := hcap j
    unfold RichCap at hh
    by_cases h1 : j ∈ A
    · by_cases h3 : 3 ≤ v j
      · simpa [h1,high,h3] using hh.1
      · simpa [h1,high,h3] using hh.2.1 (by omega)
    simpa [h1] using hh.1
  rw [sum_sub_distrib,←sum_filter,show univ.filter (· ∈ A) = A by ext;simp,
    ←mul_sum,sum_sub_distrib,sum_const,sum_const,card_univ,size_I,
    nsmul_eq_mul,nsmul_eq_mul,mul_one] at hx
  have hi : (178963 : ℤ)-l+393213-2*h-1 ≤ (A.card : ℤ) - ∑ i ∈ A, (high (v i) : ℤ) := by
    rw [←Nat.cast_sum];omega
  unfold richCost
  push_cast at hx
  linarith only [hx,mul_le_mul_of_nonneg_left hi hn]

lemma poor_upper {v : I → ℕ} {l : ℕ} {w : SupportLine} {t : ℕ → ℤ}
    (hn : 0 ≤ w.q) (hcap : ∀ j, RichCap w t (v j)) (ha : LowPaid v l) :
    (∑ j, t (v j)) ≤ poorCost w l := by
  classical
  obtain ⟨A,hc,hs⟩ := ha
  have hx : (∑ j, t (v j)) ≤
      ∑ j, (w.m - w.q*(1+(if j ∈ A then 1 else 0 : ℤ)-(points A v j : ℤ))) := by
    refine sum_le_sum fun j _ => ?_
    obtain ⟨hm,_,h1,h2⟩ := hcap j
    by_cases hj : j ∈ A
    · simp only [points,ite_eq_left hj]
      by_cases hv : v j < 2
      · rw [Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero];linarith only [h1 hv]
      by_cases he : v j = 2
      · have hh := h2 he
        rw [show v j - 1 = 1 by omega,Nat.cast_one]
        linarith only [hh]
      have hh := mul_nonpos_of_nonneg_of_nonpos hn (show (1:ℤ)+1-↑(v j-1) ≤ 0 by omega)
      linarith only [hm,hh]
    simp only [points,ite_eq_right hj,high]
    by_cases hv : 3 ≤ v j
    · simpa [hv] using hm
    rw [ite_eq_right hv,Nat.cast_zero]
    rcases lt_or_eq_of_le (show v j ≤ 2 by omega) with he|he
    · linarith only [h1 he,hn]
    linarith only [h2 he]
  rw [sum_sub_distrib,←mul_sum,sum_sub_distrib,sum_add_distrib,←sum_filter,
    show univ.filter (· ∈ A) = A by ext;simp,
    sum_const,sum_const,sum_const,card_univ,size_I,
    nsmul_eq_mul,nsmul_eq_mul,nsmul_eq_mul,mul_one,mul_one] at hx
  have hi : (262144 : ℤ)+178963-l+131071-1 ≤
      262144+(A.card : ℤ) - ∑ i, (points A v i : ℤ) := by rw [←Nat.cast_sum];omega
  unfold poorCost
  push_cast at hx
  linarith only [hx,mul_le_mul_of_nonneg_left hi hn]


end
end Koala7034
