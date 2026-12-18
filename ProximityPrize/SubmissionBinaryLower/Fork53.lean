import ProximityPrize.SubmissionBinaryLower.Layer53
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
open B6407NativePlace
set_option maxHeartbeats 1700000
set_option maxRecDepth 6400
theorem splitMultiple53 {t d:ℤ} (div:d∣t) (hd:0<d) (b:ℤ) :
  t≤d*b ∨ d*(b+1)≤t:=by
 obtain ⟨j,rfl⟩:=div
 rcases le_or_gt j b with h|h
 ·exact .inl (mul_le_mul_of_nonneg_left h hd.le)
 exact .inr (mul_le_mul_of_nonneg_left (by omega) hd.le)
theorem step53 (t n:ℤ) : t≤n ∨ n+1≤t := by omega
theorem splitGap53 {t d:ℤ} (div:t%d=0) (hd:0<d) (b:ℤ) :
  t≤d*b ∨ d*(b+1)≤t:=splitMultiple53 (Int.dvd_of_emod_eq_zero div) hd b
theorem nearDiv53 {G H L M:ℤ} (h:4*G-H<M → 4*G≤L ∧ 4*G≤M) :
  M≤4*G-H ∨ (4*G≤L ∧ 4*G≤M):=by
 rcases le_or_gt M (4*G-H) with t|t
 ·exact .inl t
 exact .inr (h t)
theorem costs53 {t H L d e y:ℤ} (hy:d*H+e*min 0 (4*t)≤y)
  (hb:4*t≤H ∨ (4*t=2*H ∧ 0≤L) ∨ 3*H≤4*t):
  (4*t≤0 ∧ d*H+e*(4*t)≤y) ∨ (0≤4*t ∧ 4*t≤H ∧ d*H≤y) ∨
  (4*t=2*H ∧ 0≤L ∧ d*H≤y) ∨ (3*H≤4*t ∧ d*H≤y) := by
 rcases le_total (4*t) 0 with a|a
 ·rw [min_eq_right a] at hy
  exact .inl ⟨a,hy⟩
 rw [min_eq_left a,mul_zero,add_zero] at hy
 omega
namespace Frame53
variable {k r e w a H G c b v i p T u z L xT:ℤ}
theorem far1 (h:Frame53 k r e w a H G c b v i p T u z L xT) (hg:H≤G)
  (ax:G=H → 4*(k-r+w)=H → 0≤xT) (eq:4*(k-r+w)=H) :
  0≤xT ∨ 2*H≤G:=by
 have :=h.q.hH
 rcases h.bucket hg with h|h|h|h
 ·exact .inl (ax h eq)
 all_goals right;omega
theorem vCases (h:Frame53 k r e w a H G c b v i p T u z L xT):
  v≤0 ∨ (v=1 ∧ a=1 ∧ 1≤r ∧ 4≤2*k-w ∧ T≤0 ∧ u≤0) := by
 have hv:=h.q.hv
 have hi:=h.q.hi
 have pay:=h.pay.pole
 by_cases vv:v=1
 ·have t:=h.q.hv1 vv
  have nz:=pay.2.2.1
  have nt:T≤0:=by by_contra! y;have:=nz y;omega
  have hu:=pay.2.2.2
  right
  omega
 omega
theorem uCases (h:Frame53 k r e w a H G c b v i p T u z L xT):
  u≤0 ∨ (1≤u ∧ 2≤T ∧ 3≤a ∧ 2≤r+i ∧ 1≤k+i) := by
 have pay:=h.pay.pole
 omega
theorem step (h:Frame53 k r e w a H G c b v i p T u z L xT) (hg:H≤G):
  G=H ∨ 2*H≤G:=by
 have :=h.q.hH
 have :=h.bucket hg
 omega
end Frame53
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
