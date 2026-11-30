import ProximityPrize.SubmissionBinaryLower.HomogeneousContact6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ScaledShearPullback
open Polynomial B6401ContactKerD B6401QuotInterp
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
local notation (priority := high) "X" => Polynomial.X
variable {K : Type*} [Field K] [CharP K 2]

noncomputable def spatial (p : K[X]) : ContactPoly K := C (C p)

noncomputable def inverseCleared (a : K[X]) (B : ℕ) (G : ContactPoly K) : ContactPoly K :=
  ∑ k∈G.support, ∑ j∈(G.coeff k).support,
    spatial ((G.coeff k).coeff j*a^(B-j-2*k))*cY^j*(pullback a cR)^k

private theorem pb_pb_r (a : K[X]) :
    pullback a (pullback a cR)=spatial (a^2)*cR := by
  nth_rw 1 [pb_r]
  simp only [map_add,map_mul,pb_spatial,pb_y,pb_r,spatial,map_pow]
  have ht : (2:ContactPoly K)=0 := CharP.cast_eq_zero _ 2
  linear_combination ht * C (C a) * C (C a.derivative) * cY

theorem inverseCleared_right (a : K[X]) (B : ℕ) (G : ContactPoly K)
    (cap : ∀ k∈G.support,∀ j∈(G.coeff k).support,j+2*k≤B) :
    pullback a (inverseCleared a B G)=spatial (a^B)*G := by
  unfold inverseCleared
  simp only [map_sum,map_mul,map_pow,spatial,pb_spatial,pb_y,pb_pb_r]
  conv_rhs => rw [G.as_sum_support_C_mul_X_pow]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have ex : C (G.coeff k)=∑ j∈(G.coeff k).support,
      (C (C ((G.coeff k).coeff j)) : ContactPoly K)*cY^j := by
    nth_rw 1 [(G.coeff k).as_sum_support_C_mul_X_pow]
    simp only [map_sum,map_mul,map_pow,cY]
  rw [ex,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have e : B-j-2*k+j+2*k=B := by have h := cap k hk j hj; omega
  simp only [cR,cY]
  have h : (C (C a) : ContactPoly K)^(B-j-2*k)*(C (C a))^j*(C (C a))^(2*k) =
      (C (C a))^B := by rw [←pow_add,←pow_add,e]
  have h' : (C (C a) : ContactPoly K)^(B-j-2*k)*(C (C a))^j*(C (C a))^(k*2) =
      (C (C a))^B := by simpa only [Nat.mul_comm k 2] using h
  linear_combination h' * C (C ((G.coeff k).coeff j)) * (C (Polynomial.X : BiPoly K))^j *
    (Polynomial.X : ContactPoly K)^k

theorem inverseCleared_inj (a : K[X]) (an : a≠0) (B : ℕ) (G H : ContactPoly K)
    (cg : ∀ k∈G.support,∀ j∈(G.coeff k).support,j+2*k≤B)
    (ch : ∀ k∈H.support,∀ j∈(H.coeff k).support,j+2*k≤B)
    (e : inverseCleared a B G=inverseCleared a B H) : G=H := by
  have q := congrArg (pullback a) e
  rw [inverseCleared_right a B G cg,inverseCleared_right a B H ch] at q
  exact mul_left_cancel₀ (C_ne_zero.mpr (C_ne_zero.mpr (pow_ne_zero _ an))) q

theorem inverse_weight (w : ℕ) (hw : 1≤w) (a : K[X]) (B : ℕ) (G : ContactPoly K)
    (cap : ∀ k∈G.support,∀ j∈(G.coeff k).support,j+2*k≤B) :
    wdeg (w+a.natDegree) (inverseCleared a B G)≤wdeg w G+B*a.natDegree := by
  let t := a.natDegree
  have hr : wdeg (w+t) (pullback a cR)≤w+t+t-1 := by
    have h := weight_pullback (w+t) (by omega) a cR
    exact h.trans (r_weight (w+t+t))
  unfold inverseCleared
  apply sum_weight
  intro k hk
  apply sum_weight
  intro j hj
  let p := (G.coeff k).coeff j
  have pn : p≠0 := mem_support_iff.mp hj
  have hp : p.natDegree+j*w+k*(w-1)≤wdeg w G :=
    (wdeg_le_iff _ _ _).mp le_rfl _ _ _ (leadingCoeff_ne_zero.mpr pn)
  have Xcap : wdeg (w+t) (spatial (p*a^(B-j-2*k)))≤p.natDegree+(B-j-2*k)*t := by
    apply (const_weight _ _).trans
    exact natDegree_mul_le.trans (Nat.add_le_add_left natDegree_pow_le _)
  have Ycap : wdeg (w+t) ((cY : ContactPoly K)^j)≤j*(w+t) :=
    (pow_weight _ _ _).trans (Nat.mul_le_mul_left _ (y_weight _))
  have Rcap : wdeg (w+t) ((pullback a cR)^k)≤k*(w+t+t-1) :=
    (pow_weight _ _ _).trans (Nat.mul_le_mul_left _ hr)
  apply (mul_weight _ _ _).trans
  apply (Nat.add_le_add ((mul_weight _ _ _).trans (Nat.add_le_add Xcap Ycap)) Rcap).trans
  have hh := cap k hk j hj
  have ht : B-j-2*k+j+2*k=B := by omega
  have wr : w+t+t-1=(w-1)+t+t := by omega
  have e : (B-j-2*k)*t+j*(w+t)+k*(w+t+t-1)=j*w+k*(w-1)+B*t := by
    rw [wr]
    calc
      _ = j*w+k*(w-1)+(B-j-2*k+j+2*k)*t := by ring
      _ = _ := by rw [ht]
  change p.natDegree+(B-j-2*k)*t+j*(w+t)+k*(w+t+t-1)≤wdeg w G+B*t
  omega

end ProximityPrize.SubmissionBinaryLower.B6407ScaledShearPullback
