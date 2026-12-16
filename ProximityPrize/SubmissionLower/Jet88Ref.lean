import ProximityPrize.SubmissionLower.Jet88Tight

noncomputable section
namespace Research6969.Jet88
open MvPolynomial
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1500000

open Filter

def rate (r s g v : ℕ) := 3*g*s^2+(6*r-1)*v*s

def ref (r s g v : ℚ) : Polynomial ℚ :=
  let a := g*s^2 + 2*r*v*s
  let b := 3*g*s + 2*(1-g)*s*v + r*v*(3-v)
  let c := 2*g + (1-g)*v*(3-v)
  Polynomial.C ((3*a-s*v)/2) * Polynomial.X^2 +
    Polynomial.C ((-a+2*b-2*s*v+(3-v)*v-v*(3-v-s)+4*(r+1+g)*s*v)/2) * Polynomial.X + Polynomial.C ((c+(r+1+g)*v*(3-v))/2)
theorem bound_ref (r s g v : ℚ) : (ref r s g v).natDegree ≤ 2 := by
  apply Polynomial.natDegree_add_le_of_degree_le
  · apply Polynomial.natDegree_add_le_of_degree_le
    · exact Polynomial.natDegree_C_mul_X_pow_le _ _
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  · simp
theorem value_ref (r s g v : ℕ) (hr : 0 < r) :
    (Nat.factorial 2 : ℚ) * (ref r s g v).coeff 2 = rate r s g v := by
  simp only [ref, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
    Polynomial.coeff_C, rate, show Nat.factorial 2=2 from rfl]
  push_cast
  rw [Nat.cast_sub (by omega : 1 ≤ 6*r)]
  norm_num
  ring

theorem size_cast (z y u : ℕ) (zy : z ≤ y) : (size z y u : ℚ) =
    (z+1:ℚ)*(2*(y+1)-z)*(u+1)*(u+2)/4 := by
  have v : 2 * (u+2).choose 2 = (u+1) * (u+2) := by
    induction u with
    | zero => rfl
    | succ u ih =>
      rw [show u.succ+2=(u+2)+1 from rfl,Nat.choose_succ_succ,Nat.choose_one_right,mul_add,ih]
      ring
  have v' : 2 * ((u+2).choose 2 : ℚ) = (u+1) * (u+2) := by exact_mod_cast v
  have bound : ∀ i ∈ Finset.range (z+1), i ≤ y := fun i hi => by
    have := Finset.mem_range.mp hi
    omega
  have sm : 2 * (∑ i ∈ Finset.range (z+1), ((y-i+1 : ℕ):ℚ)) =
      (z+1:ℚ)*(2*(y+1)-z) := by
    have sum_i : (∑ i ∈ Finset.range (z+1), (i : ℚ)) * 2 = (z+1:ℚ) * z := by
      rw [← Nat.cast_sum]
      exact_mod_cast (show (∑ i ∈ Finset.range (z+1), i) * 2 = (z+1) * z from by
        simpa only [Nat.add_sub_cancel] using Finset.sum_range_id_mul_two (z+1))
    have conv (i) (hi : i ∈ Finset.range (z+1)) :
        ((y-i+1 : ℕ):ℚ) = (y+1:ℚ)-i := by
      rw [Nat.cast_add,Nat.cast_sub (bound i hi),Nat.cast_one]; ring
    rw [Finset.sum_congr rfl conv,Finset.sum_sub_distrib,Finset.sum_const,
      Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    linarith
  unfold size
  rw [min_eq_left zy,← Finset.sum_mul,Nat.cast_mul,Nat.cast_sum]
  change (∑ i ∈ Finset.range (z+1), ((y-i+1:ℕ):ℚ)) * _ = _
  rw [show ((u+2).choose 2 : ℚ) = (u+1)*(u+2)/2 by linarith]
  linear_combination ((u+1:ℚ)*(u+2)/4) * sm

theorem eval_ref (r s g v N : ℕ) (np : 1 ≤ N) (yn : N ≤ r*N) (un : s+v ≤ s*N) :
   (ref r s g v).eval (N : ℚ) =
    (size N ((r*N+(r+1+g))) (s*N):ℚ) + size (N-1) ((r*N+(r+1+g))-(r+1)-g) (s*N-s-v) -
      size (N-1) ((r*N+(r+1+g))-(r+1)) (s*N-s) - size N ((r*N+(r+1+g))-g) (s*N-v) := by
  simp only [ref,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C,
     Polynomial.eval_X]
  rw [size_cast _ _ _ (by omega), size_cast _ _ _ (by omega),
    size_cast _ _ _ (by omega), size_cast _ _ _ (by omega)]
  rw [Nat.cast_sub np, Nat.cast_sub (by omega : g ≤ (r*N+(r+1+g))-(r+1)), Nat.cast_sub (by omega : v≤s*N-s),
    Nat.cast_sub (by omega : r+1≤(r*N+(r+1+g))), Nat.cast_sub (by omega : s≤s*N),
    Nat.cast_sub (by omega : g≤(r*N+(r+1+g))), Nat.cast_sub (by omega : v≤s*N)]
  push_cast
  ring

variable {F : Type*} [Field F] {G H : Word F} {r s g v : ℕ}
theorem incidence (p : Prime G) (nh : ¬ G ∣ H)
    (bG : G ∈ box F 1 (r+1) s) (h0 : H.weightedTotalDegree wz = 0)
    (hg : H.weightedTotalDegree joint = g) (hv : H.weightedTotalDegree wu = v)
    (hr : 0 < r) (hs : 0 < s)
    (dim : (affineHilbertPolynomial ((cut G H).comap (pack F r s))).natDegree = 2) :
    affineDegree ((cut G H).comap (pack F r s)) ≤ (rate r s g v : ℚ) := by
  refine (affineDegree_le_of_eventually_affineHilbertFunction_le dim
    (bound_ref r s g v) ?_).trans_eq (value_ref r s g v hr)
  filter_upwards [eventually_ge_atTop (r+s+g+v+1)] with N hN
  have yn : N ≤ r*N := Nat.le_mul_of_pos_left N hr
  have un : s+v ≤ s*N := (by omega : s+v≤N).trans (Nat.le_mul_of_pos_left N hs)
  rw [eval_ref _ _ _ _ _ (by omega) yn un, le_sub_iff_add_le, le_sub_iff_add_le]
  have v1 := tight p nh bG h0 hg hv (by omega : 1≤N) (show r+1+g ≤ (r*N+(r+1+g)) by omega) un
  have v2 := hf_le (cut G H) r s N g
  exact_mod_cast (by omega : affineHilbertFunction ((cut G H).comap (pack F r s)) N +
      size N ((r*N+(r+1+g))-g) (s*N-v) + size (N-1) ((r*N+(r+1+g))-(r+1)) (s*N-s) ≤
      size N ((r*N+(r+1+g))) (s*N) + size (N-1) ((r*N+(r+1+g))-(r+1)-g) (s*N-s-v))

end Research6969.Jet88

