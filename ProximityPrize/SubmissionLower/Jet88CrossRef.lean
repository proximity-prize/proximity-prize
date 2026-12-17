import ProximityPrize.SubmissionLower.Jet88CrossTight
import ProximityPrize.SubmissionLower.Jet88Ref

noncomputable section
namespace Research6969.Jet88
open MvPolynomial
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 3200000

open Filter

def rateCross (r s w g v : ℕ) := 3*g*s^2+(6*r-1)*v*s+(3*r-2)*w*s^2

def refCross (r s w g v : ℚ) : Polynomial ℚ :=
  let a := g*s^2 + 2*r*v*s
  let b := 3*g*s + 2*(1-g)*s*v + r*v*(3-v)
  let c := 2*g + (1-g)*v*(3-v)
  let u := s-3+2*v
  let lin := (2-2*r)*s*u + (3+w)*2*s^2+2*r*s*(3-2*v)
  let con := (-3-w)*s*u+2*r*(1-v)*(2-v)
  Polynomial.C ((3*a-s*v+(3*r-2)*w*s^2)/2) * Polynomial.X^2 +
    Polynomial.C ((-a+2*b-2*s*v+(3-v)*v-v*(3-v-s)+4*(r+1+g)*s*v)/2+w*lin/4) * Polynomial.X + Polynomial.C ((c+(r+1+g)*v*(3-v))/2+w*con/4)
theorem bound_refCross (r s w g v : ℚ) : (refCross r s w g v).natDegree ≤ 2 := by
  apply Polynomial.natDegree_add_le_of_degree_le
  · apply Polynomial.natDegree_add_le_of_degree_le
    · exact Polynomial.natDegree_C_mul_X_pow_le _ _
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  · simp
theorem value_refCross (r s w g v : ℕ) (hr : 0 < r) :
    (Nat.factorial 2 : ℚ) * (refCross r s w g v).coeff 2 = rateCross r s w g v := by
  simp only [refCross, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
    Polynomial.coeff_C, rateCross, show Nat.factorial 2=2 from rfl]
  push_cast
  rw [Nat.cast_sub (by omega : 1 ≤ 6*r), Nat.cast_sub (by omega : 2 ≤ 3*r)]
  norm_num
  ring

theorem eval_refCross (r s w g v N : ℕ) (np : 1+w ≤ N) (yn : N ≤ r*N) (un : s+v ≤ s*N) :
   (refCross r s w g v).eval (N : ℚ) =
    (size N ((r*N+(r+1+g))) (s*N):ℚ) + size (N-1-w) ((r*N+(r+1+g))-(r+1)-g) (s*N-s-v) -
      size (N-1) ((r*N+(r+1+g))-(r+1)) (s*N-s) - size (N-w) ((r*N+(r+1+g))-g) (s*N-v) := by
  simp only [refCross,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C,
     Polynomial.eval_X]
  rw [size_cast _ _ _ (by omega), size_cast _ _ _ (by omega),
    size_cast _ _ _ (by omega), size_cast _ _ _ (by omega)]
  rw [Nat.cast_sub (by omega : w≤N-1), Nat.cast_sub (by omega : 1≤N), Nat.cast_sub (by omega : w≤N), Nat.cast_sub (by omega : g ≤ (r*N+(r+1+g))-(r+1)), Nat.cast_sub (by omega : v≤s*N-s),
    Nat.cast_sub (by omega : r+1≤(r*N+(r+1+g))), Nat.cast_sub (by omega : s≤s*N),
    Nat.cast_sub (by omega : g≤(r*N+(r+1+g))), Nat.cast_sub (by omega : v≤s*N)]
  push_cast
  ring

variable {F : Type*} [Field F] {G H : Word F} {r s w g v : ℕ}
theorem incidenceCross (p : Prime G) (nh : ¬ G ∣ H)
    (bG : G ∈ box F 1 (r+1) s) (h0 : H.weightedTotalDegree wz = w)
    (hg : H.weightedTotalDegree joint = g) (hv : H.weightedTotalDegree wu = v)
    (hr : 0 < r) (hs : 0 < s)
    (dim : (affineHilbertPolynomial ((cut G H).comap (pack F r s))).natDegree = 2) :
    affineDegree ((cut G H).comap (pack F r s)) ≤ (rateCross r s w g v : ℚ) := by
  refine (affineDegree_le_of_eventually_affineHilbertFunction_le dim
    (bound_refCross r s w g v) ?_).trans_eq (value_refCross r s w g v hr)
  filter_upwards [eventually_ge_atTop (r+s+w+g+v+1)] with N hN
  have yn : N ≤ r*N := Nat.le_mul_of_pos_left N hr
  have un : s+v ≤ s*N := (by omega : s+v≤N).trans (Nat.le_mul_of_pos_left N hs)
  rw [eval_refCross _ _ _ _ _ _ (by omega) yn un, le_sub_iff_add_le, le_sub_iff_add_le]
  have v1 := tightCross p nh bG h0 hg hv (by omega : 1+w≤N) (show r+1+g ≤ (r*N+(r+1+g)) by omega) un
  have v2 := hf_le (cut G H) r s N g
  exact_mod_cast (by omega : affineHilbertFunction ((cut G H).comap (pack F r s)) N +
      size (N-w) ((r*N+(r+1+g))-g) (s*N-v) + size (N-1) ((r*N+(r+1+g))-(r+1)) (s*N-s) ≤
      size N ((r*N+(r+1+g))) (s*N) + size (N-1-w) ((r*N+(r+1+g))-(r+1)-g) (s*N-s-v))

end Research6969.Jet88


