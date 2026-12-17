import ProximityPrize.SubmissionLower.Jet91Count
import ProximityPrize.SubmissionLower.Jet91Split
namespace Jet91
noncomputable section
open Finset
open K1_13 (Shape)
open K1_13_6_2_3_1 (pair evenSlice oddSlice pairedSum)
open Contact83Low48BentCount (sliceFour)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000
structure Quartic where
  c00 : ℚ
  c01 : ℚ
  c02 : ℚ
  c03 : ℚ
  c04 : ℚ
  c10 : ℚ
  c11 : ℚ
  c12 : ℚ
  c13 : ℚ
  c20 : ℚ
  c21 : ℚ
  c22 : ℚ
  c30 : ℚ
  c31 : ℚ
  c40 : ℚ
def terms (b j t x y z:ℚ) : Quartic where
  c00 := 1
  c01 := -2*x - y + z/2
  c02 := 4*x*y - x*z - y^2 + 2*y*z - 5*z^2/2
  c03 := -2*x*y^2 - 2*x*y*z + 3*x*z^2 + y^3 - 3*y^2*z/2 + 11*y*z^2/2 - 13*z^3/2
  c04 := 4*x*y^2*z - 12*x*y*z^2 + 12*x*z^3 - 2*y^3*z + 7*y^2*z^2 - 10*y*z^3 + 9*z^4/2
  c10 := 2*b + j - t/2
  c11 := -4*b*y + b*z - 4*j*x + 2*j*y - 2*j*z + t*x - 2*t*y + 5*t*z
  c12 := 2*b*y^2 + 2*b*y*z - 3*b*z^2 + 4*j*x*y + 2*j*x*z - 3*j*y^2 + 3*j*y*z - 11*j*z^2/2 + 2*t*x*y - 6*t*x*z + 3*t*y^2/2 - 11*t*y*z + 39*t*z^2/2
  c13 := -4*b*y^2*z + 12*b*y*z^2 - 12*b*z^3 - 8*j*x*y*z + 12*j*x*z^2 + 6*j*y^2*z - 14*j*y*z^2 + 10*j*z^3 - 4*t*x*y^2 + 24*t*x*y*z - 36*t*x*z^2 + 2*t*y^3 - 14*t*y^2*z + 30*t*y*z^2 - 18*t*z^3
  c20 := 4*b*j - b*t - j^2 + 2*j*t - 5*t^2/2
  c21 := -4*b*j*y - 2*b*j*z - 2*b*t*y + 6*b*t*z - 2*j^2*x + 3*j^2*y - 3*j^2*z/2 - 2*j*t*x - 3*j*t*y + 11*j*t*z + 3*t^2*x + 11*t^2*y/2 - 39*t^2*z/2
  c22 := 8*b*j*y*z - 12*b*j*z^2 + 4*b*t*y^2 - 24*b*t*y*z + 36*b*t*z^2 + 4*j^2*x*z - 6*j^2*y*z + 7*j^2*z^2 + 8*j*t*x*y - 24*j*t*x*z - 6*j*t*y^2 + 28*j*t*y*z - 30*j*t*z^2 - 12*t^2*x*y + 36*t^2*x*z + 7*t^2*y^2 - 30*t^2*y*z + 27*t^2*z^2
  c30 := 2*b*j^2 + 2*b*j*t - 3*b*t^2 - j^3 + 3*j^2*t/2 - 11*j*t^2/2 + 13*t^3/2
  c31 := -4*b*j^2*z - 8*b*j*t*y + 24*b*j*t*z + 12*b*t^2*y - 36*b*t^2*z + 2*j^3*z - 4*j^2*t*x + 6*j^2*t*y - 14*j^2*t*z + 12*j*t^2*x - 14*j*t^2*y + 30*j*t^2*z - 12*t^3*x + 10*t^3*y - 18*t^3*z
  c40 := 4*b*j^2*t - 12*b*j*t^2 + 12*b*t^3 - 2*j^3*t + 7*j^2*t^2 - 10*j*t^3 + 9*t^4/2
def Quartic.atPair (F:Quartic) (n h:ℚ) :=
    F.c00 +
    F.c01 * h +
    F.c02 * h^2 +
    F.c03 * h^3 +
    F.c04 * h^4 +
    F.c10 * n +
    F.c11 * n * h +
    F.c12 * n * h^2 +
    F.c13 * n * h^3 +
    F.c20 * n^2 +
    F.c21 * n^2 * h +
    F.c22 * n^2 * h^2 +
    F.c30 * n^3 +
    F.c31 * n^3 * h +
    F.c40 * n^4
theorem slicePair (b j t x y z n h:ℚ) :
    (terms b j t x y z).atPair n h = sliceFour (n*b-h*x) (n*j-h*y) (n*t-h*z) := by
  simp only [terms,Quartic.atPair,sliceFour,pairedSum,pair,evenSlice,oddSlice]
  ring
namespace Quartic

def step1 (F:Quartic) (v:ℚ) :=
    F.c00 * v +
    F.c01 * v * (1/2) +
    F.c02 * v * (1/6) +
    F.c04 * v * (-1/30)
def step2 (F:Quartic) (v:ℚ) :=
    F.c01 * v^2 * (1/2) +
    F.c02 * v^2 * (1/2) +
    F.c03 * v^2 * (1/4) +
    F.c10 * v +
    F.c11 * v * (1/2) +
    F.c12 * v * (1/6)
def step3 (F:Quartic) (v:ℚ) :=
    F.c02 * v^3 * (1/3) +
    F.c03 * v^3 * (1/2) +
    F.c04 * v^3 * (1/3) +
    F.c11 * v^2 * (1/2) +
    F.c12 * v^2 * (1/2) +
    F.c13 * v^2 * (1/4) +
    F.c20 * v +
    F.c21 * v * (1/2) +
    F.c22 * v * (1/6)
def step4 (F:Quartic) (v:ℚ) :=
    F.c03 * v^4 * (1/4) +
    F.c04 * v^4 * (1/2) +
    F.c12 * v^3 * (1/3) +
    F.c13 * v^3 * (1/2) +
    F.c21 * v^2 * (1/2) +
    F.c22 * v^2 * (1/2) +
    F.c30 * v +
    F.c31 * v * (1/2)
def step5 (F:Quartic) (v:ℚ) :=
    F.c04 * v^5 * (1/5) +
    F.c13 * v^4 * (1/4) +
    F.c22 * v^3 * (1/3) +
    F.c31 * v^2 * (1/2) +
    F.c40 * v
def accum (F:Quartic) (n v:ℚ) :=
    F.c00 * v +
    F.c01 * v * (1/2) +
    F.c01 * v^2 * (1/2) +
    F.c02 * v * (1/6) +
    F.c02 * v^2 * (1/2) +
    F.c02 * v^3 * (1/3) +
    F.c03 * v^2 * (1/4) +
    F.c03 * v^3 * (1/2) +
    F.c03 * v^4 * (1/4) +
    F.c04 * v * (-1/30) +
    F.c04 * v^3 * (1/3) +
    F.c04 * v^4 * (1/2) +
    F.c04 * v^5 * (1/5) +
    F.c10 * n * v +
    F.c11 * n * v * (1/2) +
    F.c11 * n * v^2 * (1/2) +
    F.c12 * n * v * (1/6) +
    F.c12 * n * v^2 * (1/2) +
    F.c12 * n * v^3 * (1/3) +
    F.c13 * n * v^2 * (1/4) +
    F.c13 * n * v^3 * (1/2) +
    F.c13 * n * v^4 * (1/4) +
    F.c20 * n^2 * v +
    F.c21 * n^2 * v * (1/2) +
    F.c21 * n^2 * v^2 * (1/2) +
    F.c22 * n^2 * v * (1/6) +
    F.c22 * n^2 * v^2 * (1/2) +
    F.c22 * n^2 * v^3 * (1/3) +
    F.c30 * n^3 * v +
    F.c31 * n^3 * v * (1/2) +
    F.c31 * n^3 * v^2 * (1/2) +
    F.c40 * n^4 * v
theorem full (F:Quartic) (n:ℚ) (m:ℕ) :
    (∑i∈range m, F.atPair n ((i:ℚ)+1)) = F.accum n (m:ℚ) := by
  induction m with
  | zero => simp [accum]
  | succ k ih =>
    rw [sum_range_succ, ih, Nat.cast_succ]
    unfold accum atPair
    ring
open Polynomial

def allRows (F:Quartic) (v:ℚ) : Polynomial ℚ :=
    C (F.step1 v) * Polynomial.X^1 +
    C (F.step2 v) * Polynomial.X^2 +
    C (F.step3 v) * Polynomial.X^3 +
    C (F.step4 v) * Polynomial.X^4 +
    C (F.step5 v) * Polynomial.X^5
def headRow (F:Quartic) : Polynomial ℚ :=
    C (F.c00) * Polynomial.X^0 +
    C (F.c10) * Polynomial.X^1 +
    C (F.c20) * Polynomial.X^2 +
    C (F.c30) * Polynomial.X^3 +
    C (F.c40) * Polynomial.X^4
theorem eval_allRows (F:Quartic) (v n:ℚ) :
    (F.allRows v).eval n = F.accum n (n*v) := by
  simp only [allRows,eval_add,eval_mul,eval_pow,eval_X,eval_C,step1,step2,step3,step4,step5,accum]
  ring
theorem eval_headRow (F:Quartic) (n:ℚ) : F.headRow.eval n = F.atPair n 0 := by
  simp [headRow,atPair]
theorem coeff_allRows (F:Quartic) (v:ℚ) : (F.allRows v).coeff 5 = F.step5 v := by
  simp [allRows,coeff_C_mul_X_pow]
theorem coeff_headRow (F:Quartic) : F.headRow.coeff 5 = 0 := by
  simp [headRow,coeff_C_mul_X_pow]
end Quartic

def coeff5 (b j t u v a d c:ℚ) : ℚ :=
  (terms b j t (1/2) 2 1).step5 (2*u) +
  (terms (b-u) (j-4*u) (t-2*u) (1/2+a) (2+d) (1+c)).step5 (2*v)
def bottom (W:Wide) := terms W.L.b W.L.j W.L.t (1/2) 2 1
def top (A:Shape) (W:Wide) :=
  terms ((W.L.b:ℚ)-W.u) ((W.L.j:ℚ)-4*W.u) ((W.L.t:ℚ)-2*W.u)
    (1/2+A.b) (2+A.j) (1+A.t)
def latticePolynomial (A:Shape) (W:Wide) : Polynomial ℚ :=
  (bottom W).headRow + (bottom W).allRows (2*W.u) + (top A W).allRows (2*W.v)
theorem latticePolynomial_coeff (A:Shape) (W:Wide) :
    (latticePolynomial A W).coeff 5 = coeff5 W.L.b W.L.j W.L.t W.u W.v A.b A.j A.t := by
  simp only [latticePolynomial,Polynomial.coeff_add,Quartic.coeff_headRow,Quartic.coeff_allRows,
    zero_add]
  rfl


private theorem fitLow (A:Shape) (W:Wide) (n h:ℕ) (hh:h ≤ 2*n*W.u) :
    evalRow A (Scale n W) h = (bottom W).atPair n h := by
  have he : h - 2*(Scale n W).u = 0 := by
    change h - 2*(n*W.u) = 0
    rw [← Nat.mul_assoc]
    omega
  rw [evalRow,he,bottom,slicePair]
  simp only [Scale,K1_13.Shape.scale]
  push_cast
  congr 1 <;> ring
private theorem fitTop (A:Shape) (W:Wide) (n h:ℕ) :
    evalRow A (Scale n W) (2*n*W.u+1+h) = (top A W).atPair n ((h:ℚ)+1) := by
  have he : 2*n*W.u+1+h - 2*(Scale n W).u = h+1 := by
    change 2*n*W.u+1+h - 2*(n*W.u) = h+1
    rw [← Nat.mul_assoc]
    omega
  rw [evalRow,he,top,slicePair]
  simp only [Scale,K1_13.Shape.scale]
  push_cast
  congr 1 <;> ring

theorem latticePolynomial_eval (A:Shape) (W:Wide) (h:Valid A W) (n:ℕ) :
    (latticePolynomial A W).eval (n:ℚ) = ((latticePoints A (Scale n W)).ncard:ℚ) := by
  rw [card_eq _ _ (valid_scale h n),scale_H]
  have hw : 2*(n*W.H)+1 = (2*n*W.u+1) + 2*n*W.v := by unfold Wide.H; ring
  rw [hw,sum_range_add,sum_range_succ']
  simp only [latticePolynomial,Polynomial.eval_add,Quartic.eval_headRow,Quartic.eval_allRows]
  have hv (r:ℕ) : (n:ℚ)*(2*r) = (↑(2*n*r):ℚ) := by push_cast; ring
  rw [hv,hv,← Quartic.full,← Quartic.full]
  congr 1
  · rw [add_comm]
    congr 1
    · refine sum_congr rfl fun i hi => ?_
      simpa only [Nat.cast_add,Nat.cast_one] using (fitLow A W n (i+1) (mem_range.mp hi)).symm
    · simpa only [Nat.cast_zero] using (fitLow A W n 0 (Nat.zero_le _)).symm
  · exact sum_congr rfl fun i _ => (fitTop A W n i).symm
end
end Jet91

