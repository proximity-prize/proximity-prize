import ProximityPrize.SubmissionBinaryLower.GradedShearAffineMoments6407
import Mathlib.Tactic

namespace ProximityPrize.SubmissionBinaryLower.B6407GradedShear

open scoped BigOperators
open B6407TotalDegree (diagonalTop)
open B6407HomogeneousShear (cut)

def earlyNumerator (w n : ℤ) : Fin 8 → ℤ :=
  ![12*n*(n+1), 8*(n-1)*n*(n+1), 0, 4*(2*w-1)*(n-1)*n*(n+1),
    (2*w-1)*(n-1)*n*(n+1)*(3*n-2), 0, 0, 0]

private theorem earlyIncrement (w s J d : ℕ) (hw : 1 ≤ w) (hs : d ≤ s) (hj : d ≤ J)
    (i : Fin 8) :
    24 * ((affineMomentAt w s J d i : ℕ) : ℤ) =
      earlyNumerator w ((d:ℤ)+1) i - earlyNumerator w d i := by
  have cut0 : cut J d = 0 := Nat.sub_eq_zero_of_le hj
  have width : diagonalWidth s J d = d+1 := by
    simp [diagonalWidth, diagonalTop, min_eq_right hs, not_lt.mpr hs, cut0]
  have indices : diagonalIndexSum s J d = d*(d+1)/2 := by
    simp [diagonalIndexSum, cut0, width, Nat.mul_comm]
  have evenHalf : d*(d+1)/2*2 = d*(d+1) :=
    Nat.div_mul_cancel (Nat.two_dvd_mul_add_one d)
  have smaller : d*(d+1)/2 ≤ w*d*(d+1) :=
    (Nat.div_le_self _ _).trans (by nlinarith [Nat.mul_le_mul_right (d*(d+1)) hw])
  have charge : 2*(diagonalChargeSum w s J d : ℤ) = (2*(w:ℤ)-1)*d*(d+1) := by
    unfold diagonalChargeSum
    rw [width, indices, Nat.cast_sub smaller]
    push_cast
    have hh := congrArg (fun k : ℕ => (k:ℤ)) evenHalf
    push_cast at hh
    linear_combination -hh
  fin_cases i <;> simp [affineMomentAt, earlyNumerator, width, cut0] <;>
    first | (ring <;> done) | (linear_combination 12*charge <;> done) | linear_combination 12*(d:ℤ)*charge

theorem earlyMomentPrefix (w s J n : ℕ) (hw : 1 ≤ w) (hs : n ≤ s+1) (hj : n ≤ J+1)
    (i : Fin 8) :
    24 * ((affineMoments w s J n i : ℕ) : ℤ) = earlyNumerator w n i := by
  induction n with
  | zero =>
    fin_cases i <;> simp [affineMoments, earlyNumerator]
  | succ n ih =>
    have step := earlyIncrement w s J n hw (by omega) (by omega) i
    have prev := ih (by omega) (by omega)
    have more : affineMoments w s J (n+1) = affineMoments w s J n + affineMomentAt w s J n := by
      simp [affineMoments, Finset.sum_range_succ]
    rw [more, Pi.add_apply, Nat.cast_add, Nat.cast_succ]
    linarith only [step, prev]

theorem earlyVectorReceipt (w s J n : ℕ) (hw : 1 ≤ w) (hs : n ≤ s+1) (hj : n ≤ J+1)
    (v : Fin 8 → ℕ) (hv : ∀ i, earlyNumerator w n i = 24*(v i : ℤ)) :
    affineMoments w s J n = v := by
  funext i
  have both := earlyMomentPrefix w s J n hw hs hj i
  rw [hv i] at both
  exact_mod_cast (by linarith only [both] : (affineMoments w s J n i : ℤ) = (v i : ℤ))

end ProximityPrize.SubmissionBinaryLower.B6407GradedShear

namespace ProximityPrize.SubmissionBinaryLower.B6407GradedShear

open scoped BigOperators
open B6407TotalDegree (diagonalTop)
open B6407HomogeneousShear (cut)

def doubleRow (w d e n : ℤ) : Fin 8 → ℤ :=
  let c := 2*w*d*n - 2*e*n - n*(n-1)
  ![2*n, 2*d*n, 2*e*n, c, d*c, e*c, 2*e*d*n, 2*e*e*n]

theorem doubleMoment (w s J d : ℕ) (hw : 1 ≤ w) (i : Fin 8) :
    2*((affineMomentAt w s J d i : ℕ):ℤ) =
      doubleRow w d (cut J d) (diagonalWidth s J d) i := by
  let n := diagonalWidth s J d
  let e := cut J d
  have top : diagonalTop s d ≤ d := (Nat.sub_le _ _).trans (Nat.min_le_right _ _)
  have eBound : e ≤ d := Nat.sub_le _ _
  have room : n + e ≤ d+1 := by unfold n diagonalWidth e; omega
  have tri : n*(n-1)/2*2=n*(n-1) := by
    cases hn : n with
    | zero => decide
    | succ k =>
      simp only [Nat.succ_sub_one]
      simpa [Nat.mul_comm] using Nat.div_mul_cancel (Nat.two_dvd_mul_add_one k)
  have indexBound : diagonalIndexSum s J d ≤ w*d*n := by
    change e*n+n*(n-1)/2 ≤ w*d*n
    by_cases zero : n=0
    · simp [zero]
    have rng : e+(n-1)≤d := by omega
    have upper := Nat.mul_le_mul_right n rng
    have more := Nat.mul_le_mul_right (d*n) hw
    calc
      e*n+n*(n-1)/2 ≤ e*n+n*(n-1) := Nat.add_le_add_left (Nat.div_le_self _ _) _
      _ ≤ d*n := by simpa only [Nat.add_mul,Nat.mul_comm n (n-1)] using upper
      _ ≤ w*d*n := by simpa only [Nat.one_mul,Nat.mul_assoc] using more
  have charge : 2*(diagonalChargeSum w s J d : ℤ) =
      2*(w:ℤ)*d*n - 2*(e:ℤ)*n - (n:ℤ)*(n-1) := by
    change 2*((w*d*n-diagonalIndexSum s J d : ℕ):ℤ)=_
    rw [Nat.cast_sub indexBound]
    simp only [diagonalIndexSum, Nat.cast_add, Nat.cast_mul]
    change 2*((w:ℤ)*d*n-((e:ℤ)*n+(↑(n*(n-1)/2):ℤ))) =
      2*(w:ℤ)*d*n-2*(e:ℤ)*n-(n:ℤ)*(n-1)
    by_cases hz : n=0
    · simp [hz]
    have hh : ((n*(n-1)/2:ℕ):ℤ)*2 = (n:ℤ)*(n-1) := by
      have H := congrArg (fun k : ℕ => (k:ℤ)) tri
      simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 1≤n), Nat.cast_one] using H
    linear_combination -hh
  dsimp only [e,n] at charge
  fin_cases i <;> simp [affineMomentAt, doubleRow] <;>
    first | (ring <;> done) | (linear_combination charge <;> done) |
      (linear_combination (d:ℤ)*charge <;> done) | linear_combination (cut J d:ℤ)*charge

def cubicTotal (f : ℤ → ℤ) (k : ℤ) : ℤ :=
  24*k*f 0 + 12*k*(k-1)*(f 1-f 0) +
  4*k*(k-1)*(k-2)*(f 2-2*f 1+f 0) +
  k*(k-1)*(k-2)*(k-3)*(f 3-3*f 2+3*f 1-f 0)

def rowLine (w d e n ds es ns x : ℤ) : Fin 8 → ℤ :=
  doubleRow w (d+ds*x) (e+es*x) (n+ns*x)

private theorem rowLineStep (w d e n ds es ns k : ℤ) (i : Fin 8) :
    cubicTotal (fun x => rowLine w d e n ds es ns x i) (k+1) =
    cubicTotal (fun x => rowLine w d e n ds es ns x i) k + 24*rowLine w d e n ds es ns k i := by
  fin_cases i <;> simp [cubicTotal, rowLine, doubleRow] <;> ring

theorem certifyRowLine (w s J d j : ℕ) (b e n es ns : ℤ) (i : Fin 8) (hw : 1 ≤ w)
    (hd : (d:ℤ)=b+2*j) (he : (cut J d:ℤ)=e+es*j)
    (hn : (diagonalWidth s J d:ℤ)=n+ns*j) :
    2*((affineMomentAt w s J d i:ℕ):ℤ)=rowLine w b e n 2 es ns j i := by
  rw [doubleMoment w s J d hw i]
  unfold rowLine
  rw [←hd,←he,←hn]

theorem momentsNext (w s J a : ℕ) :
    affineMoments w s J (a+1)=affineMoments w s J a+affineMomentAt w s J a := by
  simp [affineMoments, Finset.sum_range_succ]

theorem pairInterval (w s J a k : ℕ) (e0 n0 e1 n1 es ns : ℤ) (i : Fin 8)
    (h0 : ∀ j<k, 2*((affineMomentAt w s J (a+2*j) i:ℕ):ℤ) =
      rowLine w a e0 n0 2 es ns j i)
    (h1 : ∀ j<k, 2*((affineMomentAt w s J (a+2*j+1) i:ℕ):ℤ) =
      rowLine w ((a:ℤ)+1) e1 n1 2 es ns j i) :
    48*((affineMoments w s J (a+2*k) i:ℕ):ℤ) =
    48*((affineMoments w s J a i:ℕ):ℤ) +
      cubicTotal (fun j => rowLine w a e0 n0 2 es ns j i) k +
      cubicTotal (fun j => rowLine w ((a:ℤ)+1) e1 n1 2 es ns j i) k := by
  induction k with
  | zero => simp [cubicTotal]
  | succ k ih =>
    have base := ih (fun j h => h0 j (by omega)) (fun j h => h1 j (by omega))
    have evenRow := h0 k (by omega)
    have oddRow := h1 k (by omega)
    have evenDelta := rowLineStep w a e0 n0 2 es ns k i
    have oddDelta := rowLineStep w ((a:ℤ)+1) e1 n1 2 es ns k i
    rw [show a+2*(k+1)=a+2*k+1+1 by omega, momentsNext, Pi.add_apply, Nat.cast_add,
      momentsNext w s J (a+2*k), Pi.add_apply, Nat.cast_add, Nat.cast_succ]
    linarith only [base, evenRow, oddRow, evenDelta, oddDelta]

end ProximityPrize.SubmissionBinaryLower.B6407GradedShear

namespace ProximityPrize.SubmissionBinaryLower.B6407GradedShear

theorem extendPairReceipt (w s J a k : ℕ) (e0 n0 e1 n1 es ns : ℤ)
    (hw : 1 ≤ w) (v0 v1 : Fin 8 → ℕ) (hbase : affineMoments w s J a = v0)
    (h0 : ∀ j<k, (B6407HomogeneousShear.cut J (a+2*j):ℤ) = e0+es*j ∧
      (diagonalWidth s J (a+2*j):ℤ) = n0+ns*j)
    (h1 : ∀ j<k, (B6407HomogeneousShear.cut J (a+2*j+1):ℤ) = e1+es*j ∧
      (diagonalWidth s J (a+2*j+1):ℤ) = n1+ns*j)
    (hv : ∀ i, 48*(v0 i:ℤ) + cubicTotal (fun j => rowLine w a e0 n0 2 es ns j i) k +
      cubicTotal (fun j => rowLine w ((a:ℤ)+1) e1 n1 2 es ns j i) k = 48*(v1 i:ℤ)) :
    affineMoments w s J (a+2*k) = v1 := by
  funext i
  have h := pairInterval w s J a k e0 n0 e1 n1 es ns i
    (fun j hj => certifyRowLine _ _ _ _ j _ _ _ _ _ i hw (by omega) (h0 j hj).1 (h0 j hj).2)
    (fun j hj => certifyRowLine _ _ _ _ j _ _ _ _ _ i hw (by omega) (h1 j hj).1 (h1 j hj).2)
  rw [hbase, hv i] at h
  exact_mod_cast (by linarith only [h] : (affineMoments w s J (a+2*k) i : ℤ) = (v1 i : ℤ))

end ProximityPrize.SubmissionBinaryLower.B6407GradedShear
