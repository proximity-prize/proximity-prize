import ProximityPrize.SubmissionLower.RowSeries
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 850000
noncomputable section
namespace Aster71.LinearRows
variable {a b u w t : ℕ}

/-- Evaluate the integral by two natural products and one final subtraction. -/
def plain (a w t : ℕ) :=
  let z := w+t/2-2*t
  let n := min (t/2+1) (w+t/2+1-2*t)
  let h := 2*(a-(t-t/2))+2
  n*(6*(z+1)*(h-z)+(n-1)*(2*n-1)-3*(h+1)*(n-1))/12

theorem plain_eq (ha : w ≤ a) (t : ℕ) : plain a w t = vol a w t := by
  let z := rem w t
  let n := length w t
  let h := 2*(a-cut t)+2
  have hz : z ≤ h := by unfold h z rem cut;omega
  let L := 6*(z+1)*(h-z)+(n-1)*(2*n-1)
  let R := 3*(h+1)*(n-1)
  have hh : (2:ℤ)*(a-cut t:ℕ)+2-(z:ℤ) = ↑(h-z) := by unfold h at *;omega
  have he : integrated z (↑(h-z:ℕ)) n = (↑(n*L):ℤ)-↑(n*R) := by
    unfold integrated L R
    by_cases hn : n = 0
    · simp [hn]
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,
      Nat.cast_sub hz,Nat.cast_sub (show 1 ≤ n by omega),
      Nat.cast_sub (show 1 ≤ 2*n by omega)]
    ring
  change n*(L-R)/12=(integrated z (2*(a-cut t:ℕ)+2-(z:ℤ)) n/12).toNat
  rw [hh,he,Nat.mul_sub]
  omega

def simple (a w b u q t : ℕ) :=
  plain a w t - (if q ≤ t then plain (a-b) (w-u) (t-q) else 0)

theorem simple_eq (ha : w≤a) (ht : w-u ≤ a-b) (q : ℕ) :
    simple a w b u q = count a w b u q := by
  funext t
  simp only [simple,count,plain_eq ha,plain_eq ht]
end Aster71.LinearRows

namespace Aster71.Swell
variable {a b c d e i j l q r u w x z : ℕ} {xs : List Node}
open Finset
theorem cropRow (i x : ℕ) (xs : List Node) (a w b u : ℕ) :
    rowSeries (LinearRows.simple a w b u 3) w 5 9 0 i x xs =
    rowSeries (LinearRows.simple a w b u 3) (2*w/3) 5 9 0 i x xs := by
  rw [rowSeries_eq _ (by decide) (Nat.zero_le _),rowSeries_eq _ (by decide) (Nat.zero_le _)]
  symm
  refine sum_subset (fun t ht => ?_) ?_
  · simp only [mem_Ico] at ht ⊢
    omega
  intro t ht hn
  simp only [mem_Ico] at ht hn
  have h₀ : w+t/2+1-2*t = 0 := by omega
  have hz : LinearRows.plain a w t = 0 := by
    simp only [LinearRows.plain,h₀,Nat.min_zero,Nat.zero_mul,Nat.zero_div]
  rw [LinearRows.simple,hz,Nat.zero_sub,zero_mul]

theorem pageSimpleM (h : mixedPageTest b u a w l e i x xs=true)
    (ha : w ≤ a) (ht : w-u ≤ a-b)
    (hs : rowSeries (LinearRows.simple a w b u 3) (2*w/3) 5 9 0 i x xs≤c) :
    PageM b u a w l e c := by
  rw [←cropRow,LinearRows.simple_eq ha ht] at hs
  exact pageGroupedM h fun q hq hq' => by rwa [show q=3 by omega]
end Aster71.Swell
end
