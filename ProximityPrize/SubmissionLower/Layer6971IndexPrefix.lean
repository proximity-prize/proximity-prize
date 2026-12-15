import ProximityPrize.SubmissionLower.Layer6971IndexCard

set_option Elab.async false
namespace Koala6971.IndexCard
open K1_13 Koala6971.TrimBank
private theorem tri_choose (n : ℕ) : tri n = n.choose 2 := (Nat.choose_two_right n).symm
private theorem tri_succ (n : ℕ) : tri (n+1) = tri n+n := by
  rw [tri_choose,tri_choose,Nat.choose_succ_succ',Nat.choose_one_right,add_comm]
private theorem twice (n : ℕ) : tri (2*n) = 4*tri n+n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.mul_succ,show 2*n+2=(2*n+1)+1 by omega,tri_succ,tri_succ,ih,tri_succ]
    omega

def choose3 (n : ℕ) := n.descFactorial 3 / 6
theorem choose3_eq (n : ℕ) : choose3 n=n.choose 3 := (Nat.choose_eq_descFactorial_div_factorial n 3).symm

def pref (d n : ℕ) := 4*choose3 n+(1+2*d)*tri n
theorem pref_succ (d n : ℕ) (hd : d≤1) : pref d (n+1) = pref d n + tri (2*n+d) := by
  rcases (by omega : d=0 ∨ d=1) with rfl|rfl
  · simp only [pref,choose3_eq,Nat.choose_succ_succ',←tri_choose,tri_succ,Nat.mul_zero,Nat.add_zero,one_mul,twice]
    rw [show (2 : ℕ) + 1 = 3 by rfl]
    omega
  · simp only [pref,choose3_eq,Nat.choose_succ_succ',←tri_choose,tri_succ,Nat.mul_one,twice]
    rw [show (2 : ℕ) + 1 = 3 by rfl]
    omega

def correction (s n : ℕ) : ℕ :=
  let k := (s+1)/2
  pref (2*k-s) (n-k)

theorem correction_eq (s n : ℕ) : sumN (fun i => tri (2*i-s)) n=correction s n := by
  let k := (s+1)/2
  have hd : 2*k-s≤1 := by dsimp [k]; omega
  induction n with
  | zero => simp [sumN, correction, pref, choose3, tri]
  | succ n ih =>
    rw [sumN,ih]
    change pref (2*k-s) (n-k)+tri (2*n-s) = pref (2*k-s) ((n+1)-k)
    by_cases small : n<k
    · have z1 : (n+1)-k=0 := by omega
      have z2 : 2*n-s=0 := by dsimp [k] at small; omega
      rw [z1,z2,show n-k=0 by omega]; rfl
    · rw [show n+1-k=(n-k)+1 by omega,pref_succ _ _ hd]
      congr 2
      dsimp [k] at *
      omega

def feeRow (a : Shape) (q s : ℕ) : ℕ :=
  let k := min q (min a.t (a.j/2))+1
  if a.j ≤ s then count a.j a.t q*s else
    count a.j a.t q*s + (k*tri (a.j+1-s) - correction s k)

theorem feeRow_eq (a : Shape) (q s : ℕ) : fast a q s=feeRow a q s := by
  simp only [fast,feeRow,correction_eq]

end Koala6971.IndexCard
#print axioms Koala6971.IndexCard.feeRow_eq
