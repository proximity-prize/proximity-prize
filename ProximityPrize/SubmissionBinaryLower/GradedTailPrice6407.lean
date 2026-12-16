import Mathlib.Tactic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407GradedTailPrice

open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1200000

abbrev m : ℕ := 9000
abbrev s : ℕ := 1250
abbrev W : ℕ := 13381670999
abbrev d : ℕ := 12761
abbrev seed (q : ℕ) : ℕ := 350000000*q

def cols (q : ℕ) : ℕ :=
  ∑ j∈Finset.range (d+1),(W+1-1048575*j)*(seed q+1-q*j)

def ordinary (q r : ℕ) : ℕ :=
  ∑ j∈Finset.range r,(r-j)*(seed q+1-q*j)

abbrev tailFee (q : ℕ) : ℕ := 781875*(2*(seed q+1)+120*q*(d+1))

private theorem affine_sum (n : ℕ) (A B C D : ℤ) :
    6*(∑ j∈Finset.range n,(A-B*j)*(C-D*j))=
      6*n*A*C-3*n*(n-1)*(A*D+B*C)+n*(n-1)*(2*n-1)*B*D := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,mul_add,ih]
    push_cast
    ring

theorem sum6 (n A B C D : ℕ) (hB : ∀ j< n,B*j≤ A) (hD : ∀ j< n,D*j≤ C) :
    6*((∑ j∈Finset.range n,(A-B*j)*(C-D*j):ℕ):ℤ)=
      6*n*A*C-3*n*(n-1)*(A*D+B*C)+n*(n-1)*(2*n-1)*B*D := by
  have eq : ((∑ j∈Finset.range n,(A-B*j)*(C-D*j):ℕ):ℤ)=
      ∑ j∈Finset.range n,((A:ℤ)-B*j)*((C:ℤ)-D*j) := by
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have jn := Finset.mem_range.mp hj
    rw [Nat.cast_mul,Nat.cast_sub (hB j jn),Nat.cast_sub (hD j jn),Nat.cast_mul,Nat.cast_mul]
  rw [eq,affine_sum]

theorem numeric (q : ℕ) (hq : q=1 ∨ q=2) :
    (cols q : ℤ)=(29887390579933477089000:ℤ)*q-85393582067925*(q-1) ∧
    (ordinary q m : ℤ)=14176453540506000*(q:ℤ)-40504500*(q-1) ∧
    (ordinary q (m+s) : ℤ)=18387551820767250*(q:ℤ)-52536375*(q-1) ∧
    (ordinary q (m+3*s) : ℤ)=28450323385977250*(q:ℤ)-81287625*(q-1) := by
  have qcap (j : ℕ) (hj : j≤12761) : q*j≤ seed q+1 := by
    have h := Nat.mul_le_mul_left q (show j≤350000000 by omega)
    unfold seed
    rw [Nat.mul_comm 350000000]
    exact h.trans (Nat.le_add_right _ _)
  have c := sum6 (d+1) (W+1) 1048575 (seed q+1) q
    (by intro j hj; change j<12762 at hj; change 1048575*j≤13381671000; omega) (by intro j hj; exact qcap j (Nat.lt_succ_iff.mp hj))
  have m₀ := sum6 m m 1 (seed q+1) q
    (by intro j hj; simpa using hj.le) (by intro j hj; apply qcap; change j<9000 at hj; omega)
  have m₁ := sum6 (m+s) (m+s) 1 (seed q+1) q
    (by intro j hj; simpa using hj.le) (by intro j hj; apply qcap; change j<10250 at hj; omega)
  have m₃ := sum6 (m+3*s) (m+3*s) 1 (seed q+1) q
    (by intro j hj; simpa using hj.le) (by intro j hj; apply qcap; change j<12750 at hj; omega)
  simp only [one_mul] at m₀ m₁ m₃
  change 6*(cols q : ℤ)=_ at c
  change 6*(ordinary q m : ℤ)=_ at m₀
  change 6*(ordinary q (m+s) : ℤ)=_ at m₁
  change 6*(ordinary q (m+3*s) : ℤ)=_ at m₃
  generalize (cols q : ℤ)=n₀ at c ⊢
  generalize (ordinary q m : ℤ)=r₀ at m₀ ⊢
  generalize (ordinary q (m+s) : ℤ)=r₁ at m₁ ⊢
  generalize (ordinary q (m+3*s) : ℤ)=r₃ at m₃ ⊢
  rcases hq with rfl|rfl <;> norm_num [m,s,W,d,seed] at c m₀ m₁ m₃ ⊢ <;> omega

/-- The exact finite-dimensional surplus for every selected profile with
33,000 units of exceptional charge. -/
theorem surplus (q E F : ℕ) (hq : q=1 ∨ q=2) (_sites : E+F≤2097152) (charge : E+3*F=33000) :
    (2097152-E-F)*ordinary q m+E*ordinary q (m+s)+F*ordinary q (m+3*s)+E*tailFee q< cols q := by
  obtain ⟨c,a,b,f⟩ := numeric q hq
  have ecap : E≤33000 := by omega
  have e₁ : (E:ℤ)≤33000 := by exact_mod_cast ecap
  have eq : (E:ℤ)+3*(F:ℤ)=33000 := by exact_mod_cast charge
  have ef : F≤2097152-E := by omega
  have eN : E≤2097152 := by omega
  apply (Int.ofNat_lt).mp
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub eN,Nat.cast_sub ef,Nat.cast_ofNat]
  rw [c,a,b,f]
  rcases hq with rfl|rfl <;> norm_num [tailFee,seed] <;> omega

theorem tail_sum : (∑ l : Fin s, (s - l.val))=781875 := by
  rw [show (∑ l : Fin s, (s - l.val))=∑ l ∈ Finset.range s, (s - l) from Fin.sum_univ_eq_sum_range (fun j => s-j) s]
  have h := sum6 1250 1250 1 1 0 (by intro j hj; simpa using hj.le) (by intro j hj; simp)
  simp only [one_mul,zero_mul,Nat.sub_zero,mul_one] at h
  generalize (∑ l ∈ Finset.range s, (s - l)) = x at h ⊢
  norm_num at h
  omega

end ProximityPrize.SubmissionBinaryLower.B6407GradedTailPrice
