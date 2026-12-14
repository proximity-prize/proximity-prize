import ProximityPrize.SubmissionBinaryLower.TerminalCycleIndependent6438

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6600

namespace ProximityPrize.SubmissionBinaryLower.B6438Cycle
open Polynomial Module
open scoped BigOperators
variable {K : Type*} [Field K] [CharP K 2]

def Shape (P : K[X]) : Prop :=
  ∀ i : ℕ, 0 < i → P.coeff i ≠ 0 → ∃ j : ℕ, i=2^j

theorem shrink {P : K[X]} {n : ℕ} (h : Shape P) (d : P.natDegree ≤ 2^(n+1))
    (top : P.coeff (2^(n+1))=0) : P.natDegree ≤ 2^n := by
  by_contra! hgt
  have nz : P ≠ 0 := by
    intro hz
    rw [hz,natDegree_zero] at hgt
    omega
  have nc : P.coeff P.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr nz
  obtain ⟨j,hj⟩ := h _ (by omega) nc
  rw [hj] at hgt d nc
  have a := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp hgt
  have b := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp d
  exact nc ((by omega : j=n+1).symm ▸ top)

theorem shape_sub {P Q : K[X]} {c : K} (h : Shape P) (k : Shape Q) :
    Shape (P - C c * Q) := by
  intro i hi nz
  rw [coeff_sub,coeff_C_mul] at nz
  by_cases a : P.coeff i=0
  · exact k i hi (fun b => by rw [a,b,mul_zero,sub_zero] at nz; contradiction)
  exact h i hi a

theorem shape_twist {P : K[X]} (f : K →+* K) (h : Shape P) : Shape (P.map f) := by
  intro i hi nz
  rw [coeff_map] at nz
  exact h i hi (fun e => by rw [e,map_zero] at nz; contradiction)

theorem shape_square {P : K[X]} (h : Shape P) : Shape (P^2) := by
  intro i hi nz
  by_contra bad
  apply nz
  have eq : P = ∑ n ∈ P.support, monomial n (P.coeff n) := P.sum_monomial_eq.symm
  rw [eq, sum_pow_char, finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro n hn
  have ne : i ≠ n*2 := by
    rintro rfl
    obtain ⟨j,hj⟩ := h n (by omega) (mem_support_iff.mp hn)
    exact bad ⟨j+1,by rw [hj,pow_succ]⟩
  rw [monomial_pow, coeff_monomial, Finsupp.single_eq_of_ne ne]

theorem cancel {n : ℕ} (P Q : K[X]) (hp : Shape P) (hq : Shape Q)
    (dp : P.natDegree ≤ 2^(n+1)) (dq : Q.natDegree=2^(n+1)) :
    ∃ c : K, (P - C c * Q).natDegree ≤ 2^n ∧ (P.natDegree=2^(n+1) → c ≠ 0) := by
  have q : Q.coeff (2^(n+1)) ≠ 0 := by
    rw [← dq]
    exact leadingCoeff_ne_zero.mpr (fun z => by rw [z,natDegree_zero] at dq; exact (by positivity : 0 < 2^(n+1)).ne dq)
  refine ⟨P.coeff (2^(n+1))/Q.coeff (2^(n+1)), ?_, ?_⟩
  · apply shrink (shape_sub hp hq)
    · exact natDegree_sub_le _ _ |>.trans (max_le dp ((natDegree_C_mul_le _ _).trans dq.le))
    rw [coeff_sub,coeff_C_mul,div_mul_cancel₀ _ q,sub_self]
  intro d
  apply div_ne_zero _ q
  rw [← d]
  exact leadingCoeff_ne_zero.mpr (fun z => by rw [z,natDegree_zero] at d; exact (by positivity : 0 < 2^(n+1)).ne d)

theorem reduce {P Y₂ : K[X]} (h : Shape P) (k : Shape Y₂) (dp : P.natDegree ≤ 512)
    (pn : P≠0) (dy : Y₂.natDegree=1024)
    (kill : ∀ Q : K[X], Q.natDegree ≤ 256 → (∀ x : K, P.eval x=0 → Y₂.eval x=0 → Q.eval x=0) → Q=0) :
    P.natDegree=512 ∧ ∃ a b : K, a ≠ 0 ∧ Y₂ = C a * P^2 + C b * P := by
  have de : P.natDegree=512 := by
    by_contra ne
    have top := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_ne dp ne)
    exact pn (kill _ (shrink (n:=8) h dp top) (fun _ z _ => z))
  have ds : (P^2).natDegree=1024 := by rw [natDegree_pow,de]
  obtain ⟨a,da,an⟩ := cancel (n:=9) Y₂ (P^2) k (shape_square h) dy.le ds
  obtain ⟨b,db,_⟩ := cancel (n:=8) _ P (shape_sub k (shape_square h)) h da de
  have eq := kill _ db (by
    intro x px yx
    simp only [eval_sub,eval_mul,eval_pow,px,yx,zero_pow (by decide : 2 ≠ (0:ℕ)),mul_zero,sub_zero])
  refine ⟨de,a,b,an dy,?_⟩
  linear_combination eq

end ProximityPrize.SubmissionBinaryLower.B6438Cycle
