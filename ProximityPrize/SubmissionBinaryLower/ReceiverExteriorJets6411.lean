import ProximityPrize.SubmissionBinaryLower.NativeReceiverGlobal6411
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.ReceiverExteriorJets6411
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
variable {K : Type*} [CommRing K]
local notation "B" => K[X][X]
local notation (priority := high) "Y" => (Polynomial.X : B)

/-- Maximum ordinate degree of each spatial coefficient in coordinates centered at a fixed root. -/
def JetCap (p : B) (n : ℕ) : Prop := ∀ (i j:ℕ), n + 3*i<j → (p.coeff j).coeff i=0

theorem jet_add {p q : B} {n : ℕ} (hp : JetCap p n) (hq : JetCap q n) : JetCap (p+q) n := by
  intro i j e; simp only [coeff_add,hp i j e,hq i j e,zero_add]

theorem jet_mul {p q : B} {m n : ℕ} (hp : JetCap p m) (hq : JetCap q n) : JetCap (p*q) (m + n) := by
  intro i j e
  rw [coeff_mul,finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro ab hab
  have eq := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro xy hxy
  have eq' := Finset.HasAntidiagonal.mem_antidiagonal.mp hxy
  by_cases h : m + 3*xy.1<ab.1
  · rw [hp _ _ h,zero_mul]
  · rw [hq _ _ (by omega),mul_zero]

theorem jet_pow {p : B} {n : ℕ} (hp : JetCap p n) (k:ℕ) : JetCap (p^k) (k*n) := by
  induction k with
  | zero =>
    intro i j hj
    have pos : j≠0 := by omega
    have e : (1:B).coeff j=0 := coeff_eq_zero_of_natDegree_lt (by simpa using Nat.pos_of_ne_zero pos)
    rw [pow_zero,e,coeff_zero]
  | succ k ih => rw [pow_succ,Nat.succ_mul]; exact jet_mul ih hp

theorem jet_mono {p : B} {m n:ℕ} (hp : JetCap p m) (h:m ≤ n) : JetCap p n := by
  intro i j e; exact hp _ _ (by omega)

theorem jet_constant (p:K[X]) : JetCap (C p) 0 := by
  intro i j h
  have e:j≠0:=by omega
  simp [coeff_C,e]

theorem jet_Y : JetCap (Y : B) 1 := by
  intro i j h
  have e:j≠1:=by omega
  simp [coeff_X,Ne.symm e]

/-- A degree drop in just the constant spatial layer bounds all higher Taylor layers. -/
theorem jet_band (p : B) (m:ℕ) (upper : p.natDegree ≤ m + 3)
    (first : ∀ j,m < j → (p.coeff j).coeff 0=0) : JetCap p m := by
  intro i j e
  by_cases z:i=0
  · subst i; exact first j (by omega)
  · rw [coeff_eq_zero_of_natDegree_lt (upper.trans_lt (by omega)),coeff_zero]

/-- The native linear shear produces this homogeneous resolved block. Both algebraic order
and the ordinate cap are explicit, independent of the number of exterior points. -/
theorem jet_scored_block (A B₁ lin : B) (c : K[X]) (J s d e k : ℕ)
    (free : JetCap A 4) (slope : JetCap B₁ 0) (shear : JetCap lin 2)
    (edge : e = d - J) (grade : d ≤ J + s) (kr : k + e ≤ s) (kn : k + e ≤ d) :
    JetCap (C c*lin^e*A^k*B₁^(s-e-k)*(Y : B)^(d-e-k)) (J+3*s) := by
  have h := jet_mul (jet_mul (jet_mul (jet_mul (jet_constant c) (jet_pow shear e))
    (jet_pow free k)) (jet_pow slope (s-e-k))) (jet_pow jet_Y (d-e-k))
  apply jet_mono h
  simp only [zero_add,Nat.mul_one,Nat.mul_zero,add_zero]
  omega

/-- Generic exterior slope and free forms, specialized at the centre, and their homogeneous shear.
All bounds are on actual coefficients of arbitrary spatial degree. -/
theorem native_jet_inputs (A B₁ : B) (den dd : K[X])
    (Amax:A.natDegree ≤ 5) (Bmax:B₁.natDegree ≤ 4) (den0 : den.coeff 0=0)
    (A0 : ∀ j,4<j → (A.coeff j).coeff 0=0) (B0 : ∀ j,0<j → (B₁.coeff j).coeff 0=0)
    (B1 : (B₁.coeff 4).coeff 1=0) :
    JetCap A 4 ∧ JetCap B₁ 0 ∧ JetCap (C den*A+C dd*Y*B₁) 2 := by
  have capA := jet_band A 4 (Amax.trans (by decide)) A0
  have capB : JetCap B₁ 0 := by
    intro i j large
    by_cases beyondDegree : 4 < j
    · rw [coeff_eq_zero_of_natDegree_lt (Bmax.trans_lt beyondDegree),coeff_zero]
    · rcases Nat.eq_zero_or_pos i with rfl | pos
      · exact B0 j (by omega)
      · have one : i = 1 := by omega
        have four : j = 4 := by omega
        simpa only [one,four] using B1
  refine ⟨capA,capB,?_⟩
  apply jet_add
  · apply jet_band _ 2 ((natDegree_C_mul_le _ _).trans Amax)
    intro j hj
    rw [coeff_C_mul,mul_coeff_zero,den0,zero_mul]
  · have h := jet_mul (jet_mul (jet_constant dd) jet_Y) capB
    exact jet_mono h (by decide)

#print axioms jet_scored_block
#print axioms native_jet_inputs
end ProximityPrize.SubmissionBinaryLower.ReceiverExteriorJets6411
