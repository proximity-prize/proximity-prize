-- ArcTables
import ProximityPrize.SubmissionLower.Arc178
set_option linter.all false

set_option Elab.async false
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false

/- AsterConsecutive71 -/
section
/-! Consecutive singular Taylor systems determine one coprime multiplier
pair. This lemma is purely univariate and does not use differential invariance. -/

set_option maxHeartbeats 900000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71

open Polynomial
open scoped Classical

variable {E : Type} [Field E] {a b d k m n y : ℕ}
variable {V W L M R S A B : Polynomial E}

def Approx (V W : Polynomial E) (d y : ℕ) (L M : Polynomial E) : Prop :=
  (L ≠ 0 ∨ M ≠ 0) ∧ L.natDegree < y+d ∧ M.natDegree+d < y ∧
    Polynomial.X^(2*y) ∣ V*L+W*M

theorem small_power {f : Polynomial E} (hd : f.natDegree < n)
    (h : Polynomial.X^n ∣ f) : f = 0 := by
  by_contra hn
  have he := Polynomial.natDegree_le_of_dvd h hn
  rw [natDegree_X_pow] at he
  exact hd.not_ge he

theorem order_cancel_degree {f g : Polynomial E} (hg : g ≠ 0)
    (hd : g.natDegree + m ≤ n) (h : Polynomial.X^n ∣ g*f) :
    Polynomial.X^m ∣ f := by
  by_cases hf : f = 0
  · rw [hf]; exact dvd_zero _
  have h₁ : n ≤ (g*f).rootMultiplicity 0 :=
    (le_rootMultiplicity_iff (mul_ne_zero hg hf)).mpr (by simpa using h)
  rw [rootMultiplicity_mul (mul_ne_zero hg hf)] at h₁
  have h₂ : g.rootMultiplicity 0 ≤ g.natDegree := by
    have hx : (Polynomial.X : Polynomial E)^(g.rootMultiplicity 0) ∣ g := by
      simpa using ((le_rootMultiplicity_iff hg (a := 0)).mp le_rfl)
    simpa only [natDegree_X_pow] using Polynomial.natDegree_le_of_dvd hx hg
  have h₃ : m ≤ f.rootMultiplicity 0 := by omega
  simpa using (le_rootMultiplicity_iff hf).mp h₃

theorem same_ray (hv : ¬ Polynomial.X ∣ V)
    (hL : Polynomial.X^n ∣ V*L+W*M) (hR : Polynomial.X^n ∣ V*R+W*S)
    (hs : L.natDegree+S.natDegree < n) (hr : M.natDegree+R.natDegree < n) :
    L*S = M*R := by
  apply sub_eq_zero.mp
  apply small_power (lt_of_le_of_lt (natDegree_sub_le _ _)
    (max_lt (natDegree_mul_le.trans_lt hs) (natDegree_mul_le.trans_lt hr)))
  apply prime_X.pow_dvd_of_dvd_mul_left n hv
  rw [show V * (L*S-M*R) = (V*L+W*M)*S-(V*R+W*S)*M by ring]
  exact dvd_sub (dvd_mul_of_dvd_left hL _) (dvd_mul_of_dvd_left hR _)

namespace Approx

theorem nonzero (h : Approx V W d y L M)
    (hv : ¬Polynomial.X ∣ V) (hw : ¬Polynomial.X ∣ W) :
    L ≠ 0 ∧ M ≠ 0 := by
  obtain ⟨hne,hl,hm,hf⟩ := h
  constructor
  · intro h
    have hM := hne.resolve_left (not_not.mpr h)
    rw [h,mul_zero,zero_add] at hf
    exact hM (small_power (by omega : M.natDegree < 2*y)
      (prime_X.pow_dvd_of_dvd_mul_left _ hw hf))
  · intro h
    have hL := hne.resolve_right (not_not.mpr h)
    rw [h,mul_zero,add_zero] at hf
    exact hL (small_power (by omega : L.natDegree < 2*y)
      (prime_X.pow_dvd_of_dvd_mul_left _ hv hf))

theorem next_ray (h : Approx V W d y L M) (h' : Approx V W d (y+1) R S)
    (hv : ¬Polynomial.X ∣ V) : L*S=M*R := by
  obtain ⟨_,hl,hm,h₀⟩ := h
  obtain ⟨_,hr,hs,h₁⟩ := h'
  exact same_ray hv h₀ ((pow_dvd_pow _ (by omega : 2*y ≤ 2*(y+1))).trans h₁)
    (by omega) (by omega)

theorem walk (h : Approx V W d a L M) (hv : ¬Polynomial.X ∣ V) (hw : ¬Polynomial.X ∣ W)
    (hab : a ≤ b) (all : ∀ y, a ≤ y → y ≤ b → ∃ U T, Approx V W d y U T) :
    ∃ U T, Approx V W d b U T ∧ L*T=M*U := by
  induction b, hab using Nat.le_induction with
  | base => exact ⟨L,M,h,mul_comm ..⟩
  | succ k ha ih =>
    obtain ⟨U,T,hk,he⟩ := ih (fun y hy hy' => all y hy (Nat.le_succ_of_le hy'))
    obtain ⟨U',T',h'⟩ := all (k+1) (Nat.le_succ_of_le ha) le_rfl
    have hf := hk.next_ray h' hv
    refine ⟨U',T',h',?_⟩
    apply mul_left_cancel₀ (hk.nonzero hv hw).1
    linear_combination L * hf + U' * he

end Approx

theorem coprime_pair {L M : Polynomial E} (hl : L ≠ 0) (hm : M ≠ 0) :
    ∃ C A B : Polynomial E, C ≠ 0 ∧ A ≠ 0 ∧ B ≠ 0 ∧
      IsCoprime A B ∧ L=C*A ∧ M=C*B := by
  let C := GCDMonoid.gcd L M
  have hc : C ≠ 0 := gcd_ne_zero_of_right hm
  refine ⟨C,L/C,M/C,hc,left_div_gcd_ne_zero hl,right_div_gcd_ne_zero hm,
    isCoprime_div_gcd_div_gcd hm,?_,?_⟩
  · exact (EuclideanDomain.mul_div_cancel' hc (GCDMonoid.gcd_dvd_left L M)).symm
  · exact (EuclideanDomain.mul_div_cancel' hc (GCDMonoid.gcd_dvd_right L M)).symm

theorem coprime_ray (hc : IsCoprime A B) (ha : A ≠ 0) (h : A*M=B*L) :
    ∃ C : Polynomial E, L=C*A ∧ M=C*B := by
  have hd : A ∣ L := hc.dvd_of_dvd_mul_left (by rw [← h]; exact dvd_mul_right _ _)
  obtain ⟨C,hC⟩ := hd
  refine ⟨C,hC.trans (mul_comm _ _),?_⟩
  apply mul_left_cancel₀ ha
  rw [h,hC]
  ring

structure Primitive (V W : Polynomial E) (d x n : ℕ) where
  A : Polynomial E
  B : Polynomial E
  nonzeroA : A ≠ 0
  nonzeroB : B ≠ 0
  gcd : IsCoprime A B
  capA : A.natDegree ≤ x+d
  capB : B.natDegree+d ≤ x
  full : A.natDegree = x+d ∨ B.natDegree+d = x
  contact : Polynomial.X^n ∣ V*A+W*B

theorem consecutive (hv : ¬Polynomial.X ∣ V) (hw : ¬Polynomial.X ∣ W)
    (hab : a ≤ b) (all : ∀ y, a ≤ y → y ≤ b → ∃ U T, Approx V W d y U T) :
    ∃ x, d ≤ x ∧ x < a ∧ Nonempty (Primitive V W d x (b+x)) := by
  obtain ⟨L,M,h⟩ := all a le_rfl hab
  obtain ⟨R,S,hb,he⟩ := h.walk hv hw hab all
  obtain ⟨hl,hm⟩ := h.nonzero hv hw
  obtain ⟨hr,hs⟩ := hb.nonzero hv hw
  obtain ⟨C,A,B,hc,ha,hb',cop,hL,hM⟩ := coprime_pair hl hm
  have h' : A*S=B*R := by
    apply mul_left_cancel₀ hc
    rw [← mul_assoc, ← mul_assoc, ← hL, ← hM]
    exact he
  obtain ⟨C',hR,hS⟩ := coprime_ray cop ha h'
  have hc' : C' ≠ 0 := by
    intro h0
    apply hr
    rw [hR,h0,zero_mul]
  obtain ⟨_,h₁,h₂,_⟩ := h
  obtain ⟨_,h₃,h₄,h₅⟩ := hb
  rw [hL,natDegree_mul hc ha] at h₁
  rw [hM,natDegree_mul hc hb'] at h₂
  rw [hR,natDegree_mul hc' ha] at h₃
  rw [hS,natDegree_mul hc' hb'] at h₄
  let x := max (A.natDegree-d) (B.natDegree+d)
  have hx : x = max (A.natDegree-d) (B.natDegree+d) := rfl
  refine ⟨x,by omega,by omega,⟨⟨A,B,ha,hb',cop,by omega,by omega,by omega,?_⟩⟩⟩
  apply order_cancel_degree hc' (by omega : C'.natDegree+(b+x) ≤ 2*b)
  rw [show C'*(V*A+W*B) = V*R+W*S by rw [hR,hS]; ring]
  exact h₅

namespace Primitive

variable {x : ℕ} (p : Primitive V W d x n)

theorem kernel (hv : ¬Polynomial.X ∣ V) (hprec : 2*x+k ≤ n) (hk : 0 < k) :
    (L.natDegree < x+d+k ∧ M.natDegree+d < x+k ∧
      Polynomial.X^(2*x+k) ∣ V*L+W*M) ↔
    ∃ C : Polynomial E, C.natDegree < k ∧ L=C*p.A ∧ M=C*p.B := by
  have hd := p.capB
  have ha := p.capA
  have hc := (pow_dvd_pow Polynomial.X hprec).trans p.contact
  constructor
  · rintro ⟨hl,hm,hf⟩
    have ray : p.A*M = p.B*L := same_ray hv hc hf (by omega) (by omega)
    obtain ⟨C,hL,hM⟩ := coprime_ray p.gcd p.nonzeroA ray
    refine ⟨C,?_,hL,hM⟩
    by_cases hC : C = 0
    · simpa [hC] using hk
    rw [hL,natDegree_mul hC p.nonzeroA] at hl
    rw [hM,natDegree_mul hC p.nonzeroB] at hm
    have := p.full
    omega
  · rintro ⟨C,hC,rfl,rfl⟩
    refine ⟨natDegree_mul_le.trans_lt (by omega),?_,?_⟩
    · have h' : (C*p.B).natDegree ≤ C.natDegree+p.B.natDegree := natDegree_mul_le
      omega
    · rw [show V*(C*p.A)+W*(C*p.B) = C*(V*p.A+W*p.B) by ring]
      exact dvd_mul_of_dvd_right hc _

end Primitive

end Aster71
end
end

/- AsterTable71 -/
section
/-! Coefficient matrices of Taylor approximants, with an exact description
of the rectangular kernel by shifted copies of one polynomial pair. -/

set_option maxHeartbeats 1000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace Aster71

open Polynomial Matrix Finset
open scoped Classical

abbrev Col (a b : ℕ) := Fin a ⊕ Fin b

def index {a b : ℕ} : Col a b → ℕ := Sum.elim Fin.val Fin.val

variable {R : Type} [CommRing R] {a b m k d n x : ℕ}

def shiftRow (V W : Polynomial R) (i : ℕ) : Col a b → R :=
  Sum.elim (fun j => (V * Polynomial.X^(j:ℕ)).coeff i)
    (fun j => (W * Polynomial.X^(j:ℕ)).coeff i)

def tableau (V W : Polynomial R) (a b m : ℕ) : Matrix (Fin m) (Col a b) R :=
  Matrix.of fun i => shiftRow V W i

def square (V W : Polynomial R) (a b : ℕ) : Matrix (Col a b) (Col a b) R :=
  Matrix.of fun i => shiftRow V W (finSumFinEquiv i)

def leftPoly (v : Col a b → R) := Polynomial.ofFn a (v ∘ Sum.inl)
def rightPoly (v : Col a b → R) := Polynomial.ofFn b (v ∘ Sum.inr)

theorem row_sum (V : Polynomial R) (i : ℕ) (v : Fin a → R) :
    ∑ j : Fin a, (V * Polynomial.X^(j:ℕ)).coeff i * v j =
      (V * Polynomial.ofFn a v).coeff i := by
  rw [ofFn_eq_sum_monomial, mul_sum, finsetSum_coeff]
  apply sum_congr rfl
  intro j _
  rw [← C_mul_X_pow_eq_monomial, mul_comm (C _), ← mul_assoc, coeff_mul_C]

theorem dot_row (V W : Polynomial R) (i : ℕ) (v : Col a b → R) :
    shiftRow V W i ⬝ᵥ v = (V*leftPoly v + W*rightPoly v).coeff i := by
  rw [dotProduct, Fintype.sum_sum_type, coeff_add]
  exact congrArg₂ (· + ·) (row_sum V i (v ∘ Sum.inl)) (row_sum W i (v ∘ Sum.inr))

theorem zero_pair {v : Col a b → R} (hl : leftPoly v = 0) (hr : rightPoly v = 0) :
    v = 0 := by
  have h₁ : v ∘ Sum.inl = 0 := injective_ofFn a (hl.trans (ofFn_zero a).symm)
  have h₂ : v ∘ Sum.inr = 0 := injective_ofFn b (hr.trans (ofFn_zero b).symm)
  funext j
  cases j with
  | inl j => exact congrFun h₁ j
  | inr j => exact congrFun h₂ j

theorem tableau_kernel (V W : Polynomial R) (v : Col a b → R) :
    tableau V W a b m *ᵥ v = 0 ↔
      Polynomial.X^m ∣ V*leftPoly v + W*rightPoly v := by
  rw [X_pow_dvd_iff]
  constructor
  · intro h j hj
    rw [← dot_row]
    exact congrFun h (⟨j,hj⟩ : Fin m)
  intro h
  funext i
  exact (dot_row _ _ i _).trans (h i i.isLt)

theorem square_kernel (V W : Polynomial R) (v : Col a b → R) :
    square V W a b *ᵥ v = 0 ↔
      Polynomial.X^(a+b) ∣ V*leftPoly v + W*rightPoly v := by
  rw [X_pow_dvd_iff]
  constructor
  · intro h j hj
    obtain ⟨i,hi⟩ := (finSumFinEquiv (m := a) (n := b)).surjective ⟨j,hj⟩
    have hh : shiftRow V W (finSumFinEquiv i) ⬝ᵥ v = 0 := congrFun h i
    rw [dot_row,hi] at hh
    exact hh
  intro h
  funext i
  exact (dot_row _ _ (finSumFinEquiv i) _).trans (h _ (finSumFinEquiv i).isLt)

theorem shifted_product (V : Polynomial R) (v : Fin k → R) :
    (Matrix.of (fun i : Fin a => fun j : Fin k =>
      (V * Polynomial.X^(j:ℕ)).coeff i)) *ᵥ v = toFn a (V*Polynomial.ofFn k v) := by
  funext i
  exact row_sum V i v

def shifts (A B : Polynomial R) (a b k : ℕ) : Matrix (Col a b) (Fin k) R :=
  Matrix.of (Sum.elim
    (fun i j => (A*Polynomial.X^(j:ℕ)).coeff i)
    (fun i j => (B*Polynomial.X^(j:ℕ)).coeff i))

theorem read_left (A B : Polynomial R) (v : Fin k → R) (h : A.natDegree+k ≤ a) :
    leftPoly (shifts A B a b k *ᵥ v) = A*Polynomial.ofFn k v := by
  by_cases hk : k = 0
  · subst k
    have hh : v = 0 := Subsingleton.elim _ _
    simp [hh,leftPoly]
  unfold leftPoly
  change Polynomial.ofFn a ((Matrix.of fun i : Fin a => fun j : Fin k =>
    (A * Polynomial.X^(j:ℕ)).coeff i) *ᵥ v) = _
  rw [shifted_product]
  apply ofFn_comp_toFn_eq_id_of_natDegree_lt
  exact natDegree_mul_le.trans_lt (lt_of_lt_of_le
    (Nat.add_lt_add_left (ofFn_natDegree_lt (by omega) v) _) h)

theorem read_right (A B : Polynomial R) (v : Fin k → R) (h : B.natDegree+k ≤ b) :
    rightPoly (shifts A B a b k *ᵥ v) = B*Polynomial.ofFn k v := by
  by_cases hk : k = 0
  · subst k
    have hh : v = 0 := Subsingleton.elim _ _
    simp [hh,rightPoly]
  unfold rightPoly
  change Polynomial.ofFn b ((Matrix.of fun i : Fin b => fun j : Fin k =>
    (B * Polynomial.X^(j:ℕ)).coeff i) *ᵥ v) = _
  rw [shifted_product]
  apply ofFn_comp_toFn_eq_id_of_natDegree_lt
  exact natDegree_mul_le.trans_lt (lt_of_lt_of_le
    (Nat.add_lt_add_left (ofFn_natDegree_lt (by omega) v) _) h)

section
variable {E : Type} [Field E] {V W : Polynomial E} {y : ℕ}

theorem approx_of_singular (hy : d < y) (hs : (square V W (y+d) (y-d)).det = 0) :
    ∃ L M, Approx V W d y L M := by
  obtain ⟨v,hv,h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hs
  rw [square_kernel, show y+d+(y-d)=2*y by omega] at h
  refine ⟨leftPoly v,rightPoly v,?_,ofFn_natDegree_lt (by omega) _,?_,h⟩
  · by_contra! hn
    exact hv (zero_pair hn.1 hn.2)
  · have he : (rightPoly v).natDegree < y-d := ofFn_natDegree_lt (by omega) _
    omega

theorem jet_of_square_run {l u : ℕ} (hd : d < l) (h : l ≤ u)
    (hv : ¬Polynomial.X ∣ V) (hw : ¬Polynomial.X ∣ W)
    (hs : ∀ y, l ≤ y → y ≤ u → (square V W (y+d) (y-d)).det = 0) :
    ∃ x, d ≤ x ∧ x < l ∧ Nonempty (Primitive V W d x (u+x)) :=
  consecutive hv hw h (fun y hl hu =>
    approx_of_singular (hd.trans_le hl) (hs y hl hu))

end
end Aster71
end
end

/- AsterStack71 -/
section
/-! A rectangular system with prescribed kernel has a common nonzero multiplier
on all determinants obtained by adjoining exactly as many rows as its nullity. -/

set_option maxHeartbeats 700000
set_option maxRecDepth 13000

noncomputable section
namespace Aster71

open Matrix Module
open scoped Classical

variable {I J U E R : Type} [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [CommRing R] [Field E]

def stackDet (e : (I ⊕ J) ≃ U) (M : Matrix I U R) (N : Matrix J U R) : R :=
  ((fromRows M N).submatrix id e).det

theorem stack_factor (e : (I ⊕ J) ≃ U)
    (M : Matrix I U E) (A : Matrix U J E)
    (H : ∀ v, M *ᵥ v = 0 ↔ ∃ w, A *ᵥ w = v)
    (Hin : ∀ v, A *ᵥ v = 0 → v = 0) :
    ∃ c : E, c ≠ 0 ∧ ∀ N : Matrix J U E, stackDet e M N = c * (N*A).det := by
  have ker : LinearMap.ker M.mulVecLin = LinearMap.range A.mulVecLin := by
    ext v
    exact H v
  have surj : Function.Surjective M.mulVec := by
    change Function.Surjective M.mulVecLin
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    have hd := M.mulVecLin.finrank_range_add_finrank_ker
    have hp := A.mulVecLin.finrank_range_le
    have ht := Submodule.finrank_le (LinearMap.range M.mulVecLin)
    rw [ker,Module.finrank_pi] at hd
    rw [Module.finrank_pi] at hp ht ⊢
    have he := Fintype.card_congr e
    rw [Fintype.card_sum] at he
    omega
  obtain ⟨B,hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp surj
  have hA : M * A = 0 := by
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [zero_mulVec,←mulVec_mulVec]
    exact (H _).mpr ⟨_,rfl⟩
  let T := (fromCols B A).submatrix e id
  have hT : T.det ≠ 0 := by
    intro hd
    obtain ⟨v,hv,h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
    have hx : fromCols B A *ᵥ v = 0 := by
      funext i
      obtain ⟨j,rfl⟩ := e.surjective i
      exact congrFun h j
    rw [fromCols_mulVec] at hx
    have h1 := congrArg (fun z => M *ᵥ z) hx
    change M *ᵥ (_ + _) = M *ᵥ 0 at h1
    rw [mulVec_add, mulVec_mulVec, mulVec_mulVec, hA, hB, one_mulVec,
      zero_mulVec, add_zero, mulVec_zero] at h1
    rw [h1,mulVec_zero,zero_add] at hx
    have h2 := Hin _ hx
    apply hv
    funext i
    cases i with
    | inl i => exact congrFun h1 i
    | inr j => exact congrFun h2 j
  refine ⟨T.det⁻¹,inv_ne_zero hT,fun N => ?_⟩
  apply mul_left_cancel₀ hT
  rw [← mul_assoc, mul_inv_cancel₀ hT, one_mul]
  rw [mul_comm,stackDet,← Matrix.det_mul]
  unfold T
  rw [submatrix_mul_equiv,submatrix_id_id,fromRows_mul_fromCols,hB,hA,
    det_fromBlocks_zero₁₂,det_one,one_mul]

end Aster71
end
end

end
