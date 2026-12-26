import ProximityPrize.SubmissionLower.Arc023
set_option linter.all false

/-! Jets of the reversed polynomial at infinity. The involution on the four
coordinates is followed by multiplication of coordinate i by X^i. -/
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 1600000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.JetInfinity
open MvPolynomial Finset Module
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {d n : ℕ} {F G : Form k} {x y : Shape}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "Z" => (Polynomial.X : Polynomial k)

def flipVec {R : Type} [CommRing R] (a : R) (v : Coord → R) : Coord → R :=
  ![v 0, a*v 0-v 1,
    a*(a-1)*v 0-2*(a-1)*v 1+v 2,
    a*(a-1)*(a-2)*v 0-3*(a-1)*(a-2)*v 1+3*(a-2)*v 2-v 3]

def turn (d : ℕ) : Form k →ₐ[Polynomial k] Form k :=
  aeval (flipVec (d:Form k) xx)

def scale : Form k →ₐ[Polynomial k] Form k :=
  aeval fun i : Coord => cc (Z^i.val)*xx i

def twist (d : ℕ) : Form k →ₗ[k] Form k :=
  (scale.comp (turn d)).toLinearMap.restrictScalars k

theorem twisted (F : Form k) : twist d F = scale (turn d F) := rfl

theorem turn_X (i : Coord) : turn d (xx i) = flipVec (d:Form k) xx i := aeval_X _ _

theorem scale_X (i : Coord) : scale (xx i) = cc (Z^i.val)*xx i := aeval_X _ _

theorem turn_turn (F : Form k) : turn d (turn d F) = F := by
  induction F using MvPolynomial.induction_on with
  | C p => simp [turn]
  | add F G hf hg => rw [map_add,map_add,hf,hg]
  | mul_X F i hf =>
    rw [map_mul,map_mul,hf]
    refine congrArg (fun v : Form k => F*v) ?_
    have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hc with rfl|rfl|rfl|rfl <;> simp only [turn_X,flipVec,Matrix.cons_val,map_mul,map_natCast,
      map_add,map_sub,map_one,map_ofNat] <;> ring

theorem scale_mono (x : Shape) (p : Polynomial k) :
    scale (monomial x p) = monomial x (p * Z^ord x) := by
  rw [mono_eq,mono_eq,ord_eq]
  simp only [scale,map_mul,map_pow,aeval_X,aeval_C,algebraMap_eq,
    Fin.val_zero,Fin.val_one,show (2:Coord).val=2 by rfl,show (3:Coord).val=3 by rfl]
  simp only [pow_add,pow_mul]
  ring

theorem scale_coeff (F : Form k) (x : Shape) :
    (scale F).coeff x = F.coeff x * Z^ord x := by
  conv_lhs => rw [F.as_sum]
  rw [map_sum,coeff_sum,sum_eq_single x]
  · rw [scale_mono,coeff_monomial,ite_eq_left rfl]
  · intro y _ hy
    rw [scale_mono,coeff_monomial]
    split <;> first | contradiction | rfl | exact (hy (by symm;assumption)).elim
  · intro hx
    simp [notMem_support_iff.mp hx]

theorem twist_injective (d : ℕ) : Function.Injective (twist (k:=k) d) := by
  intro F G h
  rw [twisted,twisted] at h
  have he : turn d F = turn d G := by
    ext x : 1
    have hi := congrArg (fun Q : Form k => Q.coeff x) h
    rw [scale_coeff,scale_coeff] at hi
    exact mul_right_cancel₀ (pow_ne_zero _ Polynomial.X_ne_zero) hi
  rw [←turn_turn (d:=d) F,←turn_turn (d:=d) G,he]

theorem disjoint_low (S : Finset Shape) (V : Submodule k (Form k)) (d : ℕ) :
    (seriesSpace k S ord) ⊓ V.map (twist d) = ⊥ := by
  apply eq_bot_iff.mpr
  rintro F ⟨hf,G,_,rfl⟩
  apply (Submodule.mem_bot _).mpr
  by_contra hn
  obtain ⟨x,hx⟩ := support_nonempty.mpr hn
  have hd := (series_mem.mp hf x hx).2
  have hz := MvPolynomial.mem_support_iff.mp hx
  rw [twisted,scale_coeff] at hd hz
  have he := Polynomial.natDegree_le_of_dvd (dvd_mul_left (Z^ord x) ((turn d G).coeff x)) hz
  rw [Polynomial.natDegree_X_pow] at he
  exact hd.not_ge he

def cut (a : k) (P : Polynomial k) :=
  Polynomial.C a * P - Z * Polynomial.derivative P

theorem cut_degree {P : Polynomial k} (hp : P.natDegree ≤ n) :
    (cut (n:k) P).natDegree ≤ n-1 := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  cases i with
  | zero => omega
  | succ i =>
    rw [cut, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_mul,Polynomial.coeff_derivative]
    rcases eq_or_lt_of_le (show n ≤ i+1 by omega) with he|he
    · rw [he,Nat.cast_add,Nat.cast_one]
      ring
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hp.trans_lt he)]
    ring

theorem turn_eval (P : Polynomial k) (i : Coord) :
    eval (state P) (twist d (xx i)) =
      (![P,cut (d:k) P,cut ((d:k)-1) (cut (d:k) P),
        cut ((d:k)-2) (cut ((d:k)-1) (cut (d:k) P))] : Coord → Polynomial k) i := by
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hc with rfl|rfl|rfl|rfl <;>
    simp only [twisted,turn_X,scale_X,flipVec,Matrix.cons_val,map_mul,map_add,
      map_sub,map_pow,map_ofNat,map_one,map_natCast,eval_X,eval_C] <;>
    simp [scale_X,cut,state,Polynomial.derivative_mul,Polynomial.derivative_sub,map_ofNat] <;> ring

theorem turn_eval_degree {P : Polynomial k} (hd : 3 ≤ d) (hp : P.natDegree ≤ d)
    (i : Coord) : (eval (state P) (twist d (xx i))).natDegree ≤ d-i.val := by
  rw [turn_eval]
  have h1 := cut_degree hp
  have h2 := cut_degree h1
  have h3 := cut_degree h2
  rw [Nat.sub_sub,show (1:ℕ)+1=2 by rfl,Nat.sub_sub,show (2:ℕ)+1=3 by rfl] at h3
  rw [Nat.sub_sub] at h2
  rw [Nat.cast_sub (show 1≤d by omega),Nat.cast_one] at h2 h3
  rw [Nat.cast_sub (show 2≤d by omega),Nat.cast_ofNat] at h3
  fin_cases i
  · exact hp
  · exact h1
  · exact h2
  · exact h3

end Aster71.Contact.JetInfinity
end
