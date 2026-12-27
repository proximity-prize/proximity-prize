import ProximityPrize.SubmissionLower.LegacyPart214
set_option Elab.async false
set_option linter.all false

set_option linter.unusedSectionVars false
section
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Koala73.Inlet7101
open MvPolynomial Finset Matrix Geometry Window
open scoped Classical
variable {K σ ι : Type*} [Field K] {e d k n m : ℕ} {T : Finset ι} {v c : ι → K}
variable {a : σ → K} {p : ι → MvPolynomial σ K}
variable {B : MvPolynomial σ K} {G : ℕ → MvPolynomial σ K} {w : σ → ℕ}
def twist (k : ℕ) (v : ι → K) (p : ι → MvPolynomial σ K) := fun x => C (v x ^ k) * p x
theorem shifted (i j : Fin e) :
    raw e T v (twist k v p) i j =
    raw (e+k) T v p ⟨i.val,by omega⟩ ⟨j.val+k,by omega⟩ := by
  simp only [raw,of_apply,twist,pow_add,map_mul,mul_assoc]
def lo (e k i : ℕ) := row (e-k) (i-k)
def hi (e k j : ℕ) := col (e-k) j
def mat (d e k : ℕ) (T : Finset ι) (v c : ι → K) (B : MvPolynomial σ K)
    (G : ℕ → MvPolynomial σ K) :=
  Matrix.of fun i j : Fin e => entry d T v c B G i.val (j.val+k) (lo e k i.val + hi e k j.val)
theorem span (hk : k ≤ e) :
    (∑ i : Fin e, lo e k i.val) + ∑ j : Fin e, hi e k j.val = spanCost (e-k) := by
  unfold spanCost
  rw [Fin.sum_univ_eq_sum_range (lo e k), Fin.sum_univ_eq_sum_range (hi e k),
    Fin.sum_univ_eq_sum_range (row (e-k)),Fin.sum_univ_eq_sum_range (col (e-k))]
  congr 1
  · conv_lhs => arg 1; rw [show e=k+(e-k) by omega]
    rw [sum_range_add,sum_eq_zero (fun i hi => by have := mem_range.mp hi;unfold lo Window.row;omega),zero_add]
    exact sum_congr rfl fun i _ => by simp [lo]
  conv_lhs => arg 1; rw [show e=e-k+k by omega]
  rw [sum_range_add,sum_eq_zero (s:=range k) (fun j _ => by unfold hi Window.col;omega),add_zero]
  rfl
theorem scale (hv : Function.Injective v) (hn : ∀ x ∈ T, v x ≠ 0)
    (hk : k ≤ e) (ht : e+k+d ≤ T.card) :
    (B^d)^e * (mat d e k T v c B G).det =
      B^(spanCost (e-k)) * (raw e T v (twist k v (tests d v c B G))).det := by
  let L := raw e T v (twist k v (tests d v c B G))
  let M := Matrix.of fun i j : Fin e => B^(lo e k i.val) * L i j
  have hy : (B^d) • mat d e k T v c B G =
      Matrix.of fun i j : Fin e => B^(hi e k j.val) * M i j := by
    ext i j
    simp only [mat,M,L,Matrix.smul_apply,smul_eq_mul,of_apply,shifted]
    rw [entry_scale (e:=e+k) hv hn ht ⟨i.val,by omega⟩ ⟨j.val+k,by omega⟩ _
      (by dsimp [lo,hi,Window.row,Window.col];omega),pow_add]
    ring
  apply_fun Matrix.det at hy
  rw [←span hk,pow_add]
  simp only [M,L,prod_pow_eq_pow_sum,Matrix.det_smul,Fintype.card_fin,
    Matrix.det_mul_row, Matrix.det_mul_column, ←mul_assoc] at hy
  rw [mul_comm (B ^ ∑ i : Fin e, lo e k i.val)]
  exact hy
theorem local_order (hv : Function.Injective v) (hn : ∀ x ∈ T, v x ≠ 0)
    (hk : k ≤ e) (ht : e+k+d ≤ T.card) (hb : eval a B ≠ 0)
    (he : (T.filter (fun x => eval a (tests d v c B G x) ≠ 0)).card + m ≤ e) :
    (mat d e k T v c B G).det ∈ thick a m := by
  have hh : eval a ((B^d)^e) ≠ 0 := by
    rw [map_pow,map_pow]
    exact pow_ne_zero _ (pow_ne_zero _ hb)
  apply Window.cancel hh
  rw [scale hv hn hk ht]
  apply Ideal.mul_mem_left
  apply raw_order
  refine le_trans (Nat.add_le_add_right (card_le_card ?_) _) he
  intro x hx
  obtain ⟨h,hx⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨h,fun hz => hx (by rw [twist,map_mul,hz,mul_zero])⟩
end Koala73.Inlet7101
end
end

/- InletPrice71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Koala73.Inlet7101
open MvPolynomial Finset Matrix Geometry Window
open scoped Classical
variable {K σ ι : Type*} [Field K] {e d k n m : ℕ} {T : Finset ι} {v c : ι → K}
variable {a : σ → K} {p : ι → MvPolynomial σ K}
variable {B : MvPolynomial σ K} {G : ℕ → MvPolynomial σ K} {w : σ → ℕ}
theorem price (hk : k ≤ e) (hB : WeightCap w n B)
    (hG : ∀ l ≤ d, WeightCap w (m+l*n) (G l)) :
    WeightCap w (e*m+spanCost (e-k)*n) (mat d e k T v c B G).det := by
  rw [det_apply']
  refine WeightCap.sum fun π _ ↦ ?_
  rw [← map_intCast (MvPolynomial.C (σ := σ) (R := K))]
  refine WeightCap.scal ?_ _
  let r : Fin e → ℕ := fun j ↦ lo e k (π j).val
  let u : Fin e → ℕ := fun j ↦ hi e k j.val
  have he : ∑ j : Fin e, (m+(r j+u j)*n) = e*m + spanCost (e-k) * n := by
    rw [←span hk];unfold r u
    rw [sum_add_distrib,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,← sum_mul,
      sum_add_distrib,Equiv.sum_comp π (fun j : Fin e ↦ lo e k j.val)]
  rw [←he]
  exact WeightCap.prod fun i _ ↦ entry_cost hB hG _ _ _
end Koala73.Inlet7101
end
end
