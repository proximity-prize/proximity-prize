import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.Tactic
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
noncomputable section
namespace Aster71.Plane.FreezeTwo
open Polynomial Finset
open scoped Classical
variable {k : Type} [Field k]
abbrev Col := Fin 172 × Fin 3 × Fin 2 × Fin 2

def mon (g : k[X]) (s t : k) (i : Col) : k[X] :=
  g ^ i.1.val * g.derivative ^ i.2.1.val *
    C s ^ i.2.2.1.val * C t ^ i.2.2.2.val

private def gain (i : Col) : ℕ := min i.1.val (2-i.2.1.val)
private def weight (i : Col) : ℕ := i.1.val + gain i

theorem col_count : Fintype.card Col = 2064 := by
  simp [Col,Fintype.card_prod]

theorem tariff : (∑ i : Col, (117-weight i)) = 81452 := by decide

theorem sum_weight : (∑ i : Col, (i.1.val+i.2.1.val)) = 178536 := by
  change ∑ i : Fin 172 × Fin 3 × Fin 2 × Fin 2, (i.1.val+i.2.1.val) = _
  rw [sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  simp only [← mul_sum, Fin.sum_univ_eq_sum_range (fun i => i), sum_range_id]
  norm_num

def block (g : Col → k[X]) (s t : Col → k) : Matrix Col Col k[X] :=
  Matrix.of fun i j => mon (g i) (s i) (t i) j

theorem block_bound (g : Col → k[X]) (s t : Col → k)
    (hg : ∀ i,(g i).natDegree ≤ 132162) :
    (block g s t).det.natDegree ≤ 23595674832 := by
  have h (i j : Col) : ((block g s t) i j).natDegree ≤ (j.1.val + j.2.1.val)*132162 := by
    change (mon (g i) (s i) (t i) j).natDegree ≤ _
    unfold mon
    have hd := (natDegree_derivative_le (g i)).trans ((Nat.sub_le ..).trans (hg i))
    refine (natDegree_mul_le ..).trans ?_
    refine (add_le_add (natDegree_mul_le ..) natDegree_pow_le).trans ?_
    rw [natDegree_C,mul_zero,add_zero]
    refine (add_le_add (natDegree_mul_le ..) natDegree_pow_le).trans ?_
    rw [natDegree_C,mul_zero,add_zero,add_mul]
    exact add_le_add (natDegree_pow_le.trans (Nat.mul_le_mul_left _ (hg i)))
      (natDegree_pow_le.trans (Nat.mul_le_mul_left _ hd))
  rw [Matrix.det_apply]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  have hh := (Polynomial.natDegree_prod_le univ (fun i => block g s t (σ i) i)).trans
    (sum_le_sum fun i _ => h (σ i) i)
  rw [← sum_mul,sum_weight] at hh
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs|hs <;>
    simpa [hs,Units.smul_def] using hh

private def translated (g : Col → k[X]) (s t : Col → k) (r : k) : Matrix Col Col k[X] :=
  Matrix.of fun i j => (g i-C r)^j.1.val * (g i).derivative^j.2.1.val *
    C (s i)^j.2.2.1.val*C (t i)^j.2.2.2.val

private theorem shift (g : Col → k[X]) (s t : Col → k) (r : k) :
    (translated g s t r).det ∣ (block g s t).det := by
  let v (j : Col) (m : ℕ) : Col := (⟨m % 172, Nat.mod_lt _ (by decide)⟩, j.2)
  let B : Matrix Col Col k[X] := Matrix.of fun l j =>
    ∑ m ∈ range (j.1.val+1), if l=v j m then C r ^ (j.1.val-m) * (↑(j.1.val.choose m) : k[X]) else 0
  have he : block g s t = translated g s t r * B := by
    ext i j : 1
    rw [Matrix.mul_apply]
    change mon (g i) (s i) (t i) j = _
    simp only [B, Matrix.of_apply, mul_sum]
    rw [sum_comm]
    unfold mon
    rw [show g i ^ j.1.val = ((g i-C r) + C r) ^ j.1.val by rw [sub_add_cancel],add_pow]
    simp only [sum_mul]
    refine sum_congr rfl fun m hm => ?_
    rw [sum_eq_single (v j m)]
    · have h : m<172 := by have hj := j.1.isLt; have := mem_range.mp hm; omega
      simp only [translated,Matrix.of_apply,v,Nat.mod_eq_of_lt h,if_true]
      ring
    · intro b _ hb
      simp [hb]
    · simp
  rw [he, Matrix.det_mul]
  exact dvd_mul_right _ _

private def step (j : Col) (n : ℕ) : Col :=
  (⟨j.1.val - n, (Nat.sub_le ..).trans_lt j.1.isLt⟩,
    ⟨(j.2.1.val + n) % 3, Nat.mod_lt _ (by decide)⟩,j.2.2)

private theorem step_gain (j : Col) {n : ℕ} (hn : n ≤ gain j) :
    (step j n).2.1.val = j.2.1.val + n ∧
    gain (step j n) = gain j - n := by
  have hj := j.2.1.isLt
  have h₁ := hn.trans (min_le_left j.1.val (2-j.2.1.val))
  have h₂ := hn.trans (min_le_right j.1.val (2-j.2.1.val))
  have hs : j.2.1.val+n<3 := by omega
  simp only [step, Nat.mod_eq_of_lt hs]
  constructor
  · trivial
  unfold gain
  simp only [step, Nat.mod_eq_of_lt hs]
  omega

private def corrected (g : Col → k[X]) (s t : Col → k) (a r : k) :
    Matrix Col Col k[X] := Matrix.of fun i j =>
  (g i-C r)^(j.1.val-gain j) * (g i-C r-(X-C a)*(g i).derivative)^gain j *
    (g i).derivative^j.2.1.val * C (s i)^j.2.2.1.val * C (t i)^j.2.2.2.val

/-- The binomial expansion in the corrected coordinates recovers each old column. -/
private theorem corrected_dvd (g : Col → k[X]) (s t : Col → k) (a r : k) :
    (corrected g s t a r).det ∣ (translated g s t r).det := by
  let B : Matrix Col Col k[X] := Matrix.of fun i j =>
    ∑ n ∈ range (gain j+1), if i=step j n then
      (X-C a)^n * (↑((gain j).choose n) : k[X]) else 0
  have e : translated g s t r = corrected g s t a r * B := by
    ext i j : 1
    let Y := g i-C r
    let V := (g i).derivative
    let T : k[X] := X-C a
    let h := gain j
    have hj : h≤j.1.val := min_le_left ..
    have hv : j.1.val - h + h = j.1.val := Nat.sub_add_cancel hj
    change Y^j.1.val * V^j.2.1.val * C (s i)^j.2.2.1.val * C (t i)^j.2.2.2.val = _
    rw [Matrix.mul_apply]
    simp only [B, Matrix.of_apply, mul_sum]
    rw [sum_comm]
    have hy : T*V+(Y-T*V)=Y := add_sub_cancel _ _
    have hpow : Y^j.1.val = Y^(j.1.val-h)*(T*V+(Y-T*V))^h := by
      rw [hy,← pow_add,hv]
    rw [hpow,add_pow]
    simp only [mul_sum, sum_mul]
    refine sum_congr rfl fun n hn => ?_
    rw [sum_eq_single (step j n)]
    · have hnv : n ≤ h := Nat.le_of_lt_succ (mem_range.mp hn)
      obtain ⟨hs,hs'⟩ := step_gain j hnv
      have hcol : (step j n).1.val = j.1.val - n := rfl
      have ht : j.1.val - n - (gain j - n) = j.1.val - h := by omega
      simp only [corrected, Matrix.of_apply, hcol, hs, hs', ht, if_true]
      change Y^(j.1.val-h) * ((T*V)^n * (Y-T*V)^(h-n) * _) * V^j.2.1.val *
        C (s i)^j.2.2.1.val * C (t i)^j.2.2.2.val =
        Y^(j.1.val-h) * (Y-T*V)^(h-n) * V^(j.2.1.val+n) *
        C (s i)^j.2.2.1.val * C (t i)^j.2.2.2.val * (T^n * _)
      rw [mul_pow,pow_add V]
      ring
    · intro l _ hl
      simp [hl]
    · simp
  rw [e, Matrix.det_mul]
  exact dvd_mul_right _ _

private theorem correction_order (g : k[X]) (a r : k) (h : g.eval a=r) :
    (X-C a)^2 ∣ g-C r-(X-C a)*g.derivative := by
  have hy : X-C a ∣ g-C r := dvd_iff_isRoot.mpr (by simp [IsRoot,h])
  obtain ⟨Y,hY⟩ := hy
  have he := congrArg (fun p : k[X] => p.derivative.eval a) hY
  simp [derivative_mul, derivative_sub, h] at he
  obtain ⟨J,hJ⟩ := dvd_iff_isRoot.mpr
    (show IsRoot (Y-g.derivative) a by simp [IsRoot,← he])
  exact ⟨J,by rw [hY, ← mul_sub, hJ, ← mul_assoc, ← pow_two]⟩

theorem block_order (g : Col → k[X]) (s t : Col → k) (a r : k)
    (hn : (block g s t).det ≠ 0) :
    (∑ i : Col, if (g i).eval a = r then 117 else 0) ≤
      rootMultiplicity a (block g s t).det + 81452 := by
  rw [← Nat.sub_le_iff_le_add,le_rootMultiplicity_iff hn]
  refine dvd_trans ?_ ((corrected_dvd g s t a r).trans (shift g s t r))
  rw [Matrix.det_apply']
  apply dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  let cost (i : Col) : ℕ := if (g (σ i)).eval a = r then weight i else 0
  have he : (∑ i : Col, if (g i).eval a=r then 117 else 0) ≤
      ∑ i : Col, (cost i + (117-weight i)) := by
    rw [← Equiv.sum_comp σ (fun i => if (g i).eval a = r then 117 else 0)]
    exact sum_le_sum fun i _ => by dsimp only [cost]; split <;> omega
  rw [sum_add_distrib,tariff] at he
  refine dvd_trans (pow_dvd_pow (X-C a) (Nat.sub_le_iff_le_add.mpr he)) ?_
  rw [← prod_pow_eq_pow_sum]
  refine prod_dvd_prod_of_dvd _ _ fun i _ => ?_
  unfold cost
  split
  · next h =>
      have hdiv : X-C a ∣ g (σ i)-C r := dvd_iff_isRoot.mpr (by simp [IsRoot,h])
      have h₂ := correction_order (g (σ i)) a r h
      have hpow :
          (X-C a)^weight i ∣
            (g (σ i)-C r)^(i.1.val-gain i) *
              (g (σ i)-C r-(X-C a)*(g (σ i)).derivative)^gain i := by
        have hg : gain i ≤ i.1.val := min_le_left ..
        rw [show weight i = (i.1.val-gain i)+2*gain i by unfold weight; omega,
          pow_add, pow_mul]
        exact mul_dvd_mul (pow_dvd_pow_of_dvd hdiv _) (pow_dvd_pow_of_dvd h₂ _)
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpow _) _) _
  · simp

end Aster71.Plane.FreezeTwo
end
