import ProximityPrize.SubmissionLower.Promote86

/-! Promotion costs, indexed by surplus t, slack g and second-jet
exponent f. The f ≤ g constraint makes the per-slice charge cubic. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
namespace Koala6986.Promote
open K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_3 K1_13_4_2_3_1
open Koala6984 Koala6984.Shift Finset
noncomputable section

abbrev Bin (v e:ℕ) := Σ t:Fin v, Σ g:Fin (v-t.val),
  Fin (g.val+e+1) × Fin (v-t.val - g.val)

def fee (a:Shape) (T q z:ℕ) :=
  let e:=a.j-q
  let v:=delta a.j T q-e
  (v*(v+1)*(v+2)*(v+3)+4*e*v*(v+1)*(v+2))/24

private theorem pieces (d:ℕ) :
    6*(∑ g ∈ range d, (g+1)*(d-g)) = d*(d+1)*(d+2) := by
  have two (n:ℕ) : 2*(∑ g ∈ range n, (g+1)) = n*(n+1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ]
      nlinarith
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ]
    have h : (∑ g ∈ range d, (g+1)*(d+1-g)) =
        ∑ g ∈ range d, ((g+1)*(d-g)+(g+1)) :=
      sum_congr rfl fun g hg => by
        have := mem_range.mp hg
        rw [show d+1-g=d-g+1 by omega,mul_add,mul_one]
    rw [h,sum_add_distrib, show d+1-d=1 by omega]
    nlinarith [two d]

private theorem cap (v e:ℕ) : Fintype.card (Bin v e) ≤
    (v*(v+1)*(v+2)*(v+3)+4*e*v*(v+1)*(v+2))/24 := by
  have hcard : Fintype.card (Bin v e) =
      ∑ t ∈ range v, ∑ g ∈ range (v-t), (g+e+1)*(v-t-g) := by
    simp only [Bin,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin]
    rw [←Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun t _ => Fin.sum_univ_eq_sum_range (fun g => (g+e+1)*(v-t.val-g)) _
  have sum2 (d:ℕ) : 2*(∑ g ∈ range d, (d-g))=d*(d+1):=by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [sum_range_succ']
      simp only [Nat.add_sub_add_right,Nat.sub_zero]
      nlinarith
  have av (d:ℕ):6*(∑ g ∈ range d, (g+e+1)*(d-g))=
      d*(d+1)*(d+2)+3*e*d*(d+1):=by
    simp_rw [show ∀ g:ℕ,(g+e+1)*(d-g)=(g+1)*(d-g)+e*(d-g) from fun g=>by ring]
    rw [sum_add_distrib,←mul_sum,mul_add,pieces]
    rw [show 6*(e*(∑ g ∈ range d,(d-g)))=3*e*(2*(∑ g ∈ range d,(d-g))) by ring,sum2]
    ring
  rw [hcard,Nat.le_div_iff_mul_le (by decide)]
  clear hcard
  induction v with
  | zero => simp
  | succ v ih =>
    rw [sum_range_succ']
    simp only [Nat.add_sub_add_right,Nat.sub_zero] at ih ⊢
    rw [add_mul]
    nlinarith only [ih,av (v+1)]

variable {a:Shape} {T q z:ℕ}

private theorem lower (y:More a T q z) :
    0 ≤ q ∧ z=0 ∧ weight (exponent a q y.1.2)+count a T q ≤ y.1.1.val ∧
    surplus T y.1 < delta a.j T q ∧
    y.2.val < delta a.j T q - surplus T y.1 - (a.j-(y.1.2.1.val+y.1.2.2.val)) := by
  have h:=y.2.isLt
  unfold Req at h
  split at h
  · rename_i h'
    refine ⟨Nat.zero_le _,h'.1,h'.2,?_,h⟩
    omega
  · omega

private theorem bounds (y:More a T q z) : 2*y.1.2.1.val+y.1.2.2.val ≤ a.j := by
  have hf:= y.1.2.1.isLt
  have hj:= y.1.2.2.isLt
  simp only [Nat.lt_succ_iff,le_min_iff] at hf hj
  omega

private theorem min_cap (y:More a T q z) :
    a.j-q ≤ a.j-(y.1.2.1.val+y.1.2.2.val):=by
  have hf:= y.1.2.1.isLt
  have hj:= y.1.2.2.isLt
  simp only [Nat.lt_succ_iff,le_min_iff] at hf hj
  omega

private def send (y:More a T q z) : Bin (delta a.j T q-(a.j-q)) (a.j-q) :=
  ⟨⟨surplus T y.1,by
      have:=min_cap y
      have:= (lower y).2.2.2.2
      omega⟩,
    ⟨a.j-(y.1.2.1.val+y.1.2.2.val)-(a.j-q),by
      simp only
      have := (lower y).2.2.2.2
      omega⟩,⟨y.1.2.1.val,by simp only;have:=bounds y;omega⟩,
    ⟨y.2.val,by simp only;have:= (lower y).2.2.2.2;omega⟩⟩

private theorem efin {i j:ℕ} (e:i=j) {x:Fin i} {y:Fin j} (h:x.val=y.val) : HEq x y := by
  subst j
  exact heq_of_eq (Fin.ext h)

private theorem one : Function.Injective (send (a:=a) (T:=T) (q:=q) (z:=z)) := by
  intro x y he
  have h₁ : surplus T x.1 = surplus T y.1 := congrArg (fun w => w.1.val) he
  have h₂ : a.j-(x.1.2.1.val+x.1.2.2.val)-(a.j-q) = a.j-(y.1.2.1.val+y.1.2.2.val)-(a.j-q) :=
    congrArg (fun w => w.2.1.val) he
  have h₃ : x.1.2.1.val = y.1.2.1.val := congrArg (fun w => w.2.2.1.val) he
  have h₄ : x.2.val = y.2.val := congrArg (fun w => w.2.2.2.val) he
  have hmx:=min_cap x
  have hmy:=min_cap y
  have hx:=bounds x
  have hy:=bounds y
  have hj : x.1.2.2.val = y.1.2.2.val := by omega
  have hf : x.1.2 = y.1.2 := by
    apply Sigma.ext (Fin.ext h₃)
    exact efin (by rw [h₃]) hj
  have hi : x.1.1.val = y.1.1.val := by
    have hp := (lower x).2.2.1
    have hq := (lower y).2.2.1
    unfold surplus at h₁
    rw [hf] at h₁ hp
    omega
  have hxy : x.1 = y.1 := Prod.ext (Fin.ext hi) hf
  apply Sigma.ext hxy
  exact efin (by rw [hxy]) h₄

theorem charge (a:Shape) (T q z:ℕ) :
    Fintype.card (More a T q z) ≤ fee a T q z := by
  exact (Fintype.card_le_of_injective send one).trans (cap _ _)

end
end Koala6986.Promote
