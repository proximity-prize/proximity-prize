import ProximityPrize.SubmissionLower.AxisBill89

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Research6966.AxisWitness89
open Finset Polynomial Module
open K1_14 (Shape Equation L Jet FX Seeds)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (SeedField SeedClosure Surface Parent ProjectedProduct OnSeedFibre OrderAt fibreRow)
open PadeNativeQuotient (Native axis axis_le axis_mul)
open KoalaRect (axisDegree axisDegree_le_iff axisDegree_mul axisDegree_pow)
open scoped Classical
variable {q : Surface} {H F : Equation} {P Q : Jet}

private theorem decrement (m e K:ℕ) :
    2*e*(∑ k∈range K,(m-e*(k+1))) ≤ m^2 := by
  induction K generalizing m with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ']
    have eq (k:ℕ) : m-e*(k+1+1)=m-e-e*(k+1) := by
      rw [Nat.sub_sub];congr 1;ring
    simp only [eq,Nat.zero_add,mul_one]
    have h:=ih (m-e)
    by_cases ok:e≤m
    · nlinarith [Nat.sub_add_cancel ok, sq_nonneg e]
    · rw [Nat.sub_eq_zero_of_le (by omega : m ≤ e)] at h ⊢
      simpa using h.trans (show (0:ℕ)^2≤m^2 by simp)

private theorem billBound (d e K i:ℕ) :
    6*e*(∑ k∈range K, bill d e (k+1) i) ≤ term d e i := by
  let m:=60001+900*d-2*d*i
  let a:=if i=0 then 0 else (60001-d*i)*(901-i)
  let f (k:ℕ):=if i≤k then m-e*(k+1-i) else 0
  have sm:(∑ k∈range K,bill d e (k+1) i) ≤ (∑ k∈range K,f k)+a:=by
    calc
      _ ≤ ∑ k∈range K,(f k + if k=i-1 then a else 0) := by
        apply sum_le_sum
        intro k _
        unfold f m bill a
        split_ifs <;> first | omega | simp
      _ ≤ _ := by
        rw [sum_add_distrib,sum_ite_eq']
        split <;>omega
  have sf:(2*e)*(∑ k∈range K,f k) ≤ m^2 := by
    have grow:(∑ k∈range K,f k)≤(∑ k∈range (i+K),f k) :=
      sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _=>Nat.zero_le _
    refine (Nat.mul_le_mul_left _ grow).trans ?_
    have base:(∑ k∈range i,f k)=0:=by
      apply sum_eq_zero
      intro k hk
      exact if_neg (Nat.not_le_of_lt (mem_range.mp hk))
    have step(k:ℕ):f (i+k)=m-e*(k+1):=by
      unfold f
      rw [if_pos (by omega),show i+k+1-i=k+1 by omega]
    rw [sum_range_add,base,zero_add]
    simpa only [step] using (show 2*e*(∑ k∈range K, f (i+k))≤m^2 by
      simp only [step];exact decrement _ _ _)
  have pay:term d e i=3*m^2+6*e*a:=by unfold term a m;split_ifs <;>ring
  rw [pay]
  exact (Nat.mul_le_mul_left _ sm).trans (by nlinarith [sf])

theorem e0_cap (d:ℕ) : 2500 ≤ e0 d ∧ 2*d ≤ e0 d ∧ (e0 d=2500 ∨ e0 d=2*d) := by
  unfold e0
  by_cases h:2*d≤2500
  · rw [Nat.ble_eq_true_of_le h]; simp [h]
  · have ne:Nat.ble (2*d) 2500=false:=by simpa [Bool.eq_false_iff,Nat.ble_eq] using h
    rw [ne];simp;omega

theorem highBound (d K:ℕ) (lo:160≤d) (hi:d≤6000) :
    ∑ k∈range K,high d (e0 d) (k+1) ≤ 13665000000 := by
  have p := (e0_cap d).1
  apply Nat.le_of_mul_le_mul_left _ (show 0<6*e0 d by omega)
  simp only [high]
  rw [sum_comm,mul_sum]
  exact (sum_le_sum (fun i _=>billBound d (e0 d) K i)).trans (terms_bound d lo hi)

end Research6966.AxisWitness89
end

