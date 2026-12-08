import ProximityPrize.SubmissionBinaryLower.GateOrdinarySmallBudget6407
import ProximityPrize.SubmissionBinaryLower.GateOrdinaryLabels6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407SmallGateOrdinary

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6402HardFactor
open B6407Table4Common B6407NativeLabelAssembly
open B6407GradedTailSource B6407GradedTailInterpolation
open B6401FactorBound (G_val)
open B6407HybridP64 (A arklibBoundPowQ)
open B6407GateOrdinary (count sum_by_k same_counts forced_a3 fit_counts_sum determinant_sum DeterminantGate FourthGate)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 6000
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

private theorem fit_load {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az) (kcap : ∀ i,f.k i≤3)
    (gap : G_val f.WF f.k Az<20972) :
    spatial f.WF (count f.k 3)<∑ i∈Az,primary (f.k i) := by
  have n3 := (same_counts d kcap).2.2.2
  have gp : G_val d.D.W_F d.D.k d.D.Az<20972 := by
    rw [d.weight,d.orders,d.fitSet]
    exact gap
  rw [gap_native] at gp
  push_cast at gp
  have a := d.D.a_sum_eq_card
  have l := d.D.hWF_lo
  have many := d.D.hAz_card
  have f3 := forced_a3 d kcap
  have load : spatial d.D.W_F d.D.n3<
      d.D.a0*primary 0+d.D.a1*primary 1+d.D.a2*primary 2+d.D.n3*primary 3 := by
    change 1482269≤d.D.Az.card at many
    norm_num [wY,primary,spatial] at l ⊢
    omega
  rw [fit_counts_sum d kcap primary]
  exact (congrArg₂ spatial d.weight n3) ▸ load

private theorem price (q : ℕ) (hq : q=1 ∨ q=2) :
    max ((seed q:ℕ):ℚ) (arklibBoundPowQ q J (seed q))≤((5200000000000000000*q:ℕ):ℚ) := by
  rcases hq with rfl|rfl <;> decide +kernel

/-- One ordinary interpolation ticket for the full native retained family. -/
theorem payment {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2) (f : Model u₀ u₁ q)
    (window : ResidualWindow f)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (native : ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z∈S,G_val f.WF f.k (Az z)<20972)
    (kcap : ∀ i,f.k i≤3)
    (partition : count f.k 0+count f.k 1+count f.k 2+count f.k 3=2097152)
    (positive : 0<margin q f.WF (count f.k 0) (count f.k 1) (count f.k 3)) :
    FamilyPayment u₀ u₁ q S P Az (available f-500000000*q) := by
  classical
  let W := spatial f.WF (count f.k 3)
  have fee : Fintype.card (OrdRows (fun i : I => primary (f.k i)) q (seed q))+
      (∅ : Finset I).card*(∑ l : Fin 0,(0-l.val))*(2*(seed q+1)+0*(J+1)) <
      Fintype.card (Columns wY q W (seed q) J) := by
    simp only [Finset.card_empty,zero_mul,add_zero,ord_row_count]
    have exact_s : (∑ i : I,∑ j∈Finset.range (primary (f.k i)),(primary (f.k i)-j)*(seed q-q*j+1)) =
        ∑ i : I,exactCost q (f.k i) :=
      Finset.sum_congr rfl (fun i _ => local_cost_exact q (f.k i) hq (kcap i))
    rw [exact_s,sum_by_k _ f.k kcap (exactCost q),show wY=1048575 from rfl]
    exact budget q f.WF (count f.k 0) (count f.k 1) (count f.k 2) (count f.k 3)
      hq window.lower partition positive
  have budget' : Fintype.card (OrdRows (fun i : I => primary (f.k i)) q (seed q))<
      Fintype.card (Columns wY q W (seed q) J) :=
    (Nat.le_add_right _ _).trans_lt fee
  apply ordinary_payment f S P Az native W (seed q) J (5200000000000000000*q)
    (available f-500000000*q) (fun i => primary (f.k i)) (span f.WF _ window.lower)
    (by unfold seed J; omega) budget' ?_ (price q hq) ?_
  · intro z hz
    obtain ⟨d⟩ := native z hz
    exact fit_load d kcap (gap z hz)
  · unfold available
    omega

/-- Native geometric region left by the short-degree ordinary ticket. -/
structure Geometry {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) : Prop where
  determinant : DeterminantGate f
  fourth : FourthGate f
  plane : (f.WF-5242874)+2*(count f.k 0+count f.k 1)<433774
  plane6408 : (f.WF-5242874)+2*(count f.k 0+count f.k 1)<433694
  height : (f.WF-5242874)+(count f.k 0+count f.k 1)<524288
  ramification : 5*(f.WF-5242874)+6*(count f.k 0+count f.k 1)<2*1048576

private theorem determinant_number (wf n₀ n₁ n₂ n₃ : ℕ)
    (lo : 5242874≤wf) (p : n₀+n₁+n₂+n₃=2097152)
    (det : 3*wf+1+4*(n₀+n₁)<4*2097152+8*1048575+6*n₃) :
    3*wf-8*1048575+1<2*(n₂*2+n₃*5) := by
  omega

private theorem fourth_number (wf n₀ n₁ n₂ n₃ : ℕ)
    (p : n₀+n₁+n₂+n₃=2097152)
    (fourth : 7*wf+2097152+8+8*(n₀+n₁)<8*2097152+23*1048575) :
    7*wf+2097152+8<8*(n₂+n₃)+23*1048575 := by
  omega

/-- The sharper low-order gate used in the native determinant comparison. -/
def DerivativeGate {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) : Prop :=
  3*(f.WF-5242874)+4*(count f.k 0+count f.k 1)<1048576

theorem strong_gates_or_payment {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2) (f : Model u₀ u₁ q)
    (window : ResidualWindow f)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (native : ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z∈S,G_val f.WF f.k (Az z)<20972)
    (z : K) (d : NativeAt f z (P z) (Az z)) (low : LowRepresentative d) :
    FamilyPayment u₀ u₁ q S P Az (available f-500000000*q) ∨ (Geometry f ∧ DerivativeGate f) := by
  have cap (i : I) : f.k i≤3 := d.orders ▸ low.orderCap i
  obtain ⟨a,b,c,e⟩ := same_counts d cap
  have partition : count f.k 0+count f.k 1+count f.k 2+count f.k 3=2097152 := by
    rw [←a,←b,←c,←e]
    exact d.D.n_sum_eq_N
  by_cases p : 0<margin q f.WF (count f.k 0) (count f.k 1) (count f.k 3)
  · exact Or.inl (payment hq f window S P Az native gap cap partition p)
  have hi : f.WF≤5518542+2*count f.k 3 := d.weight ▸ (e ▸ low.weightHi)
  have n3 : count f.k 3≤10999 := e ▸ low.n3Cap
  obtain ⟨det,fourth,plane,height,ramification⟩ := geometry_of_nonpositive q f.WF _ _ _ hq
    window.lower hi n3 (le_of_not_gt p)
  have plane6408 := plane6408_of_nonpositive q f.WF _ _ _ hq window.lower hi n3 (le_of_not_gt p)
  right
  refine ⟨⟨?_,?_,plane,plane6408,height,ramification⟩,
    derivative_gate_of_nonpositive q f.WF _ _ _ hq window.lower hi n3 (le_of_not_gt p)⟩
  · unfold DeterminantGate
    rw [determinant_sum f.k cap]
    change 3*f.WF-8*1048575+1<2*(count f.k 2*2+count f.k 3*5)
    exact determinant_number f.WF _ _ _ _ window.lower partition det
  · unfold FourthGate
    change 7*f.WF+2097152+8<8*(count f.k 2+count f.k 3)+23*1048575
    exact fourth_number f.WF _ _ _ _ partition fourth


end ProximityPrize.SubmissionBinaryLower.B6407SmallGateOrdinary
