import ProximityPrize.SubmissionBinaryLower.GateOrdinarySmallBudget6407
import ProximityPrize.SubmissionBinaryLower.NativeLabelPayments6407
namespace ProximityPrize.SubmissionBinaryLower.B6411HighFitPrice
open B6407NativeLabelAssembly P64LineOrder P64Caps.Weighted
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6407GradedTailSource B6407GradedTailInterpolation
open B6407HybridP64 (A BadOn6407 linePow eval_linePow)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 5000
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

abbrev threshold : ℕ := 1483000
private abbrev m : ℕ := 3610
private abbrev W : ℕ := 5353629999
private abbrev J : ℕ := 5105
private abbrev T (q : ℕ) : ℕ := 12258079*q

private theorem sum6_int (n : ℕ) (A B C D : ℤ) :
    6*(∑ j∈Finset.range n,(A-B*j)*(C-D*j))=
      6*n*A*C-3*n*(n-1)*(A*D+B*C)+n*(n-1)*(2*n-1)*B*D := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,mul_add,ih]
    push_cast
    ring

private theorem sum6 (n A B C D : ℕ) (hB : ∀ j<n,B*j≤A) (hD : ∀ j<n,D*j≤C) :
    6*((∑ j∈Finset.range n,(A-B*j)*(C-D*j):ℕ):ℤ)=
      6*n*A*C-3*n*(n-1)*(A*D+B*C)+n*(n-1)*(2*n-1)*B*D := by
  have eq : ((∑ j∈Finset.range n,(A-B*j)*(C-D*j):ℕ):ℤ)=
      ∑ j∈Finset.range n,((A:ℤ)-B*j)*((C:ℤ)-D*j) := by
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have jn := Finset.mem_range.mp hj
    rw [Nat.cast_mul,Nat.cast_sub (hB j jn),Nat.cast_sub (hD j jn),Nat.cast_mul,Nat.cast_mul]
  rw [eq,sum6_int]

private theorem budget (q : ℕ) (hq : q=1 ∨ q=2) :
    Fintype.card (OrdRows (fun _ : I => m) q (T q))<
      Fintype.card (Columns 1048575 q W (T q) J) := by
  rw [ord_row_count,column_count]
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,BinaryIRSProfile.card_index]
  have calc_q (r : ℕ) (hr : r=1 ∨ r=2) :
      2097152*(∑ j∈Finset.range m,(m-j)*(T r-r*j+1))<
      ∑ j∈Finset.range (J+1),(W-1048575*j+1)*(T r-r*j+1) := by
    have qe (j : ℕ) (h : j≤J) : r*j≤T r := by
      unfold T
      rw [mul_comm 12258079]
      apply Nat.mul_le_mul_left
      exact h.trans (by decide)
    have early (j : ℕ) (h : j<m) : r*j≤T r :=
      qe j (h.le.trans (by decide))
    have w (j : ℕ) (h : j<J+1) : 1048575*j≤W := by
      unfold J W at *
      omega
    have hc := sum6 (J+1) (W+1) 1048575 (T r+1) r
      (fun j hj => (w j hj).trans (Nat.le_succ _))
      (fun j hj => (qe j (by omega)).trans (Nat.le_succ _))
    have ho := sum6 m m 1 (T r+1) r
      (by intro j hj; simpa using hj.le)
      (fun j hj => (early j hj).trans (Nat.le_succ _))
    have cols (j : ℕ) (hj : j∈Finset.range (J+1)) :
        (W+1-1048575*j)*(T r+1-r*j)=(W-1048575*j+1)*(T r-r*j+1) := by
      have h := Finset.mem_range.mp hj
      have hh := w j h
      have qq := qe j (by omega)
      rw [show W+1-1048575*j=W-1048575*j+1 by omega,
          show T r+1-r*j=T r-r*j+1 by omega]
    have orders (j : ℕ) (hj : j∈Finset.range m) :
        (m-1*j)*(T r+1-r*j)=(m-j)*(T r-r*j+1) := by
      have e := early j (Finset.mem_range.mp hj)
      rw [one_mul,show T r+1-r*j=T r-r*j+1 by omega]
    rw [Finset.sum_congr rfl cols] at hc
    rw [Finset.sum_congr rfl orders] at ho
    apply (Int.ofNat_lt).mp
    rw [Nat.cast_mul]
    generalize (↑(∑ j∈Finset.range (J+1),(W-1048575*j+1)*(T r-r*j+1)):ℤ)=v at hc ⊢
    generalize (↑(∑ j∈Finset.range m,(m-j)*(T r-r*j+1)):ℤ)=u at ho ⊢
    rcases hr with h|h <;> rw [h] at hc ho <;> norm_num [m,W,J,T] at hc ho ⊢ <;> omega
  exact calc_q q hq


def witness (q : ℕ) : B6407IntFarkas.CapWitness :=
  if q=1 then ⟨true,9,6852486104,50,11245,421726,88669590,15397951862,0,0⟩ else ⟨true,9,6852486104,50,11245,421726,88669590,15397951862,0,0⟩

theorem priced (q : ℕ) (hq : q=1 ∨ q=2) :
    Binary6407NativeCaps.allowance 350 J W 1017800 q (T q) (2000000000000000*q) (witness q)=true := by
  rcases hq with rfl | rfl <;> decide +kernel

theorem ticket {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (pd : ∀ z∈S,(P z).natDegree≤wY) (pa : ∀ z∈S,threshold≤(Az z).card)
    (fits : ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i) :
    SliceTicket u₀ u₁ q S P Az (2000000000000000*q) := by
  classical
  have qpos : 1≤q := by omega
  have qw : q*J≤T q := by unfold T J; omega
  have fee : Fintype.card (OrdRows (fun _ : I => m) q (T q))+
      (∅ : Finset I).card*(∑ l : Fin 0,(0-l.val))*(2*(T q+1)+0*(J+1)) <
      Fintype.card (Columns wY q W (T q) J) := by
    rw [show wY=1048575 from rfl]
    simpa only [Finset.card_empty,zero_mul,add_zero] using budget q hq
  let y := linePow u₀ u₁ q
  obtain ⟨G,Gn,Gd,Gz,Gspace,Gweight,Gord,Gjets⟩ :=
    interpolate (w:=wY) (q:=q) (W:=W) (T:=T q) (d:=J) (s:=0) (H:=0)
      BinaryIRSProfile.domain y (B6407HybridP64.linePow_natDegree_le _ _ _)
      (fun _ => m) (∅ : Finset I) (fun _ => 1)
      (by simp) (by simp) (by decide) qw (by decide) (by simp) fee
  have roots (z : K) (hz : z∈S) : BCHKSSubstitutionVanish.triEval G z (P z)=0 := by
    refine B6407GradedTailRoot.capture BinaryIRSProfile.domain y G z (P z) m 0 W
      (Az z) ∅ ∅ (by simp) (fun _ => 1) ?_ ?_ (by simp) (by simp)
        (Gspace z (P z) (pd z hz)) ?_
    · intro i hi
      rw [show (y i).eval z=u₀ i+z^q*u₁ i from eval_linePow ..]
      exact fits z hz i hi
    · simpa only [ite_self, Nat.mul_zero, Nat.add_zero] using Gord
    · simp only [zero_mul,add_zero]
      exact (by decide : W<m*threshold).trans_le (Nat.mul_le_mul_left _ (pa z hz))

  have lower (i : I) : m≤lineOrd G (BinaryIRSProfile.domain i) (y i) :=
    (ordGE_iff Gn _ _ _).mp (Gord i)
  have deficit (z : K) (hz : z∈S) :
      (weightedSupportDegree G wY:ℤ)-
        (∑ i∈Az z,(lineOrd G (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ))+
        (2*(350:ℤ))*((Az z).card-(A:ℤ))≤1017800 := by
    have load := Finset.sum_le_sum (s:=Az z) (f:=fun _ : I => (m:ℤ))
      (g:=fun i => (lineOrd G (BinaryIRSProfile.domain i) (y i):ℤ))
      (fun i _ => Int.ofNat_le.mpr (lower i))
    simp only [Finset.sum_const,nsmul_eq_mul] at load
    have sz := pa z hz
    change 1483000≤(Az z).card at sz
    change weightedSupportDegree G wY≤5353629999 at Gweight
    change (Az z).card*(3610:ℤ)≤_ at load
    change (weightedSupportDegree G wY:ℤ)-
      (∑ i∈Az z,(lineOrd G (BinaryIRSProfile.domain i) (y i):ℤ))+
      700*((Az z).card-1481546)≤1017800
    omega
  exact SliceTicket.lineOrder G 350 J (T q) W 1017800 (witness q) (priced q hq)
    Gn Gd Gz Gweight roots deficit

theorem payment {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (pd : ∀ z∈S,(P z).natDegree≤wY) (pa : ∀ z∈S,threshold≤(Az z).card)
    (fits : ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i) :
    FamilyPayment u₀ u₁ q S P Az (2000000000000000*q) := by
  classical
  let b := 2000000000000000*q
  have t : SliceTicket u₀ u₁ q S P Az b := ticket hq S P Az pd pa fits
  refine ⟨∅,1,fun _ => S,fun _ => b,fun _ => Finset.Subset.rfl,?_,fun _ => t,?_⟩
  · intro z hz; exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,hz⟩)
  · simp [b]

#print axioms payment
end ProximityPrize.SubmissionBinaryLower.B6411HighFitPrice
