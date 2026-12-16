import ProximityPrize.SubmissionLower.MiddleCredits6990
import ProximityPrize.SubmissionLower.MiddleRescueHooks6990

/- Join the conditional rescue cash and actual kept-set discounts.
   Numeric inequalities follow math_7_exception. The directional coupon
   construction retains the Apache-2.0 donor disclosure in MiddleCredits. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

namespace Koala6978.Band78A1.MiddleFund6990
noncomputable section

open Finset
open K1 (I K)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL)
open K1_14_2_2 (mass dot)
open Lower6960.Far6978RescueGeometry (Model Family)
open WideRows6990 (Rows Initial history)
open MiddleCredits6990 (owner newCap charged qualifies)
open MiddleTickets6990 (extraCredit)
open MiddleGross6990 (Piece Packet)
open scoped Classical

def ceiling (j : Fin 5) : ℕ :=
  ![4419869570025610,2530971904880439,1371461199715968,1371461199715968,1104375847206009] j

def rescueFee (use : Fin 5 → Bool) (j : Fin 5) : ℕ :=
  if use j then 4419869570025610 else ceiling j

def keptCap (use : Fin 5 → Bool) (i : Fin 25) : Fin 4 → ℕ :=
  if i ∈ charged ∧ use (owner i) = true then newCap i else history i

def regularFee (use : Fin 5 → Bool) : ℕ :=
  74990107352166049 + ∑ i : Fin 25, dot (extraCredit i) (keptCap use i)

private def flags (a b c d : Bool) : Fin 5 → Bool := ![false,a,b,c,d]

private theorem combined_check (a b c d : Bool) :
    regularFee (flags a b c d) + (∑ j : Fin 5, rescueFee (flags a b c d) j) ≤
      149400000000000000 := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

variable {u : P1.Words} {del : Finset I} {M : Model u del} {Γ : Finset K}
  {F : Family M Γ} {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt}

def switch (R : Rows F Crt) : Fin 5 → Bool :=
  flags (decide (qualifies R 1)) (decide (qualifies R 2))
    (decide (qualifies R 3)) (decide (qualifies R 4))

theorem switch_spec (R : Rows F Crt) (j : Fin 5) :
    switch R j = true ↔ qualifies R j := by
  fin_cases j
  · simp [switch,flags,qualifies,MiddleCredits6990.cuts,MiddleCredits6990.slot]
  · change decide (qualifies R (1 : Fin 5)) = true ↔ qualifies R 1
    simp only [decide_eq_true_eq]
  · change decide (qualifies R (2 : Fin 5)) = true ↔ qualifies R 2
    simp only [decide_eq_true_eq]
  · change decide (qualifies R (3 : Fin 5)) = true ↔ qualifies R 3
    simp only [decide_eq_true_eq]
  · change decide (qualifies R (4 : Fin 5)) = true ↔ qualifies R 4
    simp only [decide_eq_true_eq]

theorem improved_history (ini : Initial R) (i : Fin 25) (k : Fin 4)
    (lo : 2390 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2619) :
    mass (ini.kept i.val) k ≤ keptCap (switch R) i k := by
  unfold keptCap
  split
  next h =>
    exact MiddleCredits6990.conditional_bound ini i h.1 lo hi ((switch_spec R _).mp h.2) k
  next => exact ini.history_bound lo hi i.val i.isLt k

abbrev Exceptions (R : Rows F Crt) : Prop :=
  ∀ k : Fin 5, Nonempty
    (Piece F Crt (MiddleRescueHooks6990.exception R k) (rescueFee (switch R) k) 235 2526)

theorem packet (ini : Initial R) (lo : 2390 ≤ M.overhead.toNat)
    (hi : M.overhead.toNat ≤ 2619) (safe : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) (ex : Exceptions R) :
    Nonempty (Packet F Crt) := by
  have pay := MiddleAssembly6990.loss_invoice_of ini lo hi safe res (keptCap (switch R))
    (fun i k => improved_history ini i k lo hi)
  obtain ⟨P⟩ := MiddleGross6990.regular_piece_of ini lo hi (keptCap (switch R)) (cash := regularFee (switch R))
    (Nat.le_trans (Nat.le_add_right _ _) pay) le_rfl
  obtain ⟨Q⟩ := MiddleRescueHooks6990.combine (F := F) (Crt := Crt) univ (MiddleRescueHooks6990.exception R)
    (rescueFee (switch R)) (fun _ => 235) (fun _ => 2526) (fun k _ => ex k)
  exact MiddleGross6990.merge R P (Q.restrict (MiddleRescueHooks6990.exception_cover R))
    (combined_check _ _ _ _) (by decide +kernel) (by decide +kernel)

theorem window_of
    (rescue : ∀ {u : P1.Words} {del : Finset I} {M : Model u del} {Γ : Finset K}
      {F : Family M Γ} {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
      (R : Rows F Crt), 2390 ≤ M.overhead.toNat → M.overhead.toNat ≤ 2619 →
      (∀ j i, (D.block j).eval (nodeL i) ≠ 0) →
      (∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) → Exceptions R)
    (finish : ∀ {u : P1.Words} {del : Finset I} {M : Model u del} {Γ : Finset K}
      {F : Family M Γ} {D : PoleData M.overhead.toNat} (Crt : CRTLift D),
      2390 ≤ M.overhead.toNat → M.overhead.toNat ≤ 2619 →
      Packet F Crt → Γ.card ≤ 274758629620597812) :
    Koala6978.Closing.WindowBound 2390 2619 274758629620597812 := by
  intro u del M Γ F lo hi
  have low : 2390 ≤ M.overhead.toNat := by omega
  have high : M.overhead.toNat ≤ 2619 := by omega
  obtain ⟨D,⟨Crt⟩,safe,res⟩ := Lower6960.Far6978PoleChart.of_family M F
  obtain ⟨R⟩ := WideRows6990.exists_rows F Crt low high safe res
  obtain ⟨ini⟩ := R.initial_cover low high safe res
  obtain ⟨P⟩ := packet ini low high safe res (rescue R low high safe res)
  exact finish Crt low high P

#print axioms packet
#print axioms window_of

end
end Koala6978.Band78A1.MiddleFund6990
