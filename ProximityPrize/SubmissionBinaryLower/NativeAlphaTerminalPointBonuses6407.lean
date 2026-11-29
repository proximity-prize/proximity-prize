import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalPointNative6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalTransportBonuses6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6401Params B6407Table4Common B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 580000

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index

noncomputable def terminalSmallBonus (D : KerD45Data) (x : L) : ℤ :=
  -208*alphaThreeCredit D x+144*terminalSiteCredit (fun i => D.k i=1) x+
    184*terminalSiteCredit (fun i => D.k i=0) x

theorem TerminalSiteAt.site_bonuses {D : KerD45Data} {z : L} {k : TerminalSiteKind}
    (atSite : TerminalSiteAt D z k) :
    k.smallBonus=terminalSmallBonus D z ∧
      k.logBonus=terminalTransportLogBonus D z ∧
      k.lossBonus=terminalTransportLossBonus D z := by
  have i := atSite.site_values.2.1
  have t := atSite.site_values.2.2
  unfold terminalSmallBonus terminalTransportLogBonus terminalTransportLossBonus
  rw [i,t]
  cases atSite with
  | exterior n =>
    simp only [terminalSiteCredit_exterior _ _ n]
    decide
  | high j jj eq reg =>
    simp only [terminalSiteCredit_at _ _ _ jj,reg,eq,show (2:ℕ)≠0 by decide,show (2:ℕ)≠1 by decide,ite_false]
    decide
  | exception j jj ex =>
    simp only [terminalSiteCredit_at _ _ _ jj,ex,ex.1,show (2:ℕ)≠0 by decide,show (2:ℕ)≠1 by decide,ite_true,ite_false]
    decide
  | three j jj eq =>
    have ne : ¬terminalExceptional D j := fun h => by have ht := h.1; omega
    simp only [terminalSiteCredit_at _ _ _ jj,ne,eq,show (3:ℕ)≠0 by decide,show (3:ℕ)≠1 by decide,ite_false]
    decide
  | one j jj eq =>
    have ne : ¬terminalExceptional D j := fun h => by have ht := h.1; omega
    simp only [terminalSiteCredit_at _ _ _ jj,ne,eq,show (1:ℕ)≠0 by decide,ite_true,ite_false]
    decide
  | zero j jj eq =>
    have ne : ¬terminalExceptional D j := fun h => by have ht := h.1; omega
    simp only [terminalSiteCredit_at _ _ _ jj,ne,eq,show (0:ℕ)≠1 by decide,ite_true,ite_false]
    decide

theorem sum_terminalSmallBonus (D : KerD45Data) (cap : ∀ i,D.k i≤3) (s : Finset L)
    (ht : alphaThreeSites D⊆s)
    (ho : terminalMarkedSites (fun i => D.k i=1)⊆s)
    (hz : terminalMarkedSites (fun i => D.k i=0)⊆s) :
    (∑ x∈s,terminalSmallBonus D x)=
      -208*(D.n3:ℤ)+144*(D.n1:ℤ)+184*(D.n0:ℤ) := by
  unfold terminalSmallBonus
  simp only [Finset.sum_add_distrib,←Finset.mul_sum]
  rw [sum_three_credit D cap _ ht,sum_terminalSiteCredit _ _ ho,sum_terminalSiteCredit _ _ hz]
  have one : (@Finset.filter I (fun i : I => D.k i=1) (fun _ => Classical.propDecidable _) Finset.univ).card=D.n1 := by
    unfold KerD45Data.n1
    apply congrArg Finset.card
    ext j
    simp only [Finset.mem_filter]
  have zero : (@Finset.filter I (fun i : I => D.k i=0) (fun _ => Classical.propDecidable _) Finset.univ).card=D.n0 := by
    unfold KerD45Data.n0
    apply congrArg Finset.card
    ext j
    simp only [Finset.mem_filter]
  rw [one,zero]


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
