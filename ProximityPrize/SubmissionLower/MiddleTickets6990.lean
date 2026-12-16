import ProximityPrize.SubmissionLower.MiddleMass6990
import ProximityPrize.SubmissionLower.MiddleSchedule6990

/- The actual parent exits for the six-class tariff, adapted from gunjoh001's
   Apache-2.0 submission 8991a39f-a753-47cb-aeb3-6ecbe7f1583e. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

namespace Koala6978.Band78A1.MiddleTickets6990
noncomputable section

open Finset
open K1 (I K)
open K1_14 (Shape)
open K1_14_1 (CRTLift PoleData MarkResidues nodeL)
open K1_14_2 (Ambient)
open K1_14_2_2 (Active RowCaps dot mass sectionDegree sum_dot)
open K1_14_2_2_2 (length_le_mass)
open Lower6960.Far6978RescueGeometry (Model Family)
open _root_.Band78A1.Early80 (Vec add dom dom_dot)
open WideData (Ext terminalShape)
open WideRows6990 (Rows Initial StageShape shape helperShape helperIndex lateIndex history)
open scoped Classical

variable {u : P1.Words} {del : Finset I} {M : Model u del} {Γ : Finset K}
  {F : Family M Γ} {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt}

private theorem widen {J : Ideal Ambient} {s t : Shape} (b : s.B ≤ t.B)
    (j : s.J ≤ t.J) (w : s.U ≤ t.U) (cut : R.Cut J s) : R.Cut J t := by
  obtain ⟨P,hp,proper,roots⟩ := cut
  exact ⟨P,(fun i k nz => let h := hp i k nz
    ⟨h.1.trans b,h.2.1.trans j,h.2.2.trans w⟩),proper,roots⟩

private theorem last_free :
    let s := shape (.inl 24)
    s.B ≤ envelope.B ∧ s.J ≤ envelope.J ∧ s.U ≤ envelope.U := by decide +kernel

private theorem last_helper :
    let s := helperShape (helperIndex (.inl 24))
    s.B ≤ envelope.B ∧ s.J ≤ envelope.J ∧ s.U ≤ envelope.U := by decide +kernel

private theorem last_axis (k : Fin 2) :
    let s := shape (.inr k)
    s.B ≤ envelope.B ∧ s.J ≤ envelope.J ∧ s.U ≤ envelope.U := by
  fin_cases k <;> decide +kernel

private theorem regular_pay {J : Ideal Ambient} {s : Shape} (c : Fin 6) (n : Fin 25)
    (next : n.val+1 < 25) (hi : M.overhead.toNat ≤ 2619) (act : Active J)
    (bounded : dom (sectionDegree J) (clip c n))
    (typ : StageShape ⟨n.val+1,next⟩ s) (cut : R.Cut J s) :
    (R.atParent J).card ≤ dot (creditFor c n) (sectionDegree J) := by
  by_cases early : n.val < 23
  · have main : mainShape n = shape (.inl ⟨n.val+1,next⟩) := dif_pos early
    have aux : helperCutter n = helperShape (helperIndex (.inl ⟨n.val+1,next⟩)) := dif_pos early
    cases typ with
    | free => exact R.rate_pay (main_ticket c n) hi act bounded (main_slope n) (main.symm ▸ cut)
    | helper => exact R.rate_pay (helper_ticket c n) hi act bounded (helper_slope n) (aux.symm ▸ cut)
    | axis k eq => have h := congrArg Fin.val eq; change n.val+1 = 24 at h; omega
  · have n23 : n = 23 := Fin.ext (show n.val = 23 by omega)
    subst n
    have small : R.Cut J envelope := by
      cases typ with
      | free => exact widen last_free.1 last_free.2.1 last_free.2.2 cut
      | helper => exact widen last_helper.1 last_helper.2.1 last_helper.2.2 cut
      | axis k _ => exact widen (last_axis k).1 (last_axis k).2.1 (last_axis k).2.2 cut
    exact R.rate_pay (main_ticket c 23) hi act bounded (main_slope 23) small

private theorem full_bound (ini : Initial R) (c : Fin 6) (n : Fin 25)
    (lo : 2390 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2619)
    {J : Ideal Ambient} (mem : J ∈ ini.kept n.val)
    (classFit : dom (sectionDegree J) (sectionCap c))
    (dualFit : dom (sectionDegree J) (smallDual c)) :
    dom (sectionDegree J) (fullCap c n) :=
  fun k => le_min (classFit k) (le_min (dualFit k)
    ((length_le_mass mem k).trans (ini.history_bound lo hi n.val n.isLt k)))

/-- Every ordinary exit is paid, with the stage-specific late test evaluated
    before using a clipped cap. The smaller class cap comes from the gates
    preceding the 24-stage history. -/
theorem pay_lost (ini : Initial R) (c : Fin 6) (n : Fin 25)
    (lo : 2390 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2619)
    (safe : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z))
    {J : Ideal Ambient} (mem : J ∈ ini.lost n.val)
    (classFit : dom (sectionDegree J) (sectionCap c))
    (dualFit : dom (sectionDegree J) (smallDual c)) :
    (R.atParent J).card ≤ dot (creditFor c n) (sectionDegree J) := by
  have keep : J ∈ ini.kept n.val := by
    simpa only [Initial.live,if_pos n.isLt] using (mem_sdiff.mp mem).1
  obtain ⟨act,du,_,clean⟩ := ini.kept_geom keep
  have full := full_bound ini c n lo hi keep classFit dualFit
  have clipped : dom (sectionDegree J) (clip c n) ∨
      (R.atParent J).card ≤ dot (creditFor c n) (sectionDegree J) := by
    by_cases late : 22 ≤ n.val
    · let i : Fin 3 := ⟨n.val-22,by have := n.isLt; omega⟩
      have eq : lateIndex i = n := Fin.ext (by change 22 + (n.val-22) = n.val; omega)
      have pass := ini.kept_pass keep n (by omega) le_rfl
      rcases R.late_or_cut i lo hi safe res act du clean (eq.symm ▸ pass) with cap | cut
      · left
        intro k
        rw [clip,dif_pos late]
        by_cases k0 : k = 0
        · subst k
          rw [if_pos (show (0 : Fin 4) = 0 from rfl)]
          exact le_min (full 0) cap
        · simpa only [if_neg k0] using full k
      · exact Or.inr (R.rate_pay (late_ticket c n late) hi act full (alternative_slope n)
          (show R.Cut J (alternativeShape n) from by simpa only [alternativeShape,dif_pos late] using cut))
    · exact Or.inl (by simpa only [clip,dif_neg late] using full)
  rcases clipped with cap | paid
  swap
  · exact paid
  rcases ini.lost_cut n.isLt lo hi safe res mem with ⟨next,s,typ,cut⟩ | ⟨last,cut⟩
  · exact regular_pay c n next hi act cap typ cut
  · have h : n = 24 := Fin.ext last
    subst n
    exact R.rate_pay (main_ticket c 24) hi act cap (main_slope 24) cut

/-- Charge increments only to actual kept sets. Every earlier increment is
    available to an ideal that has reached stage n. -/
def stageFund (ini : Initial R) (J : Ideal Ambient) : Vec :=
  fun k => ∑ i : Fin 25, if J ∈ ini.kept i.val then extraCredit i k else 0

theorem accrued_available (ini : Initial R) {J : Ideal Ambient} (n : Fin 25)
    (keep : J ∈ ini.kept n.val) : dom (accrued n) (stageFund ini J) := by
  intro k
  unfold accrued stageFund
  apply sum_le_sum
  intro i _
  split
  next le => exact le_of_eq (if_pos (ini.kept_anti le keep)).symm
  next => exact Nat.zero_le _

theorem stage_total_of (ini : Initial R) (T : Finset (Ideal Ambient)) (cap : Fin 25 → Vec)
    (bound : ∀ i k, mass (ini.kept i.val) k ≤ cap i k) :
    (∑ J ∈ T, dot (stageFund ini J) (sectionDegree J)) ≤ ∑ i : Fin 25, dot (extraCredit i) (cap i) := by
  have distribute (J : Ideal Ambient) :
      dot (stageFund ini J) (sectionDegree J) =
        ∑ i : Fin 25, if J ∈ ini.kept i.val then dot (extraCredit i) (sectionDegree J) else 0 := by
    unfold dot stageFund
    simp only [sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    split <;> simp_all
  simp only [distribute]
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  rw [← sum_filter,filter_mem_eq_inter,sum_dot]
  exact _root_.Band78A1.Early80.dot_dom
    (fun k => (K1_14_2_2.mass_mono inter_subset_right k).trans (bound i k)) _

theorem stage_total (ini : Initial R) (T : Finset (Ideal Ambient))
    (lo : 2390 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2619) :
    (∑ J ∈ T, dot (stageFund ini J) (sectionDegree J)) ≤ historyBill := by
  rw [← bill_history]
  exact stage_total_of ini T history (fun i k => ini.history_bound lo hi i.val i.isLt k)

#print axioms pay_lost
#print axioms stage_total

end
end Koala6978.Band78A1.MiddleTickets6990
