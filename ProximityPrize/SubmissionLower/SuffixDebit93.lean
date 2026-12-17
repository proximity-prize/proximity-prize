/- Adapted for Koala6993 (A = 179506, window 2412..2669) from the 69.92
   middle-window suffix proof (Codex GPT-6 math/integration lanes) and
   gunjoh001's Apache-2.0 sources (8991a39f, d4cc60c3, e02d44a6, c11d6c77). -/
import ProximityPrize.SubmissionLower.SuffixCuts93
import ProximityPrize.SubmissionLower.SuffixJoin93
import ProximityPrize.SubmissionLower.Ax86
import ProximityPrize.SubmissionLower.JetClean88

/- Actual cut charges, including the auxiliary exit before each of
   the final three tests. Codex GPT-6 adapting the q280 proof from
   gunjoh001 8991a39f-a753-47cb-aeb3-6ecbe7f1583e (Apache-2.0). -/
set_option autoImplicit false
set_option maxHeartbeats 15000000
set_option maxRecDepth 23000
set_option backward.isDefEq.respectTransparency false
namespace Koala6978.Band78A1.SuffixRows93
noncomputable section
open Finset
open K1 (I K)
open K1_14 (Shape)
open K1_14_1 (CRTLift PoleData MarkResidues nodeL)
open K1_14_2 (Ambient SeedField)
open K1_14_2_2 (Active dual FixedPart mass sectionDegree dot)
open Koala6978.ShaveS2Core (AxisQuotient axisRowMap)
open H4Late93 (Model Family OnMark)
open SuffixTickets93 (cap history shapes available)
open _root_.Band78A1.Early80 (Vec dom)
open WideData (Ext)
open scoped Classical

variable {u : P1.Words} {del : Finset I} {M : Model u del} {Γ : Finset K}
  {F : Family M Γ} {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt}

private def nextIdx (n : Fin 25) : Fin 25 :=
  if h : n.val+1 < 25 then ⟨n.val+1,h⟩ else 24

private abbrev Within (s t : Shape) : Prop := s.B ≤ t.B ∧ s.J ≤ t.J ∧ s.U ≤ t.U

private theorem next_fits : ∀ n : Fin 25, n.val+1 < 25 →
    Within (shape (.inl (nextIdx n))) (shapes n 0) ∧
    Within (helperShape (helperIndex (.inl (nextIdx n)))) (shapes n 1) := by
  decide +kernel

private theorem axis_fits : ∀ k : Fin 2, Within (shape (.inr k)) (shapes 23 0) := by
  decide +kernel

private theorem aux_fits : ∀ i : Fin 3,
    Within (H4Late93.auxiliary i).shape (shapes (lateIndex i) 2) := by
  decide +kernel

private theorem full_cap : ∀ (n : Fin 25) (c : Fin 6) (k : Fin 4),
    min (cap 0 c 2 k) (history n k) ≤ cap n c 2 k := by
  decide +kernel

private def clip (n : Fin 25) (k : Fin 4) : ℕ :=
  if h : 22 ≤ n.val then
    if k = 0 then H4Late93.stageCap ⟨n.val-22,by have := n.isLt; omega⟩ else history n k
  else history n k

private theorem clipped_cap : ∀ (n : Fin 25) (c : Fin 6) (k : Fin 4),
    min (cap n c 2 k) (clip n k) ≤ cap n c 0 k ∧
    min (cap n c 2 k) (clip n k) ≤ cap n c 1 k := by
  decide +kernel

private theorem pay {J : Ideal Ambient} {s : Shape} (hi : M.overhead.toNat ≤ 2669)
    (act : Active J) (c : Fin 6) (n : Fin 25) (t : Fin 3)
    (fit : dom (sectionDegree J) (cap n c t)) (width : Within s (shapes n t))
    (cut : R.Cut J s) :
    (R.marks.filter (OnMark F J)).card ≤ dot (available n c) (sectionDegree J) := by
  obtain ⟨P,hp,proper,roots⟩ := cut
  refine Koala6993.Middle93.Suffix.use_ticket (F := F) ((filter_subset _ _).trans (filter_subset _ _))
    hi act n c t fit (fun z h => (mem_filter.mp h).2) ⟨P,?_,proper,
      fun z h => roots z (mem_filter.mp h).1 (mem_filter.mp h).2⟩
  intro i k nz
  have h := hp i k nz
  exact ⟨h.1.trans width.1,h.2.1.trans width.2.1,h.2.2.trans width.2.2⟩

theorem Rows.pay_exit (R : Rows F Crt) {J : Ideal Ambient} (c : Fin 6) (n : Fin 25)
    (lo : 2412 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2669)
    (safe : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z))
    (act : Active J) (du : dual J) (clean : R.Clean J)
    (start : dom (sectionDegree J) (cap 0 c 2))
    (hist : dom (sectionDegree J) (history n))
    (pass : 0 < n.val → R.StagePass n J)
    (exit : (∃ h : n.val+1 < 25, ∃ s, StageShape ⟨n.val+1,h⟩ s ∧ R.Cut J s) ∨
      (n.val = 24 ∧ R.Cut J terminalShape)) :
    (R.marks.filter (OnMark F J)).card ≤ dot (available n c) (sectionDegree J) := by
  have full : dom (sectionDegree J) (cap n c 2) := fun k =>
    (le_min (start k) (hist k)).trans (full_cap n c k)
  have check : dom (sectionDegree J) (clip n) ∨
      (R.marks.filter (OnMark F J)).card ≤ dot (available n c) (sectionDegree J) := by
    by_cases late : 22 ≤ n.val
    · let i : Fin 3 := ⟨n.val-22,by have := n.isLt; omega⟩
      have eq : lateIndex i = n := Fin.ext (by change 22 + (n.val-22) = n.val; omega)
      rcases R.late_or_cut i lo hi safe res act du clean (eq.symm ▸ pass (by omega)) with cap0 | cut
      · left
        intro k
        rw [clip,dif_pos late]
        split
        next h => subst k; exact cap0
        next => exact hist k
      · exact Or.inr (pay hi act c n 2 full (by rw [← eq]; exact aux_fits i) cut)
    · left
      intro k
      rw [clip,dif_neg late]
      exact hist k
  rcases check with cl | paid
  swap
  · exact paid
  have left : dom (sectionDegree J) (cap n c 0) := fun k =>
    (le_min (full k) (cl k)).trans (clipped_cap n c k).1
  have right : dom (sectionDegree J) (cap n c 1) := fun k =>
    (le_min (full k) (cl k)).trans (clipped_cap n c k).2
  rcases exit with ⟨next,s,typ,cut⟩ | ⟨last,cut⟩
  · have fits := next_fits n next
    rw [nextIdx,dif_pos next] at fits
    cases typ with
    | free => exact pay hi act c n 0 left fits.1 cut
    | helper => exact pay hi act c n 1 right fits.2 cut
    | axis k eq =>
      have h := congrArg Fin.val eq
      change n.val+1 = 24 at h
      have h23 : n = 23 := Fin.ext (show n.val = 23 by omega)
      exact pay hi act c n 0 left (by rw [h23]; exact axis_fits k) cut
  · have h : n = 24 := Fin.ext last
    exact pay hi act c n 0 left (by rw [h]; decide) cut

theorem Rows.axis_finite (R : Rows F Crt) (S : Finset (Ideal Ambient))
    (live : ∀ J ∈ S, Active J ∧ dual J ∧ J.height = 2 ∧ R.Clean J)
    (test : ∀ J ∈ S, R.AxPass 1 J) :
    ∀ J ∈ S, Module.Finite SeedField (AxisQuotient 1 J) := by
  let i : Ext := .inr 1
  let slot := R.slot (helperIndex i)
  let Q := R.moving i
  let B : FixedPart Q (movingShape i) :=
    Classical.choice (K1_14_2_2_1.proof _ _ (pow_ne_zero _ slot.helper_ne) (slot.moving_caps i))
  have bound := Axis82.axisCap86 1 (shape i) (movingShape i)
    (2 * (axisRowMap 1 (R.free i)).degreeOf 0) (2 * (axisRowMap 1 Q).degreeOf 0) 221
    (R.free i) Q (by decide) (by decide) (by decide) (by decide)
    (slot.free_ne i) (pow_ne_zero _ slot.helper_ne) (slot.free_caps i) (slot.moving_caps i)
    (by omega) (by omega) (slot.no_moving i) (R.fixedFree i) B S
    (fun J mem => (live J mem).2.1) (by
      intro J mem
      have geom := live J mem
      have pass := (test J mem).1
      exact ⟨geom.1,pass.2.2,geom.2.2.2.1 i,
        JetClean88.clean geom.2.1 (pow_ne_zero _ slot.helper_ne) B,pass.1,pass.2.1⟩)
    222 1 222 (by decide +kernel)
  exact bound.1

#print axioms Rows.pay_exit
#print axioms Rows.axis_finite
end
end Koala6978.Band78A1.SuffixRows93
