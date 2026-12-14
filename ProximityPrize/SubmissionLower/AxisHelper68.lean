import ProximityPrize.SubmissionLower.AxisWindow68
import ProximityPrize.SubmissionLower.Band78_RectHelper
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
namespace Koala6978.RectHelper

open Finset Polynomial
open Koala6978.ShaveS2Core
open K1 (I K p)
open K1_14 (L FX Seeds Equation Jet Shape shapeSum triangle)
open K1_14_1 (PoleData CRTLift centerEval)
open K1_14_2 (UsesSeed)
open K1_14_2_2_2_1 (jetDegree seedDegree jetDegree_mul seedDegree_mul)
open _root_.Lower6960 _root_.Research6969 Research6966
open Research6966.HelperAvoidance (power rectSlots triSlots debitAt)
open Research6969.PhysicalWindow (Request Triangular Cover covered triangle_positive)
open Lower6960.HelperSource (WidthGuard cutoffCount gain)
open Lower6960.PrefixRows (Common)


open Research6969.PhysicalWindow (axisCheck axis_positive)

private theorem checkedAxis (test : ℕ → ℕ → Bool) (last first : ℕ) (ends : List ℕ)
    (h : PhysicalWindow.Compact.check test last first ends = true) :
    Cover (fun l r => test l r = true) last first ends := by
  induction ends generalizing first with
  | nil => exact beq_iff_eq.mp h
  | cons hi ends ih =>
    simp only [PhysicalWindow.Compact.check, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1.1, h.1.1.2, h.1.2, ih _ h.2⟩

theorem rect_avoiding_of_axis (req : Request) (sh lo0 hi0 : ℕ) (ends : List ℕ)
    (hsh : sh ≤ req.shape.U / 2)
    (hr : P3_7_1.BankOK req.bank) (hsl : req.slope = 1)
    (hJ : req.shape.J < 131071 - hi0) (hU : req.shape.U < p) (hloPos : 0 < lo0) (hhiMax : hi0 ≤ 131070)
    (hres : 2 * req.reserve ≤ req.shape.B)
    (hw : WidthGuard req.bank 179613 lo0 req.reserve)
    (hcov : PhysicalWindow.Compact.check (axisCheck req sh) hi0 lo0 ends = true)
    {h : ℕ} (lo : lo0 ≤ h) (hi : h ≤ hi0)
    {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hdeg : req.jet ≤ jetDegree G)
    (hwt : req.weight ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hseed : req.seed ≤ seedDegree G) :
    ∃ Q ∈ KoalaRect.rectEvaluated Crt word req.shape (req.top h - 1) (squareBox req.shape.U), ¬ G ∣ Q := by
  obtain ⟨a, b, ha, hb, _, hrect⟩ := covered (checkedAxis _ _ _ _ hcov) lo hi
  have hp : 0 < h := by omega
  have hl : h ≤ 131070 := by omega
  have hwide := HelperSource.width_at_height req.bank 179613 lo0 h req.reserve lo (by omega) hres hw
  have hnz : 0 < req.top h := (Nat.zero_le _).trans_lt hwide
  have hUsub : req.shape.U / 2 + sh ≤ req.shape.U := by omega

  have hpos := axis_positive req sh hp ha hb (hJ.trans_le (by omega)) hsl hrect
  obtain ⟨U, hUbox, Q, hQ, hnd⟩ := HelperAvoidance.Clip82.balanced_avoiding
    hp hl Crt word req.shape (req.shape.U/2) sh M irr sl us hU hdeg
    (show req.slope ≤ G.natDegree by rw [hsl]; exact sl) hwt hseed hUsub hsh
    hr.moment.2 hnz hwide.le hr.nodes.le hr.moment.1 hpos
  refine ⟨Q, rectEvaluated_subbox_le Crt word (le_refl req.shape.U) (fun z => ?_) hQ, hnd⟩
  rcases hUbox with ⟨h0,h1⟩ | ⟨h0,h1⟩ <;> fin_cases z <;> simp [squareBox,h0,h1,hsh]
end Koala6978.RectHelper
