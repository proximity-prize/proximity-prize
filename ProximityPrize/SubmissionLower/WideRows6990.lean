import ProximityPrize.SubmissionLower.WideLate6990
import ProximityPrize.SubmissionLower.Basis91
import ProximityPrize.SubmissionLower.TerminalReceipt6990

/-!
The second-window rows at the actual agreement, including both oriented
axis rows. The row preparation and symbolic contact are adapted from
gunjoh001's Apache-2.0 submission 8991a39f-a753-47cb-aeb3-6ecbe7f1583e.
-/
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 19000
set_option backward.isDefEq.respectTransparency false

namespace Koala6978.Band78A1.WideRows6990
noncomputable section

open Finset Polynomial
open K1 (I K p)
open K1_14 (FX Jet Shape jetAt)
open K1_14_1 (CRTLift PoleData MarkResidues nodeL evaluated evaluated_shape)
open K1_14_2 (Ambient toJet jetMarkHom UsesSeed)
open K1_14_2_2 (RowCaps Active dual FixedPart fixedOn orderOn)
open K1_14_2_2_2_1 (rowCaps_iff)
open K1_14_2_2R (chainCompatible)
open Lower6960.DifferentialContact (Native)
open Lower6960.Far6978RescueGeometry (Model Family word OnMark contact_at_mark)
open Lower6960.HelperPrefix (timesShape)
open Lower6960.PrefixRows (Prepared)
open Koala6978.ShaveS2Core (axisRowMap axisRowMap_caps axisLength)
open Koala6978.ShaveS2Weighted (axisRowMap_deg0_dvd)
open WideData (Ext)
open scoped Classical

abbrev shape (i : Ext) : Shape := (WideFree6990.bank i).shape
abbrev helperBank (k : Fin 5) := WideHelper6990.bank k
abbrev helperShape (k : Fin 5) : Shape := (helperBank k).shape
abbrev order (i : Ext) := WideFree6990.reserve i + 1
abbrev helperOrder (k : Fin 5) := WideHelper6990.reserve k + 1

def helperIndex : Ext → Fin 5 :=
  Sum.elim WideData.helperIdx (fun _ => 4)

def copies (i : Ext) : ℕ :=
  max (WideData.allCopies i) (WideFree6990.reserve i / helperOrder (helperIndex i) + 1)

theorem copies_fit (i : Ext) : order i ≤ copies i * helperOrder (helperIndex i) := by
  rcases i with i | i <;> fin_cases i <;> decide

theorem copies_pos (i : Ext) : 0 < copies i :=
  (WideData.allPos i).trans_le (le_max_left _ _)

theorem shape_small (i : Ext) : (shape i).B < p := by
  rcases i with i | i <;> fin_cases i <;> decide

theorem slope_pos (i : Ext) : 1 ≤ (shape i).J := by
  rcases i with i | i <;> fin_cases i <;> decide

theorem order_small (i : Ext) : WideFree6990.reserve i < p := by
  rcases i with i | i <;> fin_cases i <;> decide

abbrev movingShape (i : Ext) : Shape := timesShape (copies i) (helperShape (helperIndex i))

variable {u : P1.Words} {deleted : Finset I} {M : Model u deleted} {Γ : Finset K}
  {F : Family M Γ} {D : PoleData M.overhead.toNat} {Crt : CRTLift D}

abbrev Space (Crt : CRTLift D) (k : Fin 5) :=
  WideHelper6990.rowsAt Crt (word M) k

structure Rows (F : Family M Γ) (Crt : CRTLift D) where
  source : Ext → Jet
  raw_ne : ∀ i, source i ≠ 0
  raw_axis : ∀ i k, (axisRowMap k (source i)).degreeOf 0 ≤ WideFree6990.axBox i k
  raw_contact : ∀ i z, z ∈ Γ →
    Native (RingHom.ker (jetMarkHom (M.label z) (F.scalar z))) (order i) (source i)
  slot : ∀ k : Fin 5, Prepared source shape copies (Space Crt k) (helperShape k)
  helper_caps : ∀ k Q, Q ∈ Space Crt k → RowCaps Q (helperShape k)
  helper_contact : ∀ k z, z ∈ Γ → ∀ Q ∈ Space Crt k,
    Native (RingHom.ker (jetMarkHom (M.label z) (F.scalar z))) (helperOrder k) Q

theorem exists_rows (F : Family M Γ) (Crt : CRTLift D)
    (lo : 2390 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2619)
    (safe : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Nonempty (Rows F Crt) := by
  choose P inside nz using WideFree6990.rows2390 Crt (word M) lo hi
  have ev (i : Ext) : P i ∈ evaluated Crt (word M) (shape i) (WideFree6990.cutoff i M.overhead.toNat) :=
    KoalaRect.rectEvaluated_le Crt (word M) _ _ _ (inside i)
  have caps (k : Fin 5) (Q : Jet) (mem : Q ∈ Space Crt k) : RowCaps Q (helperShape k) :=
    evaluated_shape Crt (word M) (KoalaRect.rectEvaluated_le Crt (word M) _ _ _ mem)
  have pk (k : Fin 5) : Nonempty (Prepared P shape copies (Space Crt k) (helperShape k)) := by
    apply Lower6960.PrefixRows.prepare P shape copies (Space Crt k) (helperShape k) nz
      (fun i => evaluated_shape Crt (word M) (ev i))
      (WideHelper6990.rows_nonzero k Crt (word M) lo hi) (caps k)
    intro G H g h cop
    exact WideHelper6990.not_two k Crt (word M) lo hi g.1 h.1 cop
      g.2.1 h.2.1 g.2.2.1 h.2.2.1 g.2.2.2 h.2.2.2
  refine ⟨⟨P,nz,(fun i k => Wide.axis_cap86 Crt (word M) (inside i) k),?_ ,
    fun k => Classical.choice (pk k),caps,?_⟩⟩
  · exact fun i z mem => contact_at_mark F Crt safe res (ev i) (WideFree6990.mark_cutoff2390 i lo hi) z mem
  · intro k z hz Q mem
    exact contact_at_mark F Crt safe res (KoalaRect.rectEvaluated_le Crt (word M) _ _ _ mem)
      (WideHelper6990.mark_cutoff k lo hi) z hz

abbrev Rows.exception (R : Rows F Crt) (k : Fin 5) : Jet := (R.slot k).exception
abbrev Rows.free (R : Rows F Crt) (i : Ext) : Jet := (R.slot (helperIndex i)).free i
abbrev Rows.helper (R : Rows F Crt) (k : Fin 5) : Jet := (R.slot k).helper
abbrev Rows.moving (R : Rows F Crt) (i : Ext) : Jet := R.helper (helperIndex i) ^ copies i

def Rows.marks (R : Rows F Crt) : Finset K :=
  Γ.filter (fun z => ∀ k, jetAt (R.exception k) (M.label z) (F.scalar z) ≠ 0)

theorem Rows.free_axis (R : Rows F Crt) (i : Ext) (k : Fin 2) :
    (axisRowMap k (R.free i)).degreeOf 0 ≤ WideFree6990.axBox i k := by
  obtain ⟨n, eq⟩ := (R.slot (helperIndex i)).stripped i
  have divides : R.free i ∣ R.source i := ⟨(R.exception (helperIndex i)) ^ n, eq.trans (mul_comm _ _)⟩
  exact axisRowMap_deg0_dvd divides (R.raw_ne i) (R.raw_axis i k)

theorem Rows.helper_fit (R : Rows F Crt) (j : Fin 5) (k : Fin 2) :
    Layer89.Ax.Fit (R.helper j)
      ⟨0,(helperShape j).B,(helperShape j).J,Oct86.side (helperShape j).U⟩ k := by
  have mem := (R.slot j).helper_mem
  exact axisRowMap_caps k _ (fun a b => KoalaRect.rectEvaluated_axis Crt (word M) mem a b k)
    ((rowCaps_iff ..).mp (R.helper_caps j _ mem)).2.1

theorem Rows.contact (R : Rows F Crt) (i : Ext) {z : K} (hz : z ∈ R.marks) :
    Native (RingHom.ker (jetMarkHom (M.label z) (F.scalar z))) (order i) (R.free i) ∧
    Native (RingHom.ker (jetMarkHom (M.label z) (F.scalar z))) (order i) (R.moving i) := by
  obtain ⟨mem,regular⟩ := mem_filter.mp hz
  exact (R.slot (helperIndex i)).contacts i _ (RingHom.ker_isPrime _) (by
    intro h
    exact regular (helperIndex i) (by simpa only [K1_14_2.eval_toJet] using RingHom.mem_ker.mp h))
    (order i) (helperOrder (helperIndex i)) (copies_fit i) (R.raw_contact i z mem)
    (R.helper_contact (helperIndex i) z mem)

theorem Rows.common_caps (R : Rows F Crt) (k : Fin 5)
    (lo : 2390 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2619) :
    R.exception k = 1 ∨ Irreducible (R.exception k) ∧ UsesSeed (R.exception k) ∧
      (R.exception k).natDegree = 1 ∧
      1 ≤ K1_14_2_2_2_1.jetDegree (R.exception k) ∧
      K1_14_2_2_2_1.jetDegree (R.exception k) ≤ 7 ∧ 1 ≤ K1_14_2_2_2_1.seedDegree (R.exception k) := by
  rcases (R.slot k).kind with unit | common
  · exact Or.inl unit
  · exact Or.inr ⟨common.1,common.2.2.1,
      WideHelper6990.common_caps k Crt (word M) lo hi common.1 common.2.2.1 common.2.1 common.2.2.2⟩

def Rows.Passes (R : Rows F Crt) (i : Ext) (J : Ideal Ambient) : Prop :=
  orderOn J (R.free i) (order i) ∧ orderOn J (R.moving i) (order i) ∧
    chainCompatible (R.free i) (R.moving i) J

theorem Rows.pass_or_cut (R : Rows F Crt) (i : Ext) {J : Ideal Ambient}
    (act : Active J) (du : dual J) :
    R.Passes i J ∨ ∃ C : Jet, (RowCaps C (shape i) ∨ RowCaps C (helperShape (helperIndex i))) ∧
      toJet C ∉ J ∧ ∀ z ∈ R.marks, OnMark F J z → jetAt C (M.label z) (F.scalar z) = 0 := by
  let s := R.slot (helperIndex i)
  rcases WideShrink.axis_root_cut88 act du (order_small i) (copies_fit i)
      (s.free_caps i) (R.helper_caps _ _ s.helper_mem) (s.free_ne i) (slope_pos i)
    with good | ⟨C,cap,out,zero⟩
  · exact Or.inl good
  · exact Or.inr ⟨C,cap,out,fun z hz on => zero _ _ on (R.contact i hz).1
      (R.helper_contact _ z (mem_filter.mp hz).1 _ s.helper_mem)⟩

/-- The direct two-axis receipt on the prepared rows. The surviving ideals
must still furnish the helper order and clean fixed-part conditions. -/
theorem Rows.axis_limit (R : Rows F Crt) (k : Fin 2) {S : Finset (Ideal Ambient)}
    (fixed : FixedPart (R.free (.inr k)) (shape (.inr k)))
    (live : ∀ J ∈ S, Active J ∧ dual J)
    (clean : ∀ J ∈ S, ¬ fixedOn fixed.equation J)
    (compat : ∀ J ∈ S, chainCompatible (R.free (.inr k)) (R.free (.inr k)) J)
    (left : ∀ J ∈ S, orderOn J (R.free (.inr k)) 226)
    (right : ∀ J ∈ S, orderOn J (R.helper 4) 62) :
    (∑ J ∈ S, axisLength k J) ≤ TerminalReceipt6990.axisCap := by
  let i : Ext := .inr k
  let slot := R.slot (helperIndex i)
  have stage : Layer89.Stage S (R.free i) TerminalReceipt6990.helperShape :=
    Layer89.makeStage live (by decide) (slot.free_ne i) (slot.free_caps i)
      (shape_small i) fixed clean compat
  have width : Layer89.Ax.wid (R.free i) k ≤ TerminalReceipt6990.freeShape.U := by
    have bound := R.free_axis i k
    simpa [i,WideFree6990.axBox,WideFree6990.sideA,WideFree6990.sideB,WideData.axisOf,
      WideData.sideA,WideData.sideB,Oct86.byAxis,Layer89.Ax.wid] using bound
  exact TerminalReceipt6990.axis_bound k stage (slot.free_ne i) width
    ((rowCaps_iff ..).mp (slot.free_caps i)).2.1
    (Layer89.lower_moving (slot.no_moving i) (copies_pos i)) (R.helper_fit 4 k) left right

#print axioms exists_rows
#print axioms Rows.contact
#print axioms Rows.pass_or_cut
#print axioms Rows.axis_limit

end
end Koala6978.Band78A1.WideRows6990
