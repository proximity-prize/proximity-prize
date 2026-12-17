/- Adapted for Koala6993 (A = 179506, window 2412..2669) from the 69.92
   middle-window suffix proof (Codex GPT-6 math/integration lanes) and
   gunjoh001's Apache-2.0 sources (8991a39f, d4cc60c3, e02d44a6, c11d6c77). -/
import ProximityPrize.SubmissionLower.H4Late93
import ProximityPrize.SubmissionLower.H4Apply93
import ProximityPrize.SubmissionLower.SuffixHelper93
import ProximityPrize.SubmissionLower.WideFreeSuffix93
import ProximityPrize.SubmissionLower.Basis91
import ProximityPrize.SubmissionLower.R6960PrefixReceipt

/-!
The second-window rows at the actual agreement, including both oriented
axis rows. The row preparation and symbolic contact are adapted from
gunjoh001's Apache-2.0 submission 8991a39f-a753-47cb-aeb3-6ecbe7f1583e.
-/
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option maxRecDepth 19000
set_option backward.isDefEq.respectTransparency false

namespace Koala6978.Band78A1.SuffixRows93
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
open H4Late93 (Model Family word OnMark contact_at_mark)
open Lower6960.HelperPrefix (timesShape)
open Lower6960.PrefixRows (Prepared)
open Koala6978.ShaveS2Core (axisRowMap axisRowMap_caps axisLength)
open Koala6978.ShaveS2Weighted (axisRowMap_deg0_dvd)
open WideData (Ext)
open scoped Classical

abbrev shape (i : Ext) : Shape := (WideFreeSuffix93.bank i).shape
abbrev helperBank : Fin 5 → P1_7.Bank := ![SuffixHelper93.bank 0,SuffixHelper93.bank 1,
  SuffixHelper93.bank 2,SuffixHelper93.bank 3,H4Helper93.bank]
abbrev helperShape (k : Fin 5) : Shape := (helperBank k).shape
abbrev order (i : Ext) := WideFreeSuffix93.reserve i + 1
abbrev helperReserve : Fin 5 → ℕ := ![0,1,4,17,58]
abbrev helperOrder (k : Fin 5) := helperReserve k + 1
abbrev helperBox (k : Fin 5) : Fin 2 → ℕ :=
  if k = 4 then H4Helper93.box else Oct86.auxBox (helperShape k).U
abbrev helperW (k : Fin 5) (h : ℕ) :=
  Lower6960.HelperSource.cutoffCount (helperShape k) 179506 h (helperReserve k) - 1

/- The opening cut can use the order-two helper as well. No row
depends on slot zero, so its exceptional factor need not be removed. -/
def helperIndex : Ext → Fin 5 :=
  Sum.elim (fun i => if i = 0 then 1 else WideData.helperIdx i) (fun _ => 4)

theorem helper_active (i : Ext) : helperIndex i ≠ 0 := by
  rcases i with i | i <;> fin_cases i <;> decide

def copies (i : Ext) : ℕ :=
  max (WideData.allCopies i) (WideFreeSuffix93.reserve i / helperOrder (helperIndex i) + 1)

theorem copies_fit (i : Ext) : order i ≤ copies i * helperOrder (helperIndex i) := by
  rcases i with i | i <;> fin_cases i <;> decide

theorem copies_pos (i : Ext) : 0 < copies i :=
  (WideData.allPos i).trans_le (le_max_left _ _)

theorem shape_small (i : Ext) : (shape i).B < p := by
  rcases i with i | i <;> fin_cases i <;> decide

theorem slope_pos (i : Ext) : 1 ≤ (shape i).J := by
  rcases i with i | i <;> fin_cases i <;> decide

theorem order_small (i : Ext) : WideFreeSuffix93.reserve i < p := by
  rcases i with i | i <;> fin_cases i <;> decide

abbrev movingShape (i : Ext) : Shape := timesShape (copies i) (helperShape (helperIndex i))

variable {u : P1.Words} {deleted : Finset I} {M : Model u deleted} {Γ : Finset K}
  {F : Family M Γ} {D : PoleData M.overhead.toNat} {Crt : CRTLift D}

abbrev Space (Crt : CRTLift D) (k : Fin 5) :=
  KoalaRect.rectEvaluated Crt (word M) (helperShape k) (helperW k M.overhead.toNat) (helperBox k)

private theorem nzSpace (k : Fin 5) (Crt : CRTLift D)
    (lo : 2412 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2669) :
    ∃ P ∈ Space Crt k, P ≠ 0 := by
  fin_cases k
  · exact SuffixHelper93.rows_nonzero 0 Crt (word M) lo hi
  · exact SuffixHelper93.rows_nonzero 1 Crt (word M) lo hi
  · exact SuffixHelper93.rows_nonzero 2 Crt (word M) lo hi
  · exact SuffixHelper93.rows_nonzero 3 Crt (word M) lo hi
  · exact H4Helper93.rows_nonzero Crt (word M) (by omega) hi

private theorem fits (k : Fin 5) {h : ℕ} (lo : 2412 ≤ h) (hi : h ≤ 2669) :
    helperW k h + 2*h*helperReserve k < (helperShape k).m * 179506 := by
  fin_cases k
  · exact SuffixHelper93.mark_cutoff 0 lo hi
  · exact SuffixHelper93.mark_cutoff 1 lo hi
  · exact SuffixHelper93.mark_cutoff 2 lo hi
  · exact SuffixHelper93.mark_cutoff 3 lo hi
  · exact H4Helper93.mark_cutoff (by omega) hi

structure Rows (F : Family M Γ) (Crt : CRTLift D) where
  source : Ext → Jet
  raw_ne : ∀ i, source i ≠ 0
  raw_axis : ∀ i k, (axisRowMap k (source i)).degreeOf 0 ≤ WideFreeSuffix93.axBox i k
  raw_contact : ∀ i z, z ∈ Γ →
    Native (RingHom.ker (jetMarkHom (M.label z) (F.scalar z))) (order i) (source i)
  slot : ∀ k : Fin 5, Prepared source shape copies (Space Crt k) (helperShape k)
  helper_caps : ∀ k Q, Q ∈ Space Crt k → RowCaps Q (helperShape k)
  helper_contact : ∀ k z, z ∈ Γ → ∀ Q ∈ Space Crt k,
    Native (RingHom.ker (jetMarkHom (M.label z) (F.scalar z))) (helperOrder k) Q

theorem exists_rows (F : Family M Γ) (Crt : CRTLift D)
    (lo : 2412 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2669)
    (safe : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Nonempty (Rows F Crt) := by
  choose P inside nz using WideFreeSuffix93.rows Crt (word M) lo hi
  have ev (i : Ext) : P i ∈ evaluated Crt (word M) (shape i) (WideFreeSuffix93.cutoff i M.overhead.toNat) :=
    KoalaRect.rectEvaluated_le Crt (word M) _ _ _ (inside i)
  have caps (k : Fin 5) (Q : Jet) (mem : Q ∈ Space Crt k) : RowCaps Q (helperShape k) :=
    evaluated_shape Crt (word M) (KoalaRect.rectEvaluated_le Crt (word M) _ _ _ mem)
  have pk (k : Fin 5) : Nonempty (Prepared P shape copies (Space Crt k) (helperShape k)) := by
    apply Lower6960.PrefixRows.prepare P shape copies (Space Crt k) (helperShape k) nz
      (fun i => evaluated_shape Crt (word M) (ev i))
      (nzSpace k Crt lo hi) (caps k)
    intro G H g h cop
    fin_cases k
    · exact SuffixHelper93.not_two 0 Crt (word M) lo hi g.1 h.1 cop g.2.1 h.2.1 g.2.2.1 h.2.2.1 g.2.2.2 h.2.2.2
    · exact SuffixHelper93.not_two 1 Crt (word M) lo hi g.1 h.1 cop g.2.1 h.2.1 g.2.2.1 h.2.2.1 g.2.2.2 h.2.2.2
    · exact SuffixHelper93.not_two 2 Crt (word M) lo hi g.1 h.1 cop g.2.1 h.2.1 g.2.2.1 h.2.2.1 g.2.2.2 h.2.2.2
    · exact SuffixHelper93.not_two 3 Crt (word M) lo hi g.1 h.1 cop g.2.1 h.2.1 g.2.2.1 h.2.2.1 g.2.2.2 h.2.2.2
    · exact H4Helper93.not_two Crt (word M) (by omega) hi g.1 h.1 cop g.2.1 h.2.1 g.2.2.1 h.2.2.1 g.2.2.2 h.2.2.2
  refine ⟨⟨P,nz,(fun i k => Wide.axis_cap86 Crt (word M) (inside i) k),?_ ,
    fun k => Classical.choice (pk k),caps,?_⟩⟩
  · exact fun i z mem => contact_at_mark F Crt safe res (ev i) (WideFreeSuffix93.mark_cutoff i lo hi) z mem
  · intro k z hz Q mem
    exact contact_at_mark F Crt safe res (KoalaRect.rectEvaluated_le Crt (word M) _ _ _ mem)
      (fits k lo hi) z hz

abbrev Rows.exception (R : Rows F Crt) (k : Fin 5) : Jet := (R.slot k).exception
abbrev Rows.free (R : Rows F Crt) (i : Ext) : Jet := (R.slot (helperIndex i)).free i
abbrev Rows.helper (R : Rows F Crt) (k : Fin 5) : Jet := (R.slot k).helper
abbrev Rows.moving (R : Rows F Crt) (i : Ext) : Jet := R.helper (helperIndex i) ^ copies i

def Rows.marks (R : Rows F Crt) : Finset K :=
  Γ.filter (fun z => ∀ k, k ≠ 0 → jetAt (R.exception k) (M.label z) (F.scalar z) ≠ 0)

theorem Rows.free_axis (R : Rows F Crt) (i : Ext) (k : Fin 2) :
    (axisRowMap k (R.free i)).degreeOf 0 ≤ WideFreeSuffix93.axBox i k := by
  obtain ⟨n, eq⟩ := (R.slot (helperIndex i)).stripped i
  have divides : R.free i ∣ R.source i := ⟨(R.exception (helperIndex i)) ^ n, eq.trans (mul_comm _ _)⟩
  exact axisRowMap_deg0_dvd divides (R.raw_ne i) (R.raw_axis i k)

theorem Rows.contact (R : Rows F Crt) (i : Ext) {z : K} (hz : z ∈ R.marks) :
    Native (RingHom.ker (jetMarkHom (M.label z) (F.scalar z))) (order i) (R.free i) ∧
    Native (RingHom.ker (jetMarkHom (M.label z) (F.scalar z))) (order i) (R.moving i) := by
  obtain ⟨mem,regular⟩ := mem_filter.mp hz
  exact (R.slot (helperIndex i)).contacts i _ (RingHom.ker_isPrime _) (by
    intro h
    exact regular (helperIndex i) (helper_active i)
      (by simpa only [K1_14_2.eval_toJet] using RingHom.mem_ker.mp h))
    (order i) (helperOrder (helperIndex i)) (copies_fit i) (R.raw_contact i z mem)
    (R.helper_contact (helperIndex i) z mem)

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

theorem Rows.axis_limit (R : Rows F Crt) {S : Finset (Ideal Ambient)}
    (lo : 2412 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2669)
    (res : ∀ J ∈ S, Layer89.Tier93.Dir.Reserve Crt (word M) H4Helper93.bank.shape J)
    (fixed : FixedPart (R.free (.inr 1)) (shape (.inr 1)))
    (live : ∀ J ∈ S, Active J ∧ dual J)
    (clean : ∀ J ∈ S, ¬ fixedOn fixed.equation J)
    (compat : ∀ J ∈ S, chainCompatible (R.free (.inr 1)) (R.free (.inr 1)) J)
    (left : ∀ J ∈ S, orderOn J (R.free (.inr 1)) 222)
    (right : ∀ J ∈ S, orderOn J (R.helper 4) 59) :
    (∑ J ∈ S, axisLength 1 J) ≤ 4191 := by
  have mem := (R.slot 4).helper_mem
  have fit : Layer89.Ax.Fit (R.helper 4) H4Apply93.helperSide 1 :=
    axisRowMap_caps 1 _ (fun a b => KoalaRect.rectEvaluated_axis Crt (word M) mem a b 1)
      ((rowCaps_iff ..).mp (R.helper_caps 4 _ mem)).2.1
  let s := R.slot 4
  exact H4Apply93.axis_222 (by omega) hi res (s.free_ne (.inr 1)) (s.free_caps (.inr 1))
    fixed live clean compat (R.free_axis (.inr 1) 1) fit
    (Layer89.lower_moving (s.no_moving (.inr 1)) (copies_pos _)) left right

#print axioms exists_rows
#print axioms Rows.contact
#print axioms Rows.pass_or_cut
#print axioms Rows.axis_limit
end
end Koala6978.Band78A1.SuffixRows93
