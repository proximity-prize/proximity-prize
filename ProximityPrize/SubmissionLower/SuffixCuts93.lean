/- Adapted for Koala6993 (A = 179506, window 2412..2669) from the 69.92
   middle-window suffix proof (Codex GPT-6 math/integration lanes) and
   gunjoh001's Apache-2.0 sources (8991a39f, d4cc60c3, e02d44a6, c11d6c77). -/
import ProximityPrize.SubmissionLower.SuffixStages93

/-!
Survival in the second-window history, with a proper marked cutter at every
exit. The filtration uses the same cut geometry as gunjoh001's Apache-2.0
submission 8991a39f-a753-47cb-aeb3-6ecbe7f1583e at the revised agreement.
-/
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 21000
set_option backward.isDefEq.respectTransparency false

namespace Koala6978.Band78A1.SuffixRows93
noncomputable section

open Finset Polynomial
open K1 (I K p)
open K1_14 (Jet Shape jetAt)
open K1_14_1 (CRTLift PoleData MarkResidues nodeL evaluated evaluated_shape)
open K1_14_2 (Ambient toJet jetMarkHom)
open K1_14_2_2 (RowCaps Active dual orderOn sectionDegree)
open K1_14_2_2R (chainCompatible)
open K1_14_3 (Surface Parent)
open Lower6960.DifferentialContact (Native)
open H4Late93 (Model Family word OnMark contact_at_mark)
open Lower6960.HelperPrefix (dual_order_of_tests)
open Lower6960.HelperSource (cutoffCount)
open Lower6960.PrefixStage (failed_contact)
open Research6966.TerminalBanks (inside)
open WideData (Ext)
open scoped Classical

variable {u : P1.Words} {deleted : Finset I} {M : Model u deleted} {Γ : Finset K}
  {F : Family M Γ} {D : PoleData M.overhead.toNat} {Crt : CRTLift D}

def Rows.Cut (R : Rows F Crt) (J : Ideal Ambient) (s : Shape) : Prop :=
  ∃ C : Jet, RowCaps C s ∧ toJet C ∉ J ∧
    ∀ z ∈ R.marks, OnMark F J z → jetAt C (M.label z) (F.scalar z) = 0

def Rows.Reserve (R : Rows F Crt) (i : Ext) (J : Ideal Ambient) : Prop :=
  ∀ r : ℕ, 0 < r → r ≤ (helperShape (helperIndex i)).J →
    ∀ Q ∈ evaluated Crt (word M) (helperShape (helperIndex i))
      (cutoffCount (helperShape (helperIndex i)) 179506 M.overhead.toNat (r-1) - 1), orderOn J Q r

def Rows.Extra (R : Rows F Crt) (i : Ext) (J : Ideal Ambient) : Prop :=
  orderOn J (R.helper (helperIndex i)) (helperOrder (helperIndex i)) ∧
  chainCompatible (R.free i) (R.free i) J ∧ R.Reserve i J

theorem Rows.extra_or_cut (R : Rows F Crt) (i : Ext) {J : Ideal Ambient}
    (hi : M.overhead.toNat ≤ 2669)
    (safe : ∀ j k, (D.block j).eval (nodeL k) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z))
    (act : Active J) (du : dual J) :
    R.Extra i J ∨ R.Cut J (shape i) ∨ R.Cut J (helperShape (helperIndex i)) := by
  let k := helperIndex i
  let slot := R.slot k
  have js : (helperShape k).J < p := by exact (show ∀ k : Fin 5, (helperShape k).J < p from by intro a; fin_cases a <;> decide) k
  have hs : helperReserve k < p := by exact (show ∀ k : Fin 5, helperReserve k < p from by intro a; fin_cases a <;> decide) k
  have early : 2 * 2669 * (helperShape k).J < (helperShape k).m * 179506 := by
    exact (show ∀ k : Fin 5, 2 * 2669 * (helperShape k).J < (helperShape k).m * 179506 from by intro a; fin_cases a <;> decide) k
  by_cases helper : Native J (helperOrder k) slot.helper
  · by_cases compat : chainCompatible (R.free i) (R.free i) J
    · by_cases reserves : R.Reserve i J
      · exact Or.inl ⟨dual_order_of_tests act du slot.helper (helperReserve k) hs
          (fun w hw => helper w (Nat.lt_succ_of_le hw)),compat,reserves⟩
      · unfold Rows.Reserve at reserves
        push Not at reserves
        obtain ⟨r,rpos,rb,Q,hQ,notOrder⟩ := reserves
        cases r with
        | zero => omega
        | succ r =>
          have rn : ¬ Native J (r+1) Q := fun nat => notOrder
            (dual_order_of_tests act du Q r (Nat.lt_of_succ_le (rb.trans js.le)) (fun w hw => nat w (Nat.lt_succ_of_le hw)))
          change Q ∈ evaluated Crt (word M) (helperShape k)
            (cutoffCount (helperShape k) 179506 M.overhead.toNat r - 1) at hQ
          obtain ⟨C,cap,notIn,zero⟩ := failed_contact (evaluated_shape Crt (word M) hQ) rn
          have width : cutoffCount (helperShape k) 179506 M.overhead.toNat r - 1 +
              2 * M.overhead.toNat * r < (helperShape k).m * 179506 := by
            have bound := (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hi) ((Nat.le_succ r).trans rb)).trans_lt early
            change (helperShape k).m * 179506 - 2 * M.overhead.toNat * r - 1 +
              2 * M.overhead.toNat * r < (helperShape k).m * 179506
            omega
          exact Or.inr (Or.inr ⟨C,cap,notIn,fun z hz _ =>
            zero _ _ (contact_at_mark F Crt safe res hQ width z (mem_filter.mp hz).1)⟩)
    · unfold chainCompatible at compat
      push Not at compat
      obtain ⟨f,_,_,div,_,mem,g,a,split,proper⟩ := compat
      refine Or.inr (Or.inl ⟨K1_14_3R.chainCutter g,
        K1_14_3R.chainCutter_caps_of_dvd (slot.free_ne i) (slot.free_caps i) (slope_pos i) div split,
        proper,?_⟩)
      intro z _ on
      apply K1_14_3R.chainCutter_zero split
      simpa only [K1_14_2.eval_toJet,jetAt,eval₂_C,coe_eval₂RingHom,K1_14.atMark] using
        RingHom.mem_ker.mp (on mem)
  · have hp : ¬ Native J (helperReserve k + 1) slot.helper := helper
    obtain ⟨C,cap,notIn,zero⟩ := failed_contact (R.helper_caps k _ slot.helper_mem) hp
    exact Or.inr (Or.inr ⟨C,cap,notIn,fun z hz _ =>
      zero _ _ (R.helper_contact k z (mem_filter.mp hz).1 _ slot.helper_mem)⟩)

def needExtra (i : Fin 25) : Prop :=
  i.val ∈ [8,11,20,21] ∨ i = 6 ∨ 22 ≤ i.val

def lateIndex (k : Fin 3) : Fin 25 := ⟨22+k.val,by have := k.isLt; omega⟩

def Rows.AxPass (R : Rows F Crt) (k : Fin 2) (J : Ideal Ambient) : Prop :=
  R.Passes (.inr k) J ∧ R.Extra (.inr k) J

def Rows.StagePass (R : Rows F Crt) (i : Fin 25) (J : Ideal Ambient) : Prop :=
  R.Passes (.inl i) J ∧ (needExtra i → R.Extra (.inl i) J) ∧
  (i = 24 → ∀ k, R.AxPass k J)

inductive StageShape (i : Fin 25) : Shape → Prop
  | free : StageShape i (shape (.inl i))
  | helper : StageShape i (helperShape (helperIndex (.inl i)))
  | axis (k : Fin 2) (eq : i = 24) : StageShape i (shape (.inr k))

private theorem Rows.axis_or_cut (R : Rows F Crt) (k : Fin 2) {J : Ideal Ambient}
    (hi : M.overhead.toNat ≤ 2669)
    (safe : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z))
    (act : Active J) (du : dual J) :
    R.AxPass k J ∨ R.Cut J (shape (.inr k)) ∨ R.Cut J (helperShape 4) := by
  rcases R.pass_or_cut (.inr k) act du with pass | ⟨C,c,n,z⟩
  · rcases R.extra_or_cut (.inr k) hi safe res act du with extra | cut | cut
    · exact Or.inl ⟨pass,extra⟩
    · exact Or.inr (Or.inl cut)
    · exact Or.inr (Or.inr cut)
  · exact Or.inr (c.elim (fun cc => Or.inl ⟨C,cc,n,z⟩) (fun cc => Or.inr ⟨C,cc,n,z⟩))

theorem Rows.stage_or_cut (R : Rows F Crt) (i : Fin 25) {J : Ideal Ambient}
    (lo : 2412 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2669)
    (safe : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z))
    (act : Active J) (du : dual J) (clean : R.Clean J) :
    R.StagePass i J ∨ ∃ s, StageShape i s ∧ R.Cut J s := by
  rcases R.pass_or_cut (.inl i) act du with pass | ⟨C,cap,out,zero⟩
  swap
  · rcases cap with c | c
    · exact Or.inr ⟨_,StageShape.free,⟨C,c,out,zero⟩⟩
    · exact Or.inr ⟨_,StageShape.helper,⟨C,c,out,zero⟩⟩
  have addon : (needExtra i → R.Extra (.inl i) J) ∨ ∃ s, StageShape i s ∧ R.Cut J s := by
    by_cases need : needExtra i
    · rcases R.extra_or_cut (.inl i) hi safe res act du with extra | cut | cut
      · exact Or.inl (fun _ => extra)
      · exact Or.inr ⟨_,StageShape.free,cut⟩
      · exact Or.inr ⟨_,StageShape.helper,cut⟩
    · exact Or.inl (fun h => (need h).elim)
  rcases addon with extra | cut
  swap
  · exact Or.inr cut
  by_cases last : i = 24
  · subst i
    by_cases yes : ∀ k, R.AxPass k J
    · exact Or.inl ⟨pass,extra,fun _ => yes⟩
    · push Not at yes
      obtain ⟨k,no⟩ := yes
      rcases (R.axis_or_cut k hi safe res act du).resolve_left no with cut | cut
      · exact Or.inr ⟨_,StageShape.axis k rfl,cut⟩
      · exact Or.inr ⟨_,StageShape.helper,cut⟩
  · exact Or.inl ⟨pass,extra,fun h => (last h).elim⟩

-- At each late payment either clip the entering parent cap or use the
-- alternative cutter charged at the full entering cap of the same stage.
theorem Rows.late_or_cut (R : Rows F Crt) (k : Fin 3) {J : Ideal Ambient}
    (lo : 2412 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2669)
    (safe : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z))
    (act : Active J) (du : dual J) (clean : R.Clean J)
    (stage : R.StagePass (lateIndex k) J) :
    sectionDegree J 0 ≤ H4Late93.stageCap k ∨ R.Cut J (H4Late93.auxiliary k).shape := by
  let j := lateIndex k
  let e : Ext := .inl j
  let slot := R.slot (helperIndex e)
  have ex := stage.2.1 (Or.inr (Or.inr (by change 22 ≤ 22 + k.val; omega)))
  have moving : movingShape e = H4Late93.movingShape k := by
    exact (show ∀ a : Fin 3, movingShape (.inl (lateIndex a)) = H4Late93.movingShape a from by
      intro a; fin_cases a <;> rfl) k
  have cp : RowCaps (R.moving e) (H4Late93.movingShape k) :=
    moving ▸ slot.moving_caps e

  have h : sectionDegree J 0 ≤ H4Late93.stageCap k ∨ H4Late93.Cut F J (H4Late93.auxiliary k).shape := by
    fin_cases k
    · exact H4Late93.holds2412 (F := F) (Crt := Crt) 0 (by omega) hi safe res act du
        (slot.free_ne e) (pow_ne_zero _ slot.helper_ne) (slot.free_caps e) cp
        (R.fixedFree e) (clean.1 e) (slot.no_moving e) ex.2.1 stage.1.1 stage.1.2.1
    · exact H4Late93.holds2412 (F := F) (Crt := Crt) 1 (by omega) hi safe res act du
        (slot.free_ne e) (pow_ne_zero _ slot.helper_ne) (slot.free_caps e) cp
        (R.fixedFree e) (clean.1 e) (slot.no_moving e) ex.2.1 stage.1.1 stage.1.2.1
    · exact H4Late93.holds2412 (F := F) (Crt := Crt) 2 (by omega) hi safe res act du
        (slot.free_ne e) (pow_ne_zero _ slot.helper_ne) (slot.free_caps e) cp
        (R.fixedFree e) (clean.1 e) (slot.no_moving e) ex.2.1 stage.1.1 stage.1.2.1
  exact h.imp_right (fun ⟨C,cap,out,zero⟩ => ⟨C,cap,out,fun z hz => zero z (mem_filter.mp hz).1⟩)

abbrev terminalShape : Shape := ⟨2978,4145,900,460000⟩

private theorem zero_of_contact {z : K} {S : (Polynomial K)} {P : Jet} {r : ℕ}
    (contact : Native (RingHom.ker (jetMarkHom z S)) (r+1) P) : jetAt P z S=0 := by
  have test := contact [] (by simp)
  change toJet P∈RingHom.ker (jetMarkHom z S) at test
  rwa [RingHom.mem_ker,K1_14_2.eval_toJet] at test

def Rows.TerminalPass (R : Rows F Crt) (J : Ideal Ambient) : Prop :=
  ∀ s : Shape, inside s terminalShape →
    ∀ Q ∈ evaluated Crt (word M) s (s.m * 179506 - 1), toJet Q ∈ J

theorem Rows.terminal_cut (R : Rows F Crt) {J : Ideal Ambient}
    (safe : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z))
    (fail : ¬ R.TerminalPass J) : R.Cut J terminalShape := by
  unfold Rows.TerminalPass at fail
  push Not at fail
  obtain ⟨s,⟨sm,sb,sj,su⟩,Q,mem,nQ⟩ := fail
  have zero (z : K) (hz : z ∈ R.marks) :
      jetAt Q (M.label z) (F.scalar z) = 0 := by
    apply zero_of_contact
    exact contact_at_mark F Crt safe res (r := 0) mem (by
      rw [mul_zero,add_zero]
      exact Nat.sub_lt (Nat.mul_pos sm (by decide)) (by decide)) z (mem_filter.mp hz).1
  exact ⟨Q,(fun j i nz => let h := evaluated_shape Crt (word M) mem j i nz
      ⟨h.1.trans sb,h.2.1.trans sj,h.2.2.trans su⟩),nQ,fun z hz _ => zero z hz⟩

#print axioms Rows.stage_or_cut
#print axioms Rows.late_or_cut
#print axioms Rows.terminal_cut
end
end Koala6978.Band78A1.SuffixRows93
