import ProximityPrize.SubmissionLower.Band78A1_WideShrink

namespace Band78A1


/-!
# C18 - Theorem E ("root cut", generator §3) compiled

A parent that fails the moving test of a stage (`helper ^ copies` not native of order `reserve + 1`) fails the
weaker test of the ROOT (`helper` not native of order `helperReserve + 1`), because `native_power` turns root
nativity into nativity of the power (`copies_fit`).  The root is native at every mark (`HelperSlot.contact`), so
the cutter is a seed derivative of the root: its caps are `helperShape`, not `copies · helperShape`.

* `order_or_root_cut`   : generic form of `PrefixStage.order_or_cut` for a moving row `H ^ k`.
* `root_caps`           : `RowCaps (H ^ k) (timesShape k s) → RowCaps H s` (`power_caps` read backwards).
* `cutShapeE`           : `envelope (freeShape (i+1), helperShape (helperIdx (i+1)))`, terminal cut unchanged.
* `weightE_le`          : every weight of `cutShapeE` is `≤` the shipped one.
* `failed_cut_root`     : fork of `Rows.failed_cut`.
* `marked_cutter_root`  : fork of `Initial.marked_cutter` with `cutShapeE`.

Nothing shipped is modified; the shipped `Rows`, `Initial`, `Profile.Valid` are consumed as they are.
-/

set_option autoImplicit true
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace C18
noncomputable section

open Finset Polynomial
open _root_.Lower6960 _root_.Research6969 Research6966
open Koala6978.Band78A1.Helper5 (helperBank helperReserve)
open Koala6978.Band78A1.WideData
  (count bank freeShape reserve copies helperIdx copies_fit terminalShape reserve_small free_ode_guard)
open Koala6978.Band78A1.Wide (TerminalPass SurfacePass terminal_failure)
open K1 (I K p)
open K1_14 (L Shape Jet Seeds FX jetAt)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL)
open K1_14_2 (Ambient toJet jetMarkHom OnJet)
open K1_14_2_2 (RowCaps Active dual orderOn weight)
open K1_14_2_2R (chainCompatible)
open HelperPrefix (timesShape)
open Far6969RescueGeometry (Model Family word OnMark contact_at_mark zero_of_contact)
open HighCore82258_3 (envelope_caps)
open DifferentialContact (Native native_power)
open scoped Classical BigOperators
open Koala6978.Band78A1.WideShrink

/-- **Theorem E, generic form.**  `PrefixStage.order_or_cut` for a moving row that is a power `H ^ k`, with the
cutter taken from `P` or from the ROOT `H`.  `n` is the native order of the root at the marks. -/
theorem order_or_root_cut {J : Ideal Ambient} (active : Active J) (dualJ : dual J)
    {r n k : ℕ} (small : r < K1.p) (fit : r + 1 ≤ k * n)
    {P H : Jet} {s t : Shape}
    (cp : RowCaps P s) (ch : RowCaps H t) (np : P ≠ 0) (slope : 1 ≤ s.J) :
    (orderOn J P (r+1) ∧ orderOn J (H ^ k) (r+1) ∧ chainCompatible P (H ^ k) J) ∨
      ∃ C : Jet, (RowCaps C s ∨ RowCaps C t) ∧ toJet C ∉ J ∧
        ∀ z S, OnJet J z S →
          Native (RingHom.ker (jetMarkHom z S)) (r+1) P →
          Native (RingHom.ker (jetMarkHom z S)) n H → jetAt C z S = 0 := by
  classical
  by_cases p : Native J (r+1) P
  · by_cases q : Native J n H
    · have qk : Native J (r+1) (H ^ k) := native_power q fit
      by_cases compat : chainCompatible P (H ^ k) J
      · exact Or.inl ⟨HelperPrefix.dual_order_of_tests active dualJ P r small
            (fun w hw => p w (Nat.lt_succ_of_le hw)),
          HelperPrefix.dual_order_of_tests active dualJ (H ^ k) r small
            (fun w hw => qk w (Nat.lt_succ_of_le hw)), compat⟩
      · unfold chainCompatible at compat
        push Not at compat
        obtain ⟨f, _, _, divP, _, mem, g, a, clear, proper⟩ := compat
        refine Or.inr ⟨K1_14_3R.chainCutter g,
          Or.inl (K1_14_3R.chainCutter_caps_of_dvd np cp slope divP clear), proper, ?_⟩
        intro z S on _ _
        apply K1_14_3R.chainCutter_zero clear
        have hz := RingHom.mem_ker.mp (on mem)
        simpa only [K1_14_2.eval_toJet, jetAt, eval₂_C, coe_eval₂RingHom, K1_14.atMark] using hz
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := by
        rcases n with _ | m
        · exact absurd (fun w hw => absurd hw (Nat.not_lt_zero _)) q
        · exact ⟨m, rfl⟩
      obtain ⟨C, cap, out, zero⟩ := PrefixStage.failed_contact ch q
      exact Or.inr ⟨C, Or.inr cap, out, fun z S _ _ hq => zero z S hq⟩
  · obtain ⟨C, cap, out, zero⟩ := PrefixStage.failed_contact cp p
    exact Or.inr ⟨C, Or.inl cap, out, fun z S _ hp _ => zero z S hp⟩

/-- Caps of the root from the caps of a power (`PrefixRows.power_caps` read backwards). -/
theorem root_caps {H : Jet} {hs : Shape} (hn : H ≠ 0) {k : ℕ} (hk : 0 < k)
    (cap : RowCaps (H ^ k) (timesShape k hs)) : RowCaps H hs := by
  open K1_14_2_2_2_1 in
    obtain ⟨hb, hj, hu⟩ := (rowCaps_iff (H ^ k) (timesShape k hs)).mp cap
    apply (rowCaps_iff ..).mpr
    have b : jetDegree (H ^ k) = k * jetDegree H := P1_7_4_1.factorDegree_pow hn k 0
    have u : seedDegree (H ^ k) = k * seedDegree H := P1_7_4_1.factorDegree_pow hn k 2
    rw [b] at hb
    rw [u] at hu
    rw [natDegree_pow] at hj
    exact ⟨Nat.le_of_mul_le_mul_left hb hk, Nat.le_of_mul_le_mul_left hj hk,
      Nat.le_of_mul_le_mul_left hu hk⟩

theorem copies_pos (i : Fin 25) : 0 < copies i :=
  Nat.pos_of_ne_zero (fun h => by have := copies_fit i; rw [h, Nat.zero_mul] at this; omega)

/-! ### The root cut shape -/

/-- Stage with the ROOT helper shape in the moving slot. -/
def rootStage (prof : Profile) (i : Fin 25) : P1_7.Stage :=
  ⟨reserve i, bank i, ⟨prof.helperShape (helperIdx i), 0, 0⟩⟩

/-- Theorem E's cut shape: envelope of the next free shape and the next ROOT helper shape. -/
def cutShapeE (prof : Profile) (i : ℕ) : Shape :=
  if hi : i + 1 < 25 then Profile.withAxis ⟨i+1,hi⟩ (HighCore82258_3.envelope (rootStage prof ⟨i + 1, hi⟩)) else terminalShape

theorem cutShapeE_fit (prof : Profile) (i : ℕ) : (cutShapeE prof i).J ≤ (cutShapeE prof i).B := by
  unfold cutShapeE
  split
  · exact Nat.le_add_left _ _
  · decide

theorem weight_mono_of {s t : Shape} (hU : s.U ≤ t.U) (hJ : s.J ≤ t.J) (hD : s.B - s.J ≤ t.B - t.J)
    (hB : s.B ≤ t.B) (fee : Fin 3) (k : Fin 4) : weight s fee k ≤ weight t fee k := by
  fin_cases fee <;> fin_cases k <;>
    first | exact hU | exact hJ | exact hD | exact hB | exact Nat.zero_le _

/-- Every weight of the root cut is at most the shipped one: shipped certificates stay valid. -/
theorem weightE_le (prof : Profile) (i : ℕ) (fee : Fin 3) (k : Fin 4) :
    weight (cutShapeE prof i) fee k ≤ weight (prof.cutShape i) fee k := by
  unfold cutShapeE Profile.cutShape
  split
  · rename_i hi
    have hk : 0 < copies ⟨i + 1, hi⟩ := copies_pos _
    have eJ : (prof.helperShape (helperIdx ⟨i + 1, hi⟩)).J ≤
        copies ⟨i + 1, hi⟩ * (prof.helperShape (helperIdx ⟨i + 1, hi⟩)).J := Nat.le_mul_of_pos_left _ hk
    have eU : (prof.helperShape (helperIdx ⟨i + 1, hi⟩)).U ≤
        copies ⟨i + 1, hi⟩ * (prof.helperShape (helperIdx ⟨i + 1, hi⟩)).U := Nat.le_mul_of_pos_left _ hk
    have eD : (prof.helperShape (helperIdx ⟨i + 1, hi⟩)).B - (prof.helperShape (helperIdx ⟨i + 1, hi⟩)).J ≤
        copies ⟨i + 1, hi⟩ * (prof.helperShape (helperIdx ⟨i + 1, hi⟩)).B -
          copies ⟨i + 1, hi⟩ * (prof.helperShape (helperIdx ⟨i + 1, hi⟩)).J := by
      rw [← Nat.mul_sub]
      exact Nat.le_mul_of_pos_left _ hk
    have hJ := max_le_max (le_refl (freeShape ⟨i + 1, hi⟩).J) eJ
    have hU := max_le_max (le_refl (freeShape ⟨i + 1, hi⟩).U) eU
    have hD := max_le_max (le_refl ((freeShape ⟨i + 1, hi⟩).B - (freeShape ⟨i + 1, hi⟩).J)) eD
    refine weight_mono_of (max_le_max (le_refl _) hU) hJ ?_ (Nat.add_le_add hD hJ) fee k
    exact (Nat.le_of_eq (Nat.add_sub_cancel ..)).trans (hD.trans (Nat.le_of_eq (Nat.add_sub_cancel ..).symm))
  · exact Nat.le_refl _

/-! ### The band instance -/

/-- **Theorem E for the band** (fork of `Rows.failed_cut`): the cutter of a failing parent has the caps of the
free row or of the ROOT helper row. -/
theorem failed_cut_root {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows prof F Crt)
    (i : Fin 25) {J : Ideal Ambient} (active : Active J) (dualJ : dual J) (fail : ¬ R.Passes i J) :
    ∃ C : Jet, ((RowCaps C (freeShape i) ∨ RowCaps C (prof.helperShape (helperIdx i))) ∨ (i = 24 ∧ RowCaps C Profile.auxEnvelope)) ∧ toJet C ∉ J ∧
      ∀ γ ∈ R.marks, OnMark R.family J γ → jetAt C (M.label γ) (R.family.scalar γ) = 0 := by
  exact R.rootCut89 i active dualJ fail

/-- Fork of `Initial.marked_cutter` with the root cut shape.  The terminal branch is verbatim. -/
theorem marked_cutter_root {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} (ini : Initial R)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {i : ℕ} {J : Ideal Ambient} (hi : i < 25) (mem : J ∈ ini.lost i) :
    ∃ C : Jet, RowCaps C (cutShapeE prof i) ∧ toJet C ∉ J ∧
      ∀ γ ∈ R.marks, OnMark R.family J γ → jetAt C (M.label γ) (R.family.scalar γ) = 0 := by
  obtain ⟨prev, lost⟩ := mem_sdiff.mp mem
  rw [Initial.live, ite_eq_left hi] at prev
  by_cases hn : i + 1 < 25
  · let j : Fin 25 := ⟨i + 1, hn⟩
    have hf : ¬ R.Passes j J := by
      intro p
      apply lost
      rw [Initial.live, ite_eq_left hn]
      apply mem_filter.mpr
      refine ⟨(mem_filter.mp prev).1, ?_⟩
      intro z hz ht
      by_cases same : z.val = i + 1
      · exact (Fin.ext same : z = j) ▸ p
      · exact (mem_filter.mp prev).2 z hz (by omega)
    have geom := ini.kept_geom prev
    obtain ⟨C, cap, proper, zero⟩ := failed_cut_root R j geom.1 geom.2.1 hf
    refine ⟨C, ?_, proper, zero⟩
    rw [cutShapeE, dite_eq_left hn]
    rcases cap with cap | ⟨eq,haux⟩
    · apply Profile.axis_caps
      exact envelope_caps (s:=rootStage prof j) (free_ode_guard j).jb
        (Nat.le_of_mul_le_mul_left (R.valid.moving_ode_guard j).jb (copies_pos j)) cap
    · change RowCaps C (Profile.withAxis j (HighCore82258_3.envelope (rootStage prof j)))
      rw [eq]
      apply aux_envelope _ _ _ haux
      · change 5710 ≤ max (3580 - 795) ((prof.helperShape 4).B - (prof.helperShape 4).J) +
          max 795 (prof.helperShape 4).J
        rw [R.valid.aux_fit.1,R.valid.aux_fit.2]; decide
      · change 1255 ≤ max 795 (prof.helperShape 4).J
        rw [R.valid.aux_fit.2]; decide
      · exact le_max_left 335910 _
  · have eq : i = 24 := by omega
    subst i
    have hf : ¬ TerminalPass Crt (word M) J := fun p =>
      lost (mem_filter.mpr ⟨prev, p⟩)
    obtain ⟨s, C, sm, inside, cap, proper⟩ := terminal_failure Crt (word M) hf
    refine ⟨C, cap, proper, ?_⟩
    intro γ hγ _
    apply zero_of_contact (r := 0)
    exact contact_at_mark R.family Crt noPole
      (fun δ hd => residues δ (mem_filter.mp hd).1) inside
      (by simpa only [Nat.mul_zero, Nat.add_zero] using
        Nat.sub_lt (Nat.mul_pos sm (by decide : 0 < 179516)) (by decide : 0 < 1)) γ hγ

theorem marked_cutter_early {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} (ini : Initial R)
    {i : ℕ} {J : Ideal Ambient} (hi : i < 23) (mem : J ∈ ini.lost i) :
    let j:Fin 25 := ⟨i+1,by omega⟩
    ∃ C : Jet, (RowCaps C (freeShape j) ∨ RowCaps C (prof.helperShape (helperIdx j))) ∧ toJet C ∉ J ∧
      ∀ γ ∈ R.marks, OnMark R.family J γ → jetAt C (M.label γ) (R.family.scalar γ) = 0 := by
  have hn : i + 1 < 25 := by omega
  obtain ⟨prev, lost⟩ := mem_sdiff.mp mem
  rw [Initial.live, ite_eq_left (show i < 25 by omega)] at prev
  let j : Fin 25 := ⟨i + 1, hn⟩
  have hf : ¬ R.Passes j J := by
    intro p
    apply lost
    rw [Initial.live, ite_eq_left hn]
    apply mem_filter.mpr
    refine ⟨(mem_filter.mp prev).1, ?_⟩
    intro z hz ht
    by_cases same : z.val = i + 1
    · exact (Fin.ext same : z = j) ▸ p
    · exact (mem_filter.mp prev).2 z hz (by omega)
  have geom := ini.kept_geom prev
  obtain ⟨C, cap, proper, zero⟩ := failed_cut_root R j geom.1 geom.2.1 hf
  refine ⟨C,cap.resolve_right ?_,proper,zero⟩
  intro eq
  have y:=congrArg Fin.val eq.1
  change i+1 = 24 at y
  omega

end

end C18

end Band78A1

