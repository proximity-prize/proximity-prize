/- Adapted for Koala6993 (A = 179506, window 2412..2669) from the 69.92
   middle-window suffix proof (Codex GPT-6 math/integration lanes) and
   gunjoh001's Apache-2.0 sources (8991a39f, d4cc60c3, e02d44a6, c11d6c77). -/
import ProximityPrize.SubmissionLower.SuffixCuts93
import ProximityPrize.SubmissionLower.SuffixInitial93

/-!
Survival in the second-window history, with a proper marked cutter at every
exit. The filtration uses the same cut geometry as gunjoh001's Apache-2.0
submission 8991a39f-a753-47cb-aeb3-6ecbe7f1583e at the revised agreement.
-/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 21000
set_option backward.isDefEq.respectTransparency false

namespace Koala6978.Band78A1.SuffixRows93
noncomputable section

open Finset Polynomial
open K1 (I K p)
open K1_14 (Jet Shape jetAt)
open K1_14_1 (CRTLift PoleData MarkResidues nodeL evaluated evaluated_shape)
open K1_14_2 (Ambient toJet jetMarkHom)
open K1_14_2_2 (mass mass_mono RowCaps Active dual orderOn sectionDegree)
open K1_14_2_2R (chainCompatible)
open K1_14_3 (Surface Parent)
open Lower6960.DifferentialContact (Native)
open Koala6993.MidRescue (Model Family word OnMark OnSurface contact_at_mark zero_of_contact)
open Lower6960.HelperPrefix (dual_order_of_tests)
open Lower6960.HelperSource (cutoffCount)
open Lower6960.PrefixStage (failed_contact)
open P0_10R.Bridge (surfaceOf parent_of_dual)
open Research6966.TerminalBanks (inside)
open WideData (Ext)
open scoped Classical

variable {u : P1.Words} {deleted : Finset I} {M : Model u deleted} {Γ : Finset K}
  {F : Family M Γ} {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
variable {R : Rows F Crt}

def Rows.atParent (R : Rows F Crt) (J : Ideal Ambient) : Finset K :=
  R.marks.filter (OnMark F J)

def Initial.kept (ini : Initial R) (n : ℕ) : Finset (Ideal Ambient) :=
  ini.parents.filter (fun J => ∀ i : Fin 25, 0 < i.val → i.val ≤ n → R.StagePass i J)

def Initial.final (ini : Initial R) : Finset (Ideal Ambient) :=
  (ini.kept 24).filter R.TerminalPass

def Initial.live (ini : Initial R) (n : ℕ) : Finset (Ideal Ambient) :=
  if n < 25 then ini.kept n else ini.final

def Initial.lost (ini : Initial R) (n : ℕ) : Finset (Ideal Ambient) :=
  ini.live n \ ini.live (n+1)

theorem Initial.live_zero (ini : Initial R) : ini.live 0 = ini.parents := by
  simp [Initial.live,Initial.kept]
  intro _ _ i pos eq
  omega

theorem Initial.kept_anti (ini : Initial R) {m n : ℕ} (le : m ≤ n) :
    ini.kept n ⊆ ini.kept m := by
  intro J h
  obtain ⟨mem,pass⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨mem,fun i pos cap => pass i pos (cap.trans le)⟩

theorem Initial.lost_cut (ini : Initial R) {n : ℕ} (hn : n < 25) {J : Ideal Ambient}
    (lo : 2412 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2669)
    (safe : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z))
    (mem : J ∈ ini.lost n) :
    (∃ h : n+1 < 25, ∃ s, StageShape ⟨n+1,h⟩ s ∧ R.Cut J s) ∨
    (n = 24 ∧ R.Cut J terminalShape) := by
  obtain ⟨prev,out⟩ := mem_sdiff.mp mem
  rw [Initial.live,if_pos hn] at prev
  obtain ⟨parent,passed⟩ := mem_filter.mp prev
  obtain ⟨act,du,_,clean⟩ := ini.parent_geom J parent
  by_cases next : n+1 < 25
  · let i : Fin 25 := ⟨n+1,next⟩
    have fail : ¬ R.StagePass i J := by
      intro yes
      apply out
      rw [Initial.live,if_pos next]
      apply mem_filter.mpr
      refine ⟨parent,fun j pos le => ?_⟩
      by_cases before : j.val ≤ n
      · exact passed j pos before
      · obtain rfl : j = i := Fin.ext (by change j.val = n+1; omega)
        exact yes
    exact Or.inl ⟨next,(R.stage_or_cut i lo hi safe res act du clean).resolve_left fail⟩
  · have last : n = 24 := by omega
    have fail : ¬ R.TerminalPass J := by
      intro yes
      apply out
      rw [Initial.live,if_neg next]
      exact mem_filter.mpr ⟨last ▸ prev,yes⟩
    exact Or.inr ⟨last,R.terminal_cut safe res fail⟩

theorem Initial.retained_or_lost (ini : Initial R) {J : Ideal Ambient} (mem : J ∈ ini.parents) :
    J ∈ ini.final ∨ ∃ n < 25, J ∈ ini.lost n := by
  by_cases exit : ∃ n < 25, J ∈ ini.lost n
  · exact Or.inr exit
  · refine Or.inl ?_
    have alive : ∀ n ≤ 25, J ∈ ini.live n := by
      intro n hn
      induction n with
      | zero => exact ini.live_zero.symm ▸ mem
      | succ n ih =>
        by_contra outside
        exact exit ⟨n,by omega,mem_sdiff.mpr ⟨ih (by omega),outside⟩⟩
    simpa [Initial.live] using alive 25 le_rfl

theorem Initial.terminal_surfaces (ini : Initial R) :
    ∃ S : Finset Surface,
      (∀ q ∈ S, Parent q ∧ Research6966.TerminalBanks.Pass Crt (word M) 179506 terminalShape q) ∧
      (∀ q ∈ S, ∃ J ∈ ini.final, q.asIdeal = J.comap toJet) ∧
      ∀ z : K, (∃ J ∈ ini.final, OnMark F J z) → ∃ q ∈ S, OnSurface F q z := by
  let geom (J : ini.final) :=
    ini.parent_geom J (mem_filter.mp (mem_filter.mp J.property).1).1
  let surface (J : ini.final) := surfaceOf J.val (geom J).1.prime
  let S := ini.final.attach.image surface
  refine ⟨S,?_,?_,?_⟩
  · intro q hq
    obtain ⟨J,_,rfl⟩ := mem_image.mp hq
    have hJ := geom J
    exact ⟨parent_of_dual hJ.1 hJ.2.2.1 hJ.2.1,(mem_filter.mp J.property).2⟩
  · intro q hq
    obtain ⟨J,_,rfl⟩ := mem_image.mp hq
    exact ⟨J.val,J.property,rfl⟩
  · rintro z ⟨J,hJ,on⟩
    let q : ini.final := ⟨J,hJ⟩
    refine ⟨surface q,mem_image.mpr ⟨q,mem_attach _ _,rfl⟩,?_⟩
    intro P mem
    rw [← K1_14_2.eval_toJet]
    exact RingHom.mem_ker.mp (on mem)

theorem Initial.kept_geom (ini : Initial R) {n : ℕ} {J : Ideal Ambient} (mem : J ∈ ini.kept n) :
    Active J ∧ dual J ∧ J.height = 2 ∧ R.Clean J :=
  ini.parent_geom J (mem_filter.mp mem).1

theorem Initial.kept_pass (ini : Initial R) {n : ℕ} {J : Ideal Ambient} (mem : J ∈ ini.kept n)
    (i : Fin 25) (pos : 0 < i.val) (le : i.val ≤ n) : R.StagePass i J :=
  (mem_filter.mp mem).2 i pos le


def Initial.survivors (ini : Initial R) (i : Fin 25) := ini.kept i.val

theorem Initial.descending (ini : Initial R) : Antitone ini.survivors :=
  fun _ _ le => ini.kept_anti le

theorem Initial.ready (ini : Initial R) (i : Fin 25) (pos : 0 < i.val) :
    Ready R (ini.survivors i) i := by
  intro J mem
  obtain ⟨act,du,_,clean⟩ := ini.kept_geom mem
  exact ⟨act,du,clean,(ini.kept_pass mem i pos le_rfl).1⟩

theorem Initial.boosted (ini : Initial R) (i : Fin 25) (pos : 0 < i.val) (need : needExtra i) :
    Boosted R ini.survivors i :=
  ⟨ini.ready i pos, fun _ mem => (ini.kept_pass mem i pos le_rfl).2.1 need⟩

theorem Initial.history_bound (ini : Initial R) (lo : 2412 ≤ M.overhead.toNat)
    (hi : M.overhead.toNat ≤ 2669) (i : Fin 25) (k : Fin 4) :
    mass (ini.kept i.val) k ≤ SuffixTickets93.history i k := by
  refine all_history R lo hi ini.descending ?_ ?_ ?_ i k
  · intro j
    exact (mass_mono (show ini.survivors 0 ⊆ ini.rank ∪ ini.parents from
      (filter_subset _ _).trans subset_union_right) j).trans (ini.fits j)
  · intro n mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl <;> exact ini.ready _ (by decide)
  · intro n mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ini.boosted _ (by decide) (by unfold needExtra; decide)

#print axioms Initial.lost_cut
#print axioms Initial.terminal_surfaces
#print axioms Initial.history_bound
end
end Koala6978.Band78A1.SuffixRows93
