import ProximityPrize.SubmissionLower.Mid80_Spread34
import ProximityPrize.SubmissionLower.Mid80_Spread38
import ProximityPrize.SubmissionLower.Mid80_Spread45
import ProximityPrize.SubmissionLower.Mid80_Spread52
import ProximityPrize.SubmissionLower.Mid80_Spread58
import ProximityPrize.SubmissionLower.Mid80_Spread64
import ProximityPrize.SubmissionLower.Mid80_OrdSources
import ProximityPrize.SubmissionLower.Mid80_Leaves
import ProximityPrize.SubmissionLower.Band94_OrdCoreRest

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 25000

namespace Koala6978.Mid80.Books
noncomputable section

open Finset Polynomial
open K1 (K I p)
open K1_14 (L Shape)
open K1_14_1 (PoleData CRTLift poleProduct MarkResidues)
open _root_.Lower6960 _root_.Research6969 Research6966
open Far6969RescueGeometry594 (Model Family)
open JointLedger (Book)
open Koala6978.Band78.PacketS2A (Packet)
open Koala6978.Band78.OrdinaryBoundsS2A (Source)
open Koala6978.Band78.OrdinaryCellS2A (Row)
open Koala6978.Band78.OrdinaryRouteS2A (Context Done Tail plain power_rect_bank join)
open Koala6978.Band78.OrdinaryCompleteS2A (pricesS2 count_small_s2)

open Koala6978.Mid80.OrdSources
open Koala6978.Mid80
open scoped Classical

structure Catalogue (m : Book) (mWidY g : ℕ) : Prop where
  grp34 : ∀ a : ℕ, 0 < a → a ≤ 7 → Tail env 2399 2500 target m mWidY g 34 37 15 a 0
  grp38 : ∀ a : ℕ, 0 < a → a ≤ 6 → Tail env 2399 2500 target m mWidY g 38 44 16 a 0
  grp45 : ∀ a : ℕ, 0 < a → a ≤ 5 → Tail env 2399 2500 target m mWidY g 45 51 17 a 0
  grp52 : ∀ a : ℕ, 0 < a → a ≤ 5 → Tail env 2399 2500 target m mWidY g 52 57 19 a 0
  grp58 : ∀ a : ℕ, 0 < a → a ≤ 5 → Tail env 2399 2500 target m mWidY g 58 63 20 a 0
  grp64 : ∀ a : ℕ, 0 < a → a ≤ 4 → Tail env 2399 2500 target m mWidY g 64 g 21 a 0

theorem count_catalogue {m : Book} {mWidY g : ℕ} (valid : Catalogue m mWidY g)
    (small : pricesS2 target m mWidY 33 = true) (char : 65 * m.seedMass < p)
    {u del} {M : Model u del} {Γ} (F : Family M Γ) {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Packet F Crt env m.fee m.ordinateCredit m.seedCredit g m.seedMass mWidY)
    (loH : 2399 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2500)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) : Γ.card ≤ target := by
  have hi2733 : M.overhead.toNat ≤ 2823 := hiH.trans (by decide)
  by_cases tiny : P.projected.natDegree ≤ 33
  · exact count_small_s2 small (by decide) char F Crt P hi2733 tiny
  have large : 34 ≤ P.projected.natDegree := by omega
  have project : K1_14_3.ProjectedProduct P.parents P.projected := by
    rcases P.project with actual | ⟨_, zero⟩
    · exact actual
    · rw [zero, natDegree_one] at large; omega
  have nonempty : P.parents.Nonempty := by
    by_contra empty
    have dvd := NativeOrdinateMass.divides_of_member (D := 1) project (fun q h => False.elim (empty ⟨q, h⟩))
    have zero := natDegree_le_of_dvd dvd (one_ne_zero : (1 : K1_14.Equation) ≠ 0)
    simp only [natDegree_one] at zero; omega
  by_cases gl64 : 64 ≤ P.projected.natDegree
  · obtain ⟨G, gp, cap, ctrl⟩ :=
      Spread64.classify64 (by omega) hiH Crt (Far6969RescueGeometry594.word M) P.parents nonempty P.geo P.terminal project (by omega)
    obtain ⟨N⟩ := PadeNativeQuotient.exists_native gp
    obtain ⟨physical⟩ := HelperPhysicalModel.exists_model Crt (NativeWitnessBank.irreducible N gp)
      (by rw [NativeGraphMarks.slope_degree N gp]; decide)
    let x : Context env 2399 2500 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
      21, ctrl, by decide, by decide, loH, hiH, noPole, res⟩
    have positive : 0 < G.graphDegree := by
      unfold Pade.Row.graphDegree; exact (Nat.zero_lt_succ _).trans_le (le_max_left ..)
    exact valid.grp64 G.graphDegree positive cap x ⟨(show 64 ≤ P.projected.natDegree by omega), P.degree_cap, rfl, rfl, Nat.zero_le _, by simp⟩
  by_cases gl58 : 58 ≤ P.projected.natDegree
  · obtain ⟨G, gp, cap, ctrl⟩ :=
      Spread58.classify58 (by omega) hiH Crt (Far6969RescueGeometry594.word M) P.parents nonempty P.geo P.terminal project (by omega)
    obtain ⟨N⟩ := PadeNativeQuotient.exists_native gp
    obtain ⟨physical⟩ := HelperPhysicalModel.exists_model Crt (NativeWitnessBank.irreducible N gp)
      (by rw [NativeGraphMarks.slope_degree N gp]; decide)
    let x : Context env 2399 2500 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
      20, ctrl, by decide, by decide, loH, hiH, noPole, res⟩
    have positive : 0 < G.graphDegree := by
      unfold Pade.Row.graphDegree; exact (Nat.zero_lt_succ _).trans_le (le_max_left ..)
    exact valid.grp58 G.graphDegree positive cap x ⟨(show 58 ≤ P.projected.natDegree by omega), (show P.projected.natDegree ≤ 63 by omega), rfl, rfl, Nat.zero_le _, by simp⟩
  by_cases gl52 : 52 ≤ P.projected.natDegree
  · obtain ⟨G, gp, cap, ctrl⟩ :=
      Spread52.classify52 (by omega) hiH Crt (Far6969RescueGeometry594.word M) P.parents nonempty P.geo P.terminal project (by omega)
    obtain ⟨N⟩ := PadeNativeQuotient.exists_native gp
    obtain ⟨physical⟩ := HelperPhysicalModel.exists_model Crt (NativeWitnessBank.irreducible N gp)
      (by rw [NativeGraphMarks.slope_degree N gp]; decide)
    let x : Context env 2399 2500 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
      19, ctrl, by decide, by decide, loH, hiH, noPole, res⟩
    have positive : 0 < G.graphDegree := by
      unfold Pade.Row.graphDegree; exact (Nat.zero_lt_succ _).trans_le (le_max_left ..)
    exact valid.grp52 G.graphDegree positive cap x ⟨(show 52 ≤ P.projected.natDegree by omega), (show P.projected.natDegree ≤ 57 by omega), rfl, rfl, Nat.zero_le _, by simp⟩
  by_cases gl45 : 45 ≤ P.projected.natDegree
  · obtain ⟨G, gp, cap, ctrl⟩ :=
      Spread45.classify45 (by omega) hiH Crt (Far6969RescueGeometry594.word M) P.parents nonempty P.geo P.terminal project (by omega)
    obtain ⟨N⟩ := PadeNativeQuotient.exists_native gp
    obtain ⟨physical⟩ := HelperPhysicalModel.exists_model Crt (NativeWitnessBank.irreducible N gp)
      (by rw [NativeGraphMarks.slope_degree N gp]; decide)
    let x : Context env 2399 2500 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
      17, ctrl, by decide, by decide, loH, hiH, noPole, res⟩
    have positive : 0 < G.graphDegree := by
      unfold Pade.Row.graphDegree; exact (Nat.zero_lt_succ _).trans_le (le_max_left ..)
    exact valid.grp45 G.graphDegree positive cap x ⟨(show 45 ≤ P.projected.natDegree by omega), (show P.projected.natDegree ≤ 51 by omega), rfl, rfl, Nat.zero_le _, by simp⟩
  by_cases gl38 : 38 ≤ P.projected.natDegree
  · obtain ⟨G, gp, cap, ctrl⟩ :=
      Spread38.classify38 (by omega) hiH Crt (Far6969RescueGeometry594.word M) P.parents nonempty P.geo P.terminal project (by omega)
    obtain ⟨N⟩ := PadeNativeQuotient.exists_native gp
    obtain ⟨physical⟩ := HelperPhysicalModel.exists_model Crt (NativeWitnessBank.irreducible N gp)
      (by rw [NativeGraphMarks.slope_degree N gp]; decide)
    let x : Context env 2399 2500 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
      16, ctrl, by decide, by decide, loH, hiH, noPole, res⟩
    have positive : 0 < G.graphDegree := by
      unfold Pade.Row.graphDegree; exact (Nat.zero_lt_succ _).trans_le (le_max_left ..)
    exact valid.grp38 G.graphDegree positive cap x ⟨(show 38 ≤ P.projected.natDegree by omega), (show P.projected.natDegree ≤ 44 by omega), rfl, rfl, Nat.zero_le _, by simp⟩
  · obtain ⟨G, gp, cap, ctrl⟩ :=
      Spread34.classify34 (by omega) hiH Crt (Far6969RescueGeometry594.word M) P.parents nonempty P.geo P.terminal project (by omega)
    obtain ⟨N⟩ := PadeNativeQuotient.exists_native gp
    obtain ⟨physical⟩ := HelperPhysicalModel.exists_model Crt (NativeWitnessBank.irreducible N gp)
      (by rw [NativeGraphMarks.slope_degree N gp]; decide)
    let x : Context env 2399 2500 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
      15, ctrl, by decide, by decide, loH, hiH, noPole, res⟩
    have positive : 0 < G.graphDegree := by
      unfold Pade.Row.graphDegree; exact (Nat.zero_lt_succ _).trans_le (le_max_left ..)
    exact valid.grp34 G.graphDegree positive cap x ⟨(show 34 ≤ P.projected.natDegree by omega), (show P.projected.natDegree ≤ 37 by omega), rfl, rfl, Nat.zero_le _, by simp⟩
end
end Koala6978.Mid80.Books
