import ProximityPrize.SubmissionLower.AxisReach89
import ProximityPrize.SubmissionLower.Spread90
import ProximityPrize.SubmissionLower.CatalogueBase86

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
open Far6969RescueGeometry (Model Family)
open JointLedger (Book)
open Koala6978.Band78.PacketS2 (Packet)
open Koala6978.Band78.OrdinaryBoundsS2 (Source)
open Koala6978.Band78.OrdinaryCellS2 (Row)
open Koala6978.Band78.OrdinaryRouteS2 (Context Done Tail plain power_rect_bank join)
open Koala6978.Band78.OrdinaryCompleteS2 (pricesS2 count_small_s2 )

open Koala6978.Mid80.OrdSources
open Koala6978.Mid80
open scoped Classical

open AxisWitness89

theorem count_catalogue (law : ThinLaw89) {m : Book} {mWidY g : ℕ} (valid : Catalogue m mWidY g)
    (small : pricesS2 target m mWidY 33 = true)
    (dual : dual89 m mWidY target)
    (gBound : g≤900) (char : 73 * m.seedMass < p)
    {u del} {M : Model u del} {Γ} (F : Family M Γ) {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Packet F Crt env m.fee m.ordinateCredit m.seedCredit g m.seedMass mWidY)
    (loH : 2407 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2599)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) : Γ.card ≤ target := by
  have hi2733 : M.overhead.toNat ≤ 2823 := hiH.trans (by decide)
  by_cases tiny : P.projected.natDegree ≤ 33
  · exact count_small_s2 small (by decide) ((Nat.mul_le_mul_right _ (by decide)).trans_lt char) F Crt P hi2733 tiny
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
  have top := P.degree_cap.trans gBound
  by_cases gl45 : 45 ≤ P.projected.natDegree
  · have route47 : Γ.card ≤ target ∨
        ∃ G : Pade.Row K1_14_3.SeedField, G.primitive ∧ G.graphDegree ≤ 6 ∧
          Pade.Controls (G.map (algebraMap K1_14_3.SeedField Pade.Native.Sep))
            (Pade.Native.sheets P.parents) 18 ∧
          (G.graphDegree = 2 → Pade.Controls (G.map (algebraMap K1_14_3.SeedField Pade.Native.Sep))
            (Pade.Native.sheets P.parents) 15) := by
      by_cases gl47 : 47 ≤ P.projected.natDegree
      · obtain ⟨G, gp, cap, ctrl⟩ := Spread45.classify45 loH hiH Crt
          (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project gl47
        refine Or.inr ⟨G, gp, cap, ctrl, ?_⟩
        intro ha
        exact Spread90.narrow_46_2 loH hiH Crt (Far6969RescueGeometry.word M) P.parents
          nonempty P.geo P.terminal project (by omega) gp ha ctrl
      rcases narrow89 law dual F Crt P loH hiH project large (by omega) with done|⟨G,gp,cap,ctrl⟩
      · exact Or.inl done
      exact Or.inr ⟨G,gp,by omega,fun s v hs => (ctrl s v hs).trans (by omega),
        fun ha s v hs => (ctrl s v hs).trans (by omega)⟩
    rcases route47 with done|⟨G,gp,cap,ctrl,ctrl2⟩
    · exact done
    obtain ⟨N⟩ := PadeNativeQuotient.exists_native gp
    obtain ⟨physical⟩ := HelperPhysicalModel.exists_model Crt (NativeWitnessBank.irreducible N gp)
      (by rw [NativeGraphMarks.slope_degree N gp]; decide)
    have positive : 0 < G.graphDegree := by
      unfold Pade.Row.graphDegree; exact (Nat.zero_lt_succ _).trans_le (le_max_left ..)
    by_cases ha : G.graphDegree=1
    · skip
      by_cases cur45 : 45 ≤ P.projected.natDegree
      · let x : Context env 2407 2599 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          18, ctrl, by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p45_1 x ⟨(show 45 ≤ P.projected.natDegree by omega), (show P.projected.natDegree ≤ 900 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      omega
    by_cases ha : G.graphDegree=2
    · skip
      by_cases cur45 : 45 ≤ P.projected.natDegree
      · let x : Context env 2407 2599 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          15, (ctrl2 ha), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p45_2 x ⟨(show 45 ≤ P.projected.natDegree by omega), (show P.projected.natDegree ≤ 900 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      omega
    by_cases ha : G.graphDegree=3
    · skip
      by_cases cur45 : 45 ≤ P.projected.natDegree
      · let x : Context env 2407 2599 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          12, (Spread90.narrow_45_3 loH hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha ctrl), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p45_3 x ⟨(show 45 ≤ P.projected.natDegree by omega), (show P.projected.natDegree ≤ 900 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      omega
    by_cases ha : G.graphDegree=4
    · skip
      by_cases cur70 : 70 ≤ P.projected.natDegree
      · let x : Context env 2407 2599 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          8, (Spread90.narrow_70_4 loH hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha ctrl), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p70_4 x ⟨(show 70 ≤ P.projected.natDegree by omega), (show P.projected.natDegree ≤ 900 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      by_cases cur58 : 58 ≤ P.projected.natDegree
      · let x : Context env 2407 2599 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          9, (Spread90.narrow_48_4 loH hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha ctrl), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p58_4 x ⟨(show 58 ≤ P.projected.natDegree by omega), (show P.projected.natDegree ≤ 69 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      by_cases cur48 : 48 ≤ P.projected.natDegree
      · let x : Context env 2407 2599 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          9, (Spread90.narrow_48_4 loH hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha ctrl), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p45_4 x ⟨(show 45 ≤ P.projected.natDegree by omega), (show P.projected.natDegree ≤ 57 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      by_cases cur45 : 45 ≤ P.projected.natDegree
      · let x : Context env 2407 2599 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          10, (Spread90.narrow_45_4 loH hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha ctrl), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p45_4_6 x ⟨(show 45 ≤ P.projected.natDegree by omega), (show P.projected.natDegree ≤ 47 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      omega
    by_cases ha : G.graphDegree=5
    · skip
      by_cases cur100 : 100 ≤ P.projected.natDegree
      · let x : Context env 2407 2599 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          6, (Spread90.narrow_62_5 loH hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha ctrl), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p100_5 x ⟨(show 100 ≤ P.projected.natDegree by omega), (show P.projected.natDegree ≤ 900 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      by_cases cur81 : 81 ≤ P.projected.natDegree
      · let x : Context env 2407 2599 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          6, (Spread90.narrow_62_5 loH hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha ctrl), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p81_5 x ⟨(show 81 ≤ P.projected.natDegree by omega), (show P.projected.natDegree ≤ 99 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      by_cases cur76 : 76 ≤ P.projected.natDegree
      · let x : Context env 2407 2599 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          6, (Spread90.narrow_62_5 loH hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha ctrl), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p76_5 x ⟨(show 76 ≤ P.projected.natDegree by omega), (show P.projected.natDegree ≤ 80 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      by_cases cur71 : 71 ≤ P.projected.natDegree
      · let x : Context env 2407 2599 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          6, (Spread90.narrow_62_5 loH hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha ctrl), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p71_5 x ⟨(show 71 ≤ P.projected.natDegree by omega), (show P.projected.natDegree ≤ 75 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      by_cases cur66 : 66 ≤ P.projected.natDegree
      · let x : Context env 2407 2599 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          6, (Spread90.narrow_62_5 loH hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha ctrl), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p66_5 x ⟨(show 66 ≤ P.projected.natDegree by omega), (show P.projected.natDegree ≤ 70 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      by_cases cur62 : 62 ≤ P.projected.natDegree
      · let x : Context env 2407 2599 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          6, (Spread90.narrow_62_5 loH hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha ctrl), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p58_5 x ⟨(show 58 ≤ P.projected.natDegree by omega), (show P.projected.natDegree ≤ 65 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      by_cases cur58 : 58 ≤ P.projected.natDegree
      · let x : Context env 2407 2599 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          7, (Spread90.narrow_58_5 loH hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha ctrl), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p58_5_2 x ⟨(show 58 ≤ P.projected.natDegree by omega), (show P.projected.natDegree ≤ 61 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      by_cases cur46 : 46 ≤ P.projected.natDegree
      · let x : Context env 2407 2599 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          8, (Spread90.narrow_46_5 loH hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha ctrl), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p45_5 x ⟨(show 45 ≤ P.projected.natDegree by omega), (show P.projected.natDegree ≤ 57 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      by_cases cur45 : 45 ≤ P.projected.natDegree
      · let x : Context env 2407 2599 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          9, (Spread90.narrow_45_5 loH hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha ctrl), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p45_5_4 x ⟨(show 45 ≤ P.projected.natDegree by omega), (show P.projected.natDegree ≤ 45 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      omega
    by_cases ha : G.graphDegree=6
    · skip
      by_cases end6 : 61 ≤ P.projected.natDegree
      · exact (Spread90.stop6 loH hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project end6 gp ha ctrl).elim
      by_cases cur58 : 58 ≤ P.projected.natDegree
      · let x : Context env 2407 2599 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          7, (Spread90.narrow_45_6 loH hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha ctrl), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p58_6_1 x ⟨(show 58 ≤ P.projected.natDegree by omega), (show P.projected.natDegree ≤ 60 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      by_cases cur45 : 45 ≤ P.projected.natDegree
      · let x : Context env 2407 2599 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          7, (Spread90.narrow_45_6 loH hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha ctrl), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p45_6 x ⟨(show 45 ≤ P.projected.natDegree by omega), (show P.projected.natDegree ≤ 57 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      omega
    omega
  rcases narrow89 law dual F Crt P loH hiH project large (by omega) with done|⟨G,gp,cap,ctrl⟩
  · exact done
  obtain ⟨N⟩ := PadeNativeQuotient.exists_native gp
  obtain ⟨physical⟩ := HelperPhysicalModel.exists_model Crt (NativeWitnessBank.irreducible N gp)
    (by rw [NativeGraphMarks.slope_degree N gp]; decide)
  have positive : 0 < G.graphDegree := by
    unfold Pade.Row.graphDegree; exact (Nat.zero_lt_succ _).trans_le (le_max_left ..)
  by_cases ha : G.graphDegree=1
  · skip
    by_cases cur42 : 42 ≤ P.projected.natDegree
    · let x : Context env 2407 2599 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        16, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p42_1 x ⟨cur42, (show P.projected.natDegree ≤ 44 by omega), rfl, ha, Nat.zero_le _, by simp⟩
    by_cases cur38 : 38 ≤ P.projected.natDegree
    · let x : Context env 2407 2599 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        13, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p38_1 x ⟨cur38, (show P.projected.natDegree ≤ 41 by omega), rfl, ha, Nat.zero_le _, by simp⟩
    by_cases cur34 : 34 ≤ P.projected.natDegree
    · let x : Context env 2407 2599 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        9, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p34_1 x ⟨cur34, (show P.projected.natDegree ≤ 37 by omega), rfl, ha, Nat.zero_le _, by simp⟩
    omega
  by_cases ha : G.graphDegree=2
  · skip
    by_cases cur42 : 42 ≤ P.projected.natDegree
    · let x : Context env 2407 2599 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        16, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p42_2 x ⟨cur42, (show P.projected.natDegree ≤ 44 by omega), rfl, ha, Nat.zero_le _, by simp⟩
    by_cases cur38 : 38 ≤ P.projected.natDegree
    · let x : Context env 2407 2599 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        13, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p38_2 x ⟨cur38, (show P.projected.natDegree ≤ 41 by omega), rfl, ha, Nat.zero_le _, by simp⟩
    by_cases cur34 : 34 ≤ P.projected.natDegree
    · let x : Context env 2407 2599 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        9, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p34_2 x ⟨cur34, (show P.projected.natDegree ≤ 37 by omega), rfl, ha, Nat.zero_le _, by simp⟩
    omega
  by_cases ha : G.graphDegree=3
  · skip
    by_cases cur42 : 42 ≤ P.projected.natDegree
    · let x : Context env 2407 2599 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        16, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p42_3 x ⟨cur42, (show P.projected.natDegree ≤ 44 by omega), rfl, ha, Nat.zero_le _, by simp⟩
    by_cases cur38 : 38 ≤ P.projected.natDegree
    · let x : Context env 2407 2599 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        13, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p38_3 x ⟨cur38, (show P.projected.natDegree ≤ 41 by omega), rfl, ha, Nat.zero_le _, by simp⟩
    by_cases cur34 : 34 ≤ P.projected.natDegree
    · let x : Context env 2407 2599 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        9, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p34_3 x ⟨cur34, (show P.projected.natDegree ≤ 37 by omega), rfl, ha, Nat.zero_le _, by simp⟩
    omega
  by_cases ha : G.graphDegree=4
  · skip
    by_cases cur42 : 42 ≤ P.projected.natDegree
    · let x : Context env 2407 2599 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        16, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p42_4 x ⟨cur42, (show P.projected.natDegree ≤ 44 by omega), rfl, ha, Nat.zero_le _, by simp⟩
    by_cases cur38 : 38 ≤ P.projected.natDegree
    · let x : Context env 2407 2599 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        13, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p38_4 x ⟨cur38, (show P.projected.natDegree ≤ 41 by omega), rfl, ha, Nat.zero_le _, by simp⟩
    by_cases cur34 : 34 ≤ P.projected.natDegree
    · let x : Context env 2407 2599 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        9, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p34_4 x ⟨cur34, (show P.projected.natDegree ≤ 37 by omega), rfl, ha, Nat.zero_le _, by simp⟩
    omega
  by_cases ha : G.graphDegree=5
  · skip
    by_cases cur42 : 42 ≤ P.projected.natDegree
    · let x : Context env 2407 2599 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        16, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p42_5 x ⟨cur42, (show P.projected.natDegree ≤ 44 by omega), rfl, ha, Nat.zero_le _, by simp⟩
    by_cases cur38 : 38 ≤ P.projected.natDegree
    · let x : Context env 2407 2599 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        13, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p38_5 x ⟨cur38, (show P.projected.natDegree ≤ 41 by omega), rfl, ha, Nat.zero_le _, by simp⟩
    by_cases cur34 : 34 ≤ P.projected.natDegree
    · let x : Context env 2407 2599 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        9, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p34_5 x ⟨cur34, (show P.projected.natDegree ≤ 37 by omega), rfl, ha, Nat.zero_le _, by simp⟩
    omega
  omega
end
end Koala6978.Mid80.Books
