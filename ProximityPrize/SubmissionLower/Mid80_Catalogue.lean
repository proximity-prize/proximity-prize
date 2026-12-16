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
    (small : pricesS2 target m mWidY 32 = true)
    (dual : dual89 m mWidY target)
    (gBound : g≤900) (char : 73 * m.seedMass < p)
    {u del} {M : Model u del} {Γ} (F : Family M Γ) {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Packet F Crt env m.fee m.ordinateCredit m.seedCredit g m.seedMass mWidY)
    (loH : 2394 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2619)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) : Γ.card ≤ target := by
  have hi2733 : M.overhead.toNat ≤ 2823 := hiH.trans (by decide)
  by_cases tiny : P.projected.natDegree ≤ 32
  · exact count_small_s2 small (by decide) ((Nat.mul_le_mul_right _ (by decide)).trans_lt char) F Crt P hi2733 tiny
  have large : 33 ≤ P.projected.natDegree := by omega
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
  by_cases high : 55 ≤ P.projected.natDegree
  · obtain ⟨G,gp,cap,ctrl⟩ := Spread45.classify45 loH hiH Crt
      (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project high
    obtain ⟨N⟩ := PadeNativeQuotient.exists_native gp
    obtain ⟨physical⟩ := HelperPhysicalModel.exists_model Crt (NativeWitnessBank.irreducible N gp)
      (by rw [NativeGraphMarks.slope_degree N gp]; decide)
    have positive : 0 < G.graphDegree := by
      unfold Pade.Row.graphDegree; exact (Nat.zero_lt_succ _).trans_le (le_max_left ..)
    by_cases ha : G.graphDegree=1
    · by_cases cur55 : 55 ≤ P.projected.natDegree
      · let x : Context env 2394 2619 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          21, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p45_1 x ⟨(show 45 ≤ P.projected.natDegree by omega), (show P.projected.natDegree ≤ 900 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      omega
    by_cases ha : G.graphDegree=2
    · by_cases cur55 : 55 ≤ P.projected.natDegree
      · let x : Context env 2394 2619 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          18, (Spread90.narrow_55_2 loH hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha ctrl), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p51_2 x ⟨(show 51 ≤ P.projected.natDegree by omega), (show P.projected.natDegree ≤ 900 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      omega
    by_cases ha : G.graphDegree=3
    · by_cases cur59 : 59 ≤ P.projected.natDegree
      · let x : Context env 2394 2619 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          16, (Spread90.narrow_59_3 loH hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha ctrl), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p59_3 x ⟨(show 59 ≤ P.projected.natDegree by omega), (show P.projected.natDegree ≤ 900 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      by_cases cur55 : 55 ≤ P.projected.natDegree
      · let x : Context env 2394 2619 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          17, (Spread90.narrow_55_3 loH hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha ctrl), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p45_3 x ⟨(show 45 ≤ P.projected.natDegree by omega), (show P.projected.natDegree ≤ 58 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      omega
    by_cases ha : G.graphDegree=4
    · by_cases cur71 : 71 ≤ P.projected.natDegree
      · let x : Context env 2394 2619 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          8, (Spread90.narrow_71_4 loH hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha ctrl), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p71_4 x ⟨(show 71 ≤ P.projected.natDegree by omega), (show P.projected.natDegree ≤ 900 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      by_cases cur64 : 64 ≤ P.projected.natDegree
      · let x : Context env 2394 2619 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          10, (Spread90.narrow_58_4 loH hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha ctrl), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p64_4 x ⟨(show 64 ≤ P.projected.natDegree by omega), (show P.projected.natDegree ≤ 70 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      by_cases cur58 : 58 ≤ P.projected.natDegree
      · let x : Context env 2394 2619 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          10, (Spread90.narrow_58_4 loH hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha ctrl), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p58_4 x ⟨(show 58 ≤ P.projected.natDegree by omega), (show P.projected.natDegree ≤ 63 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      by_cases cur55 : 55 ≤ P.projected.natDegree
      · let x : Context env 2394 2619 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          12, (Spread90.narrow_55_4 loH hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha ctrl), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p48_4 x ⟨(show 48 ≤ P.projected.natDegree by omega), (show P.projected.natDegree ≤ 57 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      omega
    by_cases ha : G.graphDegree=5
    · by_cases cur81 : 81 ≤ P.projected.natDegree
      · let x : Context env 2394 2619 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          6, (Spread90.narrow_81_5 loH hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha ctrl), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p81_5 x ⟨(show 81 ≤ P.projected.natDegree by omega), (show P.projected.natDegree ≤ 900 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      by_cases cur70 : 70 ≤ P.projected.natDegree
      · let x : Context env 2394 2619 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          7, (Spread90.narrow_64_5 loH hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha ctrl), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p70_5 x ⟨(show 70 ≤ P.projected.natDegree by omega), (show P.projected.natDegree ≤ 80 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      by_cases cur64 : 64 ≤ P.projected.natDegree
      · let x : Context env 2394 2619 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          7, (Spread90.narrow_64_5 loH hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha ctrl), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p64_5 x ⟨(show 64 ≤ P.projected.natDegree by omega), (show P.projected.natDegree ≤ 69 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      by_cases cur55 : 55 ≤ P.projected.natDegree
      · let x : Context env 2394 2619 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          8, (Spread90.narrow_55_5 loH hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha ctrl), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p55_5 x ⟨(show 55 ≤ P.projected.natDegree by omega), (show P.projected.natDegree ≤ 63 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      omega
    by_cases ha : G.graphDegree=6
    · by_cases cur78 : 78 ≤ P.projected.natDegree
      · exact (Spread90.stop6 loH hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha ctrl).elim
      by_cases cur64 : 64 ≤ P.projected.natDegree
      · let x : Context env 2394 2619 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          6, (Spread90.narrow_64_6 loH hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha ctrl), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p64_6 x ⟨(show 64 ≤ P.projected.natDegree by omega), (show P.projected.natDegree ≤ 77 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      by_cases cur61 : 61 ≤ P.projected.natDegree
      · let x : Context env 2394 2619 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          6, (Spread90.narrow_61_6 loH hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha ctrl), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p61_6 x ⟨(show 61 ≤ P.projected.natDegree by omega), (show P.projected.natDegree ≤ 63 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      by_cases cur55 : 55 ≤ P.projected.natDegree
      · let x : Context env 2394 2619 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          7, (Spread90.narrow_55_6 loH hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha ctrl), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p55_6 x ⟨(show 55 ≤ P.projected.natDegree by omega), (show P.projected.natDegree ≤ 60 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      omega
    omega
  · rcases narrow89 law dual F Crt P loH hiH project large (by omega) with done|⟨G,gp,cap,⟨N,short⟩,ctrl⟩
    · exact done
    obtain ⟨physical⟩ := HelperPhysicalModel.exists_model Crt (NativeWitnessBank.irreducible N gp)
      (by rw [NativeGraphMarks.slope_degree N gp]; decide)
    have positive : 0 < G.graphDegree := by
      unfold Pade.Row.graphDegree; exact (Nat.zero_lt_succ _).trans_le (le_max_left ..)
    by_cases ha : G.graphDegree=1
    · by_cases cur54 : 54 ≤ P.projected.natDegree
      · let x : Context env 2394 2619 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          21, (Spread90.narrow_54_1 loH hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha (fun s v hs => (ctrl s v hs).trans (by omega))), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p45_1 x ⟨(show 45 ≤ P.projected.natDegree by omega), (show P.projected.natDegree ≤ 900 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      by_cases cur45 : 45 ≤ P.projected.natDegree
      · let x : Context env 2394 2619 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          21, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p45_1 x ⟨(show 45 ≤ P.projected.natDegree by omega), (show P.projected.natDegree ≤ 900 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      by_cases cur42 : 42 ≤ P.projected.natDegree
      · let x : Context env 2394 2619 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          16, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p42_1 x ⟨(show 42 ≤ P.projected.natDegree by omega), (show P.projected.natDegree ≤ 44 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      by_cases cur38 : 38 ≤ P.projected.natDegree
      · let x : Context env 2394 2619 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          13, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p38_1 x ⟨(show 38 ≤ P.projected.natDegree by omega), (show P.projected.natDegree ≤ 41 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      by_cases cur33 : 33 ≤ P.projected.natDegree
      · let x : Context env 2394 2619 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          9, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p33_1 x ⟨(show 33 ≤ P.projected.natDegree by omega), (show P.projected.natDegree ≤ 37 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      omega
    by_cases ha : G.graphDegree=2
    · by_cases cur51 : 51 ≤ P.projected.natDegree
      · let x : Context env 2394 2619 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          18, (Spread90.narrow_51_2 loH hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha (fun s v hs => (ctrl s v hs).trans (by omega))), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p51_2 x ⟨(show 51 ≤ P.projected.natDegree by omega), (show P.projected.natDegree ≤ 900 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      by_cases cur50 : 50 ≤ P.projected.natDegree
      · let x : Context env 2394 2619 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          19, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p50_2 x ⟨(show 50 ≤ P.projected.natDegree by omega), (show P.projected.natDegree ≤ 50 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      by_cases cur48 : 48 ≤ P.projected.natDegree
      · let x : Context env 2394 2619 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          18, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p48_2 x ⟨(show 48 ≤ P.projected.natDegree by omega), (show P.projected.natDegree ≤ 49 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      by_cases cur45 : 45 ≤ P.projected.natDegree
      · let x : Context env 2394 2619 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          16, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p45_2 x ⟨(show 45 ≤ P.projected.natDegree by omega), (show P.projected.natDegree ≤ 47 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      by_cases cur42 : 42 ≤ P.projected.natDegree
      · let x : Context env 2394 2619 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          16, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p42_2 x ⟨(show 42 ≤ P.projected.natDegree by omega), (show P.projected.natDegree ≤ 44 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      by_cases cur38 : 38 ≤ P.projected.natDegree
      · let x : Context env 2394 2619 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          13, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p38_2 x ⟨(show 38 ≤ P.projected.natDegree by omega), (show P.projected.natDegree ≤ 41 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      by_cases cur33 : 33 ≤ P.projected.natDegree
      · let x : Context env 2394 2619 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          9, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p33_2 x ⟨(show 33 ≤ P.projected.natDegree by omega), (show P.projected.natDegree ≤ 37 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      omega
    by_cases ha : G.graphDegree=3
    · by_cases cur48 : 48 ≤ P.projected.natDegree
      · let x : Context env 2394 2619 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          17, (Spread90.narrow_48_3 loH hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha (fun s v hs => (ctrl s v hs).trans (by omega))), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p45_3 x ⟨(show 45 ≤ P.projected.natDegree by omega), (show P.projected.natDegree ≤ 58 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      by_cases cur45 : 45 ≤ P.projected.natDegree
      · let x : Context env 2394 2619 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          17, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p45_3 x ⟨(show 45 ≤ P.projected.natDegree by omega), (show P.projected.natDegree ≤ 58 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      by_cases cur42 : 42 ≤ P.projected.natDegree
      · let x : Context env 2394 2619 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          16, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p42_3 x ⟨(show 42 ≤ P.projected.natDegree by omega), (show P.projected.natDegree ≤ 44 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      by_cases cur38 : 38 ≤ P.projected.natDegree
      · let x : Context env 2394 2619 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          13, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p38_3 x ⟨(show 38 ≤ P.projected.natDegree by omega), (show P.projected.natDegree ≤ 41 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      by_cases cur33 : 33 ≤ P.projected.natDegree
      · let x : Context env 2394 2619 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          9, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p33_3 x ⟨(show 33 ≤ P.projected.natDegree by omega), (show P.projected.natDegree ≤ 37 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      omega
    by_cases ha : G.graphDegree=4
    · by_cases cur48 : 48 ≤ P.projected.natDegree
      · let x : Context env 2394 2619 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          12, (Spread90.narrow_48_4 loH hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha (fun s v hs => (ctrl s v hs).trans (by omega))), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p48_4 x ⟨(show 48 ≤ P.projected.natDegree by omega), (show P.projected.natDegree ≤ 57 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      by_cases cur45 : 45 ≤ P.projected.natDegree
      · let x : Context env 2394 2619 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          14, (Spread90.narrow_45_4 loH hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha (fun s v hs => (ctrl s v hs).trans (by omega))), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p45_4 x ⟨(show 45 ≤ P.projected.natDegree by omega), (show P.projected.natDegree ≤ 47 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      by_cases cur42 : 42 ≤ P.projected.natDegree
      · let x : Context env 2394 2619 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          16, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p42_4 x ⟨(show 42 ≤ P.projected.natDegree by omega), (show P.projected.natDegree ≤ 44 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      by_cases cur38 : 38 ≤ P.projected.natDegree
      · let x : Context env 2394 2619 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          13, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p38_4 x ⟨(show 38 ≤ P.projected.natDegree by omega), (show P.projected.natDegree ≤ 41 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      by_cases cur33 : 33 ≤ P.projected.natDegree
      · let x : Context env 2394 2619 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          9, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p33_4 x ⟨(show 33 ≤ P.projected.natDegree by omega), (show P.projected.natDegree ≤ 37 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      omega
    by_cases ha : G.graphDegree=5
    · by_cases cur50 : 50 ≤ P.projected.natDegree
      · let x : Context env 2394 2619 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          9, (Spread90.narrow_50_5 loH hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha (fun s v hs => (ctrl s v hs).trans (by omega))), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p50_5 x ⟨(show 50 ≤ P.projected.natDegree by omega), (show P.projected.natDegree ≤ 54 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      by_cases cur45 : 45 ≤ P.projected.natDegree
      · let x : Context env 2394 2619 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          11, (Spread90.narrow_45_5 loH hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha (fun s v hs => (ctrl s v hs).trans (by omega))), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p45_5 x ⟨(show 45 ≤ P.projected.natDegree by omega), (show P.projected.natDegree ≤ 49 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      by_cases cur42 : 42 ≤ P.projected.natDegree
      · let x : Context env 2394 2619 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          16, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p42_5 x ⟨(show 42 ≤ P.projected.natDegree by omega), (show P.projected.natDegree ≤ 44 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      by_cases cur38 : 38 ≤ P.projected.natDegree
      · let x : Context env 2394 2619 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          13, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p38_5 x ⟨(show 38 ≤ P.projected.natDegree by omega), (show P.projected.natDegree ≤ 41 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      by_cases cur33 : 33 ≤ P.projected.natDegree
      · let x : Context env 2394 2619 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          9, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p33_5 x ⟨(show 33 ≤ P.projected.natDegree by omega), (show P.projected.natDegree ≤ 37 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      omega
    by_cases ha : G.graphDegree=6
    · by_cases cur52 : 52 ≤ P.projected.natDegree
      · let x : Context env 2394 2619 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          17, (Spread90.narrow_52_6 loH hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha (fun s v hs => (ctrl s v hs).trans (by omega))), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p33_6 x ⟨(show 33 ≤ P.projected.natDegree by omega), (show P.projected.natDegree ≤ 54 by omega), rfl, ha, Nat.zero_le _, by intro v hv; cases hv; exact short ha⟩
      by_cases cur45 : 45 ≤ P.projected.natDegree
      · let x : Context env 2394 2619 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          17, (Spread90.narrow_45_6 loH hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha (fun s v hs => (ctrl s v hs).trans (by omega))), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p33_6 x ⟨(show 33 ≤ P.projected.natDegree by omega), (show P.projected.natDegree ≤ 54 by omega), rfl, ha, Nat.zero_le _, by intro v hv; cases hv; exact short ha⟩
      by_cases cur33 : 33 ≤ P.projected.natDegree
      · let x : Context env 2394 2619 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          17, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p33_6 x ⟨(show 33 ≤ P.projected.natDegree by omega), (show P.projected.natDegree ≤ 54 by omega), rfl, ha, Nat.zero_le _, by intro v hv; cases hv; exact short ha⟩
      omega
    omega
end
end Koala6978.Mid80.Books
