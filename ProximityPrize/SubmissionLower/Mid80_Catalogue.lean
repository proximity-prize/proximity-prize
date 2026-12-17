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
    (small : pricesS2 target m mWidY 29 = true)
    (dual : dual89 m mWidY target)
    (gBound : g≤900) (char : 73 * m.seedMass < p)
    {u del} {M : Model u del} {Γ} (F : Family M Γ) {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Packet F Crt env m.fee m.ordinateCredit m.seedCredit g m.seedMass mWidY)
    (loHigh : 2428 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2659)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) : Γ.card ≤ target := by
  have loH : 2415 ≤ M.overhead.toNat := by omega
  have hi2733 : M.overhead.toNat ≤ 2823 := hiH.trans (by decide)
  by_cases tiny : P.projected.natDegree ≤ 29
  · exact count_small_s2 small (by decide) ((Nat.mul_le_mul_right _ (by decide)).trans_lt char) F Crt P hi2733 tiny
  have large : 30 ≤ P.projected.natDegree := by omega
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
  by_cases gl47 : 47 ≤ P.projected.natDegree
  · obtain ⟨G, gp, cap, ctrl⟩ := Spread47.classify47 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project gl47
    obtain ⟨N⟩ := PadeNativeQuotient.exists_native gp
    obtain ⟨physical⟩ := HelperPhysicalModel.exists_model Crt (NativeWitnessBank.irreducible N gp)
      (by rw [NativeGraphMarks.slope_degree N gp]; decide)
    have positive : 0 < G.graphDegree := by
      unfold Pade.Row.graphDegree; exact (Nat.zero_lt_succ _).trans_le (le_max_left ..)
    by_cases ha : G.graphDegree=1
    · skip
      by_cases cur47 : 47 ≤ P.projected.natDegree
      · let x : Context env 2415 2659 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          18, ctrl, by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p47_1 x ⟨cur47, (show P.projected.natDegree ≤ 900 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      omega
    by_cases ha : G.graphDegree=2
    · skip
      by_cases cur47 : 47 ≤ P.projected.natDegree
      · let x : Context env 2415 2659 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          15, (Spread90.narrow_47_2 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha ctrl), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p47_2 x ⟨cur47, (show P.projected.natDegree ≤ 900 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      omega
    by_cases ha : G.graphDegree=3
    · skip
      by_cases cur47 : 47 ≤ P.projected.natDegree
      · let x : Context env 2415 2659 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          12, (Spread90.narrow_47_3 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha ctrl), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p47_3 x ⟨cur47, (show P.projected.natDegree ≤ 900 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      omega
    by_cases ha : G.graphDegree=4
    · skip
      by_cases cur70 : 70 ≤ P.projected.natDegree
      · let x : Context env 2415 2659 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          8, (Spread90.narrow_70_4 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha ctrl), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p70_4 x ⟨cur70, (show P.projected.natDegree ≤ 900 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      by_cases cur60 : 60 ≤ P.projected.natDegree
      · let x : Context env 2415 2659 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          9, (Spread90.narrow_47_4 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha ctrl), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p60_4 x ⟨cur60, (show P.projected.natDegree ≤ 69 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      by_cases cur47 : 47 ≤ P.projected.natDegree
      · let x : Context env 2415 2659 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          9, (Spread90.narrow_47_4 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha ctrl), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p47_4 x ⟨cur47, (show P.projected.natDegree ≤ 59 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      omega
    by_cases ha : G.graphDegree=5
    · skip
      by_cases cur100 : 100 ≤ P.projected.natDegree
      · let x : Context env 2415 2659 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          6, (Spread90.narrow_60_5 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha ctrl), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p100_5 x ⟨cur100, (show P.projected.natDegree ≤ 900 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      by_cases cur81 : 81 ≤ P.projected.natDegree
      · let x : Context env 2415 2659 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          6, (Spread90.narrow_60_5 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha ctrl), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p81_5 x ⟨cur81, (show P.projected.natDegree ≤ 99 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      by_cases cur76 : 76 ≤ P.projected.natDegree
      · let x : Context env 2415 2659 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          6, (Spread90.narrow_60_5 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha ctrl), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p76_5 x ⟨cur76, (show P.projected.natDegree ≤ 80 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      by_cases cur71 : 71 ≤ P.projected.natDegree
      · let x : Context env 2415 2659 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          6, (Spread90.narrow_60_5 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha ctrl), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p71_5 x ⟨cur71, (show P.projected.natDegree ≤ 75 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      by_cases cur66 : 66 ≤ P.projected.natDegree
      · let x : Context env 2415 2659 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          6, (Spread90.narrow_60_5 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha ctrl), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p66_5 x ⟨cur66, (show P.projected.natDegree ≤ 70 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      by_cases cur60 : 60 ≤ P.projected.natDegree
      · let x : Context env 2415 2659 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          6, (Spread90.narrow_60_5 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha ctrl), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p60_5 x ⟨cur60, (show P.projected.natDegree ≤ 65 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      by_cases cur47 : 47 ≤ P.projected.natDegree
      · let x : Context env 2415 2659 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          8, (Spread90.narrow_47_5 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha ctrl), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p47_5 x ⟨cur47, (show P.projected.natDegree ≤ 59 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      omega
    by_cases ha : G.graphDegree=6
    · skip
      by_cases end6 : 60 ≤ P.projected.natDegree
      · exact (Spread90.stop6 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project end6 gp ha ctrl).elim
      by_cases cur47 : 47 ≤ P.projected.natDegree
      · let x : Context env 2415 2659 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          7, (Spread90.narrow_47_6 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha ctrl), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p47_6 x ⟨cur47, (show P.projected.natDegree ≤ 59 by omega), rfl, ha, Nat.zero_le _, by simp⟩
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
    by_cases cur44 : 44 ≤ P.projected.natDegree
    · let x : Context env 2415 2659 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        17, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p44_1 x ⟨cur44, (show P.projected.natDegree ≤ 46 by omega), rfl, ha, Nat.zero_le _, by simp⟩
    by_cases cur41 : 41 ≤ P.projected.natDegree
    · let x : Context env 2415 2659 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        14, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p41_1 x ⟨cur41, (show P.projected.natDegree ≤ 43 by omega), rfl, ha, Nat.zero_le _, by simp⟩
    by_cases cur37 : 37 ≤ P.projected.natDegree
    · let x : Context env 2415 2659 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        11, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p37_1 x ⟨cur37, (show P.projected.natDegree ≤ 40 by omega), rfl, ha, Nat.zero_le _, by simp⟩
    by_cases cur33 : 33 ≤ P.projected.natDegree
    · let x : Context env 2415 2659 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        7, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p33_1 x ⟨cur33, (show P.projected.natDegree ≤ 36 by omega), rfl, ha, Nat.zero_le _, by simp⟩
    by_cases cur30 : 30 ≤ P.projected.natDegree
    · let x : Context env 2415 2659 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        3, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p30_1 x ⟨cur30, (show P.projected.natDegree ≤ 32 by omega), rfl, ha, Nat.zero_le _, by simp⟩
    omega
  by_cases ha : G.graphDegree=2
  · skip
    by_cases cur44 : 44 ≤ P.projected.natDegree
    · let x : Context env 2415 2659 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        18, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p44_2 x ⟨cur44, (show P.projected.natDegree ≤ 46 by omega), rfl, ha, Nat.zero_le _, by simp⟩
    by_cases cur41 : 41 ≤ P.projected.natDegree
    · let x : Context env 2415 2659 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        15, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p41_2 x ⟨cur41, (show P.projected.natDegree ≤ 43 by omega), rfl, ha, Nat.zero_le _, by simp⟩
    by_cases cur37 : 37 ≤ P.projected.natDegree
    · let x : Context env 2415 2659 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        12, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p37_2 x ⟨cur37, (show P.projected.natDegree ≤ 40 by omega), rfl, ha, Nat.zero_le _, by simp⟩
    by_cases cur33 : 33 ≤ P.projected.natDegree
    · let x : Context env 2415 2659 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        8, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p33_2 x ⟨cur33, (show P.projected.natDegree ≤ 36 by omega), rfl, ha, Nat.zero_le _, by simp⟩
    by_cases cur30 : 30 ≤ P.projected.natDegree
    · let x : Context env 2415 2659 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        4, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p30_2 x ⟨cur30, (show P.projected.natDegree ≤ 32 by omega), rfl, ha, Nat.zero_le _, by simp⟩
    omega
  by_cases ha : G.graphDegree=3
  · skip
    by_cases cur44 : 44 ≤ P.projected.natDegree
    · let x : Context env 2415 2659 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        19, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p44_3 x ⟨cur44, (show P.projected.natDegree ≤ 46 by omega), rfl, ha, Nat.zero_le _, by simp⟩
    by_cases cur41 : 41 ≤ P.projected.natDegree
    · let x : Context env 2415 2659 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        16, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p41_3 x ⟨cur41, (show P.projected.natDegree ≤ 43 by omega), rfl, ha, Nat.zero_le _, by simp⟩
    by_cases cur37 : 37 ≤ P.projected.natDegree
    · let x : Context env 2415 2659 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        13, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p37_3 x ⟨cur37, (show P.projected.natDegree ≤ 40 by omega), rfl, ha, Nat.zero_le _, by simp⟩
    by_cases cur33 : 33 ≤ P.projected.natDegree
    · let x : Context env 2415 2659 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        9, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p33_3 x ⟨cur33, (show P.projected.natDegree ≤ 36 by omega), rfl, ha, Nat.zero_le _, by simp⟩
    by_cases cur30 : 30 ≤ P.projected.natDegree
    · let x : Context env 2415 2659 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        5, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p30_3 x ⟨cur30, (show P.projected.natDegree ≤ 32 by omega), rfl, ha, Nat.zero_le _, by simp⟩
    omega
  by_cases ha : G.graphDegree=4
  · skip
    by_cases cur44 : 44 ≤ P.projected.natDegree
    · let x : Context env 2415 2659 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        20, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p44_4 x ⟨cur44, (show P.projected.natDegree ≤ 46 by omega), rfl, ha, Nat.zero_le _, by simp⟩
    by_cases cur41 : 41 ≤ P.projected.natDegree
    · let x : Context env 2415 2659 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        17, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p41_4 x ⟨cur41, (show P.projected.natDegree ≤ 43 by omega), rfl, ha, Nat.zero_le _, by simp⟩
    by_cases cur37 : 37 ≤ P.projected.natDegree
    · let x : Context env 2415 2659 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        14, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p37_4 x ⟨cur37, (show P.projected.natDegree ≤ 40 by omega), rfl, ha, Nat.zero_le _, by simp⟩
    by_cases cur33 : 33 ≤ P.projected.natDegree
    · let x : Context env 2415 2659 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        10, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p33_4 x ⟨cur33, (show P.projected.natDegree ≤ 36 by omega), rfl, ha, Nat.zero_le _, by simp⟩
    by_cases cur30 : 30 ≤ P.projected.natDegree
    · let x : Context env 2415 2659 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        6, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p30_4 x ⟨cur30, (show P.projected.natDegree ≤ 32 by omega), rfl, ha, Nat.zero_le _, by simp⟩
    omega
  by_cases ha : G.graphDegree=5
  · skip
    by_cases cur44 : 44 ≤ P.projected.natDegree
    · let x : Context env 2415 2659 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        21, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p44_5 x ⟨cur44, (show P.projected.natDegree ≤ 46 by omega), rfl, ha, Nat.zero_le _, by simp⟩
    by_cases cur41 : 41 ≤ P.projected.natDegree
    · let x : Context env 2415 2659 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        18, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p41_5 x ⟨cur41, (show P.projected.natDegree ≤ 43 by omega), rfl, ha, Nat.zero_le _, by simp⟩
    by_cases cur37 : 37 ≤ P.projected.natDegree
    · let x : Context env 2415 2659 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        15, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p37_5 x ⟨cur37, (show P.projected.natDegree ≤ 40 by omega), rfl, ha, Nat.zero_le _, by simp⟩
    by_cases cur33 : 33 ≤ P.projected.natDegree
    · let x : Context env 2415 2659 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        11, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p33_5 x ⟨cur33, (show P.projected.natDegree ≤ 36 by omega), rfl, ha, Nat.zero_le _, by simp⟩
    by_cases cur30 : 30 ≤ P.projected.natDegree
    · let x : Context env 2415 2659 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        7, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p30_5 x ⟨cur30, (show P.projected.natDegree ≤ 32 by omega), rfl, ha, Nat.zero_le _, by simp⟩
    omega
  omega
end
end Koala6978.Mid80.Books
