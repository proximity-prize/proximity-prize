import ProximityPrize.SubmissionLower.Spread94Slab0
import ProximityPrize.SubmissionLower.Spread94Slab1
import ProximityPrize.SubmissionLower.Spread94Slab2
import ProximityPrize.SubmissionLower.Spread94Slab3
import ProximityPrize.SubmissionLower.Spread94Slab4
import ProximityPrize.SubmissionLower.Spread94Slab5
import ProximityPrize.SubmissionLower.Spread94Slab6
import ProximityPrize.SubmissionLower.Spread94Slab7
import ProximityPrize.SubmissionLower.AxisReach89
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
    (small : pricesS2 target m mWidY 30 = true)
    (dual : dual89 m mWidY target)
    (gBound : g≤900) (char : 73 * m.seedMass < p)
    {u del} {M : Model u del} {Γ} (F : Family M Γ) {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Packet F Crt env m.fee m.ordinateCredit m.seedCredit g m.seedMass mWidY)
    (loHigh : 2401 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2703)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) : Γ.card ≤ target := by
  have loH : 2401 ≤ M.overhead.toNat := by omega
  have hi2733 : M.overhead.toNat ≤ 2823 := hiH.trans (by decide)
  by_cases tiny : P.projected.natDegree ≤ 30
  · exact count_small_s2 small (by decide) ((Nat.mul_le_mul_right _ (by decide)).trans_lt char) F Crt P hi2733 tiny
  have large : 31 ≤ P.projected.natDegree := by omega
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
  by_cases gl62 : 62 ≤ P.projected.natDegree
  · obtain ⟨G, gp, cap, ctrl⟩ := Spread62.classify62 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project gl62
    obtain ⟨N⟩ := PadeNativeQuotient.exists_native gp
    obtain ⟨physical⟩ := HelperPhysicalModel.exists_model Crt (NativeWitnessBank.irreducible N gp)
      (by rw [NativeGraphMarks.slope_degree N gp]; decide)
    have positive : 0 < G.graphDegree := by
      unfold Pade.Row.graphDegree; exact (Nat.zero_lt_succ _).trans_le (le_max_left ..)
    by_cases ha : G.graphDegree=1
    · skip
      by_cases cur80 : 80 ≤ P.projected.natDegree
      · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          19, (Spread90.narrow_80_1 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha ctrl), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p80_1 x ⟨cur80, (show P.projected.natDegree ≤ 900 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      by_cases cur75 : 75 ≤ P.projected.natDegree
      · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          20, (Spread90.narrow_75_1 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha ctrl), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p75_1 x ⟨cur75, (show P.projected.natDegree ≤ 79 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      by_cases cur70 : 70 ≤ P.projected.natDegree
      · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          21, (Spread90.narrow_70_1 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha ctrl), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p70_1 x ⟨cur70, (show P.projected.natDegree ≤ 74 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      by_cases cur64 : 64 ≤ P.projected.natDegree
      · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          24, (Spread90.narrow_64_1 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha ctrl), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p64_1 x ⟨cur64, (show P.projected.natDegree ≤ 69 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      by_cases cur63 : 63 ≤ P.projected.natDegree
      · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          25, (Spread90.narrow_63_1 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha ctrl), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p63_1 x ⟨cur63, (show P.projected.natDegree ≤ 63 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      by_cases cur62 : 62 ≤ P.projected.natDegree
      · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          26, ctrl, by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p62_1 x ⟨cur62, (show P.projected.natDegree ≤ 62 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      omega
    by_cases ha : G.graphDegree=2
    · skip
      by_cases cur80 : 80 ≤ P.projected.natDegree
      · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          15, (Spread90.narrow_80_2 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha ctrl), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p80_2 x ⟨cur80, (show P.projected.natDegree ≤ 900 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      by_cases cur75 : 75 ≤ P.projected.natDegree
      · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          15, (Spread90.narrow_75_2 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha ctrl), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p75_2 x ⟨cur75, (show P.projected.natDegree ≤ 79 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      by_cases cur70 : 70 ≤ P.projected.natDegree
      · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          16, (Spread90.narrow_70_2 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha ctrl), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p70_2 x ⟨cur70, (show P.projected.natDegree ≤ 74 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      by_cases cur64 : 64 ≤ P.projected.natDegree
      · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          17, (Spread90.narrow_64_2 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha ctrl), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p64_2 x ⟨cur64, (show P.projected.natDegree ≤ 69 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      by_cases cur63 : 63 ≤ P.projected.natDegree
      · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          18, (Spread90.narrow_63_2 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha ctrl), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p63_2 x ⟨cur63, (show P.projected.natDegree ≤ 63 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      by_cases cur62 : 62 ≤ P.projected.natDegree
      · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          18, (Spread90.narrow_62_2 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha ctrl), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p62_2 x ⟨cur62, (show P.projected.natDegree ≤ 62 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      omega
    by_cases ha : G.graphDegree=3
    · skip
      by_cases cur80 : 80 ≤ P.projected.natDegree
      · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          12, (Spread90.narrow_80_3 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha ctrl), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p80_3 x ⟨cur80, (show P.projected.natDegree ≤ 900 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      by_cases cur75 : 75 ≤ P.projected.natDegree
      · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          12, (Spread90.narrow_75_3 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha ctrl), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p75_3 x ⟨cur75, (show P.projected.natDegree ≤ 79 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      by_cases cur70 : 70 ≤ P.projected.natDegree
      · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          13, (Spread90.narrow_70_3 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha ctrl), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p70_3 x ⟨cur70, (show P.projected.natDegree ≤ 74 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      by_cases cur64 : 64 ≤ P.projected.natDegree
      · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          13, (Spread90.narrow_64_3 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha ctrl), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p64_3 x ⟨cur64, (show P.projected.natDegree ≤ 69 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      by_cases cur63 : 63 ≤ P.projected.natDegree
      · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          14, (Spread90.narrow_63_3 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha ctrl), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p63_3 x ⟨cur63, (show P.projected.natDegree ≤ 63 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      by_cases cur62 : 62 ≤ P.projected.natDegree
      · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          14, (Spread90.narrow_62_3 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha ctrl), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p62_3 x ⟨cur62, (show P.projected.natDegree ≤ 62 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      omega
    by_cases ha : G.graphDegree=4
    · skip
      by_cases cur80 : 80 ≤ P.projected.natDegree
      · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          9, (Spread90.narrow_80_4 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha ctrl), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p80_4 x ⟨cur80, (show P.projected.natDegree ≤ 900 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      by_cases cur75 : 75 ≤ P.projected.natDegree
      · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          10, (Spread90.narrow_75_4 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha ctrl), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p75_4 x ⟨cur75, (show P.projected.natDegree ≤ 79 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      by_cases cur70 : 70 ≤ P.projected.natDegree
      · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          10, (Spread90.narrow_70_4 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha ctrl), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p70_4 x ⟨cur70, (show P.projected.natDegree ≤ 74 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      by_cases cur64 : 64 ≤ P.projected.natDegree
      · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          11, (Spread90.narrow_64_4 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha ctrl), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p64_4 x ⟨cur64, (show P.projected.natDegree ≤ 69 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      by_cases cur63 : 63 ≤ P.projected.natDegree
      · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          11, (Spread90.narrow_63_4 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha ctrl), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p63_4 x ⟨cur63, (show P.projected.natDegree ≤ 63 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      by_cases cur62 : 62 ≤ P.projected.natDegree
      · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          11, (Spread90.narrow_62_4 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha ctrl), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p62_4 x ⟨cur62, (show P.projected.natDegree ≤ 62 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      omega
    by_cases ha : G.graphDegree=5
    · skip
      by_cases cur80 : 80 ≤ P.projected.natDegree
      · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          8, (Spread90.narrow_80_5 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha ctrl), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p80_5 x ⟨cur80, (show P.projected.natDegree ≤ 900 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      by_cases cur75 : 75 ≤ P.projected.natDegree
      · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          8, (Spread90.narrow_75_5 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha ctrl), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p75_5 x ⟨cur75, (show P.projected.natDegree ≤ 79 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      by_cases cur70 : 70 ≤ P.projected.natDegree
      · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          8, (Spread90.narrow_70_5 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha ctrl), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p70_5 x ⟨cur70, (show P.projected.natDegree ≤ 74 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      by_cases cur64 : 64 ≤ P.projected.natDegree
      · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          9, (Spread90.narrow_64_5 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha ctrl), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p64_5 x ⟨cur64, (show P.projected.natDegree ≤ 69 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      by_cases cur63 : 63 ≤ P.projected.natDegree
      · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          9, (Spread90.narrow_63_5 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha ctrl), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p63_5 x ⟨cur63, (show P.projected.natDegree ≤ 63 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      by_cases cur62 : 62 ≤ P.projected.natDegree
      · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          9, (Spread90.narrow_62_5 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha ctrl), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p62_5 x ⟨cur62, (show P.projected.natDegree ≤ 62 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      omega
    by_cases ha : G.graphDegree=6
    · skip
      by_cases cur80 : 80 ≤ P.projected.natDegree
      · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          6, (Spread90.narrow_80_6 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha ctrl), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p80_6 x ⟨cur80, (show P.projected.natDegree ≤ 900 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      by_cases cur75 : 75 ≤ P.projected.natDegree
      · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          6, (Spread90.narrow_75_6 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha ctrl), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p75_6 x ⟨cur75, (show P.projected.natDegree ≤ 79 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      by_cases cur70 : 70 ≤ P.projected.natDegree
      · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          7, (Spread90.narrow_70_6 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha ctrl), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p70_6 x ⟨cur70, (show P.projected.natDegree ≤ 74 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      by_cases cur64 : 64 ≤ P.projected.natDegree
      · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          7, (Spread90.narrow_64_6 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha ctrl), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p64_6 x ⟨cur64, (show P.projected.natDegree ≤ 69 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      by_cases cur63 : 63 ≤ P.projected.natDegree
      · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          7, (Spread90.narrow_63_6 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha ctrl), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p63_6 x ⟨cur63, (show P.projected.natDegree ≤ 63 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      by_cases cur62 : 62 ≤ P.projected.natDegree
      · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
          7, (Spread90.narrow_62_6 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha ctrl), by decide, by decide, loH, hiH, noPole, res⟩
        exact valid.p62_6 x ⟨cur62, (show P.projected.natDegree ≤ 62 by omega), rfl, ha, Nat.zero_le _, by simp⟩
      omega
    omega
  rcases narrow89 law dual F Crt P loH hiH project large (by omega) with done|⟨G,gp,cap,N,cut,ctrl⟩
  · exact done
  obtain ⟨physical⟩ := HelperPhysicalModel.exists_model Crt (NativeWitnessBank.irreducible N gp)
    (by rw [NativeGraphMarks.slope_degree N gp]; decide)
  have positive : 0 < G.graphDegree := by
    unfold Pade.Row.graphDegree; exact (Nat.zero_lt_succ _).trans_le (le_max_left ..)
  by_cases ha : G.graphDegree=1
  · skip
    rw [ha] at cut
    change K1_14_2_2_2_1.seedDegree N.poly < 62 at cut
    by_cases cur61 : 61 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        28, (Spread90.narrow_61_1 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha (fun s v hs => (ctrl s v hs).trans (by omega))), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p61_1 x ⟨cur61, (show P.projected.natDegree ≤ 61 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 61 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur60 : 60 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        30, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p60_1 x ⟨cur60, (show P.projected.natDegree ≤ 60 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 61 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur59 : 59 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        29, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p59_1 x ⟨cur59, (show P.projected.natDegree ≤ 59 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 61 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur58 : 58 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        28, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p58_1 x ⟨cur58, (show P.projected.natDegree ≤ 58 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 61 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur57 : 57 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        27, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p57_1 x ⟨cur57, (show P.projected.natDegree ≤ 57 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 61 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur56 : 56 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        26, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p56_1 x ⟨cur56, (show P.projected.natDegree ≤ 56 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 61 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur55 : 55 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        25, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p55_1 x ⟨cur55, (show P.projected.natDegree ≤ 55 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 61 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur54 : 54 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        24, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p54_1 x ⟨cur54, (show P.projected.natDegree ≤ 54 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 61 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur53 : 53 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        23, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p53_1 x ⟨cur53, (show P.projected.natDegree ≤ 53 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 61 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur52 : 52 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        22, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p52_1 x ⟨cur52, (show P.projected.natDegree ≤ 52 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 61 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur50 : 50 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        21, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p50_1 x ⟨cur50, (show P.projected.natDegree ≤ 51 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 61 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur48 : 48 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        19, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p48_1 x ⟨cur48, (show P.projected.natDegree ≤ 49 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 61 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur47 : 47 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        17, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p47_1 x ⟨cur47, (show P.projected.natDegree ≤ 47 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 61 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur45 : 45 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        16, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p45_1 x ⟨cur45, (show P.projected.natDegree ≤ 46 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 61 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur43 : 43 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        14, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p43_1 x ⟨cur43, (show P.projected.natDegree ≤ 44 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 61 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur41 : 41 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        12, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p41_1 x ⟨cur41, (show P.projected.natDegree ≤ 42 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 61 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur39 : 39 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        10, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p39_1 x ⟨cur39, (show P.projected.natDegree ≤ 40 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 61 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur36 : 36 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        8, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p36_1 x ⟨cur36, (show P.projected.natDegree ≤ 38 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 61 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur33 : 33 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        5, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p33_1 x ⟨cur33, (show P.projected.natDegree ≤ 35 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 61 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur31 : 31 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        2, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p31_1 x ⟨cur31, (show P.projected.natDegree ≤ 32 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 61 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    omega
  by_cases ha : G.graphDegree=2
  · skip
    rw [ha] at cut
    change K1_14_2_2_2_1.seedDegree N.poly < 62 at cut
    by_cases cur61 : 61 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        18, (Spread90.narrow_61_2 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha (fun s v hs => (ctrl s v hs).trans (by omega))), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p61_2 x ⟨cur61, (show P.projected.natDegree ≤ 61 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 61 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur60 : 60 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        19, (Spread90.narrow_60_2 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha (fun s v hs => (ctrl s v hs).trans (by omega))), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p60_2 x ⟨cur60, (show P.projected.natDegree ≤ 60 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 61 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur59 : 59 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        19, (Spread90.narrow_59_2 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha (fun s v hs => (ctrl s v hs).trans (by omega))), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p59_2 x ⟨cur59, (show P.projected.natDegree ≤ 59 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 61 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur58 : 58 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        20, (Spread90.narrow_58_2 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha (fun s v hs => (ctrl s v hs).trans (by omega))), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p58_2 x ⟨cur58, (show P.projected.natDegree ≤ 58 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 61 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur57 : 57 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        21, (Spread90.narrow_57_2 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha (fun s v hs => (ctrl s v hs).trans (by omega))), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p57_2 x ⟨cur57, (show P.projected.natDegree ≤ 57 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 61 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur56 : 56 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        23, (Spread90.narrow_56_2 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha (fun s v hs => (ctrl s v hs).trans (by omega))), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p56_2 x ⟨cur56, (show P.projected.natDegree ≤ 56 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 61 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur55 : 55 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        26, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p55_2 x ⟨cur55, (show P.projected.natDegree ≤ 55 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 61 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur54 : 54 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        25, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p54_2 x ⟨cur54, (show P.projected.natDegree ≤ 54 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 61 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur53 : 53 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        24, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p53_2 x ⟨cur53, (show P.projected.natDegree ≤ 53 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 61 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur52 : 52 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        23, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p52_2 x ⟨cur52, (show P.projected.natDegree ≤ 52 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 61 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur50 : 50 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        22, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p50_2 x ⟨cur50, (show P.projected.natDegree ≤ 51 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 61 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur48 : 48 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        20, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p48_2 x ⟨cur48, (show P.projected.natDegree ≤ 49 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 61 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur47 : 47 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        18, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p47_2 x ⟨cur47, (show P.projected.natDegree ≤ 47 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 61 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur45 : 45 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        17, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p45_2 x ⟨cur45, (show P.projected.natDegree ≤ 46 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 61 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur43 : 43 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        15, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p43_2 x ⟨cur43, (show P.projected.natDegree ≤ 44 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 61 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur41 : 41 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        13, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p41_2 x ⟨cur41, (show P.projected.natDegree ≤ 42 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 61 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur39 : 39 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        11, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p39_2 x ⟨cur39, (show P.projected.natDegree ≤ 40 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 61 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur36 : 36 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        9, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p36_2 x ⟨cur36, (show P.projected.natDegree ≤ 38 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 61 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur33 : 33 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        6, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p33_2 x ⟨cur33, (show P.projected.natDegree ≤ 35 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 61 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur31 : 31 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        3, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p31_2 x ⟨cur31, (show P.projected.natDegree ≤ 32 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 61 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    omega
  by_cases ha : G.graphDegree=3
  · skip
    rw [ha] at cut
    change K1_14_2_2_2_1.seedDegree N.poly < 59 at cut
    by_cases cur61 : 61 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        14, (Spread90.narrow_61_3 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha (fun s v hs => (ctrl s v hs).trans (by omega))), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p61_3 x ⟨cur61, (show P.projected.natDegree ≤ 61 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 58 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur60 : 60 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        14, (Spread90.narrow_60_3 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha (fun s v hs => (ctrl s v hs).trans (by omega))), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p60_3 x ⟨cur60, (show P.projected.natDegree ≤ 60 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 58 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur59 : 59 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        15, (Spread90.narrow_59_3 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha (fun s v hs => (ctrl s v hs).trans (by omega))), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p59_3 x ⟨cur59, (show P.projected.natDegree ≤ 59 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 58 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur58 : 58 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        15, (Spread90.narrow_58_3 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha (fun s v hs => (ctrl s v hs).trans (by omega))), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p58_3 x ⟨cur58, (show P.projected.natDegree ≤ 58 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 58 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur57 : 57 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        15, (Spread90.narrow_57_3 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha (fun s v hs => (ctrl s v hs).trans (by omega))), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p57_3 x ⟨cur57, (show P.projected.natDegree ≤ 57 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 58 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur56 : 56 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        16, (Spread90.narrow_56_3 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha (fun s v hs => (ctrl s v hs).trans (by omega))), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p56_3 x ⟨cur56, (show P.projected.natDegree ≤ 56 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 58 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur55 : 55 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        16, (Spread90.narrow_55_3 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha (fun s v hs => (ctrl s v hs).trans (by omega))), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p55_3 x ⟨cur55, (show P.projected.natDegree ≤ 55 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 58 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur54 : 54 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        17, (Spread90.narrow_54_3 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha (fun s v hs => (ctrl s v hs).trans (by omega))), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p54_3 x ⟨cur54, (show P.projected.natDegree ≤ 54 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 58 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur53 : 53 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        18, (Spread90.narrow_53_3 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha (fun s v hs => (ctrl s v hs).trans (by omega))), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p53_3 x ⟨cur53, (show P.projected.natDegree ≤ 53 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 58 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur52 : 52 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        19, (Spread90.narrow_52_3 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha (fun s v hs => (ctrl s v hs).trans (by omega))), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p52_3 x ⟨cur52, (show P.projected.natDegree ≤ 52 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 58 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur50 : 50 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        23, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p50_3 x ⟨cur50, (show P.projected.natDegree ≤ 51 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 58 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur48 : 48 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        21, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p48_3 x ⟨cur48, (show P.projected.natDegree ≤ 49 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 58 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur47 : 47 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        19, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p47_3 x ⟨cur47, (show P.projected.natDegree ≤ 47 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 58 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur45 : 45 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        18, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p45_3 x ⟨cur45, (show P.projected.natDegree ≤ 46 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 58 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur43 : 43 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        16, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p43_3 x ⟨cur43, (show P.projected.natDegree ≤ 44 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 58 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur41 : 41 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        14, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p41_3 x ⟨cur41, (show P.projected.natDegree ≤ 42 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 58 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur39 : 39 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        12, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p39_3 x ⟨cur39, (show P.projected.natDegree ≤ 40 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 58 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur36 : 36 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        10, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p36_3 x ⟨cur36, (show P.projected.natDegree ≤ 38 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 58 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur33 : 33 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        7, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p33_3 x ⟨cur33, (show P.projected.natDegree ≤ 35 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 58 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur31 : 31 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        4, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p31_3 x ⟨cur31, (show P.projected.natDegree ≤ 32 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 58 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    omega
  by_cases ha : G.graphDegree=4
  · skip
    rw [ha] at cut
    change K1_14_2_2_2_1.seedDegree N.poly < 57 at cut
    by_cases cur61 : 61 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        11, (Spread90.narrow_61_4 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha (fun s v hs => (ctrl s v hs).trans (by omega))), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p61_4 x ⟨cur61, (show P.projected.natDegree ≤ 61 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 56 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur60 : 60 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        11, (Spread90.narrow_60_4 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha (fun s v hs => (ctrl s v hs).trans (by omega))), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p60_4 x ⟨cur60, (show P.projected.natDegree ≤ 60 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 56 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur59 : 59 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        12, (Spread90.narrow_59_4 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha (fun s v hs => (ctrl s v hs).trans (by omega))), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p59_4 x ⟨cur59, (show P.projected.natDegree ≤ 59 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 56 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur58 : 58 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        12, (Spread90.narrow_58_4 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha (fun s v hs => (ctrl s v hs).trans (by omega))), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p58_4 x ⟨cur58, (show P.projected.natDegree ≤ 58 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 56 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur57 : 57 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        12, (Spread90.narrow_57_4 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha (fun s v hs => (ctrl s v hs).trans (by omega))), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p57_4 x ⟨cur57, (show P.projected.natDegree ≤ 57 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 56 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur56 : 56 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        12, (Spread90.narrow_56_4 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha (fun s v hs => (ctrl s v hs).trans (by omega))), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p56_4 x ⟨cur56, (show P.projected.natDegree ≤ 56 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 56 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur55 : 55 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        13, (Spread90.narrow_55_4 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha (fun s v hs => (ctrl s v hs).trans (by omega))), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p55_4 x ⟨cur55, (show P.projected.natDegree ≤ 55 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 56 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur54 : 54 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        13, (Spread90.narrow_54_4 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha (fun s v hs => (ctrl s v hs).trans (by omega))), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p54_4 x ⟨cur54, (show P.projected.natDegree ≤ 54 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 56 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur53 : 53 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        13, (Spread90.narrow_53_4 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha (fun s v hs => (ctrl s v hs).trans (by omega))), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p53_4 x ⟨cur53, (show P.projected.natDegree ≤ 53 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 56 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur52 : 52 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        14, (Spread90.narrow_52_4 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha (fun s v hs => (ctrl s v hs).trans (by omega))), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p52_4 x ⟨cur52, (show P.projected.natDegree ≤ 52 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 56 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur50 : 50 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        15, (Spread90.narrow_50_4 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha (fun s v hs => (ctrl s v hs).trans (by omega))), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p50_4 x ⟨cur50, (show P.projected.natDegree ≤ 51 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 56 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur48 : 48 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        22, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p48_4 x ⟨cur48, (show P.projected.natDegree ≤ 49 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 56 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur47 : 47 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        20, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p47_4 x ⟨cur47, (show P.projected.natDegree ≤ 47 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 56 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur45 : 45 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        19, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p45_4 x ⟨cur45, (show P.projected.natDegree ≤ 46 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 56 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur43 : 43 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        17, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p43_4 x ⟨cur43, (show P.projected.natDegree ≤ 44 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 56 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur41 : 41 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        15, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p41_4 x ⟨cur41, (show P.projected.natDegree ≤ 42 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 56 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur39 : 39 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        13, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p39_4 x ⟨cur39, (show P.projected.natDegree ≤ 40 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 56 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur36 : 36 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        11, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p36_4 x ⟨cur36, (show P.projected.natDegree ≤ 38 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 56 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur33 : 33 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        8, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p33_4 x ⟨cur33, (show P.projected.natDegree ≤ 35 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 56 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur31 : 31 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        5, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p31_4 x ⟨cur31, (show P.projected.natDegree ≤ 32 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 56 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    omega
  by_cases ha : G.graphDegree=5
  · skip
    rw [ha] at cut
    change K1_14_2_2_2_1.seedDegree N.poly < 53 at cut
    by_cases cur61 : 61 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        9, (Spread90.narrow_61_5 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha (fun s v hs => (ctrl s v hs).trans (by omega))), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p61_5 x ⟨cur61, (show P.projected.natDegree ≤ 61 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 52 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur60 : 60 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        9, (Spread90.narrow_60_5 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha (fun s v hs => (ctrl s v hs).trans (by omega))), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p60_5 x ⟨cur60, (show P.projected.natDegree ≤ 60 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 52 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur59 : 59 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        9, (Spread90.narrow_59_5 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha (fun s v hs => (ctrl s v hs).trans (by omega))), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p59_5 x ⟨cur59, (show P.projected.natDegree ≤ 59 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 52 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur58 : 58 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        10, (Spread90.narrow_58_5 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha (fun s v hs => (ctrl s v hs).trans (by omega))), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p58_5 x ⟨cur58, (show P.projected.natDegree ≤ 58 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 52 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur57 : 57 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        10, (Spread90.narrow_57_5 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha (fun s v hs => (ctrl s v hs).trans (by omega))), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p57_5 x ⟨cur57, (show P.projected.natDegree ≤ 57 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 52 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur56 : 56 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        10, (Spread90.narrow_56_5 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha (fun s v hs => (ctrl s v hs).trans (by omega))), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p56_5 x ⟨cur56, (show P.projected.natDegree ≤ 56 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 52 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur55 : 55 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        10, (Spread90.narrow_55_5 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha (fun s v hs => (ctrl s v hs).trans (by omega))), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p55_5 x ⟨cur55, (show P.projected.natDegree ≤ 55 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 52 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur54 : 54 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        10, (Spread90.narrow_54_5 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha (fun s v hs => (ctrl s v hs).trans (by omega))), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p54_5 x ⟨cur54, (show P.projected.natDegree ≤ 54 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 52 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur53 : 53 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        11, (Spread90.narrow_53_5 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha (fun s v hs => (ctrl s v hs).trans (by omega))), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p53_5 x ⟨cur53, (show P.projected.natDegree ≤ 53 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 52 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur52 : 52 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        11, (Spread90.narrow_52_5 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha (fun s v hs => (ctrl s v hs).trans (by omega))), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p52_5 x ⟨cur52, (show P.projected.natDegree ≤ 52 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 52 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur50 : 50 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        12, (Spread90.narrow_50_5 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha (fun s v hs => (ctrl s v hs).trans (by omega))), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p50_5 x ⟨cur50, (show P.projected.natDegree ≤ 51 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 52 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur48 : 48 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        13, (Spread90.narrow_48_5 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha (fun s v hs => (ctrl s v hs).trans (by omega))), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p48_5 x ⟨cur48, (show P.projected.natDegree ≤ 49 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 52 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur47 : 47 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        21, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p47_5 x ⟨cur47, (show P.projected.natDegree ≤ 47 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 52 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur45 : 45 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        20, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p45_5 x ⟨cur45, (show P.projected.natDegree ≤ 46 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 52 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur43 : 43 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        18, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p43_5 x ⟨cur43, (show P.projected.natDegree ≤ 44 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 52 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur41 : 41 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        16, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p41_5 x ⟨cur41, (show P.projected.natDegree ≤ 42 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 52 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur39 : 39 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        14, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p39_5 x ⟨cur39, (show P.projected.natDegree ≤ 40 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 52 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur36 : 36 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        12, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p36_5 x ⟨cur36, (show P.projected.natDegree ≤ 38 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 52 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur33 : 33 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        9, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p33_5 x ⟨cur33, (show P.projected.natDegree ≤ 35 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 52 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur31 : 31 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        6, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p31_5 x ⟨cur31, (show P.projected.natDegree ≤ 32 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 52 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    omega
  by_cases ha : G.graphDegree=6
  · skip
    rw [ha] at cut
    change K1_14_2_2_2_1.seedDegree N.poly < 36 at cut
    by_cases cur61 : 61 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        8, (Spread90.narrow_61_6 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha (fun s v hs => (ctrl s v hs).trans (by omega))), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p61_6 x ⟨cur61, (show P.projected.natDegree ≤ 61 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 35 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur60 : 60 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        8, (Spread90.narrow_60_6 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha (fun s v hs => (ctrl s v hs).trans (by omega))), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p60_6 x ⟨cur60, (show P.projected.natDegree ≤ 60 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 35 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur59 : 59 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        8, (Spread90.narrow_59_6 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha (fun s v hs => (ctrl s v hs).trans (by omega))), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p59_6 x ⟨cur59, (show P.projected.natDegree ≤ 59 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 35 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur58 : 58 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        8, (Spread90.narrow_58_6 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha (fun s v hs => (ctrl s v hs).trans (by omega))), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p58_6 x ⟨cur58, (show P.projected.natDegree ≤ 58 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 35 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur57 : 57 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        8, (Spread90.narrow_57_6 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha (fun s v hs => (ctrl s v hs).trans (by omega))), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p57_6 x ⟨cur57, (show P.projected.natDegree ≤ 57 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 35 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur56 : 56 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        8, (Spread90.narrow_56_6 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha (fun s v hs => (ctrl s v hs).trans (by omega))), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p56_6 x ⟨cur56, (show P.projected.natDegree ≤ 56 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 35 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur55 : 55 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        8, (Spread90.narrow_55_6 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha (fun s v hs => (ctrl s v hs).trans (by omega))), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p55_6 x ⟨cur55, (show P.projected.natDegree ≤ 55 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 35 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur54 : 54 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        9, (Spread90.narrow_54_6 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha (fun s v hs => (ctrl s v hs).trans (by omega))), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p54_6 x ⟨cur54, (show P.projected.natDegree ≤ 54 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 35 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur53 : 53 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        9, (Spread90.narrow_53_6 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha (fun s v hs => (ctrl s v hs).trans (by omega))), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p53_6 x ⟨cur53, (show P.projected.natDegree ≤ 53 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 35 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur52 : 52 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        9, (Spread90.narrow_52_6 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha (fun s v hs => (ctrl s v hs).trans (by omega))), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p52_6 x ⟨cur52, (show P.projected.natDegree ≤ 52 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 35 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur50 : 50 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        10, (Spread90.narrow_50_6 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha (fun s v hs => (ctrl s v hs).trans (by omega))), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p50_6 x ⟨cur50, (show P.projected.natDegree ≤ 51 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 35 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur48 : 48 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        10, (Spread90.narrow_48_6 loHigh hiH Crt (Far6969RescueGeometry.word M) P.parents nonempty P.geo P.terminal project (by omega) gp ha (fun s v hs => (ctrl s v hs).trans (by omega))), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p48_6 x ⟨cur48, (show P.projected.natDegree ≤ 49 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 35 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur47 : 47 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        22, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p47_6 x ⟨cur47, (show P.projected.natDegree ≤ 47 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 35 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur45 : 45 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        21, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p45_6 x ⟨cur45, (show P.projected.natDegree ≤ 46 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 35 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur43 : 43 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        19, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p43_6 x ⟨cur43, (show P.projected.natDegree ≤ 44 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 35 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur41 : 41 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        17, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p41_6 x ⟨cur41, (show P.projected.natDegree ≤ 42 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 35 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur39 : 39 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        15, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p39_6 x ⟨cur39, (show P.projected.natDegree ≤ 40 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 35 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur36 : 36 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        13, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p36_6 x ⟨cur36, (show P.projected.natDegree ≤ 38 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 35 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur33 : 33 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        10, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p33_6 x ⟨cur33, (show P.projected.natDegree ≤ 35 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 35 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    by_cases cur31 : 31 ≤ P.projected.natDegree
    · let x : Context env 2401 2703 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
        7, (fun s v hs => (ctrl s v hs).trans (by omega)), by decide, by decide, loH, hiH, noPole, res⟩
      exact valid.p31_6 x ⟨cur31, (show P.projected.natDegree ≤ 32 by omega), rfl, ha, Nat.zero_le _, by intro v hv; have he : 35 = v := Option.some.inj hv; change K1_14_2_2_2_1.seedDegree N.poly ≤ v; omega⟩
    omega
  omega
end
end Koala6978.Mid80.Books
