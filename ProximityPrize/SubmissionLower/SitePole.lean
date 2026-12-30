-- Ported from Harry0597 (65f503b22) and adapted for espitau 71.16
import ProximityPrize.SubmissionLower.ContactSites
import ProximityPrize.SubmissionLower.ContactLift
import ProximityPrize.SubmissionLower.QuinticCurve
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1700000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Interp
open Atlas71 Atlas71.Multi Finset Koala29.Contact
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open K1_14_1 (PoleData nodeL MarkResidues)
open scoped Classical
variable {h : ℕ} {r : K1.I → K} {g : Decoders} {t : Finset K} {w : K}

def poleSide (D : PoleData h) (hh : h < K1.p) (i : Fin 2) :
    Side L (RootsOf (D.block i)) h :=
  Side.fromRoots (D.block i) (D.constant i) (D.slope i) (D.offset i)
    (IsAlgClosed.splits _) (D.degree i) (D.determinant i)
    (fun n hn he hz => (not_le_of_gt (he.trans_lt hh))
      (Nat.le_of_dvd hn ((CharP.cast_eq_zero_iff L K1.p n).mp hz)))

def poleSites (D : PoleData h) (hh : h < K1.p)
    (hn : ∀ j i, (D.block j).eval (nodeL i) ≠ 0) (r : K1.I → K) :
    Sites L K1.I (RootsOf (D.block 0)) (RootsOf (D.block 1)) h :=
  Sites.fromSides nodeL (fun i => algebraMap K L (r i)) (poleSide D hh 0) (poleSide D hh 1)
    (Fintype.card_fin _) ((algebraMap K L).injective.comp K1.node.injective)
    Subtype.val_injective Subtype.val_injective D.coprime (hn 0) (hn 1)

theorem poleSites_marked (D : PoleData h) (hh : h < K1.p)
    (hn : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    {T : ℕ} {z : K} (hr : MarkResidues D (z-w) (g z))
    (hc : T ≤ (marks r (g z)).card) :
    (poleSites D hh hn r).marked T (centered w z) ((centered w z)^2130706433) (liftPoly (g z)) := by
  refine ⟨⟨marks r (g z),hc,?_⟩,hr 0,hr 1⟩
  intro i hi
  change (liftPoly (g z)).eval (nodeL i) = algebraMap K L (r i)
  have h := (Finset.mem_filter.mp hi).2
  dsimp only [liftPoly,nodeL]
  rw [Polynomial.eval_map_apply,h]

theorem sites_available {B V : Polynomial K} {F : Decoders} {a T : ℕ}
    (ch : Chord r g t B V F a w) (agree : ∀ z ∈ t, T ≤ (marks r (g z)).card)
    (hh : h < K1.p) (lo : h ≤ B.natDegree) (hi : B.natDegree ≤ a+h) :
    ∃ (D : PoleData h) (hn : ∀ j i, (D.block j).eval (nodeL i) ≠ 0),
      (∀ z ∈ t, (liftPoly (g z)).natDegree ≤ 131071+h) ∧
      ∀ z ∈ t, (poleSites D hh hn r).marked T (centered w z) ((centered w z)^2130706433)
        (liftPoly (g z)) := by
  obtain ⟨D,_,hn,hr,_⟩ := Atlas71.Lift.Mixed7112.lift_charts ch lo
  refine ⟨D,hn,?_,fun z hz => poleSites_marked D hh hn (hr z hz) (agree z hz)⟩
  intro z hz
  rw [liftPoly,Polynomial.natDegree_map]
  have := ch.degree z hz
  omega
end Iris71.Geo.Radial.Interp
end
