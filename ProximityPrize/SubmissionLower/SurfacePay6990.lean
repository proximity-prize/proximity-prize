import ProximityPrize.SubmissionLower.Join6990
import ProximityPrize.SubmissionLower.Jet6990
/- Adapted from gunjoh001 8991a39f OrdinaryCellS2, Apache-2.0. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Koala6978.Band78A1.MiddleGross6990
open Research6966 Research6969 Leaf6990
open K1_14 K1_14_3 Polynomial Finset
open K1_14_1 (PoleData CRTLift)
open Lower6960.Far6978RescueGeometry (Model Family)
open MiddlePacket6990 Koala6978.ShaveS2Core
open scoped Classical
variable {u : P1.Words} {del : Finset K1.I} {M : Model u del} {Γ : Finset K1.K}
  {F : Family M Γ} {D : PoleData M.overhead.toNat} {Crt : CRTLift D}

theorem surface_on {P : Packet F Crt} {G : Pade.Row SeedField} {H J : Equation}
    (N : PadeNativeQuotient.Native G)
    (S : Off6990.Parts F (Γ \ P.paid) P.parents N.poly P.projected H J)
    (gp : G.primitive) (nl : 2 ≤ G.graphDegree)
    (seen : NativeWitnessBank.witnessed N (NearBook.owning N.poly P.parents) H)
    (hi : M.overhead.toNat ≤ 2619) {s b v : ℕ}
    (wp : 0<s) (cap : K1_14_2_2_2_1.seedDegree N.poly ≤ s)
    (char : (2*G.graphDegree-1)*s < K1.p) (grade : P.projected.natDegree ≤ b)
    (price : K1_14_4.seedDegree H ≤ v) :
    S.onLabels.card ≤ Jet6990.grossStart G.graphDegree s (b-J.natDegree) v 0 := by
  have hd := S.degree
  have hv := (JointProjection.remainder (Or.inl seen.1) S.divides).2.trans price
  refine Jet6990.start_bound (T₀ := S.onLabels) F N gp nl wp
    ((K1_14_2_2_2_1.seedDegree_le ..).mp cap) char (S.onSub.trans sdiff_subset) hi
    S.nz (by omega) hv ?_ (Subset.rfl) (by omega) ?_
  · intro z hz
    obtain ⟨q,hq,atQ⟩ := S.onSurface z hz
    exact NativeGraphMarks.mark_law N gp (mem_filter.mp hq).2 atQ
  · intro z hz
    simpa [NonlinearMarkRows.evaluate,NativeSurfaceCount.label,K1_14.graphEval,Polynomial.eval_map] using S.onRoots z hz
#print axioms surface_on
end Koala6978.Band78A1.MiddleGross6990
