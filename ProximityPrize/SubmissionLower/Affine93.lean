/- Adapted for Koala6993 (A = 179506, window 2412..2669) from the 69.92
   middle-window proof (Codex GPT-6 math lane) and gunjoh001's Apache-2.0
   sources (8991a39f, d4cc60c3, e02d44a6, c11d6c77). -/
import ProximityPrize.SubmissionLower.Off93
import ProximityPrize.SubmissionLower.Tail93
import ProximityPrize.SubmissionLower.NativeAffineShave6978

/- Codex GPT-6 math lane. The tight NativeAffineTariff floor and the
coefficient transfer used by MiddleDispatch6990 suffice for grade one. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Koala6993.Middle93
open K1 (K I)
open K1_14 (Equation)
open K1_14_3 (Surface SeedField)
open Research6966 Research6969
open PadeNativeQuotient (Native axis)
open Koala6978.NativeAffineShave (tightAffineFee price_floor_tight)
open K1_14_2_2_2_1 (seedDegree_le)
noncomputable section
open scoped Classical

theorem affine93 {mx:ℕ} {u:P1.Words} {del:Finset I} {M:P1.ModelAt mx u del}
    {Γ T:Finset K} {F:P1.FamilyAt 179506 M Γ} {parents:Finset Surface}
    (sub:T⊆Γ) (hi:M.overhead.toNat≤2669) {G:Pade.Row SeedField} (N:Native G)
    {f H J:Equation} (S:Research6969.Off93.Parts F T parents N.poly f H J)
    (gp:G.primitive) (aff:G.graphDegree=1) (cap:∀ z,axis N.poly z≤69)
    (off:J.natDegree≤23) {w:ℕ} (width:w≤4193) :
    S.onLabels.card+chargeOff w J.natDegree+152700002149680000≤274740684965377448 := by
  have own : NativeAffineRows.Owned F S.onLabels (NearBook.owning N.poly parents) N := by
    intro z hz
    obtain ⟨q,hq,onq⟩ := S.onSurface z hz
    exact ⟨q,hq,(Finset.mem_filter.mp hq).2,onq⟩
  have seed := (Oct86.seedDegree_le_axis_sum N.poly).trans (Nat.add_le_add (cap 0) (cap 1))
  have total j i : (N.poly.coeff j).coeff i ∈ MvPolynomial.restrictWeightAtMost (fun _ => 1) 138 := by
    apply MvPolynomial.mem_restrictWeightAtMost.mpr
    intro m hm
    rw [← Finsupp.degree_eq_weight_one]
    exact (MvPolynomial.le_totalDegree hm).trans ((seedDegree_le N.poly 138).mp seed j i)
  have paid:=price_floor_tight F (S.onSub.trans sub) N gp aff 138 total (by decide)
    133740 (by omega) (by decide) (by decide) (by decide) own
  have all : ∀ i:Fin 24,tightAffineFee 179506 133740 138 + chargeOff 4193 i.val +
      152700002149680000 ≤ 274740684965377448 := by decide +kernel
  exact (Nat.add_le_add_right (Nat.add_le_add paid (Nat.mul_le_mul_right _ width)) _).trans
    (all ⟨J.natDegree,by omega⟩)
#print axioms affine93
end
end Koala6993.Middle93
