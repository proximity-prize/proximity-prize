import ProximityPrize.SubmissionLower.MiddleGross6990
import ProximityPrize.SubmissionLower.GrossCount6990
import ProximityPrize.SubmissionLower.AxisNarrow91
/- Adapted from gunjoh001 8991a39f Apache-2.0. Price each factor by its parent equation. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Koala6978.Band78A1.MiddleGross6990
open Research6966
open K1_14 K1_14_3 Polynomial Finset
open K1_14_1 (PoleData CRTLift)
open Lower6960.Far6978RescueGeometry (Model Family word)
open Research6966.AxisWitness89 MiddlePacket6990
open KoalaRect (axisDegree)
open scoped Classical

theorem narrow6990
    {u del} {M : Model u del} {Γ} {F : Family M Γ} {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : MiddleGross6990.Packet F Crt)
    (loH : 2390 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2619)
    (pr : ProjectedProduct P.parents P.projected)
    (hi : P.projected.natDegree ≤ 51) :
    Γ.card ≤ 274758629620597812 ∨ ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 6 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets P.parents)
        (P.projected.natDegree-35+G.graphDegree) := by
  by_cases cash : ∀ H : Equation, H ∣ P.projected → Irreducible H →
      H.natDegree ≤ 34 ∨ axisDegree H 1 < 2510
  · left
    let T := Γ \ P.paid
    have roots : ∀ z ∈ T, (P.projected.map (graphEval (M.label z))).eval (atX (F.scalar z)) = 0 := by
      intro z hz
      obtain ⟨q,hq,on⟩ := (P.cover z (mem_sdiff.mp hz).1).resolve_left (mem_sdiff.mp hz).2
      have zero := on (Polynomial.C P.projected) (pr.vanishes q hq)
      simpa [K1_14.jetAt, Polynomial.eval₂_C, Polynomial.eval_map] using zero
    have cnt := small_gross (F:=F) P.geo pr P.axes hiH (sdiff_subset : T ⊆ Γ) P.seed roots hi (Or.inr cash)
    have h : Γ.card ≤ T.card + P.paid.card := card_le_card_sdiff_add_card
    exact h.trans ((Nat.add_le_add_left P.fee _).trans cnt)
  push Not at cash
  obtain ⟨H,dv,ir,big,hz⟩ := cash
  have hc := factor_width P.geo pr P.axes dv ir
  obtain ⟨R,eq⟩ := dv
  have h : 34 ≤ H.natDegree := by omega
  obtain ⟨q,hq,pq,iq⟩ := projected_factor89 P.geo pr eq ir h
  have hr := right_ne_zero_of_mul (eq ▸ pr.primitive.ne_zero : H*R ≠ 0)
  have same (r : Surface) (mem : r∈P.parents) (y v z : SeedClosure)
      (hit : OnSeedFibre q y v) (bad : OnSeedFibre r y z) : v=z := by
    by_contra neq
    exact AxisNarrow91.multiple loH hiH Crt (word M) (P.geo _ hq) (P.geo _ mem)
      (P.terminal _ hq) (P.terminal _ mem) pq iq h hz hit bad neq
  obtain ⟨G,gp,N,owner⟩ := scalar_row89 (P.geo _ hq) (same _ hq)
  obtain ⟨U,up,cap,T,good⟩ := AxisNarrow91.single loH hiH Crt (word M) (P.geo _ hq)
    (P.terminal _ hq) pq ir h hz (by omega) gp N owner
  have bound := control_pair89 (P.geo _ hq) pq iq pr eq T good same
  refine Or.inr ⟨U,up,cap,?_⟩
  intro s v ok
  have deg := congrArg natDegree eq
  rw [natDegree_mul ir.ne_zero hr] at deg
  exact (bound s v ok).trans (by omega)
#print axioms narrow6990
end Koala6978.Band78A1.MiddleGross6990
