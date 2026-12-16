import ProximityPrize.SubmissionLower.High6990
import ProximityPrize.SubmissionLower.Narrow6990
/- Packet reduction, using the projected product argument of gunjoh001 8991a39f, Apache-2.0. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace Koala6978.Band78A1.MiddleGross6990
open Research6966 Research6969 Leaf6990
open K1_14 K1_14_3 Polynomial Finset
open K1_14_1 (PoleData CRTLift)
open Lower6960.Far6978RescueGeometry (Model Family word)
open MiddlePacket6990
open scoped Classical

def content (e a : ℕ) : ℕ :=
  if e ≤ 51 then e - 35 + a else if e = 52 then content52 a else content53 a

theorem cases6990
    {u del} {M : Model u del} {Γ} {F : Family M Γ} {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : MiddleGross6990.Packet F Crt)
    (lo : 2390 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2619)
    (graph : ProjectedProduct P.parents P.projected → P.parents.Nonempty →
      39 ≤ P.projected.natDegree → ∀ G : Pade.Row SeedField, G.primitive → G.graphDegree ≤ 6 →
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets P.parents)
        (content P.projected.natDegree G.graphDegree) → Γ.card ≤ 274758629620597812) :
    Γ.card ≤ 274758629620597812 := by
  obtain pr|⟨empty,_⟩ := P.project
  case inr =>
    have sub : Γ ⊆ P.paid := by
      intro z hz
      apply (P.cover z hz).resolve_right
      simp [empty]
    exact (card_le_card sub).trans (P.fee.trans (by decide))
  by_cases sm : P.projected.natDegree ≤ 38
  · let T := Γ \ P.paid
    have roots : ∀ z ∈ T, (P.projected.map (graphEval (M.label z))).eval (atX (F.scalar z)) = 0 := by
      intro z hz
      obtain ⟨q,hq,on⟩ := (P.cover z (mem_sdiff.mp hz).1).resolve_left (mem_sdiff.mp hz).2
      have zero := on (Polynomial.C P.projected) (pr.vanishes q hq)
      simpa [K1_14.jetAt, Polynomial.eval₂_C, Polynomial.eval_map] using zero
    have cnt := small_gross (F:=F) P.geo pr P.axes hi (sdiff_subset : T ⊆ Γ) P.seed roots (by omega) (Or.inl sm)
    have h : Γ.card ≤ T.card + P.paid.card := card_le_card_sdiff_add_card
    exact h.trans ((Nat.add_le_add_left P.fee _).trans cnt)
  have live : P.parents.Nonempty := by
    by_contra empty
    have dvd := NativeOrdinateMass.divides_of_member (D := 1) pr (fun q h => False.elim (empty ⟨q, h⟩))
    have zero := natDegree_le_of_dvd dvd (one_ne_zero : (1 : K1_14.Equation) ≠ 0)
    simp only [natDegree_one] at zero
    omega
  have pay := graph pr live (by omega)
  by_cases low : P.projected.natDegree ≤ 51
  · rcases narrow6990 Crt P lo hi pr low with done | ⟨G,gp,cap,ctl⟩
    · exact done
    exact pay G gp cap (by simpa only [content,if_pos low] using ctl)
  by_cases eq : P.projected.natDegree = 52
  · obtain ⟨G,gp,cap,ctl⟩ := high52 Crt (word M) lo hi P.parents live P.geo P.terminal pr eq.ge
    exact pay G gp cap (by simpa only [content,if_neg low,if_pos eq] using ctl)
  obtain ⟨G,gp,cap,ctl⟩ := high53 Crt (word M) lo hi P.parents live P.geo P.terminal pr (by omega)
  exact pay G gp cap (by simpa only [content,if_neg low,if_neg eq] using ctl)
#print axioms cases6990
end Koala6978.Band78A1.MiddleGross6990
