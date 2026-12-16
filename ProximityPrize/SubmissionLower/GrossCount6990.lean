import ProximityPrize.SubmissionLower.MergeGross6990
/- Gross marked estimate using the adapted gunjoh001 8991a39f geometry, Apache 2.0. -/
set_option maxHeartbeats 2200000
set_option autoImplicit false
namespace Koala6978.Band78A1.MiddlePacket6990
open K1 (I K)
open K1_14 K1_14_3 Polynomial Finset
open K1_14_4 (seedDegree)
open KoalaRect (axisDegree)
open Koala6978.ShaveS2Core
open Lower6960.Far6978RescueGeometry (Model Family)
open scoped Classical
noncomputable section

theorem small_gross {u : P1.Words} {del : Finset I} {M : Model u del} {Γ : Finset K}
    {F : Family M Γ} {parents : Finset Surface} {f : Equation} {T : Finset K}
    (geo : ∀ q ∈ parents, Parent q) (pr : ProjectedProduct parents f)
    (localW : LocalWidth parents) (hi : M.overhead.toNat ≤ 2619) (sub : T ⊆ Γ)
    (sc : seedDegree f ≤ 60000) (roots : ∀ z ∈ T, (f.map (graphEval (M.label z))).eval (atX (F.scalar z)) = 0)
    (dg : f.natDegree ≤ 51)
    (cash : f.natDegree ≤ 38 ∨ ∀ H : Equation, H ∣ f → Irreducible H → H.natDegree ≤ 34 ∨ axisDegree H 1 < 2510) :
    T.card + 149400000000000000 ≤ 274758629620597812 := by
  rcases cash with sm|alt
  · have h := recursive_pay (F:=F) 0 regularL 63 le_rfl regular_add hi _ sub pr.primitive
      pr.separable (by omega) le_rfl sc
      (fun H d i => regular_cost _ _ (factor_width geo pr localW d i)) roots
    have bound : ∀ j : Fin 39, (0+coeffP 63)*60000 + regularL j.val + 2*j.val^2 +
        149400000000000000 ≤ 274758629620597812 := by decide +kernel
    exact (Nat.add_le_add_right (h.trans (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ sc) _) _)) _).trans (bound ⟨_,Nat.lt_succ_of_le sm⟩)
  · have h := recursive_pay (F:=F) 0 splitL 51 (by decide) split_add hi _ sub pr.primitive
      pr.separable dg le_rfl sc
      (fun H d i => split_cost _ _ ((natDegree_le_of_dvd d pr.primitive.ne_zero).trans dg)
        (factor_width geo pr localW d i) (alt H d i)) roots
    have bound : ∀ j : Fin 52, (0+coeffP 63)*60000 + splitL j.val + 2*j.val^2 +
        149400000000000000 ≤ 274758629620597812 := by decide +kernel
    exact (Nat.add_le_add_right (h.trans (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ sc) _) _)) _).trans (bound ⟨_,Nat.lt_succ_of_le dg⟩)
#print axioms small_gross
end
end Koala6978.Band78A1.MiddlePacket6990
