import ProximityPrize.SubmissionLower.MergeFactor6990
/- Factor selection adapts gunjoh001's AxisFactor89 (8991a39f, Apache 2.0).
   Use a local equation for each parent instead of a sum of widths. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 25000
namespace Koala6978.Band78A1.MiddlePacket6990
open K1 (K I p)
open K1_14 K1_14_3 Polynomial Finset
open K1_14_4 (seedDegree)
open KoalaRect (axisDegree)
open Research6966 Research6969 Research6966.AxisWitness89
open Koala6978.ShaveS2Core
open Lower6960.Far6978RescueGeometry (Model Family)
open scoped Classical
noncomputable section

def LocalWidth (parents : Finset Surface) : Prop :=
  ∀ q ∈ parents, ∃ T : Equation, T ≠ 0 ∧ C T ∈ q.asIdeal ∧ axisDegree T 1 ≤ 4559

theorem factor_width {parents : Finset Surface} (geo : ∀ q ∈ parents, Parent q)
    {f H : Equation} (pr : ProjectedProduct parents f) (localW : LocalWidth parents)
    (dvd : H ∣ f) (ir : Irreducible H) : axisDegree H 1 ≤ 4559 := by
  have hp := isPrimitive_of_dvd pr.primitive dvd
  have pos : H.natDegree ≠ 0 := fun h => ir.not_isUnit (JointOwnership.zero_grade_unit hp h)
  obtain ⟨B,eq⟩ := dvd
  have bp := isPrimitive_of_dvd pr.primitive (show B∣f from ⟨H,eq.trans (mul_comm ..)⟩)
  have dk := congrArg natDegree eq
  rw [natDegree_mul hp.ne_zero bp.ne_zero] at dk
  obtain ⟨q,hq,out⟩ : ∃ q ∈ parents, C B ∉ q.asIdeal := by
    by_contra! h
    have := natDegree_le_of_dvd (NativeOrdinateMass.divides_of_member pr h) bp.ne_zero
    omega
  have hit := pr.vanishes q hq
  rw [eq,map_mul] at hit
  have own := (q.isPrime.mem_or_mem hit).resolve_right out
  obtain ⟨A,ap,ai,_⟩ := irreducible_sheet89 (geo q hq)
  have ass := ai.associated_of_dvd ir (cut_ground ap own)
  obtain ⟨T,tn,mem,cap⟩ := localW q hq
  obtain ⟨R,er⟩ := ass.dvd'.trans (cut_ground ap mem)
  have rn := right_ne_zero_of_mul (er ▸ tn : H*R ≠ 0)
  rw [er,KoalaRect.axisDegree_mul hp.ne_zero rn] at cap
  omega

def grossH (i : ℕ) := p * max (coeffP i) (64*i)
def regularL (i : ℕ) := 4559 * grossH i
def splitL (i : ℕ) := 4559 * (grossH (min i 34) + grossH (i-34))

theorem regular_add (a b : ℕ) (le : a+b ≤ 63) : regularL a + regularL b ≤ regularL (a+b) := by
  have t : ∀ i j : Fin 64, i.val+j.val ≤ 63 →
      regularL i.val + regularL j.val ≤ regularL (i.val+j.val) := by decide +kernel
  exact t ⟨a,by omega⟩ ⟨b,by omega⟩ le

theorem split_add (a b : ℕ) (le : a+b ≤ 51) : splitL a + splitL b ≤ splitL (a+b) := by
  have t : ∀ i j : Fin 52, i.val+j.val ≤ 51 →
      splitL i.val + splitL j.val ≤ splitL (i.val+j.val) := by decide +kernel
  exact t ⟨a,by omega⟩ ⟨b,by omega⟩ le

theorem regular_cost (i x : ℕ) (le : x ≤ 4559) : net 0 i * x ≤ regularL i := by
  have h : net 0 i ≤ grossH i := by
    unfold net grossH
    rw [Nat.sub_zero,mul_comm (coeffP i)]
    exact Nat.mul_le_mul_left _ (le_max_left ..)
  rw [mul_comm]
  exact Nat.mul_le_mul le h

theorem split_cost (i x : ℕ) (hi : i ≤ 51) (le : x ≤ 4559) (alt : i ≤ 34 ∨ x < 2510) :
    net 0 i * x ≤ splitL i := by
  rcases alt with sm|sm
  · unfold splitL
    rw [min_eq_left sm]
    exact (regular_cost i x le).trans (Nat.mul_le_mul_left _ (Nat.le_add_right ..))
  have t : ∀ j : Fin 52, net 0 j.val * 2509 ≤ splitL j.val := by decide +kernel
  exact (Nat.mul_le_mul_left _ (show x ≤ 2509 by omega)).trans (t ⟨i,by omega⟩)

#print axioms factor_width
#print axioms regular_add
#print axioms split_add
#print axioms split_cost
end
end Koala6978.Band78A1.MiddlePacket6990
