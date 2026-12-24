-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart089

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
variable {F : Type*} [Field F]
local notation "η" => algebraMap F[X] (FractionRing F[X])
variable {m n d : ℕ} {U G f : F[X]} {q P r : Polynomial F[X]} {S H : Finset F}
theorem nodes_ne (S : Finset F) : nodes S ≠ 0 := (monic_prod_X_sub_C id S).ne_zero
theorem nodes_deg (S : Finset F) : (nodes S).natDegree = S.card := by
  unfold nodes
  rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C i)]
  simp
theorem vanishes (hh : ∀ x ∈ H, f.eval x = 0) : nodes H ∣ f := by
  induction H using Finset.induction_on generalizing f with
  | empty => simp [nodes]
  | @insert i H hi ih =>
    obtain ⟨a,rfl⟩ := dvd_iff_isRoot.mpr (show f.IsRoot i from hh i (mem_insert_self ..))
    unfold nodes
    rw [prod_insert hi]
    apply mul_dvd_mul (dvd_refl _)
    apply ih
    intro y hy
    have he := hh y (mem_insert_of_mem hy)
    rw [eval_mul,eval_sub,eval_X,eval_C] at he
    exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr (ne_of_mem_of_not_mem hy hi))
theorem root_chain (hf : q.eval f = 0) :
    (byCoeff (speed F) q).eval f + (derivative q).eval f * derivative f = 0 := by
  have he (p : F[X]) : speed F ((algebraMap F[X] F[X]) p) =
      (algebraMap F[X] F[X]) (speed F p) := rfl
  have hz : eval f (q.map (algebraMap F[X] F[X])) = 0 := by
    simpa only [Algebra.algebraMap_self,Polynomial.map_id] using hf
  simpa only [Algebra.algebraMap_self,Polynomial.map_id,speed_eq] using rule_root he hz
theorem form_dvd {a b c t : F[X]} (ha : t ∣ a) (hb : t ∣ b) (hc : t ∣ c) :
    t ∣ (form a b c).content := by
  apply dvd_content_iff_C_dvd.mpr
  exact dvd_add (dvd_add (_root_.map_dvd C ha)
    (dvd_mul_of_dvd_left (_root_.map_dvd C hb) X)) (dvd_mul_of_dvd_left (_root_.map_dvd C hc) _)
theorem hit_divides (hh : H ⊆ S)
    (hu : ∀ x ∈ H, f.eval x = U.eval x) (hf : q.eval f = 0) :
    nodes H * (derivative q).eval f ∣
    (form (eval f ((X - C U) * derivative q))
      (eval f (C (nodes S) * byCoeff (speed F) q))
      (eval f (C (nodes S) * derivative q))).content := by
  have hm : nodes H ∣ f - U := vanishes fun x hx => by rw [eval_sub,hu x hx,sub_self]
  have hp : nodes H ∣ nodes S := prod_dvd_prod_of_subset _ _ _ hh
  rw [eval_mul,eval_sub,eval_X,eval_C,eval_mul,eval_C,eval_mul,eval_C,
    eq_neg_of_add_eq_zero_left (root_chain hf)]
  exact form_dvd (mul_dvd_mul hm (dvd_refl _))
    (mul_dvd_mul hp (dvd_neg.mpr (dvd_mul_right ..))) (mul_dvd_mul hp (dvd_refl _))
end Koala73.Polar
end
end
