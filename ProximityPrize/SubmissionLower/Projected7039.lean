import ProximityPrize.SubmissionLower.Unpack7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7039.Projection
open MvPolynomial Finset
open Koala7000.IsolatedJet22J (BaseField Poly4 p7000 jetPoint)
open K1 (K)
open Koala7000.Cascade26A
open Koala7000.FloorBeforeFrob
open Koala7000.StaticDiff (IsZFree zCoeff isZFree_zCoeff)
open Koala7014.Bezout4Cap
open Koala7034
open scoped Classical BigOperators

noncomputable section

lemma eval_as_z (q : Poly4) (v : Fin 4 → BaseField) (B : ℕ) (h : q.degreeOf 3 ≤ B) :
    eval v q = ∑ j ∈ range (B+1), eval v (zCoeff j q) * (v 3)^j := by
  have hs := congrArg (eval v) (Koala7000.StaticDiff.sum_zCoeff_eq q)
  simp only [map_sum,map_mul,map_pow,eval_X] at hs
  refine hs.symm.trans (Finset.sum_subset (range_mono (Nat.succ_le_succ h)) ?_)
  intro j _ hj
  have hlt : q.degreeOf 3 < j := by rw [mem_range] at hj;omega
  have hz : zCoeff j q = 0 := by
    unfold zCoeff
    apply sum_eq_zero
    intro m hm
    obtain ⟨hm1,hm2⟩ := mem_filter.mp hm
    have hle : m 3 ≤ q.degreeOf 3 := (box_mem hm1).2.2.1
    omega
  rw [hz,map_zero,zero_mul]

variable {p : Poly4} {d a D t u w A B : ℕ}
def planes (p : Poly4) (u : ℕ) (H : Poly5) (i : ℕ) : Poly4 :=
  rename turn (clearE p u (H.coeff i))

lemma emit {q : Poly4} {H : Poly5} (J V : Fin 4 → BaseField) (n : ℕ) (Hn : V 3 = J 3 ^ n) (c : BaseField)
    (hv : ∀ i, eval V (zCoeff i q) = c * eval J (H.coeff i)) (r : ℕ)
    (hZ : eval J (Polynomial.eval (MvPolynomial.X 3 ^ n) (Polynomial.hasseDeriv r H)) = 0) :
    eval V (hasseZ4 r q) = 0 := by
  let N := max ((hasseZ4 r q).degreeOf 3) (Polynomial.hasseDeriv r H).natDegree
  rw [eval_as_z _ _ N (le_max_left _ _)]
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (le_max_right _ _ : _ ≤ N)),map_sum] at hZ
  refine Eq.trans ?_ (show c * _ = 0 from
    (congrArg (fun z => c * z) hZ).trans (mul_zero _))
  rw [Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [zCoeff_hasseZ4,Algebra.smul_def,map_mul,hv,
    Polynomial.hasseDeriv_coeff,map_natCast,map_pow,eval_X]
  rw [Hn]
  rw [mul_left_comm, mul_assoc c]

lemma emitAt {q : Poly4} {H : Poly5} (J : Fin 4 → BaseField) (n : ℕ)
    (c : BaseField) (r : ℕ) :
    let V := ![J 3,J 0,J 1,J 3 ^ n]
    (∀ i, eval V (zCoeff i q) = c * eval J (H.coeff i)) →
    eval J ((Polynomial.evalRingHom (MvPolynomial.X 3 ^ n)) (Polynomial.hasseDeriv r H)) = 0 →
    eval V (hasseZ4 r q) = 0 := by
  exact fun hv hZ => emit (q := q) (H := H) J _ n rfl c hv r hZ

lemma Pencil.project (h : Pencil p d a) {H : Poly5} (hB : H.natDegree ≤ B)
    (hc : ∀ i, HasCap4 (H.coeff i) ((D,t,u,w),A))
    (hn : ∃ i, ¬p ∣ H.coeff i) :
    ∃ Q : Poly4, Q ≠ 0 ∧ box Q ≤ ⟨D+u*(d-1),w,B,A+u*a⟩ ∧
      ∀ (J : Fin 4 → BaseField), eval J p = 0 → ∀ r : ℕ,
        eval J (specFrob (Polynomial.hasseDeriv r H)) = 0 →
        eval (spin J) (hasseZ4 r Q) = 0 := by
  let f := planes p u H
  let Q := assemble B f
  have hf (i : ℕ) : box (f i) ≤ ⟨D+u*(d-1),w,0,A+u*a⟩ :=
    turn_bound (h.clear_cap (hc i))
  have hfree (i : ℕ) : IsZFree (f i) := fun m hm =>
    Nat.eq_zero_of_le_zero ((box_mem hm).2.2.1.trans (hf i).2.2.1)
  have hz (i : ℕ) (hi : B < i) : f i = 0 := by
    simp [f,planes,Polynomial.coeff_eq_zero_of_natDegree_lt (hB.trans_lt hi),clearE,ePart]
  have he (i : ℕ) : zCoeff i Q = f i := assembled hfree hz i
  refine ⟨Q,?_,assemble_box hf hz,?_⟩
  · obtain ⟨i,hi⟩ := hn
    have hk : (H.coeff i).degreeOf 2 ≤ u := deg_cap (hc i)
    intro h0
    have h1 : f i = 0 := by rw [← he i,h0];simp [zCoeff]
    exact h.clear_ne hk hi (rename_injective _ turn.injective (h1.trans (map_zero _).symm))
  intro J hp r hv
  have hc' (i : ℕ) : eval (spin J) (f i) = eval J (leadE p) ^ u * eval J (H.coeff i) :=
    (spin_eval (deg_cap (h.clear_cap (hc i))) J).trans
      (h.clear_map (eval J) hp (deg_cap (hc i)))
  exact emitAt (q := Q) (H := H) J p7000 (eval J (leadE p)^u) r
    (fun i => (congrArg (eval (spin J)) (he i)).trans (hc' i)) hv

end
end Koala7039.Projection
