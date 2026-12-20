import ProximityPrize.SubmissionLower.FinalEscape7039
import ProximityPrize.SubmissionLower.Obstruction7044

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2200000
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

variable {p : Poly4} {d a D t u w A B m g : ℕ}

lemma Pencil.bundle_tight (h : Pencil p d a) {H : Poly5} (hB : H.natDegree ≤ B)
    (hc : ∀ i, HasCap4 (H.coeff i) ((D,t,u,w),A))
    : let Q := bundle p u B H.coeff
      box Q ≤ ⟨D+u*(d-1),w,B,A+u*a⟩ ∧
      ∀ (J : Fin 4 → BaseField), eval J p = 0 → ∀ r : ℕ,
        eval J (specFrob (Polynomial.hasseDeriv r H)) = 0 →
        eval (spin J) (hasseZ4 r Q) = 0 := by
  let f := planes p u H
  let Q := assemble B f
  change box Q ≤ _ ∧ _
  have hf (i : ℕ) : box (f i) ≤ ⟨D+u*(d-1),w,0,A+u*a⟩ :=
    turn_bound (h.clear_cap (hc i))
  have hfree (i : ℕ) : IsZFree (f i) := fun m hm =>
    Nat.eq_zero_of_le_zero ((box_mem hm).2.2.1.trans (hf i).2.2.1)
  have hz (i : ℕ) (hi : B < i) : f i = 0 := by
    simp [f,planes,Polynomial.coeff_eq_zero_of_natDegree_lt (hB.trans_lt hi),clearE,ePart]
  have he (i : ℕ) : zCoeff i Q = f i := assembled hfree hz i
  refine ⟨assemble_box hf hz,?_⟩
  intro J hp r hv
  have hc' (i : ℕ) : eval (spin J) (f i) = eval J (leadE p) ^ u * eval J (H.coeff i) :=
    (spin_eval (deg_cap (h.clear_cap (hc i))) J).trans
      (h.clear_map (eval J) hp (deg_cap (hc i)))
  exact emitAt (q := Q) (H := H) J p7000 (eval J (leadE p)^u) r
    (fun i => (congrArg (eval (spin J)) (he i)).trans (hc' i)) hv



theorem Triad.joint_escape (h : Triad p d a)
    (ha : 1 ≤ p.degreeOf 3) (hlt : p.degreeOf 3 < p7000)
    {R : Poly4} (hR : Irreducible R) (hr : 1 ≤ (box R).r)
    (hb : 1 ≤ (box R).a)
    {pts : (Fin 4 → BaseField) → Prop} (src : Supply D t u w A B m g pts)
    (hm : u ≤ m) (hg : u ≤ g) (ht : u ≤ t) (hu : u < p7000)
    (hw : w ≤ m+g) (hs : m+g < p7000) (hrb : 1 ≤ (box R).b) (hbf : (box R).b < p7000) :
    ∃ Q : Poly4, box Q ≤ ⟨D+u*(d-1),w+u,B,A+u*a⟩ ∧
      (∀ J, pts J → eval J p = 0 → ∀ j ≤ g, eval (spin J) (hasseZ4 j Q) = 0) ∧
      ¬ R^(g+1) ∣ Q := by
  obtain ⟨H,hH,hB,hc,hv⟩ := src.witness
  let F := fun i j => (hasseZ5 i H).coeff j
  have hf (i j : ℕ) : HasCap4 (F i j) ((D,t,u,w),A) := by
    unfold F
    rw [coeff_hasseZ5]
    exact hasCap4_mono (c1 := ((D,t,u,w),A-i)) ⟨leCap4_refl _,Nat.sub_le _ _⟩ (hasCap4_hasseZ4 i (hc j))
  have hz (i j : ℕ) (hj : B < j) : F i j = 0 := by
    unfold F
    rw [coeff_hasseZ5,Polynomial.coeff_eq_zero_of_natDegree_lt (hB.trans_lt hj),map_zero]
  have hn : ∃ j, F 0 j ≠ 0 := by
    by_contra! h0
    apply hH
    refine Polynomial.ext fun j => ?_
    simpa only [F,coeff_hasseZ5,hasseZ4_zero,Polynomial.coeff_zero] using h0 j
  have hstep (i j : ℕ) : pderiv 3 (F i j) = (↑(i+1 : ℕ) : Poly4) * F (i+1) j := by
    unfold F
    rw [coeff_hasseZ5,coeff_hasseZ5,zstep]
  have hd : ∃ i ≤ m, ¬R^(g+1) ∣ bundle p u B (F i) := by
    by_contra! hbad
    exact h.joint_block ha hlt hR hr hb le_rfl hu ht hm hg hw hs (active_seed hR hrb hbf) F hf (hz 0) hn hstep hbad
  obtain ⟨i,hi,hnd⟩ := hd
  have hB' : (hasseZ5 i H).natDegree ≤ B :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (hz i)
  obtain ⟨hbox,hev⟩ := h.bundle_result hB' (hf i)
  exact ⟨_,hbox,fun J hJ hJ' j hj => hev _ hJ' j (hv _ hJ i hi j hj),hnd⟩

theorem Pencil.joint_escape (h : Pencil p d a)
    (ha : 1 ≤ p.degreeOf 3) (hlt : p.degreeOf 3 < p7000)
    {R : Poly4} (hR : Irreducible R) (hr : 1 ≤ (box R).r)
    (hb : 1 ≤ (box R).a)
    {pts : (Fin 4 → BaseField) → Prop} (src : Supply D t u w A B m g pts)
    (hm : u ≤ m) (hg : u ≤ g) (ht : u ≤ t) (hu : u < p7000)
    (hw : w ≤ m+g) (hs : m+g < p7000) (hrb : 1 ≤ (box R).b) (hbf : (box R).b < p7000) :
    ∃ Q : Poly4, box Q ≤ ⟨D+u*(d-1),w,B,A+u*a⟩ ∧
      (∀ J, pts J → eval J p = 0 → ∀ j ≤ g, eval (spin J) (hasseZ4 j Q) = 0) ∧
      ¬ R^(g+1) ∣ Q := by
  obtain ⟨H,hH,hB,hc,hv⟩ := src.witness
  let F := fun i j => (hasseZ5 i H).coeff j
  have hf (i j : ℕ) : HasCap4 (F i j) ((D,t,u,w),A) := by
    unfold F
    rw [coeff_hasseZ5]
    exact hasCap4_mono (c1 := ((D,t,u,w),A-i)) ⟨leCap4_refl _,Nat.sub_le _ _⟩ (hasCap4_hasseZ4 i (hc j))
  have hz (i j : ℕ) (hj : B < j) : F i j = 0 := by
    unfold F
    rw [coeff_hasseZ5,Polynomial.coeff_eq_zero_of_natDegree_lt (hB.trans_lt hj),map_zero]
  have hn : ∃ j, F 0 j ≠ 0 := by
    by_contra! h0
    apply hH
    refine Polynomial.ext fun j => ?_
    simpa only [F,coeff_hasseZ5,hasseZ4_zero,Polynomial.coeff_zero] using h0 j
  have hstep (i j : ℕ) : pderiv 3 (F i j) = (↑(i+1 : ℕ) : Poly4) * F (i+1) j := by
    unfold F
    rw [coeff_hasseZ5,coeff_hasseZ5,zstep]
  have hd : ∃ i ≤ m, ¬R^(g+1) ∣ bundle p u B (F i) := by
    by_contra! hbad
    exact h.wide.joint_block ha hlt hR hr hb le_rfl hu ht hm hg hw hs (active_seed hR hrb hbf) F hf (hz 0) hn hstep hbad
  obtain ⟨i,hi,hnd⟩ := hd
  have hB' : (hasseZ5 i H).natDegree ≤ B :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (hz i)
  obtain ⟨hbox,hev⟩ := h.bundle_tight hB' (hf i)
  exact ⟨_,hbox,fun J hJ hJ' j hj => hev _ hJ' j (hv _ hJ i hi j hj),hnd⟩

end
end Koala7039.Projection
