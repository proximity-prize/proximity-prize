import ProximityPrize.SubmissionLower.GraphField7044

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7044.Graph

open Polynomial MvPolynomial Finset
open K1 (I K node)
open K1_14 (L liftPoly)
open K1_14_1 (PoleData MarkResidues nodeL)
open K1_13_6 (GeoField)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (OfDim sectionIdeal)
open K1_13_6_2_4_1 (positiveDiagonal positiveDiagonal_apply)
open Low48BentCycle (diagonalExponents mixedDegree)
open Koala6971.Order2 (Source2 hasse2)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4 jetPoint)
open Koala7000.Bezout3Cap (toGeo5 ext5 ext5_colon ext5_sup_span LengthAt4 DimLE4 OfDim4
  dimLE4_bot dimLE4_of_le dimLE4_after_section one_le_lengthAt4 pointKer4)
open Koala7014.Bezout4Cap
open Koala7000.StaticDiff
open Koala7000.StaticSurface
open scoped Polynomial BigOperators Pointwise

noncomputable section

/-- Weights of G are (1,2,2,3), in addition to its separate degree. -/
def Box (f : Poly4) (d t u w a : ℤ) : Prop :=
  ∀ m ∈ f.support, (m 3 : ℤ) ≤ a ∧ (m 2 : ℤ) + 2*m 3 ≤ u ∧
    (m 1 : ℤ) + m 2 + 2*m 3 ≤ t ∧ (m 1 : ℤ) + 2*m 2 + 3*m 3 ≤ w ∧
    (m 0 : ℤ) + m 1 + m 2 + m 3 ≤ d

namespace Box
variable {f g : Poly4} {d t u w a D T U V A : ℤ}

lemma mono (h : Box f d t u w a) (hd : d ≤ D) (ht : t ≤ T) (hu : u ≤ U)
    (hw : w ≤ V) (ha : a ≤ A) : Box f D T U V A := by
  intro m hm
  have := h m hm
  omega

lemma mul (h : Box f d t u w a) (k : Box g D T U V A) :
    Box (f*g) (d+D) (t+T) (u+U) (w+V) (a+A) := by
  intro m hm
  obtain ⟨m1, h1, m2, h2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
  have hf := h m1 h1
  have hg := k m2 h2
  simp only [Finsupp.add_apply, Nat.cast_add]
  omega

lemma add (h : Box f d t u w a) (k : Box g d t u w a) : Box (f+g) d t u w a := by
  intro m hm
  exact (Finset.mem_union.mp (MvPolynomial.support_add hm)).elim (h m) (k m)

lemma neg (h : Box f d t u w a) : Box (-f) d t u w a := by
  intro m hm
  exact h m (by simpa using hm)

lemma sub (h : Box f d t u w a) (k : Box g d t u w a) : Box (f-g) d t u w a := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

lemma cmul (h : Box f d t u w a) (c : BaseField) : Box (MvPolynomial.C c*f) d t u w a := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at hm
  exact h m (MvPolynomial.mem_support_iff.mpr (fun e => hm (by rw [e, mul_zero])))

lemma box_G : Box G 1 2 2 3 1 := by
  intro m hm
  rw [G, MvPolynomial.support_X, Finset.mem_singleton] at hm
  subst m
  simp

lemma pd_mem (i : Fin 4) {m : Fin 4 →₀ ℕ} (hm : m ∈ (MvPolynomial.pderiv i f).support) :
    m + Finsupp.single i 1 ∈ f.support := by
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
  exact MvPolynomial.mem_support_iff.mpr fun h => hm (by simp [h])

lemma sep (h : Box f d t u w a) : Box (S f) (d-1) (t-1) (u-1) (w-2) a := by
  unfold S sepH
  rw [ite_eq_right (by decide : (2 : ℕ) ≠ 1)]
  apply cmul
  intro m hm
  have hx := h _ (pd_mem 2 hm)
  simp at hx
  omega

lemma pdG (h : Box f d t u w a) :
    Box (MvPolynomial.pderiv 3 f) (d-1) (t-2) (u-2) (w-3) (a-1) := by
  intro m hm
  have hx := h _ (pd_mem 3 hm)
  simp at hx
  omega

lemma step (h : Box f d t u w a) : Box (D2 f) d (t+1) (u+1) (w+1) a := by
  unfold D2
  apply add
  · apply add
    · exact (show Box (pderivX f) d t u w a from
        fun m hm => h m (support_pderivX_subset f hm)).mono le_rfl (by omega) (by omega) (by omega) le_rfl
    · have hp : Box (MvPolynomial.pderiv 0 f) (d-1) t u w a := by
        intro m hm
        have hx := h _ (pd_mem 0 hm)
        simp at hx
        omega
      have hx : Box (MvPolynomial.X 1) 1 1 0 1 0 := by
        intro m hm
        rw [MvPolynomial.support_X, Finset.mem_singleton] at hm
        subst m
        simp
      exact (hx.mul hp).mono (by omega) (by omega) (by omega) (by omega) (by omega)
  · have hp : Box (MvPolynomial.pderiv 1 f) (d-1) (t-1) u (w-1) a := by
      intro m hm
      have hx := h _ (pd_mem 1 hm)
      simp at hx
      omega
    have hx : Box (MvPolynomial.X 2) 1 1 1 2 0 := by
      intro m hm
      rw [MvPolynomial.support_X, Finset.mem_singleton] at hm
      subst m
      simp
    have hc := hx.cmul 2
    rw [map_ofNat] at hc
    exact (hc.mul hp).mono (by omega) (by omega) (by omega) (by omega) (by omega)

lemma move (h : Box f d t u w a) :
    Box (drift f) d (t+1) (u+1) (w+1) (a+1) := by
  exact (h.step.mono le_rfl le_rfl le_rfl le_rfl (by omega)).add
    ((box_G.mul h.sep).mono (by omega) (by omega) (by omega) (by omega) (by omega))

lemma start (h : Box f d t u w a) : Box (B f) d (t+1) (u+1) (w+1) a := by
  simp only [B, B1H, Dh, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
  exact h.step.neg

lemma evolve (h : Box f d t u w a) (k : Box g D T U V A) :
    Box (W f g) (D+d) (T+t) (U+u) (V+w) (A+a+1) := by
  apply add
  · exact (h.sep.mul k.move).mono (by omega) (by omega) (by omega) (by omega) (by omega)
  · have hc := h.start.move
    have hb := box_G.mul h.sep.move
    have ht := (hc.mono le_rfl le_rfl le_rfl le_rfl (show a+1 ≤ a+2 by omega)).sub
      (hb.mono (by omega) (by omega) (by omega) (by omega) (by omega))
    exact (ht.mul k.pdG).mono (by omega) (by omega) (by omega) (by omega) (by omega)

end Box

lemma box_initial {d t u w : ℕ} {f : Poly4} (h : HasCap4 f ((d,t,u,w),0)) :
    Box f d t u w 0 := by
  intro m hm
  have hx := h m hm
  simp only [Support4Cap,Set.mem_ofPred_eq] at hx
  omega

lemma box_raised {d t u w : ℤ} {R : Poly4} (h : Box R d t u w 0) (j : ℕ) :
    Box (raised R j) (1+j*d) (2+j*t) (2+j*u) (3+j*w) (j+1) := by
  induction j with
  | zero => simpa [raised] using Box.box_G
  | succ j ih =>
    simp only [raised, Nat.cast_succ, add_mul, one_mul]
    refine Box.sub ?_ ?_
    · exact (h.evolve ih).mono (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact ((h.sep.move.cmul j).mul ih).mono (by omega) (by omega) (by omega) (by omega) (by omega)

abbrev high (P : Cap4) : Class4 := (P,1)
abbrev tilt (P : Cap4) : Class4 := (addCap4 P ray3,1)

lemma cap_raised {P : Cap4} {R : Poly4} (hc : Chamber4 P) (hu : 1 ≤ P.2.2.1)
    (hR : HasCap4 R (P,0)) (j : ℕ) :
    HasCap4 (raised R j) (scaleClass4 (j+2) (high P)) := by
  obtain ⟨d,t,u,w⟩ := P
  simp only [Chamber4] at hc
  change 1 ≤ u at hu
  intro m hm
  have hx := box_raised (box_initial hR) j m hm
  simp only [scaleClass4,scaleCap4,Support4Cap,Set.mem_ofPred_eq,add_mul,mul_one]
  norm_cast at hx
  omega

lemma cap_rel {P : Cap4} {R : Poly4} (hR : HasCap4 R (P,0)) :
    HasCap4 (rel R) (tilt P) := by
  obtain ⟨d,t,u,w⟩ := P
  have hb := box_initial hR
  have h := hb.sep.mul Box.box_G
  have hk := hb.start
  apply hasCap4_sub
  · intro m hm
    have ha := h m hm
    simp only [Support4Cap,Set.mem_ofPred_eq,addCap4,ray3]
    omega
  · intro m hm
    have ha := hk m hm
    simp only [Support4Cap,Set.mem_ofPred_eq,addCap4,ray3]
    omega

end
end Koala7044.Graph
