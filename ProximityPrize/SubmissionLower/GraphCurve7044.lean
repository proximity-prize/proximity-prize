import ProximityPrize.SubmissionLower.GraphJet7044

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

lemma deg_pos {C : Ideal Poly4} (hP : C.IsPrime) (hdim : DimLE4 C 1)
    (hnd0 : ¬ DimLE4 C 0) {pt : Fin 4 → BaseField} (hon : C ≤ pointKer4 pt)
    {P : Cap4} (hc : Chamber4 P) (hu : 1 ≤ P.2.2.1) :
    1 ≤ curveDeg4 C (high P) := by
  by_cases h : MvPolynomial.X 3 - MvPolynomial.C (pt 3) ∈ C
  · refine (one_le_curveDeg4_J0_of_vertical hP hdim hnd0 hon h).trans
      (curveDeg4_mono hdim chamber4_J0 hc (c2 := high P) ?_)
    exact ⟨(high_unit hc hu).1, Nat.zero_le _⟩
  · exact (one_le_curveDeg4_U_of_domZ hP hdim hon h).trans
      (curveDeg4_mono hdim chamber4_U hc (leClass4_trans (by unfold leClass4 leCap4; decide)
        (high_unit hc hu)))

lemma curve_countS {α : Type*} {k : ℕ} {w : I → K} {Γ : Finset α}
    (F : ScalarFam k w Γ) (hk_lo : b7000 ≤ k) (hk_hi : k ≤ b7000 + 4527)
    {C : Ideal Poly4} (hP : C.IsPrime) (hdim : DimLE4 C 1)
    {P : Cap4} (hc : Chamber4 P) (hu : 1 ≤ P.2.2.1)
    {R : Poly4} (hR : HasCap4 R (P,0))
    (hdeg : 1 ≤ curveDeg4 C (high P))
    {T : Finset α} (hsub : T ⊆ Γ)
    (honC : ∀ γ ∈ T, C ≤ pointKer4 (alongS F γ))
    (honR : ∀ γ ∈ T, MvPolynomial.eval (staticJetPointS F γ) R = 0)
    (hsep : ∀ γ ∈ T, MvPolynomial.eval (staticJetPointS F γ) (S R) ≠ 0) :
    (T.card : ℚ) ≤ 2 * (k : ℚ) * curveDeg4 C (high P) := by
  classical
  have hkT : k < T7000 := by dsimp [b7000,T7000] at *; omega
  have hkp : k < p7000 := by dsimp [b7000,p7000] at *; omega
  have hk : 3 ≤ k := by dsimp [b7000] at *; omega
  have hRZ := isZFree_of_hasCap4 hR
  have hd : ∀ γ ∈ T, (F.scalar γ).natDegree ≤ k := fun γ hγ => F.deg_le γ (hsub hγ)
  have hhits : ∀ γ ∈ T, T7000 ≤ (Finset.univ.filter fun i : I =>
      (F.scalar γ).eval (node i) = w i).card := fun γ hγ => F.hits γ (hsub hγ)
  have hfib : ∀ i : I, (∃ γ ∈ T, (F.scalar γ).eval (node i) ≠ w i) →
        ((T.filter fun γ => (F.scalar γ).eval (node i) = w i).card : ℚ) ≤
          (k : ℚ) * curveDeg4 C (high P) := by
    intro i hi
    obtain ⟨γ0,h0,hmiss⟩ := hi
    let Q := cut R k (nodeL i) (algebraMap K L (w i))
    have hev : ∀ γ ∈ T, MvPolynomial.eval (alongS F γ) Q = 0 ↔
        (F.scalar γ).eval (node i) = w i := by
      intro γ hγ
      have hdl : (liftPoly (F.scalar γ)).natDegree ≤ k := by
        rw [liftPoly, Polynomial.natDegree_map]
        exact hd γ hγ
      have hr : MvPolynomial.eval (polyJetPoint (liftPoly (F.scalar γ))) R = 0 := honR γ hγ
      have hs : MvPolynomial.eval (polyJetPoint (liftPoly (F.scalar γ))) (S R) ≠ 0 := hsep γ hγ
      have hv : (liftPoly (F.scalar γ)).eval (nodeL i) = algebraMap K L ((F.scalar γ).eval (node i)) := by
        rw [liftPoly,nodeL,Polynomial.eval_map_apply]
      dsimp only [alongS, Q]
      rw [eval_cut hRZ hr hs hkp _ _ hdl, hv, mul_eq_zero,
        or_iff_right (pow_ne_zero _ hs)]
      constructor
      · intro hz
        have he := IsFractionRing.injective (Polynomial L) BaseField
          (hz.trans (map_zero _).symm)
        exact (algebraMap K L).injective (sub_eq_zero.mp (Polynomial.C_eq_zero.mp he))
      · intro he
        rw [he, sub_self, map_zero, map_zero]
    have hn : Q ∉ C := fun h => hmiss ((hev γ0 h0).mp (RingHom.mem_ker.mp (honC γ0 h0 h)))
    have hcut := curve_proper_cut_countS hP hdim (chamber4_scale hc k)
      (cap_cut hc hu hR hk (nodeL i) (algebraMap K L (w i))) hn (alongS F) (alongS_inj F)
      (Γ_C := T.filter fun γ => (F.scalar γ).eval (node i) = w i)
      ((Finset.filter_subset _ _).trans hsub)
      (fun γ hγ => honC γ (Finset.mem_filter.mp hγ).1)
      (fun γ hγ => (hev γ (Finset.mem_filter.mp hγ).1).mpr (Finset.mem_filter.mp hγ).2)
    exact hcut.trans_eq (curveDeg4_scale hdim hc (c := high P) k)
  let D := (k : ℚ) * curveDeg4 C (high P)
  have hinc := incidence_bound hkT w F.scalar (F.distinct.mono hsub) hd hhits ⌊D⌋₊
    (fun i hi => Nat.le_floor (hfib i hi))
  have hi : 43239 * (T.card - 1) ≤ 83307 * ⌊D⌋₊ :=
    (Nat.mul_le_mul_right _ (show 43239 ≤ T7000 - k by simp [T7000,b7000] at *; omega)).trans hinc
  have hd1 : (3:ℚ) ≤ (k:ℚ) := by exact_mod_cast hk
  have hd2 : 3 ≤ D := hd1.trans (le_mul_of_one_le_right (by positivity) hdeg)
  have he : 43239 * T.card ≤ 83307 * ⌊D⌋₊ + 43239 := by omega
  have he' : 43239 * (T.card:ℚ) ≤ 83307 * (⌊D⌋₊:ℚ) + 43239 := by exact_mod_cast he
  have hkbig : 131071 ≤ k := hk_lo
  have hdk : (131071:ℚ) ≤ D :=
    le_trans (by exact_mod_cast hkbig : (131071:ℚ) ≤ k) (le_mul_of_one_le_right (by positivity) hdeg)
  change _ ≤ 2 * (k:ℚ) * _
  rw [mul_assoc]
  change _ ≤ 2 * D
  linarith [Nat.floor_le (show 0 ≤ D by linarith)]

lemma curve_count {u del} (M : P1.ModelAt 35541 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) (hhi : M.overhead ≤ 4527)
    {C : Ideal Poly4} (hP : C.IsPrime) (hdim : DimLE4 C 1)
    {P : Cap4} (hc : Chamber4 P) (hu : 1 ≤ P.2.2.1)
    {R : Poly4} (hR : HasCap4 R (P,0))
    (hdeg : 1 ≤ curveDeg4 C (high P))
    {T : Finset K} (hsub : T ⊆ Γ)
    (honC : ∀ γ ∈ T, C ≤ pointKer4 (along M F γ))
    (honR : ∀ γ ∈ T, MvPolynomial.eval (staticJetPoint M F γ) R = 0)
    (hsep : ∀ γ ∈ T, MvPolynomial.eval (staticJetPoint M F γ) (S R) ≠ 0) :
    (T.card : ℚ) ≤ 2 * ((b7000 + M.overhead.toNat : ℕ) : ℚ) * curveDeg4 C (high P) :=
  curve_countS (ScalarFam.ofModel M F) (Nat.le_add_right _ _) (by omega)
    hP hdim hc hu hR hdeg hsub honC honR hsep

end
end Koala7044.Graph
