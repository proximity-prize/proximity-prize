import ProximityPrize.SubmissionLower.GraphDegree7044
import ProximityPrize.SubmissionLower.GraphCurve7044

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


open Koala7014.CascadePair

def exceptional (R : Poly4) (j : ℕ) (pt : Fin 4 → BaseField) : Prop :=
  ∃ D : Ideal Poly4, (oldLocus R j).IsMinimalPrime D ∧ (∀ f ∈ D, flowH 2 R f ∈ D) ∧ D ≤ pointKer4 pt

lemma graph_countS {α : Type*} {k : ℕ} {w : I → K} {Γ : Finset α}
    (F : ScalarFam k w Γ) (hk_lo : b7000 ≤ k) (hk_hi : k ≤ b7000 + 4527)
    {P : Cap4} (hc : Chamber4 P) (hu : 1 ≤ P.2.2.1)
    {R : Poly4} (hir : Irreducible R) (hR : HasCap4 R (P,0))
    (hs : S R ∉ staticSurfaceIdeal R)
    {j : ℕ} (hej : j+2 = k)
    (hproper : numH 2 R (j+1) ∉ staticSurfaceIdeal R)
    {T : Finset α} (hsub : T ⊆ Γ)
    (hdeg : ∀ γ ∈ T, (liftPoly (F.scalar γ)).natDegree ≤ k)
    (honR : ∀ γ ∈ T, MvPolynomial.eval (staticJetPointS F γ) R = 0)
    (hsep : ∀ γ ∈ T, MvPolynomial.eval (staticJetPointS F γ) (S R) ≠ 0)
    (hgood : ∀ γ ∈ T, ¬ exceptional R j (staticJetPointS F γ)) :
    (T.card : ℚ) ≤ ((k : ℚ)+1) * k * (mix P : ℚ) := by
  classical
  have hZ := isZFree_of_hasCap4 hR
  obtain ⟨ha,hsA,hfree⟩ := proper_image hir hZ hs
  have hnd := proper_rel hZ hs
  have hd : raised R j ∉ active R := fun h => hproper ((hfree _ (isZFree_numH 2 hZ _)).mp
    ((lift_iff hZ ha (inside R (contains_rel R)) hsA j).mpr h))
  obtain ⟨hd2,hnd1⟩ := minimalPrime_pair_dim2 hir hnd (active_min ha hsA)
  have hsum := sum_degrees hc hu hir hR hnd ha hsA hd
  rw [hej] at hsum
  have hse : ∀ γ ∈ T, S R ∉ pointKer4 (alongS F γ) := by
    intro γ hγ hm
    have he : MvPolynomial.eval (jump (liftPoly (F.scalar γ))) (S R) = 0 := RingHom.mem_ker.mp hm
    rw [old_eval (isZFree_sepH 2 hZ)] at he
    exact hsep γ hγ he
  have hz : ∀ γ ∈ T, ∀ m, j ≤ m → MvPolynomial.eval (alongS F γ) (raised R m) = 0 := by
    intro γ hγ m hm
    have hlt := hdeg γ hγ
    rw [alongS,eval_raised hZ (p := liftPoly (F.scalar γ)) (honR γ hγ) (hsep γ hγ),
      Polynomial.iterate_derivative_eq_zero (by omega),map_zero,mul_zero]
  let J := locus R j
  let Bs := J.minimalPrimesFinset
  let fibre := fun C : Ideal Poly4 => T.filter fun γ => C ≤ pointKer4 (alongS F γ)
  have hcov : T ⊆ Bs.biUnion fibre := by
    intro γ hγ
    have hp : (pointKer4 (alongS F γ)).IsPrime := RingHom.ker_isPrime _
    have he : entry R ≤ pointKer4 (alongS F γ) := by
      rw [entry, Ideal.span_le]
      intro f hf
      rcases hf with e | e
      · subst f
        apply RingHom.mem_ker.mpr
        change MvPolynomial.eval (jump (liftPoly (F.scalar γ))) R = 0
        rw [old_eval hZ]
        exact honR γ hγ
      · change f = rel R at e
        subst f
        exact RingHom.mem_ker.mpr (on_rel hZ (p := liftPoly (F.scalar γ)) (honR γ hγ))
    have hle : J ≤ pointKer4 (alongS F γ) := sup_le (active_le hp (hse γ hγ) he)
      ((Ideal.span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mpr (hz γ hγ j le_rfl)))
    obtain ⟨C,hC,hpt⟩ := Ideal.exists_minimalPrimes_le hle
    exact Finset.mem_biUnion.mpr ⟨C,Ideal.mem_minimalPrimesFinset.mpr hC,Finset.mem_filter.mpr ⟨hγ,hpt⟩⟩
  have hb : (T.card : ℚ) ≤ ∑ C ∈ Bs, ((fibre C).card : ℚ) := by
    exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  refine hb.trans ?_
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum (by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun C hC => ?_
  have hm : J.IsMinimalPrime C := Ideal.mem_minimalPrimesFinset.mp hC
  obtain ⟨hdim,hnd0⟩ := minimalPrime_surfCut_dim1 ha hd2 hnd1 hd hm
  have hn : 0 ≤ curveDeg4 C (high P) := mixedDeg4_nonneg _ C {0} (by simpa using hdim)
  by_cases hemp : fibre C = ∅
  · rw [hemp,Finset.card_empty,Nat.cast_zero]
    exact mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) hn)
  obtain ⟨γ0,h0⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
  have hT : fibre C ⊆ T := Finset.filter_subset _ _
  have hpt : ∀ γ ∈ fibre C, C ≤ pointKer4 (alongS F γ) := fun γ hγ => (Finset.mem_filter.mp hγ).2
  have hsC : S R ∉ C := fun h => hse _ (hT h0) (hpt _ h0 h)
  by_cases h2 : (2 : ℕ∞) ≤ LengthAt4 J C hm.isPrime
  · have hw : (wt J C : ℚ) = 2 := by dsimp only [wt]; rw [dite_eq_left hm,ite_eq_left h2]; norm_num
    have hcnt := curve_countS F hk_lo hk_hi hm.isPrime hdim hc hu hR
      (deg_pos hm.isPrime hdim hnd0 (hpt _ h0) hc hu) (hT.trans hsub) hpt
      (fun γ hγ => honR γ (hT hγ)) (fun γ hγ => hsep γ (hT hγ))
    change ((fibre C).card : ℚ) ≤ ((k : ℚ)+1) * ((wt J C : ℚ) * _)
    rw [hw]; linarith
  have h1 : LengthAt4 J C hm.isPrime = 1 := by
    have hge := one_le_lengthAt4 hm
    cases e : LengthAt4 J C hm.isPrime with
    | top => rw [e] at h2; exact (h2 le_top).elim
    | coe n =>
      rw [e] at h2 hge
      have hge' : 1 ≤ n := by exact_mod_cast hge
      have hlt' : ¬ 2 ≤ n := fun h => h2 (by exact_mod_cast h)
      have : n = 1 := by omega
      subst n; rfl
  have hcut : raised R (j+1) ∉ C := by
    intro h
    have he : entry R ≤ C := (inside R).trans (le_sup_left.trans hm.1.2)
    have hflow := W_stable hZ hm.isPrime hsC hm.1.2 h1 h
    exact hgood γ0 (hT h0) ⟨project C,project_min hZ hm hsC,
      project_flow hZ (he (contains_rel R)) hflow,project_point (hpt _ h0)⟩
  have hw : (wt J C : ℚ) = 1 := by dsimp only [wt]; rw [dite_eq_left hm,ite_eq_right h2]; norm_num
  have hcnt := curve_proper_cut_countS hm.isPrime hdim (chamber4_scale hc (j+1+2))
    (cap_raised hc hu hR (j+1)) hcut (alongS F) (alongS_inj F) (hT.trans hsub)
    hpt (fun γ hγ => hz γ (hT hγ) _ (by omega))
  rw [curveDeg4_scale hdim hc (c := high P),show j+1+2 = k+1 by omega] at hcnt
  change ((fibre C).card : ℚ) ≤ ((k : ℚ)+1) * ((wt J C : ℚ) * _)
  rw [hw,one_mul]
  simpa using hcnt

lemma graph_count {u del} (M : P1.ModelAt 35579 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) (hhi : M.overhead ≤ 4527)
    {P : Cap4} (hc : Chamber4 P) (hu : 1 ≤ P.2.2.1)
    {R : Poly4} (hir : Irreducible R) (hR : HasCap4 R (P,0))
    (hs : S R ∉ staticSurfaceIdeal R)
    {k j : ℕ} (hek : k = b7000 + M.overhead.toNat) (hej : j+2 = k)
    (hproper : numH 2 R (j+1) ∉ staticSurfaceIdeal R)
    {T : Finset K} (hsub : T ⊆ Γ)
    (hdeg : ∀ γ ∈ T, (liftPoly (F.scalar γ)).natDegree ≤ k)
    (honR : ∀ γ ∈ T, MvPolynomial.eval (staticJetPoint M F γ) R = 0)
    (hsep : ∀ γ ∈ T, MvPolynomial.eval (staticJetPoint M F γ) (S R) ≠ 0)
    (hgood : ∀ γ ∈ T, ¬ exceptional R j (staticJetPoint M F γ)) :
    (T.card : ℚ) ≤ ((k : ℚ)+1) * k * (mix P : ℚ) := by
  subst hek
  exact graph_countS (ScalarFam.ofModel M F) (Nat.le_add_right _ _) (by omega)
    hc hu hir hR hs hej hproper hsub hdeg honR hsep hgood


end
end Koala7044.Graph
