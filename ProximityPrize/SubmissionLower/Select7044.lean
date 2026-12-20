import ProximityPrize.SubmissionLower.SurfaceOrder7039
import ProximityPrize.SubmissionLower.IsolateContact7024
import ProximityPrize.SubmissionLower.LastCut7029

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7014.CascadePair

open Polynomial MvPolynomial Finset
open K1 (I K)
open K1_14 (L liftPoly)
open K1_14_1 (PoleData CRTLift MarkResidues)
open K1_13_6 (GeoField)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (Exponent)
open K1_13_6_2_4_1 (Grade)
open Low48BentCycle (Family diagonalExponents mixedDegree gradedIdeal diagonalIdeal
  gradedIdeal_homogeneous diagonal_hilbert)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4 jetPoint)
open Koala7014.IsolatedJet22J (T7014 H7014 n7014 b7014 lamMode1 Kcost1
  IsolatedCurve22J_7014 IsolatedJet22JSpec7014)
open Koala7014.Bezout4Cap (Cap4 Class4 Chamber4 addCap4 scaleCap4 addClass4 scaleClass4
  zeroCap4 unitCap4 zeroClass4 unitClass4 UClass4 J0Class4 Y0Class4 ray1 ray2 ray3 ray4
  leCap4 leClass4 maxCap4 maxClass4 env4 J4 M4 M4Z cap4Z I4
  chamber4_zero chamber4_unit chamber4_U chamber4_J0 chamber4_Y0
  chamber4_ray1 chamber4_ray2 chamber4_ray3 chamber4_ray4
  chamber4_add chamber4_scale chamber4_max chamber4_env4 env4_ge
  leCap4_refl leCap4_trans leClass4_refl leClass4_trans
  leClass4_max_left leClass4_max_right M4_diag M4_symm12 M4_symm23 M4_add_left M4_scale_left
  M4Z_axis_nonneg M4_nonneg M4_mono_right M4_mono J4_nonneg J4_mono I4_nonneg I4_symm01 I4_symm12
  I4_symm23 I4_add_left I4_scale_left I4_mono_left I4_mono
  Support4Cap5 family4 family4_castSucc family4_last zero_mem_family4
  CoversCoords4 coversCoords4_of_unit mixedDeg4 HasCap4 hasCap4_mono hasCap4_pow
  sumClass4 chamber4_sumClass4 mixedDeg4_bot_eq_I4 mixedDeg4_nonneg
  properCut4_poly4 cycleComparison4_poly4 divisorBound4_poly4
  mixedDeg4_pointKer4 curveDeg4 mixedDeg4_curve_eq_curveDeg4
  curveDeg4_add curveDeg4_zero curveDeg4_scale curveDeg4_mono deg4Cap_eq_curveDeg4)
open Koala7000.Bezout3Cap (ext5 LengthAt4 DimLE4 dimLE4_bot dimLE4_of_le dimLE4_after_section
  one_le_lengthAt4 pointKer4 pointKer4_injective)
open Koala7000.StaticDiff (T7000 n7000 b7000 Cstat csConst cpConst Cstat_le_cpConst
  jetPoint_injOn mixedDeg4_comp_equiv
  vertical_prime_count constY_prime_count dimLE4_iff_hilbert_le natDegree_ext5_principalCut
  one_le_curveDeg4_J0_of_vertical one_le_curveDeg4_U_of_domZ
  one_le_mixedDeg4_J0J0_of_vertical_surf zCoeff IsProductZ product_1D_surface_count
  algY_surface_count)
open Koala7000.FloorBeforeFrob (Poly3 Poly5 Z0Class4 K0Class4 chamber4_Z0 chamber4_K0
  emb34 hasseZ4 hasseZ5 hasseDeriv_C_mul_poly5 specFrob swapZVConj hasseDeriv_swapZVConj
  aeval_jetPoint_specFrob_swapZVConj IsResidualSurf IsTypeI select_typeI_typeII
  not_dimLE4_zero_of_domZ isolatedCurve22J_of_minimalPrime exists_combined_H0_cut
  surface_proper_cut FiveSliceData exists_five_slice_data CurveFull CurveGood
  hasCap4_specFrob surface_cycle_mult_gen surface_25V_exc_gen surface_26F_good_gen
  curve_nonfull_count)
open scoped Polynomial BigOperators Pointwise

noncomputable local instance ringSelect7044 : CommRing Poly4 := inferInstance

open Koala7024.Contact
open scoped Classical
noncomputable section

open Koala7014.CascadePair.Surface (md nn md_scale md_add md_rays swap md_mono)

open Koala7014.Bezout4Cap (hasCap4_sum hasCap4_C_mul)
open Koala7000.FloorBeforeFrob (exists_not_mem_finset_proper_subspace hasCap4_hasseZ4)

/-- Containment tested only on polynomials with the helper's coefficient cap. -/
def containsAt (Q : Class4) (S T : Ideal Poly4) : Prop :=
  ∀ r : Poly4, HasCap4 r Q → r ∈ S → r ∈ T

def lowerSet (Surfs : Finset (Ideal Poly4)) (Q : Class4) (S : Ideal Poly4) :=
  Surfs.filter (fun R => containsAt Q R S)

def refined (Surfs : Finset (Ideal Poly4)) (Q : Class4) (W : Ideal Poly4 → ℕ)
    (I : Ideal Poly4 → Prop) (S : Ideal Poly4) :=
  priority W I S * (Surfs.card + 1) + (lowerSet Surfs Q S).card

variable {Surfs : Finset (Ideal Poly4)} {Q : Class4} {W : Ideal Poly4 → ℕ}
  {I : Ideal Poly4 → Prop} {S T : Ideal Poly4}

lemma refined_le (h : refined Surfs Q W I T ≤ refined Surfs Q W I S) :
    priority W I T ≤ priority W I S := by
  by_contra! hn
  have hs : (lowerSet Surfs Q S).card ≤ Surfs.card := Finset.card_filter_le _ _
  have hmul := Nat.mul_le_mul_right (Surfs.card+1) hn
  rw [Nat.succ_mul] at hmul
  unfold refined at h
  omega

lemma refined_same (ht : T ∈ Surfs) (h : refined Surfs Q W I T ≤ refined Surfs Q W I S)
    (he : priority W I T = priority W I S) (hinc : containsAt Q S T) :
    containsAt Q T S := by
  have hl : lowerSet Surfs Q S ⊆ lowerSet Surfs Q T := by
    intro R hr
    obtain ⟨hR,hc⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_filter.mpr ⟨hR,fun f hf hm => hinc f hf (hc f hf hm)⟩
  unfold refined at h
  rw [he] at h
  have eq := Finset.eq_of_subset_of_card_le hl (Nat.le_of_add_le_add_left h)
  have hT : T ∈ lowerSet Surfs Q T := Finset.mem_filter.mpr ⟨ht,fun _ _ => id⟩
  rw [← eq] at hT
  exact (Finset.mem_filter.mp hT).2

lemma same_of_contains {H : Poly5} {g : ℕ} (ht : T ∈ Surfs)
    (h : refined Surfs Q W (IsTypeI H g) T ≤ refined Surfs Q W (IsTypeI H g) S)
    (hw : W S ≤ W T) (hc : ∀ j, HasCap4 (H.coeff j) Q)
    (hinc : containsAt Q S T) : containsAt Q T S := by
  have hl := refined_le h
  have he := hw.antisymm (priority_le hl).1
  have hi : IsTypeI H g S ↔ IsTypeI H g T := by
    refine ⟨(priority_le hl).2 hw,?_⟩
    rintro ⟨i,hi,j,hj⟩
    have hcap : HasCap4 (hasseZ4 i (H.coeff j)) Q :=
      hasCap4_mono (c1 := (Q.1,Q.2 - i)) ⟨leCap4_refl _,Nat.sub_le _ _⟩ (hasCap4_hasseZ4 i (hc j))
    exact ⟨i,hi,j,fun hm => hj (hinc _ hcap hm)⟩
  exact refined_same ht h (by unfold priority; rw [he,hi]) hinc

/-- Avoid all tied components using a single linear combination. -/
lemma avoid_family (U : Finset (Ideal Poly4)) (D : U → Poly4)
    (hcap : ∀ i, HasCap4 (D i) Q) (hout : ∀ i, D i ∉ i.val) :
    ∃ q : Poly4, HasCap4 q Q ∧ (∀ T ∈ U, q ∉ T) ∧
      ∀ P : Ideal Poly4, (∀ i, D i ∈ P) → q ∈ P := by
  classical
  haveI : Infinite L := Koala7000.StaticDiff.infinite_L
  let ι : L →+* BaseField := algebraMap L BaseField
  let W (S : Ideal Poly4) : Submodule L (U → L) :=
    { carrier := { c | (∑ i : U, MvPolynomial.C (ι (c i)) * D i) ∈ S }
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb => by
        change (∑ i : U, MvPolynomial.C (ι ((a+b) i)) * D i) ∈ S
        simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
        exact S.add_mem ha hb
      smul_mem' := fun t {a} ha => by
        change (∑ i : U, MvPolynomial.C (ι ((t • a) i)) * D i) ∈ S
        simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum]
        exact S.mul_mem_left _ ha }
  have hproper : ∀ S ∈ U, W S ≠ ⊤ := by
    intro S hS htop
    have hn := hout ⟨S,hS⟩
    let e : U → L := Pi.single ⟨S,hS⟩ 1
    have he : e ∈ W S := htop ▸ Submodule.mem_top
    change (∑ j : U, MvPolynomial.C (ι (e j)) * D j) ∈ S at he
    rw [Finset.sum_eq_single ⟨S,hS⟩ (fun k _ hne => by simp [e, Pi.single_eq_of_ne hne])
      (fun h => (h (Finset.mem_univ _)).elim)] at he
    exact hn (by simpa [e] using he)
  obtain ⟨c,hc⟩ := exists_not_mem_finset_proper_subspace U W hproper
  refine ⟨∑ i : U, MvPolynomial.C (ι (c i)) * D i, ?_, hc, ?_⟩
  · exact hasCap4_sum _ _ fun i _ => hasCap4_C_mul _ (hcap i)
  · exact fun S hs => S.sum_mem fun i _ => S.mul_mem_left _ (hs i)


lemma missing_cut {H F : Poly5} {g : ℕ} (hs : S ∈ Surfs)
    (hc : ∀ j, HasCap4 (H.coeff j) Q) (hf : ∀ j, HasCap4 (F.coeff j) Q)
    (hn : ∃ j, F.coeff j ∉ S) (W : Ideal Poly4 → ℕ) :
    ∃ q : Poly4, HasCap4 q Q ∧ q ∉ S ∧
    (∀ T ∈ Surfs, refined Surfs Q W (IsTypeI H g) T ≤ refined Surfs Q W (IsTypeI H g) S →
      W S ≤ W T → q ∉ T) ∧
    ∀ P : Ideal Poly4, S ≤ P → (∀ j, F.coeff j ∈ P) → q ∈ P := by
  classical
  obtain ⟨j,hj⟩ := hn
  let r := refined Surfs Q W (IsTypeI H g)
  let U := Surfs.filter (fun T => r T ≤ r S ∧ W S ≤ W T)
  have he : ∀ i : U, ∃ q : Poly4, HasCap4 q Q ∧ q ∉ i.val ∧ (q ∈ S ∨ q = F.coeff j) := by
    rintro ⟨T,hT⟩
    obtain ⟨ht,h1,h2⟩ := Finset.mem_filter.mp hT
    by_cases hinc : containsAt Q S T
    · have hsub := same_of_contains ht h1 h2 hc hinc
      exact ⟨_,hf j,fun h => hj (hsub _ (hf j) h),Or.inr rfl⟩
    · unfold containsAt at hinc
      push Not at hinc
      obtain ⟨q,hq,hqs,hqt⟩ := hinc
      exact ⟨q,hq,hqt,Or.inl hqs⟩
  choose D hD using he
  obtain ⟨q,hq,hout,hmem⟩ := avoid_family U D (fun i => (hD i).1) (fun i => (hD i).2.1)
  refine ⟨q,hq,hout S (Finset.mem_filter.mpr ⟨hs,le_rfl,le_rfl⟩),
    fun T ht h1 h2 => hout T (Finset.mem_filter.mpr ⟨ht,h1,h2⟩),fun P hsp hp => hmem P ?_⟩
  intro i
  rcases (hD i).2.2 with hei|hei
  · exact hsp hei
  · rw [hei]; exact hp _


end
end Koala7014.CascadePair
