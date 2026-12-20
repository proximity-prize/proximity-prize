import ProximityPrize.SubmissionLower.Difference7039
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
namespace Koala7014.CascadePair.Surface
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

noncomputable local instance : CommRing Poly4 := inferInstance

noncomputable section

variable {S : Ideal Poly4} {A B C : Class4}

lemma nn (h : DimLE4 S 2) (A B : Class4) : 0 ≤ md S A B :=
  mixedDeg4_nonneg _ S {0,1} (by simpa using h)

lemma swap (S : Ideal Poly4) (A B : Class4) : md S A B = md S B A := by
  let e : Fin 4 ≃ Fin 4 := Equiv.swap 0 1
  have h := mixedDeg4_comp_equiv e ![A,B,unitClass4,unitClass4] S {0,1}
  have hg : (![A,B,unitClass4,unitClass4] : Fin 4 → Class4) ∘ e = ![B,A,unitClass4,unitClass4] := by
    funext i;fin_cases i <;>rfl
  rw [hg,show ({0,1} : Finset (Fin 4)).map e.symm.toEmbedding = {0,1} by decide] at h
  exact h.symm

lemma comm_lin (A B C D : Class4) (a b c d : ℕ) :
    lin A C B D a c b d = lin A B C D a b c d := by
  simp only [lin,sumClass4,Fin.sum_univ_four,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  simp only [Prod.mk.injEq]
  omega

lemma le_lin (A D : Class4) (h : leClass4 B C) (a b c d : ℕ) :
    leClass4 (lin A B C D a (b+1) c d) (lin A B C D a b (c+1) d) := by
  simp only [lin,sumClass4,Fin.sum_univ_four,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,
    leClass4,leCap4,Nat.add_mul,one_mul] at h ⊢
  omega

lemma add_lin (A B C : Class4) (n m w : ℕ) :
    lin A (addClass4 B C) unitClass4 unitClass4 n m w w = lin A B C unitClass4 n m m (2*w) := by
  simp only [lin,sumClass4,Fin.sum_univ_four,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,
    Prod.mk.injEq,addClass4,addCap4]
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩ <;>ring

lemma md_mono (h : DimLE4 S 2) (ha : Chamber4 A.1) (hb : Chamber4 B.1)
    (hc : Chamber4 C.1) (hle : leClass4 B C) : md S A B ≤ md S A C := by
  obtain ⟨x,hx⟩ := identity h ha hb hc
  obtain ⟨y,hy⟩ := identity h ha hc hb
  let N := max x y
  have h1 : x ≤ N := le_max_left _ _
  have h2 : y ≤ N := le_max_right _ _
  suffices (∀ k : ℕ, (k:ℚ)*(4*(md S A B-md S A C)) ≤
      hf S (lin A B C unitClass4 N N (N+1) N) - hf S (lin A B C unitClass4 N (N+1) N N)) by
    by_contra! hm
    have hp : 0 < 4*(md S A B-md S A C) := by linarith
    obtain ⟨k,hk⟩ := exists_nat_gt ((hf S (lin A B C unitClass4 N N (N+1) N) -
      hf S (lin A B C unitClass4 N (N+1) N N)) / (4*(md S A B-md S A C)))
    exact (not_lt.mpr (this k)) ((div_lt_iff₀ hp).mp hk)
  intro k
  have h3 := hx N N N N h1 h1 h1 h1 k 1
  have h4 := hy N N N N h2 h2 h2 h2 k 1
  dsimp only at h3 h4
  simp only [comm_lin A B C] at h4
  have h5 := mono S (le_lin A unitClass4 hle (N+k) N N N)
  norm_num only [Nat.cast_one] at h3 h4
  linarith only [h3,h4,h5]

lemma md_add (h : DimLE4 S 2) (ha : Chamber4 A.1) (hb : Chamber4 B.1)
    (hc : Chamber4 C.1) : md S A (addClass4 B C) = md S A B + md S A C := by
  obtain ⟨x,hx⟩ := identity h ha hb hc
  obtain ⟨y,hy⟩ := identity h ha hc hb
  obtain ⟨z,hz⟩ := identity (B := addClass4 B C) (C := unitClass4) h ha (chamber4_add hb hc) chamber4_unit
  let N := x+y+z
  have h1 := hx N N N (2*N) (by omega) (by omega) (by omega) (by omega) 1 1
  have h2 := hy N N (N+1) (2*N) (by omega) (by omega) (by omega) (by omega) 1 1
  have h3 := hz N N N N (by omega) (by omega) (by omega) (by omega) 1 1
  dsimp only at h1 h2 h3
  simp only [comm_lin A B C] at h2
  simp only [add_lin] at h3
  norm_num only [Nat.cast_one] at h1 h2 h3
  linarith only [h1,h2,h3]


lemma md_scale (h : DimLE4 S 2) (ha : Chamber4 A.1) (hb : Chamber4 B.1) (n : ℕ) :
    md S A (scaleClass4 n B) = (n:ℚ) * md S A B := by
  have hz : md S A zeroClass4 = 0 := by
    have hs := md_add (B := zeroClass4) (C := zeroClass4) h ha chamber4_zero chamber4_zero
    rw [show addClass4 zeroClass4 zeroClass4 = zeroClass4 by rfl] at hs
    linarith
  induction n with
  | zero =>
    rw [show scaleClass4 0 B = zeroClass4 by simp [scaleClass4,scaleCap4,zeroClass4,zeroCap4],hz]
    simp
  | succ n ih =>
    have he : scaleClass4 (n+1) B = addClass4 (scaleClass4 n B) B := by
      simp [scaleClass4,scaleCap4,addClass4,addCap4,Nat.add_mul]
    rw [he,md_add h ha (chamber4_scale hb n) hb,ih,Nat.cast_succ];ring

def raySum (c : Cap4) (f : Class4 → ℚ) : ℚ :=
  ((c.1 - c.2.1 : ℕ) : ℚ)*f Y0Class4 +
  ((c.2.2.2 - 2*c.2.2.1 : ℕ) : ℚ)*f Z0Class4 +
  ((c.2.2.2 - c.2.1 : ℕ) : ℚ)*f J0Class4 +
  ((c.2.1 + c.2.2.1 - c.2.2.2 : ℕ) : ℚ)*f K0Class4

lemma md_rays (h : DimLE4 S 2) (ha : Chamber4 A.1) {c : Cap4} (hc : Chamber4 c) :
    raySum c (md S A) = md S A (c,0) := by
  have he : addClass4
      (addClass4 (addClass4 (scaleClass4 (c.1 - c.2.1) Y0Class4)
        (scaleClass4 (c.2.2.2 - 2*c.2.2.1) Z0Class4))
        (scaleClass4 (c.2.2.2 - c.2.1) J0Class4))
        (scaleClass4 (c.2.1 + c.2.2.1 - c.2.2.2) K0Class4) = (c,0) := by
    rcases c with ⟨d,t,u,w⟩
    simp [addClass4,scaleClass4,addCap4,scaleCap4,Y0Class4,J0Class4,Z0Class4,K0Class4,ray2,ray4, Chamber4] at hc ⊢
    omega
  have hs1 : Chamber4 (scaleClass4 (c.1-c.2.1) Y0Class4).1 := chamber4_scale chamber4_Y0 _
  have hs2 : Chamber4 (scaleClass4 (c.2.2.2 - 2*c.2.2.1) Z0Class4).1 := chamber4_scale chamber4_Z0 _
  have hs3 : Chamber4 (scaleClass4 (c.2.2.2-c.2.1) J0Class4).1 := chamber4_scale chamber4_J0 _
  have hs4 : Chamber4 (scaleClass4 (c.2.1+c.2.2.1-c.2.2.2) K0Class4).1 := chamber4_scale chamber4_K0 _
  rw [← he,md_add h ha (chamber4_add (chamber4_add hs1 hs2) hs3) hs4,
    md_add h ha (chamber4_add hs1 hs2) hs3, md_add h ha hs1 hs2,
    md_scale (B:=Y0Class4) h ha chamber4_Y0,md_scale (B:=Z0Class4) h ha chamber4_Z0,
    md_scale (B:=J0Class4) h ha chamber4_J0,md_scale (B:=K0Class4) h ha chamber4_K0]
  rfl

lemma md_strip (h : DimLE4 S 2) (ha : Chamber4 A.1) {c : Cap4} (hc : Chamber4 c) (t : ℕ) :
    md S A (c,t) = md S A (c,0) + t*md S A UClass4 := by
  have he : (c,t) = addClass4 (c,0) (scaleClass4 t UClass4) := by
    simp [addClass4,addCap4,scaleClass4,scaleCap4,UClass4]
  rw [he,md_add h ha (B := (c,0)) hc (chamber4_scale chamber4_U t),
      md_scale (B:=UClass4) h ha chamber4_U]


end
end Koala7014.CascadePair.Surface
