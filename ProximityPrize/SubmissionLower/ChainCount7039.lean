import ProximityPrize.SubmissionLower.Succession7039
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
namespace Koala7039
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
open scoped Classical
open Koala7014.CascadePair Koala7014.CascadePair.Surface
open Koala7024 Koala7024.Contact Koala7014.ReverseCheck
open Koala7000.MiddleBanks (WindowCert BankRow)
open Koala7014.Bezout4Cap

variable {u del} {M : P1.ModelAt 35095 u del} {Γ : Finset K} {F : P1.FamilyAt T7000 M Γ}
    {A B C : Finset K} {W : WindowCert} {e : Reserve} {s : Stage} {f : ℕ}
    {D : Donors (xPlan W) A (kernels M F)} {g : Factors (D.G 4)}

lemma after_step {T : Finset K} {σ : Share}
    (x : ChainBase D g e C) (hs : T ⊆ C)
    (a : Helper s.r s.m) (hv : Fails s.m a.q T (kernels M F))
    (hpr : startingPrice W A (kernels M F) a.q)
    (hg : Estimates σ (pricing (runAt W s)) T (kernels M F))
    (hc : common (runAt W s)) (hp : canPay W e s) :
    σ.total T ≤ (afterCost W e s : ℚ) := by
  apply σ.bill_le.mp
  unfold canPay at hp
  unfold afterCost
  split <;> rename_i h
  · rw [ite_eq_left h] at hp
    exact slope_charge (last := lastRow W s.next) a D (hs.trans x.sub) hv hpr hg hc hp
  · rw [ite_eq_right h] at hp
    exact further_charge (last := lastRow W s.next) x a hs hv hpr hg hc hp

/-- Price the list backwards. A mark passing the current test is counted
in full. For a failed test, the remainder of its weight is paid for in
the next pass. -/
lemma price_path {ss : List Stage} (x : ChainBase D g e C) (hs : B ⊆ C)
    (src : Package M F A W ss) (ok : listOK W e f ss) :
    ∃ σ : Share, Offer M F B σ W.skI.g f W.h0.A W.h0.g (rowClass4 W.skI).1 ∧
      (B.card : ℚ) ≤ σ.total B + (priceList W e f ss : ℚ) := by
  induction ss generalizing B f with
  | nil =>
    refine ⟨unitShare,lastLevel src.1 (hs.trans x.sub) (by simpa only [listOK] using ok),?_⟩
    rw [unitShare_total,priceList,Nat.cast_zero, add_zero]
  | cons s ss ih =>
    obtain ⟨hl,hd,hg⟩ := src
    obtain ⟨a,hpr,hcut⟩ := hd s List.mem_cons_self
    rw [listOK] at ok
    obtain ⟨⟨hi,hfg,hn,hc,hp⟩,ht⟩ := ok
    have hsrc : Package M F A W ss := ⟨hl,fun k hk => hd k (List.mem_cons_of_mem s hk),hg⟩
    let T := rest (s := s) B a (kernels M F)
    have hsub : T ⊆ B := Finset.filter_subset _ _
    have htc := hsub.trans hs
    obtain ⟨σ,hoff,hbill⟩ := ih htc hsrc ht
    have hest : Estimates σ (pricing (runAt W s)) T (kernels M F) :=
      hg T (htc.trans x.sub) σ s.next s.m hc.2.2.2.1 hoff
    have hf : Fails s.m a.q T (kernels M F) := fun γ hγ => (Finset.mem_filter.mp hγ).2
    have hcost := after_step x htc a hf hpr hest hc hp
    have hw := witness_step (hs.trans x.sub) a hcut hi
    obtain ⟨_,hb,hb',hgt,hr,hfl⟩ := hi
    refine ⟨blend T σ hfg hn,blend_offer hoff hw hb hb' hgt hr hfl hfg hn,?_⟩
    have hu := mul_le_mul_of_nonneg_left hcost (sub_nonneg.mpr (part_bounds hfg hn).2)
    have hz := hu.trans (toll_bound hfg hn)
    rw [blend_total hsub,priceList,Nat.cast_add]
    linarith only [hbill,hz]

theorem chain_count {ss : List Stage} (x : ChainBase D g e C)
    (src : Package M F A W ss) (ok : listOK W e W.skI.A ss)
    (hc : checks (xPlan W) e) :
    C.card ≤ cost (xPlan W) e + priceList W e W.skI.A ss := by
  obtain ⟨σ,ho,h⟩ := price_path x (Finset.Subset.refl _) src ok
  have hest : Estimates σ (pricing (xPlan W)) C (kernels M F) :=
    src.2.2 C x.sub σ _ _ D.good.2.2.2.1 ho
  have h' := σ.bill_le.mp (initial_charge x hest hc)
  exact_mod_cast h.trans (add_le_add_left h' _)


end
end Koala7039
