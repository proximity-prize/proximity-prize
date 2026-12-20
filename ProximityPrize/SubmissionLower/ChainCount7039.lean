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
open Koala7000.Cascade26A (exactClass4_one)

variable {u del} {M : P1.ModelAt 35115 u del} {Γ : Finset K} {F : P1.FamilyAt T7000 M Γ}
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

private lemma chain_count_leaf {ss : List Stage} {cap : ℕ} {vdiv vm : Class4} {b : BoxLeaf}
    (x : ChainBase D g e C) (src : Package M F A W ss) (ok : listOK W e W.skI.A ss)
    (hA0 : (W.ones 0).A < p7000)
    (hvdiv_ch : Chamber4 vdiv.1)
    (hvdiv_le : leClass4 (volume (fixedDiv g (D.G 0))) vdiv)
    (hvm : ∀ E, E ⊆ through D g 5 → leClass4 e.loss (volume E) →
      leClass4 (allocatedMov g (xPlan W) E (D.G 0)) vm)
    (hl : leafOK W e ss cap vdiv vm b = true) :
    staticPrice W + C.card + cap ≤ middleCap7040 := by
  unfold leafOK at hl
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hl
  obtain ⟨hcb, hbud⟩ := hl
  have hc := cellChecks_of_bool hcb
  let fl := floorAfter W.skI.A ss b.dropK
  let R := pricingAt W fl
  let Fdiv := fixedDiv g (D.G 0)
  let B := C \ loci C (kernels M F) Fdiv
  obtain ⟨σ, ho, hB⟩ := price_path x (B := B) Finset.sdiff_subset (Package_drop src b.dropK)
    (listOK_drop W e W.skI.A ss b.dropK ok)
  have hest : Estimates σ R B (kernels M F) :=
    src.2.2 B (Finset.sdiff_subset.trans x.sub) σ fl (depth (xPlan W)) D.good.2.2.2.1 ho
  have hnodiv : ∀ γ ∈ B, ∀ p ∈ Fdiv, p ∉ kernels M F γ := fun γ hγ p hp hm =>
    (Finset.mem_sdiff.mp hγ).2 (in_loci hp (Finset.mem_sdiff.mp hγ).1 hm)
  have hbill := σ.bill_le.mp (initial_charge_at x Finset.sdiff_subset hest rfl hA0 hnodiv hvm hc)
  have hB_nat : B.card ≤ movCostAt (xPlan W) e R b.qRate vm + priceList W e fl (ss.drop b.dropK) := by
    exact_mod_cast hB.trans (add_le_add hbill le_rfl)
  have hdiv_card : (loci C (kernels M F) Fdiv).card ≤ csConst (b7000 + W.hi) * (J4 vdiv.1).toNat := by
    have h1 := x.subStatic C x.sub g Fdiv (fixedDiv_sub g (D.G 0))
    have hJ : J4 (volume Fdiv).1 ≤ J4 vdiv.1 := J4_mono (vol_ch _) hvdiv_ch hvdiv_le.1
    exact h1.trans (Nat.mul_le_mul_left _ (Int.toNat_le_toNat hJ))
  have hC_cov : C ⊆ loci C (kernels M F) Fdiv ∪ B := by
    intro γ hγ
    by_cases hm : γ ∈ loci C (kernels M F) Fdiv
    · exact Finset.mem_union_left _ hm
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hγ, hm⟩)
  have hC_card : C.card ≤ (loci C (kernels M F) Fdiv).card + B.card :=
    (Finset.card_le_card hC_cov).trans (Finset.card_union_le _ _)
  unfold leafTotal at hbud
  dsimp only [fl, R] at hB_nat hbud
  omega

/-- Decoupled chain count (`DEC-NL` + `W.ones 0` cross-cut + `BoxTree` cover). -/
theorem chain_count_decoupled {ss : List Stage} {cap : ℕ} {ep0 : BoxLeaf} {tree : BoxTree}
    (x : ChainBase D g e C) (src : Package M F A W ss) (ok : listOK W e W.skI.A ss)
    (hdec : decoupledChecks W e ss cap ep0 tree) :
    staticPrice W + C.card + cap ≤ middleCap7040 := by
  unfold decoupledChecks decoupledBool ep0OK at hdec
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hdec
  obtain ⟨⟨hA0, hep0⟩, htree⟩ := hdec
  let Fdiv := fixedDiv g (D.G 0)
  by_cases hem : Fdiv = ∅
  · have hv0 : volume Fdiv = zeroClass4 := by
      rw [hem, volume, mass, Finset.prod_empty, exactClass4_one]
      rfl
    have hvm : ∀ E, E ⊆ through D g 5 → leClass4 e.loss (volume E) →
        leClass4 (allocatedMov g (xPlan W) E (D.G 0)) (firstCap (xPlan W) e) :=
      fun E he hl => allocatedMov_le_firstCap D g ⟨he.trans (through_sub D g 5), hl⟩
    exact chain_count_leaf x src ok hA0 chamber4_zero (hv0 ▸ leClass4_refl _) hvm hep0
  · have hne : Fdiv.Nonempty := Finset.nonempty_iff_ne_empty.mpr hem
    have hbd := fixedDiv_nonempty_bounds g hne
    obtain ⟨E0, he0, hl0, _, _⟩ := x.saved
    have hr0 : Reserved D g e E0 := ⟨he0.trans (through_sub D g 5), hl0⟩
    have hdm : leClass4 (volume Fdiv) (divMax W e) := by
      unfold divMax
      refine trim_upper (vol_ch _) (of_coord_le fun i => ?_)
      rw [coord_min]
      exact le_min (coord_le (fixedDiv_le_firstCap D g hr0) i)
        (coord_le (fixedDiv_le_zero D g) i)
    obtain ⟨d1, d2, w1, w2, b, hd1, hd2, hw1, hw2, hleaf⟩ :=
      tree_covers htree hbd.1 hdm.1.1 hbd.2.1 hdm.1.2.2.2 hbd.2.2.1
    have hvdiv_ch : Chamber4 (vdivHi W e d2 w2).1 := by
      unfold vdivHi
      exact trim_ch _
    have hvdiv_le : leClass4 (volume Fdiv) (vdivHi W e d2 w2) := by
      unfold vdivHi
      refine trim_upper (vol_ch _) ?_
      have hz := fixedDiv_zfree g (D.G 0)
      unfold leClass4 leCap4 at hdm ⊢
      dsimp only [Fdiv] at hdm hz ⊢
      omega
    have hvm : ∀ E, E ⊆ through D g 5 → leClass4 e.loss (volume E) →
        leClass4 (allocatedMov g (xPlan W) E (D.G 0)) (vmHi W e d1 d2 w1 w2) := by
      intro E he hl
      have hr : Reserved D g e E := ⟨he.trans (through_sub D g 5), hl⟩
      have halloc := allocation_bound D g hr
      have hchV := vol_ch Fdiv
      unfold Chamber4 at hchV
      have hsum0 := coord_fixedDiv_add_mov g (xPlan W) E (D.G 0) 0
      have hsum1 := coord_fixedDiv_add_mov g (xPlan W) E (D.G 0) 1
      have hsum2 := coord_fixedDiv_add_mov g (xPlan W) E (D.G 0) 2
      have hsum3 := coord_fixedDiv_add_mov g (xPlan W) E (D.G 0) 3
      have hsum4 := coord_fixedDiv_add_mov g (xPlan W) E (D.G 0) 4
      change (volume Fdiv).1.1 + (allocatedMov g (xPlan W) E (D.G 0)).1.1 = (allocated g (xPlan W) E).1.1 at hsum0
      change (volume Fdiv).1.2.1 + (allocatedMov g (xPlan W) E (D.G 0)).1.2.1 = (allocated g (xPlan W) E).1.2.1 at hsum1
      change (volume Fdiv).1.2.2.1 + (allocatedMov g (xPlan W) E (D.G 0)).1.2.2.1 = (allocated g (xPlan W) E).1.2.2.1 at hsum2
      change (volume Fdiv).1.2.2.2 + (allocatedMov g (xPlan W) E (D.G 0)).1.2.2.2 = (allocated g (xPlan W) E).1.2.2.2 at hsum3
      change (volume Fdiv).2 + (allocatedMov g (xPlan W) E (D.G 0)).2 = (allocated g (xPlan W) E).2 at hsum4
      unfold vmHi
      refine trim_upper (allocatedMov_ch g (xPlan W) E (D.G 0)) ?_
      unfold leClass4 leCap4 at halloc hdm ⊢
      dsimp only [Fdiv] at hbd hdm hchV hsum0 hsum1 hsum2 hsum3 hsum4 ⊢
      omega
    exact chain_count_leaf x src ok hA0 hvdiv_ch hvdiv_le hvm hleaf


end
end Koala7039
