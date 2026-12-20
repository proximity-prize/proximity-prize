import ProximityPrize.SubmissionLower.ChainCount7039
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

variable {u del} {M : P1.ModelAt 35115 u del} {Γ : Finset K} {F : P1.FamilyAt T7000 M Γ}
    {A B C : Finset K} {W : WindowCert} {e : Reserve} {s : Stage} {f : ℕ}
    {D : Donors (xPlan W) A (kernels M F)} {g : Factors (D.G 4)}

open Koala7000.Cascade26A
lemma volume_single (p : Poly4) : volume {p} = exactClass4 p := by
  rw [volume, mass, Finset.prod_singleton, pow_one]

def off (M : P1.ModelAt 35115 u del) {Γ : Finset K} (F : P1.FamilyAt T7000 M Γ)
    (A : Finset K) (p : Poly4) : Finset K :=
  A.filter fun γ => p ∉ kernels M F γ

lemma plain_loss (x : Class4) : leClass4 Reserve.plain.loss x :=
  ⟨⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩,Nat.zero_le _⟩

structure StartData (D : Donors (xPlan W) A (kernels M F)) : Prop where
  copy : D.G 5 = D.G 4
  rows : W.ones 4 = W.ones 5
  initial : startingPrice W A (kernels M F) (D.G 4)
  subStatic : staticSubPrices W A (kernels M F) (D.G 4)
  oracle : Oracle D

lemma ordinary_base (b : StartData D) {T : Finset K} (hs : T ⊆ A)
    (all : ∀ p ∈ through D g 5, ordinaryCert (xPlan W) T (kernels M F) p) :
    ChainBase D g .plain T := by
  refine ⟨b.copy,b.rows, hs,b.initial,b.subStatic,
    ⟨∅,Finset.empty_subset _,plain_loss _,by simp,fun p hp _ => all p hp⟩,
    1,one_ne_zero,plain_loss _,?_,?_,fun _ _ => by simp,fun p hp _ => all p hp⟩
  · exact fun _ hi hd => False.elim (hi.not_isUnit (isUnit_of_dvd_one hd))
  · intro γ _ hm
    exact one_ne_zero (by simpa using (RingHom.mem_ker.mp hm) : (1 : BaseField) = 0)

lemma omit_base (b : StartData D) {p : Poly4} (hp : p ∈ through D g 5)
    (hl : leClass4 e.loss (exactClass4 p))
    (hb : ¬ordinaryCert (xPlan W) A (kernels M F) p) :
    ChainBase D g e (off M F A p) := by
  have ht := terminal_of_mem D g hp
  have hi := g.irr p (through_f D g _ hp)
  have havoid : ∀ γ ∈ off M F A p, p ∉ kernels M F γ := fun _ hγ => (Finset.mem_filter.mp hγ).2
  refine ⟨b.copy,b.rows,Finset.filter_subset _ _,b.initial,b.subStatic,
    ⟨{p},Finset.singleton_subset_iff.mpr hp,
    by rw [volume_single]; exact hl,?_,?_⟩,p,ht.ne,hl,?_,havoid,?_,?_⟩
  · intro γ hγ q hq
    rw [Finset.mem_singleton.mp hq]
    exact havoid γ hγ
  · intro q hq hn
    exact ordinary_restrict (Finset.filter_subset _ _) rfl rfl (at_most_one g b.oracle hp hq (fun hh => hn (Finset.mem_singleton.mpr hh.symm)) hb) dvd_rfl dvd_rfl
  · intro q hq hd
    exact ht.u.trans (exactClass4_le_of_dvd hq.ne_zero (hq.associated_of_dvd hi hd).symm.dvd).1.2.2.1
  · intro j hj
    exact inherits D g (through_mono D g (show j+1 ≤ 5 from hj) hp)
  · intro q hq hn
    exact ordinary_restrict (Finset.filter_subset _ _) rfl rfl (at_most_one g b.oracle hp hq (fun heq => hn (heq ▸ dvd_rfl)) hb) dvd_rfl dvd_rfl

def Payable (M : P1.ModelAt 35115 u del) {Γ : Finset K} (F : P1.FamilyAt T7000 M Γ)
    (A : Finset K) (W : WindowCert) (e : Reserve) (k : ℕ) : Prop :=
  (∃ ss, Package M F A W ss ∧ listOK W e W.skI.A ss ∧ checks (xPlan W) e ∧
      payTotal W e ss + k ≤ middleCap7040) ∨
  (∃ ss ep0 tree, Package M F A W ss ∧ listOK W e W.skI.A ss ∧
      decoupledChecks W e ss k ep0 tree)

lemma Payable.mono {k' k : ℕ} (h : Payable M F A W e k) (hle : k' ≤ k) :
    Payable M F A W e k' := by
  rcases h with ⟨ss, h1, h2, h3, h4⟩ | ⟨ss, ep0, tree, h1, h2, h3⟩
  · exact Or.inl ⟨ss, h1, h2, h3, by omega⟩
  · exact Or.inr ⟨ss, ep0, tree, h1, h2, decoupledChecks_mono h3 hle⟩

private lemma paid_bound {k : ℕ} (x : ChainBase D g e C) (hp : Payable M F A W e k) :
    staticPrice W + C.card + k ≤ middleCap7040 := by
  rcases hp with ⟨ss, src, ok, hc, hm⟩ | ⟨ss, ep0, tree, src, ok, hdec⟩
  · have hprice := chain_count x src ok hc
    unfold payTotal at hm
    omega
  · exact chain_count_decoupled x src ok hdec

/-- A small exceptional subset may be removed before the ordinary calculation.
Alternatively charge the whole prime separately and reserve its class. -/
def Settled (M : P1.ModelAt 35115 u del) {Γ : Finset K} (F : P1.FamilyAt T7000 M Γ)
    (A : Finset K) (W : WindowCert) (p : Poly4) : Prop :=
  (∃ B ⊆ A, A.card ≤ B.card + 50000000000 ∧ ordinaryCert (xPlan W) B (kernels M F) p) ∨
  ∃ e, leClass4 e.loss (exactClass4 p) ∧ Payable M F A W e (locus A (kernels M F) p).card

theorem complete_count (b : StartData D)
    (all : Payable M F A W .plain 50000000000)
    (hard : ∀ p, Irreducible p → Terminal D p →
      ¬ordinaryCert (xPlan W) A (kernels M F) p → exceptional (exactClass4 p) →
      Settled M F A W p) :
    staticPrice W + A.card ≤ middleCap7040 := by
  obtain ⟨g⟩ := factors_exist (D.ne 4)
  by_cases h : ∀ p ∈ through D g 5, ordinaryCert (xPlan W) A (kernels M F) p
  · have hprice := paid_bound (ordinary_base b (Finset.Subset.refl _) h) all
    omega
  push Not at h
  obtain ⟨p,hp,hb⟩ := h
  have ht := terminal_of_mem D g hp
  have hbad : exceptional (exactClass4 p) := by
    by_contra hn
    exact hb (b.oracle.ordinary ht hn)
  rcases hard p (g.irr p (through_f D g _ hp)) ht hb hbad with
    ⟨B,hB,hcard,ha⟩ | ⟨e,hl,hpay⟩
  · have covered : ∀ q ∈ through D g 5, ordinaryCert (xPlan W) B (kernels M F) q := by
      intro q hq
      by_cases heq : p = q
      · exact heq ▸ ha
      · exact ordinary_restrict hB rfl rfl (at_most_one g b.oracle hp hq heq hb) dvd_rfl dvd_rfl
    have hprice := paid_bound (ordinary_base b hB covered) all
    omega
  have hprice := paid_bound (omit_base b hp hl hb) hpay
  have hcard : A.card ≤ (off M F A p).card + (locus A (kernels M F) p).card := by
    refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
    intro γ hγ
    by_cases h : p ∈ kernels M F γ
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hγ,h⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hγ,h⟩)
  omega


end
end Koala7039
