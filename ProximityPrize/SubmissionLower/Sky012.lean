import ProximityPrize.SubmissionLower.LegacyPart174
import ProximityPrize.SubmissionLower.Sky008
import ProximityPrize.SubmissionLower.LegacyPart169

set_option linter.all false
set_option Elab.async false

section UnitSky012
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzEnvelope -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
namespace Quartz71.Census
noncomputable section
open scoped BigOperators Classical Polynomial
open K1_14 (L liftPoly)
open Koala6971.Order2 (hasse2)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4 RatZ Poly3Z toPoly3Z)
open Koala7014.Bezout4Cap (Cap4 Chamber4 Support4Cap Support4Cap3 deg4Cap Support4Cap_finite
  zero_mem_Support4Cap)
open Koala7014.ShiftedBasis (PopovBasis rowWt shiftedIndex mem_shiftedIndex shiftedGen
  shiftedGen_aeval_jet shiftedGen_span_eq_support4Cap_span one_mem_shiftedGen_span
  shiftedGen_sup_val_eq_support4Cap shifted_basis_dichotomy subVanishPoly)
open CurveRR7000 CurveRRConst7000 SurfaceAtlas7000 SurfaceBlowup7000 SurfaceCanonical7000
  SurfaceInter7000 CurveFiberDeg7000 TameJung7000 Castelnuovo7000 Bezoutian4Cap7014
open Bezoutian3Cap7000 (ringChar_L baseFieldEquivRatFunc baseFieldEquivRatFunc_algebraMap embed3)
open BranchContactCore7000 MobileSystem7000 CoreMode0Hodge7000 CoreMode1Hodge7014
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Soft.Twist (p σ)
open Koala7014.IsolatedJet22J (IsolatedCurve22J_7014 lamMode1 Kcost1)
variable (W : Window) {C : Ideal Poly4} {D : ℕ}
def moving
    (hC : Witness C D) (Q : Finset Poly4) : Finset (CurveK4 C hC) :=
  ((Q).image (CurveK4.fromPoly4 C hC)).filter (· ≠ 0)
lemma moving_ne_zero
    (hC : Witness C D) (Q : Finset Poly4) {x : CurveK4 C hC}
    (hx : x ∈ moving hC Q) : x ≠ 0 :=
  (Finset.mem_filter.mp hx).2
lemma moving_nonempty
    (hC : Witness C D) {Q : Finset Poly4}
    (hdet : W.generates Q) :
    (moving hC Q).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hall0 : ∀ p ∈ Q, CurveK4.fromPoly4 C hC p = 0 := by
    intro p hp
    by_contra hne
    have hmem : CurveK4.fromPoly4 C hC p ∈ moving hC Q :=
      Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hp, hne⟩
    rw [hemp] at hmem
    exact Finset.notMem_empty _ hmem
  have h1_mem : (1 : Poly4) ∈ Submodule.span BaseField (Q : Set Poly4) :=
    W.one_mem hdet
  have h1_zero : CurveK4.fromPoly4 C hC (1 : Poly4) = 0 := by
    refine Submodule.span_induction
      (p := fun q _ => CurveK4.fromPoly4 C hC q = 0) ?_ (map_zero _)
      (fun _ _ _ _ hx hy => by rw [map_add, hx, hy, add_zero])
      (fun c q _ hq => by
        rw [MvPolynomial.smul_eq_C_mul, map_mul, hq, mul_zero]) h1_mem
    intro q hq
    exact hall0 q (Finset.mem_coe.mp hq)
  rw [map_one] at h1_zero
  exact one_ne_zero h1_zero
lemma moving_pole
    (hC : Witness C D) {Q : Finset Poly4}
    (hdet : W.generates Q) :
    let S_fin := moving hC Q
    let hne : (S_fin.image (toFX L (CurveK4 C hC))).Nonempty :=
      (moving_nonempty W hC hdet).image _
    mobileDivCurve (RatFunc L) (FiberX L (CurveK4 C hC))
      (S_fin.image (toFX L (CurveK4 C hC))) hne = W.pole hC := by
  dsimp only
  let S_fin := moving hC Q
  have hneS : S_fin.Nonempty := moving_nonempty W hC hdet
  let hne : (S_fin.image (toFX L (CurveK4 C hC))).Nonempty := hneS.image _
  let : Algebra BaseField (FiberX L (CurveK4 C hC)) :=
    ((algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))).comp baseFieldEquivRatFunc.toRingHom).toAlgebra
  let φ : Poly4 →ₐ[BaseField] FiberX L (CurveK4 C hC) :=
    { toRingHom := evalFX hC
      commutes' := fun r => evalFX_C hC r }
  ext v
  have hv_const : ∀ c : BaseField, c ≠ 0 →
      Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v
        (algebraMap BaseField (FiberX L (CurveK4 C hC)) c) = 1 := fun c hc => by
    change Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v
      (algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (baseFieldEquivRatFunc c)) = 1
    exact Place.val_algebraMap_F (RatFunc L) (FiberX L (CurveK4 C hC)) v
      ((map_ne_zero_iff baseFieldEquivRatFunc baseFieldEquivRatFunc.injective).mpr hc)
  have hsup_eq := Koala7014.ShiftedBasis.sup_val_eq_of_span_eq
    (Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v) hv_const φ
    (A := Q) (B := W.terms) hdet
  let dL : ℤ := mobileDivCurve (RatFunc L) (FiberX L (CurveK4 C hC))
    (S_fin.image (toFX L (CurveK4 C hC))) hne v
  let dR : ℤ := W.pole hC v
  have hLHS : (Q).sup
      (fun p => Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v (evalFX hC p)) =
      WithZero.exp dL := by
    apply le_antisymm
    · refine Finset.sup_le fun p hp => ?_
      by_cases hp0 : CurveK4.fromPoly4 C hC p = 0
      · have hev0 : evalFX hC p = 0 := by
          change toFX L (CurveK4 C hC) (CurveK4.fromPoly4 C hC p) = 0
          rw [hp0, map_zero]
        rw [hev0, map_zero]; exact zero_le
      · have hmem : evalFX hC p ∈ S_fin.image (toFX L (CurveK4 C hC)) :=
          Finset.mem_image.mpr ⟨CurveK4.fromPoly4 C hC p,
            Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hp, hp0⟩, rfl⟩
        have hev_ne : evalFX hC p ≠ 0 :=
          (map_ne_zero_iff (toFX L (CurveK4 C hC)) (toFX L (CurveK4 C hC)).injective).mpr hp0
        rw [Place.val_eq_exp_neg_ord (RatFunc L) (FiberX L (CurveK4 C hC)) v hev_ne,
          WithZero.exp_le_exp]
        exact Finset.le_sup' (f := fun y => -Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v y)
          hmem
    · obtain ⟨y, hy_mem, hy_eq⟩ := Finset.exists_mem_eq_sup' hne
        (fun y => -Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v y)
      obtain ⟨x, hx_S, rfl⟩ := Finset.mem_image.mp hy_mem
      have hx0 : x ≠ 0 := moving_ne_zero hC Q hx_S
      obtain ⟨p, hp_poly, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hx_S).1
      have hev_ne : evalFX hC p ≠ 0 :=
        (map_ne_zero_iff (toFX L (CurveK4 C hC)) (toFX L (CurveK4 C hC)).injective).mpr hx0
      have hdL_eq : dL = -Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v (evalFX hC p) := hy_eq
      rw [hdL_eq, ← Place.val_eq_exp_neg_ord (RatFunc L) (FiberX L (CurveK4 C hC)) v hev_ne]
      exact Finset.le_sup (f := fun q => Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v
        (evalFX hC q)) hp_poly
  have hRHS : ((W.finite).toFinset.image
      (fun m => MvPolynomial.monomial m (1 : BaseField))).sup
      (fun p => Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v (evalFX hC p)) =
      WithZero.exp dR := by
    apply le_antisymm
    · refine Finset.sup_le fun p hp => ?_
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hp
      have hm_bz := W.finite.mem_toFinset.mp hm
      exact monomial_mem_rrSpace_poleDivOfSet hC hm_bz v
    · by_cases hd0 : dR = 0
      · rw [hd0, WithZero.exp_zero]
        have h0_mem : MvPolynomial.monomial (0 : Fin 4 →₀ ℕ) (1 : BaseField) ∈
            (W.finite).toFinset.image
              (fun m => MvPolynomial.monomial m (1 : BaseField)) :=
          Finset.mem_image.mpr ⟨0,
              (W.finite.mem_toFinset.mpr W.zero),rfl⟩
        have h1 : Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v
            (evalFX hC (MvPolynomial.monomial (0 : Fin 4 →₀ ℕ) (1 : BaseField))) = 1 := by
          have : evalFX hC (MvPolynomial.monomial (0 : Fin 4 →₀ ℕ) (1 : BaseField)) = 1 := by simp
          rw [this, map_one]
        rw [← h1]
        exact Finset.le_sup (f := fun p => Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v
          (evalFX hC p)) h0_mem
      · have hnn : 0 ≤ dR := poleDivOfSet_nonneg hC _ v
        have hpos : 0 < (W.finite).toFinset.sup (fun m =>
            (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
              (evalFX hC (MvPolynomial.monomial m 1)))).toNat) := by
          dsimp only [dR] at hd0 hnn; rw [Window.pole, poleDivOfSet_apply] at hd0 hnn; omega
        have hneM : (W.finite).toFinset.Nonempty :=
          ⟨0, (W.finite).mem_toFinset.mpr (W.zero)⟩
        obtain ⟨m, hm_fin, hmax⟩ := Finset.exists_max_image
          (W.finite).toFinset
          (fun m' => (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
            (evalFX hC (MvPolynomial.monomial m' 1)))).toNat) hneM
        have hm_eq : (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
            (evalFX hC (MvPolynomial.monomial m 1)))).toNat =
            (W.finite).toFinset.sup (fun m' =>
              (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
                (evalFX hC (MvPolynomial.monomial m' 1)))).toNat) :=
          le_antisymm
            (Finset.le_sup (f := fun m' => (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
              (evalFX hC (MvPolynomial.monomial m' 1)))).toNat) hm_fin)
            (Finset.sup_le hmax)
        have hm_ne : evalFX hC (MvPolynomial.monomial m (1 : BaseField)) ≠ 0 := fun h0 => by
          have hord0 : Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v 0 = 0 := by simp [Place.ord]
          rw [h0, hord0] at hm_eq; simp at hm_eq; omega
        have hdR_eq : dR = -Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
            (evalFX hC (MvPolynomial.monomial m 1)) := by
          dsimp only [dR]; rw [Window.pole, poleDivOfSet_apply, ← hm_eq]; omega
        have hm_bz := (W.finite).mem_toFinset.mp hm_fin
        have hm_sh : m ∈ W.support := hm_bz
        have hmem_img : MvPolynomial.monomial m (1 : BaseField) ∈
            (W.finite).toFinset.image
              (fun m' => MvPolynomial.monomial m' (1 : BaseField)) :=
          Finset.mem_image.mpr ⟨m,
            (W.finite).mem_toFinset.mpr hm_sh, rfl⟩
        rw [hdR_eq, ← Place.val_eq_exp_neg_ord (RatFunc L) (FiberX L (CurveK4 C hC)) v hm_ne]
        exact Finset.le_sup (f := fun p => Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v
          (evalFX hC p)) hmem_img
  have hexp_eq : WithZero.exp dL = WithZero.exp dR := by
    rw [← hLHS, ← hRHS]
    exact hsup_eq
  exact le_antisymm (WithZero.exp_le_exp.mp hexp_eq.le) (WithZero.exp_le_exp.mp hexp_eq.ge)
lemma moving_spans_FX (hs : Spans C W.front)
    (hC : Witness C D) {Q : Finset Poly4}
    (hdet : W.generates Q) :
    Submodule.span (RatFunc (RatFunc L))
      (((moving hC Q).image (toFX L (CurveK4 C hC)) :
        Finset (FiberX L (CurveK4 C hC))) : Set (FiberX L (CurveK4 C hC))) = ⊤ := by
  rw [eq_top_iff, ← W.spans_curve hC hs]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨m, hm, rfl⟩
  have hm_sh : embed3 m ∈ W.support := hm
  have hmem_span : MvPolynomial.monomial (embed3 m) (1 : BaseField) ∈
      Submodule.span BaseField (Q : Set Poly4) := by
    unfold Window.generates at hdet
    rw [hdet]
    exact Submodule.subset_span (W.term_mem hm_sh)
  change evalFX hC (MvPolynomial.monomial (embed3 m) (1 : BaseField)) ∈ _
  refine Submodule.span_induction
    (p := fun q _ => evalFX hC q ∈ Submodule.span (RatFunc (RatFunc L))
      (((moving hC Q).image (toFX L (CurveK4 C hC)) :
        Finset (FiberX L (CurveK4 C hC))) : Set (FiberX L (CurveK4 C hC))))
    ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun _ _ _ _ hx hy => by rw [map_add]; exact Submodule.add_mem _ hx hy)
    (fun c q _ hq => by
      rw [MvPolynomial.smul_eq_C_mul, map_mul, evalFX_C]
      let cRF : RatFunc (RatFunc L) := algebraMap (RatFunc L) (RatFunc (RatFunc L))
        (baseFieldEquivRatFunc c)
      have hsm : algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (baseFieldEquivRatFunc c) *
          evalFX hC q = cRF • evalFX hC q := by
        rw [Algebra.smul_def]
        congr 1
      rw [hsm]
      exact Submodule.smul_mem _ cRF hq) hmem_span
  intro q hq
  by_cases hq0 : CurveK4.fromPoly4 C hC q = 0
  · change toFX L (CurveK4 C hC) (CurveK4.fromPoly4 C hC q) ∈ _
    rw [hq0, map_zero]; exact Submodule.zero_mem _
  · exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨CurveK4.fromPoly4 C hC q,
        Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_coe.mp hq), hq0⟩, rfl⟩))
lemma moving_spans_FZ (hs : Spans C W.front)
    (hC : Witness C D) {Q : Finset Poly4}
    (hdet : W.generates Q) :
    let S_fin_sw : Finset (SwapK L (CurveK4 C hC)) := moving hC Q
    Submodule.span (RatFunc (RatFunc L))
      ((S_fin_sw.image (toFX L (SwapK L (CurveK4 C hC))) : Finset (FiberZ L (CurveK4 C hC))) :
        Set (FiberZ L (CurveK4 C hC))) = ⊤ := by
  dsimp only
  let S_fin_sw : Finset (SwapK L (CurveK4 C hC)) := moving hC Q
  let eXZ : FiberX L (CurveK4 C hC) ≃+* FiberZ L (CurveK4 C hC) := RingEquiv.refl (CurveK4 C hC)
  rw [eq_top_iff]
  intro y _
  have hy_mem : eXZ.symm y ∈ Submodule.span (RatFunc (RatFunc L))
      (((moving hC Q).image (toFX L (CurveK4 C hC)) :
        Finset (FiberX L (CurveK4 C hC))) : Set (FiberX L (CurveK4 C hC))) := by
    rw [moving_spans_FX W hs hC hdet]; trivial
  have hmem := Submodule.span_induction
    (p := fun z _ => eXZ z ∈ Submodule.span (RatFunc (RatFunc L))
      ((S_fin_sw.image (toFX L (SwapK L (CurveK4 C hC))) : Finset (FiberZ L (CurveK4 C hC))) :
        Set (FiberZ L (CurveK4 C hC))))
    (fun z hz => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
      exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x, hx, rfl⟩)))
    (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun _ _ _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
    (fun (r : RatFunc (RatFunc L)) z _ hz => by
      let r' : RatFunc (RatFunc L) :=
        K0Field.equivRatFunc L (swapK0 L ((K0Field.equivRatFunc L).symm r))
      have hsmul : eXZ (r • z) = r' • eXZ z := by
        let zK : CurveK4 C hC := (toFX L (CurveK4 C hC)).symm z
        let r0 : K0Field L := (K0Field.equivRatFunc L).symm r
        have hr' : (K0Field.equivRatFunc L).symm r' = swapK0 L r0 := AlgEquiv.symm_apply_apply _ _
        change algebraMap (K0Field L) (CurveK4 C hC) r0 * zK =
          algebraMap (K0Field L) (CurveK4 C hC) (swapK0 L ((K0Field.equivRatFunc L).symm r')) * zK
        rw [hr', swapK0_swapK0]
      rw [hsmul]
      exact Submodule.smul_mem _ r' hz) hy_mem
  rwa [eXZ.apply_symm_apply] at hmem
lemma moving_Z_bound (hs : Spans C W.front)
    (hC : Witness C D) {Q : Finset Poly4}
    (hdet : W.generates Q) :
    let S_fin_sw : Finset (SwapK L (CurveK4 C hC)) := moving hC Q
    let hneZ : (S_fin_sw.image (toFX L (SwapK L (CurveK4 C hC)))).Nonempty :=
      (moving_nonempty W hC hdet).image _
    let Δ_Z := mobileDivCurve (RatFunc L) (FiberZ L (CurveK4 C hC))
      (S_fin_sw.image (toFX L (SwapK L (CurveK4 C hC)))) hneZ
    0 ≤ Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC)) Δ_Z ∧
    Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC))
      (diffDiv (RatFunc L) (FiberZ L (CurveK4 C hC))) ≤
      2 * Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC)) Δ_Z := by
  dsimp only
  let S_fin_sw : Finset (SwapK L (CurveK4 C hC)) := moving hC Q
  have hneS : (moving hC Q).Nonempty := moving_nonempty W hC hdet
  let S_Z : Finset (FiberZ L (CurveK4 C hC)) := S_fin_sw.image (toFX L (SwapK L (CurveK4 C hC)))
  have hneZ : S_Z.Nonempty := hneS.image _
  let Δ_Z := mobileDivCurve (RatFunc L) (FiberZ L (CurveK4 C hC)) S_Z hneZ
  obtain ⟨m₀, hm₀⟩ := hneS
  have hm₀_ne : m₀ ≠ 0 := moving_ne_zero hC Q hm₀
  let y₀ : FiberZ L (CurveK4 C hC) := toFX L (SwapK L (CurveK4 C hC)) m₀
  have hy₀_mem : y₀ ∈ S_Z := Finset.mem_image_of_mem _ hm₀
  have hy₀_ne : y₀ ≠ 0 :=
    (map_ne_zero_iff (toFX L (SwapK L (CurveK4 C hC)))
      (toFX L (SwapK L (CurveK4 C hC))).injective).mpr hm₀_ne
  have hS_Z_ne : ∀ y ∈ S_Z, y ≠ 0 := fun y hy => by
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hy
    exact (map_ne_zero_iff (toFX L (SwapK L (CurveK4 C hC)))
      (toFX L (SwapK L (CurveK4 C hC))).injective).mpr (moving_ne_zero hC Q hm)
  let S_div : Finset (FiberZ L (CurveK4 C hC)) := S_Z.image (· / y₀)
  have h1_div : (1 : FiberZ L (CurveK4 C hC)) ∈ S_div :=
    Finset.mem_image.mpr ⟨y₀, hy₀_mem, div_self hy₀_ne⟩
  have hne_div : S_div.Nonempty := ⟨1, h1_div⟩
  let Δ_Z' := poleDivMobileCurve (RatFunc L) (FiberZ L (CurveK4 C hC)) S_div hne_div
  have hΔ_shift : Δ_Z + principalDiv (RatFunc L) (FiberZ L (CurveK4 C hC)) y₀ = Δ_Z' := by
    ext v
    dsimp only [Δ_Z, Δ_Z']
    rw [Finsupp.add_apply, mobileDivCurve_apply, principalDiv_apply _ _ hy₀_ne v,
      poleDivMobileCurve_apply]
    have hord_div : ∀ y ∈ S_Z,
        -Place.ord (RatFunc L) (FiberZ L (CurveK4 C hC)) v (y / y₀) =
          -Place.ord (RatFunc L) (FiberZ L (CurveK4 C hC)) v y +
          Place.ord (RatFunc L) (FiberZ L (CurveK4 C hC)) v y₀ := fun y hy => by
      rw [Place.ord_div (RatFunc L) (FiberZ L (CurveK4 C hC)) v (hS_Z_ne y hy) hy₀_ne]; ring
    apply le_antisymm
    · rw [← le_sub_iff_add_le]
      refine Finset.sup'_le _ _ fun y hy => ?_
      have hmem : y / y₀ ∈ S_div := Finset.mem_image_of_mem _ hy
      have hle := Finset.le_sup' (f := fun u =>
        max 0 (-Place.ord (RatFunc L) (FiberZ L (CurveK4 C hC)) v u)) hmem
      have hmax := le_max_right (0 : ℤ)
        (-Place.ord (RatFunc L) (FiberZ L (CurveK4 C hC)) v (y / y₀))
      have hd := hord_div y hy
      omega
    · refine Finset.sup'_le _ _ fun u hu => ?_
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hu
      rw [hord_div y hy]
      refine max_le ?_ ?_
      · have hle := Finset.le_sup' (f := fun x =>
          -Place.ord (RatFunc L) (FiberZ L (CurveK4 C hC)) v x) hy₀_mem
        omega
      · have hle := Finset.le_sup' (f := fun x =>
          -Place.ord (RatFunc L) (FiberZ L (CurveK4 C hC)) v x) hy
        omega
  have hdeg_eq : Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC)) Δ_Z =
      Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC)) Δ_Z' := by
    have h := congr_arg (Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC))) hΔ_shift
    rw [Divisor.deg_add, deg_principalDiv (RatFunc L) (FiberZ L (CurveK4 C hC)) hy₀_ne,
      add_zero] at h
    exact h
  have hΔ_Z'_nn : 0 ≤ Δ_Z' := fun v => by
    dsimp only [Δ_Z']; rw [poleDivMobileCurve_apply]
    exact le_trans (le_max_left 0 _)
      (Finset.le_sup' (f := fun m =>
        max 0 (-Place.ord (RatFunc L) (FiberZ L (CurveK4 C hC)) v m)) h1_div)
  have hdeg_nn : 0 ≤ Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC)) Δ_Z := by
    rw [hdeg_eq]
    have h := Divisor.deg_mono (RatFunc L) (FiberZ L (CurveK4 C hC)) hΔ_Z'_nn
    rwa [Divisor.deg_zero] at h
  have hS_div_rr : (S_div : Set (FiberZ L (CurveK4 C hC))) ⊆
      (rrSpace (RatFunc L) (FiberZ L (CurveK4 C hC)) Δ_Z' : Set (FiberZ L (CurveK4 C hC))) := by
    intro u hu v
    have hu_fin : u ∈ S_div := Finset.mem_coe.mp hu
    by_cases hu0 : u = 0
    · rw [hu0, map_zero]; exact bot_le
    · rw [Place.val_le_exp_iff (RatFunc L) (FiberZ L (CurveK4 C hC)) v hu0]
      dsimp only [Δ_Z']; rw [poleDivMobileCurve_apply]
      have hle := Finset.le_sup' (f := fun z =>
        max 0 (-Place.ord (RatFunc L) (FiberZ L (CurveK4 C hC)) v z)) hu_fin
      omega
  have hS_div_spans : Submodule.span (RatFunc (RatFunc L))
      (S_div : Set (FiberZ L (CurveK4 C hC))) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hzy₀ : z * y₀ ∈ Submodule.span (RatFunc (RatFunc L))
        (S_Z : Set (FiberZ L (CurveK4 C hC))) := by
      rw [moving_spans_FZ W hs hC hdet]; trivial
    have hdiv_mem : (z * y₀) / y₀ ∈ Submodule.span (RatFunc (RatFunc L))
        (S_div : Set (FiberZ L (CurveK4 C hC))) := by
      refine Submodule.span_induction
        (p := fun w _ => w / y₀ ∈ Submodule.span (RatFunc (RatFunc L))
          (S_div : Set (FiberZ L (CurveK4 C hC))))
        (fun w hw => Submodule.subset_span (Finset.mem_coe.mpr
          (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hw))))
        (by rw [zero_div]; exact Submodule.zero_mem _)
        (fun _ _ _ _ ha hb => by rw [add_div]; exact Submodule.add_mem _ ha hb)
        (fun r w _ hw => by
          rw [Algebra.smul_def, mul_div_assoc, ← Algebra.smul_def]
          exact Submodule.smul_mem _ r hw) hzy₀
    rwa [mul_div_cancel_right₀ z hy₀_ne] at hdiv_mem
  have htame_FZ : ringChar (RatFunc L) = 0 ∨
      Module.finrank (RatFunc (RatFunc L)) (FiberZ L (CurveK4 C hC)) < ringChar (RatFunc L) := by
    rw [FiberX.ringChar_ratFunc L]
    change ringChar L = 0 ∨ Module.finrank (K0Field L) (SwapK L (CurveK4 C hC)) < ringChar L
    rw [(SwapK.finrank_eq L (CurveK4 C hC)).2]
    exact CurveK4.tame_K0 C hC
  have hG_le := ConstFiber.different_deg_le_two_mul_deg_of_span_tame
    (RatFunc L) (FiberZ L (CurveK4 C hC)) htame_FZ hS_div_rr hS_div_spans
  rw [← hdeg_eq] at hG_le
  exact ⟨hdeg_nn, hG_le⟩
end
end Quartz71.Census
end

/- QuartzStill -/
section
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
namespace Quartz71.Census
noncomputable section
open scoped BigOperators Classical Polynomial
open K1_14 (L liftPoly)
open Koala6971.Order2 (hasse2)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4 RatZ Poly3Z toPoly3Z)
open Koala7014.Bezout4Cap (Cap4 Chamber4 Support4Cap Support4Cap3 deg4Cap Support4Cap_finite
  zero_mem_Support4Cap)
open Koala7014.ShiftedBasis (PopovBasis rowWt shiftedIndex mem_shiftedIndex shiftedGen
  shiftedGen_aeval_jet shiftedGen_span_eq_support4Cap_span one_mem_shiftedGen_span
  shiftedGen_sup_val_eq_support4Cap shifted_basis_dichotomy subVanishPoly)
open CurveRR7000 CurveRRConst7000 SurfaceAtlas7000 SurfaceBlowup7000 SurfaceCanonical7000
  SurfaceInter7000 CurveFiberDeg7000 TameJung7000 Castelnuovo7000 Bezoutian4Cap7014
open Bezoutian3Cap7000 (ringChar_L baseFieldEquivRatFunc baseFieldEquivRatFunc_algebraMap embed3)
open BranchContactCore7000 MobileSystem7000 CoreMode0Hodge7000 CoreMode1Hodge7014
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Soft.Twist (p σ)
open Koala7014.IsolatedJet22J (IsolatedCurve22J_7014 lamMode1 Kcost1)
open ZeroVertDiff7000 (zero_vert_diff_node_dichotomy)
open Quartz71.Curve (Model Family double_count_lt_seven_mul_7014)
variable (W : Window) {C : Ideal Poly4} {D : ℕ}
theorem Window.weight_pos (hC : Witness C D) :
    1 ≤ Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (W.pole hC) := by
  let Yk : FiberX L (CurveK4 C hC) := evalFX hC (MvPolynomial.X (0 : Fin 4))
  have hYk_ne : Yk ≠ 0 := fun h0 =>
    hC.dom_Y Polynomial.X Polynomial.X_ne_zero (by
      rw [← ker_evalFX hC, RingHom.mem_ker, Polynomial.aeval_X]; exact h0)
  have hY_in_S : Finsupp.single (0 : Fin 4) 1 ∈ W.support := W.value
  have hle : poleDivElem (RatFunc L) (FiberX L (CurveK4 C hC)) Yk ≤ W.pole hC := fun v => by
    rw [poleDivElem_apply hYk_ne v, Window.pole, poleDivOfSet_apply]
    have hm := W.finite.mem_toFinset.mpr hY_in_S
    have hsup := Finset.le_sup (f := fun m' =>
      (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
        (evalFX hC (MvPolynomial.monomial m' 1)))).toNat) hm
    have hX0 : MvPolynomial.monomial (Finsupp.single (0 : Fin 4) 1) (1 : BaseField) =
        MvPolynomial.X 0 := rfl
    rw [hX0] at hsup
    have hsupZ : (((max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v Yk)).toNat : ℕ) : ℤ) ≤
        _ := Int.ofNat_le.mpr hsup
    omega
  have hY_pole_pos : 1 ≤ Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC))
      (poleDivElem (RatFunc L) (FiberX L (CurveK4 C hC)) Yk) := by
    by_contra hlt; push Not at hlt
    have hnn : 0 ≤ poleDivElem (RatFunc L) (FiberX L (CurveK4 C hC)) Yk := fun v => by
      rw [Finsupp.zero_apply, poleDivElem_apply hYk_ne v]; omega
    have h0 : poleDivElem (RatFunc L) (FiberX L (CurveK4 C hC)) Yk = 0 := by
      ext v
      by_contra hne
      have hne' : poleDivElem (RatFunc L) (FiberX L (CurveK4 C hC)) Yk v ≠ 0 := by simpa using hne
      have hpos : 1 ≤ poleDivElem (RatFunc L) (FiberX L (CurveK4 C hC)) Yk v := by
        have := hnn v; rw [Finsupp.zero_apply] at this; omega
      have hdeg_pos : 1 ≤ Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC))
          (poleDivElem (RatFunc L) (FiberX L (CurveK4 C hC)) Yk) := by
        unfold Divisor.deg
        rw [Finsupp.sum]
        have hv_mem : v ∈ (poleDivElem (RatFunc L) (FiberX L (CurveK4 C hC)) Yk).support :=
          Finsupp.mem_support_iff.mpr hne'
        have hterm : 1 ≤ poleDivElem (RatFunc L) (FiberX L (CurveK4 C hC)) Yk v *
            (Place.deg (RatFunc L) (FiberX L (CurveK4 C hC)) v : ℤ) :=
          one_le_mul_of_one_le_of_one_le hpos
            (by exact_mod_cast Place.deg_pos (RatFunc L) (FiberX L (CurveK4 C hC)) v)
        have hsum_ge := Finset.single_le_sum
          (f := fun w => poleDivElem (RatFunc L) (FiberX L (CurveK4 C hC)) Yk w *
            (Place.deg (RatFunc L) (FiberX L (CurveK4 C hC)) w : ℤ))
          (fun w _ => mul_nonneg (hnn w) (Nat.cast_nonneg _)) hv_mem
        linarith
      omega
    have hYk_rr0 : Yk ∈ rrSpace (RatFunc L) (FiberX L (CurveK4 C hC)) 0 := fun v => by
      have hv0 : poleDivElem (RatFunc L) (FiberX L (CurveK4 C hC)) Yk v = 0 := by rw [h0]; rfl
      rw [poleDivElem_apply hYk_ne v] at hv0
      rw [Finsupp.zero_apply,
        Place.val_le_exp_iff (RatFunc L) (FiberX L (CurveK4 C hC)) v hYk_ne 0]
      omega
    have hYk_alg : IsAlgebraic (RatFunc L) Yk := by
      let A0 : Subalgebra (RatFunc L) (FiberX L (CurveK4 C hC)) :=
        { carrier :=
            (rrSpace (RatFunc L) (FiberX L (CurveK4 C hC)) 0 : Set (FiberX L (CurveK4 C hC)))
          add_mem' := (rrSpace (RatFunc L) (FiberX L (CurveK4 C hC)) 0).add_mem
          one_mem' := fun v => by simp
          mul_mem' := fun hf hg => by
            simpa using rrSpace_mul_mem (RatFunc L) (FiberX L (CurveK4 C hC)) hf hg
          algebraMap_mem' := fun c v => by
            change Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v
              (algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) c) ≤ WithZero.exp 0
            rw [WithZero.exp_zero]
            rcases eq_or_ne c 0 with rfl | hc
            · simp
            · rw [Place.val_algebraMap_F (RatFunc L) (FiberX L (CurveK4 C hC)) v hc] }
      letI : FiniteDimensional (RatFunc L) A0 :=
        inferInstanceAs
          (FiniteDimensional (RatFunc L) (rrSpace (RatFunc L) (FiberX L (CurveK4 C hC)) 0))
      exact (IsIntegral.map A0.val (Algebra.IsIntegral.isIntegral (⟨Yk, hYk_rr0⟩ : A0))).isAlgebraic
    obtain ⟨f, hf0, hfev⟩ := hYk_alg
    let fB : Polynomial BaseField := f.map baseFieldEquivRatFunc.symm.toRingHom
    have hfB0 : fB ≠ 0 := fun hzero =>
      hf0 (Polynomial.map_injective _ baseFieldEquivRatFunc.symm.injective
        (by simpa [fB] using hzero))
    have hev_all : ∀ g : Polynomial (RatFunc L),
        evalFX hC (Polynomial.aeval (MvPolynomial.X (0 : Fin 4))
            (g.map baseFieldEquivRatFunc.symm.toRingHom)) =
          Polynomial.aeval (R := RatFunc L) Yk g := fun g => by
      induction g using Polynomial.induction_on' with
      | add g₁ g₂ h₁ h₂ => rw [Polynomial.map_add, map_add, map_add, map_add, h₁, h₂]
      | monomial n c =>
        rw [Polynomial.map_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial,
          map_mul, map_pow, MvPolynomial.algebraMap_eq, evalFX_C]
        change algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))
            (baseFieldEquivRatFunc (baseFieldEquivRatFunc.symm c)) * Yk ^ n = _
        rw [AlgEquiv.apply_symm_apply]
    have hmemC : Polynomial.aeval (MvPolynomial.X (0 : Fin 4)) fB ∈ C := by
      rw [← ker_evalFX hC, RingHom.mem_ker, hev_all f, hfev]
    exact hC.dom_Y fB hfB0 hmemC
  exact le_trans hY_pole_pos (Divisor.deg_mono (RatFunc L) (FiberX L (CurveK4 C hC)) hle)
theorem still
    (M : Model) {Γ : Finset K}
    (F : Family M Γ)
    (hoh_lo : 0 ≤ M.overhead) (hoh_hi : M.overhead ≤ 5433)
    (hC : Witness C D)
    (hG0 : Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC))
      (diffDiv (RatFunc L) (FiberZ L (CurveK4 C hC))) = 0)
    (Γ_C : Finset K) (hΓ_sub : Γ_C ⊆ Γ)
    (v_of : K → Place (RatFunc L) (FiberX L (CurveK4 C hC)))
    (hv_z : ∀ γ ∈ Γ_C,
      Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) (v_of γ)
        (evalFX hC (MvPolynomial.X (3 : Fin 4)) -
          algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))
            (RatFunc.C (algebraMap K L (M.label γ)))) < 1)
    (hv_Y : ∀ γ ∈ Γ_C,
      Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) (v_of γ)
        (evalFX hC (MvPolynomial.X (0 : Fin 4)) -
          algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))
            (algebraMap (Polynomial L) (RatFunc L) (liftPoly (F.scalar γ)))) < 1) :
    (Γ_C.card : ℚ) ≤
      (89 / 10 : ℚ) * (Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (W.pole hC) : ℚ) := by
  let Yk : FiberX L (CurveK4 C hC) := evalFX hC (MvPolynomial.X (0 : Fin 4))
  have hYk_ne : Yk ≠ 0 := fun h0 =>
    hC.dom_Y Polynomial.X Polynomial.X_ne_zero (by
      rw [← ker_evalFX hC, RingHom.mem_ker, Polynomial.aeval_X]; exact h0)
  have hY_in_S : Finsupp.single (0 : Fin 4) 1 ∈ W.support := W.value
  have hpoleY_le : poleDivElem (RatFunc L) (FiberX L (CurveK4 C hC)) Yk ≤ W.pole hC := fun v => by
    rw [poleDivElem_apply hYk_ne v, Window.pole, poleDivOfSet_apply]
    have hm := W.finite.mem_toFinset.mpr hY_in_S
    have hsup := Finset.le_sup (f := fun m' =>
      (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
        (evalFX hC (MvPolynomial.monomial m' 1)))).toNat) hm
    have hX0 : MvPolynomial.monomial (Finsupp.single (0 : Fin 4) 1) (1 : BaseField) =
        MvPolynomial.X 0 := rfl
    rw [hX0] at hsup
    have hsupZ : (((max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v Yk)).toNat : ℕ) : ℤ) ≤
        _ := Int.ofNat_le.mpr hsup
    omega
  have ha_pos_z : 1 ≤ Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (W.pole hC) :=
    W.weight_pos hC
  let a : ℕ := (Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (W.pole hC)).toNat
  have ha_cast : (a : ℤ) = Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (W.pole hC) :=
    Int.toNat_of_nonneg (by omega)
  have ha_pos : 1 ≤ a := by omega
  have hdegY_le_a : Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC))
      (poleDivElem (RatFunc L) (FiberX L (CurveK4 C hC)) Yk) ≤ (a : ℤ) := by
    rw [ha_cast]; exact Divisor.deg_mono _ _ hpoleY_le
  let z_of : K → L := fun γ => algebraMap K L (M.label γ)
  have hz_inj : Set.InjOn z_of Γ_C := fun γ₁ _ γ₂ _ h => by
    have hlbl : M.label γ₁ = M.label γ₂ := (algebraMap K L).injective h
    unfold Model.label at hlbl
    exact sub_left_inj.mp hlbl
  let s_of : K → L[X] := fun γ => liftPoly (F.scalar γ)
  have hs_inj : Set.InjOn s_of Γ_C := fun γ₁ hγ₁ γ₂ hγ₂ h =>
    F.distinct (hΓ_sub hγ₁) (hΓ_sub hγ₂)
      (Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective h)
  have hs_deg : ∀ γ ∈ Γ_C, (s_of γ).natDegree ≤ 136504 := fun γ hγ => by
    dsimp only [s_of, liftPoly]
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap K L).injective]
    rcases (F.mark γ (hΓ_sub hγ)).scalar_degree with h0 | hle
    · rw [h0, Polynomial.natDegree_zero]; omega
    · change ((F.scalar γ).natDegree : ℤ) ≤ (131072 : ℤ) - 1 + M.overhead at hle
      omega
  let nodeL : P1.I → L := fun i => algebraMap K L (P1.node i)
  have hnode_inj : Function.Injective nodeL :=
    (algebraMap K L).injective.comp P1.node.injective
  let wordL : P1.I → L := fun i => algebraMap K L (M.word i)
  have hagree : ∀ γ ∈ Γ_C,
      178363 ≤ (Finset.univ.filter fun i : P1.I => (s_of γ).eval (nodeL i) = wordL i).card := by
    intro γ hγ
    let B := (F.mark γ (hΓ_sub hγ)).bad
    have hsub : B.support ⊆
        Finset.univ.filter fun i : P1.I => (s_of γ).eval (nodeL i) = wordL i := by
      intro i hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
      dsimp only [s_of, liftPoly, nodeL, wordL]
      rw [Polynomial.eval_map_apply, (F.mark γ (hΓ_sub hγ)).scalar_hits i hi]
    exact le_trans B.agreement (Finset.card_le_card hsub)
  have hdich : ∀ i : P1.I,
      (Γ_C.filter fun γ => (s_of γ).eval (nodeL i) = wordL i).card ≤ a ∨
      (Γ_C.filter fun γ => (s_of γ).eval (nodeL i) ≠ wordL i).card ≤ a := by
    intro i
    have hv_z' : ∀ γ ∈ Γ_C,
        Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) (v_of γ)
          (algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) RatFunc.X -
            algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (RatFunc.C (z_of γ))) < 1 :=
      fun γ hγ => by rw [← evalFX_X3 hC]; exact hv_z γ hγ
    rcases zero_vert_diff_node_dichotomy (CurveK4.tame_K0 C hC) hG0 Yk hYk_ne
        Γ_C z_of hz_inj s_of v_of hv_z' hv_Y (nodeL i) (wordL i) with h1 | h2
    · left
      have : ((Γ_C.filter fun γ => (s_of γ).eval (nodeL i) = wordL i).card : ℤ) ≤ (a : ℤ) :=
        le_trans h1 hdegY_le_a
      omega
    · right
      have : ((Γ_C.filter fun γ => (s_of γ).eval (nodeL i) ≠ wordL i).card : ℤ) ≤ (a : ℤ) :=
        le_trans h2 hdegY_le_a
      omega
  have hlt : Γ_C.card < 7 * a :=
    double_count_lt_seven_mul_7014 Γ_C s_of hs_inj hs_deg nodeL hnode_inj wordL hagree a ha_pos
      hdich
  rw [← ha_cast]
  have hq : (Γ_C.card : ℚ) ≤ 7 * (a : ℚ) := by
    have hnat : Γ_C.card ≤ 7 * a := le_of_lt hlt
    exact_mod_cast hnat
  have ha_nn : (0 : ℚ) ≤ (a : ℚ) := Nat.cast_nonneg a
  push_cast
  linarith
end
end Quartz71.Census
end

/- QuartzMissing -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
namespace Quartz71.Census
noncomputable section
open scoped BigOperators Classical Polynomial
open K1_14 (L liftPoly)
open Koala6971.Order2 (hasse2)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4 RatZ Poly3Z toPoly3Z)
open Koala7014.Bezout4Cap (Cap4 Chamber4 Support4Cap Support4Cap3 deg4Cap Support4Cap_finite
  zero_mem_Support4Cap)
open Koala7014.ShiftedBasis (PopovBasis rowWt shiftedIndex mem_shiftedIndex shiftedGen
  shiftedGen_aeval_jet shiftedGen_span_eq_support4Cap_span one_mem_shiftedGen_span
  shiftedGen_sup_val_eq_support4Cap shifted_basis_dichotomy subVanishPoly)
open CurveRR7000 CurveRRConst7000 SurfaceAtlas7000 SurfaceBlowup7000 SurfaceCanonical7000
  SurfaceInter7000 CurveFiberDeg7000 TameJung7000 Castelnuovo7000 Bezoutian4Cap7014
open Bezoutian3Cap7000 (ringChar_L baseFieldEquivRatFunc baseFieldEquivRatFunc_algebraMap embed3)
open BranchContactCore7000 MobileSystem7000 CoreMode0Hodge7000 CoreMode1Hodge7014
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Soft.Twist (p σ)
open Koala7014.IsolatedJet22J (IsolatedCurve22J_7014 lamMode1 Kcost1)
variable (W : Window) {C : Ideal Poly4} {D : ℕ}
def plainFamily
    (hC : Witness C D) : Finset (CurveK4 C hC) :=
  (((W.finite).toFinset).image
    fun m => CurveK4.fromPoly4 C hC (MvPolynomial.monomial m (1 : BaseField))).filter (· ≠ 0)
lemma exists_exp_of_mem_plainFamily
    (hC : Witness C D) {x : CurveK4 C hC} (hx : x ∈ plainFamily W hC) :
    ∃ e ∈ W.support,
      x = CurveK4.fromPoly4 C hC (MvPolynomial.monomial e (1 : BaseField)) := by
  obtain ⟨e, he, hEq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hx).1
  exact ⟨e, (W.finite).mem_toFinset.mp he, hEq.symm⟩
lemma plainSpans (hs : Spans C W.front)
    (hC : Witness C D) :
    Submodule.span (RatFunc (RatFunc L))
      (((plainFamily W hC).image (toFX L (CurveK4 C hC)) : Finset (FiberX L (CurveK4 C hC))) :
        Set (FiberX L (CurveK4 C hC))) = ⊤ := by
  rw [eq_top_iff, ← W.spans_curve hC hs]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨m, hm, rfl⟩
  dsimp only
  by_cases hm0 : CurveK4.fromPoly4 C hC (MvPolynomial.monomial (embed3 m) (1 : BaseField)) = 0
  · rw [hm0, map_zero]
    exact Submodule.zero_mem _
  · refine Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ?_))
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨embed3 m, ?_, rfl⟩, hm0⟩
    refine (W.finite).mem_toFinset.mpr ?_
    exact hm
lemma missing_bound (M : Curve.Model) (jet : K → Fin 4 → BaseField) (hs : Spans C W.front)
     (hC : Witness C D)
    (Γ_C : Finset K)
    (v_of : K → IsDedekindDomain.HeightOneSpectrum (O_fin (RatFunc L) (FiberX L (CurveK4 C hC))))
    (hv_under : ∀ γ ∈ Γ_C, (v_of γ).asIdeal.under (RatFunc L)[X] =
      Ideal.span ({Polynomial.X - Polynomial.C (RatFunc.C (algebraMap K L (M.label γ)))} :
        Set (RatFunc L)[X]))
    (hv_le : ∀ γ ∈ Γ_C, ∀ p : Poly4, (v_of γ).valuation (FiberX L (CurveK4 C hC)) (evalFX hC p) ≤ 1)
    (hv_lt : ∀ γ ∈ Γ_C, ∀ p : Poly4, (v_of γ).valuation (FiberX L (CurveK4 C hC))
      (evalFX hC p - algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))
        (baseFieldEquivRatFunc (MvPolynomial.aeval (jet γ) p))) < 1) :
    let Γ_miss := Γ_C.filter fun γ =>
      Place.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inl (v_of γ)) ≠ 1
    2 * (Γ_miss.card : ℤ) +
      Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC))
        (diffDiv (RatFunc L) (FiberX L (CurveK4 C hC))) ≤
      2 * Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (W.pole hC) := by
  dsimp only
  let S_fin := plainFamily W hC
  have hS_rr_FX : ((S_fin.image (toFX L (CurveK4 C hC)) : Finset (FiberX L (CurveK4 C hC))) :
      Set (FiberX L (CurveK4 C hC))) ⊆
      (rrSpace (RatFunc L) (FiberX L (CurveK4 C hC)) (W.pole hC) :
        Set (FiberX L (CurveK4 C hC))) := by
    rintro _ hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    obtain ⟨e, he, rfl⟩ := exists_exp_of_mem_plainFamily W hC hx
    exact monomial_mem_rrSpace_poleDivOfSet hC he
  have htame_FX : ringChar (RatFunc L) = 0 ∨
      Module.finrank (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) < ringChar (RatFunc L) := by
    rw [FiberX.ringChar_ratFunc L, FiberX.finrank_eq]
    exact CurveK4.tame_K0 C hC
  let Γ_miss := Γ_C.filter fun γ =>
    Place.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inl (v_of γ)) ≠ 1
  obtain ⟨b, hb_sub, hb_span, hb_li⟩ :=
    exists_linearIndependent (RatFunc (RatFunc L))
      ((S_fin.image (toFX L (CurveK4 C hC)) : Finset (FiberX L (CurveK4 C hC))) :
        Set (FiberX L (CurveK4 C hC)))
  let b_basis : Module.Basis b (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) :=
    Module.Basis.mk hb_li
      (by rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hb_span, plainSpans W hs hC])
  have : Finite b := Module.Finite.finite_basis b_basis
  let : Fintype b := Fintype.ofFinite b
  have hcard : Fintype.card b = Module.finrank (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) :=
    (Module.finrank_eq_card_basis b_basis).symm
  let e_b : Fin (Module.finrank (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC))) ≃ b :=
    (Fintype.equivFinOfCardEq hcard).symm
  let s : Fin (Module.finrank (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC))) →
      FiberX L (CurveK4 C hC) :=
    fun i => (e_b i : FiberX L (CurveK4 C hC))
  have hs_exp : ∀ i, ∃ e ∈ W.support,
      s i = evalFX hC (MvPolynomial.monomial e (1 : BaseField)) := fun i => by
    have hmem : s i ∈ S_fin.image (toFX L (CurveK4 C hC)) := Finset.mem_coe.mp (hb_sub (e_b i).2)
    obtain ⟨x, hx, hEq⟩ := Finset.mem_image.mp hmem
    obtain ⟨e, he, rfl⟩ := exists_exp_of_mem_plainFamily W hC hx
    exact ⟨e, he, hEq.symm⟩
  let mkZ : K → RatFunc L := fun γ => RatFunc.C (algebraMap K L (M.label γ))
  have hmkZ_inj : Function.Injective mkZ := fun γ₁ γ₂ h => by
    have h1 : Polynomial.C (algebraMap K L (M.label γ₁)) =
        Polynomial.C (algebraMap K L (M.label γ₂)) :=
      IsFractionRing.injective L[X] (RatFunc L) h
    have h2 : M.label γ₁ = M.label γ₂ := (algebraMap K L).injective (Polynomial.C_injective h1)
    unfold Curve.Model.label at h2
    exact sub_left_inj.mp h2
  let T_miss : Finset (RatFunc L) := Γ_miss.image mkZ
  have hT_card : T_miss.card = Γ_miss.card := Finset.card_image_of_injective _ hmkZ_inj
  have hs_indep : LinearIndependent (RatFunc (RatFunc L)) s := hb_li.comp e_b e_b.injective
  have hbound := ConstFiber.missing_rational_lifts_bound_tame (RatFunc L) (FiberX L (CurveK4 C hC))
    htame_FX hs_indep (fun i => hS_rr_FX (hb_sub (e_b i).2)) T_miss (by
      intro t₀ ht₀
      obtain ⟨γ, hγm, rfl⟩ := Finset.mem_image.mp ht₀
      have hγC : γ ∈ Γ_C := (Finset.mem_filter.mp hγm).1
      have hdeg_ne1 : Place.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inl (v_of γ)) ≠ 1 :=
        (Finset.mem_filter.mp hγm).2
      refine ⟨v_of γ, hv_under γ hγC, ?_⟩
      have hΔ_nn : 0 ≤ W.pole hC (Sum.inl (v_of γ)) := poleDivOfSet_nonneg hC _ _
      by_cases hΔ0 : W.pole hC (Sum.inl (v_of γ)) = 0
      · right
        refine ⟨hΔ0, ?_, fun i => ?_⟩
        · have := Place.deg_pos (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inl (v_of γ)); omega
        · obtain ⟨e, _, hs_eq⟩ := hs_exp i
          refine ⟨baseFieldEquivRatFunc
            (MvPolynomial.aeval (jet γ) (MvPolynomial.monomial e (1 : BaseField))), ?_⟩
          rw [hs_eq]; exact hv_lt γ hγC (MvPolynomial.monomial e 1)
      · left
        intro i
        obtain ⟨e, _, hs_eq⟩ := hs_exp i
        rw [hs_eq]
        exact (hv_le γ hγC (MvPolynomial.monomial e 1)).trans_lt
          (by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega))
  rwa [hT_card] at hbound
end
end Quartz71.Census
end

/- QuartzReady -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
namespace Quartz71.Census
noncomputable section
open scoped BigOperators Classical Polynomial
open K1_14 (L liftPoly)
open Koala6971.Order2 (hasse2)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4 RatZ Poly3Z toPoly3Z)
open Koala7014.Bezout4Cap (Cap4 Chamber4 Support4Cap Support4Cap3 deg4Cap Support4Cap_finite
  zero_mem_Support4Cap)
open Koala7014.ShiftedBasis (PopovBasis rowWt shiftedIndex mem_shiftedIndex shiftedGen
  shiftedGen_aeval_jet shiftedGen_span_eq_support4Cap_span one_mem_shiftedGen_span
  shiftedGen_sup_val_eq_support4Cap shifted_basis_dichotomy subVanishPoly)
open CurveRR7000 CurveRRConst7000 SurfaceAtlas7000 SurfaceBlowup7000 SurfaceCanonical7000
  SurfaceInter7000 CurveFiberDeg7000 TameJung7000 Castelnuovo7000 Bezoutian4Cap7014
open Bezoutian3Cap7000 (ringChar_L baseFieldEquivRatFunc baseFieldEquivRatFunc_algebraMap embed3)
open BranchContactCore7000 MobileSystem7000 CoreMode0Hodge7000 CoreMode1Hodge7014
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Soft.Twist (p σ)
open Koala7014.IsolatedJet22J (IsolatedCurve22J_7014 lamMode1 Kcost1)
open Quartz71.Curve (Model Family fieldHom_injective residue_eq_aeval_of_place_val_lt residue_aeval_ne_zero_of_ne_zero)
def Prepared (W : Window) (jet : K → Fin 4 → BaseField) (Ω : Finset K) (n : ℕ) : Prop :=
  ∃ Q : Finset Poly4, W.generates Q ∧
    ∀ γ ∈ Ω, ∃ g : L[X], ∀ P ∈ Q, ∃ q : L[X], q.natDegree ≤ n ∧
      MvPolynomial.aeval (jet γ) P = algebraMap L[X] BaseField (g*q)
theorem Window.exists_term {W : Window} {Q : Finset Poly4} (hQ : W.generates Q)
    {x : Fin 4 → BaseField} {n : ℕ} {g : L[X]} (hx : ∀ P ∈ Q, ∃ q : L[X],
      q.natDegree ≤ n ∧ MvPolynomial.aeval x P = algebraMap L[X] BaseField (g*q)) :
    ∃ P ∈ Q, ∃ r : L[X], r ≠ 0 ∧
      MvPolynomial.aeval x P = algebraMap L[X] BaseField r := by
  by_contra! hh
  have hzero : ∀ P ∈ Q, MvPolynomial.aeval x P = 0 := by
    intro P hP
    obtain ⟨q,_,he⟩ := hx P hP
    have hr : g*q = 0 := Classical.byContradiction fun hn => hh _ hP _ hn he
    rw [he,hr,map_zero]
  have hmem : (1 : Poly4) ∈ LinearMap.ker (MvPolynomial.aeval x).toLinearMap := by
    refine (Submodule.span_le.mpr ?_ : Submodule.span BaseField (Q : Set Poly4) ≤
      LinearMap.ker (MvPolynomial.aeval x).toLinearMap) (W.one_mem hQ)
    exact fun P hP => hzero _ hP
  change MvPolynomial.aeval x (1 : Poly4) = 0 at hmem
  rw [map_one] at hmem
  exact one_ne_zero hmem
variable (W : Window) {C : Ideal Poly4} {D : ℕ}
lemma mobile_price (M : Model) (jet : K → Fin 4 → BaseField)
    (h₃ : ∀ γ, jet γ 3 = algebraMap L[X] BaseField (Polynomial.C (algebraMap K L (M.label γ))))
    (L0 : Cap4) (hC : Witness C D) (hs : Spans C W.front)
    (heps : 1000*lamMode1 178363 (131071 + M.overhead.toNat) L0 < 129*p7000)
    (hG_pos : 0 < Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC))
      (diffDiv (RatFunc L) (FiberZ L (CurveK4 C hC))))
    (Γ_C : Finset K)
    (hprep : Prepared W jet Γ_C (lamMode1 178363 (131071 + M.overhead.toNat) L0))
    (hΓ_vanish : ∀ γ ∈ Γ_C, ∀ f ∈ C, MvPolynomial.aeval (jet γ) f = 0)
    (v_of : K → IsDedekindDomain.HeightOneSpectrum (O_fin (RatFunc L) (FiberX L (CurveK4 C hC))))
    (hv_under : ∀ γ ∈ Γ_C, (v_of γ).asIdeal.under (RatFunc L)[X] =
      Ideal.span ({Polynomial.X - Polynomial.C (RatFunc.C (algebraMap K L (M.label γ)))} :
        Set (RatFunc L)[X]))
    (hv_le : ∀ γ ∈ Γ_C, ∀ p : Poly4, (v_of γ).valuation (FiberX L (CurveK4 C hC)) (evalFX hC p) ≤ 1)
    (hv_lt : ∀ γ ∈ Γ_C, ∀ p : Poly4, (v_of γ).valuation (FiberX L (CurveK4 C hC))
      (evalFX hC p - algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))
        (baseFieldEquivRatFunc (MvPolynomial.aeval (jet γ) p))) < 1) :
    let k_deg : ℕ := 131071 + M.overhead.toNat
    let ε : ℚ := 1 - (1000 * (lamMode1 178363 k_deg L0 : ℚ)) / (129 * (p7000 : ℚ))
    (Γ_C.card : ℚ) ≤ max (89 / 10 : ℚ) (4 * (1 + ε) / ε ^ 2) *
      (Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (W.pole hC) : ℚ) := by
  dsimp only
  let k_deg : ℕ := 131071 + M.overhead.toNat
  let ε : ℚ := 1 - (1000 * (lamMode1 178363 k_deg L0 : ℚ)) / (129 * (p7000 : ℚ))
  have ha_pos_z : 1 ≤ Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (W.pole hC) :=
    W.weight_pos hC
  let a : ℕ := (Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (W.pole hC)).toNat
  have ha_cast : (a : ℤ) = Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (W.pole hC) :=
    Int.toNat_of_nonneg (by omega)
  have ha_pos : 1 ≤ a := by omega
  obtain ⟨Q,hdet,hfactor⟩ := hprep
  let S_fin := moving hC Q
  have hne_S : S_fin.Nonempty := moving_nonempty W hC hdet
  have h0_S : ∀ m ∈ S_fin, m ≠ 0 := fun _ hm => moving_ne_zero hC Q hm
  have hmiss_bound := missing_bound W M jet hs hC Γ_C v_of hv_under hv_le hv_lt
  obtain ⟨hb0_nn, hG_le⟩ := moving_Z_bound W hs hC hdet
  let S_fin_sw : Finset (SwapK L (CurveK4 C hC)) := S_fin
  let hneZ : (S_fin_sw.image (toFX L (SwapK L (CurveK4 C hC)))).Nonempty := hne_S.image _
  let Δ_Z := mobileDivCurve (RatFunc L) (FiberZ L (CurveK4 C hC))
    (S_fin_sw.image (toFX L (SwapK L (CurveK4 C hC)))) hneZ
  let b_0 : ℕ := (Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC)) Δ_Z).toNat
  have hb0_cast : (b_0 : ℤ) = Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC)) Δ_Z :=
    Int.toNat_of_nonneg hb0_nn
  let Γ_rat : Finset K := Γ_C.filter fun γ =>
    Place.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inl (v_of γ)) = 1
  let Γ_miss : Finset K := Γ_C.filter fun γ =>
    Place.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inl (v_of γ)) ≠ 1
  have hcard_split : Γ_rat.card + Γ_miss.card = Γ_C.card :=
    Finset.card_filter_add_card_filter_not _
  obtain ⟨S, _, hnef, hAA, hBB, hAB_eq, _, _, hRA_eq, hRB_eq, hnoX, hnoZ⟩ :=
    exists_minimal_tame_jung_resolution (C := L) (K := CurveK4 C hC) (CurveK4.tame_K0 C hC)
  have hAB_pos : 0 < inter S (SurfaceCanonical7000.poleDivX S) (SurfaceCanonical7000.poleDivZ S) := by
    rw [hAB_eq, CurveK4.finrank_K0_eq C hC]; have := hC.deg_pos; omega
  have hG_S_pos : 0 < inter S (differentDiv S) (SurfaceCanonical7000.poleDivZ S) := by
    rw [hRB_eq]; exact hG_pos
  have hDA_le : inter S (mobileDiv S S_fin hne_S) (SurfaceCanonical7000.poleDivX S) ≤ (a : ℤ) := by
    rw [mobileDiv_inter_poleDivX S hnoX S_fin hne_S,
      moving_pole W hC hdet, ha_cast]
  have hDB_eq : inter S (mobileDiv S S_fin hne_S) (SurfaceCanonical7000.poleDivZ S) = (b_0 : ℤ) := by
    rw [mobileDiv_inter_poleDivZ S hnoZ S_fin hne_S]; exact hb0_cast.symm
  have hG_S_le : inter S (differentDiv S) (SurfaceCanonical7000.poleDivZ S) ≤ 2 * (b_0 : ℤ) := by
    rw [hRB_eq, hb0_cast]; exact hG_le
  have hmiss_S : 2 * (Γ_miss.card : ℤ) +
      inter S (differentDiv S) (SurfaceCanonical7000.poleDivX S) ≤ 2 * (a : ℤ) := by
    rw [hRA_eq, ha_cast]; exact hmiss_bound
  let z_of : K → L := fun γ => algebraMap K L (M.label γ)
  have hz_inj : Set.InjOn z_of Γ_rat := fun γ₁ _ γ₂ _ h => by
    have hlbl : M.label γ₁ = M.label γ₂ := (algebraMap K L).injective h
    unfold Model.label at hlbl
    exact sub_left_inj.mp hlbl
  let C_pair : K → { D : S.toProjModel.PrimeDiv // IsHorizX S D } := fun γ =>
    (horizPrimeDivEquivPlace S hnoX).symm (Sum.inl (v_of γ))
  let C_i : K → S.toProjModel.PrimeDiv := fun γ => (C_pair γ).1
  have hG_lift : ∀ γ ∈ Γ_rat, IsRatLiftGraph S (z_of γ) (C_i γ) := fun γ hγ => by
    have hγC : γ ∈ Γ_C := (Finset.mem_filter.mp hγ).1
    have hdeg1 : Place.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inl (v_of γ)) = 1 :=
      (Finset.mem_filter.mp hγ).2
    constructor
    · rw [horizPrimeDivEquivPlace_ord S hnoX (C_pair γ), Equiv.apply_symm_apply]
      have hfx_eq :
          toFX L (CurveK4 C hC) (zk L (CurveK4 C hC) - algebraMap L (CurveK4 C hC) (z_of γ)) =
          evalFX hC (MvPolynomial.X (3 : Fin 4)) -
            algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (RatFunc.C (z_of γ)) := by
        rw [map_sub, evalFX_X3 hC]; rfl
      rw [hfx_eq]
      have hlt := hv_lt γ hγC (MvPolynomial.X (3 : Fin 4))
      have h3 : baseFieldEquivRatFunc
          (MvPolynomial.aeval (jet γ) (MvPolynomial.X (R := BaseField) (3 : Fin 4))) =
          RatFunc.C (z_of γ) := by
        rw [MvPolynomial.aeval_X,h₃ γ]
        change baseFieldEquivRatFunc
          (algebraMap (Polynomial L) BaseField (Polynomial.C (z_of γ))) = RatFunc.C (z_of γ)
        rw [baseFieldEquivRatFunc_algebraMap]; rfl
      rw [h3] at hlt
      have hne : evalFX hC (MvPolynomial.X (3 : Fin 4)) -
          algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (RatFunc.C (z_of γ)) ≠ 0 := by
        rw [evalFX_X3 hC]
        have hrew :
            algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC))
              (RatFunc.X : RatFunc (RatFunc L)) -
            algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (RatFunc.C (z_of γ)) =
            algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC))
              (RatFunc.X - RatFunc.C (RatFunc.C (z_of γ))) := by
          rw [map_sub]; congr 1
        rw [hrew]
        refine (map_ne_zero_iff _
          (fieldHom_injective (algebraMap (RatFunc (RatFunc L))
            (FiberX L (CurveK4 C hC))))).mpr ?_
        rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub]
        exact (map_ne_zero_iff _
          (IsFractionRing.injective (RatFunc L)[X] (RatFunc (RatFunc L)))).mpr
          (Polynomial.X_sub_C_ne_zero (RatFunc.C (z_of γ)))
      change Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inl (v_of γ)) _ < 1 at hlt
      rw [Place.val_eq_exp_neg_ord (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inl (v_of γ)) hne,
        ← WithZero.exp_zero, WithZero.exp_lt_exp] at hlt
      omega
    · rw [inter_poleDivX_single_horiz_eq_place_deg S hnoX (C_i γ) (C_pair γ).2,
        Equiv.apply_symm_apply, hdeg1]; rfl
  have hpoly_lift : ∀ γ ∈ Γ_rat, ∃ g : L[X],
      (∃ m₀ ∈ S_fin, ∃ hm₀ : m₀ ∈ (C_i γ).1, IsLocalRing.residue (C_i γ).1 ⟨m₀, hm₀⟩ ≠ 0) ∧
      (∀ m ∈ S_fin, ∃ (q : L[X]) (hmC : m ∈ (C_i γ).1) (hXC : Xk L (CurveK4 C hC) ∈ (C_i γ).1),
        q.natDegree ≤ lamMode1 178363 k_deg L0 ∧
        IsLocalRing.residue (C_i γ).1 ⟨m, hmC⟩ =
          Polynomial.aeval (IsLocalRing.residue (C_i γ).1 ⟨Xk L (CurveK4 C hC), hXC⟩)
            (g * q)) := by
    intro γ hγ
    have hγC : γ ∈ Γ_C := (Finset.mem_filter.mp hγ).1
    obtain ⟨g,hfact⟩ := hfactor γ hγC
    refine ⟨g, ?_, ?_⟩
    · obtain ⟨P_idx,hidx,p,hp_ne,hev_eq⟩ := Window.exists_term hdet hfact
      let m₀ : CurveK4 C hC := CurveK4.fromPoly4 C hC P_idx
      have hm₀_ne : m₀ ≠ 0 := by
        intro h0
        have hmemC : P_idx ∈ C := by
          rw [← CurveK4.ker_fromPoly4 C hC, RingHom.mem_ker]; exact h0
        have hev0 : MvPolynomial.aeval (jet γ) P_idx = 0 := hΓ_vanish γ hγC P_idx hmemC
        rw [hev_eq] at hev0
        exact hp_ne ((map_eq_zero_iff _ (IsFractionRing.injective L[X] BaseField)).mp hev0)
      have hm₀_S : m₀ ∈ S_fin :=
        Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hidx, hm₀_ne⟩
      have hx_le : Place.val (RatFunc L) (FiberX L (CurveK4 C hC))
          (horizPrimeDivEquivPlace S hnoX (C_pair γ)) (toFX L (CurveK4 C hC) m₀) ≤ 1 := by
        rw [Equiv.apply_symm_apply]; exact hv_le γ hγC P_idx
      have hx_lt : Place.val (RatFunc L) (FiberX L (CurveK4 C hC))
          (horizPrimeDivEquivPlace S hnoX (C_pair γ))
          (toFX L (CurveK4 C hC) m₀ -
            algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (algebraMap L[X] (RatFunc L) p)) < 1 := by
        rw [Equiv.apply_symm_apply]
        have h := hv_lt γ hγC P_idx
        rw [hev_eq, baseFieldEquivRatFunc_algebraMap] at h
        exact h
      obtain ⟨hm₀C, hXC, hres⟩ := residue_eq_aeval_of_place_val_lt S hnoX (C_pair γ) m₀ p hx_le hx_lt
      refine ⟨m₀, hm₀_S, hm₀C, ?_⟩
      rw [hres]
      exact residue_aeval_ne_zero_of_ne_zero S (C_pair γ) p hp_ne hXC
    · intro m hm
      obtain ⟨P_idx, hP_poly, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hm).1
      obtain ⟨q,hq_deg,hev_eq⟩ := hfact _ hP_poly
      have hx_le : Place.val (RatFunc L) (FiberX L (CurveK4 C hC))
          (horizPrimeDivEquivPlace S hnoX (C_pair γ))
          (toFX L (CurveK4 C hC) (CurveK4.fromPoly4 C hC P_idx)) ≤ 1 := by
        rw [Equiv.apply_symm_apply]
        exact hv_le γ hγC P_idx
      have hx_lt : Place.val (RatFunc L) (FiberX L (CurveK4 C hC))
          (horizPrimeDivEquivPlace S hnoX (C_pair γ))
          (toFX L (CurveK4 C hC) (CurveK4.fromPoly4 C hC P_idx) -
            algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))
              (algebraMap L[X] (RatFunc L) (g * q))) < 1 := by
        rw [Equiv.apply_symm_apply]
        have h := hv_lt γ hγC P_idx
        rw [hev_eq, baseFieldEquivRatFunc_algebraMap] at h
        exact h
      obtain ⟨hmC, hXC, hres⟩ :=
        residue_eq_aeval_of_place_val_lt S hnoX (C_pair γ) _ (g * q) hx_le hx_lt
      exact ⟨q, hmC, hXC, hq_deg, hres⟩
  have hp_pos : 0 < ringChar L := by rw [ringChar_L]; decide
  have heps_char : 1000 * lamMode1 178363 k_deg L0 < 129 * ringChar L := by
    rw [ringChar_L]; exact heps
  have hcore := core_mode1_surface_bound hnoX hnoZ (CurveK4.tame_K0 C hC) hnef hAA hBB hAB_pos
    hG_S_pos hp_pos S_fin hne_S h0_S a b_0 hDA_le hDB_eq hG_S_le (lamMode1 178363 k_deg L0)
    heps_char Γ_rat z_of C_i hz_inj hG_lift hpoly_lift Γ_miss.card hmiss_S
  rw [hcard_split, ringChar_L] at hcore
  rw [← ha_cast]
  dsimp only [k_deg, ε] at hcore ⊢
  simpa using hcore
end
end Quartz71.Census
end
end UnitSky012

section UnitSky013
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzPrice -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
namespace Quartz71.Census
noncomputable section
open scoped BigOperators Classical Polynomial
open K1_14 (L liftPoly)
open Koala6971.Order2 (hasse2)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4 RatZ Poly3Z toPoly3Z)
open Koala7014.Bezout4Cap (Cap4 Chamber4 Support4Cap Support4Cap3 deg4Cap Support4Cap_finite
  zero_mem_Support4Cap)
open Koala7014.ShiftedBasis (PopovBasis rowWt shiftedIndex mem_shiftedIndex shiftedGen
  shiftedGen_aeval_jet shiftedGen_span_eq_support4Cap_span one_mem_shiftedGen_span
  shiftedGen_sup_val_eq_support4Cap shifted_basis_dichotomy subVanishPoly)
open CurveRR7000 CurveRRConst7000 SurfaceAtlas7000 SurfaceBlowup7000 SurfaceCanonical7000
  SurfaceInter7000 CurveFiberDeg7000 TameJung7000 Castelnuovo7000 Bezoutian4Cap7014
open Bezoutian3Cap7000 (ringChar_L baseFieldEquivRatFunc baseFieldEquivRatFunc_algebraMap embed3)
open BranchContactCore7000 MobileSystem7000 CoreMode0Hodge7000 CoreMode1Hodge7014
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Soft.Twist (p σ)
open Koala7014.IsolatedJet22J (IsolatedCurve22J_7014 lamMode1 Kcost1)
open Quartz71.Curve (Model Family exists_finPlace_of_jetPoint)
open Koala7014.IsolatedJet22J (scaled_max_le_Kcost1)
variable (W : Window) {C : Ideal Poly4} {D : ℕ}
theorem window_price (M : Model) {Γ : Finset K}
    (F : Family M Γ) (hoh_lo : 0 ≤ M.overhead) (hoh_hi : M.overhead ≤ 5433)
    (jet : K → Fin 4 → BaseField) (h₀ : ∀ γ, jet γ 0 =
      algebraMap L[X] BaseField (liftPoly (F.scalar γ)))
    (h₃ : ∀ γ, jet γ 3 = algebraMap L[X] BaseField (Polynomial.C (algebraMap K L (M.label γ))))
    (L0 : Cap4) (hC : Witness C D) (hs : Spans C W.front)
    (heps : 1000*lamMode1 178363 (131071 + M.overhead.toNat) L0 < 129*p7000)
    (Γ_C : Finset K) (hΓ_sub : Γ_C ⊆ Γ)
    (hΓ_vanish : ∀ γ ∈ Γ_C, ∀ f ∈ C, MvPolynomial.aeval (jet γ) f = 0)
    (hprep : Γ_C.card ≤ 1 ∨ Prepared W jet Γ_C (lamMode1 178363 (131071 + M.overhead.toNat) L0)) :
    ((10000 * Γ_C.card : ℕ) : ℚ) ≤
      (Kcost1 178363 (131071 + M.overhead.toNat) L0 : ℚ) * (W.weight hC : ℚ) := by
  by_cases hsmall : Γ_C.card ≤ 1
  · have hwe : (1 : ℚ) ≤ (W.weight hC : ℚ) := by
      unfold Window.weight
      exact_mod_cast W.weight_pos hC
    have hK := scaled_max_le_Kcost1 178363 (131071 + M.overhead.toNat) L0 heps
    have hk' : (10000 : ℚ) ≤ (Kcost1 178363 (131071 + M.overhead.toNat) L0 : ℚ) :=
      le_trans (le_trans (by norm_num : (10000 : ℚ) ≤ 10000 * (89/10))
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))) hK
    push_cast
    exact mul_le_mul hk' (le_trans (by exact_mod_cast hsmall : (Γ_C.card : ℚ) ≤ 1) hwe)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  replace hprep := hprep.resolve_left hsmall
  have hΓ_empty : Γ_C ≠ ∅ := by
    intro hh
    simp [hh] at hsmall
  obtain ⟨γ_def, hγ_def⟩ := Finset.nonempty_iff_ne_empty.mpr hΓ_empty
  have hex_place : ∀ γ ∈ Γ_C,
      ∃ v : IsDedekindDomain.HeightOneSpectrum (O_fin (RatFunc L) (FiberX L (CurveK4 C hC))),
        v.asIdeal.under (RatFunc L)[X] =
          Ideal.span ({Polynomial.X - Polynomial.C (RatFunc.C (algebraMap K L (M.label γ)))} :
            Set (RatFunc L)[X]) ∧
        (∀ p : Poly4, v.valuation (FiberX L (CurveK4 C hC)) (evalFX hC p) ≤ 1) ∧
        (∀ p : Poly4, v.valuation (FiberX L (CurveK4 C hC))
          (evalFX hC p - algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))
            (baseFieldEquivRatFunc (MvPolynomial.aeval (jet γ) p))) < 1) :=
    fun γ hγ => exists_finPlace_of_jetPoint hC (jet γ) (hΓ_vanish γ hγ)
      (algebraMap K L (M.label γ)) (h₃ γ)
  let v_of : K → IsDedekindDomain.HeightOneSpectrum (O_fin (RatFunc L) (FiberX L (CurveK4 C hC))) :=
    fun γ => if hγ : γ ∈ Γ_C then (hex_place γ hγ).choose else (hex_place γ_def hγ_def).choose
  have hv_under : ∀ γ ∈ Γ_C, (v_of γ).asIdeal.under (RatFunc L)[X] =
      Ideal.span ({Polynomial.X - Polynomial.C (RatFunc.C (algebraMap K L (M.label γ)))} :
        Set (RatFunc L)[X]) :=
    fun γ hγ => by dsimp only [v_of]; rw [dite_eq_left hγ]; exact (hex_place γ hγ).choose_spec.1
  have hv_le : ∀ γ ∈ Γ_C, ∀ p : Poly4,
      (v_of γ).valuation (FiberX L (CurveK4 C hC)) (evalFX hC p) ≤ 1 :=
    fun γ hγ => by dsimp only [v_of]; rw [dite_eq_left hγ]; exact (hex_place γ hγ).choose_spec.2.1
  have hv_lt : ∀ γ ∈ Γ_C, ∀ p : Poly4, (v_of γ).valuation (FiberX L (CurveK4 C hC))
      (evalFX hC p - algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))
        (baseFieldEquivRatFunc (MvPolynomial.aeval (jet γ) p))) < 1 :=
    fun γ hγ => by dsimp only [v_of]; rw [dite_eq_left hγ]; exact (hex_place γ hγ).choose_spec.2.2
  let k_deg : ℕ := 131071 + M.overhead.toNat
  let ε : ℚ := 1 - (1000 * (lamMode1 178363 k_deg L0 : ℚ)) / (129 * (p7000 : ℚ))
  have hdeg_nn : (0 : ℚ) ≤
      (Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (W.pole hC) : ℚ) := by
    have := W.weight_pos hC
    exact_mod_cast (show (0 : ℤ) ≤ _ by omega)
  have hG_nn : 0 ≤ Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC))
      (diffDiv (RatFunc L) (FiberZ L (CurveK4 C hC))) := by
    unfold Divisor.deg; rw [Finsupp.sum]
    exact Finset.sum_nonneg fun P _ =>
      mul_nonneg (diffDiv_nonneg (RatFunc L) (FiberZ L (CurveK4 C hC)) P) (Nat.cast_nonneg _)
  have hmain_bound : (Γ_C.card : ℚ) ≤ max (89 / 10 : ℚ) (4 * (1 + ε) / ε ^ 2) *
      (Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (W.pole hC) : ℚ) := by
    by_cases hG0 : Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC))
        (diffDiv (RatFunc L) (FiberZ L (CurveK4 C hC))) = 0
    · have hv_z : ∀ γ ∈ Γ_C, Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inl (v_of γ))
          (evalFX hC (MvPolynomial.X (3 : Fin 4)) -
            algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))
              (RatFunc.C (algebraMap K L (M.label γ)))) < 1 := fun γ hγ => by
        have h := hv_lt γ hγ (MvPolynomial.X (3 : Fin 4))
        have h3 : baseFieldEquivRatFunc
            (MvPolynomial.aeval (jet γ) (MvPolynomial.X (R := BaseField) (3 : Fin 4))) =
            RatFunc.C (algebraMap K L (M.label γ)) := by
          rw [MvPolynomial.aeval_X,h₃ γ]
          change baseFieldEquivRatFunc
            (algebraMap (Polynomial L) BaseField (Polynomial.C (algebraMap K L (M.label γ)))) =
            RatFunc.C (algebraMap K L (M.label γ))
          rw [baseFieldEquivRatFunc_algebraMap]; rfl
        rw [h3] at h; exact h
      have hv_Y : ∀ γ ∈ Γ_C, Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inl (v_of γ))
          (evalFX hC (MvPolynomial.X (0 : Fin 4)) -
            algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))
              (algebraMap L[X] (RatFunc L) (liftPoly (F.scalar γ)))) < 1 := fun γ hγ => by
        have h := hv_lt γ hγ (MvPolynomial.X (0 : Fin 4))
        have h0 : baseFieldEquivRatFunc
            (MvPolynomial.aeval (jet γ) (MvPolynomial.X (R := BaseField) (0 : Fin 4))) =
            algebraMap L[X] (RatFunc L) (liftPoly (F.scalar γ)) := by
          rw [MvPolynomial.aeval_X,h₀ γ]
          change baseFieldEquivRatFunc
            (algebraMap (Polynomial L) BaseField (liftPoly (F.scalar γ))) = _
          exact baseFieldEquivRatFunc_algebraMap _
        rw [h0] at h; exact h
      have h89 := still W M F hoh_lo hoh_hi hC hG0
        Γ_C hΓ_sub (fun γ => Sum.inl (v_of γ)) hv_z hv_Y
      exact le_trans h89 (mul_le_mul_of_nonneg_right (le_max_left _ _) hdeg_nn)
    · exact mobile_price W M jet h₃ L0 hC hs heps
        (lt_of_le_of_ne hG_nn (Ne.symm hG0)) Γ_C hprep hΓ_vanish v_of hv_under hv_le hv_lt
  unfold Window.weight
  have hK := scaled_max_le_Kcost1 178363 k_deg L0 heps
  calc ((10000 * Γ_C.card : ℕ) : ℚ)
      = (10000 : ℚ) * (Γ_C.card : ℚ) := by push_cast; ring
    _ ≤ (10000 : ℚ) * (max (89 / 10 : ℚ) (4 * (1 + ε) / ε ^ 2) *
          (Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (W.pole hC) : ℚ)) :=
        mul_le_mul_of_nonneg_left hmain_bound (by norm_num)
    _ = ((10000 : ℚ) * max (89 / 10 : ℚ) (4 * (1 + ε) / ε ^ 2)) *
          (Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (W.pole hC) : ℚ) :=
        (mul_assoc _ _ _).symm
    _ ≤ (Kcost1 178363 k_deg L0 : ℚ) *
          (Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (W.pole hC) : ℚ) :=
        mul_le_mul_of_nonneg_right hK hdeg_nn
end
end Quartz71.Census
end

/- QuartzJet -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
namespace Quartz71.Census
noncomputable section
open scoped BigOperators Classical Polynomial
open K1_14 (L liftPoly)
open Koala6971.Order2 (hasse2)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4 RatZ Poly3Z toPoly3Z)
open Koala7014.Bezout4Cap (Cap4 Chamber4 Support4Cap Support4Cap3 deg4Cap Support4Cap_finite
  zero_mem_Support4Cap)
open Koala7014.ShiftedBasis (PopovBasis rowWt shiftedIndex mem_shiftedIndex shiftedGen
  shiftedGen_aeval_jet shiftedGen_span_eq_support4Cap_span one_mem_shiftedGen_span
  shiftedGen_sup_val_eq_support4Cap shifted_basis_dichotomy subVanishPoly)
open CurveRR7000 CurveRRConst7000 SurfaceAtlas7000 SurfaceBlowup7000 SurfaceCanonical7000
  SurfaceInter7000 CurveFiberDeg7000 TameJung7000 Castelnuovo7000 Bezoutian4Cap7014
open Bezoutian3Cap7000 (ringChar_L baseFieldEquivRatFunc baseFieldEquivRatFunc_algebraMap embed3)
open BranchContactCore7000 MobileSystem7000 CoreMode0Hodge7000 CoreMode1Hodge7014
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Soft.Twist (p σ)
open Koala7014.IsolatedJet22J (IsolatedCurve22J_7014 lamMode1 Kcost1)
open scoped Pointwise
open Koala7014.Bezout4Cap (support4Cap_deg4Cap_sets)
namespace Window
variable {C : Ideal Poly4} {D : ℕ}
def jet (L0 : Cap4) (hp : 1 ≤ L0.1) : Window where
  support := Support4Cap L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0
  finite := Support4Cap_finite _ _ _ _ _
  zero := zero_mem_Support4Cap _ _ _ _ _
  value := by simp [Support4Cap,hp]
theorem jet_front {L0 : Cap4} (hp : 1 ≤ L0.1) : (jet L0 hp).front = Slice L0 := by
  ext m
  simp [front, jet, Slice, Support4Cap, Support4Cap3, embed3]
theorem jet_generates {L0 : Cap4} (hp : 1 ≤ L0.1) (hch : Chamber4 L0)
    {Q : Finset Poly4} (hdet : Quartz71.Curve.ShortFrame L0 Q) :
    (jet L0 hp).generates Q := by
  unfold generates terms
  rw [hdet,Finset.coe_image,Set.Finite.coe_toFinset]
  have he : Koala7014.ShiftedBasis.Support4Cap L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0 =
      (jet L0 hp).support := by
    ext m
    simp [Koala7014.ShiftedBasis.Support4Cap, jet, Support4Cap]
    tauto
  rw [he]
variable (hC : Witness C D) {L0 : Cap4} (hch : Chamber4 L0)
lemma jet_sub_poles (hch : Chamber4 L0) :
    poleDivOfSet hC
      (Support4Cap (2 * L0.1 + 1) (2 * L0.2.1 + 1) (2 * L0.2.2.1 + 1) (2 * L0.2.2.2 + 2) 1) -
    poleDivOfSet hC
      (Support4Cap (L0.1 + 1) (L0.2.1 + 1) (L0.2.2.1 + 1) (L0.2.2.2 + 2) 1) =
      poleDivOfSet hC (Support4Cap L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0) := by
  let S₀ := Support4Cap L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0
  let S₁ := Support4Cap 1 1 1 2 1
  have h0₀ : (0 : Fin 4 →₀ ℕ) ∈ S₀ := zero_mem_Support4Cap _ _ _ _ _
  have h0₁ : (0 : Fin 4 →₀ ℕ) ∈ S₁ := zero_mem_Support4Cap _ _ _ _ _
  obtain ⟨hset2, hset1⟩ := support4Cap_deg4Cap_sets hch
  have h2S₀ : (2 : ℕ) • S₀ = S₀ + S₀ := by
    rw [succ_nsmul, one_nsmul]
  have h0_add : (0 : Fin 4 →₀ ℕ) ∈ S₀ + S₀ := by
    simpa using Set.add_mem_add h0₀ h0₀
  let : Finite (S₀ + S₀) := (S₀.toFinite.add S₀.toFinite).to_subtype
  let : Finite (S₀ + S₀ + S₁) := ((S₀ + S₀).toFinite.add S₁.toFinite).to_subtype
  let : Finite (S₀ + S₁) := (S₀.toFinite.add S₁.toFinite).to_subtype
  have hdiv2 : poleDivOfSet hC
      (Support4Cap (2 * L0.1 + 1) (2 * L0.2.1 + 1) (2 * L0.2.2.1 + 1) (2 * L0.2.2.2 + 2) 1) =
      poleDivOfSet hC S₀ + poleDivOfSet hC S₀ + poleDivOfSet hC S₁ := by
    rw [poleDivOfSet_congr hC (h2S₀ ▸ hset2).symm,
      poleDivOfSet_add hC h0_add h0₁, poleDivOfSet_add hC h0₀ h0₀]
  have hdiv1 : poleDivOfSet hC
      (Support4Cap (L0.1 + 1) (L0.2.1 + 1) (L0.2.2.1 + 1) (L0.2.2.2 + 2) 1) =
      poleDivOfSet hC S₀ + poleDivOfSet hC S₁ := by
    rw [poleDivOfSet_congr hC hset1.symm, poleDivOfSet_add hC h0₀ h0₁]
  rw [hdiv2, hdiv1]
  abel
theorem jet_weight (hch : Chamber4 L0) (hp : 1 ≤ L0.1) :
    deg4Cap C L0 = ((jet L0 hp).weight hC : ℚ) := by
  unfold weight pole
  unfold deg4Cap
  rw [affineHilbertPolynomial_coeff_one_support4Cap hC (by omega) (by omega) (by omega) (by omega),
      affineHilbertPolynomial_coeff_one_support4Cap hC (by omega) (by omega) (by omega) (by omega),
      ← Int.cast_sub, ← Divisor.deg_sub, jet_sub_poles hC hch]
  rfl
end Window
end
end Quartz71.Census
end

/- QuartzPrepare -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
namespace Quartz71.Census
noncomputable section
open scoped BigOperators Classical Polynomial
open K1_14 (L liftPoly)
open Koala6971.Order2 (hasse2)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4 RatZ Poly3Z toPoly3Z)
open Koala7014.Bezout4Cap (Cap4 Chamber4 Support4Cap Support4Cap3 deg4Cap Support4Cap_finite
  zero_mem_Support4Cap)
open Koala7014.ShiftedBasis (PopovBasis rowWt shiftedIndex mem_shiftedIndex shiftedGen
  shiftedGen_aeval_jet shiftedGen_span_eq_support4Cap_span one_mem_shiftedGen_span
  shiftedGen_sup_val_eq_support4Cap shifted_basis_dichotomy subVanishPoly)
open CurveRR7000 CurveRRConst7000 SurfaceAtlas7000 SurfaceBlowup7000 SurfaceCanonical7000
  SurfaceInter7000 CurveFiberDeg7000 TameJung7000 Castelnuovo7000 Bezoutian4Cap7014
open Bezoutian3Cap7000 (ringChar_L baseFieldEquivRatFunc baseFieldEquivRatFunc_algebraMap embed3)
open BranchContactCore7000 MobileSystem7000 CoreMode0Hodge7000 CoreMode1Hodge7014
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Soft.Twist (p σ)
open Koala7014.IsolatedJet22J (IsolatedCurve22J_7014 lamMode1 Kcost1)
open Quartz71.Curve (Keep Model Family Admissible selectedJet eval_shift_selected)
theorem prepared_jet (keep : Keep) (M : Model) {Γ : Finset K}
    (F : Family M Γ) (hoh_lo : 0 ≤ M.overhead) (hoh_hi : M.overhead ≤ 5433)
    (L0 : Cap4) (hch : Chamber4 L0) (hp : 1 ≤ L0.1)
    (hkeep : Admissible keep L0) (Γ_C : Finset K) (hΓ_sub : Γ_C ⊆ Γ) :
    Γ_C.card ≤ 1 ∨ Prepared (Window.jet L0 hp) (selectedJet keep M F) Γ_C
      (lamMode1 178363 (131071 + M.overhead.toNat) L0) := by
  let k_deg : ℕ := 131071 + M.overhead.toNat
  let nodeL : Fin (2 ^ 18) → L := fun i => algebraMap K L (P1.node i)
  have hnode_inj : Function.Injective nodeL :=
    (algebraMap K L).injective.comp P1.node.injective
  let wordL : Fin (2 ^ 18) → L := fun i => algebraMap K L (M.word i)
  have hsL_deg : ∀ γ ∈ Γ_C, (liftPoly (F.scalar γ)).natDegree ≤ k_deg := fun γ hγ => by
    dsimp only [liftPoly, k_deg]
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap K L).injective]
    rcases (F.mark γ (hΓ_sub hγ)).scalar_degree with h0 | hle
    · rw [h0, Polynomial.natDegree_zero]; omega
    · change ((F.scalar γ).natDegree : ℤ) ≤ (131072 : ℤ) - 1 + M.overhead at hle
      omega
  have hsL_match : ∀ (γ : K) (hγ : γ ∈ Γ_C),
      let S_γ : Finset (Fin (2 ^ 18)) := (F.mark γ (hΓ_sub hγ)).bad.support
      178363 ≤ S_γ.card ∧ ∀ i ∈ S_γ, (liftPoly (F.scalar γ)).eval (nodeL i) = wordL i := by
    intro γ hγ
    refine ⟨(F.mark γ (hΓ_sub hγ)).bad.agreement, fun i hi => ?_⟩
    dsimp only [liftPoly, nodeL, wordL]
    rw [Polynomial.eval_map_apply, (F.mark γ (hΓ_sub hγ)).scalar_hits i hi]
  obtain ⟨Q,hdet,hB_factor⟩ := Quartz71.Curve.short_frame (h:=M.overhead.toNat)
    hnode_inj hch.2.1 hkeep M F hΓ_sub hsL_deg hsL_match
  exact Or.inr ⟨Q,Window.jet_generates hp hch hdet,hB_factor⟩
end
end Quartz71.Census
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4)
open Koala7014.IsolatedJet22J (lamMode1 Kcost1)
open Koala7014.Bezout4Cap (Cap4 Chamber4 deg4Cap)
open Curve Census
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
theorem Input.spanning (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    (keep : Keep) {L0 : Cap4} {C : Ideal Poly4} (hk : Admissible keep L0)
    (hch : Chamber4 L0) (hp : 1 ≤ L0.1)
    (heps : 1000 * lamMode1 178363 (131071 + (B.natDegree - a)) L0 < 129 * p7000)
    (hcore : Core C) (hspan : Spans C (Slice L0))
    (hv : ∀ z ∈ Γ, ∀ f ∈ C, MvPolynomial.eval (point4 keep g z) f = 0) :
    ((10000 * Γ.card : ℕ) : ℚ) ≤
      (Kcost1 178363 (131071 + (B.natDegree-a)) L0 : ℚ) * deg4Cap C L0 := by
  obtain ⟨D,hC⟩ := hcore.witness
  have hm : (model r (B.natDegree-a)).overhead.toNat = B.natDegree-a := by simp [model]
  have hs : 0 ≤ (model r (B.natDegree-a)).overhead := by simp [model]
  have ht : (model r (B.natDegree-a)).overhead ≤ 5433 := by
    have := h.upper
    simp only [model]
    omega
  rw [Window.jet_weight hC hch hp,←hm]
  refine window_price (Window.jet L0 hp) _ (fromInput h) hs ht
    (selectedJet keep _ (fromInput h)) (fun _ => rfl) (fun _ => rfl) L0 hC
    (by rwa [Window.jet_front]) (by rwa [hm]) Γ hΓ ?_
    (prepared_jet keep _ (fromInput h) hs ht L0 hch hp hk Γ hΓ)
  intro z hz f hf
  rw [fromInput_jet]
  exact hv z hz f hf
end Quartz71
end
end

/- QuartzSegment -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
namespace Quartz71.Census
noncomputable section
open scoped BigOperators Classical Polynomial
open K1_14 (L liftPoly)
open Koala6971.Order2 (hasse2)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4 RatZ Poly3Z toPoly3Z)
open Koala7014.Bezout4Cap (Cap4 Chamber4 Support4Cap Support4Cap3 deg4Cap Support4Cap_finite
  zero_mem_Support4Cap)
open Koala7014.ShiftedBasis (PopovBasis rowWt shiftedIndex mem_shiftedIndex shiftedGen
  shiftedGen_aeval_jet shiftedGen_span_eq_support4Cap_span one_mem_shiftedGen_span
  shiftedGen_sup_val_eq_support4Cap shifted_basis_dichotomy subVanishPoly)
open CurveRR7000 CurveRRConst7000 SurfaceAtlas7000 SurfaceBlowup7000 SurfaceCanonical7000
  SurfaceInter7000 CurveFiberDeg7000 TameJung7000 Castelnuovo7000 Bezoutian4Cap7014
open Bezoutian3Cap7000 (ringChar_L baseFieldEquivRatFunc baseFieldEquivRatFunc_algebraMap embed3)
open BranchContactCore7000 MobileSystem7000 CoreMode0Hodge7000 CoreMode1Hodge7014
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Soft.Twist (p σ)
open Koala7014.IsolatedJet22J (IsolatedCurve22J_7014 lamMode1 Kcost1)
open scoped Pointwise
namespace Window
def segment (i : Fin 4) (n : ℕ) : Set (Fin 4 →₀ ℕ) := Finsupp.single i '' Set.Iic n
instance (i : Fin 4) (n : ℕ) : Finite (segment i n) :=
  ((Set.finite_Iic n).image (Finsupp.single i)).to_subtype
lemma segment_zero (i : Fin 4) (n : ℕ) : 0 ∈ segment i n := by
  exact ⟨0, Nat.zero_le _, Finsupp.single_zero _⟩
theorem segment_add (i : Fin 4) (a b : ℕ) : segment i (a+b) = segment i a + segment i b := by
  ext m
  constructor
  · rintro ⟨j,hj,rfl⟩
    change j ≤ a + b at hj
    refine ⟨_,⟨min j a, Set.mem_Iic.mpr (min_le_right _ _),rfl⟩,
      _,⟨j - min j a, Set.mem_Iic.mpr (by omega),rfl⟩,?_⟩
    dsimp only
    rw [← Finsupp.single_add, Nat.add_sub_of_le (min_le_left _ _)]
  · rintro ⟨_,⟨j,hj,rfl⟩,_,⟨k,hk,rfl⟩,rfl⟩
    exact ⟨j+k,Nat.add_le_add hj hk,Finsupp.single_add _ _ _⟩
lemma segment_one (i : Fin 4) : segment i 1 = {0,Finsupp.single i 1} := by
  ext m
  constructor
  · rintro ⟨n,hn,rfl⟩
    change n ≤ 1 at hn
    interval_cases n <;> simp
  · rintro (rfl|rfl)
    · exact segment_zero _ _
    · exact ⟨1,Set.mem_Iic.mpr le_rfl,rfl⟩
def rectangle (d a : ℕ) (hd : 1 ≤ d) : Window where
  support := segment 0 d + segment 1 a
  finite := (segment 0 d).toFinite.add (segment 1 a).toFinite
  zero := by simpa using Set.add_mem_add (segment_zero 0 d) (segment_zero 1 a)
  value := by
    have h : Finsupp.single (0 : Fin 4) 1 ∈ segment 0 d := ⟨1,hd,rfl⟩
    simpa using Set.add_mem_add h (segment_zero 1 a)
theorem rectangle_front {d : ℕ} (a : ℕ) (hd : 1 ≤ d) :
    (rectangle d a hd).front = Rectangle d a := by
  ext m
  constructor
  · rintro ⟨_,⟨j,hj,rfl⟩,_,⟨k,hk,rfl⟩,he⟩
    have h₀ := DFunLike.congr_fun he 0
    have h₁ := DFunLike.congr_fun he 1
    have h₂ := DFunLike.congr_fun he 2
    simp [embed3] at h₀ h₁ h₂
    exact ⟨h₀ ▸ hj, h₁ ▸ hk, h₂.symm⟩
  · rintro ⟨hj,hk,hl⟩
    refine ⟨_,⟨m 0,hj,rfl⟩,_,⟨m 1,hk,rfl⟩,?_⟩
    simp [embed3,hl]
variable {C : Ideal Poly4} {D : ℕ} (hC : Witness C D)
lemma segment_cost (i : Fin 4) (n : ℕ) {h : ℕ} (hb : PoleBound C i h) :
    Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC))
      (poleDivOfSet hC (segment i n)) ≤ ↑(n*h) := by
  induction n with
  | zero =>
    let : Finite (segment i 0 + segment i 0) :=
      ((segment i 0).toFinite.add (segment i 0).toFinite).to_subtype
    have he := poleDivOfSet_congr hC (segment_add i 0 0)
    rw [poleDivOfSet_add hC (segment_zero _ _) (segment_zero _ _)] at he
    have hd := congrArg (Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC))) he
    rw [Divisor.deg_add] at hd
    simp only [Nat.zero_add,Nat.zero_mul,Nat.cast_zero] at *
    omega
  | succ n ih =>
    let : Finite (segment i n + segment i 1) :=
      ((segment i n).toFinite.add (segment i 1).toFinite).to_subtype
    rw [poleDivOfSet_congr hC (segment_add i n 1),
      poleDivOfSet_add hC (segment_zero _ _) (segment_zero _ _),
      poleDivOfSet_congr hC (segment_one i), Divisor.deg_add, Nat.succ_mul n h, Nat.cast_add]
    exact add_le_add ih (hb D hC)
theorem rectangle_cost {d H T : ℕ} (a : ℕ) (hd : 1 ≤ d)
    (hu : PoleBound C 0 H) (ht : PoleBound C 1 T) :
    (rectangle d a hd).weight hC ≤ ↑(d*H+a*T) := by
  let : Finite (segment 0 d + segment 1 a) :=
    ((segment 0 d).toFinite.add (segment 1 a).toFinite).to_subtype
  unfold weight pole
  change Divisor.deg _ _ (poleDivOfSet hC (segment 0 d + segment 1 a)) ≤ _
  rw [poleDivOfSet_add hC (segment_zero _ _) (segment_zero _ _), Divisor.deg_add, Nat.cast_add]
  exact add_le_add (segment_cost hC _ _ hu) (segment_cost hC _ _ ht)
end Window
end
end Quartz71.Census
end

/- QuartzExpand -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
namespace Quartz71.Census
noncomputable section
open scoped BigOperators Classical Polynomial
open K1_14 (L liftPoly)
open Koala6971.Order2 (hasse2)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4 RatZ Poly3Z toPoly3Z)
open Koala7014.Bezout4Cap (Cap4 Chamber4 Support4Cap Support4Cap3 deg4Cap Support4Cap_finite
  zero_mem_Support4Cap)
open Koala7014.ShiftedBasis (PopovBasis rowWt shiftedIndex mem_shiftedIndex shiftedGen
  shiftedGen_aeval_jet shiftedGen_span_eq_support4Cap_span one_mem_shiftedGen_span
  shiftedGen_sup_val_eq_support4Cap shifted_basis_dichotomy subVanishPoly)
open CurveRR7000 CurveRRConst7000 SurfaceAtlas7000 SurfaceBlowup7000 SurfaceCanonical7000
  SurfaceInter7000 CurveFiberDeg7000 TameJung7000 Castelnuovo7000 Bezoutian4Cap7014
open Bezoutian3Cap7000 (ringChar_L baseFieldEquivRatFunc baseFieldEquivRatFunc_algebraMap embed3)
open BranchContactCore7000 MobileSystem7000 CoreMode0Hodge7000 CoreMode1Hodge7014
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Soft.Twist (p σ)
open Koala7014.IsolatedJet22J (IsolatedCurve22J_7014 lamMode1 Kcost1)
open scoped Pointwise
namespace Window
theorem mem_terms {W : Window} {P : Poly4} : P ∈ W.terms ↔
    ∃ m ∈ W.support, MvPolynomial.monomial m (1 : BaseField) = P := by
  simp [terms,Finset.mem_image,Set.Finite.mem_toFinset]
abbrev line (d : ℕ) (hd : 1 ≤ d) := jet (d,0,0,0) hd
theorem line_support {d : ℕ} (hd : 1 ≤ d) :
    (line d hd).support = segment 0 d := by
  ext m
  constructor
  · rintro ⟨h₃,h₂,h₁,hw,hu⟩
    dsimp only at h₃ h₂ h₁ hw hu
    refine ⟨m 0,Set.mem_Iic.mpr (by omega),?_⟩
    ext i
    fin_cases i <;> simp <;> omega
  · rintro ⟨j,hj,rfl⟩
    change j ≤ d at hj
    simp [line,jet,Support4Cap,hj]
def expand (Q : Finset Poly4) (a : ℕ) : Finset Poly4 :=
  (Q ×ˢ Finset.range (a+1)).image (fun p => p.1 * MvPolynomial.X (1 : Fin 4) ^ p.2)
lemma mem_expand {Q : Finset Poly4} {P : Poly4} {a : ℕ} :
    P ∈ expand Q a ↔ ∃ R ∈ Q, ∃ j ≤ a, R * MvPolynomial.X (1 : Fin 4) ^ j = P := by
  simp [expand,Finset.mem_image, and_assoc]
lemma rectangle_terms {d : ℕ} (hd : 1 ≤ d) (a : ℕ) :
    (rectangle d a hd).terms = expand (line d hd).terms a := by
  ext P
  rw [mem_terms,mem_expand]
  constructor
  · rintro ⟨_,⟨m,hm,_,⟨j,hj,rfl⟩,rfl⟩,rfl⟩
    refine ⟨_,(line d hd).term_mem (m := m) (by rwa [line_support]),j,hj,?_⟩
    exact (MvPolynomial.monomial_add_single).symm
  · rintro ⟨R,hR,j,hj,rfl⟩
    obtain ⟨m,hm,rfl⟩ := mem_terms.mp hR
    rw [line_support] at hm
    exact ⟨_,⟨m,hm,_,⟨j,hj,rfl⟩,rfl⟩,MvPolynomial.monomial_add_single⟩
lemma span_expand_le {Q R : Finset Poly4} (a : ℕ)
    (hle : Submodule.span BaseField (Q : Set Poly4) ≤ Submodule.span BaseField (R : Set Poly4)) :
    Submodule.span BaseField (expand Q a : Set Poly4) ≤
      Submodule.span BaseField (expand R a : Set Poly4) := by
  rw [Submodule.span_le]
  intro P hP
  obtain ⟨U,hY,j,hj,rfl⟩ := mem_expand.mp hP
  have hY' := hle (Submodule.subset_span (a := U) hY)
  exact Submodule.span_induction
    (p := fun U _ => U * MvPolynomial.X (1 : Fin 4) ^ j ∈
      Submodule.span BaseField (expand R a : Set Poly4))
    (fun X₀ hX => Submodule.subset_span (mem_expand.mpr ⟨X₀,hX,j,hj,rfl⟩))
    (by rw [zero_mul]; exact Submodule.zero_mem _)
    (fun _ _ _ _ hx hy => by rw [add_mul]; exact Submodule.add_mem _ hx hy)
    (fun r _ _ hx => by rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hx) hY'
theorem rectangle_generates {d : ℕ} {hd : 1 ≤ d} {Q : Finset Poly4} (a : ℕ)
    (hQ : (line d hd).generates Q) :
    (rectangle d a hd).generates (expand Q a) := by
  unfold generates at *
  rw [rectangle_terms]
  exact le_antisymm (span_expand_le a hQ.le) (span_expand_le a hQ.ge)
theorem eval_line {d : ℕ} {hd : 1 ≤ d} {Q : Finset Poly4}
    (hQ : (line d hd).generates Q) {P : Poly4} (hP : P ∈ Q)
    {x y : Fin 4 → BaseField} (hxy : x 0 = y 0) :
    MvPolynomial.aeval x P = MvPolynomial.aeval y P := by
  have hm : P ∈ Submodule.span BaseField ((line d hd).terms : Set Poly4) := by
    rw [←hQ]
    exact Submodule.subset_span hP
  refine Submodule.span_induction
    (p := fun R _ => MvPolynomial.aeval x R = MvPolynomial.aeval y R)
    ?_ (by simp) (fun _ _ _ _ hx hy => by simp only [map_add,hx,hy])
    (fun r _ _ hx => by simp only [map_smul,hx]) hm
  intro R hR
  obtain ⟨m,hm,rfl⟩ := mem_terms.mp hR
  rw [line_support] at hm
  obtain ⟨j,_,rfl⟩ := hm
  rw [← MvPolynomial.X_pow_eq_monomial]
  simp [hxy]
end Window
end
end Quartz71.Census
end

/- QuartzScale -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical Polynomial
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4)
open Koala7014.IsolatedJet22J (lamMode1 Kcost1)
open Koala7014.Bezout4Cap (Cap4 Chamber4)
open Quartz71.Curve Census
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
theorem Curve.cost_rectangle {T k : ℕ} {L0 : Cap4} (hlam : lamMode1 T k L0 ≤ 18720360) :
    1000 * lamMode1 T k L0 < 129 * p7000 ∧ Kcost1 T k L0 ≤ 89000 := by
  exact Curve.cost_low hlam
theorem Census.Prepared.rectangle {d n : ℕ} (A : ℕ) {hd : 1 ≤ d}
    {x : K → Fin 4 → BaseField} (hx : ∀ z, x z 0 = rectPoint g z 0)
    (hp : Prepared (Window.line d hd) x Γ n) :
    Prepared (Window.rectangle d A hd) (rectPoint g) Γ n := by
  obtain ⟨Q,hQ,he⟩ := hp
  refine ⟨_,Window.rectangle_generates A hQ,?_⟩
  intro z hz
  obtain ⟨g₀,hg₀⟩ := he z hz
  refine ⟨g₀,?_⟩
  intro R hR
  obtain ⟨P,hP,j,_,rfl⟩ := Window.mem_expand.mp hR
  obtain ⟨q,hq,heq⟩ := hg₀ P hP
  refine ⟨q * Polynomial.C ((algebraMap K L (σ z))^j),
    (Polynomial.natDegree_mul_C_le _ _).trans hq,?_⟩
  rw [map_mul, Window.eval_line hQ hP (hx z).symm, heq, map_pow, aeval_X]
  change algebraMap (Polynomial L) BaseField (g₀*q) *
    (algebraMap (Polynomial L) BaseField (Polynomial.C (algebraMap K L (σ z))))^j = _
  rw [map_mul _ g₀ q, map_mul _ g₀ (q*_),
    map_mul _ q (Polynomial.C _), map_pow Polynomial.C, map_pow, mul_assoc]
theorem consume_rectangle_price {c k h : ℕ} {v : ℤ}
    (hp : ((10000*c : ℕ) : ℚ) ≤ (k:ℚ) * (v:ℚ))
    (hv : v ≤ (h:ℤ)) : 10000*c ≤ k*h := by
  have hv' : (v:ℚ) ≤ (h:ℚ) := by exact_mod_cast hv
  exact_mod_cast hp.trans (mul_le_mul_of_nonneg_left hv' (Nat.cast_nonneg _))
end Quartz71
end
end

/- QuartzRectJet -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option profiler true
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical Polynomial
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4)
open Koala7014.IsolatedJet22J (lamMode1 Kcost1)
open Koala7014.Bezout4Cap (Cap4 Chamber4)
open Quartz71.Curve Census
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
theorem Input.rect_prepared (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    {d : ℕ} (A : ℕ) (hd : 1 ≤ d)
    (hs : 0 ≤ (model r (B.natDegree-a)).overhead)
    (ht' : (model r (B.natDegree-a)).overhead ≤ 5433) :
    Γ.card ≤ 1 ∨ Prepared (Window.rectangle d A hd) (rectPoint g) Γ
      (lamMode1 178363 (131071 + (model r (B.natDegree-a)).overhead.toNat) (d,0,0,0)) := by
  let x := selectedJet value _ (fromInput h)
  have he : ∀ z, x z 0 = rectPoint g z 0 := by
    intro z
    dsimp only [x]
    rw [fromInput_jet]
    rfl
  have hc : Chamber4 (d,0,0,0) :=
    ⟨Nat.le_refl _, Nat.zero_le _, le_rfl, le_rfl⟩
  have ha : Admissible value (d,0,0,0) := ⟨.inr rfl,.inr rfl⟩
  let m := lamMode1 178363 (131071 + (model r (B.natDegree-a)).overhead.toNat) (d,0,0,0)
  have hmap : Prepared (Window.line d hd) x Γ m →
      Prepared (Window.rectangle d A hd) (rectPoint g) Γ m :=
    Prepared.rectangle (hd := hd) (x := x) (Γ := Γ) (g := g) A he
  exact Or.imp_right hmap (prepared_jet value _ (fromInput h) hs ht' (d,0,0,0) hc hd ha Γ hΓ)
end Quartz71
end
end

/- QuartzRectUpper -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical Polynomial
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4)
open Koala7014.IsolatedJet22J (lamMode1 Kcost1)
open Koala7014.Bezout4Cap (Cap4 Chamber4)
open Quartz71.Curve Census
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
theorem Input.rectangle_Kcost (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    {d A H T : ℕ} {C : Ideal Poly4} (hd : 1 ≤ d)
    (heps : 1000 * lamMode1 178363 (131071 + (B.natDegree - a)) (d,0,0,0) < 129 * p7000)
    (hcore : Core C) (hspan : Spans C (Rectangle d A))
    (hu : PoleBound C 0 H) (ht : PoleBound C 1 T)
    (hv : ∀ z ∈ Γ, ∀ f ∈ C, eval (rectPoint g z) f = 0) :
    10000 * Γ.card ≤ Kcost1 178363 (131071 + (B.natDegree-a)) (d,0,0,0) * (d*H + A*T) := by
  obtain ⟨D,hC⟩ := hcore.witness
  have hm : (model r (B.natDegree-a)).overhead.toNat = B.natDegree-a := by simp [model]
  have hs : 0 ≤ (model r (B.natDegree-a)).overhead := by simp [model]
  have ht' : (model r (B.natDegree-a)).overhead ≤ 5433 := by
    have := h.upper
    simp only [model]
    omega
  rw [←hm]
  refine consume_rectangle_price (c := Γ.card) (k := Kcost1 178363 (131071 + (model r (B.natDegree-a)).overhead.toNat) (d,0,0,0)) (h := d*H+A*T) (v := (Window.rectangle d A hd).weight hC) ?_
    (Window.rectangle_cost hC A hd hu ht)
  refine window_price (Window.rectangle d A hd) _ (fromInput h) hs ht'
    (rectPoint g) (fun _ => rfl) ?_ (d,0,0,0) hC
    (by rw [Window.rectangle_front]; exact hspan) (by rw [hm]; exact heps) Γ hΓ (fun z hz f hf => hv z hz f hf) ?_
  · intro z
    change algebraMap (Polynomial L) BaseField (Polynomial.C (algebraMap K L z)) =
      algebraMap (Polynomial L) BaseField (Polynomial.C (algebraMap K L (z-0)))
    rw [sub_zero]
  · exact h.rect_prepared hΓ A hd hs ht'
end Quartz71
end
end

/- QuartzRectangle -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical Polynomial
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4)
open Koala7014.IsolatedJet22J (lamMode1 Kcost1)
open Koala7014.Bezout4Cap (Cap4 Chamber4)
open Quartz71.Curve Census
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
theorem Input.rectangle (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    {A H T : ℕ} {C : Ideal Poly4} (hcore : Core C) (hspan : Spans C (Rectangle 1000 A))
    (hu : PoleBound C 0 H) (ht : PoleBound C 1 T)
    (hv : ∀ z ∈ Γ, ∀ f ∈ C, eval (rectPoint g z) f = 0) :
    10000 * Γ.card ≤ 89000 * (1000*H + A*T) := by
  have hk : 131071 + (B.natDegree-a) ≤ 136504 := by have := h.upper; omega
  obtain ⟨heps,hcost⟩ := Curve.cost_rectangle
    ((Curve.lam_mono (T := 178363) (L0 := (1000,0,0,0)) hk).trans (by decide))
  exact (h.rectangle_Kcost (d := 1000) hΓ (by decide) heps hcore hspan hu ht hv).trans
    (Nat.mul_le_mul_right _ hcost)
end Quartz71
end
end

/- IrisGeoLabels -/
section
set_option maxHeartbeats 1700000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71.Multi Koala73.Geometry
open MvPolynomial (aeval)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open Soft.Twist (σ)
open Quartz71.Curve (Keep point4)
open Quartz71.Census (rectPoint)
variable {g : Decoders} {w z : K} {t : Finset K} {h : ℕ}
def label : K →+* Ω :=
  (algebraMap BaseField Ω).comp ((algebraMap (Polynomial L) BaseField).comp
    (Polynomial.C.comp (algebraMap K L)))
theorem label_injective : Function.Injective label := label.injective
theorem third (g : Decoders) (w z : K) : point g w z 3 = label z - label w :=
  map_sub label z w
private theorem lbl (n : ℕ) (x : K) :
    algebraMap BaseField Ω ((algebraMap (Polynomial L) BaseField
      (Polynomial.C (algebraMap K L x)))^n) = label (x^n) := by
  rw [map_pow]
  exact (map_pow label x n).symm
private theorem fifth_slot (a b c d e : BaseField) :
    (![a,b,c,d,e] : Fin 5 → BaseField) 4 = e := rfl
theorem fourth (g : Decoders) (w z : K) : point g w z 4 = label (σ z) - label (σ w) := by
  unfold point physicalPoint
  rw [fifth_slot,lbl]
  rw [← map_sub,← map_sub]
  rfl
def jetMap (keep : Keep) (w : K) : Fin 4 → R :=
  ![MvPolynomial.X 0,if keep.first then MvPolynomial.X 1 else 0,
    if keep.second then MvPolynomial.X 2 else 0,MvPolynomial.X 3 + MvPolynomial.C (label w)]
def rectMap (w : K) : Fin 4 → R :=
  ![MvPolynomial.X 0,MvPolynomial.X 4 + MvPolynomial.C (label (σ w)),0,
    MvPolynomial.X 3 + MvPolynomial.C (label w)]
theorem jet_actual (g : Decoders) (w z : K) (keep : Keep) (i : Fin 4) :
    aeval (point g w z) (jetMap keep w i) = algebraMap BaseField Ω (point4 keep g z i) := by
  fin_cases i
  · exact MvPolynomial.aeval_X (point g w z) 0
  · by_cases h : keep.first = true
    · simp [jetMap,point4,h,point,physicalPoint]
    · simp [jetMap,point4,h]
  · by_cases h : keep.second = true
    · simp [jetMap,point4,h,point,physicalPoint]
    · simp [jetMap,point4,h]
  · change aeval (point g w z) (MvPolynomial.X 3 + MvPolynomial.C (label w)) = label z
    rw [map_add,MvPolynomial.aeval_X,MvPolynomial.aeval_C,third]
    exact sub_add_cancel _ _
theorem rect_actual (g : Decoders) (w z : K) (i : Fin 4) :
    aeval (point g w z) (rectMap w i) = algebraMap BaseField Ω (rectPoint g z i) := by
  fin_cases i
  · exact MvPolynomial.aeval_X (point g w z) 0
  · change aeval (point g w z) (MvPolynomial.X 4 + MvPolynomial.C (label (σ w))) = label (σ z)
    rw [map_add,MvPolynomial.aeval_X,MvPolynomial.aeval_C,fourth]
    exact sub_add_cancel _ _
  · simp [rectMap,rectPoint]
  · change aeval (point g w z) (MvPolynomial.X 3 + MvPolynomial.C (label w)) = label z
    rw [map_add,MvPolynomial.aeval_X,MvPolynomial.aeval_C,third]
    exact sub_add_cancel _ _
theorem jet_injective (g : Decoders) (keep : Keep) : Function.Injective (point4 keep g) :=
  fun _ _ h => Quartz71.Curve.label_inj keep g (congrFun h 3)
theorem rect_injective (g : Decoders) : Function.Injective (rectPoint g) :=
  fun _ _ h => Quartz71.Curve.label_inj Quartz71.Curve.value g (congrFun h 3)
theorem single_standard (i : Fin 5) : MvPolynomial.X i ∈ standard (Fin 5) Ω := by
  simp [standard,MvPolynomial.mem_restrictTotalDegree]
theorem affine_standard (i : Fin 5) (c : Ω) : MvPolynomial.X i + MvPolynomial.C c ∈ standard (Fin 5) Ω :=
  Submodule.add_mem _ (single_standard i) (by simp [standard,MvPolynomial.mem_restrictTotalDegree])
theorem jet_linear (w : K) (keep : Keep) (i : Fin 4) : jetMap keep w i ∈ standard (Fin 5) Ω := by
  fin_cases i
  · exact single_standard _
  · by_cases h : keep.first = true <;> simp [jetMap,h,single_standard]
  · by_cases h : keep.second = true <;> simp [jetMap,h,single_standard]
  · exact affine_standard _ _
theorem rect_linear (w : K) (i : Fin 4) : rectMap w i ∈ standard (Fin 5) Ω := by
  fin_cases i
  · exact single_standard _
  · exact affine_standard _ _
  · exact Submodule.zero_mem _
  · exact affine_standard _ _
theorem Packet.input (p : Packet g w t h) (hl : 980 ≤ h) (hu : h ≤ 5433) :
    ∃ r B V F a, Quartz71.Input r g t B V F a w ∧ B.natDegree - a = h := by
  obtain ⟨r,B,V,F,a,hc,hh,he,_⟩ := p
  exact ⟨r,B,V,F,a,⟨hc,hh,by omega,by omega⟩,by omega⟩
end Iris71.Geo
end
end
end UnitSky013

section UnitSky015
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisPhysical -/
section
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Physical
open Module Submodule Koala7000.IsolatedJet22J
open Bezoutian3Cap7000 (isLocalization_poly3Z poly4SubmonoidZ toPoly3Z_C toPoly3Z_X_lt)
open Quartz71.Census
open MvPolynomial (aeval aeval_X aeval_C monomial)
open Iris71.Descent
variable {E : Type*} [Field E] [Algebra RatZ E]
variable (y : Fin 3 → E)
def seed (E : Type*) [Field E] [Algebra RatZ E] : E :=
  algebraMap RatZ E (algebraMap (Polynomial BaseField) RatZ Polynomial.X)
def coords : Fin 4 → E := ![y 0,y 1,y 2,seed E]
def curve : Ideal Poly4 := (RingHom.ker (aeval (R:=RatZ) y)).comap toPoly3Z
theorem generic :
    (curve y).map toPoly3Z = RingHom.ker (aeval (R:=RatZ) y) := by
  letI : Algebra Poly4 Poly3Z := toPoly3Z.toAlgebra
  letI : IsLocalization poly4SubmonoidZ Poly3Z := isLocalization_poly3Z
  exact IsLocalization.map_under poly4SubmonoidZ Poly3Z _
abbrev Payload := Poly3Z ⧸ (curve y).map toPoly3Z
def inclusion : Payload y →ₐ[RatZ] E :=
  Ideal.Quotient.liftₐ _ (aeval y) fun p hp => RingHom.mem_ker.mp (by rwa [← generic y])
@[simp] theorem inclusion_apply (p : Poly3Z) :
    inclusion y (Ideal.Quotient.mk ((curve y).map toPoly3Z) p) = aeval y p := rfl
theorem inclusion_injective : Function.Injective (inclusion y) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [inclusion_apply,Ideal.Quotient.eq_zero_iff_mem,generic,RingHom.mem_ker]
  exact id
def image (S : Set (Fin 3 →₀ ℕ)) : Submodule RatZ E :=
  span RatZ ((fun m => aeval y (monomial m (1:RatZ))) '' S)
theorem spans {S : Set (Fin 3 →₀ ℕ)} (hs : ∀ p : Poly3Z, aeval y p ∈ image y S) :
    Spans (curve y) S := by
  apply Submodule.map_injective_of_injective (f:=(inclusion y).toLinearMap) (inclusion_injective y)
  rw [Submodule.map_top,Submodule.map_span,Set.image_image]
  change image y S = LinearMap.range (inclusion y).toLinearMap
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨m,_,rfl⟩
    exact ⟨Ideal.Quotient.mk _ (monomial m (1:RatZ)),rfl⟩
  · rintro _ ⟨x,rfl⟩
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact hs p
variable [Algebra BaseField E] [IsScalarTower BaseField RatZ E]
theorem eval (p : Poly4) : aeval y (toPoly3Z p) = aeval (coords y) p := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    rw [toPoly3Z_C,aeval_C,aeval_C,← IsScalarTower.algebraMap_apply]
  | add p q h h' => rw [map_add,map_add,map_add,h,h']
  | mul_X p i h =>
    rw [map_mul,map_mul,map_mul,h,aeval_X]
    congr 1
    fin_cases i
    · exact (congrArg (aeval y) (toPoly3Z_X_lt 0)).trans (aeval_X y 0)
    · exact (congrArg (aeval y) (toPoly3Z_X_lt 1)).trans (aeval_X y 1)
    · exact (congrArg (aeval y) (toPoly3Z_X_lt 2)).trans (aeval_X y 2)
    · unfold toPoly3Z
      rw [MvPolynomial.eval₂Hom_X']
      change aeval y (MvPolynomial.C (algebraMap (Polynomial BaseField) RatZ Polynomial.X)) = seed E
      rw [aeval_C]; rfl
theorem curve_iff {p : Poly4} : p ∈ curve y ↔ aeval (coords y) p = 0 := by
  rw [curve,Ideal.mem_comap,RingHom.mem_ker,eval]
theorem dom {i : Fin 4} (hi : Transcendental BaseField (coords y i))
    (p : Polynomial BaseField) (hp : p ≠ 0) :
    Polynomial.aeval (MvPolynomial.X i) p ∉ curve y := by
  rw [curve_iff,← Polynomial.aeval_algHom_apply,aeval_X]
  exact fun h => hp ((transcendental_iff.mp hi) _ h)
theorem seed_transcendental : Transcendental BaseField (seed E) := by
  rw [transcendental_iff]
  intro p hp
  rw [seed,parameter_eval] at hp
  exact (map_eq_zero_iff _ (IsFractionRing.injective (Polynomial BaseField) RatZ)).mp
    ((map_eq_zero_iff _ (algebraMap RatZ E).injective).mp hp)
theorem core {W : Submodule RatZ E} (h0 : Transcendental BaseField (y 0))
    (hf : W.FG) (hn : finrank RatZ W < p7000) (hy : ∀ p : Poly3Z, aeval y p ∈ W) :
    Core (curve y) := by
  have hmem : ∀ z, inclusion y z ∈ W := by
    intro z
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective z
    exact hy p
  let h := (inclusion y).toLinearMap.codRestrict W hmem
  have hin : Function.Injective h := fun _ _ he => inclusion_injective y (congrArg Subtype.val he)
  letI := Module.Finite.iff_fg.mpr hf
  have hf' := Module.Finite.of_injective h hin
  have hn' := (LinearMap.finrank_le_finrank_of_injective hin).trans_lt hn
  letI : Nontrivial (Payload y) := ⟨0,1,fun e => by
    have he := congrArg (inclusion y) e
    rw [map_zero,map_one] at he
    exact zero_ne_one he⟩
  refine ⟨?_,dom y seed_transcendental,dom y h0,hf',Module.finrank_pos,hn'⟩
  letI := RingHom.ker_isPrime (aeval (R:=RatZ) y)
  exact Ideal.comap_isPrime _ _
end Iris71.Physical
end
end

/- IrisPhysicalReady -/
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Physical
open Module Submodule Koala7000.IsolatedJet22J Quartz71.Census
open MvPolynomial (aeval aeval_X aeval_C)
open Iris71.Descent
variable {E Ω : Type*} [Field E] [Field Ω]
variable [Algebra BaseField Ω] [Algebra BaseField E] [Algebra Ω E] [IsScalarTower BaseField Ω E]
variable [Algebra RatZ E] [IsScalarTower BaseField RatZ E]
variable {y : Fin 3 → E} {S : Set (Fin 3 →₀ ℕ)} {n : ℕ}
structure Ready (Ω : Type*) [Field Ω] [Algebra BaseField Ω] [Algebra Ω E]
    [IsScalarTower BaseField Ω E] (y : Fin 3 → E) (S : Set (Fin 3 →₀ ℕ)) : Prop where
  core : Core (curve y)
  spans : Spans (curve y) S
  direct : ∀ V : Submodule BaseField Poly4, V.FG →
    Direct Ω (V.map (aeval (coords y)).toLinearMap)
theorem aeval_mem {F σ : Type*} [Field F] [Algebra F E] (A : Subalgebra F E)
    (y : σ → E) (hy : ∀ i, y i ∈ A) (p : MvPolynomial σ F) : aeval y p ∈ A := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [aeval_C];exact A.algebraMap_mem c
  | add _ _ h h' => rw [map_add]; exact A.add_mem h h'
  | mul_X _ i h => rw [map_mul,aeval_X];exact A.mul_mem h (hy i)
theorem ready [Normal BaseField Ω] {B : Submodule BaseField E} {b : Fin n → E} {m : ℕ}
    (h0 : Transcendental BaseField (y 0)) (hn : n < p7000)
    (h1 : (1:E) ∈ B) (hf : B.FG) (hy : ∀ i, y i ∈ B) (hi : ∀ x ∈ B, x ∈ image y S)
    (hb : LinearIndependent RatZ b) (hm : ∀ i, b i ∈ B)
    (hs : Free Ω (seed E) B n) (hu : Tight Ω (seed E) (B^2) n)
    (hp : 0 < m) (hr : finrank BaseField ↥(B^3 * seg BaseField (seed E) m) < 2 * (m*n)) :
    Ready Ω y S := by
  have ht : ∀ t, 0 < t → Direct Ω (B^2 * seg BaseField (seed E) t) :=
    fun _ h _ hmem hzero => small hs h1 hf hp hr h hmem hzero
  have hc := forced ht hu (parameter_transcendental (k:=BaseField) (D:=RatZ)) rfl hb hm h1
  let A := algebra h1 hm hc
  have hYA : ∀ i, y i ∈ A := fun i => hc _ (single_square h1 (hy i))
  have hspan : span RatZ (Set.range b) ≤ image y S :=
    span_le.mpr fun _ ⟨i,hi'⟩ => hi' ▸ hi _ (hm i)
  have hrank : finrank RatZ (span RatZ (Set.range b)) < p7000 := by
    rw [finrank_span_eq_card hb,Fintype.card_fin]
    exact hn
  refine ⟨core y h0 (fg_span (Set.finite_range b)) hrank (aeval_mem A y hYA),
    spans y (fun p => hspan (aeval_mem A y hYA p)),?_⟩
  intro V hv
  apply algebra_direct (parameter_fractions (k:=BaseField) (D:=RatZ)) ht h1 hm hc (hv.map _)
  rintro _ ⟨p,_,rfl⟩
  apply aeval_mem (A.restrictScalars BaseField) (coords y) _ p
  intro i
  fin_cases i
  · exact hYA 0
  · exact hYA 1
  · exact hYA 2
  · exact A.algebraMap_mem (algebraMap (Polynomial BaseField) RatZ Polynomial.X)
theorem segment_choice (H : ℕ) (hn : 0 < n) :
    let m := 3*H/n + 1
    3*H+(m-1)*n ≤ 6*H ∧ 3*H+(m-1)*n+1 < 2*(m*n) := by
  dsimp
  have hl := Nat.div_mul_le_self (3*H) n
  have hh := Nat.mod_lt (3*H) hn
  have he := Nat.mod_add_div (3*H) n
  rw [Nat.mul_comm n] at he
  rw [Nat.succ_mul (3*H/n) n]
  omega
end Iris71.Physical
end
end

/- IrisPhysicalSamples -/
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Physical
open Module Submodule Koala7000.IsolatedJet22J Quartz71.Census
open MvPolynomial (aeval)
open Iris71.Descent
variable {E Ω D ι : Type*} [Field E] [Field Ω] [Field D]
variable [Algebra BaseField Ω] [Algebra BaseField E] [Algebra Ω E] [IsScalarTower BaseField Ω E]
variable [Algebra RatZ E] [IsScalarTower BaseField RatZ E]
variable {y : Fin 3 → E} {S : Set (Fin 3 →₀ ℕ)} {n H : ℕ}
variable {V A : Submodule BaseField Poly4} {t : Finset ι}
def Recorded (y : Fin 3 → E) (V : Submodule BaseField Poly4) :=
  V.map (aeval (coords y)).toLinearMap
def Census (y : Fin 3 → E) (V A : Submodule BaseField Poly4)
    (H n : ℕ) (t : Finset ι) (g : ι → Poly4 →ₐ[BaseField] BaseField) : Prop :=
  ∀ d, ∀ u ⊆ t, 3*H+d*n+1 ≤ u.card → ∀ f ∈ V^3 * A^d,
    (∀ i ∈ u, g i f = 0) → aeval (coords y) f = 0
theorem from_census [Normal BaseField Ω] {b : Fin n → E} (h0 : Transcendental BaseField (y 0))
    (hn : 0 < n) (hn' : n < p7000) (hV : V.FG) (h1 : (1:Poly4) ∈ V)
    (hA : A.FG) (ha : (1:Poly4) ∈ A) (hx : MvPolynomial.X 3 ∈ A)
    (hy : ∀ i, y i ∈ Recorded y V) (hi : ∀ x ∈ Recorded y V, x ∈ image y S)
    (hb : LinearIndependent RatZ b) (hm : ∀ i, b i ∈ Recorded y V)
    (hs : Free Ω (seed E) (Recorded y V) n) (hu : Tight Ω (seed E) ((Recorded y V)^2) n)
    {g : ι → Poly4 →ₐ[BaseField] BaseField} (hc : Census y V A H n t g) :
    t.card ≤ 6*H ∨ Ready Ω y S := by
  by_cases hl : t.card ≤ 6*H
  · exact .inl hl
  right
  let m := 3*H/n+1
  obtain ⟨hle,hlt⟩ := segment_choice H hn
  have ht : 3*H+(m-1)*n+1 ≤ t.card := Nat.succ_le_of_lt (hle.trans_lt (lt_of_not_ge hl))
  have hg := rank_window (aeval (coords y)) g hV hA ha hx ht (hc (m-1))
  rw [MvPolynomial.aeval_X] at hg
  have h1' : (1:E) ∈ Recorded y V := ⟨1,h1,map_one (aeval (coords y))⟩
  exact ready h0 hn' h1' (hV.map _) hy hi hb hm hs hu (Nat.succ_pos _)
    (lt_of_le_of_lt hg hlt)
variable [Algebra Ω D] [Algebra D E] [IsScalarTower Ω D E]
variable [Algebra RatZ D] [IsScalarTower RatZ D E]
theorem from_basis [Normal BaseField Ω] {b : Fin n → E} (h0 : Transcendental BaseField (y 0))
    (hn : 0 < n) (hn' : n < p7000) (hV : V.FG) (h1 : (1:Poly4) ∈ V)
    (hA : A.FG) (ha : (1:Poly4) ∈ A) (hx : MvPolynomial.X 3 ∈ A)
    (hy : ∀ i, y i ∈ Recorded y V) (hi : ∀ x ∈ Recorded y V, x ∈ image y S)
    (hb : LinearIndependent D b) (hm : ∀ i, b i ∈ Recorded y V)
    (hgen : ∀ x ∈ (Recorded y V)^2, x ∈ span D (Set.range b))
    {d : D} (hs : algebraMap D E d = seed E) (hd : Transcendental Ω d)
    (hfrac : Fractions Ω D (seed E))
    {g : ι → Poly4 →ₐ[BaseField] BaseField} (hc : Census y V A H n t g) :
    t.card ≤ 6*H ∨ Ready Ω y S := by
  have hfree := free_basis hd hb hm
  rw [hs] at hfree
  have hf : (Recorded y V).FG := hV.map _
  exact from_census h0 hn hn' hV h1 hA ha hx hy hi (hb.restrict_scalars' RatZ) hm hfree
    (tight (hf.pow 2) hfrac hgen) hc
end Iris71.Physical
end
end

/- IrisPhysicalHeight -/
section
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Physical
open Module Submodule Atlas71.Multi Koala73.Geometry Quartz71.Census
open Koala7000.IsolatedJet22J (BaseField Poly4 RatZ)
open Koala7014.Bezout4Cap (Cap4 Chamber4 deg4Cap zero_mem_Support4Cap)
open MvPolynomial (aeval restrictSupport)
open Iris71.Height
variable {E Ω σ : Type*} [Field E] [Field Ω] [Finite σ] [Infinite Ω]
variable [Algebra BaseField Ω] [Algebra BaseField E] [Algebra Ω E] [IsScalarTower BaseField Ω E]
variable [Algebra RatZ E] [IsScalarTower BaseField RatZ E]
variable {y : Fin 3 → E} {S : Set (Fin 3 →₀ ℕ)}
variable {J : Ideal (MvPolynomial σ Ω)} {g : MvPolynomial σ Ω →ₐ[Ω] E}
local instance : Infinite BaseField :=
  Infinite.of_injective (algebraMap (Polynomial K1_14.L) BaseField)
    (IsFractionRing.injective (Polynomial K1_14.L) BaseField)
structure Chart (J : Ideal (MvPolynomial σ Ω)) (g : MvPolynomial σ Ω →ₐ[Ω] E)
    (y : Fin 3 → E) : Prop where
  vanish : ∀ x, x ∈ J ↔ g x = 0
  small : dim J ≤ 1
  linear : ∀ i, coords y i ∈ (standard σ Ω).map g.toLinearMap
theorem Chart.standard (c : Chart J g y) :
    Realize (aeval (coords y)) g (Atlas71.Multi.standard (Fin 4) BaseField)
      (Atlas71.Multi.standard σ Ω) := by
  apply realize_standard
  · rw [map_one]
    exact ⟨1,(standard_good σ Ω).1,map_one g⟩
  · intro i
    rw [MvPolynomial.aeval_X]
    exact c.linear i
theorem Ready.transfer (h : Ready Ω y S) (c : Chart J g y) :
    dim (curve y) ≤ 1 ∧ ∀ U V, Good U → Good V → Realize (aeval (coords y)) g U V →
      mixed (curve y) [U] ≤ mixed J [V] :=
  projection (fun _ => curve_iff y) c.vanish c.standard h.direct c.small
theorem Ready.cap (h : Ready Ω y S) (c : Chart J g y) {s : Cap4} (hs : Chamber4 s)
    {V : Submodule Ω (MvPolynomial σ Ω)} (hv : Good V)
    (ht : Realize (aeval (coords y)) g (restrictSupport BaseField (flat s)) V) :
    deg4Cap (curve y) s ≤ mixed J [V] := by
  obtain ⟨hd,hm⟩ := h.transfer c
  rw [cap_four hd hs]
  exact hm _ _ (support_good (zero_mem_Support4Cap ..)) hv ht
theorem pole_zero {I : Ideal Poly4} {H : ℕ} (h : deg4Cap I (1,0,0,0) ≤ H) :
    PoleBound I 0 H := by
  intro D hC
  rw [Window.jet_weight hC (by unfold Chamber4;decide) (by decide)] at h
  unfold Window.weight Window.pole at h
  rw [← Bezoutian4Cap7014.poleDivOfSet_congr hC flat_single]
  exact_mod_cast h
theorem Ready.pole (h : Ready Ω y S) (c : Chart J g y)
    {V : Submodule Ω (MvPolynomial σ Ω)} (hv : Good V) (ht : y 0 ∈ V.map g.toLinearMap)
    {H : ℕ} (hle : mixed J [V] ≤ H) : PoleBound (curve y) 0 H := by
  apply pole_zero
  apply LE.le.trans _ hle
  apply h.cap c (by unfold Chamber4;decide) hv
  apply realize_support
  rw [flat_single]
  rintro d (rfl|hd)
  · simp only [MvPolynomial.monomial_zero',map_one]
    exact ⟨1,hv.1,map_one g⟩
  · rw [Set.mem_singleton_iff] at hd
    rw [hd,← MvPolynomial.X,MvPolynomial.aeval_X]
    exact ht
end Iris71.Physical
end
end

/- IrisCurveProject -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Height
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Parameter
open MvPolynomial («X» C aeval aeval_X aeval_C)
open Iris71.Descent
variable {k Ω E σ : Type} [Field k] [Field Ω] [Field E] [Algebra Ω E]
theorem direct_self (U : Submodule Ω E) : Direct Ω U := by
  intro g hg h
  apply (TensorProduct.lid Ω E).injective
  rw [map_zero]
  suffices (TensorProduct.lid Ω E) g = descend Ω Ω E g from this.trans h
  clear h hg
  induction g using TensorProduct.inductionOn with
  | tmul a b => rw [TensorProduct.lid_tmul,descend_tmul]
  | add x y hx hy => rw [map_add,map_add,hx,hy]
theorem varied_sub {R : Type} [CommRing R] [Algebra k R] (x : R) (c : k) :
    varied k (x-algebraMap k R c) = varied k x := by
  have hc (t : R) : algebraMap k R c ∈ varied k t := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact smul_mem _ c (varied_good t).1
  apply le_antisymm
  · apply span_le.mpr
    rintro _ (rfl|hd)
    · exact (varied_good x).1
    · rw [Set.mem_singleton_iff] at hd
      rw [hd]
      exact sub_mem (subset_span (by simp)) (hc _)
  · apply span_le.mpr
    rintro _ (rfl|hd)
    · exact (varied_good _).1
    · rw [Set.mem_singleton_iff] at hd
      rw [hd]
      simpa [varied] using add_mem (subset_span (R:=k)
        (show x-algebraMap k R c ∈ ({1,x-algebraMap k R c}: Set R) by simp)) (hc _)
variable [Infinite Ω] [Algebra (FieldOf Ω) E] [IsScalarTower Ω (FieldOf Ω) E]
variable {y : Fin 3 → E} {v : Fin 4 → E}
theorem degree_shifted (w : Ω) (hv : v = ![y 0,y 1,y 2,src E w])
    (hd : dim (RingHom.ker (aeval (R:=Ω) v)) ≤ 1) :
    mixed (RingHom.ker (aeval (R:=Ω) v)) [varied Ω («X» 3 : MvPolynomial (Fin 4) Ω)] =
      finrank (FieldOf Ω) (aeval (R:=FieldOf Ω) y).range := by
  let D := FieldOf Ω
  let : Infinite D := Infinite.of_injective _ (algebraMap Ω D).injective
  let G := MvPolynomial (Fin 3) D
  let π : MvPolynomial (Fin 4) Ω →ₐ[Ω] G :=
    aeval ![«X» 0,«X» 1,«X» 2,algebraMap D G (parameter w)]
  let g : G →ₐ[D] E := aeval y
  let J := RingHom.ker g
  let z := fun _ : Fin 1 => («X» 3 - C w : MvPolynomial (Fin 4) Ω)
  have hz (i : Fin 1) : π (z i) = algebraMap D G (coeffMap Ω (Fin 1) («X» i)) := by
    rw [Subsingleton.elim i (0:Fin 1)]
    unfold π z
    rw [map_sub,aeval_X,aeval_C]
    change algebraMap D G (parameter w) - algebraMap Ω G w = _
    rw [parameter,map_add,← IsScalarTower.algebraMap_apply Ω D G,add_sub_cancel_right]
  have hπ (i : Fin 3) : ∃ j, π («X» j) = «X» i :=
    ⟨i.castSucc,by unfold π; rw [aeval_X]; fin_cases i <;> rfl⟩
  have hg : (g.restrictScalars Ω).comp π = aeval v := by
    ext i
    rw [AlgHom.comp_apply,hv,aeval_X]
    rw [aeval_X]
    change g _ = _
    fin_cases i
    · exact aeval_X y 0
    · exact aeval_X y 1
    · exact aeval_X y 2
    · exact g.commutes (parameter w)
  have he : RingHom.ker (aeval (R:=Ω) v) = J.comap π := by
    rw [← hg]
    rfl
  rw [he] at hd ⊢
  have hj : J.IsPrime := RingHom.ker_isPrime _
  have hm := fraction_model Ω (Fin 1)
  have hd' := project_dimension hm hz hπ hj (parameter_trdeg Ω (Fin 1))
  rw [Fintype.card_fin] at hd'
  have h0 : dim J = 0 := by omega
  have h := project_mixed hm hz hπ hj (l:=[]) (by simp [ProperList])
    (by simpa only [List.length_append,directions_length,Fintype.card_fin,List.length_nil]
      using hd) h0.le
  rw [List.append_nil,List.map_nil,directions_single,zero_rank h0] at h
  change mixed (J.comap π) [varied Ω ((«X» 3 : MvPolynomial (Fin 4) Ω)-algebraMap Ω _ w)] = _ at h
  rw [varied_sub] at h
  exact h.trans (congrArg Nat.cast (Ideal.quotientKerEquivRange g).toLinearEquiv.finrank_eq)
end Iris71.Height
end
end

/- IrisPointCut -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Height
open Module Atlas71 Atlas71.Multi Koala73.Geometry MvPolynomial
variable {k σ ι : Type} [Field k] [Infinite k] [Finite σ]
variable {I : Ideal (MvPolynomial σ k)}
variable {A : Submodule k (MvPolynomial σ k)} {f : MvPolynomial σ k}
variable {u : Finset ι} {z : ι → σ → k}
theorem point_cut (hp : I.IsPrime) (hd : dim I ≤ 1) (hA : Good A)
    (hf : f ∉ I) (ha : f ∈ A) (hi : Function.Injective z)
    (hu : ∀ i ∈ u, ∀ a ∈ I, aeval (z i) a = 0) (hz : ∀ i ∈ u, aeval (z i) f = 0) :
    (u.card : ℚ) ≤ mixed I [A] := by
  classical
  let P : ι → Ideal _ := fun i => RingHom.ker (aeval (R:=k) (z i))
  have hi' : Function.Injective P := by
    intro i j h
    apply hi
    funext a
    have hh : MvPolynomial.X a - C (z j a) ∈ P i := by
      rw [h]
      change aeval (R:=k) (z j) _ = 0
      simp
    change aeval (R:=k) (z i) _ = 0 at hh
    simpa [sub_eq_zero] using hh
  have hp' (i : ι) : (P i).IsPrime := RingHom.ker_isPrime _
  have ht (i : ι) (h : i ∈ u) : I < P i :=
    lt_of_le_not_ge (fun _ ha => hu i h _ ha) (fun hn => hf (hn (hz i h)))
  rcases u.eq_empty_or_nonempty with he|⟨i,hi⟩
  · rw [he,Finset.card_empty,Nat.cast_zero]
    exact mixed_nonneg (by simpa [ProperList] using hA) hd
  have hd' : dim I = 0+1 := by
    have := dim_strict hp (ht i hi) (hp' i).ne_top
    omega
  obtain ⟨S,hS⟩ := proper_cut hp hf hd'
  have hs : u.image P ⊆ S.toFinset := by
    intro Q h
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
    apply List.mem_toFinset.mpr
    apply hS.full _ (hp' j) (ht j hj).le (hz j hj)
    have := dim_strict hp (ht j hj) (hp' j).ne_top
    omega
  have hc := (Finset.card_le_card hs).trans (List.toFinset_card_le S)
  rw [Finset.card_image_of_injective _ hi'] at hc
  have hm (s : List (Ideal (MvPolynomial σ k))) (hh : ∀ J ∈ s, 1 ≤ mixed J []) :
      (s.length : ℚ) ≤ (s.map (fun J => mixed J [])).sum := by
    induction s with
    | nil => simp
    | cons a l ih =>
      have := hh a (by simp)
      have h' := ih (fun _ h => hh _ (List.mem_cons_of_mem _ h))
      rw [List.length_cons,Nat.cast_succ,List.map_cons,List.sum_cons,add_comm]
      exact add_le_add this h'
  refine le_trans (Nat.cast_le.mpr hc) (le_trans (hm S ?_) ?_)
  · intro J hj
    obtain ⟨h₁,_,_,h₂⟩ := hS.has _ hj
    exact zero_positive h₁ h₂
  · exact hS.globals [] A (by simp [ProperList]) rfl hA ha
end Iris71.Height
end
end

/- IrisPhysicalCut -/
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Physical
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Parameter
open Koala7000.IsolatedJet22J (BaseField Poly4 RatZ)
open MvPolynomial (aeval)
variable {Ω E σ ι : Type} [Field Ω] [Infinite Ω] [Field E] [Finite σ]
variable [Algebra BaseField Ω] [Algebra BaseField E] [Algebra Ω E] [IsScalarTower BaseField Ω E]
variable [Algebra RatZ E] [IsScalarTower BaseField RatZ E]
variable {J : Ideal (MvPolynomial σ Ω)} {g : MvPolynomial σ Ω →ₐ[Ω] E}
variable {y : Fin 3 → E} {V : Submodule BaseField Poly4} {B : Submodule Ω (MvPolynomial σ Ω)}
def extend (Ω : Type) [Field Ω] [Algebra BaseField Ω] :
    Poly4 →ₐ[BaseField] MvPolynomial (Fin 4) Ω := aeval MvPolynomial.X
omit [Infinite Ω] [Algebra RatZ E] [IsScalarTower BaseField RatZ E] in
theorem extend_apply (v : Fin 4 → E) (f : Poly4) :
    aeval (R:=Ω) v (extend Ω f) = aeval v f := by
  have hh : ((aeval (R:=Ω) v).restrictScalars BaseField).comp (extend Ω) = aeval v := by
    ext i
    unfold extend
    rw [AlgHom.comp_apply,MvPolynomial.aeval_X,MvPolynomial.aeval_X]
    exact MvPolynomial.aeval_X (R:=Ω) v i
  exact DFunLike.congr_fun hh f
omit [Infinite Ω] [Finite σ] [IsScalarTower BaseField RatZ E] in
theorem realize_extend (h : Realize (aeval (coords y)) g V B) :
    Realize (aeval (R:=Ω) (coords y)) g (liftSystem Ω (extend Ω) V) B := by
  let a := aeval (R:=Ω) (coords y)
  have hh : liftSystem Ω (extend Ω) V ≤ (B.map g.toLinearMap).comap a.toLinearMap := by
    rw [liftSystem,span_le]
    rintro _ ⟨f,hf,rfl⟩
    change aeval (R:=Ω) (coords y) (extend Ω f) ∈ B.map g.toLinearMap
    rw [extend_apply]
    exact h f hf
  exact fun _ hf => hh hf
omit [IsScalarTower BaseField RatZ E] in
theorem Chart.geometric (c : Chart J g y) :
    let P := RingHom.ker (aeval (R:=Ω) (coords y))
    dim P ≤ 1 ∧ ∀ U W, Good U → Good W →
      Realize (aeval (R:=Ω) (coords y)) g U W → mixed P [U] ≤ mixed J [W] := by
  apply projection (fun _ => RingHom.mem_ker) c.vanish _ (fun _ _ => direct_self _) c.small
  apply realize_standard
  · rw [map_one]
    exact ⟨1,(standard_good σ Ω).1,map_one g⟩
  · intro i
    rw [MvPolynomial.aeval_X]
    exact c.linear i
variable [Algebra (FieldOf Ω) E] [IsScalarTower Ω (FieldOf Ω) E]
def lifted (Ω : Type) [Field Ω] [Algebra BaseField Ω] (z : ι → Fin 4 → BaseField)
    (i : ι) : Fin 4 → Ω := algebraMap BaseField Ω ∘ z i
omit [Infinite Ω] in
theorem extend_point (z : ι → Fin 4 → BaseField) (i : ι) (f : Poly4) :
    aeval (R:=Ω) (lifted Ω z i) (extend Ω f) =
      algebraMap BaseField Ω (aeval (z i) f) := by
  rw [extend_apply]
  have hh : aeval (R:=BaseField) (lifted Ω z i) =
      (Algebra.ofId BaseField Ω).comp (aeval (z i)) := by
    ext a
    rw [AlgHom.comp_apply,MvPolynomial.aeval_X,MvPolynomial.aeval_X]
    rfl
  exact DFunLike.congr_fun hh f
omit [Infinite Ω] in
theorem lifted_injective {z : ι → Fin 4 → BaseField} (hz : Function.Injective z) :
    Function.Injective (lifted Ω z) := by
  intro i j hij
  apply hz
  funext a
  exact (algebraMap BaseField Ω).injective (congrFun hij a)
omit [IsScalarTower BaseField RatZ E] in
theorem Chart.census (c : Chart J g y) {z : ι → Fin 4 → BaseField} {t : Finset ι}
    {H n : ℕ} {w : Ω} (hw : seed E = src E w)
    (hz : Function.Injective z)
    (hP : ∀ i ∈ t, ∀ f : MvPolynomial (Fin 4) Ω, aeval (coords y) f = 0 →
      aeval (lifted Ω z i) f = 0)
    (hV : Good V) (hB : Good B) (hv : Realize (aeval (coords y)) g V B)
    (hH : mixed J [B] ≤ H) (hn : finrank (FieldOf Ω) (aeval (R:=FieldOf Ω) y).range = n) :
    Census y V (varied BaseField (MvPolynomial.X 3)) H n t (fun i => aeval (z i)) := by
  intro d u hu hc f hf hf'
  let a := aeval (R:=Ω) (coords y)
  let P := RingHom.ker a
  let W := liftSystem Ω (extend Ω) V
  let Zwin := varied Ω (MvPolynomial.X 3 : MvPolynomial (Fin 4) Ω)
  have hW : Good W := hV.change_system Ω _
  have hZ : Good Zwin := varied_good _
  obtain ⟨hd,hm⟩ := c.geometric
  have hh : mixed P [W] ≤ H := le_trans (hm _ _ hW hB (realize_extend hv)) hH
  have hs : mixed P [Zwin] = n := by
    rw [← hn]
    apply degree_shifted w _ hd
    unfold coords
    rw [hw]
  have hf₀ : extend Ω f ∈ W^3*Zwin^d := by
    have h := change_mem Ω (extend Ω) hf
    have he : liftSystem Ω (extend Ω) (varied BaseField (MvPolynomial.X 3)) = Zwin := by
      rw [varied,change_span,Set.image_insert_eq,Set.image_singleton,map_one]
      unfold extend
      rw [MvPolynomial.aeval_X]
      rfl
    rw [change_mul,change_pow,change_pow,he] at h
    exact h
  by_contra hnz
  have hnz' : extend Ω f ∉ P := by
    change ¬ a (extend Ω f) = 0
    rw [show a _ = _ from extend_apply (Ω:=Ω) (coords y) f]
    exact hnz
  have hh' := point_cut (u:=u) (RingHom.ker_isPrime a) hd ((hW.pow 3).mul (hZ.pow d))
    hnz' hf₀ (lifted_injective (Ω:=Ω) hz)
    (fun i hi _ h => hP i (hu hi) _ h) (fun i hi => by rw [extend_point,hf' i hi,map_zero])
  have hl : ProperList ([] : List (Submodule Ω (MvPolynomial (Fin 4) Ω))) := by simp [ProperList]
  rw [mixed_mul hl hd (hW.pow 3) (hZ.pow d),mixed_pow hl hd hW,mixed_pow hl hd hZ,hs] at hh'
  have hu' : (3:ℚ)*H+d*(n:ℚ)+1 ≤ u.card := by exact_mod_cast hc
  norm_num at hh'
  linarith
end Iris71.Physical
end
end

/- IrisPhysicalChart -/
section
set_option maxHeartbeats 1300000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Physical
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Height
open Koala7000.IsolatedJet22J (BaseField Poly4 RatZ)
open MvPolynomial (aeval)
variable {Ω E σ ι : Type} [Field Ω] [Field E] [Finite σ]
variable [Algebra BaseField Ω] [Algebra BaseField E] [Algebra Ω E] [IsScalarTower BaseField Ω E]
variable [Algebra RatZ E] [IsScalarTower BaseField RatZ E]
variable {J : Ideal (MvPolynomial σ Ω)} {g : MvPolynomial σ Ω →ₐ[Ω] E}
variable {y : Fin 3 → E} {B : Submodule Ω (MvPolynomial σ Ω)}
variable {z : ι → Fin 4 → BaseField} {t : Finset ι}
structure Data (J : Ideal (MvPolynomial σ Ω)) (g : MvPolynomial σ Ω →ₐ[Ω] E)
    (y : Fin 3 → E) (z : ι → Fin 4 → BaseField) (t : Finset ι)
    : Prop extends Chart J g y where
  injective : Function.Injective z
  samples : ∀ i ∈ t, ∀ f : MvPolynomial (Fin 4) Ω, aeval (coords y) f = 0 →
      aeval (lifted Ω z i) f = 0
omit [IsScalarTower BaseField RatZ E] [Algebra BaseField E] [IsScalarTower BaseField Ω E] in
theorem Data.of_projection (h : ∀ f, f ∈ J ↔ g f = 0) (hd : dim J ≤ 1)
    (v : Fin 4 → MvPolynomial σ Ω) (hv : ∀ i, g (v i) = coords y i)
    (hl : ∀ i, v i ∈ standard σ Ω) (hz : Function.Injective z)
    (p : ι → σ → Ω) (hp : ∀ i ∈ t, ∀ f ∈ J, aeval (p i) f = 0)
    (hr : ∀ i ∈ t, ∀ j, aeval (p i) (v j) = lifted Ω z i j) : Data J g y z t := by
  have hh : g.comp (aeval v) = aeval (coords y) := by
    ext i
    rw [AlgHom.comp_apply,MvPolynomial.aeval_X,MvPolynomial.aeval_X,hv]
  refine ⟨⟨h,hd,fun i => ⟨v i,hl i,hv i⟩⟩,hz,?_⟩
  intro i hi f hf
  have h' : (aeval (R:=Ω) (p i)).comp (aeval v) = aeval (lifted Ω z i) := by
    ext j
    rw [AlgHom.comp_apply,MvPolynomial.aeval_X,MvPolynomial.aeval_X,hr i hi]
  rw [← h',AlgHom.comp_apply]
  apply hp i hi
  rw [h,← AlgHom.comp_apply g,hh]
  exact hf
theorem Data.evaluation (h : Data J g y z t) :
    ∀ i ∈ t, ∀ f ∈ curve y, MvPolynomial.eval (z i) f = 0 := by
  intro i hi f hf
  have hh := h.samples i hi (extend Ω f) (by rw [extend_apply]; exact (curve_iff y).mp hf)
  rw [extend_point,map_eq_zero_iff _ (algebraMap BaseField Ω).injective] at hh
  exact hh
end Iris71.Physical
end
end

/- IrisGeoCharts -/
section
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Atlas71.Multi Koala73.Geometry Iris71.Physical Iris71.Parameter
open MvPolynomial (aeval)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Quartz71.Curve (Keep point4)
open Quartz71.Census (rectPoint)
open Koala7000.IsolatedJet22J (RatZ)
open Soft.Twist (σ)
variable {J : Ideal R} {E : Type} [Field E] [Algebra Ω E]
variable {f : R →ₐ[Ω] E} {w : K} {G : Decoders} {Γ : Finset K}
def jet (f : R →ₐ[Ω] E) (keep : Keep) : Fin 3 → E :=
  ![f (MvPolynomial.X 0),if keep.first then f (MvPolynomial.X 1) else 0,
    if keep.second then f (MvPolynomial.X 2) else 0]
def conjugate (f : R →ₐ[Ω] E) (w : K) :=
  f (MvPolynomial.X 4) + algebraMap Ω E (label (σ w))
def pair (f : R →ₐ[Ω] E) (w : K) : Fin 3 → E :=
  ![f (MvPolynomial.X 0),conjugate f w,0]
theorem conjugate_trans (hf : ∀ x, x ∈ J ↔ f x = 0) (ht : Nonconstant J 4) (w : K) :
    Transcendental Ω (conjugate f w) := by
  intro ha
  have hx := ha.sub (isAlgebraic_algebraMap (A:=E) (label (σ w)))
  apply coordinate_trans hf ht
  simpa only [conjugate,add_sub_cancel_right] using hx
variable [Algebra (Generic 1) E] [IsScalarTower Ω (Generic 1) E]
theorem Fibre.shift (hf : Fibre J f) (w : K) :
    f (MvPolynomial.X 3 + MvPolynomial.C (label w)) = src E (label w) := by
  rw [map_add,hf.seed,src_eq]
  exact congrArg (_ + ·) (f.commutes _)
variable [Algebra RatZ E]
theorem Fibre.jet_data (hf : Fibre J f) (hd : dim J ≤ 1) (hz : On G w J Γ)
    (hs : Physical.seed E = src E (label w)) (keep : Keep) :
    Data J f (jet f keep) (point4 keep G) Γ := by
  apply Data.of_projection hf.vanish hd (jetMap keep w) _ (jet_linear w keep)
    (jet_injective G keep) (point G w) hz (fun z _ => jet_actual G w z keep)
  intro i
  fin_cases i
  · rfl
  · by_cases h : keep.first = true <;> simp [jetMap,Physical.coords,jet,h]
  · by_cases h : keep.second = true <;> simp [jetMap,Physical.coords,jet,h]
  · exact (hf.shift w).trans hs.symm
theorem Fibre.rect_data (hf : Fibre J f) (hd : dim J ≤ 1) (hz : On G w J Γ)
    (hs : Physical.seed E = src E (label w)) :
    Data J f (pair f w) (rectPoint G) Γ := by
  apply Data.of_projection hf.vanish hd (rectMap w) _ (rect_linear w)
    (rect_injective G) (point G w) hz (fun z _ => rect_actual G w z)
  intro i
  fin_cases i
  · rfl
  · change f (MvPolynomial.X 4 + MvPolynomial.C (label (σ w))) = conjugate f w
    rw [map_add,conjugate]
    exact congrArg (_ + ·) (f.commutes _)
  · exact map_zero f
  · exact (hf.shift w).trans hs.symm
end Iris71.Geo
end
end

/- IrisPhysicalProject -/
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Physical
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Parameter
open Koala7000.IsolatedJet22J (BaseField Poly4 RatZ p7000)
open MvPolynomial (aeval)
variable {Ω E σ ι D : Type} [Field Ω] [Infinite Ω] [Field E] [Finite σ] [Field D]
variable [Algebra BaseField Ω] [Algebra BaseField E] [Algebra Ω E] [IsScalarTower BaseField Ω E]
variable [Algebra RatZ E] [IsScalarTower BaseField RatZ E]
variable {J : Ideal (MvPolynomial σ Ω)} {g : MvPolynomial σ Ω →ₐ[Ω] E}
variable {y : Fin 3 → E} {V : Submodule BaseField Poly4} {B : Submodule Ω (MvPolynomial σ Ω)}
variable {S : Set (Fin 3 →₀ ℕ)}
theorem recorded_range (D : Type) [Field D] [Algebra D E] [Algebra RatZ D] [IsScalarTower RatZ D E]
    (y : Fin 3 → E) (V : Submodule BaseField Poly4) :
    ∀ x ∈ Recorded y V, x ∈ (aeval (R:=D) y).range := by
  let A := (aeval (R:=D) y).range
  let A' := (A.restrictScalars RatZ).restrictScalars BaseField
  have hc (i : Fin 4) : coords y i ∈ A' := by
    fin_cases i
    · exact ⟨MvPolynomial.X 0,MvPolynomial.aeval_X y 0⟩
    · exact ⟨MvPolynomial.X 1,MvPolynomial.aeval_X y 1⟩
    · exact ⟨MvPolynomial.X 2,MvPolynomial.aeval_X y 2⟩
    · exact (A.restrictScalars RatZ).algebraMap_mem (algebraMap (Polynomial BaseField) RatZ Polynomial.X)
  rintro _ ⟨f,_,rfl⟩
  exact aeval_mem A' _ hc f
variable [Algebra (FieldOf Ω) E] [IsScalarTower Ω (FieldOf Ω) E]
variable [Algebra RatZ (FieldOf Ω)] [IsScalarTower RatZ (FieldOf Ω) E] [Module.Finite (FieldOf Ω) E]
theorem Chart.dichotomy [Normal BaseField Ω] (c : Chart J g y)
    {z : ι → Fin 4 → BaseField} {t : Finset ι} {H : ℕ} {w : Ω} (hw : seed E = src E w)
    (hz : Function.Injective z)
    (hP : ∀ i ∈ t, ∀ f : MvPolynomial (Fin 4) Ω, aeval (coords y) f = 0 →
      aeval (lifted Ω z i) f = 0)
    (hV : Good V) (hB : Good B) (hv : Realize (aeval (coords y)) g V B)
    (hH : mixed J [B] ≤ H) (hn : finrank (FieldOf Ω) E < p7000)
    (h0 : Transcendental BaseField (y 0))
    (hy : ∀ i, y i ∈ Recorded y V) (hi : ∀ x ∈ Recorded y V, x ∈ image y S)
    (hspan : ∀ p, aeval (R:=FieldOf Ω) y p ∈ span (FieldOf Ω) (Recorded y V : Set E)) :
    t.card ≤ 6*H ∨ Ready Ω y S := by
  let D := FieldOf Ω
  let A := (aeval (R:=D) y).range
  let U := span D (Recorded y V : Set E)
  have ha : U = A.toSubmodule := by
    apply le_antisymm
    · exact span_le.mpr (fun _ hx => recorded_range D y V _ hx)
    · rintro _ ⟨p,rfl⟩
      exact hspan p
  have hdim : finrank D A = finrank D U := by rw [ha,Subalgebra.finrank_toSubmodule]
  obtain ⟨b,hb,hs,hl⟩ := exists_fun_fin_finrank_span_eq D (Recorded y V : Set E)
  have hp : 0 < finrank D U := by rw [← hdim]; exact finrank_pos
  have hn' : finrank D U < p7000 := (Submodule.finrank_le _).trans_lt hn
  have hg : ∀ x ∈ (Recorded y V)^2, x ∈ span D (Set.range b) := by
    intro x hx
    rw [hs]
    change x ∈ U
    rw [ha]
    rw [sq] at hx
    exact Submodule.mul_induction_on hx
      (fun _ h _ h' => A.mul_mem (recorded_range D y V _ h) (recorded_range D y V _ h'))
      (fun _ _ h h' => A.add_mem h h')
  have hf := fractions (E:=E) w
  rw [← hw] at hf
  have hZ := varied_good (K:=BaseField) (MvPolynomial.X 3 : Poly4)
  exact from_basis (D:=D) (Ω:=Ω) h0 hp hn' (Module.Finite.iff_fg.mp hV.2) hV.1
    (Module.Finite.iff_fg.mp hZ.2) hZ.1 (subset_span (by simp)) hy hi hl hb hg
    hw.symm (trans w) hf (c.census hw hz hP hV hB hv hH hdim)
end Iris71.Physical
end
end

/- IrisPhysicalSupport -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Physical
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Height
open Koala7000.IsolatedJet22J (BaseField Poly4 RatZ)
open Bezoutian3Cap7000 (embed3 proj3 toPoly3Z_monomial_embed3)
open Koala7014.Bezout4Cap (Cap4 Support4Cap Support4Cap3)
open Quartz71.Census (Slice Rectangle)
open MvPolynomial (aeval monomial restrictSupport)
def window (S : Set (Fin 3 →₀ ℕ)) : Submodule BaseField Poly4 :=
  restrictSupport BaseField (embed3 '' S)
def value {E : Type} [Field E] (y : Fin 3 → E) (m : Fin 3 →₀ ℕ) :=
  y 0 ^ m 0 * y 1 ^ m 1 * y 2 ^ m 2
def space {E : Type} [Field E] (D : Type) [Field D] [Algebra D E]
    (y : Fin 3 → E) (S : Set (Fin 3 →₀ ℕ)) : Submodule D E := span D (value y '' S)
variable {E D : Type} [Field E] [Field D] [Algebra D E]
variable {S : Set (Fin 3 →₀ ℕ)} {y : Fin 3 → E}
theorem eval_jet (D : Type) [Field D] [Algebra D E] (y : Fin 3 → E) (m : Fin 3 →₀ ℕ) :
    aeval y (monomial m (1 : D)) = value y m := by
  rw [MvPolynomial.monomial_eq,map_one,one_mul,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_three,map_mul,map_mul,map_pow,map_pow,map_pow]
  simp [value]
theorem window_good (h₀ : 0 ∈ S) (h : S.Finite) : Good (window S) := by
  let : Finite (embed3 '' S) := (h.image _).to_subtype
  exact support_good ⟨0,h₀,by simp [embed3]⟩
theorem slice_flat (s : Cap4) : embed3 '' Slice s = flat s := by
  ext m
  constructor
  · rintro ⟨a,ha,rfl⟩
    simp [flat,Support4Cap,embed3]
    simpa [Quartz71.Census.Slice,Support4Cap3] using ha
  · intro hm
    obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := hm
    refine ⟨proj3 m,?_,?_⟩
    · simpa [Quartz71.Census.Slice,Support4Cap3,proj3] using And.intro h₁ (And.intro h₂ (And.intro h₃ h₄))
    · ext i
      fin_cases i <;> simp [embed3,proj3] <;> omega
variable [Algebra BaseField E] [Algebra RatZ E] [IsScalarTower BaseField RatZ E]
theorem window_eval (y : Fin 3 → E) (m : Fin 3 →₀ ℕ) :
    aeval (coords y) (monomial (embed3 m) (1:BaseField)) = value y m := by
  rw [← eval,toPoly3Z_monomial_embed3,eval_jet]
theorem record_eq (y : Fin 3 → E) (S : Set (Fin 3 →₀ ℕ)) :
    Recorded y (window S) = space BaseField y S := by
  rw [Recorded,window,MvPolynomial.restrictSupport_eq_span,Submodule.map_span,
    Set.image_image,Set.image_image,space]
  simp only [AlgHom.toLinearMap_apply,window_eval]
theorem image_eq (y : Fin 3 → E) (S : Set (Fin 3 →₀ ℕ)) :
    image y S = space RatZ y S := by simp only [image,eval_jet,space]
theorem record_image (y : Fin 3 → E) (S : Set (Fin 3 →₀ ℕ)) :
    ∀ x ∈ Recorded y (window S), x ∈ image y S := by
  rw [record_eq,image_eq]
  exact fun _ hx => (span_le_restrictScalars (R:=BaseField) (S:=RatZ) _) hx
theorem record_coords (h : ∀ i, y i = 0 ∨ Finsupp.single i 1 ∈ S) :
    ∀ i, y i ∈ Recorded y (window S) := by
  intro i
  rcases h i with he|hi
  · rw [he]; exact zero_mem _
  · rw [record_eq]
    apply subset_span
    exact ⟨_,hi,by fin_cases i <;> simp [value]⟩
variable [Algebra RatZ D] [IsScalarTower RatZ D E]
theorem record_span (h : ∀ p, aeval (R:=D) y p ∈ space D y S) :
    ∀ p, aeval (R:=D) y p ∈ span D (Recorded y (window S) : Set E) := by
  rw [record_eq,space]
  let : Algebra BaseField D := ((algebraMap RatZ D).comp (algebraMap BaseField RatZ)).toAlgebra
  let : IsScalarTower BaseField D E := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply BaseField RatZ E,IsScalarTower.algebraMap_apply RatZ D E]
    rfl
  rw [span_span_of_tower]
  exact h
end Iris71.Physical
end
end

/- IrisPhysicalSwap -/
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Physical
open Module Submodule Koala7000.IsolatedJet22J Quartz71.Census
open MvPolynomial (aeval monomial rename renameEquiv)
open Iris71.Descent
variable {E Ω σ : Type*} [Field E] [Field Ω] [Finite σ] [Infinite Ω]
variable [Algebra BaseField Ω] [Algebra BaseField E] [Algebra Ω E] [IsScalarTower BaseField Ω E]
variable [Algebra RatZ E] [IsScalarTower BaseField RatZ E]
variable {S : Set (Fin 3 →₀ ℕ)}
variable {J : Ideal (MvPolynomial σ Ω)} {g : MvPolynomial σ Ω →ₐ[Ω] E}
variable (y : Fin 3 → E)
def s3 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
def s4 : Equiv.Perm (Fin 4) := Equiv.swap 0 1
def flipped : Fin 3 → E := y ∘ s3
theorem flipped_coords : coords (flipped y) = coords y ∘ s4 := by
  funext i
  fin_cases i <;> rfl
def exchange : Poly3Z ≃ₐ[RatZ] Poly3Z := renameEquiv RatZ s3
theorem exchange_ideal :
    (curve (flipped y)).map toPoly3Z =
      ((curve y).map toPoly3Z).map (exchange : Poly3Z →+* Poly3Z) := by
  rw [generic,generic]
  refine Eq.trans ?_ (Ideal.map_comap_of_equiv (I:=RingHom.ker (aeval (R:=RatZ) y))
    exchange.toRingEquiv).symm
  ext p
  rw [Ideal.mem_comap,RingHom.mem_ker,RingHom.mem_ker]
  change aeval (flipped y) p = 0 ↔ aeval y (rename s3.symm p) = 0
  rw [MvPolynomial.aeval_rename]
  rfl
def swapPayload : Payload y ≃ₐ[RatZ] Payload (flipped y) :=
  Ideal.quotientEquivAlg _ _ exchange (exchange_ideal y)
theorem swap_payload_mk (p : Poly3Z) :
    swapPayload y (Ideal.Quotient.mk _ p) =
    Ideal.Quotient.mk _ (rename s3 p) := rfl
theorem spans_all : Spans (curve y) Set.univ := by
  apply spans
  intro p
  rw [MvPolynomial.as_sum p,map_sum]
  apply sum_mem
  intro d hd
  have he : monomial d (p.coeff d) = p.coeff d • (monomial d (1:RatZ)) :=
    by simp [MvPolynomial.smul_monomial]
  rw [he,map_smul]
  exact smul_mem _ _ (subset_span ⟨d,Set.mem_univ _,rfl⟩)
variable {y}
theorem flip_core (hc : Core (curve y)) (ht : Transcendental BaseField (y 1)) :
    Core (curve (flipped y)) := by
  letI := hc.fin_over_z
  let e := swapPayload y
  have he := e.toLinearEquiv.finrank_eq
  have hf : Module.Finite RatZ (Payload (flipped y)) :=
    Module.Finite.of_surjective e.toLinearMap e.surjective
  have hp : 1 ≤ finrank RatZ (Payload (flipped y)) := hc.deg_pos.trans_eq he
  have hn : finrank RatZ (Payload (flipped y)) < p7000 := he.symm.trans_lt hc.deg_lt_p
  refine ⟨?_,dom _ seed_transcendental,dom _ ht,hf,hp,hn⟩
  letI := RingHom.ker_isPrime (aeval (R:=RatZ) (flipped y))
  exact Ideal.comap_isPrime _ _
theorem Ready.flip (h : Ready Ω y S) (ht : Transcendental BaseField (y 1)) :
    Ready Ω (flipped y) Set.univ := by
  refine ⟨flip_core h.core ht,spans_all _,?_⟩
  intro V hv
  apply Direct.mono (h.direct _ (hv.map (rename s4).toLinearMap))
  rintro _ ⟨p,hp,rfl⟩
  refine ⟨_,⟨p,hp,rfl⟩,?_⟩
  change aeval (coords y) (rename s4 p) = aeval (coords (flipped y)) p
  rw [MvPolynomial.aeval_rename,flipped_coords]
theorem Chart.flip (h : Chart J g y) : Chart J g (flipped y) :=
  ⟨h.vanish,h.small,fun i => by rw [flipped_coords];exact h.linear (s4 i)⟩
end Iris71.Physical
end
end

/- IrisPhysicalPlaces -/
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Physical
open Module Submodule Koala7000.IsolatedJet22J Quartz71.Census
open K1_14 (L)
open CurveRR7000 CurveRRConst7000 CurveFiberDeg7000 TameJung7000 Bezoutian4Cap7014
open Bezoutian3Cap7000 (baseFieldEquivRatFunc toPoly3Z_X_lt)
variable {C : Ideal Poly4} {a d : ℕ}
abbrev FieldX (hC : Witness C a) := FiberX L (CurveK4 C hC)
def underlying (hC : Witness C a) : FieldX hC ≃+* (Poly3Z ⧸ C.map toPoly3Z) :=
  (toFX L (CurveK4 C hC)).symm.trans (CurveK4.ringEquivQuot C hC)
theorem underlying_base (hC : Witness C a) (r : BaseField) :
    underlying hC (algebraMap (RatFunc L) (FieldX hC) (baseFieldEquivRatFunc r)) =
      algebraMap RatZ (Poly3Z ⧸ C.map toPoly3Z) (algebraMap BaseField RatZ r) := by
  rw [← evalFX_C]
  change CurveK4.ringEquivQuot C hC (CurveK4.fromPoly4 C hC (MvPolynomial.C r)) = _
  rw [CurveK4.fromPoly4_C]
  rfl
theorem underlying_coord (hC : Witness C a) (i : Fin 3) :
    underlying hC (evalFX hC (MvPolynomial.X i.castSucc)) =
      Ideal.Quotient.mk _ (MvPolynomial.X i) := by
  change Ideal.Quotient.mk _ (toPoly3Z (MvPolynomial.X i.castSucc)) = _
  rw [toPoly3Z_X_lt]
variable {E : Type*} [Field E] [Algebra RatZ E] [Algebra BaseField E]
variable [IsScalarTower BaseField RatZ E] {y : Fin 3 → E}
variable (hc : Witness (curve y) a) (hd : Witness (curve (flipped y)) d)
def exchangeFX : FieldX hc ≃ₐ[RatFunc L] FieldX hd where
  __ := ((underlying hc).trans (swapPayload y).toRingEquiv).trans (underlying hd).symm
  commutes' r := by
    obtain ⟨u,rfl⟩ := baseFieldEquivRatFunc.surjective r
    apply (underlying hd).injective
    change underlying hd ((underlying hd).symm (swapPayload y (underlying hc (algebraMap (RatFunc L) (FieldX hc) (baseFieldEquivRatFunc u))))) = _
    rw [RingEquiv.apply_symm_apply,underlying_base,underlying_base,AlgEquiv.commutes]
theorem exchangeFX_coordinate :
    exchangeFX hc hd (evalFX hc (MvPolynomial.X 1)) = evalFX hd (MvPolynomial.X 0) := by
  apply (underlying hd).injective
  change underlying hd ((underlying hd).symm (swapPayload y
    (underlying hc (evalFX hc (MvPolynomial.X (Fin.castSucc 1)))))) =
      underlying hd (evalFX hd (MvPolynomial.X (Fin.castSucc 0)))
  rw [RingEquiv.apply_symm_apply,underlying_coord,underlying_coord,swap_payload_mk,
    MvPolynomial.rename_X]
  rfl
end Iris71.Physical
end
end

/- IrisPhysicalPole -/
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 17000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Physical
open Module Submodule Koala7000.IsolatedJet22J Quartz71.Census
open K1_14 (L)
open CurveRR7000 CurveRRConst7000 CurveFiberDeg7000 TameJung7000 Bezoutian4Cap7014
variable {C : Ideal Poly4} {a d : ℕ}
def simple (hc : Witness C a) (i : Fin 4) :=
  poleDivOfSet hc ({0,Finsupp.single i 1} : Set (Fin 4 →₀ ℕ))
theorem simple_at (hc : Witness C a) (i : Fin 4) (v : Place (RatFunc L) (FieldX hc)) :
    simple hc i v =
      ((max 0 (-Place.ord (RatFunc L) (FieldX hc) v (evalFX hc (MvPolynomial.X i)))).toNat : ℤ) := by
  classical
  let S := ({0,Finsupp.single i 1} : Set (Fin 4 →₀ ℕ))
  have hs : S.toFinite.toFinset = {0,Finsupp.single i 1} := by ext; simp [S]
  have ho : Place.ord (RatFunc L) (FieldX hc) v 1 = 0 := by simp [Place.ord]
  unfold simple
  rw [poleDivOfSet_apply,hs,Finset.sup_insert,Finset.sup_singleton]
  simp [MvPolynomial.monomial_zero',MvPolynomial.X,ho]
variable {E : Type*} [Field E] [Algebra RatZ E] [Algebra BaseField E]
variable [IsScalarTower BaseField RatZ E] {y : Fin 3 → E}
theorem simple_swap (hc : Witness (curve y) a) (hd : Witness (curve (flipped y)) d) :
    Divisor.deg (RatFunc L) (FieldX hd) (simple hd 0) =
    Divisor.deg (RatFunc L) (FieldX hc) (simple hc 1) := by
  obtain ⟨e,_,ho,he⟩ := exists_place_equiv_of_ringEquiv (exchangeFX hc hd)
  have hv (P : Place (RatFunc L) (FieldX hc)) : simple hd 0 (e P) = simple hc 1 P := by
    rw [simple_at,simple_at,← exchangeFX_coordinate hc hd,ho]
  have hs : (simple hd 0).support = (simple hc 1).support.map e.toEmbedding := by
    ext Q
    simp only [Finsupp.mem_support_iff,Finset.mem_map,Equiv.toEmbedding_apply]
    constructor
    · intro h
      refine ⟨e.symm Q,?_,e.apply_symm_apply Q⟩
      rwa [← hv,e.apply_symm_apply]
    · rintro ⟨P,hP,rfl⟩
      rwa [hv]
  unfold Divisor.deg
  rw [Finsupp.sum,Finsupp.sum,hs,Finset.sum_map]
  exact Finset.sum_congr rfl fun P _ => by simp only [Equiv.toEmbedding_apply,hv,he]
variable {Ω σ : Type*} [Field Ω] [Finite σ] [Infinite Ω]
variable [Algebra BaseField Ω] [Algebra Ω E] [IsScalarTower BaseField Ω E]
variable {S : Set (Fin 3 →₀ ℕ)}
variable {J : Ideal (MvPolynomial σ Ω)} {g : MvPolynomial σ Ω →ₐ[Ω] E}
open Atlas71.Multi
theorem Ready.pole_one (h : Ready Ω y S) (c : Chart J g y)
    (ht : Transcendental BaseField (y 1))
    {V : Submodule Ω (MvPolynomial σ Ω)} (hv : Good V) (hx : y 1 ∈ V.map g.toLinearMap)
    {H : ℕ} (hle : mixed J [V] ≤ H) : PoleBound (curve y) 1 H := by
  have h' := h.flip ht
  obtain ⟨d,hd⟩ := h'.core.witness
  have hp := h'.pole c.flip hv hx hle d hd
  intro a hc
  exact (simple_swap hc hd).symm.trans_le hp
end Iris71.Physical
end
end

/- IrisPhysicalPrice -/
section
set_option maxHeartbeats 1750000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Physical
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Parameter
open Koala7000.IsolatedJet22J (BaseField Poly4 RatZ p7000)
open Koala7014.Bezout4Cap (Cap4 Chamber4 Support4Cap3 Support4Cap3_finite zero_mem_Support4Cap3)
open Koala7014.IsolatedJet22J (lamMode1 Kcost1)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Quartz71.Curve (Keep Admissible point4)
open Quartz71.Census (Rectangle rectPoint)
open MvPolynomial (aeval)
variable {Ω E σ : Type} [Field Ω] [Infinite Ω] [Field E] [Finite σ]
variable [Algebra BaseField Ω] [Algebra BaseField E] [Algebra Ω E] [IsScalarTower BaseField Ω E]
variable [Algebra RatZ E] [IsScalarTower BaseField RatZ E] [Normal BaseField Ω]
variable {J : Ideal (MvPolynomial σ Ω)} {g : MvPolynomial σ Ω →ₐ[Ω] E}
variable {y : Fin 3 → E} {W : Submodule Ω (MvPolynomial σ Ω)}
variable {S : Set (Fin 3 →₀ ℕ)}
variable [Algebra (FieldOf Ω) E] [IsScalarTower Ω (FieldOf Ω) E]
variable [Algebra RatZ (FieldOf Ω)] [IsScalarTower RatZ (FieldOf Ω) E] [Module.Finite (FieldOf Ω) E]
variable {r : I → K} {G F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
theorem Data.alternative {z : K → Fin 4 → BaseField} (c : Data J g y z Γ)
    {v : Ω} (hv : seed E = src E v) (hn : finrank (FieldOf Ω) E < p7000)
    (h0 : Transcendental BaseField (y 0))
    (hS : 0 ∈ S) (hf : S.Finite) (hy : ∀ i, y i = 0 ∨ Finsupp.single i 1 ∈ S)
    (hW : Good W) (hw : ∀ m ∈ S, value y m ∈ W.map g.toLinearMap)
    (hspan : ∀ p, aeval (R:=FieldOf Ω) y p ∈ space (FieldOf Ω) y S) :
    (Γ.card : ℚ) ≤ 6 * mixed J [W] ∨ Ready Ω y S := by
  have he : Realize (aeval (coords y)) g (window S) W := by
    apply realize_support
    rintro _ ⟨m,hm,rfl⟩
    rw [window_eval]
    exact hw _ hm
  have hh : mixed J [W] = ((symbol J [W]).toNat : ℚ) := by
    have hh := symbol_lower (l:=[W]) (I:=J) (by simpa [ProperList] using hW) c.small
    unfold mixed
    rw [← Int.cast_natCast,Int.toNat_of_nonneg hh]
  rcases c.toChart.dichotomy hv c.injective c.samples (window_good hS hf) hW he hh.le hn h0
    (record_coords hy) (record_image y S) (record_span hspan) with hl|hr
  · left;rw [hh];exact_mod_cast hl
  · exact .inr hr
theorem Data.jet {keep : Keep} {s : Cap4} (c : Data J g y (point4 keep G) Γ)
    (h : Quartz71.Input r G t B V F a w) (hΓ : Γ ⊆ t)
    {v : Ω} (hv : seed E = src E v) (hn : finrank (FieldOf Ω) E < p7000)
    (h0 : Transcendental BaseField (y 0))
    (hk : Admissible keep s) (hch : Chamber4 s) (hp : 1 ≤ s.1)
    (heps : 1000 * lamMode1 178363 (131071 + (B.natDegree-a)) s < 129*p7000)
    (hy : ∀ i, y i = 0 ∨ Finsupp.single i 1 ∈ Quartz71.Census.Slice s)
    (hW : Good W) (hw : ∀ m ∈ Quartz71.Census.Slice s, value y m ∈ W.map g.toLinearMap)
    (hspan : ∀ p, aeval (R:=FieldOf Ω) y p ∈ space (FieldOf Ω) y (Quartz71.Census.Slice s)) :
    (10000 : ℚ) * Γ.card ≤ (Kcost1 178363 (131071 + (B.natDegree-a)) s : ℚ) * mixed J [W] := by
  rcases c.alternative hv hn h0 (zero_mem_Support4Cap3 ..) (Support4Cap3_finite ..) hy hW hw hspan
    with hl|hr
  · have hmin : (89000:ℚ) ≤ Kcost1 178363 (131071 + (B.natDegree-a)) s := by
      exact_mod_cast (le_max_left _ _ : 89000 ≤ Kcost1 178363 (131071 + (B.natDegree-a)) s)
    have hh := mixed_nonneg (l:=[W]) (I:=J) (by simpa [ProperList] using hW) c.small
    linarith only [hl,hh,mul_le_mul_of_nonneg_right hmin hh]
  · have he := h.spanning hΓ keep hk hch hp heps hr.core hr.spans c.evaluation
    push_cast at he
    refine he.trans (mul_le_mul_of_nonneg_left (hr.cap c.toChart hch hW ?_) (Nat.cast_nonneg _))
    apply realize_support
    rw [← slice_flat]
    rintro _ ⟨m,hm,rfl⟩
    rw [window_eval]
    exact hw _ hm
end Iris71.Physical
end
end

/- IrisPhysicalRect -/
section
set_option maxHeartbeats 1750000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Physical
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Parameter
open Koala7000.IsolatedJet22J (BaseField Poly4 RatZ p7000)
open Koala7014.Bezout4Cap (Cap4 Chamber4 Support4Cap3 Support4Cap3_finite zero_mem_Support4Cap3)
open Koala7014.IsolatedJet22J (lamMode1 Kcost1)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Quartz71.Curve (Keep Admissible point4)
open Quartz71.Census (Rectangle rectPoint)
open MvPolynomial (aeval)
variable {Ω E σ : Type} [Field Ω] [Infinite Ω] [Field E] [Finite σ]
variable [Algebra BaseField Ω] [Algebra BaseField E] [Algebra Ω E] [IsScalarTower BaseField Ω E]
variable [Algebra RatZ E] [IsScalarTower BaseField RatZ E] [Normal BaseField Ω]
variable {J : Ideal (MvPolynomial σ Ω)} {g : MvPolynomial σ Ω →ₐ[Ω] E}
variable {y : Fin 3 → E} {W : Submodule Ω (MvPolynomial σ Ω)}
variable {S : Set (Fin 3 →₀ ℕ)}
variable [Algebra (FieldOf Ω) E] [IsScalarTower Ω (FieldOf Ω) E]
variable [Algebra RatZ (FieldOf Ω)] [IsScalarTower RatZ (FieldOf Ω) E] [Module.Finite (FieldOf Ω) E]
variable {r : I → K} {G F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
open Atlas71 (pow_inc)
theorem rectangle_finite (d a : ℕ) : (Rectangle d a).Finite := by
  apply (Support4Cap3_finite (d+a) a 0 a).subset
  rintro m ⟨h₀,h₁,h₂⟩
  exact ⟨by omega,by omega,by omega,by omega⟩
theorem mixed_nat (hW : Good W) (hd : dim J ≤ 1) : ∃ H : ℕ, mixed J [W] = H := by
  have hh := symbol_lower (l:=[W]) (I:=J) (by simpa [ProperList] using hW) hd
  refine ⟨(symbol J [W]).toNat,?_⟩
  unfold mixed
  rw [← Int.cast_natCast,Int.toNat_of_nonneg hh]
theorem rectangle_system (d₁ b : ℕ) {U T : Submodule Ω (MvPolynomial σ Ω)}
    (hd : dim J ≤ 1)
    (hU : Good U) (hu : y 0 ∈ U.map g.toLinearMap) (hT : Good T) (ht : y 1 ∈ T.map g.toLinearMap) :
    ∃ M, Good M ∧ mixed J [M] = d₁*mixed J [U] + b*mixed J [T] ∧
      ∀ m ∈ Rectangle d₁ b, value y m ∈ M.map g.toLinearMap := by
  let M := U^d₁*T^b
  have hm : Good M := (hU.pow d₁).mul (hT.pow b)
  have hw (m : Fin 3 →₀ ℕ) (h : m ∈ Rectangle d₁ b) : value y m ∈ M.map g.toLinearMap := by
    obtain ⟨d,e,f⟩ := h
    rw [value,f,pow_zero,mul_one]
    unfold M
    rw [Submodule.map_mul,Submodule.map_pow,Submodule.map_pow]
    have hu' : (1:E) ∈ U.map g.toLinearMap := ⟨1,hU.1,map_one g⟩
    have ht' : (1:E) ∈ T.map g.toLinearMap := ⟨1,hT.1,map_one g⟩
    exact mul_mem_mul (pow_inc hu' d (Submodule.pow_mem_pow _ hu _))
      (pow_inc ht' e (Submodule.pow_mem_pow _ ht _))
  refine ⟨M,hm,?_,hw⟩
  have hh : ProperList ([] : List (Submodule Ω (MvPolynomial σ Ω))) := by simp [ProperList]
  unfold M
  rw [mixed_mul hh hd (hU.pow d₁) (hT.pow b),mixed_pow hh hd hU,
    mixed_pow hh hd hT]
theorem Data.rectangle {U T : Submodule Ω (MvPolynomial σ Ω)} {b : ℕ}
    (c : Data J g y (rectPoint G) Γ) (h : Quartz71.Input r G t B V F a w) (hΓ : Γ ⊆ t)
    {v : Ω} (hv : seed E = src E v) (hn : finrank (FieldOf Ω) E < p7000) (hb : 1 ≤ b)
    (h0 : Transcendental BaseField (y 0)) (h1 : Transcendental BaseField (y 1)) (h2 : y 2 = 0)
    (hU : Good U) (hu : y 0 ∈ U.map g.toLinearMap) (hT : Good T) (ht : y 1 ∈ T.map g.toLinearMap)
    (hspan : ∀ p, aeval (R:=FieldOf Ω) y p ∈ space (FieldOf Ω) y (Rectangle 1000 b)) :
    (10000 : ℚ)*Γ.card ≤ 89000 * (1000*mixed J [U] + b*mixed J [T]) := by
  obtain ⟨M,hm,he,hw⟩ := rectangle_system 1000 b c.small hU hu hT ht
  have hy (i : Fin 3) : y i = 0 ∨ Finsupp.single i 1 ∈ Rectangle 1000 b := by
    fin_cases i
    · exact .inr (by simp [Rectangle])
    · exact .inr (by simp [Rectangle,hb])
    · exact .inl h2
  rcases c.alternative hv hn h0 (by simp [Rectangle]) (rectangle_finite 1000 b) hy hm hw hspan
    with hl|hr
  · rw [he] at hl
    norm_num at hl
    linarith only [hl,Nat.cast_nonneg (α:=ℚ) Γ.card]
  · obtain ⟨H,hH⟩ := mixed_nat hU c.small
    obtain ⟨n,hn⟩ := mixed_nat hT c.small
    rw [hH,hn]
    exact_mod_cast h.rectangle hΓ hr.core hr.spans (hr.pole c.toChart hU hu hH.le)
      (hr.pole_one c.toChart h1 hT ht hn.le) c.evaluation
end Iris71.Physical
end
end
end UnitSky015

section UnitSky017
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisPhysicalSeed -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Physical
open Koala7000.IsolatedJet22J Iris71.Parameter
variable {Ω D : Type} [Field Ω] [Field D] [Algebra BaseField Ω] [Algebra Ω D]
theorem with_seed (E : Type) [Field E] [Algebra Ω E] [Algebra D E]
    [IsScalarTower Ω D E] {d : D} (ht : Transcendental Ω d) {P : Prop}
    (h : ∀ [Algebra BaseField E] [IsScalarTower BaseField Ω E]
      [Algebra RatZ D] [Algebra RatZ E] [IsScalarTower BaseField RatZ E]
      [IsScalarTower RatZ D E], seed E = algebraMap D E d → P) : P := by
  let : Algebra BaseField D := ((algebraMap Ω D).comp (algebraMap BaseField Ω)).toAlgebra
  let : IsScalarTower BaseField Ω D := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : Algebra BaseField E := ((algebraMap D E).comp (algebraMap BaseField D)).toAlgebra
  let : IsScalarTower BaseField Ω E := IsScalarTower.of_algebraMap_eq fun x =>
    (IsScalarTower.algebraMap_apply Ω D E (algebraMap BaseField Ω x)).symm
  have hd : Transcendental BaseField d :=
    Transcendental.restrictScalars (algebraMap BaseField Ω).injective ht
  let θ : RatZ →ₐ[BaseField] D := IsFractionRing.liftAlgHom (transcendental_iff_injective.mp hd)
  let : Algebra RatZ D := θ.toAlgebra
  let : Algebra RatZ E := ((algebraMap D E).comp θ.toRingHom).toAlgebra
  let : IsScalarTower RatZ D E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : IsScalarTower BaseField RatZ E := IsScalarTower.of_algebraMap_eq fun x =>
    congrArg (algebraMap D E) (θ.commutes x).symm
  apply h
  change algebraMap D E (θ (algebraMap (Polynomial BaseField) RatZ Polynomial.X)) = _
  unfold θ
  rw [IsFractionRing.liftAlgHom_apply,IsFractionRing.lift_algebraMap]
  exact congrArg (algebraMap D E) (Polynomial.aeval_X d)
end Iris71.Physical
end
end

/- IrisGeoPrice -/
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Atlas71.Multi Koala73.Geometry Iris71.Physical Iris71.Parameter
open MvPolynomial (aeval)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Quartz71.Curve (Keep Admissible point4)
open Quartz71.Census (Rectangle rectPoint)
open Koala7014.Bezout4Cap (Cap4 Chamber4 Support4Cap3)
open Koala7014.IsolatedJet22J (lamMode1 Kcost1)
open Soft.Twist (σ)
variable {J : Ideal R} {E : Type} [Field E] [Algebra Ω E]
variable {f : R →ₐ[Ω] E} {w : K} {G : Decoders} {Γ t : Finset K} {h : ℕ}
def U : System := varied Ω (MvPolynomial.X 0 : R)
def pick (s : Cap4) : Keep := ⟨decide (1 ≤ s.2.1),decide (1 ≤ s.2.2.1)⟩
theorem pick_ok (s : Cap4) : Admissible (pick s) s := by simp [Admissible,pick]; omega
theorem pick_coords (f : R →ₐ[Ω] E) {s : Cap4} (hch : Chamber4 s) (hp : 1 ≤ s.1) :
    ∀ i, jet f (pick s) i = 0 ∨ Finsupp.single i 1 ∈ Quartz71.Census.Slice s := by
  intro i
  unfold Chamber4 at hch
  fin_cases i
  · exact .inr (by simp [Quartz71.Census.Slice,Support4Cap3,hp])
  · by_cases hh : 1 ≤ s.2.1
    · exact .inr (by simp [Quartz71.Census.Slice,Support4Cap3];omega)
    · exact .inl (by simp [jet,pick,hh])
  · by_cases hh : 1 ≤ s.2.2.1
    · exact .inr (by simp [Quartz71.Census.Slice,Support4Cap3];omega)
    · exact .inl (by simp [jet,pick,hh])
theorem value_mem (f : R →ₐ[Ω] E) : f (MvPolynomial.X 0) ∈ U.map f.toLinearMap :=
  ⟨_,Submodule.subset_span (by simp),rfl⟩
theorem conjugate_mem (f : R →ₐ[Ω] E) (w : K) : conjugate f w ∈ T.map f.toLinearMap := by
  rw [T_varied]
  refine ⟨MvPolynomial.X 4 + MvPolynomial.C (label (σ w)),?_,?_⟩
  · apply Submodule.add_mem
    · exact Submodule.subset_span (by simp)
    · change algebraMap Ω R _ ∈ _
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ _ (varied_good _).1
  · rw [AlgHom.toLinearMap_apply,map_add,conjugate]
    exact congrArg (_ + ·) (f.commutes _)
variable [Algebra (Generic 1) E] [IsScalarTower Ω (Generic 1) E] [Module.Finite (Generic 1) E]
theorem Fibre.jet_price (hf : Fibre J f) (hd : dim J ≤ 1) (hu : Nonconstant J 0)
    (hz : On G w J Γ) (p : Packet G w t h) (hl : 980 ≤ h) (hh : h ≤ 5433) (hΓ : Γ ⊆ t)
    (hn : lineN J < p7000) {s : Cap4} (hch : Chamber4 s) (hp : 1 ≤ s.1)
    (heps : 1000 * lamMode1 178363 (131071 + h) s < 129*p7000)
    {W : System} (hW : Good W)
    (hw : ∀ m ∈ Quartz71.Census.Slice s, Physical.value (jet f (pick s)) m ∈ W.map f.toLinearMap)
    (hspan : ∀ q, aeval (R:=Generic 1) (jet f (pick s)) q ∈
      space (Generic 1) (jet f (pick s)) (Quartz71.Census.Slice s)) :
    (10000 : ℚ)*Γ.card ≤ (Kcost1 178363 (131071 + h) s : ℚ)*mixed J [W] := by
  obtain ⟨r,B,V,F,a,hI,he⟩ := p.input hl hh
  rw [← he] at heps ⊢
  rw [hf.degree] at hn
  apply with_seed E (trans (label w))
  intro _ _ _ _ _ _ hs
  have h0 : Transcendental BaseField (f (MvPolynomial.X 0)) :=
    Transcendental.restrictScalars (algebraMap BaseField Ω).injective (coordinate_trans hf.vanish hu)
  exact (hf.jet_data hd hz hs (pick s)).jet hI hΓ hs (by exact_mod_cast hn) h0
    (pick_ok s) hch hp heps (pick_coords f hch hp) hW hw hspan
theorem Fibre.rectangle_price (hf : Fibre J f) (hd : dim J ≤ 1) (hu : Nonconstant J 0)
    (ht : Nonconstant J 4) (hz : On G w J Γ) (p : Packet G w t h)
    (hl : 980 ≤ h) (hh : h ≤ 5433) (hΓ : Γ ⊆ t)
    (hn : lineN J < p7000) {b : ℕ} (hb : 1 ≤ b)
    (hspan : ∀ q, aeval (R:=Generic 1) (pair f w) q ∈
      space (Generic 1) (pair f w) (Rectangle 1000 b)) :
    (10000 : ℚ)*Γ.card ≤ 89000 * (1000*mixed J [U] + b*lineR J) := by
  obtain ⟨r,B,V,F,a,hI,_⟩ := p.input hl hh
  rw [hf.degree] at hn
  apply with_seed E (trans (label w))
  intro _ _ _ _ _ _ hs
  have h0 : Transcendental BaseField (f (MvPolynomial.X 0)) :=
    Transcendental.restrictScalars (algebraMap BaseField Ω).injective (coordinate_trans hf.vanish hu)
  have h1 : Transcendental BaseField (conjugate f w) :=
    Transcendental.restrictScalars (algebraMap BaseField Ω).injective (conjugate_trans hf.vanish ht w)
  exact (hf.rect_data hd hz hs).rectangle hI hΓ hs (by exact_mod_cast hn) hb h0 h1 rfl
    (varied_good _) (value_mem f) (box_good ..) (conjugate_mem f w) hspan
end Iris71.Geo
end
end

/- IrisPriceDual -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Dual
open Koala7014.Bezout4Cap (Cap4)
open Koala7014.IsolatedJet22J (lamMode1 Kcost1)
open Iris71.Geo (p7000)
variable {N D n h : ℕ} {x : ℚ}
theorem reciprocal_active (hx : 0 < reciprocal x) : x < 274860000 := by
  by_contra! hh
  have he : max 0 (1-x/274860000) = 0 := max_eq_left (by linarith)
  norm_num [reciprocal,he] at hx
theorem active_lam (hn : (n:ℚ) ≤ x) (hx : 0 < reciprocal x) :
    1000*n < 129*p7000 := by
  have hn' := hn.trans_lt (reciprocal_active hx)
  have hi : n < 274860000 := by exact_mod_cast hn'
  unfold p7000
  omega
theorem exact_ceiling (hn : N ≤ D) :
    ((40000*D*(D+N)+N*N-1)/(N*N))*(N*N) ≤ 40010*D*(D+N) := by
  have h₁ := Nat.div_mul_le_self (40000*D*(D+N)+N*N-1) (N*N)
  have h₂ := Nat.sub_le (40000*D*(D+N)+N*N) 1
  have h₃ := Nat.mul_le_mul hn (Nat.le_add_left N D)
  nlinarith only [h₁,h₂,h₃]
theorem reciprocal_scaled (hn : 0 < N) (hd : N ≤ D)
    (hx : (274860000:ℚ)*(1-(N:ℚ)/D) ≤ x) :
    reciprocal x * ((40000*D*(D+N)+N*N-1)/(N*N) : ℕ) ≤ 10000 := by
  let e := (N:ℚ)/D
  let m := (40000*D*(D+N)+N*N-1)/(N*N)
  have hd₀ : 0 < D := hn.trans_le hd
  have he : 0 < e := by unfold e;positivity
  have h₁ : reciprocal x ≤ e^2/(4001/1000*(1+e)) := by
    apply (reciprocal_anti hx).trans
    unfold reciprocal
    dsimp only
    apply (min_le_right _ _).trans
    rw [show 1-274860000*(1-(N:ℚ)/D)/274860000 = e from by unfold e;ring,max_eq_right he.le]
  apply (mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg m)).trans
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have ha : (m:ℚ)*(N*N:ℚ) ≤ 40010*D*((D:ℚ)+N) := by exact_mod_cast exact_ceiling hd
  unfold e
  field_simp
  linarith only [ha]
theorem reciprocal_cost {T k : ℕ} {s : Cap4}
    (hn : (lamMode1 T k s:ℚ) ≤ x) (hx : 0 < reciprocal x) :
    reciprocal x * Kcost1 T k s ≤ 10000 := by
  let l := lamMode1 T k s
  let D := 129*p7000
  let N := D-1000*l
  have hm : 1000*l < D := active_lam hn hx
  have hd : N ≤ D := Nat.sub_le _ _
  have hN : 0 < N := Nat.sub_pos_of_lt hm
  have hq : (274860000:ℚ)*(1-(N:ℚ)/D) ≤ x := by
    apply le_trans _ hn
    change _ ≤ (l:ℚ)
    unfold N
    rw [Nat.cast_sub hm.le]
    norm_num [D,p7000]
    linarith only [Nat.cast_nonneg (α:=ℚ) l]
  unfold Kcost1
  dsimp only
  rw [Nat.cast_max,mul_max_of_nonneg _ _ hx.le]
  apply max_le
  · norm_num
    have hh : reciprocal x ≤ 10/89 := min_le_left _ _
    linarith only [hh]
  exact reciprocal_scaled hN hd hq
end Iris71.Dual
end
end

/- IrisSpecialLifts -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Height
open Module Submodule Polynomial Iris71.Descent
variable {k D E F ι : Type} [Field k] [Field D] [Field E] [Field F]
variable [Algebra k D] [Algebra k E] [Algebra k F] [Algebra D E] [IsScalarTower k D E]
variable {x : D} {s y : E} {S V W A : Submodule k E} {B : Subalgebra k E}
def Stable (S : Submodule k E) (y : E) : Prop :=
  ∃ V : Submodule k E, V.FG ∧ (1:E) ∈ V ∧ Covered S V V y
theorem stable_lift [Module.Finite D E] [Module.Finite k F]
    (hx : Transcendental k x) (hf : Fractions k D x) (hs : algebraMap D E x ∈ B)
    (e : B →ₐ[k] F) (y : B) :
    ∃ z : B, e z = e y ∧ Stable (pencil k (algebraMap D E x)) z.val := by
  let s : B := ⟨_,hs⟩
  obtain ⟨m,Q,j,hj,hz,h⟩ := primitive_eq hx hf y.val (e s)
  obtain ⟨R,hR⟩ := inverse_poly (e s) (Q j)
  let z : B := ∑ i, if j.val ≤ i.val then aeval s (Q i)*y^(i.val-j.val+1) else 0
  refine ⟨aeval s R*z,?_,seg k y.val m,seg_fg ..,seg_one _ _ (Nat.zero_lt_of_lt j.isLt),?_⟩
  · have he : e z = tail Q (e s) (e y) j := tail_map e Q s y j
    rw [map_mul,he,← aeval_algHom_apply,hR,tail_eval _ _ j hz,inv_mul_cancel_left₀ hj]
  · have he : B.val z = tail Q (algebraMap D E x) y.val j := tail_map B.val Q s y j
    change Covered _ _ _ (B.val (aeval s R*z))
    rw [map_mul,he,← aeval_algHom_apply]
    exact (tail_covered h j).polynomial R
theorem Covered.mul (hc : Covered S V V y) (W : Submodule k E) : Covered S (V*W) (V*W) y := by
  obtain ⟨m,hm⟩ := hc
  have hh : span k {y}*V ≤ S^m*V := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_span_singleton_mul.mp hx
    exact hm _ hv
  have he := prod_mono hh (le_refl W)
  rw [mul_assoc,mul_assoc] at he
  exact ⟨m,fun _ hx => he (mul_mem_mul (mem_span_singleton_self _) hx)⟩
theorem stable_collection (Y₀ : ι → E) (h : ∀ i, Stable S (Y₀ i)) (I : Finset ι) :
    ∃ V : Submodule k E, V.FG ∧ (1:E) ∈ V ∧ ∀ i ∈ I, Covered S V V (Y₀ i) := by
  classical
  induction I using Finset.induction with
  | empty => exact ⟨span k {1},fg_span_singleton _,mem_span_singleton_self _,by simp⟩
  | @insert i I hi ih =>
    obtain ⟨V,hv,hv',hV⟩ := ih
    obtain ⟨W,hw,hw',hW⟩ := h i
    refine ⟨V*W,hv.mul hw,by simpa using mul_mem_mul hv' hw',?_⟩
    intro l hl
    rcases Finset.mem_insert.mp hl with rfl|hl
    · rw [mul_comm V];exact hW.mul V
    exact (hV _ hl).mul W
theorem stable_basis [Module.Finite D E] [Module.Finite k F]
    (hx : Transcendental k x) (hf : Fractions k D x) (hs : algebraMap D E x ∈ B)
    (e : B →ₐ[k] F) (he : Function.Surjective e) (ha : (1:E) ∈ A)
    (φ : E →ₗ[k] F) (hφ : ∀ z : B, φ z.val = e z) :
    ∃ (V H : Submodule k E), V.FG ∧ (1:E) ∈ V ∧ H.FG ∧ H.map φ = ⊤ ∧
      H ≤ B.toSubmodule ⊓ room (pencil k (algebraMap D E x)) (A*V) V (pencil_unit _ _) := by
  let b := Module.finBasis k F
  have h (i) : ∃ z : B, e z = b i ∧ Stable (pencil k (algebraMap D E x)) z.val := by
    obtain ⟨y,hy⟩ := he (b i)
    obtain ⟨z,hz,hz'⟩ := stable_lift hx hf hs e y
    exact ⟨z,hz.trans hy,hz'⟩
  choose z hz hm using h
  let y := fun i => (z i).val
  obtain ⟨V,hv,hv',hV⟩ := stable_collection y hm Finset.univ
  refine ⟨V,span k (Set.range y),hv,hv',fg_span (Set.finite_range _),?_,?_⟩
  · have hh : φ ∘ y = b := funext fun i => (hφ (z i)).trans (hz i)
    rw [Submodule.map_span,← Set.range_comp,hh,b.span_eq]
  · apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    refine ⟨(z i).property,?_⟩
    obtain ⟨m,h₁⟩ := hV i (Finset.mem_univ _)
    exact ⟨m,fun t ht => prod_mono le_rfl (le_inc ha V) (h₁ t ht)⟩
end Iris71.Height
end
end

/- IrisSpecialDefect -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Height
open Module Submodule Polynomial Iris71.Descent
variable {k D E F : Type} [Field k] [Field D] [Field E] [Field F]
variable [Algebra k D] [Algebra k E] [Algebra k F] [Algebra D E] [IsScalarTower k D E]
variable {x : D} {s : E} {A U : Submodule k E} {B : Subalgebra k E}
variable {J : Submodule k F} {p d : ℕ}
theorem subalgebra_stable {s : E} (hs : s ∈ B) :
    pencil k s*B.toSubmodule ≤ B.toSubmodule := by
  rw [pencil_mul]
  apply sup_le le_rfl
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_span_singleton_mul.mp hx
  exact B.mul_mem hs hy
theorem residue (e : B →ₐ[k] F) (φ : E →ₗ[k] F)
    (hφ : ∀ z : B, φ z.val = e z) (hs : s ∈ B)
    (hu : U ≤ B.toSubmodule) (hi : ∀ y : B, y.val ∈ U → e y ∈ J)
    (hj : ∀ z ∈ J, e ⟨s,hs⟩*z ∈ J) (m : ℕ) :
    (pencil k s^m*U).map φ ≤ J := by
  induction m with
  | zero =>
    rw [pow_zero,one_mul]
    rintro _ ⟨y,hy,rfl⟩
    exact (hφ ⟨y,hu hy⟩).symm ▸ hi ⟨y,hu hy⟩ hy
  | succ m ih =>
    rw [pow_succ',mul_assoc,pencil_mul,Submodule.map_sup]
    apply sup_le ih
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨a,ha,rfl⟩ := mem_span_singleton_mul.mp hy
    let b : B := ⟨a,pow_inside (subalgebra_stable hs) hu m ha⟩
    have hh : e b ∈ J := by rw [← hφ];exact ih ⟨a,ha,rfl⟩
    change φ ((⟨s,hs⟩ * b : B).val) ∈ J
    rw [hφ,map_mul]
    exact hj _ hh
variable [Module.Finite D E] [Module.Finite k F]
theorem free_columns (hx : Transcendental k x) (ha : span D (A : Set E) = ⊤) :
    ∃ U : Submodule k E, U.FG ∧ U ≤ A ∧ finrank k U = finrank D E ∧
      Descent.Free k (algebraMap D E x) U (finrank D E) := by
  obtain ⟨b,hb,_,hi⟩ := exists_fun_fin_finrank_span_eq D (A : Set E)
  have hn : finrank D E = finrank D (span D (A : Set E)) := by rw [ha,finrank_top]
  let u := b ∘ Fin.cast hn
  have hu : LinearIndependent D u := hi.comp _ (Fin.cast_injective _)
  refine ⟨span k (Set.range u),fg_span (Set.finite_range _),?_,?_,?_⟩
  · exact span_le.mpr fun _ ⟨i,he⟩ => he ▸ hb _
  · rw [finrank_span_eq_card (hu.restrict_scalars' k),Fintype.card_fin]
  exact free_basis hx hu (fun i => subset_span (Set.mem_range_self _))
theorem graph_ne (hx : Transcendental k x) (hp : 0 < p) (a : k) :
    algebraMap D E x ^ p-algebraMap k E a ≠ 0 := by
  intro he
  have hh : Transcendental k (algebraMap D E x) :=
    (transcendental_algebraMap_iff (algebraMap D E).injective).mpr hx
  apply hh
  exact ⟨Polynomial.X^p-C a,X_pow_sub_C_ne_zero hp a,by simpa using he⟩
theorem Growth.defect (g : Growth A d) (hx : Transcendental k x) (hf : Fractions k D x)
    (gs : Growth (pencil k (algebraMap D E x)) (finrank D E))
    (hA : span D (A : Set E) = ⊤) (ha : A ≤ B.toSubmodule)
    (e : B →ₐ[k] F) (he : Function.Surjective e)
    (hs : algebraMap D E x ∈ B) (hp : 0 < p) (a : k)
    (h : e ⟨_,hs⟩ ^ p = algebraMap k F a)
    (hi : ∀ y : B, y.val ∈ A → e y ∈ J) (hj : ∀ z ∈ J, e ⟨_,hs⟩*z ∈ J) :
    finrank k F ≤ finrank k J+d := by
  let s := algebraMap D E x
  let S := pencil k s
  let f := s^p-algebraMap k E a
  obtain ⟨φ,hφ⟩ := LinearMap.exists_extend (p:=B.toSubmodule) e.toLinearMap
  have he' (z : B) : φ z.val = e z := DFunLike.congr_fun hφ z
  obtain ⟨U,hu,hU,hn,hfree⟩ := free_columns hx hA
  obtain ⟨V,H,hv,hv',hh,hH,hM⟩ := stable_basis hx hf hs e he g.unit φ he'
  let M := B.toSubmodule ⊓ room S (A*V) V gs.unit
  have h₁ : S*M ≤ M := le_inf ((prod_mono le_rfl inf_le_left).trans (subalgebra_stable hs))
    ((prod_mono le_rfl inf_le_right).trans (room_stable gs.unit _ _))
  have h₂ : U ≤ M := by
    refine le_inf (hU.trans ha) ?_
    intro u h
    exact ⟨0,fun v hv => by rw [pow_zero,one_mul];exact mul_mem_mul (hU h) hv⟩
  have h₃ : span k {f}*M ≤ LinearMap.ker φ := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_span_singleton_mul.mp hz
    let b : B := ⟨y,hy.1⟩
    change φ (((⟨s,hs⟩^p-algebraMap k B a)*b : B).val) = 0
    rw [he',map_mul,map_sub,map_pow,e.commutes,h,sub_self,zero_mul]
  have ht : Transcendental k s :=
    (transcendental_algebraMap_iff (algebraMap D E).injective).mpr hx
  have h₄ := g.loss ht gs hp a rfl (graph_ne hx hp a) hu hn hfree hU h₁ h₂ h₃
    hh hM hH hv hv' (fun _ h => h.2)
  rw [← pencil_pred hp] at h₄
  exact h₄.trans (Nat.add_le_add_right (finrank_mono
    (residue e φ he' hs (hU.trans ha) (fun z hz => hi z (hU hz)) hj _)) _)
end Iris71.Height
end
end

/- IrisSpecialSeeds -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Cut
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Height
open MvPolynomial (aeval)
abbrev Kt := Generic 1
abbrev Kts := Param Kt (Fin 1)
abbrev Rt := MvPolynomial (Fin 4) Kt
abbrev Rts := MvPolynomial (Fin 3) Kts
abbrev vt : R →ₐ[Ω] Rt := generic slotsT Ω
def duo : (Fin 1 ⊕ Fin 1) ≃ Fin 2 := finSumFinEquiv
def lastSlot : (Fin 3 ⊕ Fin 1) ≃ Fin 4 := finSumFinEquiv
abbrev sy : MvPolynomial (Fin 1) Kt →ₐ[Kt] Rt := aeval (seedPoly lastSlot Kt)
abbrev st : MvPolynomial (Fin 2) Ω →ₐ[Ω] R := aeval (seedPoly slots Ω)
abbrev sv : Rt →ₐ[Kt] Rts := generic lastSlot Kt
theorem square (x : MvPolynomial (Fin 2) Ω) :
    vt (st x) = sy (generic duo Ω x) := by
  have he : vt.comp st = (sy.restrictScalars Ω).comp (generic duo Ω) := by
    ext i : 1
    rw [AlgHom.comp_apply,AlgHom.comp_apply,MvPolynomial.aeval_X]
    change vt (seedPoly slots Ω i) = sy (generic duo Ω (MvPolynomial.X i))
    fin_cases i
    · change generic slotsT Ω (MvPolynomial.X (slotsT (.inl 3))) =
        sy (generic duo Ω (MvPolynomial.X (duo (.inl 0))))
      rw [generic_left,generic_left,MvPolynomial.aeval_X]
      rfl
    · change generic slotsT Ω (seedPoly slotsT Ω 0) = sy (generic duo Ω (seedPoly duo Ω 0))
      rw [generic_right,generic_right,sy.commutes]
  exact DFunLike.congr_fun he x
variable {C : Ideal R}
theorem after_t (ht : Nonconstant C 4) (hp : C.IsPrime) (h : seedIdeal C = ⊥) :
    independent lastSlot (C.map vt) := by
  apply bot_unique
  intro x hx
  change sy x ∈ C.map vt at hx
  obtain ⟨a,b,ha,hb⟩ := generic_cover duo x
  have ha' : st a ∈ C := by
    have hc := (generic_prime slotsT hp (independent_slotsT hp ht)).2
    rw [← hc,Ideal.mem_comap]
    change vt (st a) ∈ C.map vt
    rw [square,ha,map_mul]
    exact Ideal.mul_mem_right _ _ hx
  have he : a ∈ C.comap st := ha'
  rw [show C.comap st = ⊥ from independent_slots h,Ideal.mem_bot] at he
  rw [he,map_zero] at ha
  exact Ideal.mem_bot.mpr (eq_zero_of_ne_zero_of_mul_right_eq_zero hb.ne_zero ha.symm)
end Iris71.Geo.Cut
end
end

/- IrisSpecialCurve -/
section
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Cut
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Descent
open Atlas71 (Cover cover_from_ratios)
open Iris71.Parameter
variable {E F : Type} [Field E] [Field F]
variable [Algebra Kt E] [Algebra Kts E] [IsScalarTower Kt Kts E]
variable [Algebra Kt F]
variable {P : Ideal Rt} {h : Rt →ₐ[Kt] E} {g : Rts →ₐ[Kts] E}
variable {f : Rt →ₐ[Kt] F} {A : Submodule Kt Rt} {J : Submodule Kt F} {d p : ℕ}
theorem full_cover (hc : ∀ x, g (sv x) = h x) (hg : Function.Surjective g) :
    Cover ((standard (Fin 4) Kt).map h.toLinearMap) := by
  apply cover_from_ratios
  intro x
  obtain ⟨q,hq⟩ := hg x
  obtain ⟨a,b,ha,hb⟩ := generic_cover lastSlot q
  have hn : h b ≠ 0 := by rw [← hc];exact (hb.map g).ne_zero
  have he : h b * x = h a := by rw [← hc,← hc];unfold sv;rw [ha,map_mul,hq,mul_comm]
  refine ⟨a.totalDegree+b.totalDegree,h b,hn,?_,?_⟩
  · rw [← Submodule.map_pow,standard_pow]
    exact ⟨_,(MvPolynomial.mem_restrictTotalDegree ..).mpr (Nat.le_add_left _ _),rfl⟩
  · rw [he,← Submodule.map_pow,standard_pow]
    exact ⟨_,(MvPolynomial.mem_restrictTotalDegree ..).mpr (Nat.le_add_right _ _),rfl⟩
theorem first_eq (hc : ∀ x, g (sv x) = h x) :
    h (MvPolynomial.X 3) = algebraMap Kts E (parameter (0:Kt)) := by
  have he := hc (seedPoly lastSlot Kt 0)
  unfold sv at he
  rw [generic_right,g.commutes] at he
  rw [parameter,map_zero,add_zero]
  exact he.symm
theorem first_pencil (hc : ∀ x, g (sv x) = h x) :
    (varied Kt (seedPoly lastSlot Kt 0)).map h.toLinearMap =
      Height.pencil Kt (algebraMap Kts E (parameter (0:Kt))) := by
  rw [← first_eq hc,varied,Submodule.map_span,Height.pencil,Submodule.one_eq_span,
    ← Submodule.span_union]
  simp only [Set.image_insert_eq,Set.image_singleton,AlgHom.toLinearMap_apply,map_one]
  rfl
theorem fibre_cut (hP : ∀ x, x ∈ P ↔ h x = 0) (hd : dim P ≤ 1)
    (hc : ∀ x, g (sv x) = h x) (hg : Function.Surjective g)
    (hn : mixed P (directions Kt (seedPoly lastSlot Kt)) = finrank Kts E)
    [Module.Finite Kts E] [Module.Finite Kt F]
    (hA : Good A) (ha : mixed P [A] = d)
    (hs : span Kts (A.map h.toLinearMap : Set E) = ⊤)
    (hf : Function.Surjective f) (hu : P ≤ RingHom.ker f)
    (hp : 0 < p) (a : Kt) (he : f (MvPolynomial.X 3)^p = algebraMap Kt F a)
    (hi : ∀ x ∈ A, f x ∈ J) (hj : ∀ z ∈ J, f (MvPolynomial.X 3)*z ∈ J) :
    finrank Kt F ≤ finrank Kt J + d := by
  let : Infinite Kt := Infinite.of_injective _ (algebraMap Ω Kt).injective
  have hh := full_cover hc hg
  have gA := degree_growth hP hd hh hA ha
  rw [directions_single] at hn
  have gS := degree_growth hP hd hh (varied_good _) hn
  rw [first_pencil hc] at gS
  have hle : RingHom.ker h.rangeRestrict.toRingHom ≤ RingHom.ker f.toRingHom := by
    intro x hx
    exact hu ((hP x).mpr (congrArg Subtype.val (show h.rangeRestrict x = 0 from hx)))
  let e := AlgHom.liftOfSurjective h.rangeRestrict h.rangeRestrict_surjective f hle
  have ep := AlgHom.liftOfSurjective_surjective h.rangeRestrict h.rangeRestrict_surjective f hle hf
  have eq (x : Rt) : e (h.rangeRestrict x) = f x := AlgHom.liftOfSurjective_apply ..
  have hr : algebraMap Kts E (parameter (0:Kt)) ∈ h.range :=
    ⟨_,first_eq hc⟩
  have hy : e ⟨_,hr⟩ = f (MvPolynomial.X 3) := by
    rw [← eq];congr 1; exact Subtype.ext (first_eq hc).symm
  have ht : Fractions Kt Kts (parameter (0:Kt)) := by
    simpa only [src,Algebra.algebraMap_self_apply] using fractions (E:=Kts) (0:Kt)
  apply gA.defect (trans (0:Kt)) ht gS hs _ e ep hr hp a
  · rw [hy];exact he
  · rintro y ⟨x,hx,hxy⟩
    have hm : h.rangeRestrict x = y := Subtype.ext hxy
    rw [← hm,eq]
    exact hi x hx
  · rw [hy];exact hj
  · rintro _ ⟨x,_,rfl⟩
    exact ⟨x,rfl⟩
end Iris71.Geo.Cut
end
end

/- IrisSpecialSpan -/
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Cut
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Parameter
variable {k E A ι : Type} [Field k] [Field E] [Algebra k E] [CommRing A]
variable {V : Submodule k E}
theorem full_image (g : MvPolynomial ι k →ₐ[k] E) (hg : Function.Surjective g)
    (f : A →+* E) (hv : ∀ x, f x ∈ V)
    (hx : ∀ i, ∃ a, f a = g (MvPolynomial.X i)) : V = ⊤ := by
  have hh (p : MvPolynomial ι k) (x : A) : g p * f x ∈ V := by
    induction p using MvPolynomial.induction_on generalizing x with
    | C c =>
      rw [show MvPolynomial.C c = algebraMap k _ c from rfl,g.commutes,← Algebra.smul_def]
      exact V.smul_mem _ (hv x)
    | add p q hp hq =>
      rw [map_add,add_mul]
      exact V.add_mem (hp x) (hq x)
    | mul_X p i hp =>
      obtain ⟨a,ha⟩ := hx i
      rw [map_mul,mul_assoc,← ha,← map_mul]
      exact hp _
  apply top_unique
  intro y _
  obtain ⟨p,rfl⟩ := hg y
  simpa only [map_one,mul_one] using hh p 1
variable {C : Ideal R} {W : System}
variable {E₀ : Type} [Field E₀] [Algebra Ω E₀] [Algebra (Generic 2) E₀]
variable [IsScalarTower Ω (Generic 2) E₀] {f₀ : R →ₐ[Ω] E₀}
variable [Algebra Kt E] [Algebra Kts E] [IsScalarTower Kt Kts E] [Module.Finite Kts E]
variable {h : Rt →ₐ[Kt] E} {g : Rts →ₐ[Kts] E}
theorem span_after (hp : C.IsPrime) (ht : Nonconstant C 4)
    (hf : Fibre2 C f₀) (hW : span (Generic 2) (f₀ '' (W : Set R)) = ⊤)
    (hP : ∀ x, x ∈ C.map vt ↔ h x = 0)
    (hc : ∀ x, g (sv x) = h x) (hg : Function.Surjective g) :
    span Kts (((liftSystem Kt vt W).map h.toLinearMap) : Set E) = ⊤ := by
  let : Algebra Ω E := ((algebraMap Kt E).comp (algebraMap Ω Kt)).toAlgebra
  let : IsScalarTower Ω Kt E := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower Ω Kts E := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply Ω Kt E,IsScalarTower.algebraMap_apply Ω Kt Kts,
      ← IsScalarTower.algebraMap_apply Kt Kts E]
  let f := (h.restrictScalars Ω).comp vt
  let bank := span Kts (((liftSystem Kt vt W).map h.toLinearMap) : Set E)
  have hv (x : R) : f₀ x = 0 ↔ f x = 0 := by
    have hh := (generic_prime slotsT hp (independent_slotsT hp ht)).2
    rw [← hf.vanish,← hh,Ideal.mem_comap]
    exact hP _
  have hs (i : Fin 2) (y : E) (hy : y ∈ bank) : f (seedPoly slots Ω i)*y ∈ bank := by
    fin_cases i
    · change h (generic slotsT Ω (MvPolynomial.X (slotsT (.inl 3))))*y ∈ bank
      rw [generic_left,first_eq hc,← Algebra.smul_def]
      exact bank.smul_mem _ hy
    · change h (generic slotsT Ω (seedPoly slotsT Ω 0))*y ∈ bank
      rw [generic_right,h.commutes,IsScalarTower.algebraMap_apply Kt Kts E,← Algebra.smul_def]
      exact bank.smul_mem _ hy
  have hw (x : R) (hx : x ∈ W) : f x ∈ bank :=
    subset_span (show f x ∈ (liftSystem Kt vt W).map h.toLinearMap from
      ⟨vt x,change_mem Kt vt hx,rfl⟩)
  apply full_image g hg f.toRingHom
  · intro x
    apply transfer hf.seed hv hs hw
    rw [hW];exact mem_top
  intro i
  refine ⟨MvPolynomial.X (slotsT (.inl (lastSlot (.inl i)))),?_⟩
  change h (generic slotsT Ω (MvPolynomial.X _)) = _
  rw [generic_left,← hc]
  unfold sv
  rw [generic_left]
end Iris71.Geo.Cut
end
end

/- IrisSpecialBlock -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Cut
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Descent
variable {E F : Type} [Field E] [Field F] [Algebra Ω E] [Algebra Ω F]
variable [Algebra Kt E] [Algebra Kt F] [IsScalarTower Ω Kt E] [IsScalarTower Ω Kt F]
variable [Module.Finite Kt E] [Module.Finite Kt F]
variable {f : R →ₐ[Ω] E} {g : R →ₐ[Ω] F} {J : Ideal R} {p : ℕ}
theorem block_space (hf : Fibre J f) (hg : ∀ x, x ∈ J ↔ g x = 0)
    (hp : 0 < p) {a : Kt} (hs : g (MvPolynomial.X 3)^p = algebraMap Kt F a)
    (W : System) :
    ∃ V : Submodule Kt F, finrank Kt V ≤ p*finrank Kt ↥(span Kt (f '' (W : Set R))) ∧
      (∀ x ∈ W, g x ∈ V) ∧ (∀ z ∈ V, g (MvPolynomial.X 3)*z ∈ V) := by
  obtain ⟨b,hb,hb',_⟩ := exists_fun_fin_finrank_span_eq Kt (f '' (W : Set R))
  choose u hu hu' using hb
  let B := span Kt (Set.range (g ∘ u))
  let s := g (MvPolynomial.X 3)
  let V := seg Kt s p * B
  have hseg : Height.pencil Kt s * seg Kt s p ≤ seg Kt s p := by
    have h := graph_block hp s a
    rw [show s^p = _ from hs,sub_self,span_zero_singleton,sup_bot_eq] at h
    exact (shift _ _ _).trans h
  have hv (z : F) (hz : z ∈ V) : s*z ∈ V := by
    have hm : Height.pencil Kt s*V ≤ V := by
      unfold V
      rw [← mul_assoc]
      exact prod_mono hseg le_rfl
    exact hm (mul_mem_mul (pencil_mem Kt s) hz)
  refine ⟨V,?_,?_,hv⟩
  · apply (block_upper (U:=B) (FG.of_finite) s p).trans
    apply Nat.mul_le_mul_left
    simpa only [Fintype.card_fin] using! finrank_range_le_card (R:=Kt) (g ∘ u)
  intro x hx
  have hv' (i : Fin 1) (z : F) (hz : z ∈ V) : g (seedPoly slotsS Ω i)*z ∈ V := by
    rw [Subsingleton.elim i (0:Fin 1)]
    exact hv _ hz
  have hf' (i : Fin 1) : f (seedPoly slotsS Ω i) =
      algebraMap Kt E (coeffMap Ω (Fin 1) (MvPolynomial.X i)) := by
    rw [Subsingleton.elim i (0:Fin 1)]
    exact hf.seed
  apply transfer hf' (fun y => (hf.vanish y).symm.trans (hg y)) hv' (A:=Set.range u)
  · rintro _ ⟨i,rfl⟩
    have hh : g (u i) ∈ B := subset_span ⟨i,rfl⟩
    simpa using mul_mem_mul (seg_one Kt s hp) hh
  rw [← Set.range_comp,show f ∘ u = b from funext hu',hb']
  exact subset_span ⟨x,hx,rfl⟩
end Iris71.Geo.Cut
end
end

/- IrisVaried -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Height
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry
open MvPolynomial («X»)
variable {k R E σ : Type} [Field k] [CommRing R] [Field E] [Algebra k R] [Algebra k E]
theorem varied_var (x : R) : x ∈ varied k x := subset_span (by simp)
theorem power_increase {A : Submodule k R} (h : (1:R) ∈ A) : Monotone (fun n : ℕ => A^n) := by
  apply monotone_nat_of_le_succ
  intro n x hx
  rw [pow_succ]
  simpa using mul_mem_mul hx h
theorem varied_mem (x : R) {m n : ℕ} (h : m ≤ n) : x^m ∈ (varied k x)^n :=
  power_increase (varied_good (K:=k) x).1 h ((varied k x).pow_mem_pow (varied_var x) m)
theorem varied_le (x : R) {M : Submodule k R} {n : ℕ} (h : ∀ i ≤ n, x^i ∈ M) :
    (varied k x)^n ≤ M := by
  induction n generalizing M with
  | zero =>
    rw [pow_zero,Submodule.one_le]
    simpa only [pow_zero] using h 0 le_rfl
  | succ n ih =>
    rw [pow_succ]
    apply mul_le.mpr
    intro a ha
    have he : varied k x ≤ M.comap (LinearMap.mulLeft k a) := by
      apply span_le.mpr
      rintro _ (rfl|hh)
      · change a*1 ∈ M
        rw [mul_one]
        exact ih (fun i hi => h _ (hi.trans (Nat.le_succ _))) ha
      · rw [Set.mem_singleton_iff] at hh
        rw [hh]
        change a ∈ M.comap (LinearMap.mulRight k x)
        refine ih ?_ ha
        intro i hi
        change x^i*x ∈ M
        rw [← pow_succ]
        exact h _ (Nat.succ_le_succ hi)
    exact fun _ hy => he hy
theorem varied_power_pad (x : R) {A : Submodule k R} (hA : Good A) (hx : x ∈ A)
    {d : ℕ} (hd : 0 < d) (m : ℕ) :
    ((varied k x)^d)^m ≤ A^d * (varied k (x^d))^m := by
  rw [← pow_mul]
  apply varied_le
  intro i hi
  have hu : i/d ≤ m := Nat.div_le_of_le_mul hi
  have hv : i%d ≤ d := (Nat.mod_lt i hd).le
  have hs := power_increase hA.1 hv (A.pow_mem_pow hx (i%d))
  have hm := varied_mem (k:=k) (x^d) hu
  have hh := mul_mem_mul hs hm
  rw [← pow_mul,← pow_add,Nat.mod_add_div] at hh
  exact hh
variable [Finite σ] [Infinite k] {J : Ideal (MvPolynomial σ k)}
variable {U V : Submodule k (MvPolynomial σ k)} {f : MvPolynomial σ k →ₐ[k] E}
theorem degree_pad (hu : Good U) (hv : Good V) (hd : dim J ≤ 1)
    (hf : ∀ x, x ∈ J ↔ f x = 0) {r : ℕ}
    (h : ∀ m, Realize f f (U^m) ((standard σ k)^r * V^m)) :
    mixed J [U] ≤ mixed J [V] := by
  obtain ⟨a,ha⟩ := diff_at hu hd
  obtain ⟨b,hb⟩ := diff_at hv hd
  let A := standard σ k
  have hA := standard_good σ k
  have hle (m : ℕ) :
      col J (A^(a+b) * U^m) ≤ col J (A^(a+b+r) * V^m) := by
    have ht : Realize f f A A := fun x hx => ⟨x,hx,rfl⟩
    rw [pow_add A (a+b) r,mul_assoc]
    exact ((ht.pow _).mul (h m)).col_le hf hf ((hA.pow _).mul (hu.pow _))
      ((hA.pow _).mul ((hA.pow _).mul (hv.pow _))) (direct_self _)
  have hh := slope_mono (ha (a+b) (by omega)) (hb (a+b+r) (by omega)) hle
  unfold mixed
  exact_mod_cast hh
theorem power_degree (hd : dim J ≤ 1) (hf : ∀ x, x ∈ J ↔ f x = 0)
    {i j : σ} {d : ℕ} (hp : 0 < d) (he : f («X» i)^d = f («X» j)) :
    (d:ℚ)*mixed J [varied k («X» i)] ≤ mixed J [varied k («X» j)] := by
  rw [← mixed_pow (l:=[]) (by simp [ProperList]) hd (varied_good _) d]
  apply degree_pad ((varied_good _).pow _) (varied_good _) hd hf (r:=d)
  intro m x hx
  have ha := standard_good σ k
  have hi : «X» i ∈ standard σ k := by simp [standard,MvPolynomial.mem_restrictTotalDegree]
  have hh := varied_power_pad («X» i) ha hi hp m hx
  have hs := Submodule.mem_map_of_mem (f:=f.toLinearMap) hh
  rw [Submodule.map_mul,Submodule.map_pow (M:=varied k ((«X» i)^d))] at hs
  have hm : (varied k ((«X» i)^d)).map f.toLinearMap = (varied k («X» j)).map f.toLinearMap := by
    simp [varied,Submodule.map_span,he]
  rw [hm,← Submodule.map_pow,← Submodule.map_mul] at hs
  exact hs
end Iris71.Height
end
end

/- IrisSpecialGraph -/
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Parameter
open Cut
variable {C J : Ideal R} {W : System} {p : ℕ}
variable {E₀ : Type} [Field E₀] [Algebra Ω E₀] [Algebra (Generic 2) E₀]
variable [IsScalarTower Ω (Generic 2) E₀] {f₀ : R →ₐ[Ω] E₀}
variable {E : Type} [Field E] [Algebra Ω E] [Algebra (Generic 1) E]
variable [IsScalarTower Ω (Generic 1) E] {f : R →ₐ[Ω] E}
theorem Fibre.power_varies (hf : Fibre J f) (hs : Nonconstant J 3)
    (hp : 0 < p) (he : f (MvPolynomial.X 3)^p = f (MvPolynomial.X 4)) : Nonconstant J 4 := by
  intro c hc
  rw [hf.vanish,map_sub,sub_eq_zero,← he] at hc
  apply (coordinate_trans hf.vanish hs).pow hp
  rw [hc,show MvPolynomial.C c = algebraMap Ω R c from rfl,f.commutes]
  exact isAlgebraic_algebraMap c
theorem Fibre2.graph_bound (hf₀ : Fibre2 C f₀) (hC : C.IsPrime) (hd : dim C = 2)
    (hi : seedIdeal C = ⊥) (hW : Good W) (hz : span (Generic 2) (f₀ '' (W : Set R)) = ⊤)
    [Module.Finite (Generic 1) E] (hf : Fibre J f) (hJ : J.IsPrime) (hdJ : dim J = 1)
    (hs : Nonconstant J 3) (hl : C ≤ J)
    (hp : 0 < p) (he : f (MvPolynomial.X 3)^p = f (MvPolynomial.X 4)) :
    (p:ℚ)*finrank (Generic 1) E ≤
    (p:ℚ)*finrank (Generic 1) ↥(span (Generic 1) (f '' (W : Set R))) + mixed C [T,W] := by
  let : Infinite Kt := Infinite.of_injective _ (algebraMap Ω Kt).injective
  have ht := hf.power_varies hs hp he
  have ht' : Nonconstant C 4 := fun c hc => ht c (hl hc)
  have hh : (p:ℚ)*finrank (Generic 1) E ≤ lineR J := by
    rw [← hf.degree,lineR,lineN,S_varied,T_varied]
    exact power_degree hdJ.le hf.vanish hp he
  let P := C.map vt
  let A := liftSystem Kt vt W
  have hA : Good A := hW.change_system Kt vt
  have hP : P.IsPrime := (generic_prime slotsT hC (independent_slotsT hC ht')).1
  have hdP : dim P = 1 := by
    have ht := generic_dimension slotsT hC (independent_slotsT hC ht')
    simpa only [hd,Fintype.card_fin,show (2:ℕ) = 1+1 by rfl,Nat.add_right_inj] using ht.symm
  have hdA : mixed C [T,W] = mixed P [A] :=
    mixed_slotsT hC ht' (by simpa [ProperList] using hW) (by simp [hd])
  let d := (symbol P [A]).toNat
  have ha : mixed P [A] = d := by
    have hb := symbol_lower (I:=P) (l:=[A]) (by simpa [ProperList] using hA) hdP.le
    unfold mixed d
    rw [← Int.cast_natCast,Int.toNat_of_nonneg hb]
  apply via_fibre slotsT hJ (independent_slotsT hJ ht) (by simpa using hdJ)
  intro F _ _ _ _ _ φ ψ hφ hψ surj degJ
  rw [directions_slotsT] at degJ
  rw [lineR,degJ] at hh
  have hv : ψ (MvPolynomial.X 3)^p = algebraMap Kt F (coeffMap Ω (Fin 1) (MvPolynomial.X 0)) := by
    have eq : φ (MvPolynomial.X 3)^p = φ (MvPolynomial.X 4) := by
      rw [← map_pow,← sub_eq_zero,← map_sub,← hφ,hf.vanish,map_sub,map_pow,he,sub_self]
    change φ (MvPolynomial.X (slotsT (.inl 3)))^p = φ (seedPoly slotsT Ω 0) at eq
    rw [← hψ,← hψ,generic_left,generic_right,ψ.commutes] at eq
    exact eq
  obtain ⟨V,hr,hw,hv'⟩ := block_space hf hφ hp (a:=coeffMap Ω (Fin 1) (MvPolynomial.X 0))
    (by rw [← hψ];change ψ (generic slotsT Ω (MvPolynomial.X (slotsT (.inl 3))))^p = _;
        rw [generic_left];exact hv) W
  have hi' : ∀ x ∈ A, ψ x ∈ V := by
    suffices h : A ≤ V.comap ψ.toLinearMap from fun _ hx => h hx
    apply span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    change ψ (generic slotsT Ω x) ∈ V
    rw [hψ]
    exact hw _ hx
  have hj : ∀ z ∈ V, ψ (MvPolynomial.X 3)*z ∈ V := by
    intro z hz'
    have h := hv' z hz'
    change φ (MvPolynomial.X (slotsT (.inl 3)))*z ∈ V at h
    rw [← hψ,generic_left] at h
    exact h
  have hu : P ≤ RingHom.ker ψ := by
    rw [← generic_kernel slotsT hφ hψ]
    exact Ideal.map_mono hl
  apply via_fibre lastSlot hP (after_t ht' hC hi) (by simpa using hdP)
  intro E' _ _ _ _ _ h g hh' hg surj' degP
  have hw' := span_after hC ht' hf₀ hz hh' hg surj'
  have hc := fibre_cut hh' hdP.le hg surj' degP hA ha hw' surj hu hp _ hv hi' hj
  rw [hdA,ha]
  exact hh.trans (by exact_mod_cast hc.trans (Nat.add_le_add_right hr d))
end Iris71.Geo
end
end

/- IrisGeoWeight -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Atlas71 Atlas71.Multi Koala73.Geometry
variable {J : Ideal R} {d w q : ℕ}
def frame (d w : ℕ) : System := boxSpace slots Ω d w ![0,0]
theorem frame_good (d w : ℕ) : Good (frame d w) := box_good ..
theorem frame_mem {a b c : ℕ} (hd : a+b+c ≤ d) (hw : b+2*c ≤ w) :
    (MvPolynomial.X 0 : R)^a * MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ c ∈ frame d w := by
  rw [MvPolynomial.X_pow_eq_monomial,MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.X_pow_eq_monomial,MvPolynomial.monomial_mul_monomial,
    MvPolynomial.monomial_mul_monomial]
  apply (MvPolynomial.monomial_mem_restrictSupport _).mpr
  left
  let e := Finsupp.single (0 : Fin 5) a + Finsupp.single 1 b + Finsupp.single 2 c
  change e 0+e 1+e 2 ≤ d ∧ e 1+2*e 2 ≤ w ∧ ∀ i, e (seedSlot slots i) ≤ ![0,0] i
  refine ⟨by simpa [e] using hd,by simpa [e] using hw,?_⟩
  intro i
  fin_cases i
  · change e 3 ≤ 0
    simp [e]
  · change e 4 ≤ 0
    simp [e]
theorem frame_power {n m : ℕ} (hd : n*d ≤ m*88024) (hw : n*w ≤ m*28896) :
    frame d w ^ n ≤ «Y» ^ m := by
  change _ ≤ (boxSpace slots Ω 88024 (2*14448) ![0,0])^m
  rw [box_power_eq slots (by decide)]
  intro x hx
  exact box_incl slots hd hw (by intro i;fin_cases i <;> simp) (box_pow slots hx)
theorem frame_degree_mul (h : dim J ≤ 1) {n m : ℕ}
    (hd : n*d ≤ m*88024) (hw : n*w ≤ m*28896) :
    n*mixed J [frame d w] ≤ m*mixed J [«Y»] := by
  have hl : ProperList ([] : List System) := by simp [ProperList]
  have hy : Good «Y» := box_good ..
  have hh := mixed_mono hl h ((frame_good d w).pow n) (hy.pow m) (frame_power hd hw)
  rw [mixed_pow hl h (frame_good d w),mixed_pow hl h hy] at hh
  exact hh
theorem frame_degree (h : dim J ≤ 1) (hd : d ≤ q) (hw : 88024*w ≤ 28896*q) :
    mixed J [frame d w] ≤ q * lineH J := by
  have hh := frame_degree_mul (d:=d) (w:=w) (n:=88024) (m:=q) h (by omega) (by omega)
  unfold lineH
  norm_num at hh
  linarith
end Iris71.Geo
end
end

/- IrisSpecialFill -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height
variable {C J : Ideal R} {d w r p : ℕ}
variable {E : Type} [Field E] [Algebra Ω E] [Algebra (Generic 1) E]
variable [IsScalarTower Ω (Generic 1) E] {f : R →ₐ[Ω] E}
def lifted (f : R →ₐ[Ω] E) (d w : ℕ) := liftSystem (Generic 1) f (frame d w)
theorem frame_order {d' w' : ℕ} (hd : d ≤ d') (hw : w ≤ w') : frame d w ≤ frame d' w' :=
  box_incl slots hd hw (fun _ => le_rfl)
theorem lifted_order {d' w' : ℕ} (hd : d ≤ d') (hw : w ≤ w') :
    lifted f d w ≤ lifted f d' w' :=
  span_mono (Set.image_mono (show (frame d w : Set R) ⊆ frame d' w' from frame_order hd hw))
theorem lifted_mul (f : R →ₐ[Ω] E) (d w : ℕ) :
    lifted f d w * lifted f 1 2 ≤ lifted f (d+1) (w+2) := by
  unfold lifted
  rw [← change_mul]
  have hh : frame d w * frame 1 2 ≤ frame (d+1) (w+2) := by
    apply mul_le.mpr
    intro a ha b hb
    apply box_incl slots le_rfl le_rfl _ (box_mul slots ha hb)
    intro i;fin_cases i <;> decide
  exact span_mono (Set.image_mono (show (_ : Set R) ⊆ _ from hh))
theorem lifted_unit (f : R →ₐ[Ω] E) (d w : ℕ) : (1:E) ∈ lifted f d w :=
  (Good.change_system (Generic 1) f (frame_good d w)).1
theorem lifted_var (f : R →ₐ[Ω] E) (i : Fin 3) :
    f (MvPolynomial.X (slots (.inl i))) ∈ lifted f 1 2 := by
  apply change_mem
  fin_cases i
  · simpa only [pow_one,pow_zero,mul_one] using!
      (frame_mem (d:=1) (w:=2) (a:=1) (b:=0) (c:=0) (by decide) (by decide))
  · simpa only [pow_one,pow_zero,mul_one,one_mul] using!
      (frame_mem (d:=1) (w:=2) (a:=0) (b:=1) (c:=0) (by decide) (by decide))
  · simpa only [pow_one,pow_zero,mul_one,one_mul] using!
      (frame_mem (d:=1) (w:=2) (a:=0) (b:=0) (c:=1) (by decide) (by decide))
theorem Fibre.stable (hf : Fibre J f) (he : f (MvPolynomial.X 3)^p = f (MvPolynomial.X 4))
    (h : lifted f (d+1) (w+2) ≤ lifted f d w) :
    lifted f d w = ⊤ := by
  let v := ![f (MvPolynomial.X 0),f (MvPolynomial.X 1),f (MvPolynomial.X 2),f (MvPolynomial.X 4)]
  let g := MvPolynomial.aeval (R:=Generic 1) v
  have hh (q : MvPolynomial (Fin 4) (Generic 1)) : g q ∈ lifted f d w := by
    induction q using MvPolynomial.induction_on with
    | C c =>
      rw [show MvPolynomial.C c = algebraMap (Generic 1) _ c from rfl,g.commutes,
        Algebra.algebraMap_eq_smul_one]
      exact smul_mem _ _ (lifted_unit f d w)
    | add q u hq hu =>
      rw [map_add];exact add_mem hq hu
    | mul_X q i hq =>
      rw [map_mul,show g (MvPolynomial.X i) = v i from MvPolynomial.aeval_X v i]
      fin_cases i
      · exact h (lifted_mul f d w (mul_mem_mul hq (lifted_var f 0)))
      · exact h (lifted_mul f d w (mul_mem_mul hq (lifted_var f 1)))
      · exact h (lifted_mul f d w (mul_mem_mul hq (lifted_var f 2)))
      · change g q * f (MvPolynomial.X 4) ∈ _
        rw [← he,hf.seed,← map_pow,mul_comm,← Algebra.smul_def]
        exact smul_mem _ _ hq
  apply top_unique
  intro x _
  obtain ⟨q,rfl⟩ := hf.full x
  exact hh q
variable [Module.Finite (Generic 1) E]
theorem Fibre.fill (hf : Fibre J f) (he : f (MvPolynomial.X 3)^p = f (MvPolynomial.X 4))
    (h : finrank (Generic 1) E ≤ finrank (Generic 1) (lifted f d w) + r) :
    lifted f (d+r) (w+2*r) = ⊤ := by
  induction r generalizing d w with
  | zero =>
    rw [Nat.add_zero] at h
    rw [Nat.add_zero,Nat.mul_zero,Nat.add_zero]
    apply Submodule.eq_of_le_of_finrank_eq le_top
    rw [finrank_top]
    exact le_antisymm (Submodule.finrank_le _) h
  | succ r ih =>
    rcases (lifted_order (f:=f) (d:=d) (w:=w) (d':=d+1) (w':=w+2) (by omega) (by omega)).lt_or_eq with
      ht|ht
    · have hr := Submodule.finrank_lt_finrank_of_lt ht
      rw [show d+r.succ = (d+1)+r by omega,show w+2*r.succ = (w+2)+2*r by omega]
      exact ih (by omega)
    apply top_unique
    exact (hf.stable he ht.ge).ge.trans (lifted_order (by omega) (by omega))
end Iris71.Geo
end
end

/- IrisGeoJet -/
section
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Atlas71.Multi Koala73.Geometry Iris71.Physical
open MvPolynomial (aeval)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Koala7014.Bezout4Cap (Cap4 Chamber4)
open Koala7014.IsolatedJet22J (lamMode1 Kcost1)
variable {J : Ideal R} {E : Type} [Field E] [Algebra Ω E]
variable {f : R →ₐ[Ω] E} {w : K} {G : Decoders} {Γ t : Finset K} {h : ℕ}
theorem frame_value (f : R →ₐ[Ω] E) (s : Cap4) (m : Fin 3 →₀ ℕ)
    (hm : m ∈ Quartz71.Census.Slice s) :
    Physical.value (jet f (pick s)) m ∈ (frame s.1 s.2.2.2).map f.toLinearMap := by
  obtain ⟨h₂,h₁,hi,hd⟩ := hm
  refine ⟨_,frame_mem hd hi,?_⟩
  rw [AlgHom.toLinearMap_apply,map_mul,map_mul,map_pow,map_pow,map_pow,Physical.value]
  have hv : jet f (pick s) 1 ^ m 1 = f (MvPolynomial.X 1) ^ m 1 := by
    by_cases hh : 1 ≤ s.2.1
    · simp [jet,pick,hh]
    · rw [show m 1 = 0 from by omega,pow_zero,pow_zero]
  have hw : jet f (pick s) 2 ^ m 2 = f (MvPolynomial.X 2) ^ m 2 := by
    by_cases hh : 1 ≤ s.2.2.1
    · simp [jet,pick,hh]
    · rw [show m 2 = 0 from by omega,pow_zero,pow_zero]
  rw [hv,hw]
  rfl
theorem value_le (hd : dim J ≤ 1) : mixed J [U] ≤ lineH J := by
  have hl : U ≤ frame 1 0 := by
    apply Submodule.span_le.mpr
    rintro _ (rfl|h)
    · exact (frame_good ..).1
    · rw [Set.mem_singleton_iff] at h
      rw [h]
      change MvPolynomial.X 0 ∈ frame 1 0
      simpa only [pow_one,pow_zero,mul_one] using
        (frame_mem (d:=1) (w:=0) (a:=1) (b:=0) (c:=0) (by decide) (by decide))
  have hh := mixed_mono (l:=[]) (by simp [ProperList]) hd (varied_good _) (frame_good ..) hl
  exact hh.trans (by simpa using frame_degree (d:=1) (w:=0) (q:=1) hd (by decide) (by decide))
variable [Algebra (Generic 1) E] [IsScalarTower Ω (Generic 1) E] [Module.Finite (Generic 1) E]
theorem Fibre.direct (hf : Fibre J f) (hd : dim J ≤ 1) (hu : Nonconstant J 0)
    (hz : On G w J Γ) (p : Packet G w t h) (hl : 980 ≤ h) (hh : h ≤ 5433) (hΓ : Γ ⊆ t)
    (hn : lineN J < p7000) {s : Cap4} (hch : Chamber4 s) (hp : 1 ≤ s.1)
    (heps : 1000 * lamMode1 178363 (131071 + h) s < 129*p7000) {q : ℕ}
    (hD : s.1 ≤ q) (hW : 88024*s.2.2.2 ≤ 28896*q)
    (hspan : ∀ p, aeval (R:=Generic 1) (jet f (pick s)) p ∈
      space (Generic 1) (jet f (pick s)) (Quartz71.Census.Slice s)) :
    (10000 : ℚ)*Γ.card ≤ (Kcost1 178363 (131071 + h) s : ℚ)*(q*lineH J) :=
  (hf.jet_price hd hu hz p hl hh hΓ hn hch hp heps (frame_good ..) (frame_value f s) hspan).trans
    (mul_le_mul_of_nonneg_left (frame_degree hd hD hW) (Nat.cast_nonneg _))
end Iris71.Geo
end
end

/- IrisSpecialSlice -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Physical
open Koala7014.Bezout4Cap (Cap4 Chamber4)
def caps (d w : ℕ) : Cap4 := (d,w,w/2,w)
variable {d w : ℕ}
variable {E : Type} [Field E] [Algebra Ω E] [Algebra (Generic 1) E]
variable [IsScalarTower Ω (Generic 1) E] {f : R →ₐ[Ω] E}
theorem caps_chamber (h : w ≤ d) : Chamber4 (caps d w) := by
  simp only [Chamber4,caps]
  omega
theorem junior (m : Fin 5 →₀ ℕ) (hm : m ∈ box slots d w ![0,0]) :
    m = Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) + Finsupp.single 2 (m 2) := by
  have h₃ : m 3 = 0 := Nat.eq_zero_of_le_zero (hm.2.2 0)
  have h₄ : m 4 = 0 := Nat.eq_zero_of_le_zero (hm.2.2 1)
  ext i
  fin_cases i <;> simp [h₃,h₄]
theorem cap_monomial (f : R →ₐ[Ω] E) (m : Fin 5 →₀ ℕ) (hm : m ∈ box slots d w ![0,0]) :
    f (MvPolynomial.monomial m 1) ∈
      value (jet f (pick (caps d w))) '' Quartz71.Census.Slice (caps d w) := by
  let a := m 0
  let b := m 1
  let c := m 2
  let u : Fin 3 →₀ ℕ := Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c
  have hd : a+b+c ≤ d := hm.1
  have hw : b+2*c ≤ w := hm.2.1
  have he : MvPolynomial.monomial m (1:Ω) =
      (MvPolynomial.X 0:R)^a * MvPolynomial.X 1^b * MvPolynomial.X 2^c := by
    rw [MvPolynomial.X_pow_eq_monomial,MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.X_pow_eq_monomial,MvPolynomial.monomial_mul_monomial,
      MvPolynomial.monomial_mul_monomial,one_mul,one_mul]
    exact congrArg (fun m => MvPolynomial.monomial m (1:Ω)) (junior m hm)
  refine ⟨u,?_,?_⟩
  · change u 2 ≤ w/2 ∧ u 1+u 2 ≤ w ∧ u 1+2*u 2 ≤ w ∧ u 0+u 1+u 2 ≤ d
    simp [u]
    omega
  rw [he,map_mul,map_mul,map_pow,map_pow,map_pow,value]
  have hv : jet f (pick (caps d w)) 1 ^ b = f (MvPolynomial.X 1) ^ b := by
    by_cases hh : 1 ≤ w
    · simp [jet,pick,caps,hh]
    · rw [show b = 0 from by omega,pow_zero,pow_zero]
  have hw' : jet f (pick (caps d w)) 2 ^ c = f (MvPolynomial.X 2) ^ c := by
    by_cases hh : 1 ≤ w/2
    · simp [jet,pick,caps,hh]
    · rw [show c = 0 from by omega,pow_zero,pow_zero]
  rw [show u 0 = a by simp [u],show u 1 = b by simp [u],show u 2 = c by simp [u],hv,hw']
  rfl
theorem lifted_le (f : R →ₐ[Ω] E) (d w : ℕ) :
    lifted f d w ≤ space (Generic 1) (jet f (pick (caps d w))) (Quartz71.Census.Slice (caps d w)) := by
  rw [lifted,frame,boxSpace,MvPolynomial.restrictSupport_eq_span,change_span]
  apply span_mono
  rintro _ ⟨_,⟨m,hm,rfl⟩,rfl⟩
  exact cap_monomial f _ hm
end Iris71.Geo
end
end

/- IrisSpecialMixed -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height
variable {C J : Ideal R} {d w r p : ℕ} {D : ℚ} {l : List System}
theorem mixed_frame (hl : ProperList l) (hd : dim J ≤ l.length+1)
    (hD : (d:ℚ) ≤ D) (hw : 88024*(w:ℚ) ≤ 28896*D) :
    mixed J (frame d w :: l) ≤ D * (mixed J («Y» :: l) / 88024) := by
  have hy : Good «Y» := box_good ..
  have hn := mixed_nonneg (hl.cons hy) hd
  have hh (n m : ℕ) (h₁ : n*d ≤ m*88024) (h₂ : n*w ≤ m*28896) :
      n*mixed J (frame d w :: l) ≤ m*mixed J («Y» :: l) := by
    have ht := mixed_mono hl hd ((frame_good d w).pow n) (hy.pow m) (frame_power h₁ h₂)
    rw [mixed_pow hl hd (frame_good d w),mixed_pow hl hd hy] at ht
    exact ht
  rcases le_total (88024*w) (28896*d) with h|h
  · have he := hh 88024 d (by omega) (by omega)
    norm_num at he
    linarith only [he,mul_le_mul_of_nonneg_right hD hn]
  · have he := hh 28896 w (by omega) (by omega)
    norm_num at he
    linarith only [he,mul_le_mul_of_nonneg_right hw hn]
theorem mixed_frame_line (hd : dim J ≤ 1)
    (hD : (d:ℚ) ≤ D) (hw : 88024*(w:ℚ) ≤ 28896*D) :
    mixed J [frame d w] ≤ D*lineH J :=
  mixed_frame (l:=[]) (by simp [ProperList]) hd hD hw
theorem mixed_frame_surface (hd : dim C ≤ 2)
    (hD : (d:ℚ) ≤ D) (hw : 88024*(w:ℚ) ≤ 28896*D) :
    mixed C [T,frame d w] ≤ D*surfaceJ C := by
  have hl : ProperList [T] := by simpa [ProperList] using (show Good T from box_good ..)
  rw [← mixed_perm (hl.cons (frame_good d w)) hd (List.Perm.swap _ _ _)]
  exact mixed_frame hl hd hD hw
variable {E₀ : Type} [Field E₀] [Algebra Ω E₀] [Algebra (Generic 2) E₀]
variable [IsScalarTower Ω (Generic 2) E₀] {f₀ : R →ₐ[Ω] E₀}
variable {E : Type} [Field E] [Algebra Ω E] [Algebra (Generic 1) E]
variable [IsScalarTower Ω (Generic 1) E] [Module.Finite (Generic 1) E] {f : R →ₐ[Ω] E}
theorem Fibre2.padded (hf₀ : Fibre2 C f₀) {δ : ℚ} (hδ : δ = 101/100 ∨ (δ = 1 ∧ D ≤ 600)) (hC : C.IsPrime) (hd : dim C = 2)
    (hi : seedIdeal C = ⊥) (hz : span (Generic 2) (f₀ '' (frame d w : Set R)) = ⊤)
    (hD : (d:ℚ) ≤ D) (hw : 88024*(w:ℚ) ≤ 28896*D) (hH : surfaceJ C ≤ 3490000)
    (hf : Fibre J f) (hJ : J.IsPrime) (hdJ : dim J = 1)
    (hs : Nonconstant J 3) (hl : C ≤ J)
    (he : f (MvPolynomial.X 3)^p7000 = f (MvPolynomial.X 4)) :
    ∃ d' w' : ℕ, d ≤ d' ∧ (d':ℚ) ≤ δ*D ∧ 88024*(w':ℚ) ≤ 28896*(δ*D) ∧
      lifted f d' w' = ⊤ := by
  have h := hf₀.graph_bound hC hd hi (frame_good ..) hz hf hJ hdJ hs hl (by decide) he
  let n := finrank (Generic 1) E
  let m := finrank (Generic 1) (lifted f d w)
  let r := n-m
  have hm : m ≤ n := Submodule.finrank_le _
  have h₀ := (Nat.cast_nonneg d).trans hD
  have hr : 2130706433*(r:ℚ) ≤ D*3490000 := by
    have h₁ := (mixed_frame_surface hd.le hD hw).trans (mul_le_mul_of_nonneg_left hH h₀)
    change (↑p7000:ℚ)*n ≤ ↑p7000*m + mixed C [T,frame d w] at h
    norm_num [p7000] at h
    rw [show r = n-m from rfl,Nat.cast_sub hm]
    linarith only [h,h₁]
  rcases hδ with rfl | ⟨rfl,hd₀⟩
  · refine ⟨d+r,w+2*r,Nat.le_add_right _ _,?_,?_,hf.fill he (by change n ≤ m+(n-m); omega)⟩
    · push_cast
      linarith only [hr,hD,h₀]
    · push_cast
      linarith only [hr,hw,h₀]
  · have hz₀ : (r:ℚ) < 1 := by linarith only [hr,hd₀]
    have hz₁ : r < 1 := by exact_mod_cast hz₀
    refine ⟨d,w,le_rfl,by simpa using hD,by simpa using hw,?_⟩
    have hn : n ≤ m+0 := by unfold r at hz₁;omega
    simpa using hf.fill he hn
end Iris71.Geo
end
end

/- IrisPriceJet -/
section
set_option maxHeartbeats 1450000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Physical Iris71.Dual
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Koala7014.Bezout4Cap (Cap4 Chamber4)
open Koala7014.IsolatedJet22J (lamMode1 Kcost1)
structure Tuning (P : Phase) (h : ℕ) : Prop where
  low : 980 ≤ h
  high : h ≤ 5433
  value : 9920+h ≤ P.L₀
  jet : 88024*(9920+h)+122920*28896 ≤ 88024*P.L
  doubled : 2*(131071+h) ≤ P.L₂
variable {P : Phase} {h : ℕ} {d w : ℕ} {D x : ℚ}
theorem tuning_first (hl : 980 ≤ h) (hh : h ≤ 1514) : Tuning Dual.first h := by
  constructor <;> (try simp only [Dual.first]) <;> omega
theorem tuning_second (hl : 1515 ≤ h) (hh : h ≤ 5433) : Tuning Dual.second h := by
  constructor <;> (try simp only [Dual.second]) <;> omega
theorem Tuning.jet_lam (ht : Tuning P h) {s : Cap4} (hs : s.2.1 ≤ s.1)
    (hd : (s.1:ℚ) ≤ D) (hw : 88024*(s.2.1:ℚ) ≤ 28896*D) :
    (lamMode1 178363 (131071+h) s : ℚ) ≤ max 18720360 (P.L*D) := by
  apply (Koala7014.IsolatedJet22J.lam_scale hs ht.low ht.high).trans
  apply max_le_max le_rfl
  have hn := (Nat.cast_nonneg _).trans hd
  have hk : 88024*(9920+(h:ℚ))+122920*28896 ≤ 88024*P.L := by exact_mod_cast ht.jet
  linarith only [mul_le_mul_of_nonneg_right hk hn,
    mul_le_mul_of_nonneg_left hd (show (0:ℚ) ≤ 9920+h by positivity),hw]
variable {J : Ideal R} {E : Type} [Field E] [Algebra Ω E] [Algebra (Generic 1) E]
variable [IsScalarTower Ω (Generic 1) E] [Module.Finite (Generic 1) E]
variable {f : R →ₐ[Ω] E} {b : K} {G : Decoders} {Γ t : Finset K}
theorem Fibre.weighted (hf : Fibre J f) (hd : dim J ≤ 1) (hu : Nonconstant J 0)
    (hz : On G b J Γ) (p : Packet G b t h) (ht : Tuning P h) (hΓ : Γ ⊆ t)
    (hn : lineN J < p7000) {s : Cap4} (hch : Chamber4 s) (hp : 1 ≤ s.1)
    (hx : (lamMode1 178363 (131071+h) s:ℚ) ≤ max 18720360 x) {W : System} (hW : Good W)
    (hw : ∀ m ∈ Quartz71.Census.Slice s, Physical.value (jet f (pick s)) m ∈ W.map f.toLinearMap)
    (hspan : ∀ q, MvPolynomial.aeval (R:=Generic 1) (jet f (pick s)) q ∈
      space (Generic 1) (jet f (pick s)) (Quartz71.Census.Slice s)) :
    reciprocal x * Γ.card ≤ mixed J [W] := by
  have h₀ := mixed_nonneg (I:=J) (l:=[W]) (by simpa [ProperList] using hW) hd
  rcases (reciprocal_nn x).eq_or_lt with he|he
  · rw [← he,zero_mul];exact h₀
  rcases le_max_iff.mp hx with hx|hx
  · have hl : lamMode1 178363 (131071+h) s ≤ 18720360 := by exact_mod_cast hx
    obtain ⟨hl,hk⟩ := Quartz71.Curve.cost_low hl
    have hh := hf.jet_price hd hu hz p ht.low ht.high hΓ hn hch hp hl hW hw hspan
    have hg : (Kcost1 178363 (131071+h) s : ℚ) ≤ 89000 := by exact_mod_cast hk
    have hc : reciprocal x ≤ 10/89 := min_le_left _ _
    linarith only [mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_right hg h₀)) he.le,
      mul_le_mul_of_nonneg_right hc h₀]
  have hh := hf.jet_price hd hu hz p ht.low ht.high hΓ hn hch hp (active_lam hx he) hW hw hspan
  have hc := reciprocal_cost hx he
  linarith only [mul_le_mul_of_nonneg_left hh he.le,mul_le_mul_of_nonneg_right hc h₀]
theorem Fibre.full_price (hf : Fibre J f) (hd : dim J ≤ 1) (hu : Nonconstant J 0)
    (hz : On G b J Γ) (p : Packet G b t h) (ht : Tuning P h) (hΓ : Γ ⊆ t)
    (hn : lineN J < p7000) (hp : 1 ≤ d) (hD : (d:ℚ) ≤ D) (hw : 88024*(w:ℚ) ≤ 28896*D)
    (hspan : lifted f d w = ⊤) :
    reciprocal (P.L*D) * Γ.card ≤ D*lineH J := by
  have h₀ := (Nat.cast_nonneg _).trans hD
  let n := max d w
  have hx : (n:ℚ) ≤ D := by
    rw [show n = max d w from rfl,Nat.cast_max]
    exact max_le hD (by linarith only [hw,h₀])
  have hs : lifted f n w = ⊤ :=
    top_unique (hspan.ge.trans (lifted_order (le_max_left _ _) le_rfl))
  apply le_trans _ (mixed_frame_line hd hx hw)
  have hh : Chamber4 (caps n w) := caps_chamber (le_max_right _ _)
  apply hf.weighted hd hu hz p ht hΓ hn hh (hp.trans (le_max_left _ _))
    (ht.jet_lam hh.2.1 hx hw) (frame_good n w) (frame_value f (caps n w))
  intro q
  exact lifted_le f n w (hs.ge mem_top)
end Iris71.Geo
end
end

/- IrisGeoDispatch -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {C J : Ideal R} {u : R} {n h : ℕ} {L : List (Ideal R)}
variable {b : K} {G : Decoders} {Γ t : Finset K}
def atPrime (G : Decoders) (b : K) (J : Ideal R) (z : K) : Prop :=
  ∀ a ∈ J, MvPolynomial.aeval (point G b z) a = 0
def taken (G : Decoders) (b : K) (Γ : Finset K) (J : Ideal R) :=
  Γ.filter (atPrime G b J)
theorem taken_sub (G : Decoders) (b : K) (Γ : Finset K) (J : Ideal R) :
    taken G b Γ J ⊆ Γ := Finset.filter_subset _ _
theorem taken_on (G : Decoders) (b : K) (Γ : Finset K) (J : Ideal R) :
    On G b J (taken G b Γ J) := fun _ hz => (Finset.mem_filter.mp hz).2
theorem div_hit (hd : Divisor C u n L) (hp : C.IsPrime) (he : dim C = n+1)
    (hu : u ∉ C) (hj : J.IsPrime) (hc : C ≤ J) (hx : u ∈ J) :
    ∃ A ∈ L, A ≤ J := by
  have h₁ : C ⊔ Ideal.span {u} ≤ J := sup_le hc (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx))
  obtain ⟨A,hA,hj'⟩ := Ideal.exists_minimalPrimes_le h₁
  have h₂ : dim A+1 = dim C := MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one hu hA
  exact ⟨A,hd.full A hA.isPrime (le_sup_left.trans hA.le)
    (hA.le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self u))) (by omega),hj'⟩
theorem list_count {ι : Type} {s : List ι} {f : ι → Finset K} {price : ι → ℚ}
    (hc : ∀ z ∈ Γ, ∃ a ∈ s, z ∈ f a) {x : ℚ} (hx : 0 ≤ x)
    (h : ∀ a ∈ s, x*(f a).card ≤ price a) :
    x*Γ.card ≤ (s.map price).sum := by
  induction s generalizing Γ with
  | nil =>
    have he : Γ = ∅ := Finset.eq_empty_of_forall_notMem (by intro z hz;simpa using hc z hz)
    simp [he]
  | cons a s ih =>
    have hh := h a (by simp)
    have ht := ih (Γ:=Γ \ f a) (by
      intro z hz
      obtain ⟨hz,hz'⟩ := Finset.mem_sdiff.mp hz
      obtain ⟨i,hi,hzi⟩ := hc z hz
      rcases List.mem_cons.mp hi with rfl|hi
      · exact (hz' hzi).elim
      exact ⟨i,hi,hzi⟩) (fun i hi => h _ (List.mem_cons_of_mem _ hi))
    have he : (Γ.card:ℚ) ≤ (f a).card + ((Γ \ f a).card:ℚ) := by
      have hm := Finset.card_le_card (show Γ ⊆ f a ∪ (Γ \ f a) by
        intro z hz; by_cases hf : z ∈ f a <;> simp [hf,hz])
      exact_mod_cast hm.trans (Finset.card_union_le _ _)
    rw [List.map_cons,List.sum_cons]
    linarith only [mul_le_mul_of_nonneg_left he hx,hh,ht]
theorem div_sum (hd : Divisor C u n L) (hp : C.IsPrime) (he : dim C = n+1)
    (hu : u ∉ C) (hg : On G b C Γ) (hz : ∀ z ∈ Γ, MvPolynomial.aeval (point G b z) u = 0)
    {x : ℚ} (hx : 0 ≤ x) {price : Ideal R → ℚ}
    (h : ∀ J ∈ L, ∀ Γ' ⊆ Γ, On G b J Γ' → x*(Γ' : Finset K).card ≤ price J) :
    x*Γ.card ≤ (L.map price).sum := by
  apply list_count (f:=taken G b Γ) _ hx (fun J hj => h J hj _ (taken_sub ..) (taken_on G b Γ J))
  intro z hzg
  let e := MvPolynomial.aeval (R:=Ω) (point G b z)
  obtain ⟨A,ha,ha'⟩ := div_hit hd hp he hu (RingHom.ker_isPrime e) (fun _ hy => hg z hzg _ hy) (hz z hzg)
  exact ⟨A,ha,Finset.mem_filter.mpr ⟨hzg,fun a hm => ha' hm⟩⟩
end Iris71.Geo
end
end

/- IrisSeedRank -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Height
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Parameter
open MvPolynomial («X» aeval)
variable {D E Ω ι : Type} [Field D] [Field E] [Field Ω] [Algebra D E]
theorem rank_single [Module.Finite D E] (α : E) :
    finrank D (aeval (R:=D) ![0,α,0]).range ≤ (minpoly D α).natDegree := by
  let A := IntermediateField.adjoin D ({α} : Set E)
  let B := (aeval (R:=D) ![0,α,0]).range
  have he : B ≤ A.toSubalgebra := by
    change (aeval (R:=D) ![0,α,0]).range ≤ _
    rw [← Algebra.adjoin_range_eq_range_aeval]
    apply Algebra.adjoin_le
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact zero_mem _
    · exact IntermediateField.subset_adjoin D _ (by simp)
    · exact zero_mem _
  rw [← IntermediateField.adjoin.finrank (IsIntegral.of_finite D α)]
  exact Submodule.finrank_mono (show B.toSubmodule ≤ A.toSubalgebra.toSubmodule from he)
variable [Infinite Ω] [Algebra Ω E] [Algebra (FieldOf Ω) E]
variable [IsScalarTower Ω (FieldOf Ω) E] [Module.Finite (FieldOf Ω) E]
variable {v : Fin 4 → E} {α : E} {w : Ω}
theorem seed_projection (hv : v = ![0,α,0,src E w])
    (hd : dim (RingHom.ker (aeval (R:=Ω) v)) ≤ 1) :
    mixed (RingHom.ker (aeval (R:=Ω) v)) [varied Ω («X» 3 : MvPolynomial (Fin 4) Ω)] ≤
      (minpoly (FieldOf Ω) α).natDegree := by
  rw [degree_shifted (y:=![0,α,0]) w hv hd]
  exact Nat.cast_le.mpr (rank_single α)
theorem graph_cut {J : Ideal (MvPolynomial (Fin 4) Ω)} {z : ι → Fin 4 → Ω} {u : Finset ι}
    {d : ℕ} (hp : J.IsPrime) (hd : dim J ≤ 1)
    (hi : Function.Injective z) (hu : ∀ i ∈ u, ∀ f ∈ J, aeval (z i) f = 0)
    (hz : ∀ i ∈ u, z i 1 = z i 3 ^ d)
    (hn : «X» 1 - «X» 3 ^ d ∉ J) :
    (u.card : ℚ) ≤ mixed J [varied Ω («X» 1)] + d * mixed J [varied Ω («X» 3)] := by
  let U := varied Ω («X» 1 : MvPolynomial (Fin 4) Ω)
  let S := varied Ω («X» 3 : MvPolynomial (Fin 4) Ω)
  have hU : Good U := varied_good _
  have hS : Good S := varied_good _
  have hx : «X» 1 - «X» 3 ^ d ∈ U*S^d := by
    apply sub_mem
    · have h₁ : «X» 1 ∈ U := subset_span (by simp)
      simpa only [mul_one] using mul_mem_mul h₁ (hS.pow d).1
    · have h₃ : «X» 3 ∈ S := subset_span (by simp)
      simpa only [one_mul] using mul_mem_mul hU.1 (S.pow_mem_pow h₃ d)
  have hh := point_cut hp hd (hU.mul (hS.pow d)) hn hx hi hu (fun i hi => by
    rw [map_sub,map_pow,MvPolynomial.aeval_X,MvPolynomial.aeval_X,hz i hi,sub_self])
  have hl : ProperList ([] : List (Submodule Ω (MvPolynomial (Fin 4) Ω))) := by simp [ProperList]
  rw [mixed_mul hl hd hU (hS.pow d),mixed_pow hl hd hS] at hh
  exact hh
end Iris71.Height
end
end
end UnitSky017
