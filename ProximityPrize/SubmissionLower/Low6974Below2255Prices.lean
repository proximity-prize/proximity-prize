import ProximityPrize.SubmissionLower.Low6974Below2255Shared

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 200000

/-!
# Low-Window Contracted, Physical, and Shared Prices for `A = 179,691`, `M.overhead ≤ 2255`

Provides:
1. `CutInput2255`: identical to `Low6969GeometryCut.CutInput` except with `TrueWeightLE Q 539235879`
   (still satisfying `2 * 539235879 + 3 < K1.p`), giving `price_of_witness_floor_2255`
   (`Γ.card ≤ contractedPrice (shape f) h l active`) uniformly for BOTH Case A and Case B!
2. `cover_counts_2255`, `cover_counts_precise_2255`, `exists_polynomial_2255`, and
   `shared_price_2255` for Case A (`ProperCut f Γ s l`), substituting `Messages2255` and
   `Low2255Base.bank_layers_2255`.
-/

namespace Koala6974.Low2255Prices

noncomputable section

open Polynomial Finset MvPolynomial
open P3 (I K node)
open K1_13 (Geom Row Shape shape InBox OrderAt atJet extend embed indexDegree OnFactor chart
  ceilDiv mixed32)
open K1_13_6 (GeoJets GeoField GenericField Pieces CurveSections SurfaceSections HighMark
  CanonicalChart toGeneric separant intersectionIdeal cycleLength divisorIdeal markIdeal Invariant)
open K1_13_6_1 (HasMark anchorBox DerivativeWeight CurveOnFactor sectionDegree mark_surface
  mark_curve mem_markIdeal tangentCut orderAt_vanishes tangentCut_vanishes)
open K1_13_6_1_3 (tangent_box anchor_fits derivative_fits)
open K1_13_6_1_2 (VanishesTo pair_height multiOrder hassePartial)
open K1_13_6_2 (JetPoint actualPoint actualPoint_injective Demand maximal_demand)
open K1_13_6_2_4 (oldEmbedding)
open Low6969Prices (ActiveFits TrueWeightLE primaryBox primaryCutoff physicalDegree
  taylorLength tiltedFits tiltedSurface physicalPrice physicalPriceOld physicalPriceTilted
  physicalPriceActive ProperCut layerNeed)
open Low6969GeometryCut (MixedMark ContinuedMark MixedBound chargedPrice auxCurves32
  auxPoints32 membershipDegree membershipTest nextTest highMark_cases le_ceil
  price_formula_old price_formula_tilted price_formula_active)
open Low6969GeometryCut_2 (Branch branch_of_mixed budget4 budget5)
open Koala6974.Low2255Base (Messages2255 SmallFactor74 CutInput2255 ProperCut74 anchorCutoff74 weightCutoff74
  scaleDen scaleNum pieces_curve_capacity_scaled pieces_curve_capacity_integral
  pieces_surface_capacity bank_layers_2255 scale_le_of_le scale_ceilDiv)
open Koala6974.Low2255Geo.Cut1 (recover_curve_74)
open Koala6974.Low2255Geo.Cut2 (chart4_74)
open Koala6974.Low2255Geo.Cut21 (h5chart_74)
open Koala6974.Low2255Geo.Cut22 (h4budget_74)
open Koala6974.Low2255Geo.Cut23 (of_children_74)
open Koala6974.Low2255Geo.Cut3 (cutCycle_74)
open Koala6974.Low2255Geo.ActiveCycle74 (bound_74)
open Low6969RetainedCut (residualBox cutPrice fourSurface chamberHull hull_includes hull_valid
  contractedPrice residual_box)
open scoped BigOperators Polynomial ENat

/-- Helper to widen `Low6969Prices.TrueWeightLE Q primaryCutoff` to `weightCutoff74`. -/
private theorem weight70_to_74 {Q : Row 4} (hw : TrueWeightLE Q primaryCutoff) :
    TrueWeightLE Q weightCutoff74 :=
  fun m hm => (hw m hm).trans (by decide : primaryCutoff ≤ weightCutoff74)

/-! ### Polymorphic divided cut (`TrueWeightLE Q B` for any `B`) -/

section DividedCut
open P0_9_3_2 (translateTop topHasse topHasse_zero topHasse_coeff source_support sum_add_top
  total_add_top apply_add_top erase_top_add topHasse_order exact_hasse_not_dvd)
open KoalaRetainedCut (orderAt_off_quotient)

private theorem weight_of_factor_gen {P G : Row 4} {D : ℕ} (hP : P ≠ 0) (hG : G ∣ P)
    (hw : TrueWeightLE P D) : TrueWeightLE G D := by
  let e := MvPolynomial.optionEquivRight Geom (Fin 4)
  have hd := map_dvd e.symm.toRingHom hG
  have hn : e.symm P ≠ 0 := fun h => hP (e.symm.injective (h.trans (map_zero _).symm))
  exact (LowProfile6969.trueWeight_iff G).mpr <|
    (weightedTotalDegree_le_of_dvd _ hd hn).trans ((LowProfile6969.trueWeight_iff P).mp hw)

private theorem topHasse_bounds_gen (box : Shape) (T a : ℕ) (P : Row 4)
    (hb : InBox (shape P) box) (hw : TrueWeightLE P T) :
    InBox (shape (topHasse a P)) box ∧ TrueWeightLE (topHasse a P) T := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · change (topHasse a P).totalDegree ≤ box.b
    apply Finset.sup_le
    intro m hm
    have hp := (MvPolynomial.le_totalDegree (source_support hm)).trans hb.1
    rw [total_add_top] at hp
    exact (Nat.le_add_right _ _).trans hp
  · change indexDegree (topHasse a P) ≤ box.j
    apply Finset.sup_le
    intro m hm
    have hp := (Finset.le_sup (f := fun u : Fin 4 →₀ ℕ => u.sum (fun i k => i.val * k))
      (source_support hm)).trans hb.2.1
    rw [sum_add_top Fin.val] at hp
    exact (Nat.le_add_right _ _).trans hp
  · change (topHasse a P).degreeOf 3 ≤ box.t
    apply MvPolynomial.degreeOf_le_iff.mpr
    intro m hm
    have hp := (MvPolynomial.le_degreeOf_of_mem_support 3 (source_support hm)).trans hb.2.2
    rw [apply_add_top] at hp
    exact (Nat.le_add_right _ _).trans hp
  · intro m hm
    have hp := hw _ (source_support hm)
    rw [sum_add_top (fun i => physicalDegree - i.val)] at hp
    rw [topHasse_coeff]
    have hc := Polynomial.natDegree_mul_le
      (p := (↑((m 3 + a).choose a) : Polynomial Geom)) (q := P.coeff (m + Finsupp.single 3 a))
    rw [Polynomial.natDegree_natCast, zero_add] at hc
    exact (Nat.add_le_add_right hc _).trans ((Nat.add_le_add_left (Nat.le_add_right _ _) _).trans hp)

private theorem topHasse_one_not_dvd_gen (f : Row 4) (hf : Irreducible f)
    (hpos : 0 < f.degreeOf 3) (hsmall : f.degreeOf 3 < K1.p) : ¬ f ∣ topHasse 1 f := by
  classical
  have hdeg : (topHasse 1 f).degreeOf 3 ≤ f.degreeOf 3 - 1 := by
    apply MvPolynomial.degreeOf_le_iff.mpr
    intro m hm
    have h := MvPolynomial.le_degreeOf_of_mem_support 3 (source_support hm)
    rw [apply_add_top] at h
    omega
  have hnz : topHasse 1 f ≠ 0 := by
    have hsup : 0 < f.support.sup (fun m => m (3 : Fin 4)) := by
      rwa [← MvPolynomial.degreeOf_eq_sup]
    obtain ⟨u, hu, htop⟩ := (Finset.le_sup_iff hsup).mp (le_refl _)
    rw [← MvPolynomial.degreeOf_eq_sup] at htop
    have hupos : 0 < u 3 := hpos.trans_le htop
    have hult : u 3 < K1.p := (MvPolynomial.le_degreeOf_of_mem_support 3 hu).trans_lt hsmall
    let m := u.erase 3 + Finsupp.single 3 (u 3 - 1)
    have hsum : m + Finsupp.single 3 1 = u := by
      dsimp [m]
      rw [add_assoc, ← Finsupp.single_add, Nat.sub_add_cancel hupos, erase_top_add]
    have hm : m 3 + 1 = u 3 := by
      rw [← apply_add_top, hsum]
    have hc : (↑(u 3) : Polynomial Geom) ≠ 0 := by
      have : CharP Geom K1.p := charP_of_injective_ringHom (RingHom.injective embed) K1.p
      intro hz
      have hz' : (↑(u 3) : Geom) = 0 := by
        simpa only [map_natCast, map_zero] using congrArg (Polynomial.evalRingHom (0 : Geom)) hz
      exact (not_le_of_gt hult)
        (Nat.le_of_dvd hupos ((CharP.cast_eq_zero_iff Geom K1.p _).mp hz'))
    have hcoeff : (topHasse 1 f).coeff m ≠ 0 := by
      rw [topHasse_coeff, hm, hsum, Nat.choose_one_right]
      exact mul_ne_zero hc (MvPolynomial.mem_support_iff.mp hu)
    intro hz
    exact hcoeff (by rw [hz]; rfl)
  rintro ⟨g, hg⟩
  have hg0 : g ≠ 0 := by
    intro h
    exact hnz (by rw [hg, h, mul_zero])
  have h := MvPolynomial.degreeOf_mul_eq (n := (3 : Fin 4)) hf.ne_zero hg0
  rw [hg, h] at hdeg
  omega

theorem exists_divided_cut_gen {P H f : Row 4} {k a l A B : ℕ} (hP : P ≠ 0) (hH : H ≠ 0)
    (hf : Irreducible f) (htop : 0 < f.degreeOf 3) (hchar : f.degreeOf 3 < K1.p)
    (hc : IsRelPrime f H) (hl : l ≤ k - a)
    (hb : InBox (shape P) primaryBox) (hw : TrueWeightLE P B)
    (hactive : ActiveFits P A) (divH : H ^ k ∣ P) (divF : f ^ a ∣ P) (exactF : ¬ f ^ (a + 1) ∣ P) :
    ∃ Q : Row 4, (¬ f ∣ Q) ∧ InBox (shape Q) (residualBox (shape H) l) ∧
      TrueWeightLE Q B ∧ ActiveFits Q A ∧
      ∀ S : Polynomial Geom, atJet H S ≠ 0 → OrderAt P S k → OrderAt Q S l := by
  obtain ⟨G, rfl⟩ := divH
  have hn : G ≠ 0 := right_ne_zero_of_mul hP
  have hGb := residual_box (hl.trans (Nat.sub_le k a)) hH hn hb
  have hGw := weight_of_factor_gen hP (dvd_mul_left G (H ^ k)) hw
  have hdiv : f ^ a ∣ G := hc.pow.dvd_of_dvd_mul_left divF
  have hnext : ¬ f ^ (a + 1) ∣ G := fun hd => exactF (hd.trans (dvd_mul_left G _))
  have hnd := exact_hasse_not_dvd translateTop topHasse_zero f G a
    (UniqueFactorizationMonoid.irreducible_iff_prime.mp hf)
    (topHasse_one_not_dvd_gen f hf htop hchar) hdiv hnext
  obtain ⟨boxQ, weightQ⟩ := topHasse_bounds_gen _ _ a G hGb hGw
  have hactiveG : ActiveFits G A := (Final50GeoCover.activeFits_iff G A).mpr
    ((weightedTotalDegree_le_of_dvd _ (dvd_mul_left G (H ^ k)) hP).trans
      ((Final50GeoCover.activeFits_iff _ A).mp hactive))
  have hactiveQ : ActiveFits (topHasse a G) A := by
    intro m hm
    have hh := hactiveG _ (source_support hm)
    simp [Finsupp.add_apply] at hh
    omega
  refine ⟨topHasse a G, hnd, boxQ, weightQ, hactiveQ, ?_⟩
  intro S hS hPS m hm
  have hor := orderAt_off_quotient hS hPS
  exact hl.trans (topHasse_order a k G S hor m hm)

end DividedCut

/-! ### Auxiliary bound (`c1`) for `CutInput2255` -/

section Aux71
open Height2307CutEnvelope (SurfaceCut lowHasse box_charge box_cutter_charge)
open P0_9_6_1 (chart_cut derivative_proper)
open K1_13_7_1 (topAt topAt_coeff eval_topAt topView_separant)

private theorem tangent_cut_74 {f Q : Row 4} {surface : Ideal GeoJets}
    (hZ : (intersectionIdeal f Q).IsMinimalPrime surface) {v r : ℕ}
    (hf : SmallFactor74 f) (hproper : ¬ f ∣ Q) (hQbox : InBox (shape Q) primaryBox)
    (hv : 0 < v) (hvmax : v ≤ (shape f).b * primaryBox.b)
    (hlen : cycleLength (intersectionIdeal f Q) surface hZ.isPrime = (v : ℕ∞))
    (hr : CanonicalChart f surface r) (hi : ¬ Invariant ((separant^[r]) f) surface) :
    let g := (separant^[r]) f
    (r = 0 ∧ toGeneric (tangentCut g Q v) ∉ surface ∧
      InBox (shape (tangentCut g Q v)) (primaryBox.plus ((anchorBox f).scale (2 * v)))) ∨
    (0 < r ∧ ∃ w, DerivativeWeight f surface r w ∧ toGeneric (tangentCut g f w) ∉ surface ∧
      InBox (shape (tangentCut g f w)) ((anchorBox f).plus ((anchorBox f).scale (2 * w)))) := by
  let g := (separant^[r]) f
  have hsep : toGeneric (separant g) ∉ surface := hr.2.2
  have hgt : toGeneric g ∈ surface := hr.2.1 r le_rfl
  have hAnchor := anchor_fits f
  have hGbox := derivative_fits f r
  have ht : 0 < (anchorBox f).t := hf.2.1
  have hj : 0 < (anchorBox f).j :=
    (by omega : 0 < 3 * (anchorBox f).t).trans_le (K1_13_7_1.shape_chamber f).2
  have hfb : (shape f).b ≤ 143 := hf.2.2.1.1
  by_cases hr0 : r = 0
  · subst r
    have hvChar : v < K1.p :=
      (hvmax.trans (Nat.mul_le_mul_right _ hfb)).trans_lt (by decide)
    exact Or.inl ⟨rfl, chart_cut hZ
        (K1_13_7_1.proper_generic f Q hf.1 hproper) hsep hi hv hvChar hlen,
      tangent_box ht hj hAnchor hQbox v⟩
  · have hrPos : 0 < r := Nat.pos_of_ne_zero hr0
    have hg0 : g ≠ 0 := by
      intro he
      exact hsep (by simp [he, separant, toGeneric])
    have hgProper := derivative_proper hf.1 hf.2.1 r hrPos hg0
    have hgRel := K1_13_7_1.proper_generic f g hf.1 hgProper
    obtain ⟨hfg, w, hw, hwmax, hwlen⟩ := K1_13_6_1_3_1.proof f g Q surface hgRel hZ hgt
    have hgb : (shape g).b ≤ 143 := (K1_13_7_1.derivative_in_box f r).1.trans hfb
    have hwChar : w < K1.p :=
      (hwmax.trans (Nat.mul_le_mul hfb hgb)).trans_lt (by decide)
    have hcomm : intersectionIdeal g f = intersectionIdeal f g := by
      unfold intersectionIdeal
      rw [Set.pair_comm]
    have hgf : (intersectionIdeal g f).IsMinimalPrime surface := hcomm ▸ hfg
    have hwlen' : cycleLength (intersectionIdeal g f) surface hgf.isPrime = (w : ℕ∞) := by
      simpa only [hcomm] using hwlen
    exact Or.inr ⟨hrPos, w, ⟨hgProper, hGbox, hw, hfg, hwlen⟩,
      chart_cut hgf hgRel.symm hsep hi hw hwChar hwlen',
      tangent_box ht hj hGbox hAnchor w⟩

private theorem canonicalChart13_74 {f : Row 4} {surface : Ideal GeoJets} {S : Polynomial Geom}
    (htop : (shape f).t ≤ 16) (hon : OnFactor f S)
    (hfmem : toGeneric f ∈ surface) (hmark : surface ≤ markIdeal S) :
    ∃ r, CanonicalChart f surface r ∧
      InBox (shape (separant ((separant^[r]) f))) (anchorBox f) := by
  classical
  let t := (shape f).t
  let P := topAt S f
  have hdeg : P.natDegree ≤ t := Polynomial.natDegree_map_le.trans_eq (K1_13_1.topView_degree f)
  have hnz : (derivative^[t] P).coeff 0 ≠ 0 := by
    rw [coeff_iterate_derivative, Nat.zero_add, Nat.descFactorial_self, nsmul_eq_mul]
    change (t.factorial : Polynomial Geom) * P.coeff t ≠ 0
    rw [← map_natCast (Polynomial.C : Geom →+* Polynomial Geom)]
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr
      (K1_13_7_1.factorial_cast_ne_zero (htop.trans_lt (by decide : 16 < K1.p))))
      (by simpa only [P, t, topAt_coeff] using hon.2)
  have hc : derivative^[t] P = Polynomial.C ((derivative^[t] P).coeff 0) :=
    eq_C_of_natDegree_le_zero ((natDegree_iterate_derivative _ _).trans
      (by omega : P.natDegree - t ≤ 0))
  have he (k : ℕ) : atJet ((separant^[k]) f) S =
      (derivative^[k] P).eval (K1_13.jet S (3 : Fin 4)) := by
    rw [← eval_topAt]
    congr 1
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [Function.iterate_succ_apply']
      change (K1_13_1.topView (separant ((separant^[k]) f))).map
        (MvPolynomial.eval (K1_13.jet S)) = _
      rw [topView_separant, ← derivative_map]
      exact congrArg derivative ih
  have htSurface : toGeneric ((separant^[t]) f) ∉ surface := by
    intro hm
    have hv := mem_markIdeal.mp (hmark hm)
    rw [he, hc, Polynomial.eval_C] at hv
    exact hnz hv
  have hex : ∃ i, toGeneric ((separant^[i]) f) ∉ surface := ⟨t, htSurface⟩
  let n := Nat.find hex
  have hn : toGeneric ((separant^[n]) f) ∉ surface := Nat.find_spec hex
  have hnt : n ≤ (shape f).t := Nat.find_min' hex htSurface
  have hn0 : n ≠ 0 := by
    intro h
    exact hn (by simpa only [h, Function.iterate_zero_apply] using hfmem)
  have hstep : (n - 1).succ = n := by omega
  have hsep : separant ((separant^[n - 1]) f) = (separant^[n]) f := by
    rw [← Function.iterate_succ_apply' separant (n - 1) f, hstep]
  refine ⟨n - 1, ⟨by omega, ?_, ?_⟩, ?_⟩
  · intro i hi
    by_contra h
    exact Nat.find_min hex (show i < n by omega) h
  · rwa [hsep]
  · rw [hsep]
    exact derivative_fits f n

private theorem one_surface_74 {Γ s f Q l surface} (input : CutInput2255 Γ s f Q l)
    (hZ : (intersectionIdeal f Q).IsMinimalPrime surface) (active : HasMark Γ s surface) :
    ∃ P, SurfaceCut f Q surface P ∧
      ∀ γ ∈ Γ, surface ≤ markIdeal (extend (s γ)) →
        ¬ HighMark f Q l (extend (s γ)) → atJet P (extend (s γ)) = 0 := by
  obtain ⟨v, hv, hvmax, hlen, hlow⟩ := lowHasse hZ input.small.1 input.proper input.box
  by_cases low : v < l
  · obtain ⟨P, hP, hPb, hvan⟩ := hlow low
    have hPb' : InBox (shape P) (primaryBox.plus ((anchorBox f).scale 0)) := by
      simpa [InBox, Shape.plus, Shape.scale, primaryBox] using hPb
    exact ⟨P, ⟨hZ, v, 0, hv, hlen, Or.inl rfl, hP, box_cutter_charge hPb' (Nat.zero_le _)⟩,
      fun γ hγ _ _ => hvan _ (input.order γ hγ)⟩
  obtain ⟨γ₀, hγ₀, hmark₀⟩ := active
  have hfmem : toGeneric f ∈ surface := hZ.le (Ideal.subset_span (Set.mem_insert _ _))
  obtain ⟨r, hr, hrBox⟩ := canonicalChart13_74 input.small.2.2.1.2.2
    (input.onFactor γ₀ hγ₀) hfmem hmark₀
  let g := (separant^[r]) f
  have on_g : ∀ S, surface ≤ markIdeal S → atJet g S = 0 :=
    fun S hS => mem_markIdeal.mp (hS (hr.2.1 r le_rfl))
  have high : (l : ℕ∞) ≤ cycleLength (intersectionIdeal f Q) surface hZ.isPrime := by
    rw [hlen]
    exact_mod_cast Nat.le_of_not_gt low
  by_cases inv : Invariant g surface
  · have hsep : InBox (shape (separant g)) ((anchorBox f).scale 1) := by
      simpa [InBox, Shape.scale] using hrBox
    refine ⟨separant g, ⟨hZ, v, 0, hv, hlen, Or.inl rfl, hr.2.2, box_charge hsep (by omega)⟩, ?_⟩
    intro γ _ hpoint hnot
    by_contra hregular
    exact hnot ⟨surface, r, hZ, high, hpoint, hr, hregular, inv⟩
  rcases tangent_cut_74 hZ input.small input.proper input.box hv hvmax hlen hr inv with
    ⟨_, hP, hPb⟩ | ⟨hrPos, w, hw, hP, hPb⟩
  · exact ⟨tangentCut g Q v, ⟨hZ, v, 0, hv, hlen, Or.inl rfl, hP, box_cutter_charge hPb (by omega)⟩,
      fun γ hγ hpoint _ => tangentCut_vanishes g Q _ v (on_g _ hpoint)
        (orderAt_vanishes input.positive (input.order γ hγ))⟩
  · have hPb' : InBox (shape (tangentCut g f w)) ((anchorBox f).scale (2 * w + 1)) := by
      simpa [InBox, Shape.plus, Shape.scale, Nat.add_mul, Nat.add_comm] using hPb
    exact ⟨tangentCut g f w, ⟨hZ, v, w, hv, hlen, Or.inr ⟨r, hrPos, hr.1, hw⟩, hP,
      box_charge hPb' (by omega)⟩,
      fun γ hγ hpoint _ => tangentCut_vanishes g f _ w (on_g _ hpoint) (input.onFactor γ hγ).1⟩

private theorem aux_assemble {Γ s f Q l} (curves : Finset (Ideal GeoJets))
    (marks : ∀ γ ∈ Γ, ¬ HighMark f Q l (extend (s γ)) →
      ∃ C ∈ curves, C ≤ markIdeal (extend (s γ)))
    (recover : ∀ C : curves, ∃ (A B : Finset K) (d : ℕ),
      A ⊆ Γ ∧ CurveSections A s d ∧
      (∀ γ ∈ Γ, C.val ≤ markIdeal (extend (s γ)) → γ ∈ A ∪ B) ∧
      6 * d ≤ sectionDegree C.val ((chart taylorLength (anchorBox f)).scale 6) ∧
      6 * B.card ≤ sectionDegree C.val ((anchorBox f).scale 6) ∧
      6 ≤ sectionDegree C.val ((anchorBox f).scale 6))
    (hcurves : 32 * (∑ C ∈ curves,
      sectionDegree C ((chart taylorLength (anchorBox f)).scale 6)) ≤
      6 * auxCurves32 (shape f))
    (hpoints : 32 * (∑ C ∈ curves, sectionDegree C ((anchorBox f).scale 6)) ≤
      6 * auxPoints32 (shape f)) :
    ∃ (C : Pieces Γ) (B : Finset K),
      C.curves s ∧
      (∀ γ ∈ Γ, ¬ HighMark f Q l (extend (s γ)) → γ ∈ C.union ∪ B) ∧
      32 * C.total ≤ auxCurves32 (shape f) ∧
      32 * (B.card + C.n) ≤ 2 * auxPoints32 (shape f) := by
  classical
  choose A B d hd using recover
  let e := curves.equivFin.symm
  let cover : Pieces Γ :=
    ⟨curves.card, fun i => A (e i), fun i => (hd (e i)).1, fun i => d (e i)⟩
  let points := curves.attach.biUnion B
  refine ⟨cover, points, fun i => (hd (e i)).2.1, ?_, ?_, ?_⟩
  · intro γ hγ hn
    obtain ⟨C, hC, hm⟩ := marks γ hγ hn
    let i := curves.equivFin ⟨C, hC⟩
    have hi : e i = ⟨C, hC⟩ := e.apply_symm_apply ⟨C, hC⟩
    rcases Finset.mem_union.mp ((hd ⟨C, hC⟩).2.2.1 γ hγ hm) with ha | hb
    · exact Finset.mem_union_left _ <| Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_univ i, by change γ ∈ A (e i); rwa [hi]⟩
    · exact Finset.mem_union_right _ <| Finset.mem_biUnion.mpr
        ⟨⟨C, hC⟩, Finset.mem_attach _ _, hb⟩
  · let degree := fun C => sectionDegree C ((chart taylorLength (anchorBox f)).scale 6)
    have hsum : 6 * cover.total ≤ ∑ C ∈ curves, degree C := by
      change 6 * (∑ i, d (e i)) ≤ _
      rw [Finset.mul_sum]
      calc
        _ ≤ ∑ i, degree (e i).val := Finset.sum_le_sum fun i _ => (hd (e i)).2.2.2.1
        _ = _ := by
          rw [← Finset.sum_attach curves degree]
          exact Fintype.sum_equiv e _ _ (fun _ => rfl)
    change 32 * (∑ C ∈ curves, degree C) ≤ _ at hcurves
    omega
  · let degree := fun C => sectionDegree C ((anchorBox f).scale 6)
    have hB : 6 * points.card ≤ ∑ C ∈ curves, degree C := by
      calc
        _ ≤ 6 * (∑ C ∈ curves.attach, (B C).card) :=
          Nat.mul_le_mul_left _ Finset.card_biUnion_le
        _ = ∑ C ∈ curves.attach, 6 * (B C).card := by rw [Finset.mul_sum]
        _ ≤ ∑ C ∈ curves.attach, degree C.val :=
          Finset.sum_le_sum fun C _ => (hd C).2.2.2.2.1
        _ = _ := Finset.sum_attach curves degree
    have hN : 6 * cover.n ≤ ∑ C ∈ curves, degree C := by
      calc
        _ = ∑ _ ∈ curves.attach, 6 := by simp [cover, Nat.mul_comm]
        _ ≤ ∑ C ∈ curves.attach, degree C.val :=
          Finset.sum_le_sum fun C _ => (hd C).2.2.2.2.2
        _ = _ := Finset.sum_attach curves degree
    change 32 * (∑ C ∈ curves, degree C) ≤ _ at hpoints
    omega

private theorem scale_min {a b c : ℕ} (h1 : scaleDen * a ≤ scaleNum * b)
    (h2 : scaleDen * a ≤ scaleNum * c) : scaleDen * a ≤ scaleNum * min b c := by
  cases min_cases b c with
  | inl h => rw [h.1]; exact h1
  | inr h => rw [h.1]; exact h2

private theorem cut_curves_74 :
    ∀ f Q (surfaces : Finset (Ideal GeoJets)) (P : Ideal GeoJets → Row 4),
      SmallFactor74 f → (¬ f ∣ Q) → InBox (shape Q) primaryBox →
      (∀ surface ∈ surfaces, Height2307CutEnvelope.SurfaceCut f Q surface (P surface)) →
      ∃ curves : Finset (Ideal GeoJets),
        (∀ surface ∈ surfaces, ∀ C, (divisorIdeal surface (P surface)).IsMinimalPrime C → C ∈ curves) ∧
        (∀ C ∈ curves, CurveOnFactor f C) ∧
        32 * (∑ C ∈ curves, sectionDegree C ((chart taylorLength (anchorBox f)).scale 6)) ≤
          6 * auxCurves32 (shape f) ∧
        32 * (∑ C ∈ curves, sectionDegree C ((anchorBox f).scale 6)) ≤
          6 * auxPoints32 (shape f) := by
  classical
  have derivative_sum : ∀ {f : Row 4} (_hf : Irreducible f)
      (_hp : K1_13_6_1_4.FullChamber (anchorBox f)) {h : Shape} (_hh : K1_13_6_1_4.FullChamber h)
      (surfaces : Finset (Ideal GeoJets)) (r w : Ideal GeoJets → ℕ),
      (∀ surface ∈ surfaces, r surface < (shape f).t) →
      (∀ surface ∈ surfaces, w surface = 0 ∨ DerivativeWeight f surface (r surface) (w surface)) →
      32 * (∑ surface ∈ surfaces, w surface *
        K1_13_6_1_4.surfaceDegree surface ((anchorBox f).scale 6) (h.scale 6)) ≤
        36 * ((shape f).t * mixed32 (anchorBox f) (anchorBox f) (anchorBox f) h) := by
    intro f hf hp h hh surfaces r w hr hw
    let p := anchorBox f
    let value := fun surface => w surface * K1_13_6_1_4.surfaceDegree surface (p.scale 6) (h.scale 6)
    let paid := surfaces.filter fun surface => w surface ≠ 0
    let orders := Finset.range (shape f).t
    have hmaps : ∀ surface ∈ paid, r surface ∈ orders := fun surface hs =>
      Finset.mem_range.mpr (hr surface (Finset.mem_filter.mp hs).1)
    have hpaid : (∑ surface ∈ paid, value surface) = ∑ surface ∈ surfaces, value surface := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro surface _
      by_cases hv : w surface = 0 <;> simp [value, hv]
    have group (j : ℕ) :
        32 * (∑ surface ∈ paid.filter (fun surface => r surface = j), value surface) ≤
          36 * mixed32 p p p h := by
      let fibre := paid.filter fun surface => r surface = j
      by_cases he : fibre.Nonempty
      · have data (surface : Ideal GeoJets) (hs : surface ∈ fibre) :
            DerivativeWeight f surface j (w surface) := by
          obtain ⟨hpaid, htag⟩ := Finset.mem_filter.mp hs
          obtain ⟨hs, hpos⟩ := Finset.mem_filter.mp hpaid
          rw [← htag]
          exact (hw surface hs).resolve_left hpos
        obtain ⟨surface, hs⟩ := he
        let g := (separant^[j]) f
        have hgproper : ¬ f ∣ g := (data surface hs).1
        have hgfit : InBox (shape g) p := (data surface hs).2.1
        have hf0 := P0_9_6_1_1.toGeneric_ne_zero hf.ne_zero
        have hg0 : toGeneric g ≠ 0 := P0_9_6_1_1.toGeneric_ne_zero fun hg =>
          hgproper (hg.symm ▸ dvd_zero f)
        exact P0_9_6_1_1.weighted_pair _ _ p p p h hf0 hg0 (K1_13_7_1.proper_generic f g hf hgproper)
          hp hp hp hh (K1_13_7_1.toGeneric_fits ⟨le_max_left _ _, le_rfl, le_rfl⟩)
          (K1_13_7_1.toGeneric_fits hgfit) fibre w (fun t ht => (data t ht).2.2.2)
      · rw [show paid.filter (fun surface => r surface = j) = ∅ from
          Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty, mul_zero]
        exact Nat.zero_le _
    change 32 * (∑ surface ∈ surfaces, value surface) ≤ 36 * ((shape f).t * mixed32 p p p h)
    calc
      _ = ∑ j ∈ orders, 32 * (∑ surface ∈ paid.filter (fun surface => r surface = j), value surface) := by
        rw [← hpaid, ← Finset.sum_fiberwise_of_maps_to hmaps value]
        simp only [Finset.mul_sum]
      _ ≤ ∑ _j ∈ orders, 36 * mixed32 p p p h := Finset.sum_le_sum fun j _ => group j
      _ = _ := by simp [orders, Nat.mul_left_comm]
  have degree_bound : ∀ {f Q : Row 4} {surfaces : Finset (Ideal GeoJets)} {P : Ideal GeoJets → Row 4},
      SmallFactor74 f → (¬ f ∣ Q) → InBox (shape Q) primaryBox →
      (∀ surface ∈ surfaces, Height2307CutEnvelope.SurfaceCut f Q surface (P surface)) →
      ∀ {h : Shape}, K1_13_6_1_4.FullChamber h →
      32 * (∑ C ∈ surfaces.biUnion (fun surface => (divisorIdeal surface (P surface)).minimalPrimesFinset),
        sectionDegree C (h.scale 6)) ≤
      6 * (mixed32 (anchorBox f) primaryBox (primaryBox.plus ((anchorBox f).scale 4)) h +
        2 * (shape f).t * mixed32 (anchorBox f) (anchorBox f) (anchorBox f) h) := by
    intro f Q surfaces P hf hq hQ cuts h hh
    let p := anchorBox f
    let a := primaryBox.plus (p.scale 4)
    let base := fun surface => K1_13_6_1_4.surfaceDegree surface (a.scale 6) (h.scale 6)
    let extra := fun surface => K1_13_6_1_4.surfaceDegree surface (p.scale 6) (h.scale 6)
    let components := fun surface => (divisorIdeal surface (P surface)).minimalPrimesFinset
    let d := fun C => sectionDegree C (h.scale 6)
    let total := ∑ C ∈ surfaces.biUnion components, d C
    have hp : K1_13_6_1_4.FullChamber p := ⟨K1_13_7_1.shape_chamber f, hf.2.1⟩
    have hqBox : K1_13_6_1_4.FullChamber primaryBox := ⟨⟨by decide, by decide⟩, by decide⟩
    have ha : K1_13_6_1_4.FullChamber a := P0_9_6_1_1.full_plus hqBox (P0_9_6_1_1.chamber_scale hp.1 4)
    have only_on_selected (surface : Ideal GeoJets) :
        ∃ v w r : ℕ, surface ∈ surfaces →
          (∃ hs : (intersectionIdeal f Q).IsMinimalPrime surface,
            cycleLength (intersectionIdeal f Q) surface hs.isPrime = (v : ℕ∞)) ∧
          0 < v ∧ r < (shape f).t ∧ (w = 0 ∨ DerivativeWeight f surface r w) ∧
          toGeneric (P surface) ∉ surface ∧
          InBox (shape (P surface)) (primaryBox.plus ((anchorBox f).scale (4 * v + 2 * w))) := by
      by_cases hs : surface ∈ surfaces
      · obtain ⟨hz, v, w, hv, hlen, hw, hP, hfit⟩ := cuts surface hs
        rcases hw with hw | ⟨r, _, hr, hw⟩
        · exact ⟨v, w, 0, fun _ => ⟨⟨hz, hlen⟩, hv, hf.2.1, Or.inl hw, hP, hfit⟩⟩
        · exact ⟨v, w, r, fun _ => ⟨⟨hz, hlen⟩, hv, hr, Or.inr hw, hP, hfit⟩⟩
      · exact ⟨0, 0, 0, fun hn => (hs hn).elim⟩
    choose v w r hdata using only_on_selected
    have hf0 := P0_9_6_1_1.toGeneric_ne_zero hf.1.ne_zero
    have hQ0 : toGeneric Q ≠ 0 := P0_9_6_1_1.toGeneric_ne_zero fun hzero =>
      hq (hzero.symm ▸ dvd_zero f)
    have hproper := K1_13_7_1.proper_generic f Q hf.1 hq
    have single (surface : Ideal GeoJets) (hs : surface ∈ surfaces) :
        6 * (∑ C ∈ components surface, d C) ≤ v surface * base surface + (2 * w surface) * extra surface := by
      obtain ⟨⟨hz, _⟩, hv, _, _, hP, hfit⟩ := hdata surface hs
      have hdim := K1_13_6_1_4.pair_dimension hf0 hproper hz
      have hab := P0_9_6_1_1.full_plus (P0_9_6_1_1.full_scale ha hv)
        (P0_9_6_1_1.chamber_scale hp.1 (2 * w surface))
      exact (P0_9_6_1_1.proper_divisor surface _ _ h hz.isPrime hdim hab hh hP
        (Height2307CutEnvelope.supported_charge hv hfit)).trans
        (P0_9_6_1_1.additive_sections surface a p h _ _ hz.isPrime hdim ha hp hh hv)
    have hsum : 6 * total ≤
        (∑ surface ∈ surfaces, v surface * base surface) +
          2 * (∑ surface ∈ surfaces, w surface * extra surface) := by
      calc
        _ ≤ 6 * (∑ surface ∈ surfaces, ∑ C ∈ components surface, d C) :=
          Nat.mul_le_mul_left _ (P0_9_6_1_1.sum_biUnion_bound surfaces components d)
        _ = ∑ surface ∈ surfaces, 6 * (∑ C ∈ components surface, d C) := Finset.mul_sum ..
        _ ≤ ∑ surface ∈ surfaces, (v surface * base surface + (2 * w surface) * extra surface) :=
          Finset.sum_le_sum single
        _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum]; simp only [Nat.mul_assoc]
    have hbase := P0_9_6_1_1.weighted_pair _ _ p primaryBox a h hf0 hQ0 hproper hp hqBox ha hh
      (K1_13_7_1.toGeneric_fits ⟨le_max_left _ _, le_rfl, le_rfl⟩) (K1_13_7_1.toGeneric_fits hQ)
      surfaces v (fun surface hs => (hdata surface hs).1)
    have hextra := derivative_sum hf.1 hp hh surfaces r w
      (fun surface hs => (hdata surface hs).2.2.1)
      (fun surface hs => (hdata surface hs).2.2.2.1)
    change 32 * (∑ surface ∈ surfaces, v surface * base surface) ≤ 36 * mixed32 p primaryBox a h at hbase
    change 32 * (∑ surface ∈ surfaces, w surface * extra surface) ≤
      36 * ((shape f).t * mixed32 p p p h) at hextra
    change 32 * total ≤ 6 * (mixed32 p primaryBox a h + 2 * (shape f).t * mixed32 p p p h)
    rw [Nat.mul_assoc 2]
    omega
  intro f Q surfaces P hf hq hQ cuts
  let curves := surfaces.biUnion fun surface => (divisorIdeal surface (P surface)).minimalPrimesFinset
  have hf0 := P0_9_6_1_1.toGeneric_ne_zero hf.1.ne_zero
  have hproper := K1_13_7_1.proper_generic f Q hf.1 hq
  have hp : K1_13_6_1_4.FullChamber (anchorBox f) := ⟨K1_13_7_1.shape_chamber f, hf.2.1⟩
  have hchart := P0_9_6_1_1.full_chart taylorLength (show 0 < 133379 by decide) (anchorBox f)
  refine ⟨curves, ?_, ?_, ?_, ?_⟩
  · intro surface hs C hC
    exact Finset.mem_biUnion.mpr ⟨surface, hs, Ideal.mem_minimalPrimesFinset.mpr hC⟩
  · intro C hC
    obtain ⟨surface, hs, hc⟩ := Finset.mem_biUnion.mp hC
    obtain ⟨hz, _, _, _, _, _, hP, _⟩ := cuts surface hs
    exact K1_13_6_1_4.curve_of_proper_cut hz.isPrime (K1_13_6_1_4.pair_dimension hf0 hproper hz)
      (hz.le (Ideal.subset_span (by simp))) hP (Ideal.mem_minimalPrimesFinset.mp hc)
  · exact degree_bound hf hq hQ cuts hchart
  · exact degree_bound hf hq hQ cuts hp

private theorem aux_bound_74 {Γ s f Q l} (input : CutInput2255 Γ s f Q l) :
    ∃ (C : Pieces Γ) (B : Finset K),
      C.curves s ∧
      (∀ γ ∈ Γ, ¬ HighMark f Q l (extend (s γ)) → γ ∈ C.union ∪ B) ∧
      32 * C.total ≤ auxCurves32 (shape f) ∧
      32 * (B.card + C.n) ≤ 2 * auxPoints32 (shape f) := by
  classical
  let hs := (intersectionIdeal f Q).finite_minimalPrimes_of_isNoetherianRing
  let zs := hs.toFinset.filter (HasMark Γ s)
  have selected : ∀ surface ∈ zs, ∃ P, SurfaceCut f Q surface P ∧
      ∀ γ ∈ Γ, surface ≤ markIdeal (extend (s γ)) →
        ¬ HighMark f Q l (extend (s γ)) → atJet P (extend (s γ)) = 0 := by
    intro surface hZ
    rcases Finset.mem_filter.mp hZ with ⟨hbase, hmark⟩
    exact one_surface_74 input (hs.mem_toFinset.mp hbase) hmark
  have all : ∀ surface, ∃ P : Row 4, surface ∈ zs →
      SurfaceCut f Q surface P ∧
      ∀ γ ∈ Γ, surface ≤ markIdeal (extend (s γ)) →
        ¬ HighMark f Q l (extend (s γ)) → atJet P (extend (s γ)) = 0 := by
    intro surface
    by_cases hz : surface ∈ zs
    · obtain ⟨P, hP⟩ := selected surface hz
      exact ⟨P, fun _ => hP⟩
    · exact ⟨0, fun h => (hz h).elim⟩
  choose P hP using all
  obtain ⟨cs, hdiv, hcurve, hc, hp⟩ := cut_curves_74 f Q zs P
    input.small input.proper input.box (fun surface hZ => (hP surface hZ).1)
  let curves := cs.filter (HasMark Γ s)
  apply aux_assemble curves
  · intro γ hγ hn
    obtain ⟨surface, hZ, hmark⟩ := mark_surface input.positive
      (input.onFactor γ hγ) (input.order γ hγ)
    have hz : surface ∈ zs := Finset.mem_filter.mpr ⟨hs.mem_toFinset.mpr hZ, γ, hγ, hmark⟩
    obtain ⟨C, hC, hcmark⟩ := mark_curve hmark ((hP surface hz).2 γ hγ hmark hn)
    exact ⟨C, Finset.mem_filter.mpr ⟨hdiv surface hz C hC, γ, hγ, hcmark⟩, hcmark⟩
  · intro C
    obtain ⟨hC, γ, hγ, hmark⟩ := Finset.mem_filter.mp C.property
    have hcf := hcurve C.val hC
    obtain ⟨r, hr, hsep⟩ := canonicalChart13_74 input.small.2.2.1.2.2
      (input.onFactor γ hγ) hcf.contains hmark
    exact recover_curve_74 Γ s f C.val r input.small hcf hr hsep
      input.distinct input.degree
  · exact (Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))).trans hc
  · exact (Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))).trans hp

end Aux71

/-! ### Continued bound (`c3`) for `CutInput2255` (`2 * 539235879 + 3 < K1.p`) -/

section Continued71
open K1_13_6_3 hiding SimpleCut
open K1_13_6_3_2
open Low6969FatPad (ShortSupport)
open Low6969GeometryCut_3 (SimpleCut invariant_of_simpleCut membershipTest_degree shortSupport_of_degree)
open P0_9_6_3 (freshImage_injective curve_degree markPoint_inj canonical_unique)
open P0_9_6_3_1 (iterate_zero_of_le differentialTaylor_degree rowAt_eval initial_dividedIterate
  chartTaylor_toComponent)
open Height2307CutEnvelope (cycleWeight_ge surface_sum)

private theorem old_weight_74 {H : Row 4} {B : ℕ} (h : Low6969Prices.TrueWeightLE H B) :
    K1_13.TrueWeightLE H (2 * B) := by
  intro m hm
  have hpoint (i : Fin 4) : 133671 - i.val ≤ 2 * (physicalDegree - i.val) := by
    have hi := i.isLt
    change 133671 - i.val ≤ 2 * (133378 - i.val)
    omega
  have hsum : m.sum (fun i a => (133671 - i.val) * a) ≤
      2 * m.sum (fun i a => (133378 - i.val) * a) := by
    unfold Finsupp.sum
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (hpoint i)
  have hnew := h m hm
  change (H.coeff m).natDegree + m.sum (fun i a => (133378 - i.val) * a) ≤ B at hnew
  change (H.coeff m).natDegree + m.sum (fun i a => (133671 - i.val) * a) ≤ 2 * B
  omega

private theorem integrated_74 (f Q : Row 4) (r : ℕ) (P : JetIdeal) (hp : P.IsPrime)
    (hf : TrueWeightLE f anchorCutoff74) (hQ : TrueWeightLE Q weightCutoff74)
    (hcut : intersectionIdeal f Q ≤ P) :
    let g := (separant^[r]) f
    toGeneric g ∈ P → toGeneric (separant g) ∉ P →
    toGeneric (membershipTest g) ∈ P → Invariant g P →
    ∃ U : Polynomial (JetField P), @Integrated f Q g P hp U ∧ U.natDegree < taylorLength := by
  dsimp only
  intro hg hsep hmember hinv
  let g := (separant^[r]) f
  let e := rowAt P
  let x := abscissa e
  let y := jetCoordinate e 0
  let k := toComponent P
  obtain ⟨D, hx, hshift, haction⟩ := K1_13_6_3_2_1.proof g P hp hg hsep hinv
  have hs : e (separant g) ≠ 0 := fun hz => hsep ((rowAt_eq_zero P _).mp hz)
  have hM : ((D : ContractedField P → ContractedField P)^[taylorLength]) y = 0 := by
    have hz := (rowAt_eq_zero P (membershipTest g)).mpr hmember
    change e (K1_13_6.jetNumerator g taylorLength) = 0 at hz
    rw [jetNumerator_eq_iterate e g D haction] at hz
    exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hs)
  have hlength : taylorLength ≤ K1_13.taylorLength := by decide
  have hOldM := iterate_zero_of_le D y hM hlength
  have hcanon : chartTaylor e g = differentialTaylor D x y := by
    unfold chartTaylor differentialTaylor
    apply congrArg (fromTaylor (M := K1_13.taylorLength) x)
    funext i
    unfold dividedIterate
    rw [jetNumerator_eq_iterate e g D haction, mul_div_cancel_left₀ _ (pow_ne_zero _ hs)]
  have hmap : (differentialTaylor D x y).map k = chartTaylor (componentRow P) g := by
    rw [← hcanon]
    exact chartTaylor_toComponent P g
  have hdegree : (chartTaylor (componentRow P) g).natDegree < taylorLength := by
    rw [← hmap]
    exact natDegree_map_le.trans_lt
      (differentialTaylor_degree D x y (by decide) hlength hM)
  have hinitial (i : Fin 4) : dividedIterate D y i.val = jetCoordinate e i :=
    initial_dividedIterate e D hshift i
  have hconstants : k.comp (algebraMap Geom (ContractedField P)) = componentConstants P := by
    ext a
    exact toComponent_constantsAt P a
  have hcontinue (H : Row 4) (B : ℕ) (hW : K1_13.TrueWeightLE H B) (hguard : B + 3 < K1.p)
      (hH : toGeneric H ∈ P) :
      trajectory (componentConstants P) H (chartTaylor (componentRow P) g) = 0 := by
    have hzero : MvPolynomial.eval₂ (Polynomial.aeval x).toRingHom
        (fun i => dividedIterate D y i.val) H = 0 := by
      simp only [hinitial]
      exact (rowAt_eval P H).trans ((rowAt_eq_zero P H).mpr hH)
    have hh := congrArg (fun U : Polynomial (ContractedField P) => U.map k)
      (K1_13_6_3_2_2.proof (ContractedField P) D x y hx hOldM H B hW hguard hzero)
    rw [map_trajectory, hconstants, hmap, Polynomial.map_zero] at hh
    exact hh
  have hfP : toGeneric f ∈ P :=
    hcut (Ideal.subset_span (by simp : toGeneric f ∈ ({toGeneric f, toGeneric Q} : Set GeoJets)))
  have hQP : toGeneric Q ∈ P :=
    hcut (Ideal.subset_span (by simp : toGeneric Q ∈ ({toGeneric f, toGeneric Q} : Set GeoJets)))
  have hfW := old_weight_74 hf
  have hQW := old_weight_74 hQ
  have hfguard : 2 * anchorCutoff74 + 3 < K1.p := by decide
  have hQguard : 2 * weightCutoff74 + 3 < K1.p := by decide
  refine ⟨chartTaylor (componentRow P) g, ⟨hdegree.trans_le hlength, ?_, ?_, ?_, ?_, ?_⟩, hdegree⟩
  · intro i
    rw [← hmap]
    change (hasseDeriv i.val ((differentialTaylor D x y).map k)).eval
      (onComponent P (MvPolynomial.C genericArgument)) = _
    rw [Polynomial.hasseDeriv_map, ← toComponent_abscissa P]
    change ((hasseDeriv i.val (differentialTaylor D x y)).map k).eval (k x) = _
    rw [Polynomial.eval_map_apply]
    have hT := K1_13_6_3_2.fromTaylor_hasse x (fun j => dividedIterate D y j.val)
      (i.castLE (by decide : 4 ≤ K1_13.taylorLength))
    change (hasseDeriv i.val (differentialTaylor D x y)).eval x = dividedIterate D y i.val at hT
    rw [hT, hinitial]
    exact toComponent_jetCoordinate P i
  · exact hcontinue f _ hfW hfguard hfP
  · exact hcontinue Q _ hQW hQguard hQP
  · exact hcontinue g _ (iterate_separant_weight hfW r) hfguard hg
  · intro S hS hPS hsepS
    exact K1_13_6_3_2_3.proof g P hg hsep S hS hPS hsepS

private def CurveSource71 (f Q : Row 4) (l : ℕ) (P : JetIdeal) : Prop :=
  ∃ (surface : JetIdeal) (r : ℕ) (hz : (intersectionIdeal f Q).IsMinimalPrime surface),
    (l : ℕ∞) ≤ cycleLength (intersectionIdeal f Q) surface hz.isPrime ∧
    CanonicalChart f surface r ∧ SimpleCut ((separant^[r]) f) surface P

private def FamilyCase71 (f Q : Row 4) (l : ℕ) (A : CoeffIdeal) : Prop :=
  (dimension A = 1 ∧ CurveSource71 f Q l (freshImage A)) ∨
  (dimension A = 2 ∧ (intersectionIdeal f Q).IsMinimalPrime (freshImage A))

private theorem curve_sum_74 {f Q : Row 4} {l : ℕ} (hc : Height2307CutEnvelope.CutCycle f Q)
    (T : Finset JetIdeal) (hT : ∀ P ∈ T, CurveSource71 f Q l P) :
    (l : ℚ) * (∑ P ∈ T, affineDegree P) ≤ (membershipDegree (shape f) : ℕ) := by
  classical
  let J := intersectionIdeal f Q
  let S := J.minimalPrimesFinset
  let b := (chart (taylorLength + 1) (shape f).chamber).b
  let parent : JetIdeal → JetIdeal := fun P =>
    if h : P ∈ T then Classical.choose (hT P h) else ⊥
  have hd (P : JetIdeal) (hP : P ∈ T) :
      ∃ (r : ℕ) (hz : J.IsMinimalPrime (parent P)),
        (l : ℕ∞) ≤ cycleLength J (parent P) hz.isPrime ∧
        CanonicalChart f (parent P) r ∧ SimpleCut ((separant^[r]) f) (parent P) P := by
    simpa only [parent, dite_eq_left hP] using Classical.choose_spec (hT P hP)
  have hm (P : JetIdeal) (hP : P ∈ T) : parent P ∈ S := by
    obtain ⟨_, hz, _⟩ := hd P hP
    exact Ideal.mem_minimalPrimesFinset.mpr hz
  have hfibre (surface : JetIdeal) :
      (∑ P ∈ T.filter (fun P => parent P = surface), (l : ℚ) * affineDegree P) ≤
        b * ((cycleWeight J surface : ℚ) * affineDegree surface) := by
    let V := T.filter (fun P => parent P = surface)
    by_cases hV : V.Nonempty
    · obtain ⟨P₀, hP₀⟩ := hV
      obtain ⟨hP₀T, hP₀parent⟩ := Finset.mem_filter.mp hP₀
      have hdata := hd P₀ hP₀T
      rw [hP₀parent] at hdata
      obtain ⟨r, hz, hhigh, hchart, hcut⟩ := hdata
      let _ := hz.isPrime
      let g := (separant^[r]) f
      let B := (divisorIdeal surface (membershipTest g)).minimalPrimesFinset
      have hsub : V ⊆ B := by
        intro P hP
        obtain ⟨hPT, hPparent⟩ := Finset.mem_filter.mp hP
        obtain ⟨r', hz', _, hchart', hcut'⟩ := hd P hPT
        rw [hPparent] at hchart' hcut'
        have hEq := canonical_unique hchart' hchart
        subst r'
        exact Ideal.mem_minimalPrimesFinset.mpr hcut'.minimal
      have hB : (∑ P ∈ B, affineDegree P) ≤ (b : ℚ) * affineDegree surface :=
        principalCut_sum_affineDegree_minimalPrimes_le hcut.proper (membershipTest_degree f r)
      have hl := cycleWeight_ge hc hz hhigh
      calc
        _ = (l : ℚ) * (∑ P ∈ V, affineDegree P) := (Finset.mul_sum ..).symm
        _ ≤ (l : ℚ) * ((b : ℚ) * affineDegree surface) :=
          mul_le_mul_of_nonneg_left
            ((Finset.sum_le_sum_of_subset_of_nonneg hsub
              (fun P _ _ => affineDegree_nonneg P)).trans hB) (by positivity)
        _ ≤ _ := by
          rw [mul_left_comm]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (by exact_mod_cast hl) (affineDegree_nonneg _))
            (by positivity)
    · have he := Finset.not_nonempty_iff_eq_empty.mp hV
      change (∑ P ∈ V, (l : ℚ) * affineDegree P) ≤ _
      rw [he, Finset.sum_empty]
      exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (affineDegree_nonneg _))
  calc
    _ = ∑ P ∈ T, (l : ℚ) * affineDegree P := Finset.mul_sum ..
    _ = ∑ surface ∈ S, ∑ P ∈ T.filter (fun P => parent P = surface),
          (l : ℚ) * affineDegree P :=
      (Finset.sum_fiberwise_of_maps_to hm _).symm
    _ ≤ ∑ surface ∈ S, (b : ℚ) * ((cycleWeight J surface : ℚ) * affineDegree surface) :=
      Finset.sum_le_sum (fun surface _ => hfibre surface)
    _ = (b : ℚ) * ∑ surface ∈ S, (cycleWeight J surface : ℚ) * affineDegree surface :=
      (Finset.mul_sum ..).symm
    _ ≤ (b : ℚ) * (((shape f).b * primaryBox.b : ℕ) : ℚ) :=
      mul_le_mul_of_nonneg_left hc.weighted_degree (by positivity)
    _ = _ := by simp only [membershipDegree, Nat.cast_mul, b]; ring

private theorem family_of_mark_74 {Γ s f Q l} (input : CutInput2255 Γ s f Q l)
    (hc : Height2307CutEnvelope.CutCycle f Q) {γ : K} (hγ : γ ∈ Γ)
    (hmark : ContinuedMark f Q l (extend (s γ))) :
    ∃ A : CoeffIdeal, FreshModel f A ∧ ShortSupport A ∧ FamilyCase71 f Q l A ∧
      γ ∈ marksOn Γ s A := by
  obtain ⟨surface, r, hz, hcont⟩ := hmark
  let g := (separant^[r]) f
  have hdim (T : JetIdeal) (hT : (intersectionIdeal f Q).IsMinimalPrime T) : dimension T = 2 :=
    (hc.local_bound T hT).1
  have hnum : (shape f).b * primaryBox.b < K1.p :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ input.small.2.2.1.1) (by decide)
  have hsmall : cycleLength (intersectionIdeal f Q) surface hz.base.isPrime < (K1.p : ℕ∞) :=
    (hc.local_bound surface hz.base).2.2.trans_lt (by exact_mod_cast hnum)
  have integrate (P : JetIdeal) (hp : P.IsPrime) (hle : surface ≤ P)
      (hpoint : P ≤ markIdeal (extend (s γ))) (hI : Invariant g P)
      (hE : toGeneric (membershipTest g) ∈ P)
      (hbranch : P = surface ∨ SimpleCut g surface P) :
      ∃ A : CoeffIdeal, FreshModel f A ∧ ShortSupport A ∧ FamilyCase71 f Q l A ∧
        γ ∈ marksOn Γ s A := by
    have hg : toGeneric g ∈ P := hle (hz.chart.2.1 r le_rfl)
    have hsep : toGeneric (separant g) ∉ P :=
      fun hm => hz.regular (mem_markIdeal.mp (hpoint hm))
    obtain ⟨U, hU, hshort⟩ := integrated_74 f Q r P hp input.small.2.2.2 input.weight
      (hz.base.1.2.trans hle) hg hsep hE hI
    let _ := hp
    obtain ⟨hA, hcase⟩ := Low6969GeometryCut_3.fresh_of_integrated hz.base hdim hsep hbranch hU
    refine ⟨_, hA, shortSupport_of_degree _ U hshort, ?_, mem_marksOn.mpr ⟨hγ, ?_⟩⟩
    · rcases hcase with ⟨hd, heq, hsimple⟩ | hsurface
      · exact Or.inl ⟨hd, surface, r, hz.base, hz.high, hz.chart, heq.symm ▸ hsimple⟩
      · exact Or.inr hsurface
    · have hs : (extend (s γ)).natDegree < K1_13.taylorLength := by
        rw [Polynomial.natDegree_map]
        exact (Nat.lt_succ_of_le (input.degree γ hγ)).trans (by decide)
      exact hU.specializes _ hs hpoint hz.regular
  rcases hcont with hE | ⟨P, hm, hproper, hpoint, hone, hnext⟩
  · exact integrate surface hz.base.isPrime le_rfl hz.point hz.invariant hE (Or.inl rfl)
  · have hs : SimpleCut g surface P := ⟨hproper, hm, hone, hnext⟩
    have hI := invariant_of_simpleCut hz.base hz.chart hsmall hz.invariant hs
    have hl : divisorIdeal surface (membershipTest g) ≤ P := hm.1.2
    have hE : toGeneric (membershipTest g) ∈ P :=
      hl (Ideal.mem_sup_right (Ideal.subset_span (by simp)))
    exact integrate P hm.isPrime (le_sup_left.trans hl) hpoint hI hE (Or.inr hs)

private theorem continued_bound_74 {Γ s f Q l} (input : CutInput2255 Γ s f Q l) :
    ∃ C D : Pieces Γ, C.curves s ∧ D.surfaces s ∧
      (∀ i, 0 < C.degree i) ∧ (∀ i, 0 < D.degree i) ∧
      (∀ γ ∈ Γ, ContinuedMark f Q l (extend (s γ)) → γ ∈ C.union ∪ D.union) ∧
      l * C.total ≤ membershipDegree (shape f) ∧
      2 * D.total ≤ 133378 * (shape f).b * primaryBox.b := by
  classical
  have h2 : Low6969GeometryCut_3.c2 := Low6969FatPad.padding
  have hc := cutCycle_74 input.small input.proper input.box
  let B := Γ.filter (fun γ => ContinuedMark f Q l (extend (s γ)))
  have hw (γ : B) :
      ∃ A : CoeffIdeal, FreshModel f A ∧ ShortSupport A ∧ FamilyCase71 f Q l A ∧
        γ.val ∈ marksOn Γ s A := by
    obtain ⟨hγ, hmark⟩ := Finset.mem_filter.mp γ.property
    exact family_of_mark_74 input hc hγ hmark
  let A : B → CoeffIdeal := fun γ => Classical.choose (hw γ)
  have hA (γ : B) : FreshModel f (A γ) ∧ ShortSupport (A γ) ∧ FamilyCase71 f Q l (A γ) ∧
      γ.val ∈ marksOn Γ s (A γ) := Classical.choose_spec (hw γ)
  let T := B.attach.image A
  let Tc := T.filter (fun P => dimension P = 1)
  let Td := T.filter (fun P => dimension P = 2)
  have hT (P : CoeffIdeal) (hp : P ∈ T) :
      FreshModel f P ∧ ShortSupport P ∧ FamilyCase71 f Q l P ∧ (marksOn Γ s P).Nonempty := by
    obtain ⟨γ, _, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨(hA γ).1, (hA γ).2.1, (hA γ).2.2.1, ⟨γ.val, (hA γ).2.2.2⟩⟩
  have hd (P : CoeffIdeal) (hp : P ∈ T) : dimension P = 1 ∨ dimension P = 2 :=
    (hT P hp).2.2.1.imp And.left And.left
  have hC (P : CoeffIdeal) (hp : P ∈ Tc) : CurveSource71 f Q l (freshImage P) := by
    obtain ⟨ht, he⟩ := Finset.mem_filter.mp hp
    rcases (hT P ht).2.2.1 with h | h
    · exact h.2
    · exact False.elim (by omega)
  have hD (P : CoeffIdeal) (hp : P ∈ Td) :
      (intersectionIdeal f Q).IsMinimalPrime (freshImage P) := by
    obtain ⟨ht, he⟩ := Finset.mem_filter.mp hp
    rcases (hT P ht).2.2.1 with h | h
    · exact False.elim (by omega)
    · exact h.2
  have hinj : Set.InjOn freshImage (T : Set CoeffIdeal) := by
    apply (freshImage_injective f).mono
    intro P hp
    have hm := (hT P hp).1
    exact ⟨hm.prime, hm.regular⟩
  have hpart (P : CoeffIdeal) : marksOn Γ s P ⊆ Γ := fun _ h => (mem_marksOn.mp h).1
  let C := piecesOf Tc (marksOn Γ s) (fun P _ => hpart P)
  let D := piecesOf Td (marksOn Γ s) (fun P _ => hpart P)
  have hdegree (γ : K) (hγ : γ ∈ Γ) : (s γ).natDegree < K1_13.taylorLength :=
    (Nat.lt_succ_of_le (input.degree γ hγ)).trans (by decide)
  refine ⟨C, D, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    let P := Tc.equivFin.symm i
    obtain ⟨ht, he⟩ := Finset.mem_filter.mp P.property
    exact curveSections_of_prime (hT P ht).1.prime he
      (fun γ hγ => hdegree γ (hpart P hγ))
      ((markPoint_inj input.distinct hdegree).mono (hpart P))
      (fun _ hγ => (mem_marksOn.mp hγ).2)
  · intro i
    let P := Td.equivFin.symm i
    obtain ⟨ht, he⟩ := Finset.mem_filter.mp P.property
    exact surfaceSections_of_prime (hT P ht).1.prime he
      (fun γ hγ => hdegree γ (hpart P hγ))
      ((markPoint_inj input.distinct hdegree).mono (hpart P))
      (fun _ hγ => (mem_marksOn.mp hγ).2)
  · intro i
    let P := Tc.equivFin.symm i
    have ht := hT P (Finset.mem_filter.mp P.property).1
    exact degreeAllowance_pos ht.1.prime ht.2.2.2
  · intro i
    let P := Td.equivFin.symm i
    have ht := hT P (Finset.mem_filter.mp P.property).1
    exact degreeAllowance_pos ht.1.prime ht.2.2.2
  · intro γ hγ hm
    let γ' : B := ⟨γ, Finset.mem_filter.mpr ⟨hγ, hm⟩⟩
    have hmem : A γ' ∈ T := Finset.mem_image_of_mem A (Finset.mem_attach _ _)
    rcases hd _ hmem with h | h
    · exact Finset.mem_union_left _ (mem_piecesOf.mpr
        ⟨_, Finset.mem_filter.mpr ⟨hmem, h⟩, (hA γ').2.2.2⟩)
    · exact Finset.mem_union_right _ (mem_piecesOf.mpr
        ⟨_, Finset.mem_filter.mpr ⟨hmem, h⟩, (hA γ').2.2.2⟩)
  · have hsum := curve_sum_74 hc (Tc.image freshImage) (by
      intro P hp
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hp
      exact hC A hA)
    have heq : (∑ P ∈ Tc, affineDegree P) = ∑ P ∈ Tc.image freshImage, affineDegree P := by
      rw [Finset.sum_image (fun P hP R hR h => hinj (Finset.mem_filter.mp hP).1
        (Finset.mem_filter.mp hR).1 h)]
      apply Finset.sum_congr rfl
      intro P hP
      obtain ⟨ht, he⟩ := Finset.mem_filter.mp hP
      have hf := (hT P ht).1
      exact curve_degree P hf.prime hf.extended_prime he hf.birational
    rw [← heq] at hsum
    exact_mod_cast
      (mul_le_mul_of_nonneg_left (piecesOf_le_degree (T := Tc) (part := marksOn Γ s))
        (show (0 : ℚ) ≤ l by positivity)).trans hsum
  · have hsum := surface_sum hc (Td.image freshImage) (by
      intro P hp
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hp
      exact hD A hA)
    have hbound : (2 : ℚ) * (D.total : ℚ) ≤ 133378 * (((shape f).b * primaryBox.b : ℕ) : ℚ) := by
      calc
        _ ≤ 2 * (∑ P ∈ Td, affineDegree P) :=
          mul_le_mul_of_nonneg_left (piecesOf_le_degree (T := Td) (part := marksOn Γ s))
            (by positivity)
        _ ≤ ∑ P ∈ Td, 133378 * affineDegree (freshImage P) := by
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum
          intro P hP
          obtain ⟨ht, he⟩ := Finset.mem_filter.mp hP
          have hf := (hT P ht).1
          exact h2 P hf.prime hf.extended_prime he hf.birational (hT P ht).2.1
        _ = 133378 * (∑ P ∈ Td.image freshImage, affineDegree P) := by
          rw [Finset.mul_sum, Finset.sum_image (fun P hP R hR h =>
            hinj (Finset.mem_filter.mp hP).1 (Finset.mem_filter.mp hR).1 h)]
        _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)
    rw [Nat.mul_assoc]
    exact_mod_cast hbound

end Continued71

/-! ### Charge assembly and mixed bounds for `Messages2255` + `CutInput2255` -/

theorem assemble_charge_2255 {w Γ s f Q l scale budget}
    (hm : Messages2255 w Γ s) (input : CutInput2255 Γ s f Q l)
    (hscale : 0 < scale) (h2 : MixedBound Γ s f Q l scale budget) :
    scaleDen * Γ.card ≤ scaleNum * chargedPrice (shape f) l scale budget := by
  classical
  have hl := input.positive
  obtain ⟨A, AB, hA, haCover, haCurves, haPoints⟩ := aux_bound_74 input
  obtain ⟨C, CB, hC, hcPos, hcCover, hcBudget⟩ := h2
  obtain ⟨D, F, hD, hF, hdPos, hfPos, hdCover, hdBudget, hfBudget⟩ := continued_bound_74 input
  let aux := A.union.card + AB.card
  let mixed := C.union.card + CB.card
  have cover : Γ ⊆ (A.union ∪ AB) ∪ (C.union ∪ CB) ∪ D.union ∪ F.union := by
    intro γ hγ
    by_cases hh : HighMark f Q l (extend (s γ))
    · have hdeg : (extend (s γ)).natDegree ≤ 133378 := by
        rw [Polynomial.natDegree_map]
        exact hm.degree_le_70 hγ
      rcases highMark_cases hdeg hh with h | h
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (hcCover γ hγ h)))
      · rcases Finset.mem_union.mp (hdCover γ hγ h) with hd | hf
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hd)
        · exact Finset.mem_union_right _ hf
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (haCover γ hγ hh)))
  have card : Γ.card ≤ aux + mixed + D.union.card + F.union.card := by
    refine (Finset.card_le_card cover).trans ?_
    calc
      _ ≤ (((A.union ∪ AB) ∪ (C.union ∪ CB)) ∪ D.union).card + F.union.card :=
        Finset.card_union_le _ _
      _ ≤ ((A.union ∪ AB) ∪ (C.union ∪ CB)).card + D.union.card + F.union.card :=
        Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ (A.union ∪ AB).card + (C.union ∪ CB).card + D.union.card + F.union.card :=
        Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
      _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add_right
        (Nat.add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _)) _) _
  let x := shape f
  have aux_bound : scaleDen * aux ≤ scaleNum *
      ceilDiv (82414 * auxCurves32 x + 2 * 46352 * auxPoints32 x) (32 * 46352) := by
    apply scale_ceilDiv (by decide : 0 < 32)
    have hA' := pieces_curve_capacity_scaled A hm hA
    have hAB' : scaleDen * AB.card ≤ 82453 * (46352 * AB.card) := by
      have := scale_le_of_le (le_refl AB.card); dsimp only [scaleNum] at this; linarith
    change 32 * A.total ≤ auxCurves32 x at haCurves
    change 32 * (AB.card + A.n) ≤ 2 * auxPoints32 x at haPoints
    dsimp only [aux]
    calc
      32 * (scaleDen * (A.union.card + AB.card))
          = 32 * (scaleDen * A.union.card) + 32 * (scaleDen * AB.card) := by ring
      _ ≤ 32 * (82453 * (82414 * A.total + 46352 * A.n)) +
          32 * (82453 * (46352 * AB.card)) :=
        Nat.add_le_add (Nat.mul_le_mul_left 32 hA') (Nat.mul_le_mul_left 32 hAB')
      _ = 82453 * (82414 * (32 * A.total) + 46352 * (32 * (AB.card + A.n))) := by ring
      _ ≤ 82453 * (82414 * auxCurves32 x + 46352 * (2 * auxPoints32 x)) :=
        Nat.mul_le_mul_left 82453 (Nat.add_le_add (Nat.mul_le_mul_left _ haCurves)
          (Nat.mul_le_mul_left _ haPoints))
      _ = 82453 * (82414 * auxCurves32 x + 2 * 46352 * auxPoints32 x) := by ring
  have mixed_bound : l * mixed ≤ ceilDiv budget scale := by
    apply le_ceil hscale
    have hC' := Nat.add_le_add_right (pieces_curve_capacity_integral C hm hC hcPos) CB.card
    have h := (Nat.mul_le_mul_left (scale * l) hC').trans hcBudget
    simpa only [mixed, x, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h
  have curve_bound : l * D.union.card ≤
      ceilDiv ((82414 + 2 * 46352) * membershipDegree x) 46352 := by
    apply le_ceil (by decide)
    have hD' := Nat.mul_le_mul_left l (pieces_curve_capacity_integral D hm hD hdPos)
    change l * D.total ≤ membershipDegree x at hdBudget
    have hD'' : l * D.union.card ≤ 2 * membershipDegree x := by
      rw [Nat.mul_left_comm] at hD'
      omega
    omega
  have main_bound : mixed + D.union.card ≤
      ceilDiv (ceilDiv budget scale +
        ceilDiv ((82414 + 2 * 46352) * membershipDegree x) 46352) l := by
    apply le_ceil hl
    rw [Nat.add_mul, Nat.mul_comm mixed l, Nat.mul_comm D.union.card l]
    exact Nat.add_le_add mixed_bound curve_bound
  have surface_bound : F.union.card ≤ 2 * (133378 * x.b * primaryBox.b) := by
    have hF' := pieces_surface_capacity F hm hF hfPos
    change 2 * F.total ≤ 133378 * x.b * primaryBox.b at hfBudget
    omega
  have hrest : scaleDen * ((mixed + D.union.card) + F.union.card) ≤ scaleNum *
      (ceilDiv (ceilDiv budget scale +
        ceilDiv ((82414 + 2 * 46352) * membershipDegree x) 46352) l +
        2 * (133378 * x.b * primaryBox.b)) :=
    scale_le_of_le (Nat.add_le_add main_bound surface_bound)
  change scaleDen * Γ.card ≤ scaleNum * chargedPrice x l scale budget
  unfold chargedPrice
  calc
    scaleDen * Γ.card ≤ scaleDen * (aux + ((mixed + D.union.card) + F.union.card)) :=
      Nat.mul_le_mul_left _ (by omega)
    _ = scaleDen * aux + scaleDen * ((mixed + D.union.card) + F.union.card) := Nat.mul_add ..
    _ ≤ _ := Nat.add_le_add aux_bound hrest
    _ = _ := by ring

private theorem mixed_old_74 {Γ s f Q l} (input : CutInput2255 Γ s f Q l) :
    MixedBound Γ s f Q l 32 (Low6969Prices.surfaceNumerator32 (shape f).chamber primaryBox) := by
  classical
  have h5chart := h5chart_74
  have h4budget := h4budget_74
  have h5budget := of_children_74 Low6969GeometryCut_2_3_1.proof Low6969GeometryCut_2_3_2.proof
  let point (γ : K) := actualPoint (extend (s γ))
  let marked := Γ.filter (fun γ => MixedMark f Q l (extend (s γ)))
  let assign (γ : marked) : Branch f Q l :=
    Classical.choose (branch_of_mixed (Finset.mem_filter.mp γ.property).2)
  let branches := marked.attach.image assign
  let labels (b : Branch f Q l) :=
    marked.filter (fun γ => ∃ h : γ ∈ marked, assign ⟨γ, h⟩ = b)
  have label_sub (b : Branch f Q l) : labels b ⊆ Γ :=
    (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have contains_label (b : Branch f Q l) (γ : K) (hγ : γ ∈ labels b) :
      b.Contains (point γ) := by
    obtain ⟨h, rfl⟩ := (Finset.mem_filter.mp hγ).2
    exact Classical.choose_spec (branch_of_mixed (Finset.mem_filter.mp h).2)
  have labels_nonempty (b : Branch f Q l) (hb : b ∈ branches) : (labels b).Nonempty := by
    obtain ⟨γ, _, rfl⟩ := Finset.mem_image.mp hb
    exact ⟨γ.val, Finset.mem_filter.mpr ⟨γ.property, γ.property, rfl⟩⟩
  have available (b : Branch f Q l) : ∃ T ⊆ labels b,
      (b.Simple → T = labels b) ∧
      (b ∈ branches → ¬ b.Simple → 0 < T.card ∧ CurveSections (labels b) s T.card ∧
        Demand (labels b) s T) := by
    by_cases hs : b.Simple
    · exact ⟨labels b, Finset.Subset.rfl, fun _ => rfl, fun _ hn => (hn hs).elim⟩
    by_cases hb : b ∈ branches
    · obtain ⟨T, hsub, hd⟩ := maximal_demand (labels b) s (labels_nonempty b hb)
      exact ⟨T, hsub, fun h => (hs h).elim, fun _ _ => hd⟩
    · exact ⟨∅, Finset.empty_subset _, fun h => (hs h).elim, fun h _ => (hb h).elim⟩
  choose demanded demand_sub demand_simple demand_multiple using available
  let points (b : Branch f Q l) := (demanded b).image point
  have points_card (b : Branch f Q l) : (points b).card = (demanded b).card := by
    apply Finset.card_image_of_injOn
    intro γ hγ δ hδ heq
    exact input.distinct (label_sub b (demand_sub b hγ)) (label_sub b (demand_sub b hδ))
      (Polynomial.map_injective embed embed.injective (actualPoint_injective heq))
  have points_on (b : Branch f Q l) (p : JetPoint) (hp : p ∈ points b) : b.Contains p := by
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hp
    exact contains_label b γ (demand_sub b hγ)
  have points_next (b : Branch f Q l) (p : JetPoint) (hp : p ∈ points b) :
      MvPolynomial.eval p b.next = 0 := by
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hp
    apply b.next_actual (contains_label b γ (demand_sub b hγ))
    simpa only [Polynomial.natDegree_map] using input.degree γ (label_sub b (demand_sub b hγ))
  have bound4 := h4budget f Q l input.small input.proper input.box input.positive branches points
    (by
      intro b hb
      obtain ⟨hmember, hnext, hvalue⟩ := chart4_74 input.small b
      refine ⟨hmember, points_on b, ?_⟩
      by_cases hs : b.Simple
      · exact Or.inr ⟨b.next, hnext, b.next_proper hs, points_next b⟩
      rcases (demand_multiple b hb hs).2.2 with hone | ⟨x, a, hwit, heq⟩
      · exact Or.inl (by rw [points_card, hone])
      obtain ⟨D, hD, hEval⟩ := hvalue x a
      obtain ⟨δ, hδ, hδvalue⟩ := hwit
      have hδon := contains_label b δ hδ
      have hproper : D ∉ b.curve := fun hmem =>
        hδvalue ((hEval _ (input.degree δ (label_sub b hδ)) hδon).mp (hδon.1 hmem))
      refine Or.inr ⟨D, hD, hproper, ?_⟩
      intro p hp
      obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hp
      have hvalueγ := (Finset.mem_filter.mp (heq ▸ hγ)).2
      exact (hEval _ (input.degree γ (label_sub b (demand_sub b hγ)))
        (contains_label b γ (demand_sub b hγ))).mpr hvalueγ)
  have bound5 := h5budget f Q l input.small input.proper input.box input.positive branches points
    (by
      intro b hb
      obtain ⟨hgraph, E, H, hE, hEeq, hH, hHeq, hvalue⟩ := h5chart f Q l input.small b
      refine ⟨hgraph, ⟨E, hE, hEeq⟩, points_on b, ?_⟩
      by_cases hs : b.Simple
      · exact Or.inr ⟨H, hH, b.lifted_proper_of_associated hHeq (b.next_proper hs),
          fun p hp hon => b.lifted_zero_of_associated hHeq hon (points_next b p hp)⟩
      rcases (demand_multiple b hb hs).2.2 with hone | ⟨x, a, hwit, heq⟩
      · exact Or.inl (by rw [points_card, hone])
      obtain ⟨D, hD, hEval⟩ := hvalue x a
      obtain ⟨δ, hδ, hδvalue⟩ := hwit
      have hδon := contains_label b δ hδ
      refine Or.inr ⟨D, hD, b.lifted_proper_of_nonzero (point δ) hδon ?_, ?_⟩
      · exact fun hzero => hδvalue ((hEval _ (input.degree δ (label_sub b hδ)) hδon).mp hzero)
      · intro p hp hon
        obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hp
        have hvalueγ := (Finset.mem_filter.mp (heq ▸ hγ)).2
        exact (hEval _ (input.degree γ (label_sub b (demand_sub b hγ))) hon).mpr hvalueγ)
  let simple := branches.filter Branch.Simple
  let multiple := branches.filter (fun b => ¬ b.Simple)
  let e := multiple.equivFin
  let C : Pieces Γ :=
    { n := multiple.card
      piece := fun i => labels (e.symm i).val
      subset := fun i => label_sub (e.symm i).val
      degree := fun i => (demanded (e.symm i).val).card }
  let B := simple.biUnion labels
  have hmultiple (i : Fin C.n) := Finset.mem_filter.mp (e.symm i).property
  refine ⟨C, B,
    fun i => (demand_multiple _ (hmultiple i).1 (hmultiple i).2).2.1,
    fun i => (demand_multiple _ (hmultiple i).1 (hmultiple i).2).1, ?_, ?_⟩
  · intro γ hγ hm
    have hmark : γ ∈ marked := Finset.mem_filter.mpr ⟨hγ, hm⟩
    let b := assign ⟨γ, hmark⟩
    have hb : b ∈ branches := Finset.mem_image.mpr ⟨_, Finset.mem_attach _ _, rfl⟩
    have hlabel : γ ∈ labels b := Finset.mem_filter.mpr ⟨hmark, hmark, rfl⟩
    by_cases hs : b.Simple
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨b, Finset.mem_filter.mpr ⟨hb, hs⟩, hlabel⟩)
    have hbm : b ∈ multiple := Finset.mem_filter.mpr ⟨hb, hs⟩
    apply Finset.mem_union_left _
    refine Finset.mem_biUnion.mpr ⟨e ⟨b, hbm⟩, Finset.mem_univ _, ?_⟩
    change γ ∈ labels (e.symm (e ⟨b, hbm⟩)).val
    simpa only [Equiv.symm_apply_apply] using hlabel
  · have htotal : C.total = ∑ b ∈ multiple, (demanded b).card := by
      calc
        C.total = ∑ b : multiple, (demanded b.val).card :=
          Equiv.sum_comp e.symm (fun b : multiple => (demanded b.val).card)
        _ = _ := by
          rw [Finset.univ_eq_attach]
          exact Finset.sum_attach multiple (fun b => (demanded b).card)
    have hsimple : (∑ b ∈ simple, b.weight * (points b).card) =
        ∑ b ∈ simple, (labels b).card := by
      apply Finset.sum_congr rfl
      intro b hb
      have hs := (Finset.mem_filter.mp hb).2
      rw [points_card, demand_simple b hs, Branch.weight, ite_eq_left hs, one_mul]
    have hmult : (∑ b ∈ multiple, b.weight * (points b).card) = 2 * C.total := by
      rw [htotal, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b hb
      have hs := (Finset.mem_filter.mp hb).2
      rw [points_card, Branch.weight, ite_eq_right hs]
    have hpart : (∑ b ∈ simple, b.weight * (points b).card) +
        (∑ b ∈ multiple, b.weight * (points b).card) =
        ∑ b ∈ branches, b.weight * (points b).card :=
      Finset.sum_filter_add_sum_filter_not _ _ _
    have hB : B.card ≤ ∑ b ∈ simple, (labels b).card := Finset.card_biUnion_le
    have hpay : 2 * C.total + B.card ≤ ∑ b ∈ branches, b.weight * (points b).card := by
      rw [← hpart, hsimple, hmult, Nat.add_comm (∑ b ∈ simple, (labels b).card)]
      exact Nat.add_le_add_left hB _
    change _ ≤ min (budget4 (shape f).chamber) (budget5 (shape f).chamber)
    exact (Nat.mul_le_mul_left (32 * l) hpay).trans (le_min bound4 bound5)

private theorem mixed_bent_74 {Γ s f Q} {l budget : ℕ}
    {R B : Low48BentCycle.Family} [∀ i, Finite (B i)]
    (input : CutInput2255 Γ s f Q l) (hDB : Low6969ActiveCycle.Doubled R B)
    (hfbox : Low6969ActiveCycle.Section R 0 (oldEmbedding (toGeneric f)))
    (hQbox : Low6969ActiveCycle.Section R 1 (oldEmbedding (toGeneric Q)))
    (hchart : ∀ b : Branch f Q l, Low6969ActiveCycle.Chart R b)
    (hbudget : (60 * 32 : ℚ) * Low48BentCycle.mixedDegree B ⊥ Finset.univ ≤ (budget : ℚ)) :
    MixedBound Γ s f Q l (60 * 32) budget := by
  classical
  let point (γ : K) := actualPoint (extend (s γ))
  let marked := Γ.filter (fun γ => MixedMark f Q l (extend (s γ)))
  let assign (γ : marked) : Branch f Q l :=
    Classical.choose (branch_of_mixed (Finset.mem_filter.mp γ.property).2)
  let branches := marked.attach.image assign
  let labels (b : Branch f Q l) :=
    marked.filter (fun γ => ∃ h : γ ∈ marked, assign ⟨γ, h⟩ = b)
  have label_sub (b : Branch f Q l) : labels b ⊆ Γ :=
    (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have contains_label (b : Branch f Q l) (γ : K) (hγ : γ ∈ labels b) :
      b.Contains (point γ) := by
    obtain ⟨h, rfl⟩ := (Finset.mem_filter.mp hγ).2
    exact Classical.choose_spec (branch_of_mixed (Finset.mem_filter.mp h).2)
  have labels_nonempty (b : Branch f Q l) (hb : b ∈ branches) : (labels b).Nonempty := by
    obtain ⟨γ, _, rfl⟩ := Finset.mem_image.mp hb
    exact ⟨γ.val, Finset.mem_filter.mpr ⟨γ.property, γ.property, rfl⟩⟩
  have available (b : Branch f Q l) : ∃ T ⊆ labels b,
      (b.Simple → T = labels b) ∧
      (b ∈ branches → ¬ b.Simple → 0 < T.card ∧ CurveSections (labels b) s T.card ∧
        Demand (labels b) s T) := by
    by_cases hs : b.Simple
    · exact ⟨labels b, Finset.Subset.rfl, fun _ => rfl, fun _ hn => (hn hs).elim⟩
    by_cases hb : b ∈ branches
    · obtain ⟨T, hsub, hd⟩ := maximal_demand (labels b) s (labels_nonempty b hb)
      exact ⟨T, hsub, fun h => (hs h).elim, fun _ _ => hd⟩
    · exact ⟨∅, Finset.empty_subset _, fun h => (hs h).elim, fun h _ => (hb h).elim⟩
  choose demanded demand_sub demand_simple demand_multiple using available
  let points (b : Branch f Q l) := (demanded b).image point
  have points_card (b : Branch f Q l) : (points b).card = (demanded b).card := by
    apply Finset.card_image_of_injOn
    intro γ hγ δ hδ heq
    exact input.distinct (label_sub b (demand_sub b hγ)) (label_sub b (demand_sub b hδ))
      (Polynomial.map_injective embed embed.injective (actualPoint_injective heq))
  have points_on (b : Branch f Q l) (p : JetPoint) (hp : p ∈ points b) : b.Contains p := by
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hp
    exact contains_label b γ (demand_sub b hγ)
  have points_next (b : Branch f Q l) (p : JetPoint) (hp : p ∈ points b) :
      MvPolynomial.eval p b.next = 0 := by
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hp
    apply b.next_actual (contains_label b γ (demand_sub b hγ))
    simpa only [Polynomial.natDegree_map] using input.degree γ (label_sub b (demand_sub b hγ))
  have bound5 := bound_74 hDB f Q l input.small input.proper hfbox hQbox branches points
    (by
      intro b hb
      obtain ⟨hgraph, E, H, hE, hEeq, hH, hHeq, hvalue⟩ := hchart b
      refine ⟨hgraph, ⟨E, hE, hEeq⟩, points_on b, ?_⟩
      by_cases hs : b.Simple
      · exact Or.inr ⟨H, hH, b.lifted_proper_of_associated hHeq (b.next_proper hs),
          fun p hp hon => b.lifted_zero_of_associated hHeq hon (points_next b p hp)⟩
      rcases (demand_multiple b hb hs).2.2 with hone | ⟨x, a, hwit, heq⟩
      · exact Or.inl (by rw [points_card, hone])
      obtain ⟨D, hD, hEval⟩ := hvalue x a
      obtain ⟨δ, hδ, hδvalue⟩ := hwit
      have hδon := contains_label b δ hδ
      refine Or.inr ⟨D, hD, b.lifted_proper_of_nonzero (point δ) hδon ?_, ?_⟩
      · exact fun hzero => hδvalue ((hEval _ (input.degree δ (label_sub b hδ)) hδon).mp hzero)
      · intro p hp hon
        obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hp
        have hvalueγ := (Finset.mem_filter.mp (heq ▸ hγ)).2
        exact (hEval _ (input.degree γ (label_sub b (demand_sub b hγ))) hon).mpr hvalueγ)
  let simple := branches.filter Branch.Simple
  let multiple := branches.filter (fun b => ¬ b.Simple)
  let e := multiple.equivFin
  let C : Pieces Γ :=
    { n := multiple.card
      piece := fun i => labels (e.symm i).val
      subset := fun i => label_sub (e.symm i).val
      degree := fun i => (demanded (e.symm i).val).card }
  let B := simple.biUnion labels
  have hmultiple (i : Fin C.n) := Finset.mem_filter.mp (e.symm i).property
  refine ⟨C, B,
    fun i => (demand_multiple _ (hmultiple i).1 (hmultiple i).2).2.1,
    fun i => (demand_multiple _ (hmultiple i).1 (hmultiple i).2).1, ?_, ?_⟩
  · intro γ hγ hm
    have hmark : γ ∈ marked := Finset.mem_filter.mpr ⟨hγ, hm⟩
    let b := assign ⟨γ, hmark⟩
    have hb : b ∈ branches := Finset.mem_image.mpr ⟨_, Finset.mem_attach _ _, rfl⟩
    have hlabel : γ ∈ labels b := Finset.mem_filter.mpr ⟨hmark, hmark, rfl⟩
    by_cases hs : b.Simple
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨b, Finset.mem_filter.mpr ⟨hb, hs⟩, hlabel⟩)
    have hbm : b ∈ multiple := Finset.mem_filter.mpr ⟨hb, hs⟩
    apply Finset.mem_union_left _
    refine Finset.mem_biUnion.mpr ⟨e ⟨b, hbm⟩, Finset.mem_univ _, ?_⟩
    change γ ∈ labels (e.symm (e ⟨b, hbm⟩)).val
    simpa only [Equiv.symm_apply_apply] using hlabel
  · have htotal : C.total = ∑ b ∈ multiple, (demanded b).card := by
      calc
        C.total = ∑ b : multiple, (demanded b.val).card :=
          Equiv.sum_comp e.symm (fun b : multiple => (demanded b.val).card)
        _ = _ := by
          rw [Finset.univ_eq_attach]
          exact Finset.sum_attach multiple (fun b => (demanded b).card)
    have hsimple : (∑ b ∈ simple, b.weight * (points b).card) =
        ∑ b ∈ simple, (labels b).card := by
      apply Finset.sum_congr rfl
      intro b hb
      have hs := (Finset.mem_filter.mp hb).2
      rw [points_card, demand_simple b hs, Branch.weight, ite_eq_left hs, one_mul]
    have hmult : (∑ b ∈ multiple, b.weight * (points b).card) = 2 * C.total := by
      rw [htotal, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b hb
      have hs := (Finset.mem_filter.mp hb).2
      rw [points_card, Branch.weight, ite_eq_right hs]
    have hpart : (∑ b ∈ simple, b.weight * (points b).card) +
        (∑ b ∈ multiple, b.weight * (points b).card) =
        ∑ b ∈ branches, b.weight * (points b).card :=
      Finset.sum_filter_add_sum_filter_not _ _ _
    have hB : B.card ≤ ∑ b ∈ simple, (labels b).card := Finset.card_biUnion_le
    have hpay : 2 * C.total + B.card ≤ ∑ b ∈ branches, b.weight * (points b).card := by
      rw [← hpart, hsimple, hmult, Nat.add_comm (∑ b ∈ simple, (labels b).card)]
      exact Nat.add_le_add_left hB _
    have hcount := (mul_le_mul_of_nonneg_left bound5 (by norm_num : (0 : ℚ) ≤ 60 * 32)).trans hbudget
    have hcount' : (60 * 32) * l * (∑ b ∈ branches, b.weight * (points b).card) ≤ budget := by
      apply (Nat.cast_le (α := ℚ)).mp
      push_cast
      simpa only [← mul_assoc, show (60 : ℚ) * 32 = 1920 by norm_num] using hcount
    exact (Nat.mul_le_mul_left ((60 * 32) * l) hpay).trans hcount'

private theorem physical_price_2255 {w Γ s f Q l cap} (hm : Messages2255 w Γ s)
    (input : CutInput2255 Γ s f Q l) (hcap : ActiveFits f cap) (hQ : ActiveFits Q 5192) :
    scaleDen * Γ.card ≤ scaleNum * physicalPrice (shape f) l cap := by
  have hbase : scaleDen * Γ.card ≤ scaleNum * physicalPriceOld (shape f) l := by
    rw [price_formula_old]
    exact assemble_charge_2255 hm input (by decide) (mixed_old_74 input)
  by_cases h : tiltedFits (shape f)
  · rw [physicalPrice, ite_eq_left h]
    let p := (shape f).chamber
    have hp := K1_13_7_1.shape_chamber f
    have ht : 1 ≤ p.t := input.small.2.1
    have hCh := Low6969ActiveCycle.caps_chamber hp.1 ht h.1
    have htilt' : scaleDen * Γ.card ≤ scaleNum * physicalPriceTilted (shape f) l := by
      rw [price_formula_tilted]
      refine assemble_charge_2255 hm input (by decide) ?_
      refine mixed_bent_74 (R := Low48BentCycle.rawFamily (Low6969ActiveCycle.caps p))
        (B := Low48BentCycle.capFamily (Low6969ActiveCycle.caps p)) input
        Low6969ActiveCycle.ordinary_doubled ?_ ?_ ?_ ?_
      · exact Low48BentCycle.old_section ⟨le_max_left _ _, le_rfl, le_rfl⟩
      · exact Low48BentCycle.old_section input.box
      · exact Low6969ActiveCycle.ordinary_chart ht
      · exact Low6969ActiveCycle.ordinary_budget hCh
    split_ifs with ha
    · refine scale_min (scale_min hbase htilt') ?_
      rw [price_formula_active]
      have ht3 : 3 ≤ p.t := ha.1
      have hfits := Low6969ActiveCycle.caps_active h ha
      have hc : 4 ≤ Low6969ActiveCycle.baseClip p cap := ha.2.1
      have hK' : Low6969ActiveCycle.baseClip p cap ≤ p.b + p.j - cap :=
        (Low6969ActiveCycle.clip_bounds _ _ _).1
      have hsum : cap + Low6969ActiveCycle.baseClip p cap ≤ p.b + p.j := by omega
      refine assemble_charge_2255 hm input (by decide) ?_
      refine mixed_bent_74 (R := Low6969ActiveCycle.activeRaw p cap)
        (B := Low6969ActiveCycle.activeFamily p cap) input
        (Low6969ActiveCycle.active_doubled hfits) ?_ ?_ ?_ ?_
      · exact Low6969ActiveCycle.old_section_active ⟨le_max_left _ _, le_rfl, le_rfl⟩ hcap hsum
      · exact Low6969ActiveCycle.old_section_active input.box hQ
          (by decide : 5192 + 498 ≤ 4024 + 1679)
      · exact Low6969ActiveCycle.active_chart hcap ha
      · exact Low6969ActiveCycle.active_budget ht3 hfits
    · exact scale_min hbase htilt'
  · simpa only [physicalPrice, ite_eq_right h] using hbase

private theorem smaller_tilted_74 {w Γ s f Q l} (hm : Messages2255 w Γ s)
    (input : CutInput2255 Γ s f Q l) (q : Shape) (hQ : InBox (shape Q) q)
    (hq : Low48BentLattice.Chamber (q, 0)) (hguard : tiltedFits (shape f)) :
    scaleDen * Γ.card ≤ scaleNum * cutPrice (shape f) l (60 * 32) (tiltedSurface (shape f).chamber q) := by
  let p := (shape f).chamber
  have hp := K1_13_7_1.shape_chamber f
  have ht : 1 ≤ p.t := input.small.2.1
  have hCh := Low6969SharedBentCaps.caps_chamber (p := p) hp.1 ht hguard.1 hq
  apply assemble_charge_2255 hm input (by decide : 0 < 60 * 32)
  apply mixed_bent_74 (R := Low48BentCycle.rawFamily (Low6969SharedBentCaps.caps p q))
    (B := Low48BentCycle.capFamily (Low6969SharedBentCaps.caps p q)) input
    Low6969SharedBentCaps.ordinary_doubled
  · exact Low48BentCycle.old_section ⟨le_max_left _ _, le_rfl, le_rfl⟩
  · exact Low48BentCycle.old_section hQ
  · exact Low6969SharedBentCaps.chart q ht
  · exact Low6969SharedBentCaps.ordinary_budget hCh

private theorem smaller_four_74 {w Γ s f Q l} (hm : Messages2255 w Γ s)
    (input : CutInput2255 Γ s f Q l) (q : Shape) (hQ : InBox (shape Q) q)
    (hq : K1_13_6_2_3.ChamberBox q) :
    scaleDen * Γ.card ≤ scaleNum * cutPrice (shape f) l 32 (fourSurface (shape f).chamber q) := by
  classical
  let D : Low6969SharedTally.Data Γ s f Q l Set.univ := Low6969SharedTally.build Set.univ
  have hpoints_card (b : Branch f Q l) : (D.points b).card = (D.demanded b).card := by
    unfold Low6969SharedTally.Data.points
    apply Finset.card_image_of_injOn
    intro γ hγ δ hδ heq
    exact input.distinct (D.label_sub b (D.demand_sub b hγ)) (D.label_sub b (D.demand_sub b hδ))
      (Polynomial.map_injective embed embed.injective (actualPoint_injective heq))
  have hpoints_on (b : Branch f Q l) (p : JetPoint) (hp : p ∈ D.points b) : b.Contains p := by
    unfold Low6969SharedTally.Data.points at hp
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hp
    exact D.label_on b γ (D.demand_sub b hγ)
  have hpoints_next (b : Branch f Q l) (p : JetPoint) (hp : p ∈ D.points b) :
      MvPolynomial.eval p b.next = 0 := by
    unfold Low6969SharedTally.Data.points at hp
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hp
    apply b.next_actual (D.label_on b γ (D.demand_sub b hγ))
    simpa only [Polynomial.natDegree_map] using input.degree γ (D.label_sub b (D.demand_sub b hγ))
  have hfour : ∀ b ∈ D.branches, K1_13_6_2.Box4 (chart (taylorLength + 1) (shape f).chamber) b.member ∧
      (∀ p ∈ D.points b, b.Contains p) ∧ Low6969GeometryCut_2.Slice4 b (D.points b) := by
    intro b hb
    obtain ⟨hmember, hnext, hvalue⟩ := chart4_74 input.small b
    refine ⟨hmember, hpoints_on b, ?_⟩
    by_cases hs : b.Simple
    · exact Or.inr ⟨b.next, hnext, b.next_proper hs, hpoints_next b⟩
    rcases (D.demand_multiple b hb hs).2.2 with hone | ⟨x, a, hwit, heq⟩
    · exact Or.inl (by rw [hpoints_card, hone])
    obtain ⟨E, hE, hEval⟩ := hvalue x a
    obtain ⟨δ, hδ, hδvalue⟩ := hwit
    have hδon := D.label_on b δ hδ
    have hproper : E ∉ b.curve := fun hmem =>
      hδvalue ((hEval _ (input.degree δ (D.label_sub b hδ)) hδon).mp (hδon.1 hmem))
    refine Or.inr ⟨E, hE, hproper, ?_⟩
    intro p hp
    unfold Low6969SharedTally.Data.points at hp
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hp
    have hvalueγ := (Finset.mem_filter.mp (heq ▸ hγ)).2
    exact (hEval _ (input.degree γ (D.label_sub b (D.demand_sub b hγ)))
      (D.label_on b γ (D.demand_sub b hγ))).mpr hvalueγ
  have h := Koala6974.Low2255Geo.SharedCycleFour74.bound_with_cut_74 K1_13_6_2_3_1.proof
    (K1_13_6_2_3_2.of_children
      K1_13_6_2_3_2_1.proof K1_13_6_2_3_2_2.proof K1_13_6_2_3_2_3.proof
      K1_13_6_2_3_2_4.proof K1_13_6_2_3_2_5.proof K1_13_6_2_3_2_6.proof)
    (K1_13_6_2_3_3.of_children K1_13_6_2_3_3_1.proof
      (K1_13_6_2_3_3_2.of_children K1_13_6_2_3_3_2_1.proof K1_13_6_2_3_3_2_2.proof))
    f Q Q l input.small input.proper q hq hQ (fun _ => l)
    D.branches D.points hfour (fun b _ => ⟨b.base, b.high⟩)
  have hh := (le_div_iff₀ (by norm_num : (0 : ℚ) < 32)).mp h
  have hn : 32 * l * (∑ b ∈ D.branches, b.weight * (D.points b).card) ≤
      fourSurface (shape f).chamber q := by
    apply (Nat.cast_le (α := ℚ)).mp
    simp only [fourSurface, Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat]
    simpa only [Nat.cast_mul, ← Finset.mul_sum, mul_comm (32 : ℚ), mul_assoc, mul_left_comm] using hh
  apply assemble_charge_2255 hm input (by decide : 0 < 32)
  let simple := D.branches.filter Branch.Simple
  let multiple := D.branches.filter (fun b => ¬ b.Simple)
  let e := multiple.equivFin
  let C : Pieces Γ :=
    { n := multiple.card
      piece := fun i => D.labels (e.symm i).val
      subset := fun i => D.label_sub (e.symm i).val
      degree := fun i => (D.demanded (e.symm i).val).card }
  let B := simple.biUnion D.labels
  have hmultiple (i : Fin C.n) := Finset.mem_filter.mp (e.symm i).property
  refine ⟨C, B,
    fun i => (D.demand_multiple _ (hmultiple i).1 (hmultiple i).2).2.1,
    fun i => (D.demand_multiple _ (hmultiple i).1 (hmultiple i).2).1, ?_, ?_⟩
  · intro γ hγ hmixed
    obtain ⟨b, hb⟩ := branch_of_mixed hmixed
    obtain ⟨b', hb', hγb'⟩ := D.covered γ hγ ⟨b, Set.mem_univ _, hb⟩
    by_cases hs : b'.Simple
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨b', Finset.mem_filter.mpr ⟨hb', hs⟩, hγb'⟩)
    have hbm : b' ∈ multiple := Finset.mem_filter.mpr ⟨hb', hs⟩
    apply Finset.mem_union_left _
    refine Finset.mem_biUnion.mpr ⟨e ⟨b', hbm⟩, Finset.mem_univ _, ?_⟩
    change γ ∈ D.labels (e.symm (e ⟨b', hbm⟩)).val
    simpa only [Equiv.symm_apply_apply] using hγb'
  · have htotal : C.total = ∑ b ∈ multiple, (D.demanded b).card := by
      calc
        C.total = ∑ b : multiple, (D.demanded b.val).card :=
          Equiv.sum_comp e.symm (fun b : multiple => (D.demanded b.val).card)
        _ = _ := by
          rw [Finset.univ_eq_attach]
          exact Finset.sum_attach multiple (fun b => (D.demanded b).card)
    have hsimple : (∑ b ∈ simple, b.weight * (D.points b).card) =
        ∑ b ∈ simple, (D.labels b).card := by
      apply Finset.sum_congr rfl
      intro b hb
      have hs := (Finset.mem_filter.mp hb).2
      rw [hpoints_card, D.demand_simple b hs, Branch.weight, ite_eq_left hs, one_mul]
    have hmult : (∑ b ∈ multiple, b.weight * (D.points b).card) = 2 * C.total := by
      rw [htotal, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b hb
      have hs := (Finset.mem_filter.mp hb).2
      rw [hpoints_card, Branch.weight, ite_eq_right hs]
    have hpart : (∑ b ∈ simple, b.weight * (D.points b).card) +
        (∑ b ∈ multiple, b.weight * (D.points b).card) =
        ∑ b ∈ D.branches, b.weight * (D.points b).card :=
      Finset.sum_filter_add_sum_filter_not _ _ _
    have hB : B.card ≤ ∑ b ∈ simple, (D.labels b).card := Finset.card_biUnion_le
    have hpay : 2 * C.total + B.card ≤ ∑ b ∈ D.branches, b.weight * (D.points b).card := by
      rw [← hpart, hsimple, hmult, Nat.add_comm (∑ b ∈ simple, (D.labels b).card)]
      exact Nat.add_le_add_left hB _
    exact (Nat.mul_le_mul_left (32 * l) hpay).trans hn

/-- Uniform contracted price for ANY bank witness with `TrueWeightLE P 539235879` (Case A & B). -/
theorem price_of_witness_floor_2255 {w : I → K} {Γ : Finset K} {s : K → Polynomial K}
    {P H f : Row 4} {k a l active : ℕ} (hm : Messages2255 w Γ s) (hsmall : SmallFactor74 f)
    (hactive : ActiveFits f active) (hchar : f.degreeOf 3 < K1.p)
    (hon : ∀ γ ∈ Γ, OnFactor f (extend (s γ)))
    (hoff : ∀ γ ∈ Γ, atJet H (extend (s γ)) ≠ 0)
    (hP : P ≠ 0) (hH : H ≠ 0) (hc : IsRelPrime f H) (hpos : 0 < l) (hl : l ≤ k - a)
    (hbox : InBox (shape P) primaryBox) (hweight : TrueWeightLE P weightCutoff74)
    (htaper : ActiveFits P 5192) (hord : ∀ γ ∈ Γ, OrderAt P (extend (s γ)) k)
    (divH : H ^ k ∣ P) (divF : f ^ a ∣ P) (exactF : ¬ f ^ (a + 1) ∣ P) :
    ∀ h : Shape, InBox h (shape H) → scaleDen * Γ.card ≤ scaleNum * contractedPrice (shape f) h l active := by
  intro h hfloor
  obtain ⟨Q, hproper, hboxQ, hweightQ, hactiveQ, horderQ⟩ :=
    exists_divided_cut_gen hP hH hsmall.1 hsmall.2.1 hchar hc hl hbox hweight htaper divH divF exactF
  have hQP : InBox (shape Q) primaryBox :=
    ⟨hboxQ.1.trans (Nat.sub_le _ _), hboxQ.2.1.trans (Nat.sub_le _ _),
      hboxQ.2.2.trans (Nat.sub_le _ _)⟩
  have horder (γ) (hγ : γ ∈ Γ) := horderQ _ (hoff γ hγ) (hord γ hγ)
  have hfloorQ : InBox (shape Q) (residualBox h l) :=
    ⟨hboxQ.1.trans (Nat.sub_le_sub_left (Nat.mul_le_mul_left l hfloor.1) _),
      hboxQ.2.1.trans (Nat.sub_le_sub_left (Nat.mul_le_mul_left l hfloor.2.1) _),
      hboxQ.2.2.trans (Nat.sub_le_sub_left (Nat.mul_le_mul_left l hfloor.2.2) _)⟩
  let q := chamberHull (residualBox h l)
  have hQ : InBox (shape Q) q := hull_includes hfloorQ
  have hch := hull_valid (residualBox h l)
  have input : CutInput2255 Γ s f Q l :=
    ⟨hm.distinct, fun γ hγ => hm.degree_le_70 hγ, hsmall, hon, hpos, hproper, hQP, hweightQ, horder⟩
  have hold := physical_price_2255 hm input hactive hactiveQ
  have hfour : scaleDen * Γ.card ≤ scaleNum * (if 0 < q.t then min (physicalPrice (shape f) l active)
      (cutPrice (shape f) l 32 (fourSurface (shape f).chamber q))
    else physicalPrice (shape f) l active) := by
    split
    next ht => exact scale_min hold (smaller_four_74 hm input q hQ ⟨hch.1, hch.2.1, ht⟩)
    next => exact hold
  unfold contractedPrice
  split
  next hg => exact scale_min hfour (smaller_tilted_74 hm input q hQ hch hg)
  next => exact hfour

/-! ### Shared-price and precise-cover infrastructure for Case A (`CutInput` + `Messages2255`) -/

section Shared2255
open scoped Classical
open Low6969SharedPrice (Rate RateFits)
open Low6969SharedTally (Data hasBranch)
open Low6969SharedTallyNew (tally)
open Low6969SharedTallyOld (orderCost auxiliaryCap continuedCap surfaceCap)
open Low6969SharedPersistent (Persistent)
open Low6969SharedRational (FractionJet toGeometric clear_denominators fraction_geometric)
open Low6969SharedShapeRank (ambient contactSpace cutoff ambient_dim cutoff_dim hasse_C_mul)

private def HighOrder (f : Row 4) (k : ℕ) (P : Ideal GeoJets) : Prop :=
  ∃ h : P.IsPrime, @VanishesTo _ _ P h (toGeneric f) (k + 1)

private theorem hasBranch_of_mixed {f Q l g S} (h : MixedMark f Q l g)
    (hs : ∀ P, (∃ r, K1_13_6.HighChart f Q l g P r) → P ∈ S) : hasBranch f Q l S g := by
  obtain ⟨surf, r, hz, hE, C, hC, hP, hterminal⟩ := h
  have hr : MvPolynomial.eval (actualPoint g) (toGeneric (separant ((separant^[r]) f))) ≠ 0 := by
    rw [Low6969GeometryCut_2.eval_actualPoint]
    exact fun hzero => hz.regular (Low6969GeometryCut_2.genericCoeffs_injective (by simpa using hzero))
  have hc : toGeneric (separant ((separant^[r]) f)) ∉ C := fun hmem => hr (hP hmem)
  let b : Branch f Q l := ⟨surf, r, hz.base, hz.high, hz.chart, hz.invariant, hE, C, hC, hc, hterminal⟩
  exact ⟨b, hs surf ⟨r, hz⟩, hP, hr⟩

private theorem cap_coords_74 {Q : Row 4} {r : ℕ}
    (hQ : ∀ m ∈ Q.support, Low6969ShapeGate.fits r m) (i : Fin 3) :
    Low6969SharedPrice.coord (shape Q) i ≤ r * Low6969SharedPrice.coord Low6969SharedPrice.slope i := by
  rw [Low6969SharedChooseCut.weight_coord]
  apply Finset.sup_le
  intro m hm
  have hs := hQ m hm
  fin_cases i
  · exact hs.1
  · exact hs.2.1
  · simpa [Finsupp.weight_eq_sum, Finsupp.sum_fintype, Low6969SharedPrice.coord,
      Low6969SharedPrice.slope, Pi.single_apply] using hs.2.2

private theorem thirdCut_count_2255 {Γ s w f Q l} (hmsg : Messages2255 w Γ s)
    (input : CutInput2255 Γ s f Q l) (surfaces : Finset (Ideal GeoJets)) (R : Row 4)
    (origin : ∀ P ∈ surfaces, ∃ h : (intersectionIdeal f Q).IsMinimalPrime P,
      (l : ℕ∞) ≤ cycleLength (intersectionIdeal f Q) P h.isPrime)
    (hwidth : (shape R).b ≤ primaryBox.b)
    (hproper : ∀ P ∈ surfaces, toGeneric R ∉ P)
    (hzero : ∀ γ ∈ Γ, atJet R (extend (s γ)) = 0) :
    (Γ.filter fun γ => Low6969SharedThirdCut.Marked f Q l surfaces (extend (s γ))).card ≤
      Low6969SharedPrice.nonsharedFee (shape f) l := by
  classical
  obtain ⟨C, hC, hpos, hcover, hdegree⟩ :=
    Koala6974.Low2255Shared.ThirdCut74.cover_74 input surfaces R origin hwidth hproper hzero
  have hsub : (Γ.filter fun γ => Low6969SharedThirdCut.Marked f Q l surfaces (extend (s γ))) ⊆
      C.union := fun γ hγ => hcover _ (mem_filter.mp hγ).1 (mem_filter.mp hγ).2
  apply (card_le_card hsub).trans ((pieces_curve_capacity_integral C hmsg hC hpos).trans ?_)
  unfold Low6969SharedPrice.nonsharedFee ceilDiv
  apply (Nat.le_div_iff_mul_le input.positive).mpr
  let numerator := 2 * (shape f).b * primaryBox.b ^ 2 * Low6969SharedThirdCut.chartWidth f
  change (2 * C.total) * l ≤ numerator + l - 1
  have hc : (2 * C.total) * l ≤ numerator := by
    simpa only [numerator, pow_two, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      using Nat.mul_le_mul_left 2 hdegree
  have hl := input.positive
  omega

private theorem thirdCut_count_precise_2255 {Γ s w f Q l} (hmsg : Messages2255 w Γ s)
    (input : CutInput2255 Γ s f Q l) (surfaces : Finset (Ideal GeoJets)) (R : Row 4)
    (origin : ∀ P ∈ surfaces, ∃ h : (intersectionIdeal f Q).IsMinimalPrime P,
      (l : ℕ∞) ≤ cycleLength (intersectionIdeal f Q) P h.isPrime)
    (hwidth : (shape R).b ≤ primaryBox.b)
    (hproper : ∀ P ∈ surfaces, toGeneric R ∉ P)
    (hzero : ∀ γ ∈ Γ, atJet R (extend (s γ)) = 0) :
    scaleDen * (Γ.filter fun γ => Low6969SharedThirdCut.Marked f Q l surfaces (extend (s γ))).card ≤
      scaleNum * Low6969SharedThirdCut.preciseFee (shape f) l := by
  classical
  obtain ⟨C, hC, _hpos, hcover, hdegree, hnum⟩ :=
    Koala6974.Low2255Shared.ThirdCut74.cover_precise_74 input surfaces R origin hwidth hproper hzero
  have hsub : (Γ.filter fun γ => Low6969SharedThirdCut.Marked f Q l surfaces (extend (s γ))) ⊆
      C.union := fun γ hγ => hcover _ (mem_filter.mp hγ).1 (mem_filter.mp hγ).2
  have hraw := pieces_curve_capacity_scaled C hmsg hC
  have htotal := Nat.mul_le_mul_left Low6969Prices.errors hdegree
  have hparts := Nat.mul_le_mul_left Low6969Prices.incidenceGap hnum
  have hbound : l * (scaleDen * C.union.card) ≤
      82453 * ((Low6969Prices.errors * Low6969SharedThirdCut.chartWidth f + Low6969Prices.incidenceGap) *
        ((shape f).b * primaryBox.b * primaryBox.b)) := by
    have step := Nat.add_le_add htotal hparts
    calc
      l * (scaleDen * C.union.card)
          ≤ l * (82453 * (Low6969Prices.errors * C.total + Low6969Prices.incidenceGap * C.n)) :=
        Nat.mul_le_mul_left l hraw
      _ = 82453 * (Low6969Prices.errors * (l * C.total) + Low6969Prices.incidenceGap * (l * C.n)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left 82453 (step.trans_eq (by ring))
  have hprec : scaleDen * C.union.card ≤ scaleNum *
      ceilDiv ((Low6969Prices.errors * Low6969SharedThirdCut.chartWidth f + Low6969Prices.incidenceGap) *
        ((shape f).b * primaryBox.b * primaryBox.b)) (Low6969Prices.incidenceGap * l) := by
    rw [Nat.mul_comm Low6969Prices.incidenceGap l]
    exact scale_ceilDiv input.positive hbound
  have quick := scale_le_of_le (thirdCut_count_2255 hmsg input surfaces R origin hwidth hproper hzero)
  unfold Low6969SharedThirdCut.preciseFee
  exact scale_min quick ((Nat.mul_le_mul_left _ (card_le_card hsub)).trans hprec)

private theorem cover_split_2255 {w Γ s f Q l} (hm : Messages2255 w Γ s)
    (input : CutInput2255 Γ s f Q l) :
    ∃ U : Finset K, U.card ≤ Low6969SharedPrice.nonsharedFee (shape f) l ∧
      ∀ γ ∈ Γ, MixedMark f Q l (extend (s γ)) → γ ∈ U ∨
        hasBranch f Q l {P | Persistent Γ s P} (extend (s γ)) := by
  classical
  let mins := (intersectionIdeal f Q).finite_minimalPrimes_of_isNoetherianRing
  let S := mins.toFinset.filter (fun P => ¬ Persistent Γ s P ∧
    ∃ h : (intersectionIdeal f Q).IsMinimalPrime P,
      (l : ℕ∞) ≤ cycleLength (intersectionIdeal f Q) P h.isPrime)
  obtain ⟨R, hR, hAvoid⟩ := Low6969SharedPersistent.common_avoider Γ s S
    (fun P hP => (Finset.mem_filter.mp hP).2.1)
  let U := Γ.filter (fun γ => Low6969SharedThirdCut.Marked f Q l S (extend (s γ)))
  have hU : U.card ≤ Low6969SharedPrice.nonsharedFee (shape f) l :=
    thirdCut_count_2255 hm input S R (fun P hP => (Finset.mem_filter.mp hP).2.2) hR.1 hAvoid hR.2
  refine ⟨U, hU, ?_⟩
  intro γ hγ hMixed
  by_cases h : γ ∈ U
  · exact Or.inl h
  · refine Or.inr (hasBranch_of_mixed hMixed ?_)
    intro P hP
    obtain ⟨r, hchart⟩ := hP
    by_contra hn
    have hP' : P ∈ S := Finset.mem_filter.mpr
      ⟨mins.mem_toFinset.mpr hchart.base, hn, hchart.base, hchart.high⟩
    exact h (Finset.mem_filter.mpr ⟨hγ, P, hP', r, hchart⟩)

private theorem cover_split_precise_2255 {w Γ s f Q l} (hm : Messages2255 w Γ s)
    (input : CutInput2255 Γ s f Q l) :
    ∃ U : Finset K, scaleDen * U.card ≤ scaleNum * Low6969SharedThirdCut.preciseFee (shape f) l ∧
      ∀ γ ∈ Γ, MixedMark f Q l (extend (s γ)) → γ ∈ U ∨
        hasBranch f Q l {P | Persistent Γ s P} (extend (s γ)) := by
  classical
  let mins := (intersectionIdeal f Q).finite_minimalPrimes_of_isNoetherianRing
  let S := mins.toFinset.filter (fun P => ¬ Persistent Γ s P ∧
    ∃ h : (intersectionIdeal f Q).IsMinimalPrime P,
      (l : ℕ∞) ≤ cycleLength (intersectionIdeal f Q) P h.isPrime)
  obtain ⟨R, hR, hAvoid⟩ := Low6969SharedPersistent.common_avoider Γ s S
    (fun P hP => (Finset.mem_filter.mp hP).2.1)
  let U := Γ.filter (fun γ => Low6969SharedThirdCut.Marked f Q l S (extend (s γ)))
  have hU : scaleDen * U.card ≤ scaleNum * Low6969SharedThirdCut.preciseFee (shape f) l :=
    thirdCut_count_precise_2255 hm input S R (fun P hP => (Finset.mem_filter.mp hP).2.2)
      hR.1 hAvoid hR.2
  refine ⟨U, hU, ?_⟩
  intro γ hγ hMixed
  by_cases h : γ ∈ U
  · exact Or.inl h
  · refine Or.inr (hasBranch_of_mixed hMixed ?_)
    intro P hP
    obtain ⟨r, hchart⟩ := hP
    by_contra hn
    have hP' : P ∈ S := Finset.mem_filter.mpr
      ⟨mins.mem_toFinset.mpr hchart.base, hn, hchart.base, hchart.high⟩
    exact h (Finset.mem_filter.mpr ⟨hγ, P, hP', r, hchart⟩)

theorem cover_counts_2255 {w Γ s f Q l} (hm : Messages2255 w Γ s)
    (input : CutInput2255 Γ s f Q l) (data : Data Γ s f Q l {P | Persistent Γ s P}) :
    ∃ a c d : ℕ,
      scaleDen * Γ.card ≤ scaleNum * (a + c + d + tally data data.branches +
        Low6969SharedPrice.nonsharedFee (shape f) l) ∧
      a ≤ auxiliaryCap (shape f) ∧ l * c ≤ continuedCap (shape f) ∧ d ≤ surfaceCap (shape f) := by
  classical
  obtain ⟨U, hU, hUC⟩ := cover_split_2255 hm input
  obtain ⟨A, B, hA, hAC, hAB, hAB'⟩ := aux_bound_74 input
  obtain ⟨C, E, hC, hEC, hCP, hCB⟩ := Koala6974.Low2255Shared.Tally74.data_pieces data input
  obtain ⟨D, F, hD, hF, hDP, hFP, hDF, hDB, hFB⟩ := continued_bound_74 input
  let a := auxiliaryCap (shape f)
  let c := D.union.card
  let d := F.union.card
  have hCover : Γ ⊆ ((A.union ∪ B) ∪ (C.union ∪ E)) ∪ (D.union ∪ F.union) ∪ U := by
    intro γ hγ
    by_cases hh : HighMark f Q l (extend (s γ))
    · have hdeg : (extend (s γ)).natDegree ≤ physicalDegree := by
        rw [Polynomial.natDegree_map]
        exact hm.degree_le_70 hγ
      rcases highMark_cases hdeg hh with h | h
      · rcases hUC γ hγ h with hU | hP
        · exact Finset.mem_union_right _ hU
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (hCP γ hγ hP)))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hDF γ hγ h))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (hAC γ hγ hh)))
  have hM : C.union.card + E.card ≤ tally data data.branches := by
    have hCC := pieces_curve_capacity_integral C hm hC hEC
    change 2 * C.total + E.card ≤ tally data data.branches at hCB
    omega
  have hAuxScaled : scaleDen * (A.union.card + B.card) ≤ scaleNum * a := by
    dsimp only [a]
    unfold auxiliaryCap
    apply scale_ceilDiv (by decide : 0 < 32)
    have hA' := pieces_curve_capacity_scaled A hm hA
    have hB' : scaleDen * B.card ≤ 82453 * (46352 * B.card) := by
      have := scale_le_of_le (le_refl B.card); dsimp only [scaleNum] at this; linarith
    calc
      32 * (scaleDen * (A.union.card + B.card))
          = 32 * (scaleDen * A.union.card) + 32 * (scaleDen * B.card) := by ring
      _ ≤ 32 * (82453 * (82414 * A.total + 46352 * A.n)) + 32 * (82453 * (46352 * B.card)) :=
        Nat.add_le_add (Nat.mul_le_mul_left 32 hA') (Nat.mul_le_mul_left 32 hB')
      _ = 82453 * (82414 * (32 * A.total) + 46352 * (32 * (B.card + A.n))) := by ring
      _ ≤ 82453 * (82414 * auxCurves32 (shape f) + 46352 * (2 * auxPoints32 (shape f))) :=
        Nat.mul_le_mul_left 82453 (Nat.add_le_add (Nat.mul_le_mul_left _ hAB)
          (Nat.mul_le_mul_left _ hAB'))
      _ = 82453 * (82414 * auxCurves32 (shape f) + 2 * 46352 * auxPoints32 (shape f)) := by ring
  have hCardRaw : Γ.card ≤ (A.union.card + B.card) +
      (c + d + tally data data.branches + Low6969SharedPrice.nonsharedFee (shape f) l) := by
    have h0 := Finset.card_le_card hCover
    have h1 := Finset.card_union_le (((A.union ∪ B) ∪ (C.union ∪ E)) ∪ (D.union ∪ F.union)) U
    have h2 := Finset.card_union_le ((A.union ∪ B) ∪ (C.union ∪ E)) (D.union ∪ F.union)
    have h3 := Finset.card_union_le (A.union ∪ B) (C.union ∪ E)
    have h4 := Finset.card_union_le A.union B
    have h5 := Finset.card_union_le C.union E
    have h6 := Finset.card_union_le D.union F.union
    dsimp only [c, d]
    omega
  have hCard : scaleDen * Γ.card ≤ scaleNum * (a + c + d + tally data data.branches +
      Low6969SharedPrice.nonsharedFee (shape f) l) := by
    calc
      scaleDen * Γ.card ≤ scaleDen * ((A.union.card + B.card) +
          (c + d + tally data data.branches + Low6969SharedPrice.nonsharedFee (shape f) l)) :=
        Nat.mul_le_mul_left _ hCardRaw
      _ = scaleDen * (A.union.card + B.card) + scaleDen *
          (c + d + tally data data.branches + Low6969SharedPrice.nonsharedFee (shape f) l) := Nat.mul_add ..
      _ ≤ scaleNum * a + scaleNum *
          (c + d + tally data data.branches + Low6969SharedPrice.nonsharedFee (shape f) l) :=
        Nat.add_le_add hAuxScaled (scale_le_of_le le_rfl)
      _ = _ := by ring
  have hCurve : l * c ≤ continuedCap (shape f) := by
    unfold continuedCap
    apply le_ceil (by decide)
    have hD' := Nat.mul_le_mul_left l (pieces_curve_capacity_integral D hm hD hDP)
    change l * D.total ≤ membershipDegree (shape f) at hDB
    have hD'' : l * c ≤ 2 * membershipDegree (shape f) := by
      rw [Nat.mul_left_comm] at hD'
      dsimp only [c]
      omega
    omega
  have hSurface : d ≤ surfaceCap (shape f) := by
    change F.union.card ≤ 2 * (133378 * (shape f).b * primaryBox.b)
    have hF' := pieces_surface_capacity F hm hF hFP
    change 2 * F.total ≤ 133378 * (shape f).b * primaryBox.b at hFB
    exact hF'.trans ((show 4 * F.total = 2 * (2 * F.total) by ring).le.trans
      (Nat.mul_le_mul_left 2 hFB))
  exact ⟨a, c, d, hCard, le_rfl, hCurve, hSurface⟩

theorem cover_counts_precise_2255 {w Γ s f Q l} (hm : Messages2255 w Γ s)
    (input : CutInput2255 Γ s f Q l) (data : Data Γ s f Q l {P | Persistent Γ s P}) :
    ∃ a c d : ℕ,
      scaleDen * Γ.card ≤ scaleNum * (a + c + d + tally data data.branches +
        Low6969SharedThirdCut.preciseFee (shape f) l) ∧
      a ≤ auxiliaryCap (shape f) ∧ l * c ≤ continuedCap (shape f) ∧ d ≤ surfaceCap (shape f) := by
  classical
  obtain ⟨U, hU, hUC⟩ := cover_split_precise_2255 hm input
  obtain ⟨A, B, hA, hAC, hAB, hAB'⟩ := aux_bound_74 input
  obtain ⟨C, E, hC, hEC, hCP, hCB⟩ := Koala6974.Low2255Shared.Tally74.data_pieces data input
  obtain ⟨D, F, hD, hF, hDP, hFP, hDF, hDB, hFB⟩ := continued_bound_74 input
  let a := auxiliaryCap (shape f)
  let c := D.union.card
  let d := F.union.card
  have hCover : Γ ⊆ ((A.union ∪ B) ∪ (C.union ∪ E)) ∪ (D.union ∪ F.union) ∪ U := by
    intro γ hγ
    by_cases hh : HighMark f Q l (extend (s γ))
    · have hdeg : (extend (s γ)).natDegree ≤ physicalDegree := by
        rw [Polynomial.natDegree_map]
        exact hm.degree_le_70 hγ
      rcases highMark_cases hdeg hh with h | h
      · rcases hUC γ hγ h with hU | hP
        · exact Finset.mem_union_right _ hU
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (hCP γ hγ hP)))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hDF γ hγ h))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (hAC γ hγ hh)))
  have hM : C.union.card + E.card ≤ tally data data.branches := by
    have hCC := pieces_curve_capacity_integral C hm hC hEC
    change 2 * C.total + E.card ≤ tally data data.branches at hCB
    omega
  have hAuxScaled : scaleDen * (A.union.card + B.card) ≤ scaleNum * a := by
    dsimp only [a]
    unfold auxiliaryCap
    apply scale_ceilDiv (by decide : 0 < 32)
    have hA' := pieces_curve_capacity_scaled A hm hA
    have hB' : scaleDen * B.card ≤ 82453 * (46352 * B.card) := by
      have := scale_le_of_le (le_refl B.card); dsimp only [scaleNum] at this; linarith
    calc
      32 * (scaleDen * (A.union.card + B.card))
          = 32 * (scaleDen * A.union.card) + 32 * (scaleDen * B.card) := by ring
      _ ≤ 32 * (82453 * (82414 * A.total + 46352 * A.n)) + 32 * (82453 * (46352 * B.card)) :=
        Nat.add_le_add (Nat.mul_le_mul_left 32 hA') (Nat.mul_le_mul_left 32 hB')
      _ = 82453 * (82414 * (32 * A.total) + 46352 * (32 * (B.card + A.n))) := by ring
      _ ≤ 82453 * (82414 * auxCurves32 (shape f) + 46352 * (2 * auxPoints32 (shape f))) :=
        Nat.mul_le_mul_left 82453 (Nat.add_le_add (Nat.mul_le_mul_left _ hAB)
          (Nat.mul_le_mul_left _ hAB'))
      _ = 82453 * (82414 * auxCurves32 (shape f) + 2 * 46352 * auxPoints32 (shape f)) := by ring
  have hCardRaw : Γ.card ≤ (A.union.card + B.card) + (c + d + tally data data.branches) + U.card := by
    have h0 := Finset.card_le_card hCover
    have h1 := Finset.card_union_le (((A.union ∪ B) ∪ (C.union ∪ E)) ∪ (D.union ∪ F.union)) U
    have h2 := Finset.card_union_le ((A.union ∪ B) ∪ (C.union ∪ E)) (D.union ∪ F.union)
    have h3 := Finset.card_union_le (A.union ∪ B) (C.union ∪ E)
    have h4 := Finset.card_union_le A.union B
    have h5 := Finset.card_union_le C.union E
    have h6 := Finset.card_union_le D.union F.union
    dsimp only [c, d]
    omega
  have hCard : scaleDen * Γ.card ≤ scaleNum * (a + c + d + tally data data.branches +
      Low6969SharedThirdCut.preciseFee (shape f) l) := by
    calc
      scaleDen * Γ.card ≤ scaleDen * ((A.union.card + B.card) + (c + d + tally data data.branches) + U.card) :=
        Nat.mul_le_mul_left _ hCardRaw
      _ = scaleDen * (A.union.card + B.card) + scaleDen * (c + d + tally data data.branches) +
          scaleDen * U.card := by ring
      _ ≤ scaleNum * a + scaleNum * (c + d + tally data data.branches) +
          scaleNum * Low6969SharedThirdCut.preciseFee (shape f) l :=
        Nat.add_le_add (Nat.add_le_add hAuxScaled (scale_le_of_le le_rfl)) hU
      _ = _ := by ring
  have hCurve : l * c ≤ continuedCap (shape f) := by
    unfold continuedCap
    apply le_ceil (by decide)
    have hD' := Nat.mul_le_mul_left l (pieces_curve_capacity_integral D hm hD hDP)
    change l * D.total ≤ membershipDegree (shape f) at hDB
    have hD'' : l * c ≤ 2 * membershipDegree (shape f) := by
      rw [Nat.mul_left_comm] at hD'
      dsimp only [c]
      omega
    omega
  have hSurface : d ≤ surfaceCap (shape f) := by
    change F.union.card ≤ 2 * (133378 * (shape f).b * primaryBox.b)
    have hF' := pieces_surface_capacity F hm hF hFP
    change 2 * F.total ≤ 133378 * (shape f).b * primaryBox.b at hFB
    exact hF'.trans ((show 4 * F.total = 2 * (2 * F.total) by ring).le.trans
      (Nat.mul_le_mul_left 2 hFB))
  exact ⟨a, c, d, hCard, le_rfl, hCurve, hSurface⟩

/-- C7 (un-scaled gate tally): as `cover_counts_precise_2255`, but the direct label count
`tally data data.branches` (`hM : C.union.card + E.card ≤ tally …`) is NOT multiplied by
`scaleNum / scaleDen`; only the incidence-transferred terms are. -/
theorem cover_counts_unscaled_2255 {w Γ s f Q l} (hm : Messages2255 w Γ s)
    (input : CutInput2255 Γ s f Q l) (data : Data Γ s f Q l {P | Persistent Γ s P}) :
    ∃ a c d : ℕ,
      scaleDen * Γ.card ≤ scaleNum * (a + c + d +
        Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * tally data data.branches ∧
      a ≤ auxiliaryCap (shape f) ∧ l * c ≤ continuedCap (shape f) ∧ d ≤ surfaceCap (shape f) := by
  classical
  obtain ⟨U, hU, hUC⟩ := cover_split_precise_2255 hm input
  obtain ⟨A, B, hA, hAC, hAB, hAB'⟩ := aux_bound_74 input
  obtain ⟨C, E, hC, hEC, hCP, hCB⟩ := Koala6974.Low2255Shared.Tally74.data_pieces data input
  obtain ⟨D, F, hD, hF, hDP, hFP, hDF, hDB, hFB⟩ := continued_bound_74 input
  let a := auxiliaryCap (shape f)
  let c := D.union.card
  let d := F.union.card
  have hCover : Γ ⊆ ((A.union ∪ B) ∪ (C.union ∪ E)) ∪ (D.union ∪ F.union) ∪ U := by
    intro γ hγ
    by_cases hh : HighMark f Q l (extend (s γ))
    · have hdeg : (extend (s γ)).natDegree ≤ physicalDegree := by
        rw [Polynomial.natDegree_map]
        exact hm.degree_le_70 hγ
      rcases highMark_cases hdeg hh with h | h
      · rcases hUC γ hγ h with hU | hP
        · exact Finset.mem_union_right _ hU
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (hCP γ hγ hP)))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hDF γ hγ h))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (hAC γ hγ hh)))
  have hM : C.union.card + E.card ≤ tally data data.branches := by
    have hCC := pieces_curve_capacity_integral C hm hC hEC
    change 2 * C.total + E.card ≤ tally data data.branches at hCB
    omega
  have hAuxScaled : scaleDen * (A.union.card + B.card) ≤ scaleNum * a := by
    dsimp only [a]
    unfold auxiliaryCap
    apply scale_ceilDiv (by decide : 0 < 32)
    have hA' := pieces_curve_capacity_scaled A hm hA
    have hB' : scaleDen * B.card ≤ 82453 * (46352 * B.card) := by
      have := scale_le_of_le (le_refl B.card); dsimp only [scaleNum] at this; linarith
    calc
      32 * (scaleDen * (A.union.card + B.card))
          = 32 * (scaleDen * A.union.card) + 32 * (scaleDen * B.card) := by ring
      _ ≤ 32 * (82453 * (82414 * A.total + 46352 * A.n)) + 32 * (82453 * (46352 * B.card)) :=
        Nat.add_le_add (Nat.mul_le_mul_left 32 hA') (Nat.mul_le_mul_left 32 hB')
      _ = 82453 * (82414 * (32 * A.total) + 46352 * (32 * (B.card + A.n))) := by ring
      _ ≤ 82453 * (82414 * auxCurves32 (shape f) + 46352 * (2 * auxPoints32 (shape f))) :=
        Nat.mul_le_mul_left 82453 (Nat.add_le_add (Nat.mul_le_mul_left _ hAB)
          (Nat.mul_le_mul_left _ hAB'))
      _ = 82453 * (82414 * auxCurves32 (shape f) + 2 * 46352 * auxPoints32 (shape f)) := by ring
  have hCardRaw : Γ.card ≤ (A.union.card + B.card) + (c + d + tally data data.branches) + U.card := by
    have h0 := Finset.card_le_card hCover
    have h1 := Finset.card_union_le (((A.union ∪ B) ∪ (C.union ∪ E)) ∪ (D.union ∪ F.union)) U
    have h2 := Finset.card_union_le ((A.union ∪ B) ∪ (C.union ∪ E)) (D.union ∪ F.union)
    have h3 := Finset.card_union_le (A.union ∪ B) (C.union ∪ E)
    have h4 := Finset.card_union_le A.union B
    have h5 := Finset.card_union_le C.union E
    have h6 := Finset.card_union_le D.union F.union
    dsimp only [c, d]
    omega
  have hCard : scaleDen * Γ.card ≤ scaleNum * (a + c + d +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * tally data data.branches := by
    calc
      scaleDen * Γ.card ≤ scaleDen * ((A.union.card + B.card) + (c + d + tally data data.branches) + U.card) :=
        Nat.mul_le_mul_left _ hCardRaw
      _ = scaleDen * (A.union.card + B.card) + scaleDen * (c + d) +
          scaleDen * U.card + scaleDen * tally data data.branches := by ring
      _ ≤ scaleNum * a + scaleNum * (c + d) +
          scaleNum * Low6969SharedThirdCut.preciseFee (shape f) l +
          scaleDen * tally data data.branches :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hAuxScaled (scale_le_of_le le_rfl)) hU)
          (le_refl _)
      _ = _ := by ring
  have hCurve : l * c ≤ continuedCap (shape f) := by
    unfold continuedCap
    apply le_ceil (by decide)
    have hD' := Nat.mul_le_mul_left l (pieces_curve_capacity_integral D hm hD hDP)
    change l * D.total ≤ membershipDegree (shape f) at hDB
    have hD'' : l * c ≤ 2 * membershipDegree (shape f) := by
      rw [Nat.mul_left_comm] at hD'
      dsimp only [c]
      omega
    omega
  have hSurface : d ≤ surfaceCap (shape f) := by
    change F.union.card ≤ 2 * (133378 * (shape f).b * primaryBox.b)
    have hF' := pieces_surface_capacity F hm hF hFP
    change 2 * F.total ≤ 133378 * (shape f).b * primaryBox.b at hFB
    exact hF'.trans ((show 4 * F.total = 2 * (2 * F.total) by ring).le.trans
      (Nat.mul_le_mul_left 2 hFB))
  exact ⟨a, c, d, hCard, le_rfl, hCurve, hSurface⟩

private theorem exists_small_2255 {w Γ s} (hm : Messages2255 w Γ s)
    (surfaces : Finset (Ideal GeoJets)) (hp : ∀ P ∈ surfaces, Persistent Γ s P) :
    ∃ r : ℕ, 0 < r ∧ ∃ Q : FractionJet, Q ≠ 0 ∧
      (∀ m ∈ Q.support, Low6969ShapeGate.fits r m) ∧
      ∀ P ∈ surfaces, ∀ a : Fin 4 →₀ ℕ, multiOrder a < r →
        hassePartial a (toGeometric Q) ∈ P := by
  have hbank := bank_layers_2255 hm surfaces hp
  let N := 1 + primaryCutoff / Low6969Prices.layerWidth
  have hgate := Low6969ShapeGate.loss_bound N
  have h : (∑ i ∈ range N, (Module.finrank GenericField ambient -
      Module.finrank GenericField (cutoff (i + 1)))) <
      ∑ i ∈ range N, Module.finrank GenericField (contactSpace surfaces (i + 1)) := by
    simp only [ambient_dim, cutoff_dim]
    exact hgate.trans_lt ((by decide : Low6969ShapeGate.slopeCap < layerNeed).trans_le hbank)
  obtain ⟨i, _, Q, hQ, hmem, ht⟩ :=
    @Shared50ShapeRankBase.exists_nonzero_overlap GenericField ↥ambient ℕ
      inferInstance inferInstance inferInstance inferInstance (range N)
      (fun i => contactSpace surfaces (i + 1)) (fun i => cutoff (i + 1)) h
  refine ⟨i + 1, by omega, Q.val, fun hz => hQ (Subtype.ext hz), ?_, hmem⟩
  intro m hm'
  exact (Finset.mem_filter.mp ((MvPolynomial.mem_restrictSupport_iff GenericField).mp ht hm')).2

private theorem exists_polynomial_2255 {w Γ s} (hm : Messages2255 w Γ s)
    (surfaces : Finset (Ideal GeoJets)) (hp : ∀ P ∈ surfaces, Persistent Γ s P) :
    ∃ r : ℕ, 0 < r ∧ ∃ Q : Row 4, Q ≠ 0 ∧
      (∀ m ∈ Q.support, Low6969ShapeGate.fits r m) ∧
      ∀ P ∈ surfaces, ∀ a : Fin 4 →₀ ℕ, multiOrder a < r →
        hassePartial a (toGeneric Q) ∈ P := by
  obtain ⟨r, hr, U, hU, hs, ho⟩ := exists_small_2255 hm surfaces hp
  obtain ⟨d, Q, _, hS, hQ⟩ := clear_denominators U
  refine ⟨r, hr, Q, ?_, fun m hm' => hs m (hS ▸ hm'), ?_⟩
  · intro hz
    apply hU
    rw [hz, MvPolynomial.support_zero] at hS
    exact MvPolynomial.support_eq_empty.mp hS.symm
  · intro P hP a ha
    rw [← fraction_geometric, hQ, map_mul, toGeometric, MvPolynomial.map_C, hasse_C_mul]
    exact P.mul_mem_left _ (ho P hP a ha)

private theorem exists_cut_2255 {w Γ s} (hm : Messages2255 w Γ s)
    (f : Row 4) (hf : Irreducible f) (hpos : 0 < f.totalDegree)
    (multiplicityCap : ℕ) (pivot : Fin 3)
    (hguard : multiplicityCap * Low6969SharedPrice.coord Low6969SharedPrice.slope pivot <
      Low6969SharedPrice.coord (shape f) pivot)
    (surfaces : Finset (Ideal GeoJets))
    (hp : ∀ P ∈ surfaces, Persistent Γ s P)
    (hh : ∀ P ∈ surfaces, Low6969SharedChooseCut.SuitableSurface f multiplicityCap P) :
    ∃ r a : ℕ, 0 < r ∧ 0 < r - multiplicityCap * a ∧ ∃ G : Row 4, G ≠ 0 ∧ ¬ f ∣ G ∧
      (∀ i, a * Low6969SharedPrice.coord (shape f) i + Low6969SharedPrice.coord (shape G) i ≤
        r * Low6969SharedPrice.coord Low6969SharedPrice.slope i) ∧
      ∀ P ∈ surfaces, ∃ h : (intersectionIdeal f G).IsMinimalPrime P,
        @VanishesTo _ _ P h.isPrime (toGeneric G) (r - multiplicityCap * a) ∧
        ((r - multiplicityCap * a : ℕ) : ℕ∞) ≤ cycleLength (intersectionIdeal f G) P h.isPrime := by
  obtain ⟨r, hr, Q, hQ, hs, ho⟩ := exists_polynomial_2255 hm surfaces hp
  obtain ⟨a, G, hfac, hG, hind⟩ := Low6969SharedChooseCut.valuation_factorization hf.ne_zero hpos hQ
  have hbound (i : Fin 3) : a * Low6969SharedPrice.coord (shape f) i +
      Low6969SharedPrice.coord (shape G) i ≤
      r * Low6969SharedPrice.coord Low6969SharedPrice.slope i := by
    rw [← Low6969SharedChooseCut.shape_product hf.ne_zero hG hfac i]
    exact cap_coords_74 hs i
  have hres : 0 < r - multiplicityCap * a :=
    Shared50ShapeRankBase.residual_order_pos hr hguard ((Nat.le_add_right _ _).trans (hbound pivot))
  refine ⟨r, a, hr, hres, G, hG, hind, hbound, ?_⟩
  intro P hP
  have hdata := hh P hP
  letI := hdata.prime
  have hmap : toGeneric Q = (toGeneric f) ^ a * toGeneric G := by
    simp [hfac, toGeneric, map_mul, map_pow]
  have hGo : VanishesTo P (toGeneric G) (r - multiplicityCap * a) := by
    apply Shared50OrderDivision.vanishesTo_of_pow_mul_hasse P hdata.low
    rw [← hmap]
    exact ho P hP
  have hmin := Low6969SharedChooseCut.minimal_pair hf hind hdata.height hdata.contains
    (Low6969SharedChooseCut.mem_of_order hres hGo)
  exact ⟨hmin, hGo, K1_13_6_1_2.cycleLength_ge_order hdata.height hdata.contains hGo⟩

private theorem high_weight_2255 {Γ s f Q l} (data : Data Γ s f Q l {P | Persistent Γ s P})
    (input : CutInput2255 Γ s f Q l) (k : ℕ) (b : Branch f Q l) (hb : b ∈ data.branches) :
    ((if HighOrder f k b.surface then (k + 1) * l else l : ℕ) : ℕ∞) ≤
      cycleLength (intersectionIdeal f Q) b.surface b.base.isPrime := by
  by_cases h : HighOrder f k b.surface
  · simp only [if_pos h]
    obtain ⟨_, hf⟩ := h
    have hQ := Low6969SharedPersistent.local_order (data.allowed b hb) input.box input.order
    exact Shared50Multiplicity.cycleLength_ge_product_of_minimal b.base
      (K1_13_6_3_6.toGeneric_ne_zero input.small.1.ne_zero)
      (K1_13_7_1.proper_generic f Q input.small.1 input.proper) hf hQ
  · simp only [if_neg h]
    exact b.high

private theorem sum_weights_2255 {Γ s f Q l S} (data : Data Γ s f Q l S) (k : ℕ) :
    let high := data.branches.filter (fun b => HighOrder f k b.surface)
    let low := data.branches.filter (fun b => ¬ HighOrder f k b.surface)
    orderCost data (fun P => if HighOrder f k P then (k + 1) * l else l) =
      l * (tally data low + (k + 1) * tally data high) := by
  classical
  let p (b : Branch f Q l) := HighOrder f k b.surface
  let w (b : Branch f Q l) := (if p b then (k + 1) * l else l) * (b.weight * (data.points b).card)
  change ∑ b ∈ data.branches, w b = _
  rw [← Finset.sum_filter_add_sum_filter_not data.branches p w]
  rw [Nat.mul_add, ← Nat.mul_assoc]
  unfold tally
  rw [Finset.mul_sum, Finset.mul_sum]
  have hh : ∑ b ∈ data.branches.filter p, w b =
      ∑ b ∈ data.branches.filter p, (l * (k + 1)) * (b.weight * (data.points b).card) := by
    apply Finset.sum_congr rfl
    intro b hb
    simp only [w, if_pos (Finset.mem_filter.mp hb).2, Nat.mul_comm l (k + 1)]
  have hl : ∑ b ∈ data.branches.filter (fun b => ¬ p b), w b =
      ∑ b ∈ data.branches.filter (fun b => ¬ p b), l * (b.weight * (data.points b).card) := by
    apply Finset.sum_congr rfl
    intro b hb
    simp only [w, if_neg (Finset.mem_filter.mp hb).2]
  rw [hh, hl, Nat.add_comm]

private theorem final_fee_2255 {x : Shape} {l cap aux curves surfaces L H : ℕ}
    (u : Rate)
    (hold : aux + curves + surfaces + (L + (u.split + 1) * H) ≤ physicalPrice x l cap)
    (hbase : aux + curves + surfaces ≤ Low6969SharedPrice.additiveBase x l)
    (hlow : L ≤ u.amount) :
    aux + curves + surfaces + (L + H) + Low6969SharedPrice.nonsharedFee x l ≤
      Low6969SharedPrice.price x l cap u := by
  unfold Low6969SharedPrice.price
  apply Nat.add_le_add_right
  apply le_ceil (by omega)
  calc
    _ = (aux + curves + surfaces + (L + (u.split + 1) * H)) +
        u.split * (aux + curves + surfaces) + u.split * L := by ring
    _ ≤ physicalPrice x l cap + u.split * Low6969SharedPrice.additiveBase x l +
        u.split * u.amount := Nat.add_le_add
          (Nat.add_le_add hold (Nat.mul_le_mul_left _ hbase)) (Nat.mul_le_mul_left _ hlow)
    _ ≤ _ := Nat.le_add_right _ _

/-- Shared-surface price for `Messages2255` and Case A `ProperCut f Γ s l`. -/
theorem shared_price_2255 {w Γ s} (hm : Messages2255 w Γ s) (f : Row 4) (hf : SmallFactor74 f)
    (cap : ℕ) (hcap : ActiveFits f cap) (hOn : ∀ γ ∈ Γ, OnFactor f (extend (s γ)))
    (l : ℕ) (hl : 0 < l) (hCut : ProperCut74 f Γ s l) (u : Rate) (hu : RateFits (shape f) u) :
    scaleDen * Γ.card ≤ scaleNum * Low6969SharedPrice.price (shape f) l cap u := by
  classical
  obtain ⟨Q, hproper, hbox, hweight, hQ, horder⟩ := hCut
  have input : CutInput2255 Γ s f Q l :=
    ⟨hm.distinct, fun γ hγ => hm.degree_le_70 hγ, hf, hOn, hl, hproper, hbox, hweight, horder⟩
  let data : Data Γ s f Q l {P | Persistent Γ s P} := Low6969SharedTally.build _
  let low := data.branches.filter (fun b => ¬ HighOrder f u.split b.surface)
  let high := data.branches.filter (fun b => HighOrder f u.split b.surface)
  let L := tally data low
  let H := tally data high
  have hLow : L ≤ u.amount := by
    let P := low.image Branch.surface
    have memP (b : Branch f Q l) (hb : b ∈ low) : b.surface ∈ P := Finset.mem_image.mpr ⟨b, hb, rfl⟩
    have hp : ∀ p ∈ P, Persistent Γ s p := by
      intro p hp
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hp
      exact data.allowed b (Finset.mem_filter.mp hb).1
    have hs : ∀ p ∈ P, Low6969SharedChooseCut.SuitableSurface f u.split p := by
      intro p hp
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hp
      refine ⟨b.base.isPrime, ?_, b.base.le (Ideal.subset_span (by simp)), ?_⟩
      · exact pair_height (K1_13_6_3_6.toGeneric_ne_zero input.small.1.ne_zero)
          (K1_13_7_1.proper_generic f Q input.small.1 input.proper) b.base
      · exact fun hh => (Finset.mem_filter.mp hb).2 ⟨b.base.isPrime, hh⟩
    have hfpos : 0 < f.totalDegree := lt_of_lt_of_le input.small.2.1
      (MvPolynomial.degreeOf_le_totalDegree _ _)
    obtain ⟨r, a, _, hn, G, _, hGprop, hGbox, hGcut⟩ :=
      exists_cut_2255 hm f input.small.1 hfpos u.split u.pivot hu.2.2.1 P hp hs
    have hshape_valid : K1_13_8.Valid (shape f) := Koala6974.Low2255Shared.shape_valid_74 input.small
    exact Koala6974.Low2255Shared.TallyNew74.count_74 data input low (Finset.filter_subset _ _) G hGprop u hu r a hn
      hshape_valid hGbox (fun b hb => hGcut _ (memP b hb))
  have hSum : tally data data.branches = L + H := by
    unfold L H low high tally
    rw [Nat.add_comm]
    exact (Finset.sum_filter_add_sum_filter_not data.branches
      (fun b => HighOrder f u.split b.surface) _).symm
  obtain ⟨a, c, d, hCard, hAux, hCurve, hSurface⟩ := cover_counts_2255 hm input data
  rw [hSum] at hCard
  let weight (P : Ideal GeoJets) :=
    if HighOrder f u.split P then (u.split + 1) * l else l
  have hW : l * (L + (u.split + 1) * H) ≤ orderCost data weight := (sum_weights_2255 data u.split).ge
  have hold := Koala6974.Low2255Shared.TallyOld74.physical_bound_74 data input cap hcap hQ weight
    (high_weight_2255 data input u.split) hAux hCurve hSurface hW
  have hbase := Low6969SharedTallyOld.additive_le hl hAux hCurve hSurface
  exact hCard.trans (Nat.mul_le_mul_left scaleNum (final_fee_2255 u hold hbase hLow))

end Shared2255

end

end Koala6974.Low2255Prices
