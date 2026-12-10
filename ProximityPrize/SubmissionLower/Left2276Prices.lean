import ProximityPrize.SubmissionLower.Left2276Shared

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 200000

/-!
# LeftBank 2256-2276 Polymorphic Non-Gate, Shave-1A/1C, and Bank-12 Shared Pricing

Unscaled exact-Nat pricing layer for `A = 179,691`, `M.overhead ≤ 2276` (`GAP = 46,344`,
`ERR = 82,453`, `L = 133,379`), polymorphic in the primary box `qBox` (covering BOTH Bank 4
`primaryBox4 = ⟨4024, 1679, 500⟩` and Bank 12 `primaryBox12 = ⟨12072, 5179, 1726⟩`):

1. `exists_divided_cut_2276`: polymorphic divided cut without `ActiveFits`.
2. `aux_bound_2276`: polymorphic Shave-1A (`1 < l`) and standard (`l = 1`) auxiliary bound.
3. `continued_bound_2276`: polymorphic continued bound using `W + 293 * qBox.b + 3 < K1.p`.
4. `price_of_witness_2276`: polymorphic non-gate price (ordinary + contracted + tilted).
5. `cover_counts_4_2276` and `cover_counts_12_2276`: chamber-aware Shave-1A + Shave-1C
   cover-count theorems for Bank 4 (`PersistentBox`) and Bank 12 (`PersistentBox12`).
6. `shared_price_2276`: Bank-12 slope `(62, 28, 7)` shared-surface price matching
   `best_shared_price_slope` bit-for-bit.
-/

namespace Koala6974.Left2276Prices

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
open K1_13_6_1_2 (VanishesTo pair_height multiOrder hassePartial map_hassePartial hasse_inBox
  hasse_atJet_eq_zero cycleLength_pos cycleLength_ge_order)
open K1_13_6_1_4 (FullChamber pair_dimension curve_of_proper_cut surfaceDegree)
open K1_13_7_1 (toGeneric_fits proper_generic shape_chamber)
open Low6969Prices (TrueWeightLE physicalDegree taylorLength tiltedFits tiltedSurface)
open Low6969GeometryCut (MixedMark ContinuedMark membershipTest highMark_cases le_ceil)
open Low6969GeometryCut_2 (Branch branch_of_mixed)
open Low6969RetainedCut (chamberHull hull_includes hull_valid)
open Low6969SharedPrice (Rate coord)
open Low6969SharedTally (Data hasBranch)
open Low6969SharedTallyNew (tally)
open Low6969SharedTallyOld (orderCost)
open Low6969SharedRational (FractionJet toGeometric clear_denominators fraction_geometric)
open Low6969SharedShapeRank (hasse_C_mul)
open Koala6974.Left2276Base (gap2276 err2276 anchorCutoff2276
  primaryBox4 primaryCutoff4 weightCutoff4
  primaryBox12 primaryCutoff12 weightCutoff12 layerCount12 layerNeed12
  Messages2276 SmallFactor2276 CutInput2276 ProperCut4 ProperCut12
  pieces_curve_capacity_2276 pieces_curve_capacity_integral_2276 pieces_surface_capacity_2276
  ambient12 ambient12_dim contactSpace12 vanishingBox12 PersistentBox12
  common_avoider_box12 local_order_box12 bank_layers_box_12)
open Koala6974.Left2276Geo.Cut1 (recover_curve_2276)
open Koala6974.Left2276Geo.Cut3 (cutCycle_gen_2276)
open Koala6974.Left2276Shared.Tally2276 (data_pieces)
open Koala6974.Left2276Shared.TallyOld2276 (surfaceNumerator32Gen surface_budget_gen bent_budget_gen)
open Koala6974.Left2276Shared.Slope12 (slope12 RateFits12)
open Koala6974.Left2276Shared.TallyNew2276 (count_slope12_2276)
open Koala6974.Left2276Shared.Bank12Gate (boxSpace12 boxSpace12_dim shp_le_of_mem_boxSpace12
  slope12_cutoff_loss_lt_layerNeed12)
open Koala6974.Left2276Shared (shape_valid_2276)
open Koala6974.Shave1A (hasse_hasse_atJet_eq_zero proper_divisor_weighted)
open Koala6974.Shave1C (PersistentBox common_avoider_box)
open scoped BigOperators Polynomial ENat Classical

/-! ### 1. Exact Unscaled Pricing Formulae -/

def residualBoxGen (qBox h : Shape) (l : ℕ) : Shape :=
  ⟨qBox.b - l * h.b, qBox.j - l * h.j, qBox.t - l * h.t⟩

def membershipDegreeGen (x q : Shape) : ℕ :=
  x.b * q.b * (chart (taylorLength + 1) x.chamber).b

def continuedCapGen (x q : Shape) : ℕ :=
  ceilDiv ((err2276 + 2 * gap2276) * membershipDegreeGen x q) gap2276

def surfaceCapGen (x q : Shape) : ℕ :=
  2 * (physicalDegree * x.b * q.b)

def auxCurves32Gen (x q : Shape) (l : ℕ) : ℕ :=
  let p := x.chamber
  let h := chart taylorLength p
  if 1 < l then
    ceilDiv (mixed32 p q q h) (l - 1) + 2 * mixed32 p q p h + 2 * x.t * mixed32 p p p h
  else
    mixed32 p q (q.plus (p.scale 4)) h + 2 * x.t * mixed32 p p p h

def auxPoints32Gen (x q : Shape) (l : ℕ) : ℕ :=
  let p := x.chamber
  if 1 < l then
    ceilDiv (mixed32 p q q p) (l - 1) + 2 * mixed32 p q p p + 2 * x.t * mixed32 p p p p
  else
    mixed32 p q (q.plus (p.scale 4)) p + 2 * x.t * mixed32 p p p p

def auxLowMultPoints32Gen (x q : Shape) : ℕ :=
  mixed32 x.chamber q q q

def auxCapGen (x q : Shape) (l : ℕ) : ℕ :=
  if 1 < l then
    ceilDiv (err2276 * auxCurves32Gen x q l +
      gap2276 * (2 * auxPoints32Gen x q l + auxLowMultPoints32Gen x q)) (32 * gap2276)
  else
    ceilDiv (err2276 * auxCurves32Gen x q l + 2 * gap2276 * auxPoints32Gen x q l) (32 * gap2276)

def additiveBaseGen (x q : Shape) (l : ℕ) : ℕ :=
  ceilDiv (continuedCapGen x q) l + surfaceCapGen x q + auxCapGen x q l

def preciseFee1CGen (x q qR : Shape) (l : ℕ) : ℕ :=
  let p := x.chamber
  let h := chart taylorLength p
  ceilDiv (err2276 * mixed32 p q qR h + 2 * gap2276 * mixed32 p q qR p) (32 * gap2276 * l)

def bestSurfaceCapGen (x q : Shape) : ℕ :=
  let s0 := ceilDiv (surfaceNumerator32Gen x.chamber q) 32
  if tiltedFits x then min s0 (ceilDiv (tiltedSurface x.chamber q) 1920) else s0

def physicalPriceGen (x q : Shape) (l : ℕ) : ℕ :=
  ceilDiv (bestSurfaceCapGen x q + continuedCapGen x q) l + surfaceCapGen x q + auxCapGen x q l

def bestContractedSurfaceCapGen (x h q : Shape) (l : ℕ) : ℕ :=
  let qh := chamberHull (residualBoxGen q h l)
  let s0 := ceilDiv (surfaceNumerator32Gen x.chamber q) 32
  let s1 := if 0 < qh.t then min s0 (ceilDiv (surfaceNumerator32Gen x.chamber qh) 32) else s0
  if tiltedFits x then
    let s2 := min s1 (ceilDiv (tiltedSurface x.chamber q) 1920)
    if 0 < qh.t then min s2 (ceilDiv (tiltedSurface x.chamber qh) 1920) else s2
  else s1

def nonGatePrice2276 (x h q : Shape) (l : ℕ) : ℕ :=
  ceilDiv (bestContractedSurfaceCapGen x h q l + continuedCapGen x q) l +
    surfaceCapGen x q + auxCapGen x q l

def sharedPrice2276 (x : Shape) (l : ℕ) (u : Rate) : ℕ :=
  ceilDiv (physicalPriceGen x primaryBox4 l + u.split * additiveBaseGen x primaryBox4 l +
    u.split * u.amount + 1) (u.split + 1) + preciseFee1CGen x primaryBox4 primaryBox12 l

theorem additive_le_gen {x q : Shape} {l a c d : ℕ} (hl : 0 < l)
    (ha : a ≤ auxCapGen x q l) (hc : l * c ≤ continuedCapGen x q)
    (hd : d ≤ surfaceCapGen x q) :
    a + c + d ≤ additiveBaseGen x q l := by
  have hc' : c ≤ ceilDiv (continuedCapGen x q) l :=
    le_ceil hl (by simpa only [Nat.mul_comm] using hc)
  unfold additiveBaseGen
  omega

/-! ### 2. Polymorphic Divided Cut (`exists_divided_cut_2276`) -/

section DividedCut2276
open P0_9_3_2 (translateTop topHasse topHasse_zero topHasse_coeff source_support sum_add_top
  total_add_top apply_add_top erase_top_add topHasse_order exact_hasse_not_dvd)
open KoalaRetainedCut (orderAt_off_quotient)

private theorem weight_of_factor_2276 {P G : Row 4} {D : ℕ} (hP : P ≠ 0) (hG : G ∣ P)
    (hw : TrueWeightLE P D) : TrueWeightLE G D := by
  let e := MvPolynomial.optionEquivRight Geom (Fin 4)
  have hd := map_dvd e.symm.toRingHom hG
  have hn : e.symm P ≠ 0 := fun h => hP (e.symm.injective (h.trans (map_zero _).symm))
  exact (LowProfile6969.trueWeight_iff G).mpr <|
    (weightedTotalDegree_le_of_dvd _ hd hn).trans ((LowProfile6969.trueWeight_iff P).mp hw)

private theorem topHasse_bounds_2276 (box : Shape) (T a : ℕ) (P : Row 4)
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

private theorem topHasse_one_not_dvd_2276 (f : Row 4) (hf : Irreducible f)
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

private theorem weightedTotalDegree_pow_eq (wgt : Fin 4 → ℕ) {H : Row 4} (hH : H ≠ 0) (k : ℕ) :
    MvPolynomial.weightedTotalDegree wgt (H ^ k) = k * MvPolynomial.weightedTotalDegree wgt H := by
  induction k with
  | zero => rw [pow_zero, zero_mul, ← MvPolynomial.C_1, MvPolynomial.weightedTotalDegree_C]
  | succ k ih =>
    rw [pow_succ, MvPolynomial.weightedTotalDegree_mul _ _ _ (pow_ne_zero _ hH) hH, ih, Nat.succ_mul]

private theorem residual_box_gen {qBox : Shape} {H G : Row 4} {k l : ℕ}
    (hl : l ≤ k) (hH : H ≠ 0) (hG : G ≠ 0) (hb : InBox (shape (H ^ k * G)) qBox) :
    InBox (shape G) (residualBoxGen qBox (shape H) l) := by
  have hHk : H ^ k ≠ 0 := pow_ne_zero k hH
  have hB : k * (shape H).b + (shape G).b ≤ qBox.b := by
    have h1 := hb.1
    change (H ^ k * G).totalDegree ≤ qBox.b at h1
    rw [← MvPolynomial.weightedTotalDegree_one, MvPolynomial.weightedTotalDegree_mul _ _ _ hHk hG,
        weightedTotalDegree_pow_eq _ hH, MvPolynomial.weightedTotalDegree_one,
        MvPolynomial.weightedTotalDegree_one] at h1
    exact h1
  have hJ : k * (shape H).j + (shape G).j ≤ qBox.j := by
    have h1 := hb.2.1
    change indexDegree (H ^ k * G) ≤ qBox.j at h1
    rw [K1_13_1.indexDegree_eq, MvPolynomial.weightedTotalDegree_mul _ _ _ hHk hG,
        weightedTotalDegree_pow_eq _ hH] at h1
    simpa only [shape, K1_13_1.indexDegree_eq] using h1
  have hT : k * (shape H).t + (shape G).t ≤ qBox.t := by
    have h1 := hb.2.2
    change (H ^ k * G).degreeOf 3 ≤ qBox.t at h1
    rw [← MvPolynomial.weightedTotalDegree_piSingle, MvPolynomial.weightedTotalDegree_mul _ _ _ hHk hG,
        weightedTotalDegree_pow_eq _ hH, MvPolynomial.weightedTotalDegree_piSingle,
        MvPolynomial.weightedTotalDegree_piSingle] at h1
    exact h1
  have hlb := Nat.mul_le_mul_right (shape H).b hl
  have hlj := Nat.mul_le_mul_right (shape H).j hl
  have hlt := Nat.mul_le_mul_right (shape H).t hl
  exact ⟨by dsimp [residualBoxGen]; omega, by dsimp [residualBoxGen]; omega,
    by dsimp [residualBoxGen]; omega⟩

theorem exists_divided_cut_2276 {qBox : Shape} {P H f : Row 4} {k a l B : ℕ}
    (hP : P ≠ 0) (hH : H ≠ 0)
    (hf : Irreducible f) (htop : 0 < f.degreeOf 3) (hchar : f.degreeOf 3 < K1.p)
    (hc : IsRelPrime f H) (hl : l ≤ k - a)
    (hb : InBox (shape P) qBox) (hw : TrueWeightLE P B)
    (divH : H ^ k ∣ P) (divF : f ^ a ∣ P) (exactF : ¬ f ^ (a + 1) ∣ P) :
    ∃ Q : Row 4, (¬ f ∣ Q) ∧ InBox (shape Q) (residualBoxGen qBox (shape H) l) ∧
      TrueWeightLE Q B ∧
      ∀ S : Polynomial Geom, atJet H S ≠ 0 → OrderAt P S k → OrderAt Q S l := by
  obtain ⟨G, rfl⟩ := divH
  have hn : G ≠ 0 := right_ne_zero_of_mul hP
  have hGb := residual_box_gen (hl.trans (Nat.sub_le k a)) hH hn hb
  have hGw := weight_of_factor_2276 hP (dvd_mul_left G (H ^ k)) hw
  have hdiv : f ^ a ∣ G := hc.pow.dvd_of_dvd_mul_left divF
  have hnext : ¬ f ^ (a + 1) ∣ G := fun hd => exactF (hd.trans (dvd_mul_left G _))
  have hnd := exact_hasse_not_dvd translateTop topHasse_zero f G a
    (UniqueFactorizationMonoid.irreducible_iff_prime.mp hf)
    (topHasse_one_not_dvd_2276 f hf htop hchar) hdiv hnext
  obtain ⟨boxQ, weightQ⟩ := topHasse_bounds_2276 _ _ a G hGb hGw
  refine ⟨topHasse a G, hnd, boxQ, weightQ, ?_⟩
  intro S hS hPS m hm
  have hor := orderAt_off_quotient hS hPS
  exact hl.trans (topHasse_order a k G S hor m hm)

end DividedCut2276

/-! ### 3. Polymorphic Shave-1A + Standard Auxiliary Bound (`aux_bound_2276`) -/

section Aux2276
open P0_9_6_1 (chart_cut derivative_proper)
open K1_13_7_1 (topAt topAt_coeff eval_topAt topView_separant)

private theorem hassePartial_zero_row (F : Row 4) : hassePartial 0 F = F := by
  unfold hassePartial
  simp only [tsub_zero, Finsupp.zero_apply, Nat.choose_zero_right, Nat.cast_one,
    Finset.prod_const_one, mul_one]
  exact (MvPolynomial.as_sum F).symm

private theorem multiOrder_zero_fin4 : multiOrder (0 : Fin 4 →₀ ℕ) = 0 := by
  simp [multiOrder]

private theorem lowHasse_order_gen {qBox : Shape} {f Q : Row 4} {l : ℕ} {surface : Ideal GeoJets}
    (hZ : (intersectionIdeal f Q).IsMinimalPrime surface)
    (hf : Irreducible f) (hproper : ¬ f ∣ Q) (hbox : InBox (shape Q) qBox) :
    ∃ v : ℕ, 0 < v ∧ v ≤ (shape f).b * qBox.b ∧
      cycleLength (intersectionIdeal f Q) surface hZ.isPrime = (v : ℕ∞) ∧
      (v < l → ∃ a : Fin 4 →₀ ℕ, multiOrder a ≤ v ∧
        toGeneric (hassePartial a Q) ∉ surface ∧
        InBox (shape (hassePartial a Q)) qBox ∧
        ∀ S, OrderAt Q S l → ∀ b : Fin 4 →₀ ℕ, multiOrder b < l - v →
          atJet (hassePartial b (hassePartial a Q)) S = 0) := by
  let _ : surface.IsPrime := hZ.isPrime
  have hf0 : toGeneric f ≠ 0 := P0_9_6_1_1.toGeneric_ne_zero hf.ne_zero
  have hrel := proper_generic f Q hf hproper
  have hheight : surface.height = 2 := pair_height hf0 hrel hZ
  have hdeg (P : Row 4) : (toGeneric P).totalDegree ≤ (shape P).b :=
    Finset.sup_mono (MvPolynomial.support_map_subset _ _)
  have hup : cycleLength (intersectionIdeal f Q) surface hZ.isPrime ≤
      (↑((shape f).b * qBox.b) : ℕ∞) :=
    (K1_13_6_1_2_1.proof _ _ _ hZ hf0 hrel).trans
      (by exact_mod_cast Nat.mul_le_mul (hdeg f) ((hdeg Q).trans hbox.1))
  have hnotop : cycleLength (intersectionIdeal f Q) surface hZ.isPrime ≠ ⊤ :=
    ne_of_lt (hup.trans_lt (ENat.natCast_lt_top _))
  let v := (cycleLength (intersectionIdeal f Q) surface hZ.isPrime).toNat
  have hv : cycleLength (intersectionIdeal f Q) surface hZ.isPrime = (v : ℕ∞) :=
    (ENat.natCast_toNat hnotop).symm
  have hpos := cycleLength_pos hZ.isPrime hZ.le
  rw [hv] at hpos hup
  refine ⟨v, by exact_mod_cast hpos, by exact_mod_cast hup, hv, ?_⟩
  intro hl
  have hcut : ∃ a : Fin 4 →₀ ℕ, multiOrder a < v + 1 ∧ toGeneric (hassePartial a Q) ∉ surface := by
    by_contra! hn
    have horder : VanishesTo surface (toGeneric Q) (v + 1) := by
      apply K1_13_6_1_2_2.proof _ surface (v + 1) hheight
      intro a ha
      change hassePartial a (MvPolynomial.map K1_13_6.genericCoeffs Q) ∈ surface
      rw [← map_hassePartial K1_13_6.genericCoeffs a Q]
      exact hn a ha
    have hfp : toGeneric f ∈ surface := hZ.le (Ideal.subset_span (by simp))
    have hge := cycleLength_ge_order hheight hfp horder
    rw [hv] at hge
    exact (by omega : ¬ v + 1 ≤ v) (by exact_mod_cast hge)
  obtain ⟨a, ha, hproper'⟩ := hcut
  refine ⟨a, by omega, hproper', hasse_inBox a hbox, ?_⟩
  intro S hS b hb
  exact hasse_hasse_atJet_eq_zero (by omega) hS

private theorem tangent_cut_gen {qBox : Shape} {f Q : Row 4} {surface : Ideal GeoJets}
    (hZ : (intersectionIdeal f Q).IsMinimalPrime surface) {v r : ℕ}
    (hf : SmallFactor2276 f) (hproper : ¬ f ∣ Q) (hQbox : InBox (shape Q) qBox)
    (hqChar : 146 * qBox.b < K1.p)
    (hv : 0 < v) (hvmax : v ≤ (shape f).b * qBox.b)
    (hlen : cycleLength (intersectionIdeal f Q) surface hZ.isPrime = (v : ℕ∞))
    (hr : CanonicalChart f surface r) (hi : ¬ Invariant ((separant^[r]) f) surface) :
    let g := (separant^[r]) f
    (r = 0 ∧ toGeneric (tangentCut g Q v) ∉ surface ∧
      InBox (shape (tangentCut g Q v)) (qBox.plus ((anchorBox f).scale (2 * v)))) ∨
    (0 < r ∧ ∃ w, DerivativeWeight f surface r w ∧ toGeneric (tangentCut g f w) ∉ surface ∧
      InBox (shape (tangentCut g f w)) ((anchorBox f).plus ((anchorBox f).scale (2 * w)))) := by
  let g := (separant^[r]) f
  have hsep : toGeneric (separant g) ∉ surface := hr.2.2
  have hgt : toGeneric g ∈ surface := hr.2.1 r le_rfl
  have hAnchor := anchor_fits f
  have hGbox := derivative_fits f r
  have ht : 0 < (anchorBox f).t := hf.2.1
  have hj : 0 < (anchorBox f).j :=
    (by omega : 0 < 3 * (anchorBox f).t).trans_le (shape_chamber f).2
  have hfb : (shape f).b ≤ 146 := hf.2.2.1.1
  by_cases hr0 : r = 0
  · subst r
    have hvChar : v < K1.p :=
      (hvmax.trans (Nat.mul_le_mul_right _ hfb)).trans_lt hqChar
    exact Or.inl ⟨rfl, chart_cut hZ (proper_generic f Q hf.1 hproper) hsep hi hv hvChar hlen,
      tangent_box ht hj hAnchor hQbox v⟩
  · have hrPos : 0 < r := Nat.pos_of_ne_zero hr0
    have hg0 : g ≠ 0 := by
      intro he
      exact hsep (by simp [he, separant, toGeneric])
    have hgProper := derivative_proper hf.1 hf.2.1 r hrPos hg0
    have hgRel := proper_generic f g hf.1 hgProper
    obtain ⟨hfg, w, hw, hwmax, hwlen⟩ := K1_13_6_1_3_1.proof f g Q surface hgRel hZ hgt
    have hgb : (shape g).b ≤ 146 := (K1_13_7_1.derivative_in_box f r).1.trans hfb
    have hwChar : w < K1.p :=
      (hwmax.trans (Nat.mul_le_mul hfb hgb)).trans_lt (by decide)
    have hcomm : intersectionIdeal g f = intersectionIdeal f g := by
      unfold intersectionIdeal; rw [Set.pair_comm]
    have hgf : (intersectionIdeal g f).IsMinimalPrime surface := hcomm ▸ hfg
    have hwlen' : cycleLength (intersectionIdeal g f) surface hgf.isPrime = (w : ℕ∞) := by
      simpa only [hcomm] using hwlen
    exact Or.inr ⟨hrPos, w, ⟨hgProper, hGbox, hw, hfg, hwlen⟩,
      chart_cut hgf hgRel.symm hsep hi hw hwChar hwlen',
      tangent_box ht hj hGbox hAnchor w⟩

private theorem canonicalChart16_2276 {f : Row 4} {surface : Ideal GeoJets} {S : Polynomial Geom}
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
  have hn0 : n ≠ 0 := fun h => hn (by simpa only [h, Function.iterate_zero_apply] using hfmem)
  have hstep : (n - 1).succ = n := by omega
  have hsep : separant ((separant^[n - 1]) f) = (separant^[n]) f := by
    rw [← Function.iterate_succ_apply' separant (n - 1) f, hstep]
  refine ⟨n - 1, ⟨by omega, ?_, ?_⟩, ?_⟩
  · intro i hi; by_contra h; exact Nat.find_min hex (show i < n by omega) h
  · rwa [hsep]
  · rw [hsep]; exact derivative_fits f n

private inductive SurfaceCutGen (qBox : Shape) (f Q : Row 4) (l : ℕ) (surface : Ideal GeoJets) (P : Row 4) : Prop
  | low (hZ : (intersectionIdeal f Q).IsMinimalPrime surface) (v : ℕ)
      (hv : 0 < v) (hvl : v < l)
      (hlen : cycleLength (intersectionIdeal f Q) surface hZ.isPrime = (v : ℕ∞))
      (hP : toGeneric P ∉ surface) (hfit : InBox (shape P) qBox)
      (hord : ∀ S, OrderAt Q S l → ∀ b : Fin 4 →₀ ℕ, multiOrder b < l - v →
        atJet (hassePartial b P) S = 0)
  | highInv (hZ : (intersectionIdeal f Q).IsMinimalPrime surface) (v : ℕ)
      (hv : 0 < v) (hvl : l ≤ v)
      (hlen : cycleLength (intersectionIdeal f Q) surface hZ.isPrime = (v : ℕ∞))
      (hP : toGeneric P ∉ surface) (hfit : InBox (shape P) (anchorBox f))
  | highTan0 (hZ : (intersectionIdeal f Q).IsMinimalPrime surface) (v : ℕ)
      (hv : 0 < v) (hvl : l ≤ v)
      (hlen : cycleLength (intersectionIdeal f Q) surface hZ.isPrime = (v : ℕ∞))
      (hP : toGeneric P ∉ surface)
      (hfit : InBox (shape P) (qBox.plus ((anchorBox f).scale (2 * v))))
  | highTanPos (hZ : (intersectionIdeal f Q).IsMinimalPrime surface) (v r w : ℕ)
      (hv : 0 < v) (hvl : l ≤ v)
      (hlen : cycleLength (intersectionIdeal f Q) surface hZ.isPrime = (v : ℕ∞))
      (hr0 : 0 < r) (hr : r < (shape f).t) (hw : DerivativeWeight f surface r w)
      (hP : toGeneric P ∉ surface)
      (hfit : InBox (shape P) ((anchorBox f).scale (2 * w + 1)))

private def isHighCurveGen (f Q : Row 4) (l : ℕ) (surface : Ideal GeoJets) (P : Row 4)
    (C : Ideal GeoJets) : Prop :=
  ∀ (hZ : (intersectionIdeal f Q).IsMinimalPrime surface) (v : ℕ),
    cycleLength (intersectionIdeal f Q) surface hZ.isPrime = (v : ℕ∞) →
    v < l → ∀ b : Fin 4 →₀ ℕ, multiOrder b < l - v → hassePartial b (toGeneric P) ∈ C

private theorem mul_sub_ge_pred_2276 {v l : ℕ} (hv : 0 < v) (hvl : v < l) : l - 1 ≤ v * (l - v) := by
  have hl1 : 1 ≤ l := by omega
  have hvl' : v ≤ l := by omega
  zify [hl1, hvl']
  nlinarith

private theorem one_surface_gen {Γ s f Q qBox W l surface} (input : CutInput2276 Γ s f Q qBox W l)
    (hqChar : 146 * qBox.b < K1.p)
    (hZ : (intersectionIdeal f Q).IsMinimalPrime surface) (active : HasMark Γ s surface) :
    ∃ P, SurfaceCutGen qBox f Q l surface P ∧
      ∀ γ ∈ Γ, surface ≤ markIdeal (extend (s γ)) →
        ¬ HighMark f Q l (extend (s γ)) → atJet P (extend (s γ)) = 0 := by
  obtain ⟨v, hv, hvmax, hlen, hlow⟩ :=
    lowHasse_order_gen (l := l) hZ input.small.1 input.proper input.box
  by_cases low : v < l
  · obtain ⟨a, _, hP, hPb, hord⟩ := hlow low
    refine ⟨hassePartial a Q, SurfaceCutGen.low hZ v hv low hlen hP hPb hord, ?_⟩
    intro γ hγ _ _
    have h0 := hord (extend (s γ)) (input.order γ hγ) 0 (by rw [multiOrder_zero_fin4]; omega)
    rwa [hassePartial_zero_row] at h0
  obtain ⟨γ₀, hγ₀, hmark₀⟩ := active
  have hfmem : toGeneric f ∈ surface := hZ.le (Ideal.subset_span (Set.mem_insert _ _))
  obtain ⟨r, hr, hrBox⟩ := canonicalChart16_2276 input.small.2.2.1.2.2
    (input.onFactor γ₀ hγ₀) hfmem hmark₀
  let g := (separant^[r]) f
  have on_g : ∀ S, surface ≤ markIdeal S → atJet g S = 0 :=
    fun S hS => mem_markIdeal.mp (hS (hr.2.1 r le_rfl))
  have hvl : l ≤ v := Nat.le_of_not_gt low
  have high : (l : ℕ∞) ≤ cycleLength (intersectionIdeal f Q) surface hZ.isPrime := by
    rw [hlen]; exact_mod_cast hvl
  by_cases inv : Invariant g surface
  · refine ⟨separant g, SurfaceCutGen.highInv hZ v hv hvl hlen hr.2.2 hrBox, ?_⟩
    intro γ _ hpoint hnot
    by_contra hregular
    exact hnot ⟨surface, r, hZ, high, hpoint, hr, hregular, inv⟩
  rcases tangent_cut_gen hZ input.small input.proper input.box hqChar hv hvmax hlen hr inv with
    ⟨_, hP, hPb⟩ | ⟨hrPos, w, hw, hP, hPb⟩
  · refine ⟨tangentCut g Q v, SurfaceCutGen.highTan0 hZ v hv hvl hlen hP hPb, ?_⟩
    intro γ hγ hpoint _
    exact tangentCut_vanishes g Q _ v (on_g _ hpoint)
      (orderAt_vanishes input.positive (input.order γ hγ))
  · have hPb' : InBox (shape (tangentCut g f w)) ((anchorBox f).scale (2 * w + 1)) := by
      simpa [InBox, Shape.plus, Shape.scale, Nat.add_mul, Nat.add_comm] using hPb
    refine ⟨tangentCut g f w,
      SurfaceCutGen.highTanPos hZ v r w hv hvl hlen hrPos hr.1 hw hP hPb', ?_⟩
    intro γ hγ hpoint _
    exact tangentCut_vanishes g f _ w (on_g _ hpoint) (input.onFactor γ hγ).1

private theorem surfaceCutGen_curveOnFactor {qBox : Shape} {f Q : Row 4} {l : ℕ} {surface P : _}
    (hf : SmallFactor2276 f) (hq : ¬ f ∣ Q)
    (hcut : SurfaceCutGen qBox f Q l surface P) {C : Ideal GeoJets}
    (hC : (divisorIdeal surface P).IsMinimalPrime C) : CurveOnFactor f C := by
  have hf0 := P0_9_6_1_1.toGeneric_ne_zero hf.1.ne_zero
  have hproper := proper_generic f Q hf.1 hq
  cases hcut with
  | low hZ _ _ _ _ hP _ _ =>
    exact curve_of_proper_cut hZ.isPrime (pair_dimension hf0 hproper hZ)
      (hZ.le (Ideal.subset_span (by simp))) hP hC
  | highInv hZ _ _ _ _ hP _ =>
    exact curve_of_proper_cut hZ.isPrime (pair_dimension hf0 hproper hZ)
      (hZ.le (Ideal.subset_span (by simp))) hP hC
  | highTan0 hZ _ _ _ _ hP _ =>
    exact curve_of_proper_cut hZ.isPrime (pair_dimension hf0 hproper hZ)
      (hZ.le (Ideal.subset_span (by simp))) hP hC
  | highTanPos hZ _ _ _ _ _ _ _ _ _ hP _ =>
    exact curve_of_proper_cut hZ.isPrime (pair_dimension hf0 hproper hZ)
      (hZ.le (Ideal.subset_span (by simp))) hP hC

private theorem derivative_sum_gen {f : Row 4} (hf : Irreducible f)
    (hp : FullChamber (anchorBox f)) {h : Shape} (hh : FullChamber h)
    (surfaces : Finset (Ideal GeoJets)) (r w : Ideal GeoJets → ℕ)
    (hr : ∀ surface ∈ surfaces, r surface < (shape f).t)
    (hw : ∀ surface ∈ surfaces, w surface = 0 ∨ DerivativeWeight f surface (r surface) (w surface)) :
    32 * (∑ surface ∈ surfaces, w surface * surfaceDegree surface ((anchorBox f).scale 6) (h.scale 6)) ≤
      36 * ((shape f).t * mixed32 (anchorBox f) (anchorBox f) (anchorBox f) h) := by
  let p := anchorBox f
  let value := fun s => w s * surfaceDegree s (p.scale 6) (h.scale 6)
  let paid := surfaces.filter fun s => w s ≠ 0
  let orders := Finset.range (shape f).t
  have hmaps : ∀ s ∈ paid, r s ∈ orders := fun s hs =>
    Finset.mem_range.mpr (hr s (Finset.mem_filter.mp hs).1)
  have hpaid : (∑ s ∈ paid, value s) = ∑ s ∈ surfaces, value s := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun s _ => by by_cases hv : w s = 0 <;> simp [value, hv]
  have hf0 := P0_9_6_1_1.toGeneric_ne_zero hf.ne_zero
  have group (j : ℕ) :
      32 * (∑ s ∈ paid.filter (fun s => r s = j), value s) ≤ 36 * mixed32 p p p h := by
    let fibre := paid.filter fun s => r s = j
    by_cases he : fibre.Nonempty
    · have d_ok (s : Ideal GeoJets) (hs : s ∈ fibre) : DerivativeWeight f s j (w s) := by
        obtain ⟨hpd, htag⟩ := Finset.mem_filter.mp hs
        obtain ⟨hs', hpos⟩ := Finset.mem_filter.mp hpd
        rw [← htag]
        exact (hw s hs').resolve_left hpos
      obtain ⟨s0, hs0⟩ := he
      let g := (separant^[j]) f
      have hgprop : ¬ f ∣ g := (d_ok s0 hs0).1
      have hg0 : toGeneric g ≠ 0 := P0_9_6_1_1.toGeneric_ne_zero fun hg =>
        hgprop (hg.symm ▸ dvd_zero f)
      exact P0_9_6_1_1.weighted_pair _ _ p p p h hf0 hg0 (proper_generic f g hf hgprop)
        hp hp hp hh (toGeneric_fits ⟨le_max_left _ _, le_rfl, le_rfl⟩)
        (toGeneric_fits (d_ok s0 hs0).2.1) fibre w (fun t ht => (d_ok t ht).2.2.2)
    · rw [show paid.filter (fun s => r s = j) = ∅ from Finset.not_nonempty_iff_eq_empty.mp he,
        Finset.sum_empty, mul_zero]; exact Nat.zero_le _
  calc 32 * (∑ s ∈ surfaces, value s)
      = ∑ j ∈ orders, 32 * (∑ s ∈ paid.filter (fun s => r s = j), value s) := by
        rw [← hpaid, ← Finset.sum_fiberwise_of_maps_to hmaps value]; simp only [Finset.mul_sum]
    _ ≤ ∑ _j ∈ orders, 36 * mixed32 p p p h := Finset.sum_le_sum fun j _ => group j
    _ = 36 * ((shape f).t * mixed32 p p p h) := by simp [orders, Nat.mul_left_comm]

private theorem degree_bound_shave1A_gen {qBox : Shape} (hqBox : FullChamber qBox)
    {f Q : Row 4} {l : ℕ} (hl1 : 1 < l)
    {surfaces : Finset (Ideal GeoJets)} {P : Ideal GeoJets → Row 4}
    (hf : SmallFactor2276 f) (hq : ¬ f ∣ Q) (hQ : InBox (shape Q) qBox)
    (cuts : ∀ surface ∈ surfaces, SurfaceCutGen qBox f Q l surface (P surface))
    {h : Shape} (hh : FullChamber h) :
    let p := anchorBox f
    let highCurves := surfaces.biUnion fun surface =>
      (divisorIdeal surface (P surface)).minimalPrimesFinset.filter
        (fun C => isHighCurveGen f Q l surface (P surface) C)
    32 * (l - 1) * (∑ C ∈ highCurves, sectionDegree C (h.scale 6)) ≤
      6 * mixed32 p qBox qBox h +
      6 * (l - 1) * (2 * mixed32 p qBox p h + 2 * (shape f).t * mixed32 p p p h) := by
  intro p highCurves
  have hf0 := P0_9_6_1_1.toGeneric_ne_zero hf.1.ne_zero
  have hQ0 : toGeneric Q ≠ 0 := P0_9_6_1_1.toGeneric_ne_zero fun hzero =>
    hq (hzero.symm ▸ dvd_zero f)
  have hproper := proper_generic f Q hf.1 hq
  have hp : FullChamber p := ⟨shape_chamber f, hf.2.1⟩
  let highComps (surface : Ideal GeoJets) :=
    (divisorIdeal surface (P surface)).minimalPrimesFinset.filter
      (fun C => isHighCurveGen f Q l surface (P surface) C)
  let d := fun C => sectionDegree C (h.scale 6)
  have only_on (surface : Ideal GeoJets) :
      ∃ v w r : ℕ, surface ∈ surfaces →
        (∃ hs : (intersectionIdeal f Q).IsMinimalPrime surface,
          cycleLength (intersectionIdeal f Q) surface hs.isPrime = (v : ℕ∞)) ∧
        r < (shape f).t ∧ (w = 0 ∨ DerivativeWeight f surface r w) ∧
        6 * (l - 1) * (∑ C ∈ highComps surface, d C) ≤
          v * surfaceDegree surface (qBox.scale 6) (h.scale 6) +
          (l - 1) * (2 * v + 2 * w) * surfaceDegree surface (p.scale 6) (h.scale 6) := by
    by_cases hs : surface ∈ surfaces
    · cases hcs : cuts surface hs with
      | low hZ v hv hvl hlen hP hfit _ =>
        refine ⟨v, 0, 0, fun _ => ⟨⟨hZ, hlen⟩, hf.2.1, Or.inl rfl, ?_⟩⟩
        have hdim := pair_dimension hf0 hproper hZ
        let kFn : Ideal GeoJets → ℕ := fun C => if isHighCurveGen f Q l surface (P surface) C then l - v else 0
        have hk : ∀ C ∈ (K1_13_6_1_4_1.cut surface (toGeneric (P surface))).minimalPrimesFinset,
            ∀ b : Fin 4 →₀ ℕ, multiOrder b < kFn C → hassePartial b (toGeneric (P surface)) ∈ C := by
          intro C _ b hb
          dsimp only [kFn] at hb
          split_ifs at hb with hhigh
          · exact hhigh hZ v hlen hvl b hb
          · omega
        have hpw := proper_divisor_weighted surface (toGeneric (P surface)) qBox h hZ.isPrime hdim hqBox hh hP
          (toGeneric_fits hfit) kFn hk
        have hfilt_sum : (l - v) * (∑ C ∈ highComps surface, d C) ≤
            ∑ C ∈ (K1_13_6_1_4_1.cut surface (toGeneric (P surface))).minimalPrimesFinset, kFn C * d C := by
          rw [Finset.mul_sum]
          change (∑ C ∈ (K1_13_6_1_4_1.cut surface (toGeneric (P surface))).minimalPrimesFinset.filter
            (fun C => isHighCurveGen f Q l surface (P surface) C), (l - v) * d C) ≤ _
          rw [Finset.sum_filter]
          apply Finset.sum_le_sum; intro C _; dsimp only [kFn]; split_ifs <;> simp
        have hv_lv := mul_sub_ge_pred_2276 hv hvl
        calc 6 * (l - 1) * (∑ C ∈ highComps surface, d C)
            ≤ 6 * (v * (l - v)) * (∑ C ∈ highComps surface, d C) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 6 hv_lv)
          _ = v * (6 * ((l - v) * (∑ C ∈ highComps surface, d C))) := by ring
          _ ≤ v * (6 * (∑ C ∈ (K1_13_6_1_4_1.cut surface (toGeneric (P surface))).minimalPrimesFinset,
                kFn C * d C)) := Nat.mul_le_mul_left v (Nat.mul_le_mul_left 6 hfilt_sum)
          _ ≤ v * surfaceDegree surface (qBox.scale 6) (h.scale 6) := Nat.mul_le_mul_left v hpw
          _ ≤ _ := Nat.le_add_right _ _
      | highInv hZ v hv hvl hlen hP hfit =>
        refine ⟨v, 0, 0, fun _ => ⟨⟨hZ, hlen⟩, hf.2.1, Or.inl rfl, ?_⟩⟩
        have hdim := pair_dimension hf0 hproper hZ
        have hpd := P0_9_6_1_1.proper_divisor surface (toGeneric (P surface)) p h hZ.isPrime hdim hp hh hP
          (toGeneric_fits hfit)
        have hsub := Finset.sum_le_sum_of_subset (f := d)
          (Finset.filter_subset (fun C => isHighCurveGen f Q l surface (P surface) C) (divisorIdeal surface (P surface)).minimalPrimesFinset)
        calc 6 * (l - 1) * (∑ C ∈ highComps surface, d C)
            = (l - 1) * (6 * ∑ C ∈ highComps surface, d C) := by ring
          _ ≤ (l - 1) * (6 * ∑ C ∈ (divisorIdeal surface (P surface)).minimalPrimesFinset, d C) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 6 hsub)
          _ ≤ (l - 1) * surfaceDegree surface (p.scale 6) (h.scale 6) := Nat.mul_le_mul_left _ hpd
          _ ≤ (l - 1) * (2 * v + 2 * 0) * surfaceDegree surface (p.scale 6) (h.scale 6) := by
              rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
          _ ≤ _ := Nat.le_add_left _ _
      | highTan0 hZ v hv hvl hlen hP hfit =>
        refine ⟨v, 0, 0, fun _ => ⟨⟨hZ, hlen⟩, hf.2.1, Or.inl rfl, ?_⟩⟩
        have hdim := pair_dimension hf0 hproper hZ
        have hbox : FullChamber (qBox.plus (p.scale (2 * v))) :=
          P0_9_6_1_1.full_plus hqBox (P0_9_6_1_1.chamber_scale hp.1 (2 * v))
        have hpd := P0_9_6_1_1.proper_divisor surface (toGeneric (P surface)) (qBox.plus (p.scale (2 * v))) h
          hZ.isPrime hdim hbox hh hP (toGeneric_fits hfit)
        have hadd := P0_9_6_1_1.additive_sections surface qBox p h 1 (2 * v) hZ.isPrime hdim hqBox hp hh (by decide)
        have hsub := Finset.sum_le_sum_of_subset (f := d)
          (Finset.filter_subset (fun C => isHighCurveGen f Q l surface (P surface) C) (divisorIdeal surface (P surface)).minimalPrimesFinset)
        have hpd' : 6 * (∑ C ∈ (divisorIdeal surface (P surface)).minimalPrimesFinset, d C) ≤
            surfaceDegree surface (qBox.scale 6) (h.scale 6) +
            (2 * v) * surfaceDegree surface (p.scale 6) (h.scale 6) := by
          have hq1 : qBox.scale 1 = qBox := by simp [Shape.scale]
          rw [hq1, one_mul] at hadd
          exact hpd.trans hadd
        have hlv1 : l - 1 ≤ v := by omega
        calc 6 * (l - 1) * (∑ C ∈ highComps surface, d C)
            = (l - 1) * (6 * ∑ C ∈ highComps surface, d C) := by ring
          _ ≤ (l - 1) * (surfaceDegree surface (qBox.scale 6) (h.scale 6) +
                (2 * v) * surfaceDegree surface (p.scale 6) (h.scale 6)) :=
              Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left 6 hsub).trans hpd')
          _ = (l - 1) * surfaceDegree surface (qBox.scale 6) (h.scale 6) +
                (l - 1) * (2 * v + 2 * 0) * surfaceDegree surface (p.scale 6) (h.scale 6) := by ring
          _ ≤ v * surfaceDegree surface (qBox.scale 6) (h.scale 6) +
                (l - 1) * (2 * v + 2 * 0) * surfaceDegree surface (p.scale 6) (h.scale 6) :=
              Nat.add_le_add_right (Nat.mul_le_mul_right _ hlv1) _
      | highTanPos hZ v r w hv hvl hlen _ hr hw hP hfit =>
        refine ⟨v, w, r, fun _ => ⟨⟨hZ, hlen⟩, hr, Or.inr hw, ?_⟩⟩
        have hdim := pair_dimension hf0 hproper hZ
        have hbox : FullChamber (p.scale (2 * w + 1)) := P0_9_6_1_1.full_scale hp (by omega)
        have hpd := P0_9_6_1_1.proper_divisor surface (toGeneric (P surface)) (p.scale (2 * w + 1)) h
          hZ.isPrime hdim hbox hh hP (toGeneric_fits hfit)
        have hadd := P0_9_6_1_1.additive_sections surface p p h (2 * w + 1) 0 hZ.isPrime hdim hp hp hh (by omega)
        have hsub := Finset.sum_le_sum_of_subset (f := d)
          (Finset.filter_subset (fun C => isHighCurveGen f Q l surface (P surface) C) (divisorIdeal surface (P surface)).minimalPrimesFinset)
        have hpd' : 6 * (∑ C ∈ (divisorIdeal surface (P surface)).minimalPrimesFinset, d C) ≤
            (2 * w + 1) * surfaceDegree surface (p.scale 6) (h.scale 6) := by
          have hp0 : (p.scale (2 * w + 1)).plus (p.scale 0) = p.scale (2 * w + 1) := by
            simp [Shape.plus, Shape.scale]
          rw [hp0, zero_mul, add_zero] at hadd
          exact hpd.trans hadd
        have hle_coeff : 2 * w + 1 ≤ 2 * v + 2 * w := by omega
        calc 6 * (l - 1) * (∑ C ∈ highComps surface, d C)
            = (l - 1) * (6 * ∑ C ∈ highComps surface, d C) := by ring
          _ ≤ (l - 1) * ((2 * w + 1) * surfaceDegree surface (p.scale 6) (h.scale 6)) :=
              Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left 6 hsub).trans hpd')
          _ = (l - 1) * (2 * w + 1) * surfaceDegree surface (p.scale 6) (h.scale 6) := by ring
          _ ≤ (l - 1) * (2 * v + 2 * w) * surfaceDegree surface (p.scale 6) (h.scale 6) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hle_coeff)
          _ ≤ _ := Nat.le_add_left _ _
    · exact ⟨0, 0, 0, fun hn => (hs hn).elim⟩
  choose v w r hdata using only_on
  have hsum : 6 * (l - 1) * (∑ C ∈ highCurves, d C) ≤
      (∑ s ∈ surfaces, v s * surfaceDegree s (qBox.scale 6) (h.scale 6)) +
      2 * (l - 1) * (∑ s ∈ surfaces, v s * surfaceDegree s (p.scale 6) (h.scale 6)) +
      2 * (l - 1) * (∑ s ∈ surfaces, w s * surfaceDegree s (p.scale 6) (h.scale 6)) := by
    calc 6 * (l - 1) * (∑ C ∈ highCurves, d C)
        ≤ 6 * (l - 1) * (∑ s ∈ surfaces, ∑ C ∈ highComps s, d C) :=
          Nat.mul_le_mul_left _ (by
            change ∑ C ∈ surfaces.biUnion highComps, d C ≤ _
            exact P0_9_6_1_1.sum_biUnion_bound surfaces highComps d)
      _ = ∑ s ∈ surfaces, 6 * (l - 1) * (∑ C ∈ highComps s, d C) := Finset.mul_sum ..
      _ ≤ ∑ s ∈ surfaces, (v s * surfaceDegree s (qBox.scale 6) (h.scale 6) +
            (l - 1) * (2 * v s + 2 * w s) * surfaceDegree s (p.scale 6) (h.scale 6)) :=
          Finset.sum_le_sum fun s hs => (hdata s hs).2.2.2
      _ = _ := by
          simp only [Nat.mul_add, Nat.add_mul, Finset.sum_add_distrib, Finset.mul_sum, ← add_assoc]
          congr 1
          · congr 1; apply Finset.sum_congr rfl; intro s _; ring
          · apply Finset.sum_congr rfl; intro s _; ring
  have hbase_q := P0_9_6_1_1.weighted_pair _ _ p qBox qBox h hf0 hQ0 hproper hp hqBox hqBox hh
    (toGeneric_fits ⟨le_max_left _ _, le_rfl, le_rfl⟩) (toGeneric_fits hQ)
    surfaces v (fun s hs => (hdata s hs).1)
  have hbase_p := P0_9_6_1_1.weighted_pair _ _ p qBox p h hf0 hQ0 hproper hp hqBox hp hh
    (toGeneric_fits ⟨le_max_left _ _, le_rfl, le_rfl⟩) (toGeneric_fits hQ)
    surfaces v (fun s hs => (hdata s hs).1)
  have hextra := derivative_sum_gen hf.1 hp hh surfaces r w
    (fun s hs => (hdata s hs).2.1) (fun s hs => (hdata s hs).2.2.1)
  have hmul32 := Nat.mul_le_mul_left 32 hsum
  have hcomb :
      6 * (32 * (l - 1) * (∑ C ∈ highCurves, d C)) ≤
      6 * (6 * mixed32 p qBox qBox h + 6 * (l - 1) * (2 * mixed32 p qBox p h + 2 * (shape f).t * mixed32 p p p h)) := by
    have h1 := Nat.mul_le_mul_left (2 * (l - 1)) hbase_p
    have h2 := Nat.mul_le_mul_left (2 * (l - 1)) hextra
    nlinarith
  exact Nat.le_of_mul_le_mul_left hcomb (by decide)

private theorem degree_bound_std_gen {qBox : Shape} (hqBox : FullChamber qBox)
    {f Q : Row 4} {l : ℕ}
    {surfaces : Finset (Ideal GeoJets)} {P : Ideal GeoJets → Row 4}
    (hf : SmallFactor2276 f) (hq : ¬ f ∣ Q) (hQ : InBox (shape Q) qBox)
    (cuts : ∀ surface ∈ surfaces, SurfaceCutGen qBox f Q l surface (P surface))
    {h : Shape} (hh : FullChamber h) :
    let p := anchorBox f
    let curves := surfaces.biUnion fun surface => (divisorIdeal surface (P surface)).minimalPrimesFinset
    32 * (∑ C ∈ curves, sectionDegree C (h.scale 6)) ≤
      6 * (mixed32 p qBox (qBox.plus (p.scale 4)) h + 2 * (shape f).t * mixed32 p p p h) := by
  intro p curves
  let a := qBox.plus (p.scale 4)
  let d := fun C => sectionDegree C (h.scale 6)
  have hf0 := P0_9_6_1_1.toGeneric_ne_zero hf.1.ne_zero
  have hQ0 : toGeneric Q ≠ 0 := P0_9_6_1_1.toGeneric_ne_zero fun hzero =>
    hq (hzero.symm ▸ dvd_zero f)
  have hproper := proper_generic f Q hf.1 hq
  have hp : FullChamber p := ⟨shape_chamber f, hf.2.1⟩
  have ha : FullChamber a := P0_9_6_1_1.full_plus hqBox (P0_9_6_1_1.chamber_scale hp.1 4)
  have only_on (surface : Ideal GeoJets) :
      ∃ v w r : ℕ, surface ∈ surfaces →
        (∃ hs : (intersectionIdeal f Q).IsMinimalPrime surface,
          cycleLength (intersectionIdeal f Q) surface hs.isPrime = (v : ℕ∞)) ∧
        r < (shape f).t ∧ (w = 0 ∨ DerivativeWeight f surface r w) ∧
        6 * (∑ C ∈ (divisorIdeal surface (P surface)).minimalPrimesFinset, d C) ≤
          v * surfaceDegree surface (a.scale 6) (h.scale 6) +
          (2 * w) * surfaceDegree surface (p.scale 6) (h.scale 6) := by
    by_cases hs : surface ∈ surfaces
    · have charge_le (v w : ℕ) (hv : 0 < v)
          (hZ : (intersectionIdeal f Q).IsMinimalPrime surface)
          (hP : toGeneric (P surface) ∉ surface)
          (hfit : InBox (shape (P surface)) (qBox.plus (p.scale (4 * v + 2 * w)))) :
          6 * (∑ C ∈ (divisorIdeal surface (P surface)).minimalPrimesFinset, d C) ≤
            v * surfaceDegree surface (a.scale 6) (h.scale 6) +
            (2 * w) * surfaceDegree surface (p.scale 6) (h.scale 6) := by
        have hdim := pair_dimension hf0 hproper hZ
        have hab := P0_9_6_1_1.full_plus (P0_9_6_1_1.full_scale ha hv)
          (P0_9_6_1_1.chamber_scale hp.1 (2 * w))
        have hsub_box : InBox (shape (P surface)) ((a.scale v).plus (p.scale (2 * w))) := by
          refine ⟨?_, ?_, ?_⟩
          · have := hfit.1; simp only [Shape.plus, Shape.scale, a] at this ⊢; nlinarith
          · have := hfit.2.1; simp only [Shape.plus, Shape.scale, a] at this ⊢; nlinarith
          · have := hfit.2.2; simp only [Shape.plus, Shape.scale, a] at this ⊢; nlinarith
        exact (P0_9_6_1_1.proper_divisor surface _ _ h hZ.isPrime hdim hab hh hP
          (toGeneric_fits hsub_box)).trans
          (P0_9_6_1_1.additive_sections surface a p h v (2 * w) hZ.isPrime hdim ha hp hh hv)
      cases hcs : cuts surface hs with
      | low hZ v hv _ hlen hP hfit _ =>
        refine ⟨v, 0, 0, fun _ => ⟨⟨hZ, hlen⟩, hf.2.1, Or.inl rfl, charge_le v 0 hv hZ hP ?_⟩⟩
        exact ⟨hfit.1.trans (Nat.le_add_right _ _), hfit.2.1.trans (Nat.le_add_right _ _),
          hfit.2.2.trans (Nat.le_add_right _ _)⟩
      | highInv hZ v hv _ hlen hP hfit =>
        refine ⟨v, 0, 0, fun _ => ⟨⟨hZ, hlen⟩, hf.2.1, Or.inl rfl, charge_le v 0 hv hZ hP ?_⟩⟩
        refine ⟨?_, ?_, ?_⟩
        · have := hfit.1; simp only [Shape.plus, Shape.scale, p] at this ⊢; nlinarith
        · have := hfit.2.1; simp only [Shape.plus, Shape.scale, p] at this ⊢; nlinarith
        · have := hfit.2.2; simp only [Shape.plus, Shape.scale, p] at this ⊢; nlinarith
      | highTan0 hZ v hv _ hlen hP hfit =>
        refine ⟨v, 0, 0, fun _ => ⟨⟨hZ, hlen⟩, hf.2.1, Or.inl rfl, charge_le v 0 hv hZ hP ?_⟩⟩
        refine ⟨?_, ?_, ?_⟩
        · have := hfit.1; simp only [Shape.plus, Shape.scale, p] at this ⊢; nlinarith
        · have := hfit.2.1; simp only [Shape.plus, Shape.scale, p] at this ⊢; nlinarith
        · have := hfit.2.2; simp only [Shape.plus, Shape.scale, p] at this ⊢; nlinarith
      | highTanPos hZ v r w hv _ hlen _ hr hw hP hfit =>
        refine ⟨v, w, r, fun _ => ⟨⟨hZ, hlen⟩, hr, Or.inr hw, charge_le v w hv hZ hP ?_⟩⟩
        refine ⟨?_, ?_, ?_⟩
        · have := hfit.1; simp only [Shape.plus, Shape.scale] at this ⊢; nlinarith
        · have := hfit.2.1; simp only [Shape.plus, Shape.scale] at this ⊢; nlinarith
        · have := hfit.2.2; simp only [Shape.plus, Shape.scale] at this ⊢; nlinarith
    · exact ⟨0, 0, 0, fun hn => (hs hn).elim⟩
  choose v w r hdata using only_on
  have hsum : 6 * (∑ C ∈ curves, d C) ≤
      (∑ s ∈ surfaces, v s * surfaceDegree s (a.scale 6) (h.scale 6)) +
      2 * (∑ s ∈ surfaces, w s * surfaceDegree s (p.scale 6) (h.scale 6)) := by
    calc 6 * (∑ C ∈ curves, d C)
        ≤ 6 * (∑ s ∈ surfaces, ∑ C ∈ (divisorIdeal s (P s)).minimalPrimesFinset, d C) :=
          Nat.mul_le_mul_left _ (P0_9_6_1_1.sum_biUnion_bound surfaces _ d)
      _ = ∑ s ∈ surfaces, 6 * (∑ C ∈ (divisorIdeal s (P s)).minimalPrimesFinset, d C) := Finset.mul_sum ..
      _ ≤ ∑ s ∈ surfaces, (v s * surfaceDegree s (a.scale 6) (h.scale 6) +
            (2 * w s) * surfaceDegree s (p.scale 6) (h.scale 6)) :=
          Finset.sum_le_sum fun s hs => (hdata s hs).2.2.2
      _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum]; simp only [Nat.mul_assoc]
  have hbase := P0_9_6_1_1.weighted_pair _ _ p qBox a h hf0 hQ0 hproper hp hqBox ha hh
    (toGeneric_fits ⟨le_max_left _ _, le_rfl, le_rfl⟩) (toGeneric_fits hQ)
    surfaces v (fun s hs => (hdata s hs).1)
  have hextra := derivative_sum_gen hf.1 hp hh surfaces r w
    (fun s hs => (hdata s hs).2.1) (fun s hs => (hdata s hs).2.2.1)
  dsimp only [a, p, d] at hsum hbase hextra ⊢
  rw [Nat.mul_assoc 2]
  omega

private theorem lowMult_curve_marks_le_gen {Γ s f Q qBox W l surface P C}
    (input : CutInput2276 Γ s f Q qBox W l)
    (hqUnit : InBox ⟨1, 3, 1⟩ qBox)
    (hcf : CurveOnFactor f C)
    (hcut : SurfaceCutGen qBox f Q l surface P)
    (hnot : ¬ isHighCurveGen f Q l surface P C) :
    6 * (Γ.filter fun γ => C ≤ markIdeal (extend (s γ))).card ≤
      sectionDegree C (qBox.scale 6) := by
  cases hcut with
  | low hZ v hv hvl hlen hP hfit hord =>
    unfold isHighCurveGen at hnot
    push Not at hnot
    obtain ⟨hZ', v', hlen', hvl', b, hb, hnotC⟩ := hnot
    have hveq : v' = v := by
      have : (v' : ℕ∞) = (v : ℕ∞) := hlen'.symm.trans hlen
      exact_mod_cast this
    subst hveq
    have hDfit : K1_13_7_1.GeoFits (toGeneric (hassePartial b P)) qBox :=
      toGeneric_fits (hasse_inBox b hfit)
    have hDproper : toGeneric (hassePartial b P) ∉ C := by
      rwa [toGeneric, map_hassePartial]
    apply P0_9_6_1_2.count_marks hcf hqUnit hDfit hDproper input.distinct (Finset.filter_subset _ _)
    intro γ hγ
    obtain ⟨hΓ, hpoint⟩ := Finset.mem_filter.mp hγ
    exact ⟨hpoint, RingHom.mem_ker.mp (mem_markIdeal.mpr (hord _ (input.order γ hΓ) b hb))⟩
  | highInv hZ v _ hvl hlen _ _ =>
    exfalso; apply hnot; intro _ v' hlen' hvl'
    have : v' = v := by exact_mod_cast (hlen'.symm.trans hlen)
    omega
  | highTan0 hZ v _ hvl hlen _ _ =>
    exfalso; apply hnot; intro _ v' hlen' hvl'
    have : v' = v := by exact_mod_cast (hlen'.symm.trans hlen)
    omega
  | highTanPos hZ v _ _ _ hvl hlen _ _ _ _ _ =>
    exfalso; apply hnot; intro _ v' hlen' hvl'
    have : v' = v := by exact_mod_cast (hlen'.symm.trans hlen)
    omega

private theorem lowMult_points_bound_gen {Γ s f Q qBox W l}
    (input : CutInput2276 Γ s f Q qBox W l)
    (hqBox : FullChamber qBox) (hqUnit : InBox ⟨1, 3, 1⟩ qBox)
    (surfaces : Finset (Ideal GeoJets)) (P : Ideal GeoJets → Row 4)
    (cuts : ∀ surface ∈ surfaces, SurfaceCutGen qBox f Q l surface (P surface)) :
    let lowComps (surface : Ideal GeoJets) :=
      (divisorIdeal surface (P surface)).minimalPrimesFinset.filter
        (fun C => ¬ isHighCurveGen f Q l surface (P surface) C)
    let lowCurves := surfaces.biUnion lowComps
    let B_low := lowCurves.biUnion fun C => Γ.filter fun γ => C ≤ markIdeal (extend (s γ))
    32 * B_low.card ≤ auxLowMultPoints32Gen (shape f) qBox := by
  intro lowComps lowCurves B_low
  let p := anchorBox f
  have hf0 := P0_9_6_1_1.toGeneric_ne_zero input.small.1.ne_zero
  have hQ0 : toGeneric Q ≠ 0 := P0_9_6_1_1.toGeneric_ne_zero fun hzero =>
    input.proper (hzero.symm ▸ dvd_zero f)
  have hproper := proper_generic f Q input.small.1 input.proper
  have hp : FullChamber p := ⟨shape_chamber f, input.small.2.1⟩
  have hmark_each : ∀ C ∈ lowCurves,
      6 * (Γ.filter fun γ => C ≤ markIdeal (extend (s γ))).card ≤
        sectionDegree C (qBox.scale 6) := by
    intro C hC
    obtain ⟨surface, hs, hc⟩ := Finset.mem_biUnion.mp hC
    obtain ⟨hmin, hnot⟩ := Finset.mem_filter.mp hc
    have hcf := surfaceCutGen_curveOnFactor input.small input.proper (cuts surface hs)
      (Ideal.mem_minimalPrimesFinset.mp hmin)
    exact lowMult_curve_marks_le_gen input hqUnit hcf (cuts surface hs) hnot
  have hB_sum : 6 * B_low.card ≤ ∑ C ∈ lowCurves, sectionDegree C (qBox.scale 6) := by
    calc 6 * B_low.card
        ≤ 6 * ∑ C ∈ lowCurves, (Γ.filter fun γ => C ≤ markIdeal (extend (s γ))).card :=
          Nat.mul_le_mul_left 6 Finset.card_biUnion_le
      _ = ∑ C ∈ lowCurves, 6 * (Γ.filter fun γ => C ≤ markIdeal (extend (s γ))).card :=
          Finset.mul_sum ..
      _ ≤ ∑ C ∈ lowCurves, sectionDegree C (qBox.scale 6) := Finset.sum_le_sum hmark_each
  have only_v (surface : Ideal GeoJets) :
      ∃ v : ℕ, surface ∈ surfaces →
        (∃ hs : (intersectionIdeal f Q).IsMinimalPrime surface,
          cycleLength (intersectionIdeal f Q) surface hs.isPrime = (v : ℕ∞)) ∧
        6 * (∑ C ∈ lowComps surface, sectionDegree C (qBox.scale 6)) ≤
          v * surfaceDegree surface (qBox.scale 6) (qBox.scale 6) := by
    by_cases hs : surface ∈ surfaces
    · cases hcs : cuts surface hs with
      | low hZ v hv _ hlen hP hfit _ =>
        have hdim := pair_dimension hf0 hproper hZ
        have hpd := P0_9_6_1_1.proper_divisor surface (toGeneric (P surface)) qBox qBox
          hZ.isPrime hdim hqBox hqBox hP (toGeneric_fits hfit)
        have hsub := Finset.sum_le_sum_of_subset (f := fun C => sectionDegree C (qBox.scale 6))
          (Finset.filter_subset (fun C => ¬ isHighCurveGen f Q l surface (P surface) C) (divisorIdeal surface (P surface)).minimalPrimesFinset)
        refine ⟨v, fun _ => ⟨⟨hZ, hlen⟩, ?_⟩⟩
        calc 6 * (∑ C ∈ lowComps surface, sectionDegree C (qBox.scale 6))
            ≤ 6 * (∑ C ∈ (divisorIdeal surface (P surface)).minimalPrimesFinset,
                sectionDegree C (qBox.scale 6)) := Nat.mul_le_mul_left 6 hsub
          _ ≤ surfaceDegree surface (qBox.scale 6) (qBox.scale 6) := hpd
          _ ≤ v * surfaceDegree surface (qBox.scale 6) (qBox.scale 6) := Nat.le_mul_of_pos_left _ hv
      | highInv hZ v _ hvl hlen _ _ =>
        have hempty : lowComps surface = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro C _ hnot; apply hnot
          intro _ v' hlen' hvl'
          have hveq : v' = v := by exact_mod_cast (hlen'.symm.trans hlen)
          exact False.elim (by omega)
        exact ⟨v, fun _ => ⟨⟨hZ, hlen⟩, by rw [hempty, Finset.sum_empty, mul_zero]; exact Nat.zero_le _⟩⟩
      | highTan0 hZ v _ hvl hlen _ _ =>
        have hempty : lowComps surface = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro C _ hnot; apply hnot
          intro _ v' hlen' hvl'
          have hveq : v' = v := by exact_mod_cast (hlen'.symm.trans hlen)
          exact False.elim (by omega)
        exact ⟨v, fun _ => ⟨⟨hZ, hlen⟩, by rw [hempty, Finset.sum_empty, mul_zero]; exact Nat.zero_le _⟩⟩
      | highTanPos hZ v _ _ _ hvl hlen _ _ _ _ _ =>
        have hempty : lowComps surface = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro C _ hnot; apply hnot
          intro _ v' hlen' hvl'
          have hveq : v' = v := by exact_mod_cast (hlen'.symm.trans hlen)
          exact False.elim (by omega)
        exact ⟨v, fun _ => ⟨⟨hZ, hlen⟩, by rw [hempty, Finset.sum_empty, mul_zero]; exact Nat.zero_le _⟩⟩
    · exact ⟨0, fun hn => (hs hn).elim⟩
  choose v hv using only_v
  have hlow_sum : 6 * (∑ C ∈ lowCurves, sectionDegree C (qBox.scale 6)) ≤
      ∑ s ∈ surfaces, v s * surfaceDegree s (qBox.scale 6) (qBox.scale 6) := by
    calc 6 * (∑ C ∈ lowCurves, sectionDegree C (qBox.scale 6))
        ≤ 6 * (∑ s ∈ surfaces, ∑ C ∈ lowComps s, sectionDegree C (qBox.scale 6)) :=
          Nat.mul_le_mul_left 6 (P0_9_6_1_1.sum_biUnion_bound surfaces lowComps _)
      _ = ∑ s ∈ surfaces, 6 * (∑ C ∈ lowComps s, sectionDegree C (qBox.scale 6)) := Finset.mul_sum ..
      _ ≤ _ := Finset.sum_le_sum fun s hs => (hv s hs).2
  have hwp := P0_9_6_1_1.weighted_pair _ _ p qBox qBox qBox hf0 hQ0 hproper hp hqBox hqBox hqBox
    (toGeneric_fits ⟨le_max_left _ _, le_rfl, le_rfl⟩) (toGeneric_fits input.box)
    surfaces v (fun s hs => (hv s hs).1)
  change 32 * B_low.card ≤ mixed32 p qBox qBox qBox
  have h36 : 36 * (32 * B_low.card) ≤ 36 * mixed32 p qBox qBox qBox := by nlinarith
  exact Nat.le_of_mul_le_mul_left h36 (by decide)

private theorem aux_assemble_gen {Γ s f Q l curvesCap ptsCap}
    (curves : Finset (Ideal GeoJets))
    (marks : ∀ γ ∈ Γ, ¬ HighMark f Q l (extend (s γ)) →
      ∃ C ∈ curves, C ≤ markIdeal (extend (s γ)))
    (recover : ∀ C : curves, ∃ (A B : Finset K) (d : ℕ),
      A ⊆ Γ ∧ CurveSections A s d ∧
      (∀ γ ∈ Γ, C.val ≤ markIdeal (extend (s γ)) → γ ∈ A ∪ B) ∧
      6 * d ≤ sectionDegree C.val ((chart taylorLength (anchorBox f)).scale 6) ∧
      6 * B.card ≤ sectionDegree C.val ((anchorBox f).scale 6) ∧
      6 ≤ sectionDegree C.val ((anchorBox f).scale 6))
    (hcurves : 32 * (∑ C ∈ curves,
      sectionDegree C ((chart taylorLength (anchorBox f)).scale 6)) ≤ 6 * curvesCap)
    (hpoints : 32 * (∑ C ∈ curves, sectionDegree C ((anchorBox f).scale 6)) ≤ 6 * ptsCap) :
    ∃ (C : Pieces Γ) (B : Finset K),
      C.curves s ∧
      (∀ γ ∈ Γ, ¬ HighMark f Q l (extend (s γ)) → γ ∈ C.union ∪ B) ∧
      32 * C.total ≤ curvesCap ∧
      32 * (B.card + C.n) ≤ 2 * ptsCap := by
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
      calc _ ≤ ∑ i, degree (e i).val := Finset.sum_le_sum fun i _ => (hd (e i)).2.2.2.1
        _ = _ := by
          rw [← Finset.sum_attach curves degree]
          exact Fintype.sum_equiv e _ _ (fun _ => rfl)
    dsimp only [degree] at hsum
    omega
  · let degree := fun C => sectionDegree C ((anchorBox f).scale 6)
    have hB : 6 * points.card ≤ ∑ C ∈ curves, degree C := by
      calc _ ≤ 6 * (∑ C ∈ curves.attach, (B C).card) := Nat.mul_le_mul_left _ Finset.card_biUnion_le
        _ = ∑ C ∈ curves.attach, 6 * (B C).card := by rw [Finset.mul_sum]
        _ ≤ ∑ C ∈ curves.attach, degree C.val := Finset.sum_le_sum fun C _ => (hd C).2.2.2.2.1
        _ = _ := Finset.sum_attach curves degree
    have hN : 6 * cover.n ≤ ∑ C ∈ curves, degree C := by
      calc _ = ∑ _ ∈ curves.attach, 6 := by simp [cover, Nat.mul_comm]
        _ ≤ ∑ C ∈ curves.attach, degree C.val := Finset.sum_le_sum fun C _ => (hd C).2.2.2.2.2
        _ = _ := Finset.sum_attach curves degree
    dsimp only [degree] at hB hN
    omega

theorem aux_bound_2276 {w Γ s f Q qBox W l} (hm : Messages2276 w Γ s)
    (input : CutInput2276 Γ s f Q qBox W l)
    (hqBox : FullChamber qBox) (hqUnit : InBox ⟨1, 3, 1⟩ qBox) (hqChar : 146 * qBox.b < K1.p) :
    ∃ (U : Finset K),
      (∀ γ ∈ Γ, ¬ HighMark f Q l (extend (s γ)) → γ ∈ U) ∧
      U.card ≤ auxCapGen (shape f) qBox l := by
  let hs := (intersectionIdeal f Q).finite_minimalPrimes_of_isNoetherianRing
  let zs := hs.toFinset.filter (HasMark Γ s)
  have selected : ∀ surface ∈ zs, ∃ P, SurfaceCutGen qBox f Q l surface P ∧
      ∀ γ ∈ Γ, surface ≤ markIdeal (extend (s γ)) →
        ¬ HighMark f Q l (extend (s γ)) → atJet P (extend (s γ)) = 0 := by
    intro surface hZ
    rcases Finset.mem_filter.mp hZ with ⟨hbase, hmark⟩
    exact one_surface_gen input hqChar (hs.mem_toFinset.mp hbase) hmark
  have all : ∀ surface, ∃ P : Row 4, surface ∈ zs →
      SurfaceCutGen qBox f Q l surface P ∧
      ∀ γ ∈ Γ, surface ≤ markIdeal (extend (s γ)) →
        ¬ HighMark f Q l (extend (s γ)) → atJet P (extend (s γ)) = 0 := by
    intro surface
    by_cases hz : surface ∈ zs
    · obtain ⟨P, hP⟩ := selected surface hz; exact ⟨P, fun _ => hP⟩
    · exact ⟨0, fun h => (hz h).elim⟩
  choose P hP using all
  have hcuts : ∀ surface ∈ zs, SurfaceCutGen qBox f Q l surface (P surface) := fun s hZ => (hP s hZ).1
  have hp : FullChamber (anchorBox f) := ⟨shape_chamber f, input.small.2.1⟩
  have hchart := P0_9_6_1_1.full_chart taylorLength (show 0 < 133379 by decide) (anchorBox f)
  by_cases hl1 : 1 < l
  · let highCurvesAll := zs.biUnion fun surface =>
      (divisorIdeal surface (P surface)).minimalPrimesFinset.filter
        (fun C => isHighCurveGen f Q l surface (P surface) C)
    let lowComps (surface : Ideal GeoJets) :=
      (divisorIdeal surface (P surface)).minimalPrimesFinset.filter
        (fun C => ¬ isHighCurveGen f Q l surface (P surface) C)
    let lowCurves := zs.biUnion lowComps
    let B_low := lowCurves.biUnion fun C => Γ.filter fun γ => C ≤ markIdeal (extend (s γ))
    have hB_low := lowMult_points_bound_gen input hqBox hqUnit zs P hcuts
    let curves := highCurvesAll.filter (HasMark Γ s)
    have hdiv_c := degree_bound_shave1A_gen hqBox hl1 input.small input.proper input.box hcuts hchart
    have hdiv_p := degree_bound_shave1A_gen hqBox hl1 input.small input.proper input.box hcuts hp
    have hl1_pos : 0 < l - 1 := by omega
    have hcurve_bound : 32 * (∑ C ∈ curves,
        sectionDegree C ((chart taylorLength (anchorBox f)).scale 6)) ≤
        6 * auxCurves32Gen (shape f) qBox l := by
      have hsub := Finset.sum_le_sum_of_subset (f := fun C =>
        sectionDegree C ((chart taylorLength (anchorBox f)).scale 6))
        (Finset.filter_subset (HasMark Γ s) highCurvesAll)
      have h1 : (l - 1) * (32 * (∑ C ∈ curves,
          sectionDegree C ((chart taylorLength (anchorBox f)).scale 6))) ≤
          6 * mixed32 (anchorBox f) qBox qBox (chart taylorLength (anchorBox f)) +
          6 * (l - 1) * (2 * mixed32 (anchorBox f) qBox (anchorBox f) (chart taylorLength (anchorBox f)) +
            2 * (shape f).t * mixed32 (anchorBox f) (anchorBox f) (anchorBox f) (chart taylorLength (anchorBox f))) := by
        calc _ = 32 * (l - 1) * (∑ C ∈ curves, _) := by ring
          _ ≤ 32 * (l - 1) * (∑ C ∈ highCurvesAll, _) := Nat.mul_le_mul_left _ hsub
          _ ≤ _ := hdiv_c
      have hcd : mixed32 (anchorBox f) qBox qBox (chart taylorLength (anchorBox f)) ≤
          (l - 1) * ceilDiv (mixed32 (anchorBox f) qBox qBox (chart taylorLength (anchorBox f))) (l - 1) := by
        unfold ceilDiv
        have hdm := Nat.div_add_mod (mixed32 (anchorBox f) qBox qBox (chart taylorLength (anchorBox f)) + (l - 1) - 1) (l - 1)
        have hmod := Nat.mod_lt (mixed32 (anchorBox f) qBox qBox (chart taylorLength (anchorBox f)) + (l - 1) - 1) hl1_pos
        omega
      have hmul : (l - 1) * (32 * (∑ C ∈ curves,
          sectionDegree C ((chart taylorLength (anchorBox f)).scale 6))) ≤
          (l - 1) * (6 * auxCurves32Gen (shape f) qBox l) := by
        unfold auxCurves32Gen
        rw [ite_eq_left hl1]
        nlinarith
      exact Nat.le_of_mul_le_mul_left hmul hl1_pos
    have hpt_bound : 32 * (∑ C ∈ curves,
        sectionDegree C ((anchorBox f).scale 6)) ≤
        6 * auxPoints32Gen (shape f) qBox l := by
      have hsub := Finset.sum_le_sum_of_subset (f := fun C =>
        sectionDegree C ((anchorBox f).scale 6))
        (Finset.filter_subset (HasMark Γ s) highCurvesAll)
      have h1 : (l - 1) * (32 * (∑ C ∈ curves,
          sectionDegree C ((anchorBox f).scale 6))) ≤
          6 * mixed32 (anchorBox f) qBox qBox (anchorBox f) +
          6 * (l - 1) * (2 * mixed32 (anchorBox f) qBox (anchorBox f) (anchorBox f) +
            2 * (shape f).t * mixed32 (anchorBox f) (anchorBox f) (anchorBox f) (anchorBox f)) := by
        calc _ = 32 * (l - 1) * (∑ C ∈ curves, _) := by ring
          _ ≤ 32 * (l - 1) * (∑ C ∈ highCurvesAll, _) := Nat.mul_le_mul_left _ hsub
          _ ≤ _ := hdiv_p
      have hcd : mixed32 (anchorBox f) qBox qBox (anchorBox f) ≤
          (l - 1) * ceilDiv (mixed32 (anchorBox f) qBox qBox (anchorBox f)) (l - 1) := by
        unfold ceilDiv
        have hdm := Nat.div_add_mod (mixed32 (anchorBox f) qBox qBox (anchorBox f) + (l - 1) - 1) (l - 1)
        have hmod := Nat.mod_lt (mixed32 (anchorBox f) qBox qBox (anchorBox f) + (l - 1) - 1) hl1_pos
        omega
      have hmul : (l - 1) * (32 * (∑ C ∈ curves,
          sectionDegree C ((anchorBox f).scale 6))) ≤
          (l - 1) * (6 * auxPoints32Gen (shape f) qBox l) := by
        unfold auxPoints32Gen
        rw [ite_eq_left hl1]
        nlinarith
      exact Nat.le_of_mul_le_mul_left hmul hl1_pos
    have hrecover : ∀ C : curves, ∃ (A B : Finset K) (d : ℕ),
        A ⊆ Γ ∧ CurveSections A s d ∧
        (∀ γ ∈ Γ, C.val ≤ markIdeal (extend (s γ)) → γ ∈ A ∪ B) ∧
        6 * d ≤ sectionDegree C.val ((chart taylorLength (anchorBox f)).scale 6) ∧
        6 * B.card ≤ sectionDegree C.val ((anchorBox f).scale 6) ∧
        6 ≤ sectionDegree C.val ((anchorBox f).scale 6) := by
      intro C
      obtain ⟨hC, γ, hγ, hmark⟩ := Finset.mem_filter.mp C.property
      obtain ⟨surface, hsZ, hc⟩ := Finset.mem_biUnion.mp hC
      have hcf := surfaceCutGen_curveOnFactor input.small input.proper (hcuts surface hsZ)
        (Ideal.mem_minimalPrimesFinset.mp (Finset.mem_filter.mp hc).1)
      obtain ⟨r, hr, hsep⟩ := canonicalChart16_2276 input.small.2.2.1.2.2
        (input.onFactor γ hγ) hcf.contains hmark
      exact recover_curve_2276 Γ s f C.val r input.small hcf hr hsep input.distinct input.degree
    -- Assemble high curves (`A ∪ B`) + low-mult points (`B_low`)
    choose A B d hd using hrecover
    let e := curves.equivFin.symm
    let cover : Pieces Γ :=
      ⟨curves.card, fun i => A (e i), fun i => (hd (e i)).1, fun i => d (e i)⟩
    let points := curves.attach.biUnion B
    have hAc : cover.curves s := fun i => (hd (e i)).2.1
    have hA_tot : 32 * cover.total ≤ auxCurves32Gen (shape f) qBox l := by
      let deg := fun C => sectionDegree C ((chart taylorLength (anchorBox f)).scale 6)
      have hsum : 6 * cover.total ≤ ∑ C ∈ curves, deg C := by
        change 6 * (∑ i, d (e i)) ≤ _
        rw [Finset.mul_sum]
        calc _ ≤ ∑ i, deg (e i).val := Finset.sum_le_sum fun i _ => (hd (e i)).2.2.2.1
          _ = _ := by
            rw [← Finset.sum_attach curves deg]
            exact Fintype.sum_equiv e _ _ (fun _ => rfl)
      dsimp only [deg] at hsum
      omega
    have hBN : 32 * (points.card + cover.n) ≤ 2 * auxPoints32Gen (shape f) qBox l := by
      let deg := fun C => sectionDegree C ((anchorBox f).scale 6)
      have hB : 6 * points.card ≤ ∑ C ∈ curves, deg C := by
        calc _ ≤ 6 * (∑ C ∈ curves.attach, (B C).card) := Nat.mul_le_mul_left _ Finset.card_biUnion_le
          _ = ∑ C ∈ curves.attach, 6 * (B C).card := by rw [Finset.mul_sum]
          _ ≤ ∑ C ∈ curves.attach, deg C.val := Finset.sum_le_sum fun C _ => (hd C).2.2.2.2.1
          _ = _ := Finset.sum_attach curves deg
      have hN : 6 * cover.n ≤ ∑ C ∈ curves, deg C := by
        calc _ = ∑ _ ∈ curves.attach, 6 := by simp [cover, Nat.mul_comm]
          _ ≤ ∑ C ∈ curves.attach, deg C.val := Finset.sum_le_sum fun C _ => (hd C).2.2.2.2.2
          _ = _ := Finset.sum_attach curves deg
      dsimp only [deg] at hB hN
      omega
    refine ⟨(cover.union ∪ points) ∪ B_low, ?_, ?_⟩
    · intro γ hγ hnot
      obtain ⟨surface, hZ, hmark⟩ := mark_surface input.positive (input.onFactor γ hγ) (input.order γ hγ)
      have hz : surface ∈ zs := Finset.mem_filter.mpr ⟨hs.mem_toFinset.mpr hZ, γ, hγ, hmark⟩
      obtain ⟨C, hC, hcmark⟩ := mark_curve hmark ((hP surface hz).2 γ hγ hmark hnot)
      by_cases hhigh : isHighCurveGen f Q l surface (P surface) C
      · have hCmem : C ∈ curves := Finset.mem_filter.mpr
          ⟨Finset.mem_biUnion.mpr ⟨surface, hz, Finset.mem_filter.mpr
            ⟨Ideal.mem_minimalPrimesFinset.mpr hC, hhigh⟩⟩, γ, hγ, hcmark⟩
        let i := curves.equivFin ⟨C, hCmem⟩
        have hi : e i = ⟨C, hCmem⟩ := e.apply_symm_apply ⟨C, hCmem⟩
        rcases Finset.mem_union.mp ((hd ⟨C, hCmem⟩).2.2.1 γ hγ hcmark) with ha | hb
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ <| Finset.mem_biUnion.mpr
            ⟨i, Finset.mem_univ i, by change γ ∈ A (e i); rwa [hi]⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ <| Finset.mem_biUnion.mpr
            ⟨⟨C, hCmem⟩, Finset.mem_attach _ _, hb⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨C, Finset.mem_biUnion.mpr ⟨surface, hz, Finset.mem_filter.mpr
            ⟨Ideal.mem_minimalPrimesFinset.mpr hC, hhigh⟩⟩, Finset.mem_filter.mpr ⟨hγ, hcmark⟩⟩)
    · have hcap := pieces_curve_capacity_2276 cover hm hAc
      have hcard : ((cover.union ∪ points) ∪ B_low).card ≤ cover.union.card + points.card + B_low.card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
      unfold auxCapGen
      rw [ite_eq_left hl1]
      apply le_ceil (by decide : 0 < 32 * gap2276)
      have h32 : 32 * gap2276 * (cover.union.card + points.card + B_low.card) ≤
          err2276 * auxCurves32Gen (shape f) qBox l +
          gap2276 * (2 * auxPoints32Gen (shape f) qBox l + auxLowMultPoints32Gen (shape f) qBox) := by
        have hstep1 : 32 * (gap2276 * cover.union.card) ≤ 32 * (err2276 * cover.total + gap2276 * cover.n) :=
          Nat.mul_le_mul_left 32 hcap
        nlinarith
      nlinarith
  · let cs := zs.biUnion fun surface => (divisorIdeal surface (P surface)).minimalPrimesFinset
    let curves := cs.filter (HasMark Γ s)
    have hdc := degree_bound_std_gen hqBox input.small input.proper input.box hcuts hchart
    have hdp := degree_bound_std_gen hqBox input.small input.proper input.box hcuts hp
    obtain ⟨A, B, hA, haCover, haCurves, haPoints⟩ :=
      aux_assemble_gen (curvesCap := auxCurves32Gen (shape f) qBox l) (ptsCap := auxPoints32Gen (shape f) qBox l)
        curves
        (fun γ hγ hn => by
          obtain ⟨surface, hZ, hmark⟩ := mark_surface input.positive (input.onFactor γ hγ) (input.order γ hγ)
          have hz : surface ∈ zs := Finset.mem_filter.mpr ⟨hs.mem_toFinset.mpr hZ, γ, hγ, hmark⟩
          obtain ⟨C, hC, hcmark⟩ := mark_curve hmark ((hP surface hz).2 γ hγ hmark hn)
          exact ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr
            ⟨surface, hz, Ideal.mem_minimalPrimesFinset.mpr hC⟩, γ, hγ, hcmark⟩, hcmark⟩)
        (fun C => by
          obtain ⟨hC, γ, hγ, hmark⟩ := Finset.mem_filter.mp C.property
          obtain ⟨surface, hsZ, hc⟩ := Finset.mem_biUnion.mp hC
          have hcf := surfaceCutGen_curveOnFactor input.small input.proper (hcuts surface hsZ)
            (Ideal.mem_minimalPrimesFinset.mp hc)
          obtain ⟨r, hr, hsep⟩ := canonicalChart16_2276 input.small.2.2.1.2.2
            (input.onFactor γ hγ) hcf.contains hmark
          exact recover_curve_2276 Γ s f C.val r input.small hcf hr hsep input.distinct input.degree)
        (by
          unfold auxCurves32Gen; rw [ite_eq_right hl1]
          exact (Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))).trans hdc)
        (by
          unfold auxPoints32Gen; rw [ite_eq_right hl1]
          exact (Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))).trans hdp)
    refine ⟨A.union ∪ B, haCover, ?_⟩
    have hcap := pieces_curve_capacity_2276 A hm hA
    have hcard := Finset.card_union_le A.union B
    unfold auxCapGen
    rw [ite_eq_right hl1]
    apply le_ceil (by decide : 0 < 32 * gap2276)
    have h32 : 32 * gap2276 * (A.union.card + B.card) ≤
        err2276 * auxCurves32Gen (shape f) qBox l + 2 * gap2276 * auxPoints32Gen (shape f) qBox l := by
      have hstep1 : 32 * (gap2276 * A.union.card) ≤ 32 * (err2276 * A.total + gap2276 * A.n) :=
        Nat.mul_le_mul_left 32 hcap
      nlinarith
    nlinarith

end Aux2276

/-! ### 4. Polymorphic Continued Bound (`continued_bound_2276`, `W + 293 * qBox.b + 3 < K1.p`) -/

section Continued2276
open K1_13_6_3 hiding SimpleCut
open K1_13_6_3_2
open Low6969FatPad (ShortSupport)
open Low6969GeometryCut_3 (SimpleCut invariant_of_simpleCut membershipTest_degree shortSupport_of_degree)
open P0_9_6_3 (freshImage_injective curve_degree markPoint_inj canonical_unique)
open P0_9_6_3_1 (iterate_zero_of_le differentialTaylor_degree rowAt_eval initial_dividedIterate
  chartTaylor_toComponent)
open Height2307CutEnvelope (cycleWeight_ge)

private theorem old_weight_2276 {H : Row 4} {B qB : ℕ}
    (h : TrueWeightLE H B) (hb : (shape H).b ≤ qB) :
    K1_13.TrueWeightLE H (B + 293 * qB) := by
  intro m hm
  have hpoint (i : Fin 4) : 133671 - i.val = (physicalDegree - i.val) + 293 := by
    have hi := i.isLt
    change 133671 - i.val = (133378 - i.val) + 293
    omega
  have hdegm : m.sum (fun _ a => a) ≤ qB := (MvPolynomial.le_totalDegree hm).trans hb
  have hsum : m.sum (fun i a => (133671 - i.val) * a) =
      m.sum (fun i a => (physicalDegree - i.val) * a) + 293 * m.sum (fun _ a => a) := by
    unfold Finsupp.sum
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only
    rw [hpoint i]; ring
  have hnew := h m hm
  change (H.coeff m).natDegree + m.sum (fun i a => (physicalDegree - i.val) * a) ≤ B at hnew
  change (H.coeff m).natDegree + m.sum (fun i a => (133671 - i.val) * a) ≤ B + 293 * qB
  rw [hsum]
  have h293 := Nat.mul_le_mul_left 293 hdegm
  omega

private theorem integrated_2276 {qBox : Shape} {W : ℕ} (f Q : Row 4) (r : ℕ) (P : JetIdeal) (hp : P.IsPrime)
    (hf : TrueWeightLE f anchorCutoff2276) (hfb : (shape f).b ≤ 146)
    (hQ : TrueWeightLE Q W) (hQb : (shape Q).b ≤ qBox.b) (hguard : W + 293 * qBox.b + 3 < K1.p)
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
    funext i; unfold dividedIterate
    rw [jetNumerator_eq_iterate e g D haction, mul_div_cancel_left₀ _ (pow_ne_zero _ hs)]
  have hmap : (differentialTaylor D x y).map k = chartTaylor (componentRow P) g := by
    rw [← hcanon]; exact chartTaylor_toComponent P g
  have hdegree : (chartTaylor (componentRow P) g).natDegree < taylorLength := by
    rw [← hmap]; exact natDegree_map_le.trans_lt (differentialTaylor_degree D x y (by decide) hlength hM)
  have hinitial (i : Fin 4) : dividedIterate D y i.val = jetCoordinate e i := initial_dividedIterate e D hshift i
  have hconstants : k.comp (algebraMap Geom (ContractedField P)) = componentConstants P := by
    ext a; exact toComponent_constantsAt P a
  have hcontinue (H : Row 4) (B : ℕ) (hW : K1_13.TrueWeightLE H B) (hgd : B + 3 < K1.p)
      (hH : toGeneric H ∈ P) :
      trajectory (componentConstants P) H (chartTaylor (componentRow P) g) = 0 := by
    have hzero : MvPolynomial.eval₂ (Polynomial.aeval x).toRingHom
        (fun i => dividedIterate D y i.val) H = 0 := by
      simp only [hinitial]
      exact (rowAt_eval P H).trans ((rowAt_eq_zero P H).mpr hH)
    have hh := congrArg (fun U : Polynomial (ContractedField P) => U.map k)
      (K1_13_6_3_2_2.proof (ContractedField P) D x y hx hOldM H B hW hgd hzero)
    rw [map_trajectory, hconstants, hmap, Polynomial.map_zero] at hh
    exact hh
  have hfP : toGeneric f ∈ P :=
    hcut (Ideal.subset_span (by simp : toGeneric f ∈ ({toGeneric f, toGeneric Q} : Set GeoJets)))
  have hQP : toGeneric Q ∈ P :=
    hcut (Ideal.subset_span (by simp : toGeneric Q ∈ ({toGeneric f, toGeneric Q} : Set GeoJets)))
  have hfW := old_weight_2276 hf hfb
  have hQW := old_weight_2276 hQ hQb
  have hfguard : anchorCutoff2276 + 293 * 146 + 3 < K1.p := by decide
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
    rw [hT, hinitial]; exact toComponent_jetCoordinate P i
  · exact hcontinue f _ hfW hfguard hfP
  · exact hcontinue Q _ hQW hguard hQP
  · exact hcontinue g _ (iterate_separant_weight hfW r) hfguard hg
  · intro S hS hPS hsepS; exact K1_13_6_3_2_3.proof g P hg hsep S hS hPS hsepS

private def CurveSource2276 (f Q : Row 4) (l : ℕ) (P : JetIdeal) : Prop :=
  ∃ (surface : JetIdeal) (r : ℕ) (hz : (intersectionIdeal f Q).IsMinimalPrime surface),
    (l : ℕ∞) ≤ cycleLength (intersectionIdeal f Q) surface hz.isPrime ∧
    CanonicalChart f surface r ∧ SimpleCut ((separant^[r]) f) surface P

private def FamilyCase2276 (f Q : Row 4) (l : ℕ) (A : CoeffIdeal) : Prop :=
  (dimension A = 1 ∧ CurveSource2276 f Q l (freshImage A)) ∨
  (dimension A = 2 ∧ (intersectionIdeal f Q).IsMinimalPrime (freshImage A))

private theorem curve_sum_2276 {qBox : Shape} {f Q : Row 4} {l : ℕ}
    (hcyc : (∀ P, ∀ h : (intersectionIdeal f Q).IsMinimalPrime P,
      dimension P = 2 ∧ 1 ≤ cycleLength (intersectionIdeal f Q) P h.isPrime ∧
        cycleLength (intersectionIdeal f Q) P h.isPrime ≤ ((shape f).b * qBox.b : ℕ)) ∧
      (∑ P ∈ (intersectionIdeal f Q).minimalPrimesFinset,
        (cycleWeight (intersectionIdeal f Q) P : ℚ) * affineDegree P) ≤
      (((shape f).b * qBox.b : ℕ) : ℚ))
    (T : Finset JetIdeal) (hT : ∀ P ∈ T, CurveSource2276 f Q l P) :
    (l : ℚ) * (∑ P ∈ T, affineDegree P) ≤ (membershipDegreeGen (shape f) qBox : ℕ) := by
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
        obtain ⟨r', _, _, hchart', hcut'⟩ := hd P hPT
        rw [hPparent] at hchart' hcut'
        have hEq := canonical_unique hchart' hchart
        subst r'
        exact Ideal.mem_minimalPrimesFinset.mpr hcut'.minimal
      have hB : (∑ P ∈ B, affineDegree P) ≤ (b : ℚ) * affineDegree surface :=
        principalCut_sum_affineDegree_minimalPrimes_le hcut.proper (membershipTest_degree f r)
      have hl : l ≤ cycleWeight J surface := by
        have hntop : cycleLength J surface hz.isPrime ≠ ⊤ :=
          ne_of_lt ((hcyc.1 surface hz).2.2.trans_lt (ENat.natCast_lt_top _))
        have heq : cycleWeight J surface = (cycleLength J surface hz.isPrime).toNat := by
          unfold cycleWeight
          rw [dite_eq_left hz.isPrime]
        rw [heq]
        have := (ENat.natCast_toNat hntop).symm ▸ hhigh
        exact_mod_cast this
      calc _ = (l : ℚ) * (∑ P ∈ V, affineDegree P) := (Finset.mul_sum ..).symm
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
  calc _ = ∑ P ∈ T, (l : ℚ) * affineDegree P := Finset.mul_sum ..
    _ = ∑ surface ∈ S, ∑ P ∈ T.filter (fun P => parent P = surface), (l : ℚ) * affineDegree P :=
        (Finset.sum_fiberwise_of_maps_to hm _).symm
    _ ≤ ∑ surface ∈ S, (b : ℚ) * ((cycleWeight J surface : ℚ) * affineDegree surface) :=
        Finset.sum_le_sum (fun surface _ => hfibre surface)
    _ = (b : ℚ) * ∑ surface ∈ S, (cycleWeight J surface : ℚ) * affineDegree surface :=
        (Finset.mul_sum ..).symm
    _ ≤ (b : ℚ) * (((shape f).b * qBox.b : ℕ) : ℚ) :=
        mul_le_mul_of_nonneg_left hcyc.2 (by positivity)
    _ = _ := by simp only [membershipDegreeGen, Nat.cast_mul, b]; ring

private theorem surface_sum_2276 {qBox : Shape} {f Q : Row 4}
    (hcyc : (∀ P, ∀ h : (intersectionIdeal f Q).IsMinimalPrime P,
      dimension P = 2 ∧ 1 ≤ cycleLength (intersectionIdeal f Q) P h.isPrime ∧
        cycleLength (intersectionIdeal f Q) P h.isPrime ≤ ((shape f).b * qBox.b : ℕ)) ∧
      (∑ P ∈ (intersectionIdeal f Q).minimalPrimesFinset,
        (cycleWeight (intersectionIdeal f Q) P : ℚ) * affineDegree P) ≤
      (((shape f).b * qBox.b : ℕ) : ℚ))
    (T : Finset JetIdeal) (hT : ∀ P ∈ T, (intersectionIdeal f Q).IsMinimalPrime P) :
    (∑ P ∈ T, affineDegree P) ≤ (((shape f).b * qBox.b : ℕ) : ℚ) := by
  let J := intersectionIdeal f Q
  have hsub : T ⊆ J.minimalPrimesFinset := fun P hP => Ideal.mem_minimalPrimesFinset.mpr (hT P hP)
  have hle : ∀ P ∈ T, affineDegree P ≤ (cycleWeight J P : ℚ) * affineDegree P := by
    intro P hP
    have hz := hT P hP
    have hpos : 1 ≤ cycleWeight J P := by
      have hntop : cycleLength J P hz.isPrime ≠ ⊤ :=
        ne_of_lt ((hcyc.1 P hz).2.2.trans_lt (ENat.natCast_lt_top _))
      have heq : cycleWeight J P = (cycleLength J P hz.isPrime).toNat := by
        unfold cycleWeight; rw [dite_eq_left hz.isPrime]
      rw [heq]
      have hp1 := (hcyc.1 P hz).2.1
      have : (1 : ℕ∞) ≤ ((cycleLength J P hz.isPrime).toNat : ℕ∞) := by
        rwa [ENat.natCast_toNat hntop]
      exact_mod_cast this
    calc affineDegree P = 1 * affineDegree P := (one_mul _).symm
      _ ≤ (cycleWeight J P : ℚ) * affineDegree P :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hpos) (affineDegree_nonneg _)
  calc ∑ P ∈ T, affineDegree P
      ≤ ∑ P ∈ T, (cycleWeight J P : ℚ) * affineDegree P := Finset.sum_le_sum hle
    _ ≤ ∑ P ∈ J.minimalPrimesFinset, (cycleWeight J P : ℚ) * affineDegree P :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun P _ _ => mul_nonneg (Nat.cast_nonneg _) (affineDegree_nonneg P))
    _ ≤ _ := hcyc.2

private theorem family_of_mark_2276 {Γ s f Q qBox W l} (input : CutInput2276 Γ s f Q qBox W l)
    (hqChar : 146 * qBox.b < K1.p)
    (hcyc : (∀ P, ∀ h : (intersectionIdeal f Q).IsMinimalPrime P,
      dimension P = 2 ∧ 1 ≤ cycleLength (intersectionIdeal f Q) P h.isPrime ∧
        cycleLength (intersectionIdeal f Q) P h.isPrime ≤ ((shape f).b * qBox.b : ℕ)) ∧
      (∑ P ∈ (intersectionIdeal f Q).minimalPrimesFinset,
        (cycleWeight (intersectionIdeal f Q) P : ℚ) * affineDegree P) ≤
      (((shape f).b * qBox.b : ℕ) : ℚ))
    {γ : K} (hγ : γ ∈ Γ) (hmark : ContinuedMark f Q l (extend (s γ))) :
    ∃ A : CoeffIdeal, FreshModel f A ∧ ShortSupport A ∧ FamilyCase2276 f Q l A ∧
      γ ∈ marksOn Γ s A := by
  obtain ⟨surface, r, hz, hcont⟩ := hmark
  let g := (separant^[r]) f
  have hdim (T : JetIdeal) (hT : (intersectionIdeal f Q).IsMinimalPrime T) : dimension T = 2 :=
    (hcyc.1 T hT).1
  have hnum : (shape f).b * qBox.b < K1.p :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ input.small.2.2.1.1) hqChar
  have hsmall : cycleLength (intersectionIdeal f Q) surface hz.base.isPrime < (K1.p : ℕ∞) :=
    (hcyc.1 surface hz.base).2.2.trans_lt (by exact_mod_cast hnum)
  have integrate (P : JetIdeal) (hp : P.IsPrime) (hle : surface ≤ P)
      (hpoint : P ≤ markIdeal (extend (s γ))) (hI : Invariant g P)
      (hE : toGeneric (membershipTest g) ∈ P)
      (hbranch : P = surface ∨ SimpleCut g surface P) :
      ∃ A : CoeffIdeal, FreshModel f A ∧ ShortSupport A ∧ FamilyCase2276 f Q l A ∧
        γ ∈ marksOn Γ s A := by
    have hg : toGeneric g ∈ P := hle (hz.chart.2.1 r le_rfl)
    have hsep : toGeneric (separant g) ∉ P :=
      fun hm => hz.regular (mem_markIdeal.mp (hpoint hm))
    obtain ⟨U, hU, hshort⟩ := integrated_2276 (qBox := qBox) f Q r P hp
      input.small.2.2.2 input.small.2.2.1.1 input.weight input.box.1 input.guard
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

theorem continued_bound_2276 {Γ s f Q qBox W l} (input : CutInput2276 Γ s f Q qBox W l)
    (hqChar : 146 * qBox.b < K1.p) :
    ∃ C D : Pieces Γ, C.curves s ∧ D.surfaces s ∧
      (∀ i, 0 < C.degree i) ∧ (∀ i, 0 < D.degree i) ∧
      (∀ γ ∈ Γ, ContinuedMark f Q l (extend (s γ)) → γ ∈ C.union ∪ D.union) ∧
      l * C.total ≤ membershipDegreeGen (shape f) qBox ∧
      2 * D.total ≤ 133378 * (shape f).b * qBox.b := by
  have h2 : Low6969GeometryCut_3.c2 := Low6969FatPad.padding
  have hc := cutCycle_gen_2276 input.small input.proper qBox input.box
  let B := Γ.filter (fun γ => ContinuedMark f Q l (extend (s γ)))
  have hw (γ : B) :
      ∃ A : CoeffIdeal, FreshModel f A ∧ ShortSupport A ∧ FamilyCase2276 f Q l A ∧
        γ.val ∈ marksOn Γ s A := by
    obtain ⟨hγ, hmark⟩ := Finset.mem_filter.mp γ.property
    exact family_of_mark_2276 input hqChar hc hγ hmark
  let A : B → CoeffIdeal := fun γ => Classical.choose (hw γ)
  have hA (γ : B) : FreshModel f (A γ) ∧ ShortSupport (A γ) ∧ FamilyCase2276 f Q l (A γ) ∧
      γ.val ∈ marksOn Γ s (A γ) := Classical.choose_spec (hw γ)
  let T := B.attach.image A
  let Tc := T.filter (fun P => dimension P = 1)
  let Td := T.filter (fun P => dimension P = 2)
  have hT (P : CoeffIdeal) (hp : P ∈ T) :
      FreshModel f P ∧ ShortSupport P ∧ FamilyCase2276 f Q l P ∧ (marksOn Γ s P).Nonempty := by
    obtain ⟨γ, _, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨(hA γ).1, (hA γ).2.1, (hA γ).2.2.1, ⟨γ.val, (hA γ).2.2.2⟩⟩
  have hd (P : CoeffIdeal) (hp : P ∈ T) : dimension P = 1 ∨ dimension P = 2 :=
    (hT P hp).2.2.1.imp And.left And.left
  have hC (P : CoeffIdeal) (hp : P ∈ Tc) : CurveSource2276 f Q l (freshImage P) := by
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
    intro P hp; have hm := (hT P hp).1; exact ⟨hm.prime, hm.regular⟩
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
    · exact Finset.mem_union_left _ (mem_piecesOf.mpr ⟨_, Finset.mem_filter.mpr ⟨hmem, h⟩, (hA γ').2.2.2⟩)
    · exact Finset.mem_union_right _ (mem_piecesOf.mpr ⟨_, Finset.mem_filter.mpr ⟨hmem, h⟩, (hA γ').2.2.2⟩)
  · have hsum := curve_sum_2276 hc (Tc.image freshImage) (by
      intro P hp; obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hp; exact hC A hA)
    have heq : (∑ P ∈ Tc, affineDegree P) = ∑ P ∈ Tc.image freshImage, affineDegree P := by
      rw [Finset.sum_image (fun P hP R hR h => hinj (Finset.mem_filter.mp hP).1
        (Finset.mem_filter.mp hR).1 h)]
      apply Finset.sum_congr rfl; intro P hP
      obtain ⟨ht, he⟩ := Finset.mem_filter.mp hP
      have hf := (hT P ht).1
      exact curve_degree P hf.prime hf.extended_prime he hf.birational
    rw [← heq] at hsum
    exact_mod_cast
      (mul_le_mul_of_nonneg_left (piecesOf_le_degree (T := Tc) (part := marksOn Γ s))
        (show (0 : ℚ) ≤ l by positivity)).trans hsum
  · have hsum := surface_sum_2276 hc (Td.image freshImage) (by
      intro P hp; obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hp; exact hD A hA)
    have hbound : (2 : ℚ) * (D.total : ℚ) ≤ 133378 * (((shape f).b * qBox.b : ℕ) : ℚ) := by
      calc _ ≤ 2 * (∑ P ∈ Td, affineDegree P) :=
            mul_le_mul_of_nonneg_left (piecesOf_le_degree (T := Td) (part := marksOn Γ s)) (by positivity)
        _ ≤ ∑ P ∈ Td, 133378 * affineDegree (freshImage P) := by
            rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro P hP
            obtain ⟨ht, he⟩ := Finset.mem_filter.mp hP
            have hf := (hT P ht).1
            exact h2 P hf.prime hf.extended_prime he hf.birational (hT P ht).2.1
        _ = 133378 * (∑ P ∈ Td.image freshImage, affineDegree P) := by
            rw [Finset.mul_sum, Finset.sum_image (fun P hP R hR h =>
              hinj (Finset.mem_filter.mp hP).1 (Finset.mem_filter.mp hR).1 h)]
        _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)
    rw [Nat.mul_assoc]
    exact_mod_cast hbound

end Continued2276

/-! ### 5. Polymorphic Non-Gate Pricing (`price_of_witness_2276`) -/

private theorem hasBranch_of_mixed_2276 {f Q l g S} (h : MixedMark f Q l g)
    (hs : ∀ P, (∃ r, K1_13_6.HighChart f Q l g P r) → P ∈ S) : hasBranch f Q l S g := by
  obtain ⟨surf, r, hz, hE, C, hC, hP, hterminal⟩ := h
  have hr : MvPolynomial.eval (K1_13_6_2.actualPoint g) (toGeneric (separant ((separant^[r]) f))) ≠ 0 := by
    rw [Low6969GeometryCut_2.eval_actualPoint]
    exact fun hzero => hz.regular (Low6969GeometryCut_2.genericCoeffs_injective (by simpa using hzero))
  have hc : toGeneric (separant ((separant^[r]) f)) ∉ C := fun hmem => hr (hP hmem)
  let b : Branch f Q l := ⟨surf, r, hz.base, hz.high, hz.chart, hz.invariant, hE, C, hC, hc, hterminal⟩
  exact ⟨b, hs surf ⟨r, hz⟩, hP, hr⟩

private theorem orderCost_const {Γ s f Q l S} (D : Data Γ s f Q l S) :
    orderCost D (fun _ => l) = l * tally D D.branches := by
  unfold orderCost tally
  rw [Finset.mul_sum]

private theorem assemble_tally_bound_2276 {w Γ s f Q qBox W l surfCap}
    (hm : Messages2276 w Γ s) (input : CutInput2276 Γ s f Q qBox W l)
    (hqBox : FullChamber qBox) (hqUnit : InBox ⟨1, 3, 1⟩ qBox) (hqChar : 146 * qBox.b < K1.p)
    (htally : ∀ D : Data Γ s f Q l Set.univ, l * tally D D.branches ≤ surfCap) :
    Γ.card ≤ ceilDiv (surfCap + continuedCapGen (shape f) qBox) l +
      surfaceCapGen (shape f) qBox + auxCapGen (shape f) qBox l := by
  obtain ⟨U, hUcov, hUcard⟩ := aux_bound_2276 hm input hqBox hqUnit hqChar
  let D : Data Γ s f Q l Set.univ := Low6969SharedTally.build Set.univ
  obtain ⟨C, E, hC, hCpos, hCcov, hCbd⟩ := data_pieces D input
  obtain ⟨Dc, Ds, hDc, hDs, hDcpos, hDspos, hDcov, hDcbd, hDsbd⟩ := continued_bound_2276 input hqChar
  have hcover : Γ ⊆ U ∪ (C.union ∪ E) ∪ (Dc.union ∪ Ds.union) := by
    intro γ hγ
    by_cases hh : HighMark f Q l (extend (s γ))
    · have hdeg : (extend (s γ)).natDegree ≤ physicalDegree := by
        rw [Polynomial.natDegree_map]; exact hm.degree_le_70 hγ
      rcases highMark_cases hdeg hh with h | h
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (hCcov γ hγ (hasBranch_of_mixed_2276 h fun _ _ => Set.mem_univ _)))
      · exact Finset.mem_union_right _ (hDcov γ hγ h)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hUcov γ hγ hh))
  have hM : C.union.card + E.card ≤ tally D D.branches := by
    have hCC := pieces_curve_capacity_integral_2276 C hm hC hCpos
    unfold tally
    omega
  have hlm : l * (C.union.card + E.card) ≤ surfCap :=
    (Nat.mul_le_mul_left l hM).trans (htally D)
  have hlc : l * Dc.union.card ≤ continuedCapGen (shape f) qBox := by
    unfold continuedCapGen
    apply le_ceil (by decide : 0 < gap2276)
    have hD' := pieces_curve_capacity_2276 Dc hm hDc
    have hDn : Dc.n ≤ Dc.total := by
      unfold Pieces.total
      calc Dc.n = ∑ _i : Fin Dc.n, 1 := by simp
        _ ≤ ∑ i : Fin Dc.n, Dc.degree i := Finset.sum_le_sum fun i _ => hDcpos i
    have h3 : gap2276 * (l * Dc.union.card) ≤ (err2276 + 2 * gap2276) * (l * Dc.total) := by
      have h1 := Nat.mul_le_mul_left l hD'
      have h2 := Nat.mul_le_mul_left l hDn
      nlinarith
    have h4 := Nat.mul_le_mul_left (err2276 + 2 * gap2276) hDcbd
    nlinarith
  have hmain : (C.union.card + E.card) + Dc.union.card ≤
      ceilDiv (surfCap + continuedCapGen (shape f) qBox) l := by
    apply le_ceil input.positive
    have : ((C.union.card + E.card) + Dc.union.card) * l =
        l * (C.union.card + E.card) + l * Dc.union.card := by ring
    omega
  have hsurf : Ds.union.card ≤ surfaceCapGen (shape f) qBox := by
    have hF' := pieces_surface_capacity_2276 Ds hm hDs hDspos
    unfold surfaceCapGen
    change Ds.union.card ≤ 2 * (133378 * (shape f).b * qBox.b)
    omega
  have hcard : Γ.card ≤ U.card + (C.union.card + E.card) + Dc.union.card + Ds.union.card := by
    have h0 := Finset.card_le_card hcover
    have h1 := Finset.card_union_le (U ∪ (C.union ∪ E)) (Dc.union ∪ Ds.union)
    have h2 := Finset.card_union_le U (C.union ∪ E)
    have h3 := Finset.card_union_le C.union E
    have h4 := Finset.card_union_le Dc.union Ds.union
    omega
  omega

theorem price_of_witness_2276 {w : I → K} {Γ : Finset K} {s : K → Polynomial K}
    {qBox : Shape} {P H f : Row 4} {k a l W : ℕ}
    (hm : Messages2276 w Γ s) (hsmall : SmallFactor2276 f)
    (hchar : f.degreeOf 3 < K1.p)
    (hqBox : FullChamber qBox) (hqUnit : InBox ⟨1, 3, 1⟩ qBox)
    (hqChar : 146 * qBox.b < K1.p) (hguard : W + 293 * qBox.b + 3 < K1.p)
    (hon : ∀ γ ∈ Γ, OnFactor f (extend (s γ)))
    (hoff : ∀ γ ∈ Γ, atJet H (extend (s γ)) ≠ 0)
    (hP : P ≠ 0) (hH : H ≠ 0) (hc : IsRelPrime f H) (hpos : 0 < l) (hl : l ≤ k - a)
    (hbox : InBox (shape P) qBox) (hweight : TrueWeightLE P W)
    (hord : ∀ γ ∈ Γ, OrderAt P (extend (s γ)) k)
    (divH : H ^ k ∣ P) (divF : f ^ a ∣ P) (exactF : ¬ f ^ (a + 1) ∣ P) :
    ∀ h : Shape, InBox h (shape H) → Γ.card ≤ nonGatePrice2276 (shape f) h qBox l := by
  intro h hfloor
  obtain ⟨Q, hproper, hboxQ, hweightQ, horderQ⟩ :=
    exists_divided_cut_2276 hP hH hsmall.1 hsmall.2.1 hchar hc hl hbox hweight divH divF exactF
  have hQP : InBox (shape Q) qBox :=
    ⟨hboxQ.1.trans (Nat.sub_le _ _), hboxQ.2.1.trans (Nat.sub_le _ _), hboxQ.2.2.trans (Nat.sub_le _ _)⟩
  have horder (γ) (hγ : γ ∈ Γ) := horderQ _ (hoff γ hγ) (hord γ hγ)
  have hfloorQ : InBox (shape Q) (residualBoxGen qBox h l) :=
    ⟨hboxQ.1.trans (Nat.sub_le_sub_left (Nat.mul_le_mul_left l hfloor.1) _),
      hboxQ.2.1.trans (Nat.sub_le_sub_left (Nat.mul_le_mul_left l hfloor.2.1) _),
      hboxQ.2.2.trans (Nat.sub_le_sub_left (Nat.mul_le_mul_left l hfloor.2.2) _)⟩
  let qh := chamberHull (residualBoxGen qBox h l)
  have hQh : InBox (shape Q) qh := hull_includes hfloorQ
  have hch := hull_valid (residualBoxGen qBox h l)
  have hqhb : qh.b ≤ qBox.b := by
    have hjb : qBox.j ≤ qBox.b := hqBox.1.1
    change max (qBox.b - l * h.b) (qBox.j - l * h.j) ≤ qBox.b
    exact max_le (Nat.sub_le _ _) ((Nat.sub_le _ _).trans hjb)
  have input : CutInput2276 Γ s f Q qBox W l :=
    ⟨hm.distinct, fun γ hγ => hm.degree_le_70 hγ, hsmall, hon, hpos, hproper, hQP, hweightQ, hguard, horder⟩
  have inputh : CutInput2276 Γ s f Q qh W l :=
    ⟨hm.distinct, fun γ hγ => hm.degree_le_70 hγ, hsmall, hon, hpos, hproper, hQh, hweightQ,
      lt_of_le_of_lt (by omega) hguard, horder⟩
  apply assemble_tally_bound_2276 hm input hqBox hqUnit hqChar
  intro D
  have h0 : l * tally D D.branches ≤ ceilDiv (surfaceNumerator32Gen (shape f).chamber qBox) 32 := by
    apply le_ceil (by decide : 0 < 32)
    have hsb := surface_budget_gen D input ⟨hqBox.1.1, hqBox.1.2, hqBox.2⟩ (fun _ => l) (fun b _ => b.high)
    rw [orderCost_const] at hsb
    simpa only [Nat.mul_comm 32] using hsb
  have h1 : l * tally D D.branches ≤
      if 0 < qh.t then min (ceilDiv (surfaceNumerator32Gen (shape f).chamber qBox) 32)
        (ceilDiv (surfaceNumerator32Gen (shape f).chamber qh) 32)
      else ceilDiv (surfaceNumerator32Gen (shape f).chamber qBox) 32 := by
    split_ifs with hqt
    · refine le_min h0 ?_
      apply le_ceil (by decide : 0 < 32)
      have hsb := surface_budget_gen D inputh ⟨hch.1, hch.2.1, hqt⟩ (fun _ => l) (fun b _ => b.high)
      rw [orderCost_const] at hsb
      simpa only [Nat.mul_comm 32] using hsb
    · exact h0
  unfold bestContractedSurfaceCapGen
  dsimp only
  by_cases htf : tiltedFits (shape f)
  · rw [ite_eq_left htf]
    by_cases hqt2 : 0 < qh.t
    · rw [ite_eq_left hqt2, ite_eq_left hqt2]
      rw [ite_eq_left hqt2] at h1
      refine le_min (le_min h1 ?_) ?_
      · apply le_ceil (by decide : 0 < 1920)
        have hbb := bent_budget_gen D input ⟨hqBox.1.1, hqBox.1.2, Nat.zero_le _⟩ (fun _ => l) (fun b _ => b.high) htf
        rw [orderCost_const] at hbb
        simpa only [Nat.mul_comm 1920] using hbb
      · apply le_ceil (by decide : 0 < 1920)
        have hbb := bent_budget_gen D inputh hch (fun _ => l) (fun b _ => b.high) htf
        rw [orderCost_const] at hbb
        simpa only [Nat.mul_comm 1920] using hbb
    · rw [ite_eq_right hqt2, ite_eq_right hqt2]
      rw [ite_eq_right hqt2] at h1
      refine le_min h1 ?_
      apply le_ceil (by decide : 0 < 1920)
      have hbb := bent_budget_gen D input ⟨hqBox.1.1, hqBox.1.2, Nat.zero_le _⟩ (fun _ => l) (fun b _ => b.high) htf
      rw [orderCost_const] at hbb
      simpa only [Nat.mul_comm 1920] using hbb
  · rw [ite_eq_right htf]
    exact h1

/-! ### 6. Chamber-Aware Shave-1C Third-Cut & Cover Counts (`Bank 4` and `Bank 12`) -/

section SharedAndGateCover2276

private theorem thirdCut_degree_shave1C_gen {Γ s f Q qBox qR W l}
    (input : CutInput2276 Γ s f Q qBox W l)
    (hqBox : FullChamber qBox) (hqR : FullChamber qR)
    (surfaces : Finset (Ideal GeoJets)) (R : Row 4)
    (origin : ∀ P ∈ surfaces, ∃ h : (intersectionIdeal f Q).IsMinimalPrime P,
      (l : ℕ∞) ≤ cycleLength (intersectionIdeal f Q) P h.isPrime)
    (hboxR : InBox (shape R) qR)
    (hproper : ∀ P ∈ surfaces, toGeneric R ∉ P)
    {h : Shape} (hh : FullChamber h) :
    let curves := surfaces.biUnion fun P => (divisorIdeal P R).minimalPrimesFinset
    32 * l * (∑ C ∈ curves, sectionDegree C (h.scale 6)) ≤
      6 * mixed32 (anchorBox f) qBox qR h := by
  classical
  intro curves
  let p := anchorBox f
  have hf0 := P0_9_6_1_1.toGeneric_ne_zero input.small.1.ne_zero
  have hQ0 : toGeneric Q ≠ 0 := P0_9_6_1_1.toGeneric_ne_zero fun hz =>
    input.proper (hz.symm ▸ dvd_zero f)
  have hprop := proper_generic f Q input.small.1 input.proper
  have hp : FullChamber p := ⟨shape_chamber f, input.small.2.1⟩
  let comps (P : Ideal GeoJets) := (divisorIdeal P R).minimalPrimesFinset
  let d := fun C => sectionDegree C (h.scale 6)
  have hv_ex (P : Ideal GeoJets) :
      ∃ v : ℕ, P ∈ surfaces →
        (∃ hs : (intersectionIdeal f Q).IsMinimalPrime P,
          cycleLength (intersectionIdeal f Q) P hs.isPrime = (v : ℕ∞)) ∧ l ≤ v := by
    by_cases hP : P ∈ surfaces
    · obtain ⟨hs, hl⟩ := origin P hP
      obtain ⟨v, _, _, hlen, _⟩ :=
        lowHasse_order_gen (l := l) hs input.small.1 input.proper input.box
      rw [hlen] at hl
      exact ⟨v, fun _ => ⟨⟨hs, hlen⟩, by exact_mod_cast hl⟩⟩
    · exact ⟨0, fun hn => (hP hn).elim⟩
  choose v hv using hv_ex
  have hsingle (P : Ideal GeoJets) (hP : P ∈ surfaces) :
      6 * l * (∑ C ∈ comps P, d C) ≤ v P * surfaceDegree P (qR.scale 6) (h.scale 6) := by
    obtain ⟨⟨hs, _⟩, hlv⟩ := hv P hP
    have hdim := pair_dimension hf0 hprop hs
    have hpd := P0_9_6_1_1.proper_divisor P (toGeneric R) qR h hs.isPrime hdim hqR hh
      (hproper P hP) (toGeneric_fits hboxR)
    calc 6 * l * (∑ C ∈ comps P, d C)
        = l * (6 * ∑ C ∈ comps P, d C) := by ring
      _ ≤ l * surfaceDegree P (qR.scale 6) (h.scale 6) := Nat.mul_le_mul_left l hpd
      _ ≤ v P * surfaceDegree P (qR.scale 6) (h.scale 6) := Nat.mul_le_mul_right _ hlv
  have hsum : 6 * l * (∑ C ∈ curves, d C) ≤
      ∑ P ∈ surfaces, v P * surfaceDegree P (qR.scale 6) (h.scale 6) := by
    calc 6 * l * (∑ C ∈ curves, d C)
        ≤ 6 * l * (∑ P ∈ surfaces, ∑ C ∈ comps P, d C) :=
          Nat.mul_le_mul_left _ (P0_9_6_1_1.sum_biUnion_bound surfaces comps d)
      _ = ∑ P ∈ surfaces, 6 * l * (∑ C ∈ comps P, d C) := Finset.mul_sum ..
      _ ≤ _ := Finset.sum_le_sum hsingle
  have hwp := P0_9_6_1_1.weighted_pair _ _ p qBox qR h hf0 hQ0 hprop hp hqBox hqR hh
    (toGeneric_fits ⟨le_max_left _ _, le_rfl, le_rfl⟩) (toGeneric_fits input.box)
    surfaces v (fun P hP => (hv P hP).1)
  have hmul := Nat.mul_le_mul_left 32 hsum
  have h6 : 6 * (32 * l * (∑ C ∈ curves, d C)) ≤ 6 * (6 * mixed32 p qBox qR h) := by nlinarith
  exact Nat.le_of_mul_le_mul_left h6 (by decide)

private theorem thirdCut_count_shave1C_gen {w Γ s f Q qBox qR W l}
    (hm : Messages2276 w Γ s) (input : CutInput2276 Γ s f Q qBox W l)
    (hqBox : FullChamber qBox) (hqR : FullChamber qR)
    (surfaces : Finset (Ideal GeoJets)) (R : Row 4)
    (origin : ∀ P ∈ surfaces, ∃ h : (intersectionIdeal f Q).IsMinimalPrime P,
      (l : ℕ∞) ≤ cycleLength (intersectionIdeal f Q) P h.isPrime)
    (hboxR : InBox (shape R) qR)
    (hproper : ∀ P ∈ surfaces, toGeneric R ∉ P)
    (hzero : ∀ γ ∈ Γ, atJet R (extend (s γ)) = 0) :
    (Γ.filter fun γ => Low6969SharedThirdCut.Marked f Q l surfaces (extend (s γ))).card ≤
      preciseFee1CGen (shape f) qBox qR l := by
  let p := anchorBox f
  have hp : FullChamber p := ⟨shape_chamber f, input.small.2.1⟩
  have hchart := P0_9_6_1_1.full_chart taylorLength (show 0 < 133379 by decide) p
  let allCurves := surfaces.biUnion fun P => (divisorIdeal P R).minimalPrimesFinset
  let curves := allCurves.filter (HasMark Γ s)
  have hf0 := P0_9_6_1_1.toGeneric_ne_zero input.small.1.ne_zero
  have hprop := proper_generic f Q input.small.1 input.proper
  have hrecover : ∀ C : curves, ∃ (A B : Finset K) (d : ℕ),
      A ⊆ Γ ∧ CurveSections A s d ∧
      (∀ γ ∈ Γ, C.val ≤ markIdeal (extend (s γ)) → γ ∈ A ∪ B) ∧
      6 * d ≤ sectionDegree C.val ((chart taylorLength p).scale 6) ∧
      6 * B.card ≤ sectionDegree C.val (p.scale 6) ∧
      6 ≤ sectionDegree C.val (p.scale 6) := by
    intro C
    obtain ⟨hC, γ, hγ, hmark⟩ := Finset.mem_filter.mp C.property
    obtain ⟨surf, hsurf, hc⟩ := Finset.mem_biUnion.mp hC
    obtain ⟨hZ, _⟩ := origin surf hsurf
    have hcf : CurveOnFactor f C.val :=
      curve_of_proper_cut hZ.isPrime (pair_dimension hf0 hprop hZ)
        (hZ.le (Ideal.subset_span (by simp))) (hproper surf hsurf)
        (Ideal.mem_minimalPrimesFinset.mp hc)
    obtain ⟨r, hr, hsep⟩ := canonicalChart16_2276 input.small.2.2.1.2.2
      (input.onFactor γ hγ) hcf.contains hmark
    exact recover_curve_2276 Γ s f C.val r input.small hcf hr hsep input.distinct input.degree
  choose A B d hd using hrecover
  let e := curves.equivFin.symm
  let cover : Pieces Γ :=
    ⟨curves.card, fun i => A (e i), fun i => (hd (e i)).1, fun i => d (e i)⟩
  let points := curves.attach.biUnion B
  have hsub : (Γ.filter fun γ => Low6969SharedThirdCut.Marked f Q l surfaces (extend (s γ))) ⊆
      cover.union ∪ points := by
    intro γ hγ
    obtain ⟨hΓ, surf, hsurf, r, hch⟩ := Finset.mem_filter.mp hγ
    obtain ⟨C, hC, hcmark⟩ := mark_curve hch.point (hzero γ hΓ)
    have hCmem : C ∈ curves := Finset.mem_filter.mpr
      ⟨Finset.mem_biUnion.mpr ⟨surf, hsurf, Ideal.mem_minimalPrimesFinset.mpr hC⟩, γ, hΓ, hcmark⟩
    let i := curves.equivFin ⟨C, hCmem⟩
    have hi : e i = ⟨C, hCmem⟩ := e.apply_symm_apply ⟨C, hCmem⟩
    rcases Finset.mem_union.mp ((hd ⟨C, hCmem⟩).2.2.1 γ hΓ hcmark) with ha | hb
    · exact Finset.mem_union_left _ <| Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_univ i, by change γ ∈ A (e i); rwa [hi]⟩
    · exact Finset.mem_union_right _ <| Finset.mem_biUnion.mpr
        ⟨⟨C, hCmem⟩, Finset.mem_attach _ _, hb⟩
  have hdeg_c := thirdCut_degree_shave1C_gen input hqBox hqR surfaces R origin hboxR hproper hchart
  have hdeg_p := thirdCut_degree_shave1C_gen input hqBox hqR surfaces R origin hboxR hproper hp
  have htot : 32 * l * cover.total ≤ mixed32 p qBox qR (chart taylorLength p) := by
    let deg := fun C => sectionDegree C ((chart taylorLength p).scale 6)
    have hsum : 6 * cover.total ≤ ∑ C ∈ curves, deg C := by
      change 6 * (∑ i, d (e i)) ≤ _
      rw [Finset.mul_sum]
      calc _ ≤ ∑ i, deg (e i).val := Finset.sum_le_sum fun i _ => (hd (e i)).2.2.2.1
        _ = _ := by
          rw [← Finset.sum_attach curves deg]
          exact Fintype.sum_equiv e _ _ (fun _ => rfl)
    have hle := Finset.sum_le_sum_of_subset (f := deg) (Finset.filter_subset (HasMark Γ s) allCurves)
    have h6 : 6 * (32 * l * cover.total) ≤ 6 * mixed32 p qBox qR (chart taylorLength p) := by nlinarith
    exact Nat.le_of_mul_le_mul_left h6 (by decide)
  have hpts : 32 * l * (points.card + cover.n) ≤ 2 * mixed32 p qBox qR p := by
    let deg := fun C => sectionDegree C (p.scale 6)
    have hB : 6 * points.card ≤ ∑ C ∈ curves, deg C := by
      calc _ ≤ 6 * (∑ C ∈ curves.attach, (B C).card) := Nat.mul_le_mul_left _ Finset.card_biUnion_le
        _ = ∑ C ∈ curves.attach, 6 * (B C).card := by rw [Finset.mul_sum]
        _ ≤ ∑ C ∈ curves.attach, deg C.val := Finset.sum_le_sum fun C _ => (hd C).2.2.2.2.1
        _ = _ := Finset.sum_attach curves deg
    have hN : 6 * cover.n ≤ ∑ C ∈ curves, deg C := by
      calc _ = ∑ _ ∈ curves.attach, 6 := by simp [cover, Nat.mul_comm]
        _ ≤ ∑ C ∈ curves.attach, deg C.val := Finset.sum_le_sum fun C _ => (hd C).2.2.2.2.2
        _ = _ := Finset.sum_attach curves deg
    have hle := Finset.sum_le_sum_of_subset (f := deg) (Finset.filter_subset (HasMark Γ s) allCurves)
    have h6 : 6 * (32 * l * (points.card + cover.n)) ≤ 6 * (2 * mixed32 p qBox qR p) := by nlinarith
    exact Nat.le_of_mul_le_mul_left h6 (by decide)
  have hcap := pieces_curve_capacity_2276 cover hm (fun i => (hd (e i)).2.1)
  have hcard : (Γ.filter fun γ => Low6969SharedThirdCut.Marked f Q l surfaces (extend (s γ))).card ≤
      cover.union.card + points.card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  unfold preciseFee1CGen
  apply le_ceil (Nat.mul_pos (by decide : 0 < 32 * gap2276) input.positive)
  have hmain : (cover.union.card + points.card) * (32 * gap2276 * l) ≤
      err2276 * mixed32 p qBox qR (chart taylorLength p) + 2 * gap2276 * mixed32 p qBox qR p := by
    have h1 := Nat.mul_le_mul_left (32 * l) hcap
    nlinarith
  exact (Nat.mul_le_mul_right _ hcard).trans hmain

private theorem cover_counts_gen {w Γ s f Q qBox qR W l} {S_pers : Set (Ideal GeoJets)}
    (hm : Messages2276 w Γ s) (input : CutInput2276 Γ s f Q qBox W l)
    (hqBox : FullChamber qBox) (hqUnit : InBox ⟨1, 3, 1⟩ qBox) (hqChar : 146 * qBox.b < K1.p)
    (hqR : FullChamber qR)
    (havoider : ∀ surfaces : Finset (Ideal GeoJets), (∀ P ∈ surfaces, P ∉ S_pers) →
      ∃ R : Row 4, InBox (shape R) qR ∧ (∀ γ ∈ Γ, atJet R (extend (s γ)) = 0) ∧
        ∀ P ∈ surfaces, toGeneric R ∉ P)
    (data : Data Γ s f Q l S_pers) :
    ∃ a c d : ℕ,
      Γ.card ≤ a + c + d + tally data data.branches + preciseFee1CGen (shape f) qBox qR l ∧
      a ≤ auxCapGen (shape f) qBox l ∧
      l * c ≤ continuedCapGen (shape f) qBox ∧
      d ≤ surfaceCapGen (shape f) qBox := by
  let mins := (intersectionIdeal f Q).finite_minimalPrimes_of_isNoetherianRing
  let S := mins.toFinset.filter (fun P => P ∉ S_pers ∧
    ∃ h : (intersectionIdeal f Q).IsMinimalPrime P,
      (l : ℕ∞) ≤ cycleLength (intersectionIdeal f Q) P h.isPrime)
  obtain ⟨R, hRbox, hRzero, hRavoid⟩ := havoider S (fun P hP => (Finset.mem_filter.mp hP).2.1)
  let U3 := Γ.filter (fun γ => Low6969SharedThirdCut.Marked f Q l S (extend (s γ)))
  have hU3 : U3.card ≤ preciseFee1CGen (shape f) qBox qR l :=
    thirdCut_count_shave1C_gen hm input hqBox hqR S R
      (fun P hP => (Finset.mem_filter.mp hP).2.2) hRbox hRavoid hRzero
  obtain ⟨U1, hU1cov, hU1card⟩ := aux_bound_2276 hm input hqBox hqUnit hqChar
  obtain ⟨C, E, hC, hCpos, hCcov, hCbd⟩ := data_pieces data input
  obtain ⟨Dc, Ds, hDc, hDs, hDcpos, hDspos, hDcov, hDcbd, hDsbd⟩ := continued_bound_2276 input hqChar
  have hcover : Γ ⊆ U1 ∪ (C.union ∪ E) ∪ (Dc.union ∪ Ds.union) ∪ U3 := by
    intro γ hγ
    by_cases hh : HighMark f Q l (extend (s γ))
    · have hdeg : (extend (s γ)).natDegree ≤ physicalDegree := by
        rw [Polynomial.natDegree_map]; exact hm.degree_le_70 hγ
      rcases highMark_cases hdeg hh with h | h
      · by_cases hu : γ ∈ U3
        · exact Finset.mem_union_right _ hu
        · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (hCcov γ hγ (hasBranch_of_mixed_2276 h ?_))))
          intro P ⟨r, hch⟩
          by_contra hn
          have hP' : P ∈ S := Finset.mem_filter.mpr
            ⟨mins.mem_toFinset.mpr hch.base, hn, hch.base, hch.high⟩
          exact hu (Finset.mem_filter.mpr ⟨hγ, P, hP', r, hch⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hDcov γ hγ h))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (hU1cov γ hγ hh)))
  have hM : C.union.card + E.card ≤ tally data data.branches := by
    have hCC := pieces_curve_capacity_integral_2276 C hm hC hCpos
    unfold tally
    omega
  have hlc : l * Dc.union.card ≤ continuedCapGen (shape f) qBox := by
    unfold continuedCapGen
    apply le_ceil (by decide : 0 < gap2276)
    have hD' := pieces_curve_capacity_2276 Dc hm hDc
    have hDn : Dc.n ≤ Dc.total := by
      unfold Pieces.total
      calc Dc.n = ∑ _i : Fin Dc.n, 1 := by simp
        _ ≤ ∑ i : Fin Dc.n, Dc.degree i := Finset.sum_le_sum fun i _ => hDcpos i
    have h3 : gap2276 * (l * Dc.union.card) ≤ (err2276 + 2 * gap2276) * (l * Dc.total) := by
      have h1 := Nat.mul_le_mul_left l hD'
      have h2 := Nat.mul_le_mul_left l hDn
      nlinarith
    have h4 := Nat.mul_le_mul_left (err2276 + 2 * gap2276) hDcbd
    nlinarith
  have hsurf : Ds.union.card ≤ surfaceCapGen (shape f) qBox := by
    have hF' := pieces_surface_capacity_2276 Ds hm hDs hDspos
    unfold surfaceCapGen
    change Ds.union.card ≤ 2 * (133378 * (shape f).b * qBox.b)
    omega
  have hcard : Γ.card ≤ U1.card + Dc.union.card + Ds.union.card + tally data data.branches +
      preciseFee1CGen (shape f) qBox qR l := by
    have h0 := Finset.card_le_card hcover
    have h1 := Finset.card_union_le ((U1 ∪ (C.union ∪ E)) ∪ (Dc.union ∪ Ds.union)) U3
    have h2 := Finset.card_union_le (U1 ∪ (C.union ∪ E)) (Dc.union ∪ Ds.union)
    have h3 := Finset.card_union_le U1 (C.union ∪ E)
    have h4 := Finset.card_union_le C.union E
    have h5 := Finset.card_union_le Dc.union Ds.union
    omega
  exact ⟨U1.card, Dc.union.card, Ds.union.card, hcard, hU1card, hlc, hsurf⟩

theorem cover_counts_4_2276 {w Γ s f Q l} (hm : Messages2276 w Γ s)
    (input : CutInput2276 Γ s f Q primaryBox4 weightCutoff4 l)
    (data : Data Γ s f Q l {P | PersistentBox Γ s P}) :
    ∃ a c d : ℕ,
      Γ.card ≤ a + c + d + tally data data.branches + preciseFee1CGen (shape f) primaryBox4 primaryBox4 l ∧
      a ≤ auxCapGen (shape f) primaryBox4 l ∧
      l * c ≤ continuedCapGen (shape f) primaryBox4 ∧
      d ≤ surfaceCapGen (shape f) primaryBox4 :=
  cover_counts_gen hm input ⟨⟨by decide, by decide⟩, by decide⟩ ⟨by decide, by decide, by decide⟩
    (by decide) ⟨⟨by decide, by decide⟩, by decide⟩
    (fun S hS => by
      obtain ⟨R, hR, hAv⟩ := common_avoider_box Γ s S hS
      exact ⟨R, hR.1, hR.2, hAv⟩) data

theorem cover_counts_12_2276 {w Γ s f Q qBox W l} (hm : Messages2276 w Γ s)
    (input : CutInput2276 Γ s f Q qBox W l)
    (hqBox : FullChamber qBox) (hqUnit : InBox ⟨1, 3, 1⟩ qBox) (hqChar : 146 * qBox.b < K1.p)
    (data : Data Γ s f Q l {P | PersistentBox12 Γ s P}) :
    ∃ a c d : ℕ,
      Γ.card ≤ a + c + d + tally data data.branches + preciseFee1CGen (shape f) qBox primaryBox12 l ∧
      a ≤ auxCapGen (shape f) qBox l ∧
      l * c ≤ continuedCapGen (shape f) qBox ∧
      d ≤ surfaceCapGen (shape f) qBox :=
  cover_counts_gen hm input hqBox hqUnit hqChar ⟨⟨by decide, by decide⟩, by decide⟩
    (fun S hS => by
      obtain ⟨R, hR, hAv⟩ := common_avoider_box12 Γ s S hS
      exact ⟨R, hR.1, hR.2, hAv⟩) data

/-! ### 7. Bank-12 Slope `(62, 28, 7)` Shared-Surface Price (`shared_price_2276`) -/

private def HighOrder (f : Row 4) (k : ℕ) (P : Ideal GeoJets) : Prop :=
  ∃ h : P.IsPrime, @VanishesTo _ _ P h (toGeneric f) (k + 1)

private theorem exists_small_slope12 {w Γ s} (hm : Messages2276 w Γ s)
    (surfaces : Finset (Ideal GeoJets)) (hp : ∀ P ∈ surfaces, PersistentBox12 Γ s P) :
    ∃ r : ℕ, 0 < r ∧ ∃ Q : FractionJet, Q ≠ 0 ∧
      (∀ k : Fin 3, Low6969GateShape.shp k Q ≤ r * coord slope12 k) ∧
      ∀ P ∈ surfaces, ∀ a : Fin 4 →₀ ℕ, multiOrder a < r →
        hassePartial a (toGeometric Q) ∈ P := by
  have hbank := bank_layers_box_12 hm surfaces hp
  have hloss := slope12_cutoff_loss_lt_layerNeed12 layerCount12
  have h : (∑ i ∈ Finset.range layerCount12,
      (Module.finrank GenericField ambient12 -
        Module.finrank GenericField (boxSpace12 (62 * (i + 1)) (28 * (i + 1)) (7 * (i + 1))))) <
      ∑ i ∈ Finset.range layerCount12,
        Module.finrank GenericField (contactSpace12 surfaces (i + 1)) :=
    hloss.trans_le hbank
  obtain ⟨i, _, Q, hQ, hmem, ht⟩ :=
    @Shared50ShapeRankBase.exists_nonzero_overlap GenericField ↥ambient12 ℕ
      inferInstance inferInstance inferInstance inferInstance (Finset.range layerCount12)
      (fun i => contactSpace12 surfaces (i + 1))
      (fun i => boxSpace12 (62 * (i + 1)) (28 * (i + 1)) (7 * (i + 1))) h
  refine ⟨i + 1, by omega, Q.val, fun hz => hQ (Subtype.ext hz), ?_, hmem⟩
  intro k
  have hshp := shp_le_of_mem_boxSpace12 (62 * (i + 1)) (28 * (i + 1)) (7 * (i + 1)) Q ht k
  fin_cases k
  · simpa [slope12, coord, Nat.mul_comm] using hshp
  · simpa [slope12, coord, Nat.mul_comm] using hshp
  · simpa [slope12, coord, Nat.mul_comm] using hshp

private theorem exists_polynomial_slope12 {w Γ s} (hm : Messages2276 w Γ s)
    (surfaces : Finset (Ideal GeoJets)) (hp : ∀ P ∈ surfaces, PersistentBox12 Γ s P) :
    ∃ r : ℕ, 0 < r ∧ ∃ Q : Row 4, Q ≠ 0 ∧
      (∀ k : Fin 3, coord (shape Q) k ≤ r * coord slope12 k) ∧
      ∀ P ∈ surfaces, ∀ a : Fin 4 →₀ ℕ, multiOrder a < r →
        hassePartial a (toGeneric Q) ∈ P := by
  obtain ⟨r, hr, U, hU, hs, ho⟩ := exists_small_slope12 hm surfaces hp
  obtain ⟨d, Q, _, hS, hQ⟩ := clear_denominators U
  refine ⟨r, hr, Q, ?_, ?_, ?_⟩
  · intro hz; apply hU
    rw [hz, MvPolynomial.support_zero] at hS
    exact MvPolynomial.support_eq_empty.mp hS.symm
  · intro k
    have hcoord : coord (shape Q) k = Low6969GateShape.shp k U := by
      rw [Low6969SharedChooseCut.weight_coord]
      unfold Low6969GateShape.shp MvPolynomial.weightedTotalDegree
      rw [hS]
      fin_cases k
      · rfl
      · rfl
      · rfl
    rw [hcoord]
    exact hs k
  · intro P hP a ha
    rw [← fraction_geometric, hQ, map_mul, toGeometric, MvPolynomial.map_C, hasse_C_mul]
    exact P.mul_mem_left _ (ho P hP a ha)

private theorem exists_cut_slope12 {w Γ s} (hm : Messages2276 w Γ s)
    (f : Row 4) (hf : Irreducible f) (hpos : 0 < f.totalDegree)
    (multiplicityCap : ℕ) (pivot : Fin 3)
    (hguard : multiplicityCap * coord slope12 pivot < coord (shape f) pivot)
    (surfaces : Finset (Ideal GeoJets))
    (hp : ∀ P ∈ surfaces, PersistentBox12 Γ s P)
    (hh : ∀ P ∈ surfaces, Low6969SharedChooseCut.SuitableSurface f multiplicityCap P) :
    ∃ r a : ℕ, 0 < r ∧ 0 < r - multiplicityCap * a ∧ ∃ G : Row 4, G ≠ 0 ∧ ¬ f ∣ G ∧
      (∀ i, a * coord (shape f) i + coord (shape G) i ≤ r * coord slope12 i) ∧
      ∀ P ∈ surfaces, ∃ h : (intersectionIdeal f G).IsMinimalPrime P,
        @VanishesTo _ _ P h.isPrime (toGeneric G) (r - multiplicityCap * a) ∧
        ((r - multiplicityCap * a : ℕ) : ℕ∞) ≤ cycleLength (intersectionIdeal f G) P h.isPrime := by
  obtain ⟨r, hr, Q, hQ, hs, ho⟩ := exists_polynomial_slope12 hm surfaces hp
  obtain ⟨a, G, hfac, hG, hind⟩ := Low6969SharedChooseCut.valuation_factorization hf.ne_zero hpos hQ
  have hbound (i : Fin 3) : a * coord (shape f) i + coord (shape G) i ≤ r * coord slope12 i := by
    rw [← Low6969SharedChooseCut.shape_product hf.ne_zero hG hfac i]
    exact hs i
  have hres : 0 < r - multiplicityCap * a :=
    Shared50ShapeRankBase.residual_order_pos hr hguard ((Nat.le_add_right _ _).trans (hbound pivot))
  refine ⟨r, a, hr, hres, G, hG, hind, hbound, ?_⟩
  intro P hP
  have hdata := hh P hP
  let _ := hdata.prime
  have hmap : toGeneric Q = (toGeneric f) ^ a * toGeneric G := by
    simp [hfac, toGeneric, map_mul, map_pow]
  have hGo : VanishesTo P (toGeneric G) (r - multiplicityCap * a) := by
    apply Shared50OrderDivision.vanishesTo_of_pow_mul_hasse P hdata.low
    rw [← hmap]; exact ho P hP
  have hmin := Low6969SharedChooseCut.minimal_pair hf hind hdata.height hdata.contains
    (Low6969SharedChooseCut.mem_of_order hres hGo)
  exact ⟨hmin, hGo, cycleLength_ge_order hdata.height hdata.contains hGo⟩

private theorem high_weight_2276 {Γ s f Q l} (data : Data Γ s f Q l {P | PersistentBox12 Γ s P})
    (input : CutInput2276 Γ s f Q primaryBox4 weightCutoff4 l) (k : ℕ) (b : Branch f Q l) (hb : b ∈ data.branches) :
    ((if HighOrder f k b.surface then (k + 1) * l else l : ℕ) : ℕ∞) ≤
      cycleLength (intersectionIdeal f Q) b.surface b.base.isPrime := by
  by_cases h : HighOrder f k b.surface
  · rw [ite_eq_left h]
    obtain ⟨_, hf⟩ := h
    have hbox12 : InBox (shape Q) primaryBox12 :=
      ⟨input.box.1.trans (by decide), input.box.2.1.trans (by decide), input.box.2.2.trans (by decide)⟩
    have hQ := local_order_box12 (data.allowed b hb) hbox12 input.order
    exact Shared50Multiplicity.cycleLength_ge_product_of_minimal b.base
      (K1_13_6_3_6.toGeneric_ne_zero input.small.1.ne_zero)
      (proper_generic f Q input.small.1 input.proper) hf hQ
  · rw [ite_eq_right h]
    exact b.high

private theorem sum_weights_2276 {Γ s f Q l S} (data : Data Γ s f Q l S) (k : ℕ) :
    let high := data.branches.filter (fun b => HighOrder f k b.surface)
    let low := data.branches.filter (fun b => ¬ HighOrder f k b.surface)
    orderCost data (fun P => if HighOrder f k P then (k + 1) * l else l) =
      l * (tally data low + (k + 1) * tally data high) := by
  let p (b : Branch f Q l) := HighOrder f k b.surface
  let w (b : Branch f Q l) := (if p b then (k + 1) * l else l) * (b.weight * (data.points b).card)
  change ∑ b ∈ data.branches, w b = _
  rw [← Finset.sum_filter_add_sum_filter_not data.branches p w, Nat.mul_add, ← Nat.mul_assoc]
  unfold tally
  rw [Finset.mul_sum, Finset.mul_sum]
  have hh : ∑ b ∈ data.branches.filter p, w b =
      ∑ b ∈ data.branches.filter p, (l * (k + 1)) * (b.weight * (data.points b).card) := by
    apply Finset.sum_congr rfl; intro b hb
    simp only [w, ite_eq_left (Finset.mem_filter.mp hb).2, Nat.mul_comm l (k + 1)]
  have hl : ∑ b ∈ data.branches.filter (fun b => ¬ p b), w b =
      ∑ b ∈ data.branches.filter (fun b => ¬ p b), l * (b.weight * (data.points b).card) := by
    apply Finset.sum_congr rfl; intro b hb
    simp only [w, ite_eq_right (Finset.mem_filter.mp hb).2]
  rw [hh, hl, Nat.add_comm]

private theorem physical_bound_shared_2276 {Γ s f Q l S} (data : Data Γ s f Q l S)
    (input : CutInput2276 Γ s f Q primaryBox4 weightCutoff4 l)
    (weight : Ideal GeoJets → ℕ)
    (hcut : ∀ b ∈ data.branches, (weight b.surface : ℕ∞) ≤
      cycleLength (intersectionIdeal f Q) b.surface b.base.isPrime)
    {aux curves surfaces M : ℕ}
    (ha : aux ≤ auxCapGen (shape f) primaryBox4 l)
    (hc : l * curves ≤ continuedCapGen (shape f) primaryBox4)
    (hd : surfaces ≤ surfaceCapGen (shape f) primaryBox4)
    (hm : l * M ≤ orderCost data weight) :
    aux + curves + surfaces + M ≤ physicalPriceGen (shape f) primaryBox4 l := by
  have hord : orderCost data weight ≤ ceilDiv (surfaceNumerator32Gen (shape f).chamber primaryBox4) 32 := by
    apply le_ceil (by decide : 0 < 32)
    have h := surface_budget_gen data input ⟨by decide, by decide, by decide⟩ weight hcut
    simpa only [Nat.mul_comm 32] using h
  have hbest : orderCost data weight ≤ bestSurfaceCapGen (shape f) primaryBox4 := by
    unfold bestSurfaceCapGen
    dsimp only
    split_ifs with htf
    · refine le_min hord ?_
      apply le_ceil (by decide : 0 < 1920)
      have h := bent_budget_gen data input ⟨by decide, by decide, by decide⟩ weight hcut htf
      simpa only [Nat.mul_comm 1920] using h
    · exact hord
  have hcm : curves + M ≤ ceilDiv (bestSurfaceCapGen (shape f) primaryBox4 + continuedCapGen (shape f) primaryBox4) l := by
    apply le_ceil input.positive
    have : (curves + M) * l = l * M + l * curves := by ring
    omega
  unfold physicalPriceGen
  omega

theorem shared_price_2276 {w Γ s} (hm : Messages2276 w Γ s) (f : Row 4) (hf : SmallFactor2276 f)
    (hOn : ∀ γ ∈ Γ, OnFactor f (extend (s γ)))
    (l : ℕ) (hl : 0 < l) (hCut : ProperCut4 f Γ s l)
    (u : Rate) (hu : RateFits12 (shape f) u) :
    Γ.card ≤ sharedPrice2276 (shape f) l u := by
  obtain ⟨Q, hproper, hbox, hweight, horder⟩ := hCut
  have input : CutInput2276 Γ s f Q primaryBox4 weightCutoff4 l :=
    ⟨hm.distinct, fun γ hγ => hm.degree_le_70 hγ, hf, hOn, hl, hproper, hbox, hweight, by decide, horder⟩
  let data : Data Γ s f Q l {P | PersistentBox12 Γ s P} := Low6969SharedTally.build _
  let low := data.branches.filter (fun b => ¬ HighOrder f u.split b.surface)
  let high := data.branches.filter (fun b => HighOrder f u.split b.surface)
  let L := tally data low
  let H := tally data high
  have hLow : L ≤ u.amount := by
    let P := low.image Branch.surface
    have memP (b : Branch f Q l) (hb : b ∈ low) : b.surface ∈ P := Finset.mem_image.mpr ⟨b, hb, rfl⟩
    have hp : ∀ p ∈ P, PersistentBox12 Γ s p := by
      intro p hp; obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hp
      exact data.allowed b (Finset.mem_filter.mp hb).1
    have hs : ∀ p ∈ P, Low6969SharedChooseCut.SuitableSurface f u.split p := by
      intro p hp; obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hp
      refine ⟨b.base.isPrime, ?_, b.base.le (Ideal.subset_span (by simp)), ?_⟩
      · exact pair_height (K1_13_6_3_6.toGeneric_ne_zero input.small.1.ne_zero)
          (proper_generic f Q input.small.1 input.proper) b.base
      · exact fun hh => (Finset.mem_filter.mp hb).2 ⟨b.base.isPrime, hh⟩
    have hfpos : 0 < f.totalDegree := lt_of_lt_of_le input.small.2.1
      (MvPolynomial.degreeOf_le_totalDegree _ _)
    obtain ⟨r, a, _, hn, G, _, hGprop, hGbox, hGcut⟩ :=
      exists_cut_slope12 hm f input.small.1 hfpos u.split u.pivot hu.2.2.1 P hp hs
    exact count_slope12_2276 data input low (Finset.filter_subset _ _) G hGprop u hu r a hn
      (shape_valid_2276 input.small) hGbox (fun b hb => hGcut _ (memP b hb))
  have hSum : tally data data.branches = L + H := by
    unfold L H low high tally
    rw [Nat.add_comm]
    exact (Finset.sum_filter_add_sum_filter_not data.branches
      (fun b => HighOrder f u.split b.surface) _).symm
  obtain ⟨a, c, d, hCard, hAux, hCurve, hSurface⟩ :=
    cover_counts_12_2276 hm input ⟨⟨by decide, by decide⟩, by decide⟩
      ⟨by decide, by decide, by decide⟩ (by decide) data
  rw [hSum] at hCard
  let weight (P : Ideal GeoJets) := if HighOrder f u.split P then (u.split + 1) * l else l
  have hW : l * (L + (u.split + 1) * H) ≤ orderCost data weight := (sum_weights_2276 data u.split).ge
  have hold := physical_bound_shared_2276 data input weight (high_weight_2276 data input u.split)
    hAux hCurve hSurface hW
  have hbase := additive_le_gen hl hAux hCurve hSurface
  have hfinal : a + c + d + (L + H) + preciseFee1CGen (shape f) primaryBox4 primaryBox12 l ≤
      sharedPrice2276 (shape f) l u := by
    unfold sharedPrice2276
    apply Nat.add_le_add_right
    apply le_ceil (by omega : 0 < u.split + 1)
    calc (a + c + d + (L + H)) * (u.split + 1)
        = (a + c + d + (L + (u.split + 1) * H)) + u.split * (a + c + d) + u.split * L := by ring
      _ ≤ physicalPriceGen (shape f) primaryBox4 l + u.split * additiveBaseGen (shape f) primaryBox4 l +
          u.split * u.amount :=
          Nat.add_le_add (Nat.add_le_add hold (Nat.mul_le_mul_left _ hbase))
            (Nat.mul_le_mul_left _ hLow)
      _ ≤ _ := Nat.le_add_right _ _
  exact hCard.trans hfinal

end SharedAndGateCover2276

end
end Koala6974.Left2276Prices
