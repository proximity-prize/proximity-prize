import ProximityPrize.SubmissionLower.Left2276OrderTable
import ProximityPrize.SubmissionLower.Left2276Prices
import ProximityPrize.SubmissionLower.Z6970CompanionBook

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000

/-!
# LeftBank 2256-2276 Fast Pricing Evaluators, `nonGatePrice2276_mono_b`, and Linear Companion Book

Provides:
1. Pure-`Nat` kernel-fast evaluators (`nonGatePrice2276F`, `physicalPriceGenF`, `additiveBaseGenF`,
   `preciseFee1CGenF`, `sharedPrice2276F`, `rateFits12F`) proved equal to `Left2276Prices`.
2. Exact monotonicity theorem `nonGatePrice2276_mono_b` for any `b`-interval not straddling the
   tilted-surface threshold `b = j -> j + 1`.
3. All `27` linear companion rules (`compRules2276`) certified over all `13,850` companion points
   via `829` kernel-checked 1D `b`-tiles plus `Left2276Orders.order12_28_3_1` at `(0, 28, 3, 1)`.
-/

namespace Koala6974.Left2276Companion

open K1_13 (Shape InBox ceilDiv mixed32 chart)
open K1_13_8 (Valid zeroShape)
open K1_13_8_2 (Chamber mixed_mono)
open Low6969Prices (physicalDegree taylorLength tiltedFits tiltedSurface)
open Low6969RetainedCut (chamberHull hull_valid)
open Low6969Monotone (box_refl normalize_mono normalize_chamber plus_mono plus_chamber
  scale_mono scale_chamber chart_mono chart_chamber ceil_mono)
open Low6969SharedPrice (Rate coord)
open Height2307PointFastPrice (mixF mixF_eq tiltF tiltF_eq)
open Height2307PointWidthAffine (tilted_width_mono)
open Koala6974.Left2276Base (err2276 gap2276 primaryBox4 primaryBox12 LayerBudget4 LayerBudget12)
open Koala6974.Left2276Shared.TallyOld2276 (surfaceNumerator32Gen)
open Koala6974.Left2276Shared.Slope12 (slope12 deficit12 RateFits12)
open Koala6974.Left2276Prices (residualBoxGen membershipDegreeGen continuedCapGen surfaceCapGen
  auxCurves32Gen auxPoints32Gen auxLowMultPoints32Gen auxCapGen additiveBaseGen preciseFee1CGen
  bestSurfaceCapGen physicalPriceGen bestContractedSurfaceCapGen nonGatePrice2276 sharedPrice2276)
open Koala6974.Left2276Orders (order12_28_3_1)
open Koala6974.Left2276Bands (Band2276 start2276 Admits2276)
open Koala6974.Left2276OrderTable (order4Check order4Check_sound)
open P3_6_8 (shapeSum)
open scoped BigOperators

/-! ### 1. Pure-`Nat` Fast Pricing Evaluators (`DIFF = 0` to `Left2276Prices`) -/

def ceilDivF (a b : ℕ) : ℕ := Nat.div (Nat.sub (Nat.add a b) 1) b

theorem ceilDivF_eq (a b : ℕ) : ceilDivF a b = ceilDiv a b := rfl

def tiltedFitsB (x : Shape) : Bool :=
  Nat.ble (Nat.add (Nat.mul 3 x.t) 3) x.j && Nat.ble (Nat.add x.j 1) x.b

theorem tiltedFitsB_iff (x : Shape) : tiltedFitsB x = true ↔ tiltedFits x := by
  unfold tiltedFitsB tiltedFits
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.add_eq, Nat.mul_eq]

def surfaceNumerator32GenF (p q : Shape) : ℕ :=
  let a := K1_13.liftedChart (taylorLength + 1) p
  let b := K1_13.liftedChart (taylorLength + 2) p
  let g := K1_13_6_2.graphBox p
  min (mixF p q (chart (taylorLength + 1) p) (chart (taylorLength + 2) p))
    (mixF p q a b + (taylorLength + 1) * mixF p q g b + (taylorLength + 2) * mixF p q g a)

theorem surfaceNumerator32GenF_eq (p q : Shape) :
    surfaceNumerator32GenF p q = surfaceNumerator32Gen p q := by
  unfold surfaceNumerator32GenF surfaceNumerator32Gen Koala6974.Left2276Geo.Cut23.budget5Gen
  simp only [mixF_eq]

def auxCurves32GenF (x q : Shape) (l : ℕ) : ℕ :=
  let p := x.chamber
  let h := chart taylorLength p
  if 1 < l then
    ceilDivF (mixF p q q h) (l - 1) + 2 * mixF p q p h + 2 * x.t * mixF p p p h
  else
    mixF p q (q.plus (p.scale 4)) h + 2 * x.t * mixF p p p h

theorem auxCurves32GenF_eq (x q : Shape) (l : ℕ) :
    auxCurves32GenF x q l = auxCurves32Gen x q l := by
  unfold auxCurves32GenF auxCurves32Gen
  simp only [mixF_eq, ceilDivF_eq]

def auxPoints32GenF (x q : Shape) (l : ℕ) : ℕ :=
  let p := x.chamber
  if 1 < l then
    ceilDivF (mixF p q q p) (l - 1) + 2 * mixF p q p p + 2 * x.t * mixF p p p p
  else
    mixF p q (q.plus (p.scale 4)) p + 2 * x.t * mixF p p p p

theorem auxPoints32GenF_eq (x q : Shape) (l : ℕ) :
    auxPoints32GenF x q l = auxPoints32Gen x q l := by
  unfold auxPoints32GenF auxPoints32Gen
  simp only [mixF_eq, ceilDivF_eq]

def auxCapGenF (x q : Shape) (l : ℕ) : ℕ :=
  if 1 < l then
    ceilDivF (err2276 * auxCurves32GenF x q l +
      gap2276 * (2 * auxPoints32GenF x q l + mixF x.chamber q q q)) (32 * gap2276)
  else
    ceilDivF (err2276 * auxCurves32GenF x q l + 2 * gap2276 * auxPoints32GenF x q l) (32 * gap2276)

theorem auxCapGenF_eq (x q : Shape) (l : ℕ) :
    auxCapGenF x q l = auxCapGen x q l := by
  unfold auxCapGenF auxCapGen auxLowMultPoints32Gen
  simp only [auxCurves32GenF_eq, auxPoints32GenF_eq, mixF_eq, ceilDivF_eq]

def additiveBaseGenF (x q : Shape) (l : ℕ) : ℕ :=
  ceilDivF (continuedCapGen x q) l + surfaceCapGen x q + auxCapGenF x q l

theorem additiveBaseGenF_eq (x q : Shape) (l : ℕ) :
    additiveBaseGenF x q l = additiveBaseGen x q l := by
  unfold additiveBaseGenF additiveBaseGen
  rw [auxCapGenF_eq, ceilDivF_eq]

def preciseFee1CGenF (x q qR : Shape) (l : ℕ) : ℕ :=
  let p := x.chamber
  let h := chart taylorLength p
  ceilDivF (err2276 * mixF p q qR h + 2 * gap2276 * mixF p q qR p) (32 * gap2276 * l)

theorem preciseFee1CGenF_eq (x q qR : Shape) (l : ℕ) :
    preciseFee1CGenF x q qR l = preciseFee1CGen x q qR l := by
  unfold preciseFee1CGenF preciseFee1CGen
  simp only [mixF_eq, ceilDivF_eq]

def bestSurfaceCapGenF (x q : Shape) : ℕ :=
  let s0 := ceilDivF (surfaceNumerator32GenF x.chamber q) 32
  if tiltedFitsB x then min s0 (ceilDivF (tiltF x.chamber q) 1920) else s0

theorem bestSurfaceCapGenF_eq (x q : Shape) :
    bestSurfaceCapGenF x q = bestSurfaceCapGen x q := by
  unfold bestSurfaceCapGenF bestSurfaceCapGen
  simp only [surfaceNumerator32GenF_eq, tiltF_eq, ceilDivF_eq]
  by_cases h : tiltedFits x
  · rw [ite_eq_left h, ite_eq_left ((tiltedFitsB_iff x).mpr h)]
  · have hb : tiltedFitsB x = false := by
      cases e : tiltedFitsB x
      · rfl
      · exact absurd ((tiltedFitsB_iff x).mp e) h
    rw [ite_eq_right h, hb]; simp

def physicalPriceGenF (x q : Shape) (l : ℕ) : ℕ :=
  ceilDivF (bestSurfaceCapGenF x q + continuedCapGen x q) l +
    surfaceCapGen x q + auxCapGenF x q l

theorem physicalPriceGenF_eq (x q : Shape) (l : ℕ) :
    physicalPriceGenF x q l = physicalPriceGen x q l := by
  unfold physicalPriceGenF physicalPriceGen
  rw [bestSurfaceCapGenF_eq, auxCapGenF_eq, ceilDivF_eq]

def bestContractedSurfaceCapGenF (x h q : Shape) (l : ℕ) : ℕ :=
  let qh := chamberHull (residualBoxGen q h l)
  let s0 := ceilDivF (surfaceNumerator32GenF x.chamber q) 32
  let s1 := if 0 < qh.t then min s0 (ceilDivF (surfaceNumerator32GenF x.chamber qh) 32) else s0
  if tiltedFitsB x then
    let s2 := min s1 (ceilDivF (tiltF x.chamber q) 1920)
    if 0 < qh.t then min s2 (ceilDivF (tiltF x.chamber qh) 1920) else s2
  else s1

theorem bestContractedSurfaceCapGenF_eq (x h q : Shape) (l : ℕ) :
    bestContractedSurfaceCapGenF x h q l = bestContractedSurfaceCapGen x h q l := by
  unfold bestContractedSurfaceCapGenF bestContractedSurfaceCapGen
  simp only [surfaceNumerator32GenF_eq, tiltF_eq, ceilDivF_eq]
  by_cases ht : tiltedFits x
  · rw [ite_eq_left ht, ite_eq_left ((tiltedFitsB_iff x).mpr ht)]
  · have hb : tiltedFitsB x = false := by
      cases e : tiltedFitsB x
      · rfl
      · exact absurd ((tiltedFitsB_iff x).mp e) ht
    rw [ite_eq_right ht, hb]; simp

def nonGatePrice2276F (x h q : Shape) (l : ℕ) : ℕ :=
  ceilDivF (bestContractedSurfaceCapGenF x h q l + continuedCapGen x q) l +
    surfaceCapGen x q + auxCapGenF x q l

theorem nonGatePrice2276F_eq (x h q : Shape) (l : ℕ) :
    nonGatePrice2276F x h q l = nonGatePrice2276 x h q l := by
  unfold nonGatePrice2276F nonGatePrice2276
  rw [bestContractedSurfaceCapGenF_eq, auxCapGenF_eq, ceilDivF_eq]

def sharedPrice2276F (x : Shape) (l : ℕ) (u : Rate) : ℕ :=
  ceilDivF (physicalPriceGenF x primaryBox4 l + u.split * additiveBaseGenF x primaryBox4 l +
    u.split * u.amount + 1) (u.split + 1) + preciseFee1CGenF x primaryBox4 primaryBox12 l

theorem sharedPrice2276F_eq (x : Shape) (l : ℕ) (u : Rate) :
    sharedPrice2276F x l u = sharedPrice2276 x l u := by
  unfold sharedPrice2276F sharedPrice2276
  rw [physicalPriceGenF_eq, additiveBaseGenF_eq, preciseFee1CGenF_eq, ceilDivF_eq]

/-! ### 2. Exact Monotonicity of `nonGatePrice2276` in `b` (Away From Tilted Step) -/

private theorem min_fits3 (a i : ℕ) : 3 * min a (i / 3) ≤ i := by
  have := min_le_right a (i / 3); omega

private theorem lifted_chamber2 (M : ℕ) (x : Shape) :
    Chamber (K1_13.liftedChart M x) :=
  ⟨le_max_right _ _, min_fits3 _ _⟩

private theorem lifted_mono2 (M : ℕ) {x y : Shape} (h : InBox x y) :
    InBox (K1_13.liftedChart M x) (K1_13.liftedChart M y) := by
  obtain ⟨hb, hj, ht⟩ := h
  refine ⟨?_, ?_, ?_⟩ <;> dsimp [K1_13.liftedChart] <;> gcongr

private theorem graphBox_chamber (x : Shape) : Chamber (K1_13_6_2.graphBox x) :=
  ⟨le_max_right _ _, min_fits3 _ _⟩

private theorem graphBox_mono {x y : Shape} (h : InBox x y) :
    InBox (K1_13_6_2.graphBox x) (K1_13_6_2.graphBox y) := by
  obtain ⟨hb, hj, ht⟩ := h
  refine ⟨?_, ?_, ?_⟩ <;> dsimp [K1_13_6_2.graphBox] <;> gcongr

theorem surfaceNumerator32Gen_mono {p p' q : Shape} (hp : InBox p p')
    (hp' : Chamber p') (hq : Chamber q) :
    surfaceNumerator32Gen p q ≤ surfaceNumerator32Gen p' q := by
  unfold surfaceNumerator32Gen Koala6974.Left2276Geo.Cut23.budget5Gen
  have h1 : mixed32 p q (chart (taylorLength + 1) p) (chart (taylorLength + 2) p) ≤
      mixed32 p' q (chart (taylorLength + 1) p') (chart (taylorLength + 2) p') :=
    mixed_mono hp (box_refl q) (chart_mono (taylorLength + 1) hp) (chart_mono (taylorLength + 2) hp) hp' hq
      (chart_chamber (taylorLength + 1) p') hq (chart_chamber (taylorLength + 1) p) (chart_chamber (taylorLength + 2) p)
  have h2 : mixed32 p q (K1_13.liftedChart (taylorLength + 1) p)
        (K1_13.liftedChart (taylorLength + 2) p) ≤
      mixed32 p' q (K1_13.liftedChart (taylorLength + 1) p')
        (K1_13.liftedChart (taylorLength + 2) p') :=
    mixed_mono hp (box_refl q) (lifted_mono2 _ hp) (lifted_mono2 _ hp) hp' hq
      (lifted_chamber2 _ _) hq (lifted_chamber2 _ _) (lifted_chamber2 _ _)
  have h3 (M : ℕ) : mixed32 p q (K1_13_6_2.graphBox p) (K1_13.liftedChart M p) ≤
      mixed32 p' q (K1_13_6_2.graphBox p') (K1_13.liftedChart M p') :=
    mixed_mono hp (box_refl q) (graphBox_mono hp) (lifted_mono2 _ hp) hp' hq
      (graphBox_chamber _) hq (graphBox_chamber _) (lifted_chamber2 _ _)
  exact min_le_min h1 (Nat.add_le_add (Nat.add_le_add h2 (Nat.mul_le_mul_left _ (h3 _)))
    (Nat.mul_le_mul_left _ (h3 _)))

theorem nonGatePrice2276_mono_b {b1 b2 j t : ℕ} (h : Shape) (l : ℕ)
    (hb : b1 ≤ b2) (ht : 1 ≤ t) (hj : 3 * t ≤ j)
    (hstep : b2 ≤ j ∨ j + 1 ≤ b1 ∨ j < 3 * t + 3) :
    nonGatePrice2276 ⟨b1, j, t⟩ h primaryBox4 l ≤ nonGatePrice2276 ⟨b2, j, t⟩ h primaryBox4 l := by
  let x : Shape := ⟨b1, j, t⟩
  let y : Shape := ⟨b2, j, t⟩
  have hxy : InBox x y := ⟨hb, le_rfl, le_rfl⟩
  let p := x.chamber
  let p' := y.chamber
  let q := primaryBox4
  have hp : InBox p p' := normalize_mono hxy
  have hpc : Chamber p := normalize_chamber x hj
  have hp'c : Chamber p' := normalize_chamber y hj
  have hqc : Chamber q := ⟨by decide, by decide⟩
  have hqh_c : Chamber (chamberHull (residualBoxGen q h l)) := by
    have hv := hull_valid (residualBoxGen q h l)
    exact ⟨hv.1, hv.2.1⟩
  have hsurf : bestContractedSurfaceCapGen x h q l ≤ bestContractedSurfaceCapGen y h q l := by
    unfold bestContractedSurfaceCapGen
    set qh := chamberHull (residualBoxGen q h l)
    have hs0 : ceilDiv (surfaceNumerator32Gen p q) 32 ≤ ceilDiv (surfaceNumerator32Gen p' q) 32 :=
      ceil_mono (surfaceNumerator32Gen_mono hp hp'c hqc) 32
    have hs0h : ceilDiv (surfaceNumerator32Gen p qh) 32 ≤ ceilDiv (surfaceNumerator32Gen p' qh) 32 :=
      ceil_mono (surfaceNumerator32Gen_mono hp hp'c hqh_c) 32
    have hs1 : (if 0 < qh.t then min (ceilDiv (surfaceNumerator32Gen p q) 32)
          (ceilDiv (surfaceNumerator32Gen p qh) 32) else ceilDiv (surfaceNumerator32Gen p q) 32) ≤
        (if 0 < qh.t then min (ceilDiv (surfaceNumerator32Gen p' q) 32)
          (ceilDiv (surfaceNumerator32Gen p' qh) 32) else ceilDiv (surfaceNumerator32Gen p' q) 32) := by
      split_ifs
      · exact min_le_min hs0 hs0h
      · exact hs0
    have hiff : tiltedFits x ↔ tiltedFits y := by
      unfold tiltedFits; dsimp [x, y]; omega
    by_cases htx : tiltedFits x
    · have hty : tiltedFits y := hiff.mp htx
      rw [ite_eq_left htx, ite_eq_left hty]
      have htq : ceilDiv (tiltedSurface p q) 1920 ≤ ceilDiv (tiltedSurface p' q) 1920 :=
        ceil_mono (tilted_width_mono q htx.2 hb ht htx.1) 1920
      have htqh : ceilDiv (tiltedSurface p qh) 1920 ≤ ceilDiv (tiltedSurface p' qh) 1920 :=
        ceil_mono (tilted_width_mono qh htx.2 hb ht htx.1) 1920
      split_ifs
      · exact min_le_min (min_le_min (min_le_min hs0 hs0h) htq) htqh
      · exact min_le_min hs0 htq
    · have hty : ¬ tiltedFits y := fun h' => htx (hiff.mpr h')
      rw [ite_eq_right htx, ite_eq_right hty]
      exact hs1
  have hcont : continuedCapGen x q ≤ continuedCapGen y q := by
    unfold continuedCapGen membershipDegreeGen
    have hch := (chart_mono (taylorLength + 1) hp).1
    apply ceil_mono
    dsimp [x, y]
    gcongr
  have hraw : surfaceCapGen x q ≤ surfaceCapGen y q := by
    unfold surfaceCapGen; dsimp [x, y]; gcongr
  have haux : auxCapGen x q l ≤ auxCapGen y q l := by
    have hcv : auxCurves32Gen x q l ≤ auxCurves32Gen y q l := by
      unfold auxCurves32Gen
      split_ifs
      · have h1 := mixed_mono hp (box_refl q) (box_refl q) (chart_mono taylorLength hp) hp'c hqc hqc hqc hqc (chart_chamber taylorLength p)
        have h2 := mixed_mono hp (box_refl q) hp (chart_mono taylorLength hp) hp'c hqc hp'c hqc hpc (chart_chamber taylorLength p)
        have h3 := mixed_mono hp hp hp (chart_mono taylorLength hp) hp'c hp'c hp'c hpc hpc (chart_chamber taylorLength p)
        exact Nat.add_le_add (Nat.add_le_add (ceil_mono h1 _) (Nat.mul_le_mul_left 2 h2))
          (Nat.mul_le_mul_left (2 * t) h3)
      · have ha : InBox (q.plus (p.scale 4)) (q.plus (p'.scale 4)) := plus_mono (box_refl q) (scale_mono hp 4)
        have hac := plus_chamber hqc (scale_chamber hpc 4)
        have ha'c := plus_chamber hqc (scale_chamber hp'c 4)
        have h1 := mixed_mono hp (box_refl q) ha (chart_mono taylorLength hp) hp'c hqc ha'c hqc hac (chart_chamber taylorLength p)
        have h2 := mixed_mono hp hp hp (chart_mono taylorLength hp) hp'c hp'c hp'c hpc hpc (chart_chamber taylorLength p)
        exact Nat.add_le_add h1 (Nat.mul_le_mul_left (2 * t) h2)
    have hpt : auxPoints32Gen x q l ≤ auxPoints32Gen y q l := by
      unfold auxPoints32Gen
      split_ifs
      · have h1 := mixed_mono hp (box_refl q) (box_refl q) hp hp'c hqc hqc hqc hqc hpc
        have h2 := mixed_mono hp (box_refl q) hp hp hp'c hqc hp'c hqc hpc hpc
        have h3 := mixed_mono hp hp hp hp hp'c hp'c hp'c hpc hpc hpc
        exact Nat.add_le_add (Nat.add_le_add (ceil_mono h1 _) (Nat.mul_le_mul_left 2 h2))
          (Nat.mul_le_mul_left (2 * t) h3)
      · have ha : InBox (q.plus (p.scale 4)) (q.plus (p'.scale 4)) := plus_mono (box_refl q) (scale_mono hp 4)
        have hac := plus_chamber hqc (scale_chamber hpc 4)
        have ha'c := plus_chamber hqc (scale_chamber hp'c 4)
        have h1 := mixed_mono hp (box_refl q) ha hp hp'c hqc ha'c hqc hac hpc
        have h2 := mixed_mono hp hp hp hp hp'c hp'c hp'c hpc hpc hpc
        exact Nat.add_le_add h1 (Nat.mul_le_mul_left (2 * t) h2)
    have hlm : auxLowMultPoints32Gen x q ≤ auxLowMultPoints32Gen y q :=
      mixed_mono hp (box_refl q) (box_refl q) (box_refl q) hp'c hqc hqc hqc hqc hqc
    unfold auxCapGen
    split_ifs
    · exact ceil_mono (Nat.add_le_add (Nat.mul_le_mul_left _ hcv)
        (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left 2 hpt) hlm))) _
    · exact ceil_mono (Nat.add_le_add (Nat.mul_le_mul_left _ hcv)
        (Nat.mul_le_mul_left _ hpt)) _
  unfold nonGatePrice2276
  exact Nat.add_le_add (Nat.add_le_add (ceil_mono (Nat.add_le_add hsurf hcont) l) hraw) haux

/-! ### 3. Normalized Residual Box and 27 Linear Companion Rules -/

def normBox2276 (r : Shape) : Shape :=
  let n := min r.b (min (r.j / 3) r.t)
  ⟨r.b, min r.j (2 * r.b + n), n⟩

theorem valid_sum_inBox_normBox {n : ℕ} (a : Fin n → Shape) (s : Finset (Fin n)) (r : Shape)
    (hv : ∀ v ∈ s, Valid (a v)) (hstrong : ∀ v ∈ s, (a v).j ≤ 2 * (a v).b + (a v).t)
    (hfit : InBox (shapeSum a s) r) :
    InBox (shapeSum a s) (normBox2276 r) := by
  have htb : (shapeSum a s).t ≤ (shapeSum a s).b := by
    change (∑ v ∈ s, (a v).t) ≤ ∑ v ∈ s, (a v).b
    exact Finset.sum_le_sum fun v hvs => by
      have h1 := (hv v hvs).2.1; have h2 := (hv v hvs).2.2; omega
  have h3t : 3 * (shapeSum a s).t ≤ (shapeSum a s).j := by
    change 3 * (∑ v ∈ s, (a v).t) ≤ ∑ v ∈ s, (a v).j
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun v hvs => (hv v hvs).2.1
  have h2b : (shapeSum a s).j ≤ 2 * (shapeSum a s).b + (shapeSum a s).t := by
    change (∑ v ∈ s, (a v).j) ≤ 2 * (∑ v ∈ s, (a v).b) + ∑ v ∈ s, (a v).t
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun v hvs => hstrong v hvs
  have hn : (shapeSum a s).t ≤ min r.b (min (r.j / 3) r.t) := by
    refine le_min (htb.trans hfit.1) (le_min ?_ hfit.2.2)
    have : 3 * (shapeSum a s).t ≤ r.j := h3t.trans hfit.2.1
    omega
  refine ⟨hfit.1, le_min hfit.2.1 ?_, hn⟩
  have := hfit.1
  omega

structure CompRule2276 where
  band : ℕ
  cb : ℕ
  cj : ℕ
  ct : ℕ
  byDegree : Bool
  rate : ℕ

def compRules2276 : List CompRule2276 := [
  ⟨0, 8, 18, 6, true, 6572358996281911⟩,
  ⟨0, 9, 22, 4, true, 6572358996281911⟩,
  ⟨0, 51, 12, 4, false, 16028513550664378⟩,
  ⟨0, 19, 22, 3, false, 16028513550664378⟩,
  ⟨0, 52, 12, 3, false, 16028513550664378⟩,
  ⟨0, 56, 11, 3, false, 16028513550664378⟩,
  ⟨0, 127, 10, 3, false, 16028513550664378⟩,
  ⟨0, 42, 19, 2, false, 16028513550664378⟩,
  ⟨0, 48, 18, 2, false, 16028513550664378⟩,
  ⟨0, 54, 17, 2, false, 16028513550664378⟩,
  ⟨0, 16, 6, 2, false, 9613669045694056⟩,
  ⟨0, 58, 16, 1, false, 16028513550664378⟩,
  ⟨0, 62, 15, 1, false, 16028513550664378⟩,
  ⟨0, 66, 14, 1, false, 16028513550664378⟩,
  ⟨0, 128, 10, 1, false, 16028513550664378⟩,
  ⟨0, 29, 3, 1, false, 1720549877700892⟩,
  ⟨1, 5, 11, 1, false, 2862678263309089⟩,
  ⟨2, 7, 16, 2, false, 4086941547049338⟩,
  ⟨2, 11, 15, 1, false, 4086941547049338⟩,
  ⟨2, 13, 14, 1, false, 4086941547049338⟩,
  ⟨3, 2, 6, 2, true, 1430966265975778⟩,
  ⟨3, 9, 15, 1, false, 3474285475511450⟩,
  ⟨3, 12, 14, 1, false, 3474285475511450⟩,
  ⟨4, 8, 14, 1, false, 2861637517375399⟩,
  ⟨5, 4, 9, 1, false, 2861273301819145⟩,
  ⟨6, 3, 7, 1, false, 2860909086262891⟩,
  ⟨17, 1, 3, 1, true, 145183256605994⟩
]

def compRuleDebt (u : CompRule2276) (nr : Shape) : ℕ :=
  u.rate * (if u.byDegree then nr.b else nr.t)

def compDebt2276 (k : Band2276) (r : Shape) : Option ℕ :=
  let nr := normBox2276 r
  if nr.t = 0 then some 0
  else
    compRules2276.foldl (fun acc u =>
      if u.band = k.val ∧ nr.b ≤ u.cb ∧ nr.j ≤ u.cj ∧ nr.t ≤ u.ct then
        let d := compRuleDebt u nr
        match acc with
        | none => some d
        | some old => some (min old d)
      else acc) none

private structure CompTile where
  j : ℕ
  t : ℕ
  lo : ℕ
  hi : ℕ
  m : ℕ

private def compTiles_0 : List CompTile := [
  ⟨3, 1, 1, 8, 1⟩, ⟨4, 1, 2, 8, 1⟩, ⟨5, 1, 2, 8, 1⟩, ⟨6, 1, 3, 6, 1⟩, ⟨6, 1, 7, 8, 1⟩,
  ⟨7, 1, 3, 7, 1⟩, ⟨7, 1, 8, 8, 1⟩, ⟨8, 1, 4, 8, 1⟩, ⟨9, 1, 4, 8, 2⟩, ⟨10, 1, 5, 8, 7⟩,
  ⟨11, 1, 5, 8, 11⟩, ⟨12, 1, 6, 8, 14⟩, ⟨13, 1, 6, 8, 17⟩, ⟨14, 1, 7, 8, 19⟩, ⟨15, 1, 7, 8, 21⟩,
  ⟨16, 1, 8, 8, 23⟩, ⟨17, 1, 8, 8, 25⟩, ⟨6, 2, 2, 8, 1⟩, ⟨7, 2, 3, 8, 1⟩, ⟨8, 2, 3, 3, 1⟩,
  ⟨8, 2, 4, 8, 1⟩, ⟨9, 2, 4, 8, 2⟩, ⟨10, 2, 4, 8, 7⟩, ⟨11, 2, 5, 8, 11⟩, ⟨12, 2, 5, 8, 14⟩,
  ⟨13, 2, 6, 8, 17⟩, ⟨14, 2, 6, 8, 19⟩, ⟨15, 2, 7, 8, 21⟩, ⟨16, 2, 7, 8, 23⟩, ⟨17, 2, 8, 8, 25⟩,
  ⟨18, 2, 8, 8, 26⟩, ⟨9, 3, 3, 8, 2⟩, ⟨10, 3, 4, 8, 7⟩, ⟨11, 3, 4, 8, 11⟩, ⟨12, 3, 5, 8, 14⟩,
  ⟨13, 3, 5, 8, 17⟩, ⟨14, 3, 6, 8, 19⟩, ⟨15, 3, 6, 8, 21⟩, ⟨16, 3, 7, 8, 23⟩, ⟨17, 3, 7, 8, 25⟩,
  ⟨18, 3, 8, 8, 26⟩, ⟨12, 4, 4, 8, 14⟩, ⟨13, 4, 5, 8, 17⟩, ⟨14, 4, 5, 8, 19⟩, ⟨15, 4, 6, 8, 21⟩,
  ⟨16, 4, 6, 8, 23⟩, ⟨17, 4, 7, 8, 25⟩, ⟨18, 4, 7, 8, 26⟩, ⟨15, 5, 5, 8, 21⟩, ⟨16, 5, 6, 8, 23⟩,
  ⟨17, 5, 6, 8, 25⟩, ⟨18, 5, 7, 8, 26⟩, ⟨18, 6, 6, 8, 26⟩
]

private def compTiles_1 : List CompTile := [
  ⟨3, 1, 1, 9, 1⟩, ⟨4, 1, 2, 9, 1⟩, ⟨5, 1, 2, 9, 1⟩, ⟨6, 1, 3, 6, 1⟩, ⟨6, 1, 7, 9, 1⟩,
  ⟨7, 1, 3, 7, 1⟩, ⟨7, 1, 8, 9, 1⟩, ⟨8, 1, 4, 8, 1⟩, ⟨8, 1, 9, 9, 1⟩, ⟨9, 1, 4, 9, 2⟩,
  ⟨10, 1, 5, 9, 7⟩, ⟨11, 1, 5, 9, 11⟩, ⟨12, 1, 6, 9, 14⟩, ⟨13, 1, 6, 9, 17⟩, ⟨14, 1, 7, 9, 19⟩,
  ⟨15, 1, 7, 9, 21⟩, ⟨16, 1, 8, 9, 23⟩, ⟨17, 1, 8, 9, 25⟩, ⟨18, 1, 9, 9, 26⟩, ⟨19, 1, 9, 9, 27⟩,
  ⟨6, 2, 2, 9, 1⟩, ⟨7, 2, 3, 9, 1⟩, ⟨8, 2, 3, 3, 1⟩, ⟨8, 2, 4, 9, 1⟩, ⟨9, 2, 4, 9, 2⟩,
  ⟨10, 2, 4, 9, 7⟩, ⟨11, 2, 5, 9, 11⟩, ⟨12, 2, 5, 9, 14⟩, ⟨13, 2, 6, 9, 17⟩, ⟨14, 2, 6, 9, 19⟩,
  ⟨15, 2, 7, 9, 21⟩, ⟨16, 2, 7, 9, 23⟩, ⟨17, 2, 8, 9, 25⟩, ⟨18, 2, 8, 9, 26⟩, ⟨19, 2, 9, 9, 27⟩,
  ⟨20, 2, 9, 9, 28⟩, ⟨9, 3, 3, 9, 2⟩, ⟨10, 3, 4, 9, 7⟩, ⟨11, 3, 4, 9, 11⟩, ⟨12, 3, 5, 9, 14⟩,
  ⟨13, 3, 5, 9, 17⟩, ⟨14, 3, 6, 9, 19⟩, ⟨15, 3, 6, 9, 21⟩, ⟨16, 3, 7, 9, 23⟩, ⟨17, 3, 7, 9, 25⟩,
  ⟨18, 3, 8, 9, 26⟩, ⟨19, 3, 8, 9, 27⟩, ⟨20, 3, 9, 9, 28⟩, ⟨21, 3, 9, 9, 29⟩, ⟨12, 4, 4, 9, 14⟩,
  ⟨13, 4, 5, 9, 17⟩, ⟨14, 4, 5, 9, 19⟩, ⟨15, 4, 6, 9, 21⟩, ⟨16, 4, 6, 9, 23⟩, ⟨17, 4, 7, 9, 25⟩,
  ⟨18, 4, 7, 9, 26⟩, ⟨19, 4, 8, 9, 27⟩, ⟨20, 4, 8, 9, 28⟩, ⟨21, 4, 9, 9, 29⟩, ⟨22, 4, 9, 9, 30⟩
]

private def compTiles_2 : List CompTile := [
  ⟨3, 1, 1, 27, 1⟩, ⟨3, 1, 29, 51, 2⟩, ⟨4, 1, 2, 51, 1⟩, ⟨5, 1, 2, 26, 1⟩, ⟨5, 1, 27, 51, 5⟩,
  ⟨6, 1, 3, 6, 1⟩, ⟨6, 1, 7, 30, 1⟩, ⟨6, 1, 31, 51, 5⟩, ⟨7, 1, 3, 7, 1⟩, ⟨7, 1, 8, 20, 1⟩,
  ⟨7, 1, 21, 40, 2⟩, ⟨7, 1, 41, 51, 7⟩, ⟨8, 1, 4, 8, 1⟩, ⟨8, 1, 9, 14, 1⟩, ⟨8, 1, 15, 28, 2⟩,
  ⟨8, 1, 29, 51, 10⟩, ⟨9, 1, 4, 9, 2⟩, ⟨9, 1, 10, 51, 6⟩, ⟨10, 1, 5, 10, 7⟩, ⟨10, 1, 11, 51, 10⟩,
  ⟨11, 1, 5, 11, 11⟩, ⟨11, 1, 12, 51, 14⟩, ⟨12, 1, 6, 12, 14⟩, ⟨12, 1, 13, 51, 17⟩, ⟨6, 2, 2, 29, 1⟩,
  ⟨6, 2, 30, 51, 5⟩, ⟨7, 2, 3, 19, 1⟩, ⟨7, 2, 20, 38, 2⟩, ⟨7, 2, 39, 51, 7⟩, ⟨8, 2, 3, 13, 1⟩,
  ⟨8, 2, 14, 26, 2⟩, ⟨8, 2, 27, 51, 10⟩, ⟨9, 2, 4, 9, 2⟩, ⟨9, 2, 10, 51, 6⟩, ⟨10, 2, 4, 10, 7⟩,
  ⟨10, 2, 11, 51, 10⟩, ⟨11, 2, 5, 11, 11⟩, ⟨11, 2, 12, 51, 14⟩, ⟨12, 2, 5, 12, 14⟩, ⟨12, 2, 13, 51, 17⟩,
  ⟨9, 3, 3, 29, 2⟩, ⟨9, 3, 30, 51, 12⟩, ⟨10, 3, 4, 51, 7⟩, ⟨11, 3, 4, 51, 11⟩, ⟨12, 3, 5, 12, 14⟩,
  ⟨12, 3, 13, 51, 17⟩, ⟨12, 4, 4, 51, 14⟩
]

private def compTiles_3 : List CompTile := [
  ⟨3, 1, 1, 19, 1⟩, ⟨4, 1, 2, 19, 1⟩, ⟨5, 1, 2, 19, 1⟩, ⟨6, 1, 3, 6, 1⟩, ⟨6, 1, 7, 19, 1⟩,
  ⟨7, 1, 3, 7, 1⟩, ⟨7, 1, 8, 19, 1⟩, ⟨8, 1, 4, 8, 1⟩, ⟨8, 1, 9, 14, 1⟩, ⟨8, 1, 15, 19, 2⟩,
  ⟨9, 1, 4, 9, 2⟩, ⟨9, 1, 10, 19, 6⟩, ⟨10, 1, 5, 10, 7⟩, ⟨10, 1, 11, 19, 10⟩, ⟨11, 1, 5, 11, 11⟩,
  ⟨11, 1, 12, 19, 14⟩, ⟨12, 1, 6, 12, 14⟩, ⟨12, 1, 13, 19, 17⟩, ⟨13, 1, 6, 13, 17⟩, ⟨13, 1, 14, 19, 19⟩,
  ⟨14, 1, 7, 14, 19⟩, ⟨14, 1, 15, 19, 21⟩, ⟨15, 1, 7, 15, 21⟩, ⟨15, 1, 16, 19, 23⟩, ⟨16, 1, 8, 16, 23⟩,
  ⟨16, 1, 17, 19, 25⟩, ⟨17, 1, 8, 17, 25⟩, ⟨17, 1, 18, 19, 26⟩, ⟨18, 1, 9, 18, 26⟩, ⟨18, 1, 19, 19, 28⟩,
  ⟨19, 1, 9, 19, 27⟩, ⟨20, 1, 10, 19, 28⟩, ⟨21, 1, 10, 19, 29⟩, ⟨22, 1, 11, 19, 30⟩, ⟨6, 2, 2, 19, 1⟩,
  ⟨7, 2, 3, 19, 1⟩, ⟨8, 2, 3, 13, 1⟩, ⟨8, 2, 14, 19, 2⟩, ⟨9, 2, 4, 9, 2⟩, ⟨9, 2, 10, 19, 6⟩,
  ⟨10, 2, 4, 10, 7⟩, ⟨10, 2, 11, 19, 10⟩, ⟨11, 2, 5, 11, 11⟩, ⟨11, 2, 12, 19, 14⟩, ⟨12, 2, 5, 12, 14⟩,
  ⟨12, 2, 13, 19, 17⟩, ⟨13, 2, 6, 13, 17⟩, ⟨13, 2, 14, 19, 19⟩, ⟨14, 2, 6, 14, 19⟩, ⟨14, 2, 15, 19, 21⟩,
  ⟨15, 2, 7, 15, 21⟩, ⟨15, 2, 16, 19, 23⟩, ⟨16, 2, 7, 16, 23⟩, ⟨16, 2, 17, 19, 25⟩, ⟨17, 2, 8, 17, 25⟩,
  ⟨17, 2, 18, 19, 26⟩, ⟨18, 2, 8, 18, 26⟩, ⟨18, 2, 19, 19, 28⟩, ⟨19, 2, 9, 19, 27⟩, ⟨20, 2, 9, 19, 28⟩,
  ⟨21, 2, 10, 19, 29⟩, ⟨22, 2, 10, 19, 30⟩, ⟨9, 3, 3, 19, 2⟩, ⟨10, 3, 4, 19, 7⟩, ⟨11, 3, 4, 19, 11⟩,
  ⟨12, 3, 5, 12, 14⟩, ⟨12, 3, 13, 19, 17⟩, ⟨13, 3, 5, 13, 17⟩, ⟨13, 3, 14, 19, 19⟩, ⟨14, 3, 6, 14, 19⟩,
  ⟨14, 3, 15, 19, 21⟩, ⟨15, 3, 6, 15, 21⟩, ⟨15, 3, 16, 19, 23⟩, ⟨16, 3, 7, 16, 23⟩, ⟨16, 3, 17, 19, 25⟩,
  ⟨17, 3, 7, 17, 25⟩, ⟨17, 3, 18, 19, 26⟩, ⟨18, 3, 8, 18, 26⟩, ⟨18, 3, 19, 19, 28⟩, ⟨19, 3, 8, 19, 27⟩,
  ⟨20, 3, 9, 19, 28⟩, ⟨21, 3, 9, 19, 29⟩, ⟨22, 3, 10, 19, 30⟩
]

private def compTiles_4 : List CompTile := [
  ⟨3, 1, 1, 27, 1⟩, ⟨3, 1, 29, 52, 2⟩, ⟨4, 1, 2, 52, 1⟩, ⟨5, 1, 2, 26, 1⟩, ⟨5, 1, 27, 52, 5⟩,
  ⟨6, 1, 3, 6, 1⟩, ⟨6, 1, 7, 30, 1⟩, ⟨6, 1, 31, 52, 5⟩, ⟨7, 1, 3, 7, 1⟩, ⟨7, 1, 8, 20, 1⟩,
  ⟨7, 1, 21, 40, 2⟩, ⟨7, 1, 41, 52, 7⟩, ⟨8, 1, 4, 8, 1⟩, ⟨8, 1, 9, 14, 1⟩, ⟨8, 1, 15, 28, 2⟩,
  ⟨8, 1, 29, 52, 10⟩, ⟨9, 1, 4, 9, 2⟩, ⟨9, 1, 10, 52, 6⟩, ⟨10, 1, 5, 10, 7⟩, ⟨10, 1, 11, 52, 10⟩,
  ⟨11, 1, 5, 11, 11⟩, ⟨11, 1, 12, 52, 14⟩, ⟨12, 1, 6, 12, 14⟩, ⟨12, 1, 13, 52, 17⟩, ⟨6, 2, 2, 29, 1⟩,
  ⟨6, 2, 30, 52, 5⟩, ⟨7, 2, 3, 19, 1⟩, ⟨7, 2, 20, 38, 2⟩, ⟨7, 2, 39, 52, 7⟩, ⟨8, 2, 3, 13, 1⟩,
  ⟨8, 2, 14, 26, 2⟩, ⟨8, 2, 27, 52, 10⟩, ⟨9, 2, 4, 9, 2⟩, ⟨9, 2, 10, 52, 6⟩, ⟨10, 2, 4, 10, 7⟩,
  ⟨10, 2, 11, 52, 10⟩, ⟨11, 2, 5, 11, 11⟩, ⟨11, 2, 12, 52, 14⟩, ⟨12, 2, 5, 12, 14⟩, ⟨12, 2, 13, 52, 17⟩,
  ⟨9, 3, 3, 29, 2⟩, ⟨9, 3, 30, 52, 12⟩, ⟨10, 3, 4, 52, 7⟩, ⟨11, 3, 4, 52, 11⟩, ⟨12, 3, 5, 12, 14⟩,
  ⟨12, 3, 13, 52, 17⟩
]

private def compTiles_5 : List CompTile := [
  ⟨3, 1, 1, 27, 1⟩, ⟨3, 1, 29, 56, 2⟩, ⟨4, 1, 2, 56, 1⟩, ⟨5, 1, 2, 26, 1⟩, ⟨5, 1, 27, 56, 5⟩,
  ⟨6, 1, 3, 6, 1⟩, ⟨6, 1, 7, 30, 1⟩, ⟨6, 1, 31, 56, 5⟩, ⟨7, 1, 3, 7, 1⟩, ⟨7, 1, 8, 20, 1⟩,
  ⟨7, 1, 21, 40, 2⟩, ⟨7, 1, 41, 56, 7⟩, ⟨8, 1, 4, 8, 1⟩, ⟨8, 1, 9, 14, 1⟩, ⟨8, 1, 15, 28, 2⟩,
  ⟨8, 1, 29, 56, 10⟩, ⟨9, 1, 4, 9, 2⟩, ⟨9, 1, 10, 56, 6⟩, ⟨10, 1, 5, 10, 7⟩, ⟨10, 1, 11, 56, 10⟩,
  ⟨11, 1, 5, 11, 11⟩, ⟨11, 1, 12, 56, 14⟩, ⟨6, 2, 2, 29, 1⟩, ⟨6, 2, 30, 56, 5⟩, ⟨7, 2, 3, 19, 1⟩,
  ⟨7, 2, 20, 38, 2⟩, ⟨7, 2, 39, 56, 7⟩, ⟨8, 2, 3, 13, 1⟩, ⟨8, 2, 14, 26, 2⟩, ⟨8, 2, 27, 56, 10⟩,
  ⟨9, 2, 4, 9, 2⟩, ⟨9, 2, 10, 56, 6⟩, ⟨10, 2, 4, 10, 7⟩, ⟨10, 2, 11, 56, 10⟩, ⟨11, 2, 5, 11, 11⟩,
  ⟨11, 2, 12, 56, 14⟩, ⟨9, 3, 3, 29, 2⟩, ⟨9, 3, 30, 56, 12⟩, ⟨10, 3, 4, 56, 7⟩, ⟨11, 3, 4, 56, 11⟩
]

private def compTiles_6 : List CompTile := [
  ⟨3, 1, 1, 27, 1⟩, ⟨3, 1, 29, 127, 2⟩, ⟨4, 1, 2, 56, 1⟩, ⟨4, 1, 57, 127, 3⟩, ⟨5, 1, 2, 26, 1⟩,
  ⟨5, 1, 27, 127, 5⟩, ⟨6, 1, 3, 6, 1⟩, ⟨6, 1, 7, 30, 1⟩, ⟨6, 1, 31, 127, 5⟩, ⟨7, 1, 3, 7, 1⟩,
  ⟨7, 1, 8, 20, 1⟩, ⟨7, 1, 21, 40, 2⟩, ⟨7, 1, 41, 127, 7⟩, ⟨8, 1, 4, 8, 1⟩, ⟨8, 1, 9, 14, 1⟩,
  ⟨8, 1, 15, 28, 2⟩, ⟨8, 1, 29, 127, 10⟩, ⟨9, 1, 4, 9, 2⟩, ⟨9, 1, 10, 64, 6⟩, ⟨9, 1, 65, 127, 12⟩,
  ⟨10, 1, 5, 10, 7⟩, ⟨10, 1, 11, 83, 10⟩, ⟨10, 1, 84, 127, 16⟩, ⟨6, 2, 2, 29, 1⟩, ⟨6, 2, 30, 127, 5⟩,
  ⟨7, 2, 3, 19, 1⟩, ⟨7, 2, 20, 38, 2⟩, ⟨7, 2, 39, 127, 7⟩, ⟨8, 2, 3, 13, 1⟩, ⟨8, 2, 14, 26, 2⟩,
  ⟨8, 2, 27, 127, 10⟩, ⟨9, 2, 4, 9, 2⟩, ⟨9, 2, 10, 89, 6⟩, ⟨9, 2, 90, 127, 12⟩, ⟨10, 2, 4, 10, 7⟩,
  ⟨10, 2, 11, 115, 10⟩, ⟨10, 2, 116, 127, 16⟩, ⟨9, 3, 3, 29, 2⟩, ⟨9, 3, 30, 127, 12⟩, ⟨10, 3, 4, 85, 7⟩,
  ⟨10, 3, 86, 127, 16⟩
]

private def compTiles_7 : List CompTile := [
  ⟨3, 1, 1, 27, 1⟩, ⟨3, 1, 29, 42, 2⟩, ⟨4, 1, 2, 42, 1⟩, ⟨5, 1, 2, 26, 1⟩, ⟨5, 1, 27, 42, 5⟩,
  ⟨6, 1, 3, 6, 1⟩, ⟨6, 1, 7, 30, 1⟩, ⟨6, 1, 31, 42, 5⟩, ⟨7, 1, 3, 7, 1⟩, ⟨7, 1, 8, 20, 1⟩,
  ⟨7, 1, 21, 40, 2⟩, ⟨7, 1, 41, 42, 7⟩, ⟨8, 1, 4, 8, 1⟩, ⟨8, 1, 9, 14, 1⟩, ⟨8, 1, 15, 28, 2⟩,
  ⟨8, 1, 29, 42, 10⟩, ⟨9, 1, 4, 9, 2⟩, ⟨9, 1, 10, 42, 6⟩, ⟨10, 1, 5, 10, 7⟩, ⟨10, 1, 11, 42, 10⟩,
  ⟨11, 1, 5, 11, 11⟩, ⟨11, 1, 12, 42, 14⟩, ⟨12, 1, 6, 12, 14⟩, ⟨12, 1, 13, 42, 17⟩, ⟨13, 1, 6, 13, 17⟩,
  ⟨13, 1, 14, 42, 19⟩, ⟨14, 1, 7, 14, 19⟩, ⟨14, 1, 15, 42, 21⟩, ⟨15, 1, 7, 15, 21⟩, ⟨15, 1, 16, 42, 23⟩,
  ⟨16, 1, 8, 16, 23⟩, ⟨16, 1, 17, 42, 25⟩, ⟨17, 1, 8, 17, 25⟩, ⟨17, 1, 18, 42, 26⟩, ⟨18, 1, 9, 18, 26⟩,
  ⟨18, 1, 19, 42, 28⟩, ⟨19, 1, 9, 19, 27⟩, ⟨19, 1, 20, 42, 29⟩, ⟨6, 2, 2, 29, 1⟩, ⟨6, 2, 30, 42, 5⟩,
  ⟨7, 2, 3, 19, 1⟩, ⟨7, 2, 20, 38, 2⟩, ⟨7, 2, 39, 42, 7⟩, ⟨8, 2, 3, 13, 1⟩, ⟨8, 2, 14, 26, 2⟩,
  ⟨8, 2, 27, 42, 10⟩, ⟨9, 2, 4, 9, 2⟩, ⟨9, 2, 10, 42, 6⟩, ⟨10, 2, 4, 10, 7⟩, ⟨10, 2, 11, 42, 10⟩,
  ⟨11, 2, 5, 11, 11⟩, ⟨11, 2, 12, 42, 14⟩, ⟨12, 2, 5, 12, 14⟩, ⟨12, 2, 13, 42, 17⟩, ⟨13, 2, 6, 13, 17⟩,
  ⟨13, 2, 14, 42, 19⟩, ⟨14, 2, 6, 14, 19⟩, ⟨14, 2, 15, 42, 21⟩, ⟨15, 2, 7, 15, 21⟩, ⟨15, 2, 16, 42, 23⟩,
  ⟨16, 2, 7, 16, 23⟩, ⟨16, 2, 17, 42, 25⟩, ⟨17, 2, 8, 17, 25⟩, ⟨17, 2, 18, 42, 26⟩, ⟨18, 2, 8, 18, 26⟩,
  ⟨18, 2, 19, 42, 28⟩, ⟨19, 2, 9, 19, 27⟩, ⟨19, 2, 20, 42, 29⟩
]

private def compTiles_8 : List CompTile := [
  ⟨3, 1, 1, 27, 1⟩, ⟨3, 1, 29, 48, 2⟩, ⟨4, 1, 2, 48, 1⟩, ⟨5, 1, 2, 26, 1⟩, ⟨5, 1, 27, 48, 5⟩,
  ⟨6, 1, 3, 6, 1⟩, ⟨6, 1, 7, 30, 1⟩, ⟨6, 1, 31, 48, 5⟩, ⟨7, 1, 3, 7, 1⟩, ⟨7, 1, 8, 20, 1⟩,
  ⟨7, 1, 21, 40, 2⟩, ⟨7, 1, 41, 48, 7⟩, ⟨8, 1, 4, 8, 1⟩, ⟨8, 1, 9, 14, 1⟩, ⟨8, 1, 15, 28, 2⟩,
  ⟨8, 1, 29, 48, 10⟩, ⟨9, 1, 4, 9, 2⟩, ⟨9, 1, 10, 48, 6⟩, ⟨10, 1, 5, 10, 7⟩, ⟨10, 1, 11, 48, 10⟩,
  ⟨11, 1, 5, 11, 11⟩, ⟨11, 1, 12, 48, 14⟩, ⟨12, 1, 6, 12, 14⟩, ⟨12, 1, 13, 48, 17⟩, ⟨13, 1, 6, 13, 17⟩,
  ⟨13, 1, 14, 48, 19⟩, ⟨14, 1, 7, 14, 19⟩, ⟨14, 1, 15, 48, 21⟩, ⟨15, 1, 7, 15, 21⟩, ⟨15, 1, 16, 48, 23⟩,
  ⟨16, 1, 8, 16, 23⟩, ⟨16, 1, 17, 48, 25⟩, ⟨17, 1, 8, 17, 25⟩, ⟨17, 1, 18, 48, 26⟩, ⟨18, 1, 9, 18, 26⟩,
  ⟨18, 1, 19, 48, 28⟩, ⟨6, 2, 2, 29, 1⟩, ⟨6, 2, 30, 48, 5⟩, ⟨7, 2, 3, 19, 1⟩, ⟨7, 2, 20, 38, 2⟩,
  ⟨7, 2, 39, 48, 7⟩, ⟨8, 2, 3, 13, 1⟩, ⟨8, 2, 14, 26, 2⟩, ⟨8, 2, 27, 48, 10⟩, ⟨9, 2, 4, 9, 2⟩,
  ⟨9, 2, 10, 48, 6⟩, ⟨10, 2, 4, 10, 7⟩, ⟨10, 2, 11, 48, 10⟩, ⟨11, 2, 5, 11, 11⟩, ⟨11, 2, 12, 48, 14⟩,
  ⟨12, 2, 5, 12, 14⟩, ⟨12, 2, 13, 48, 17⟩, ⟨13, 2, 6, 13, 17⟩, ⟨13, 2, 14, 48, 19⟩, ⟨14, 2, 6, 14, 19⟩,
  ⟨14, 2, 15, 48, 21⟩, ⟨15, 2, 7, 15, 21⟩, ⟨15, 2, 16, 48, 23⟩, ⟨16, 2, 7, 16, 23⟩, ⟨16, 2, 17, 48, 25⟩,
  ⟨17, 2, 8, 17, 25⟩, ⟨17, 2, 18, 48, 26⟩, ⟨18, 2, 8, 18, 26⟩, ⟨18, 2, 19, 48, 28⟩
]

private def compTiles_9 : List CompTile := [
  ⟨3, 1, 1, 27, 1⟩, ⟨3, 1, 29, 54, 2⟩, ⟨4, 1, 2, 54, 1⟩, ⟨5, 1, 2, 26, 1⟩, ⟨5, 1, 27, 54, 5⟩,
  ⟨6, 1, 3, 6, 1⟩, ⟨6, 1, 7, 30, 1⟩, ⟨6, 1, 31, 54, 5⟩, ⟨7, 1, 3, 7, 1⟩, ⟨7, 1, 8, 20, 1⟩,
  ⟨7, 1, 21, 40, 2⟩, ⟨7, 1, 41, 54, 7⟩, ⟨8, 1, 4, 8, 1⟩, ⟨8, 1, 9, 14, 1⟩, ⟨8, 1, 15, 28, 2⟩,
  ⟨8, 1, 29, 54, 10⟩, ⟨9, 1, 4, 9, 2⟩, ⟨9, 1, 10, 54, 6⟩, ⟨10, 1, 5, 10, 7⟩, ⟨10, 1, 11, 54, 10⟩,
  ⟨11, 1, 5, 11, 11⟩, ⟨11, 1, 12, 54, 14⟩, ⟨12, 1, 6, 12, 14⟩, ⟨12, 1, 13, 54, 17⟩, ⟨13, 1, 6, 13, 17⟩,
  ⟨13, 1, 14, 54, 19⟩, ⟨14, 1, 7, 14, 19⟩, ⟨14, 1, 15, 54, 21⟩, ⟨15, 1, 7, 15, 21⟩, ⟨15, 1, 16, 54, 23⟩,
  ⟨16, 1, 8, 16, 23⟩, ⟨16, 1, 17, 54, 25⟩, ⟨17, 1, 8, 17, 25⟩, ⟨17, 1, 18, 54, 26⟩, ⟨6, 2, 2, 29, 1⟩,
  ⟨6, 2, 30, 54, 5⟩, ⟨7, 2, 3, 19, 1⟩, ⟨7, 2, 20, 38, 2⟩, ⟨7, 2, 39, 54, 7⟩, ⟨8, 2, 3, 13, 1⟩,
  ⟨8, 2, 14, 26, 2⟩, ⟨8, 2, 27, 54, 10⟩, ⟨9, 2, 4, 9, 2⟩, ⟨9, 2, 10, 54, 6⟩, ⟨10, 2, 4, 10, 7⟩,
  ⟨10, 2, 11, 54, 10⟩, ⟨11, 2, 5, 11, 11⟩, ⟨11, 2, 12, 54, 14⟩, ⟨12, 2, 5, 12, 14⟩, ⟨12, 2, 13, 54, 17⟩,
  ⟨13, 2, 6, 13, 17⟩, ⟨13, 2, 14, 54, 19⟩, ⟨14, 2, 6, 14, 19⟩, ⟨14, 2, 15, 54, 21⟩, ⟨15, 2, 7, 15, 21⟩,
  ⟨15, 2, 16, 54, 23⟩, ⟨16, 2, 7, 16, 23⟩, ⟨16, 2, 17, 54, 25⟩, ⟨17, 2, 8, 17, 25⟩, ⟨17, 2, 18, 54, 26⟩
]

private def compTiles_10 : List CompTile := [
  ⟨3, 1, 1, 16, 1⟩, ⟨4, 1, 2, 16, 1⟩, ⟨5, 1, 2, 16, 1⟩, ⟨6, 1, 3, 6, 1⟩, ⟨6, 1, 7, 16, 1⟩,
  ⟨6, 2, 2, 16, 1⟩
]

private def compTiles_11 : List CompTile := [
  ⟨3, 1, 1, 27, 1⟩, ⟨3, 1, 29, 58, 2⟩, ⟨4, 1, 2, 56, 1⟩, ⟨4, 1, 57, 58, 3⟩, ⟨5, 1, 2, 26, 1⟩,
  ⟨5, 1, 27, 58, 5⟩, ⟨6, 1, 3, 6, 1⟩, ⟨6, 1, 7, 30, 1⟩, ⟨6, 1, 31, 58, 5⟩, ⟨7, 1, 3, 7, 1⟩,
  ⟨7, 1, 8, 20, 1⟩, ⟨7, 1, 21, 40, 2⟩, ⟨7, 1, 41, 58, 7⟩, ⟨8, 1, 4, 8, 1⟩, ⟨8, 1, 9, 14, 1⟩,
  ⟨8, 1, 15, 28, 2⟩, ⟨8, 1, 29, 58, 10⟩, ⟨9, 1, 4, 9, 2⟩, ⟨9, 1, 10, 58, 6⟩, ⟨10, 1, 5, 10, 7⟩,
  ⟨10, 1, 11, 58, 10⟩, ⟨11, 1, 5, 11, 11⟩, ⟨11, 1, 12, 58, 14⟩, ⟨12, 1, 6, 12, 14⟩, ⟨12, 1, 13, 58, 17⟩,
  ⟨13, 1, 6, 13, 17⟩, ⟨13, 1, 14, 58, 19⟩, ⟨14, 1, 7, 14, 19⟩, ⟨14, 1, 15, 58, 21⟩, ⟨15, 1, 7, 15, 21⟩,
  ⟨15, 1, 16, 58, 23⟩, ⟨16, 1, 8, 16, 23⟩, ⟨16, 1, 17, 58, 25⟩
]

private def compTiles_12 : List CompTile := [
  ⟨3, 1, 1, 27, 1⟩, ⟨3, 1, 29, 62, 2⟩, ⟨4, 1, 2, 56, 1⟩, ⟨4, 1, 57, 62, 3⟩, ⟨5, 1, 2, 26, 1⟩,
  ⟨5, 1, 27, 62, 5⟩, ⟨6, 1, 3, 6, 1⟩, ⟨6, 1, 7, 30, 1⟩, ⟨6, 1, 31, 62, 5⟩, ⟨7, 1, 3, 7, 1⟩,
  ⟨7, 1, 8, 20, 1⟩, ⟨7, 1, 21, 40, 2⟩, ⟨7, 1, 41, 62, 7⟩, ⟨8, 1, 4, 8, 1⟩, ⟨8, 1, 9, 14, 1⟩,
  ⟨8, 1, 15, 28, 2⟩, ⟨8, 1, 29, 62, 10⟩, ⟨9, 1, 4, 9, 2⟩, ⟨9, 1, 10, 62, 6⟩, ⟨10, 1, 5, 10, 7⟩,
  ⟨10, 1, 11, 62, 10⟩, ⟨11, 1, 5, 11, 11⟩, ⟨11, 1, 12, 62, 14⟩, ⟨12, 1, 6, 12, 14⟩, ⟨12, 1, 13, 62, 17⟩,
  ⟨13, 1, 6, 13, 17⟩, ⟨13, 1, 14, 62, 19⟩, ⟨14, 1, 7, 14, 19⟩, ⟨14, 1, 15, 62, 21⟩, ⟨15, 1, 7, 15, 21⟩,
  ⟨15, 1, 16, 62, 23⟩
]

private def compTiles_13 : List CompTile := [
  ⟨3, 1, 1, 27, 1⟩, ⟨3, 1, 29, 66, 2⟩, ⟨4, 1, 2, 56, 1⟩, ⟨4, 1, 57, 66, 3⟩, ⟨5, 1, 2, 26, 1⟩,
  ⟨5, 1, 27, 66, 5⟩, ⟨6, 1, 3, 6, 1⟩, ⟨6, 1, 7, 30, 1⟩, ⟨6, 1, 31, 66, 5⟩, ⟨7, 1, 3, 7, 1⟩,
  ⟨7, 1, 8, 20, 1⟩, ⟨7, 1, 21, 40, 2⟩, ⟨7, 1, 41, 66, 7⟩, ⟨8, 1, 4, 8, 1⟩, ⟨8, 1, 9, 14, 1⟩,
  ⟨8, 1, 15, 28, 2⟩, ⟨8, 1, 29, 66, 10⟩, ⟨9, 1, 4, 9, 2⟩, ⟨9, 1, 10, 64, 6⟩, ⟨9, 1, 65, 66, 12⟩,
  ⟨10, 1, 5, 10, 7⟩, ⟨10, 1, 11, 66, 10⟩, ⟨11, 1, 5, 11, 11⟩, ⟨11, 1, 12, 66, 14⟩, ⟨12, 1, 6, 12, 14⟩,
  ⟨12, 1, 13, 66, 17⟩, ⟨13, 1, 6, 13, 17⟩, ⟨13, 1, 14, 66, 19⟩, ⟨14, 1, 7, 14, 19⟩, ⟨14, 1, 15, 66, 21⟩
]

private def compTiles_14 : List CompTile := [
  ⟨3, 1, 1, 27, 1⟩, ⟨3, 1, 29, 128, 2⟩, ⟨4, 1, 2, 56, 1⟩, ⟨4, 1, 57, 128, 3⟩, ⟨5, 1, 2, 26, 1⟩,
  ⟨5, 1, 27, 128, 5⟩, ⟨6, 1, 3, 6, 1⟩, ⟨6, 1, 7, 30, 1⟩, ⟨6, 1, 31, 128, 5⟩, ⟨7, 1, 3, 7, 1⟩,
  ⟨7, 1, 8, 20, 1⟩, ⟨7, 1, 21, 40, 2⟩, ⟨7, 1, 41, 128, 7⟩, ⟨8, 1, 4, 8, 1⟩, ⟨8, 1, 9, 14, 1⟩,
  ⟨8, 1, 15, 28, 2⟩, ⟨8, 1, 29, 128, 10⟩, ⟨9, 1, 4, 9, 2⟩, ⟨9, 1, 10, 64, 6⟩, ⟨9, 1, 65, 128, 12⟩,
  ⟨10, 1, 5, 10, 7⟩, ⟨10, 1, 11, 83, 10⟩, ⟨10, 1, 84, 128, 16⟩
]

private def compTiles_15 : List CompTile := [
  ⟨3, 1, 1, 27, 1⟩, ⟨3, 1, 29, 29, 2⟩
]

private def compTiles_16 : List CompTile := [
  ⟨3, 1, 1, 5, 1⟩, ⟨4, 1, 2, 5, 1⟩, ⟨5, 1, 2, 5, 1⟩, ⟨6, 1, 3, 5, 3⟩, ⟨7, 1, 3, 5, 10⟩,
  ⟨8, 1, 4, 5, 13⟩, ⟨9, 1, 4, 5, 15⟩, ⟨10, 1, 5, 5, 17⟩, ⟨11, 1, 5, 5, 18⟩
]

private def compTiles_17 : List CompTile := [
  ⟨3, 1, 1, 7, 1⟩, ⟨4, 1, 2, 7, 1⟩, ⟨5, 1, 2, 7, 1⟩, ⟨6, 1, 3, 6, 4⟩, ⟨6, 1, 7, 7, 4⟩,
  ⟨7, 1, 3, 7, 8⟩, ⟨8, 1, 4, 7, 10⟩, ⟨9, 1, 4, 7, 12⟩, ⟨10, 1, 5, 7, 13⟩, ⟨11, 1, 5, 7, 15⟩,
  ⟨12, 1, 6, 7, 16⟩, ⟨13, 1, 6, 7, 18⟩, ⟨14, 1, 7, 7, 22⟩, ⟨15, 1, 7, 7, 27⟩, ⟨6, 2, 2, 7, 4⟩,
  ⟨7, 2, 3, 7, 8⟩, ⟨8, 2, 3, 7, 10⟩, ⟨9, 2, 4, 7, 12⟩, ⟨10, 2, 4, 7, 13⟩, ⟨11, 2, 5, 7, 15⟩,
  ⟨12, 2, 5, 7, 16⟩, ⟨13, 2, 6, 7, 18⟩, ⟨14, 2, 6, 7, 19⟩, ⟨15, 2, 7, 7, 27⟩, ⟨16, 2, 7, 7, 27⟩
]

private def compTiles_18 : List CompTile := [
  ⟨3, 1, 1, 11, 1⟩, ⟨4, 1, 2, 11, 1⟩, ⟨5, 1, 2, 7, 1⟩, ⟨5, 1, 8, 11, 2⟩, ⟨6, 1, 3, 6, 4⟩,
  ⟨6, 1, 7, 11, 4⟩, ⟨7, 1, 3, 7, 8⟩, ⟨7, 1, 8, 11, 8⟩, ⟨8, 1, 4, 8, 10⟩, ⟨8, 1, 9, 11, 10⟩,
  ⟨9, 1, 4, 9, 12⟩, ⟨9, 1, 10, 11, 12⟩, ⟨10, 1, 5, 10, 13⟩, ⟨10, 1, 11, 11, 13⟩, ⟨11, 1, 5, 11, 15⟩,
  ⟨12, 1, 6, 11, 16⟩, ⟨13, 1, 6, 11, 18⟩, ⟨14, 1, 7, 11, 22⟩, ⟨15, 1, 7, 11, 27⟩
]

private def compTiles_19 : List CompTile := [
  ⟨3, 1, 1, 13, 1⟩, ⟨4, 1, 2, 13, 1⟩, ⟨5, 1, 2, 7, 1⟩, ⟨5, 1, 8, 13, 2⟩, ⟨6, 1, 3, 6, 4⟩,
  ⟨6, 1, 7, 13, 4⟩, ⟨7, 1, 3, 7, 8⟩, ⟨7, 1, 8, 13, 8⟩, ⟨8, 1, 4, 8, 10⟩, ⟨8, 1, 9, 13, 10⟩,
  ⟨9, 1, 4, 9, 12⟩, ⟨9, 1, 10, 13, 12⟩, ⟨10, 1, 5, 10, 13⟩, ⟨10, 1, 11, 13, 13⟩, ⟨11, 1, 5, 11, 15⟩,
  ⟨11, 1, 12, 13, 15⟩, ⟨12, 1, 6, 12, 16⟩, ⟨12, 1, 13, 13, 16⟩, ⟨13, 1, 6, 13, 18⟩, ⟨14, 1, 7, 13, 22⟩
]

private def compTiles_20 : List CompTile := [
  ⟨3, 1, 1, 2, 1⟩, ⟨4, 1, 2, 2, 1⟩, ⟨5, 1, 2, 2, 1⟩, ⟨6, 2, 2, 2, 5⟩
]

private def compTiles_21 : List CompTile := [
  ⟨3, 1, 1, 9, 1⟩, ⟨4, 1, 2, 9, 1⟩, ⟨5, 1, 2, 6, 1⟩, ⟨5, 1, 7, 9, 2⟩, ⟨6, 1, 3, 6, 5⟩,
  ⟨6, 1, 7, 9, 5⟩, ⟨7, 1, 3, 7, 8⟩, ⟨7, 1, 8, 9, 8⟩, ⟨8, 1, 4, 8, 10⟩, ⟨8, 1, 9, 9, 10⟩,
  ⟨9, 1, 4, 9, 12⟩, ⟨10, 1, 5, 9, 13⟩, ⟨11, 1, 5, 9, 15⟩, ⟨12, 1, 6, 9, 17⟩, ⟨13, 1, 6, 9, 21⟩,
  ⟨14, 1, 7, 9, 26⟩, ⟨15, 1, 7, 9, 31⟩
]

private def compTiles_22 : List CompTile := [
  ⟨3, 1, 1, 12, 1⟩, ⟨4, 1, 2, 12, 1⟩, ⟨5, 1, 2, 6, 1⟩, ⟨5, 1, 7, 11, 2⟩, ⟨5, 1, 12, 12, 3⟩,
  ⟨6, 1, 3, 6, 5⟩, ⟨6, 1, 7, 12, 5⟩, ⟨7, 1, 3, 7, 8⟩, ⟨7, 1, 8, 12, 8⟩, ⟨8, 1, 4, 8, 10⟩,
  ⟨8, 1, 9, 12, 10⟩, ⟨9, 1, 4, 9, 12⟩, ⟨9, 1, 10, 12, 12⟩, ⟨10, 1, 5, 10, 13⟩, ⟨10, 1, 11, 12, 13⟩,
  ⟨11, 1, 5, 11, 15⟩, ⟨11, 1, 12, 12, 15⟩, ⟨12, 1, 6, 12, 17⟩, ⟨13, 1, 6, 12, 21⟩, ⟨14, 1, 7, 12, 26⟩
]

private def compTiles_23 : List CompTile := [
  ⟨3, 1, 1, 8, 1⟩, ⟨4, 1, 2, 8, 1⟩, ⟨5, 1, 2, 5, 1⟩, ⟨5, 1, 6, 8, 2⟩, ⟨6, 1, 3, 6, 6⟩,
  ⟨6, 1, 7, 8, 6⟩, ⟨7, 1, 3, 7, 8⟩, ⟨7, 1, 8, 8, 8⟩, ⟨8, 1, 4, 8, 10⟩, ⟨9, 1, 4, 8, 12⟩,
  ⟨10, 1, 5, 8, 13⟩, ⟨11, 1, 5, 8, 16⟩, ⟨12, 1, 6, 8, 20⟩, ⟨13, 1, 6, 8, 25⟩, ⟨14, 1, 7, 8, 31⟩
]

private def compTiles_24 : List CompTile := [
  ⟨3, 1, 1, 4, 1⟩, ⟨4, 1, 2, 4, 1⟩, ⟨5, 1, 2, 4, 1⟩, ⟨6, 1, 3, 4, 6⟩, ⟨7, 1, 3, 4, 8⟩,
  ⟨8, 1, 4, 4, 10⟩, ⟨9, 1, 4, 4, 12⟩
]

private def compTiles_25 : List CompTile := [
  ⟨3, 1, 1, 3, 1⟩, ⟨4, 1, 2, 3, 1⟩, ⟨5, 1, 2, 3, 1⟩, ⟨6, 1, 3, 3, 6⟩, ⟨7, 1, 3, 3, 8⟩
]

private def compTiles_26 : List CompTile := [
  ⟨3, 1, 1, 1, 1⟩
]

private def compTilesOf : ℕ → List CompTile
  | 0 => compTiles_0
  | 1 => compTiles_1
  | 2 => compTiles_2
  | 3 => compTiles_3
  | 4 => compTiles_4
  | 5 => compTiles_5
  | 6 => compTiles_6
  | 7 => compTiles_7
  | 8 => compTiles_8
  | 9 => compTiles_9
  | 10 => compTiles_10
  | 11 => compTiles_11
  | 12 => compTiles_12
  | 13 => compTiles_13
  | 14 => compTiles_14
  | 15 => compTiles_15
  | 16 => compTiles_16
  | 17 => compTiles_17
  | 18 => compTiles_18
  | 19 => compTiles_19
  | 20 => compTiles_20
  | 21 => compTiles_21
  | 22 => compTiles_22
  | 23 => compTiles_23
  | 24 => compTiles_24
  | 25 => compTiles_25
  | 26 => compTiles_26
  | _ => []

private def compExtraTh0 : List Height2307Orders.Threshold :=
  [⟨24, 10, 16, 512⟩, ⟨21, 9, 12, 512⟩, ⟨27, 5, 5, 512⟩, ⟨28, 4, 3, 512⟩]

private theorem compExtraTh0_ok :
    compExtraTh0.all (fun p => decide (0 < p.m ∧ 0 < p.j ∧ 0 < p.stride ∧
      Height2307Orders.beforeSlice p.stride zeroShape 0 (p.m - 1) +
        Height2307Orders.afterSlice p.stride zeroShape ⟨p.b, p.j, 0⟩ (p.m - 1) <
      Koala6974.Left2276Base.layerNeed4)) = true := by
  decide +kernel

def compOrder4Check (k : Band2276) (b j m : ℕ) : Bool :=
  order4Check k b j m ||
    (k.val == 0 && compExtraTh0.any (fun p => decide (m ≤ p.m ∧ p.b ≤ b ∧ p.j ≤ j)))

private theorem compOrder4Check_mono (k : Band2276) {b1 b2 j m : ℕ} (hb : b1 ≤ b2)
    (h : compOrder4Check k b1 j m = true) : compOrder4Check k b2 j m = true := by
  unfold compOrder4Check at h ⊢
  rcases Bool.or_eq_true_iff.mp h with h1 | h2
  · exact Bool.or_eq_true_iff.mpr (Or.inl (Koala6974.Left2276OrderTable.order4Check_mono k hb h1))
  · apply Bool.or_eq_true_iff.mpr; right
    simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at h2 ⊢
    obtain ⟨hk0, p, hp, hmp, hpb, hpj⟩ := h2
    exact ⟨hk0, p, hp, hmp, hpb.trans hb, hpj⟩

private theorem compOrder4Check_sound {n : ℕ} {a : Fin n → Shape} {l4 : Fin n → ℕ}
    (hlayers : LayerBudget4 a l4) {z : Finset (Fin n)} (hz : ∀ j ∈ z, l4 j = 0)
    {k : Band2276} (hk : Admits2276 k (shapeSum a z))
    {i : Fin n} (hi : i ∉ z) (hpos : 0 < l4 i) {m : ℕ}
    (hchk : compOrder4Check k (a i).b (a i).j m = true) :
    m ≤ l4 i := by
  unfold compOrder4Check at hchk
  rcases Bool.or_eq_true_iff.mp hchk with h1 | h2
  · exact order4Check_sound hlayers hz hk hi hpos h1
  · simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true, decide_eq_true_eq] at h2
    obtain ⟨hk0, p, hp, hmp, hpb, hpj⟩ := h2
    obtain ⟨hpm_pos, hpj_pos, hpw_pos, hmass⟩ :=
      of_decide_eq_true (List.all_eq_true.mp compExtraTh0_ok p hp)
    classical
    let a' : Fin n → Shape := fun idx => if idx = i then ⟨p.b, p.j, (a i).t⟩ else a idx
    have ha'_le (idx : Fin n) : (a' idx).b ≤ (a idx).b ∧ (a' idx).j ≤ (a idx).j := by
      dsimp only [a']; split_ifs with h
      · subst h; exact ⟨hpb, hpj⟩
      · exact ⟨le_rfl, le_rfl⟩
    have hlayers' : LayerBudget4 a' l4 := by
      refine hlayers.trans (Finset.sum_le_sum fun r _ => ?_)
      apply Koala6974.Left2276Orders.remaining4_anti
      · exact Finset.sum_le_sum fun idx _ => Nat.mul_le_mul_left _ (ha'_le idx).1
      · exact Finset.sum_le_sum fun idx _ => Nat.mul_le_mul_left _ (ha'_le idx).2
    have hfloor0 : InBox zeroShape (shapeSum a' z) := ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
    have hai_b : (a' i).b = p.b := by simp [a']
    have hai_j : (a' i).j = p.j := by simp [a']
    have hge : p.m ≤ l4 i :=
      Koala6974.Left2276Orders.avail4_ge_of_memo_lt hlayers' hz hfloor0 hi hpw_pos hpm_pos
        (by rw [hai_j]; show 0 < 0 + p.j; omega) (by rwa [hai_b, hai_j])
    exact hmp.trans hge

private def compTileOK (k : Band2276) (byD : Bool) (rate : ℕ) (tl : CompTile) : Bool :=
  decide (0 < tl.m) &&
  decide (tl.lo ≤ tl.hi) &&
  decide (tl.hi ≤ tl.j ∨ tl.j + 1 ≤ tl.lo ∨ tl.j < 3 * tl.t + 3) &&
  compOrder4Check k tl.lo tl.j tl.m &&
  decide (nonGatePrice2276F ⟨tl.hi, tl.j, tl.t⟩ (start2276 k) primaryBox4 tl.m ≤
    rate * (if byD then tl.lo else tl.t))

private def compPointCovered (k : Band2276) (tiles : List CompTile) (b j t : ℕ) : Bool :=
  (k.val == 0 && b == 28 && j == 3 && t == 1) ||
    tiles.any (fun tl => tl.j == j && tl.t == t && decide (tl.lo ≤ b ∧ b ≤ tl.hi))

private def compRuleCertOK (ridx : ℕ) : Bool :=
  match compRules2276[ridx]? with
  | none => false
  | some u =>
    if hk : u.band < 55 then
      let k : Band2276 := ⟨u.band, hk⟩
      let tiles := compTilesOf ridx
      tiles.all (compTileOK k u.byDegree u.rate) &&
      (if u.band = 0 ∧ 28 ≤ u.cb ∧ 3 ≤ u.cj ∧ 1 ≤ u.ct then
        decide (physicalPriceGenF ⟨28, 3, 1⟩ primaryBox12 6 ≤ u.rate * (if u.byDegree then 28 else 1))
       else true) &&
      (List.range u.ct).all fun t0 =>
        let t := t0 + 1
        (List.range (u.cj + 1 - 3 * t)).all fun j0 =>
          let j := 3 * t + j0
          let blo := max t ((j - t + 1) / 2)
          if u.cb < blo then true
          else (List.range (u.cb + 1 - blo)).all fun b0 =>
            compPointCovered k tiles (blo + b0) j t
    else false

private theorem comp_all_rules_ok :
    (List.range compRules2276.length).all compRuleCertOK = true := by
  decide +kernel

private theorem compRule_point_le (ridx : ℕ) (hr : ridx < compRules2276.length)
    (u : CompRule2276) (hu : compRules2276[ridx]? = some u)
    (k : Band2276) (hk : u.band = k.val)
    (x : Shape) (hvx : Valid x) (hxs : x.j ≤ 2 * x.b + x.t) (hxbox : InBox x ⟨u.cb, u.cj, u.ct⟩) :
    (k.val = 0 ∧ x = ⟨28, 3, 1⟩ ∧
      physicalPriceGen ⟨28, 3, 1⟩ primaryBox12 6 ≤ u.rate * (if u.byDegree then x.b else x.t)) ∨
    (∃ m, 0 < m ∧ compOrder4Check k x.b x.j m = true ∧
      nonGatePrice2276 x (start2276 k) primaryBox4 m ≤ u.rate * (if u.byDegree then x.b else x.t)) := by
  have hcert : compRuleCertOK ridx = true :=
    (List.all_eq_true.mp comp_all_rules_ok) ridx (List.mem_range.mpr hr)
  unfold compRuleCertOK at hcert
  rw [hu] at hcert
  dsimp only at hcert
  have hlt : u.band < 55 := hk ▸ k.isLt
  rw [dite_eq_left hlt] at hcert
  have hk_eq : (⟨u.band, hlt⟩ : Band2276) = k := Fin.ext hk
  rw [hk_eq] at hcert
  simp only [Bool.and_eq_true] at hcert
  obtain ⟨⟨htiles_ok, h28_ok⟩, hcov_all⟩ := hcert
  have ht1 : 1 ≤ x.t := hvx.1
  have htct : x.t ≤ u.ct := hxbox.2.2
  have hjlo : 3 * x.t ≤ x.j := hvx.2.1
  have hjhi : x.j ≤ u.cj := hxbox.2.1
  have hblo : max x.t ((x.j - x.t + 1) / 2) ≤ x.b := by
    have h2 : x.t ≤ x.b := by have := hvx.2.1; have := hvx.2.2; omega
    have h3 : (x.j - x.t + 1) / 2 ≤ x.b := by omega
    exact max_le h2 h3
  have hbhi : x.b ≤ u.cb := hxbox.1
  have hpt1 := (List.all_eq_true.mp hcov_all) (x.t - 1) (List.mem_range.mpr (by omega))
  have hteq : x.t - 1 + 1 = x.t := by omega
  rw [hteq] at hpt1
  have hpt2 := (List.all_eq_true.mp hpt1) (x.j - 3 * x.t) (List.mem_range.mpr (by omega))
  have hjeq : 3 * x.t + (x.j - 3 * x.t) = x.j := by omega
  rw [hjeq] at hpt2
  rw [ite_eq_right (by omega : ¬ u.cb < max x.t ((x.j - x.t + 1) / 2))] at hpt2
  have hpt3 := (List.all_eq_true.mp hpt2) (x.b - max x.t ((x.j - x.t + 1) / 2))
    (List.mem_range.mpr (by omega))
  have hbeq : max x.t ((x.j - x.t + 1) / 2) + (x.b - max x.t ((x.j - x.t + 1) / 2)) = x.b := by omega
  rw [hbeq] at hpt3
  unfold compPointCovered at hpt3
  rcases Bool.or_eq_true_iff.mp hpt3 with h28 | htl
  · simp only [Bool.and_eq_true, beq_iff_eq] at h28
    obtain ⟨⟨⟨hk0, hxb⟩, hxj⟩, hxt⟩ := h28
    have hx_eq : x = ⟨28, 3, 1⟩ := by cases x; simp_all
    left
    refine ⟨hk0, hx_eq, ?_⟩
    have hcond : u.band = 0 ∧ 28 ≤ u.cb ∧ 3 ≤ u.cj ∧ 1 ≤ u.ct := by omega
    rw [ite_eq_left hcond] at h28_ok
    have hle := of_decide_eq_true h28_ok
    rw [physicalPriceGenF_eq] at hle
    simpa [hx_eq] using hle
  · right
    obtain ⟨tl, htl_mem, htl_hit⟩ := List.any_eq_true.mp htl
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at htl_hit
    obtain ⟨⟨htj, htt⟩, hlo, hhi⟩ := htl_hit
    have htok := (List.all_eq_true.mp htiles_ok) tl htl_mem
    unfold compTileOK at htok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at htok
    obtain ⟨⟨⟨⟨hmpos, _⟩, hstep⟩, hord⟩, hfee⟩ := htok
    refine ⟨tl.m, hmpos, compOrder4Check_mono k hlo (htj ▸ hord), ?_⟩
    rw [nonGatePrice2276F_eq] at hfee
    have hx_mk : x = ⟨x.b, tl.j, tl.t⟩ := by cases x; simp_all
    rw [hx_mk]
    have hmono := nonGatePrice2276_mono_b (start2276 k) tl.m hhi (htt ▸ ht1) (htt ▸ htj ▸ hjlo)
      (by rcases hstep with h1 | h2 | h3; exact Or.inl h1; exact Or.inr (Or.inl (h2.trans hlo)); exact Or.inr (Or.inr h3))
    have hcap : u.rate * (if u.byDegree then tl.lo else tl.t) ≤
        u.rate * (if u.byDegree then x.b else x.t) := by
      cases u.byDegree
      · simp [htt]
      · simp only [↓reduceIte]; exact Nat.mul_le_mul_left _ hlo
    exact (hmono.trans hfee).trans (by simpa [htt] using hcap)

private theorem foldl_rule_exact {acc0 : Option ℕ} {k : Band2276} {nr : Shape} {d : ℕ}
    (L : List CompRule2276)
    (h : L.foldl (fun acc u =>
      if u.band = k.val ∧ nr.b ≤ u.cb ∧ nr.j ≤ u.cj ∧ nr.t ≤ u.ct then
        let d := compRuleDebt u nr
        match acc with
        | none => some d
        | some old => some (min old d)
      else acc) acc0 = some d) :
    acc0 = some d ∨
      ∃ u ∈ L, u.band = k.val ∧ nr.b ≤ u.cb ∧ nr.j ≤ u.cj ∧ nr.t ≤ u.ct ∧ compRuleDebt u nr = d := by
  induction L generalizing acc0 with
  | nil => exact Or.inl h
  | cons u us ih =>
    simp only [List.foldl_cons] at h
    rcases ih h with hacc | ⟨u', hu', rest⟩
    · split_ifs at hacc with hcond
      · cases acc0 with
        | none =>
          simp only [Option.some.injEq] at hacc
          exact Or.inr ⟨u, List.mem_cons_self, hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2, hacc⟩
        | some old =>
          simp only [Option.some.injEq] at hacc
          rcases min_choice old (compRuleDebt u nr) with hm | hm
          · exact Or.inl (congrArg some (hm ▸ hacc))
          · exact Or.inr ⟨u, List.mem_cons_self, hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2, hm ▸ hacc⟩
      · exact Or.inl hacc
    · exact Or.inr ⟨u', List.mem_cons_of_mem _ hu', rest⟩

theorem companion_sound_2276 {n : ℕ} {a : Fin n → Shape} {l4 l12 cost : Fin n → ℕ}
    (hlayers4 : LayerBudget4 a l4) (hlayers12 : LayerBudget12 a l12)
    (k : Band2276) {z partners : Finset (Fin n)} (hdisj : Disjoint z partners)
    (hz4 : ∀ i ∈ z, l4 i = 0) (hpos4 : ∀ v ∈ partners, 0 < l4 v) (hk : Admits2276 k (shapeSum a z))
    (r : Shape) (d : ℕ) (hbook : compDebt2276 k r = some d)
    (hvalid : ∀ v ∈ partners, Valid (a v)) (hstrong : ∀ v ∈ partners, (a v).j ≤ 2 * (a v).b + (a v).t)
    (hfit : InBox (shapeSum a partners) r)
    (hprice4 : ∀ v ∈ partners, ∀ m, 0 < m → m ≤ l4 v →
      cost v ≤ nonGatePrice2276 (a v) (start2276 k) primaryBox4 m)
    (hprice12_28 : ∀ v ∈ partners, k.val = 0 → a v = ⟨28, 3, 1⟩ → 6 ≤ l12 v →
      cost v ≤ physicalPriceGen ⟨28, 3, 1⟩ primaryBox12 6) :
    (∑ v ∈ partners, cost v) ≤ d := by
  have hnorm : InBox (shapeSum a partners) (normBox2276 r) :=
    valid_sum_inBox_normBox a partners r hvalid hstrong hfit
  unfold compDebt2276 at hbook
  set nr := normBox2276 r
  by_cases hnt : nr.t = 0
  · rw [ite_eq_left hnt] at hbook
    simp only [Option.some.injEq] at hbook
    subst hbook
    have hempty : partners = ∅ := by
      by_contra hne
      obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have ht1 : 1 ≤ (a v).t := (hvalid v hv).1
      have hle : (a v).t ≤ (shapeSum a partners).t :=
        Finset.single_le_sum (f := fun i => (a i).t) (fun _ _ => Nat.zero_le _) hv
      have h0 : (shapeSum a partners).t ≤ 0 := hnt ▸ hnorm.2.2
      omega
    rw [hempty, Finset.sum_empty]
  · rw [ite_eq_right hnt] at hbook
    rcases foldl_rule_exact compRules2276 hbook with hnone | ⟨u, hu_mem, hband, hcb, hcj, hct, hdebt⟩
    · simp at hnone
    · obtain ⟨ridx, hridx_lt, hridx_eq⟩ := List.getElem_of_mem hu_mem
      have hridx_opt : compRules2276[ridx]? = some u := by rw [List.getElem?_eq_getElem hridx_lt, hridx_eq]
      have hpt (v : Fin n) (hv : v ∈ partners) :
          cost v ≤ u.rate * (if u.byDegree then (a v).b else (a v).t) := by
        have hvb : (a v).b ≤ u.cb :=
          (Finset.single_le_sum (f := fun i => (a i).b) (fun _ _ => Nat.zero_le _) hv).trans (hnorm.1.trans hcb)
        have hvj : (a v).j ≤ u.cj :=
          (Finset.single_le_sum (f := fun i => (a i).j) (fun _ _ => Nat.zero_le _) hv).trans (hnorm.2.1.trans hcj)
        have hvt : (a v).t ≤ u.ct :=
          (Finset.single_le_sum (f := fun i => (a i).t) (fun _ _ => Nat.zero_le _) hv).trans (hnorm.2.2.trans hct)
        rcases compRule_point_le ridx hridx_lt u hridx_opt k hband (a v) (hvalid v hv) (hstrong v hv) ⟨hvb, hvj, hvt⟩ with
          ⟨hk0, hx28, hle28⟩ | ⟨m, hmpos, hord, hle4⟩
        · have hl12 : 6 ≤ l12 v := order12_28_3_1 hlayers12 (i := v) (by rw [hx28]) (by rw [hx28])
          exact (hprice12_28 v hv hk0 hx28 hl12).trans hle28
        · have hnotin : v ∉ z := Finset.disjoint_right.mp hdisj hv
          have hl4 : m ≤ l4 v := compOrder4Check_sound hlayers4 hz4 hk hnotin (hpos4 v hv) hord
          exact (hprice4 v hv m hmpos hl4).trans hle4
      have hsum := Finset.sum_le_sum hpt
      rw [← hdebt]
      unfold compRuleDebt
      cases hbD : u.byDegree
      · simp only [hbD, Bool.false_eq_true, ↓reduceIte] at hsum ⊢
        rw [← Finset.mul_sum] at hsum
        exact hsum.trans (Nat.mul_le_mul_left _ hnorm.2.2)
      · simp only [hbD, ↓reduceIte] at hsum ⊢
        rw [← Finset.mul_sum] at hsum
        exact hsum.trans (Nat.mul_le_mul_left _ hnorm.1)

end Koala6974.Left2276Companion
