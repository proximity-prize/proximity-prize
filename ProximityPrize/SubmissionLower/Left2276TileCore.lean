import ProximityPrize.SubmissionLower.Left2276Alloc

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

/-!
# LeftBank 2256-2276 Fast Compact 1D Tile Checker (`band_of_rows_2276`)

Certifies each of the `55` bands in `PointTable2276` using:
1. Factored single-pass `Ray5` (`rayT5`/`rayO5`, `evalCone`, `ratioPair5`, `ratioOK5`), eliminating
   all 32-sublist `ambientMix`/`tiltF` evaluations in `.p4`, `.shared`, and `.gate` tiles via
   `Low6969GateBilinear.tiltedPair_formula`.
2. Pure-`Nat` `order4CheckF` (`Nat.ble`), `rateFits12B`, `nonGatePrice2276Fast`, and `sharedPrice2276Fast`.
3. Compact 1D `b`-tiles (`Method2276.p4` via `nonGatePrice2276_mono_b` + `order4Check_mono`) and
   split-friendly `band_of_rows_split_2276`.
-/

namespace Koala6974.Left2276TileCore

open K1_13 (Shape InBox chart)
open K1_13_8 (Valid)
open Low6969Prices (taylorLength tiltedFits tiltedSurface bentLift)
open Low6969RetainedCut (chamberHull)
open Low6969SharedPrice (Surface Rate surfaceScale coord expression)
open Low6969GateCell (Gt)
open Low6969GateBilinear (TP OP Nt No tpOf opOf tiltedPair_formula)
open Height2307PointFastPrice (mixF mixF_eq)
open Koala6974.Left2276Base (primaryBox4 primaryBox12)
open Koala6974.Left2276Lower (lowerCap2276)
open Koala6974.Left2276Shared.Slope12 (slope12 deficit12 RateFits12)
open Koala6974.Left2276Prices (residualBoxGen continuedCapGen surfaceCapGen
  physicalPriceGen nonGatePrice2276 sharedPrice2276)
open Koala6974.Left2276Bands (Band2276 start2276 reserve2276 budget2276 allowance2276
  fullCap2276 allowance_mono_b_2276)
open Koala6974.Left2276OrderTable (order4Thresholds order4Check order4Check_mono)
open Koala6974.Left2276Companion (ceilDivF ceilDivF_eq tiltedFitsB tiltedFitsB_iff
  surfaceNumerator32GenF surfaceNumerator32GenF_eq auxCapGenF auxCapGenF_eq
  additiveBaseGenF additiveBaseGenF_eq preciseFee1CGenF preciseFee1CGenF_eq
  nonGatePrice2276_mono_b compDebt2276)
open Koala6974.Left2276GateCore (inBoxG tfBool rayT2276 rayO2276 ratioStep ratioPair ratioOK quote2276)
open Koala6974.Left2276GateSpecs (gateGt gateIs4 gateMatch gateQuote)
open Koala6974.Left2276Alloc (residual2276 Quote2276 PointTable2276)

/-! ### 1. Fast `Nat.ble` Order Checker (`order4CheckF`) -/

def order4CheckF (k : Band2276) (b j m : ℕ) : Bool :=
  Nat.ble m 1 || (order4Thresholds k).any (fun p => Nat.ble m p.m && Nat.ble p.b b && Nat.ble p.j j)

theorem order4CheckF_eq (k : Band2276) (b j m : ℕ) :
    order4CheckF k b j m = order4Check k b j m := by
  unfold order4CheckF order4Check
  have h1 : Nat.ble m 1 = decide (m ≤ 1) := by
    cases e : Nat.ble m 1
    · symm; exact decide_eq_false (by intro h; have := Nat.ble_eq.mpr h; rw [e] at this; cases this)
    · symm; exact decide_eq_true (Nat.ble_eq.mp e)
  have h2 : (fun p : Height2307Orders.Threshold => Nat.ble m p.m && Nat.ble p.b b && Nat.ble p.j j) =
      (fun p : Height2307Orders.Threshold => decide (m ≤ p.m ∧ p.b ≤ b ∧ p.j ≤ j)) := by
    funext p
    by_cases h : m ≤ p.m ∧ p.b ≤ b ∧ p.j ≤ j
    · rw [decide_eq_true h, Nat.ble_eq.mpr h.1, Nat.ble_eq.mpr h.2.1, Nat.ble_eq.mpr h.2.2]; rfl
    · rw [decide_eq_false h]
      cases e1 : Nat.ble m p.m <;> cases e2 : Nat.ble p.b b <;> cases e3 : Nat.ble p.j j <;> try rfl
      exact absurd ⟨Nat.ble_eq.mp e1, Nat.ble_eq.mp e2, Nat.ble_eq.mp e3⟩ h
  rw [h1, h2]

/-! ### 2. Factored Single-Pass `Ray5` Engine (Shared by Tilted Surface, Shared Rates, and Gates) -/

structure Ray5 where
  r01 : ℤ
  r02 : ℤ
  r11 : ℤ
  r12 : ℤ
  r22 : ℤ

def Ray5.matches (r : Ray5) (M : Fin 3 → Fin 3 → ℤ) : Prop :=
  M 0 0 = 0 ∧
  M 0 1 = r.r01 ∧ M 1 0 = r.r01 ∧
  M 0 2 = r.r02 ∧ M 2 0 = r.r02 ∧
  M 1 1 = r.r11 ∧
  M 1 2 = r.r12 ∧ M 2 1 = r.r12 ∧
  M 2 2 = r.r22

def Ray5.evalCone (r : Ray5) (x y : Shape) : ℤ :=
  let c1 : ℤ := (x.b : ℤ) - x.j
  let c2 : ℤ := (x.j : ℤ) - 3 * x.t
  let c3 : ℤ := x.t
  let d1 : ℤ := (y.b : ℤ) - y.j
  let d2 : ℤ := (y.j : ℤ) - 3 * y.t
  let d3 : ℤ := y.t
  (c1 * d2 + c2 * d1) * r.r01 + (c1 * d3 + c3 * d1) * r.r02 +
    c2 * d2 * r.r11 + (c2 * d3 + c3 * d2) * r.r12 + c3 * d3 * r.r22

def rayT5_of (P : TP) : Ray5 :=
  let B1 := P.B1
  let J2 := P.J2
  let t := P.t
  let k := P.k
  let h1 := P.h1
  let h2 := P.h2
  let S := h1 * (k + 1) + k * (h2 + k + 1)
  let Q := (h1 - 1) * (h2 - 1)
  let D := 2 * (1 + h2 - h1 * h2 + 2 * k)
  let E := k * (h1 + h2)
  { r01 := 960 * (4 + (J2 - t) * D + J2 * h1 + (2 * t - J2) * E + t * (2 * J2 - 3 * t) * S)
    r02 := 960 * (12 + 4 * Q + J2 * (2 * D + 3 * h1 - E) + J2 * J2 * S)
    r11 := 480 * (6 - 2 * Q + (2 * B1 + J2 - 2 * t) * D + (2 * B1 + J2) * h1 +
      (4 * t - 2 * B1 - J2) * E + t * (4 * B1 + 2 * J2 - 5 * t) * S)
    r12 := 480 * (18 - 2 * Q + (4 * B1 + 3 * J2 - 4 * t) * D + (6 * B1 + 3 * J2) * h1 +
      (8 * t - 2 * B1 - 3 * J2) * E + (4 * B1 * J2 - J2 * J2 + 8 * J2 * t - 12 * t * t) * S)
    r22 := 480 * (54 + 10 * Q + (12 * B1 + 5 * J2) * D + (18 * B1 + 9 * J2) * h1 -
      (6 * B1 + J2) * E + J2 * (12 * B1 + J2) * S) }

theorem rayT5_of_matches (P : TP) : (rayT5_of P).matches P.ray := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [rayT5_of, TP.ray, TP.cone, TP.eval, Nt, Fin.reduceEq, ↓reduceIte]
    ring

theorem rayT5_of_evalCone (P : TP) (x y : Shape) :
    (rayT5_of P).evalCone x y = Nt P.B1 P.J2 P.t P.k P.h1 P.h2 x.b x.j x.t y.b y.j y.t := by
  unfold Ray5.evalCone rayT5_of Nt
  ring

def rayO5_of (P : OP) : Ray5 :=
  let z1 := P.z1; let z2 := P.z2; let z3 := P.z3
  let w1 := P.w1; let w2 := P.w2; let w3 := P.w3
  let a := z3 * w2 + z2 * w3
  let b := z3 * w3
  let c := z2 * w2
  let d := z2 * w1 + z1 * w2
  { r01 := 16 * (a - 3 * b)
    r02 := 16 * c
    r11 := 8 * (2 * (z3 * w1 + z1 * w3) + a - 5 * b)
    r12 := 8 * (2 * d - c + 4 * a - 12 * b)
    r22 := 8 * (6 * d + c) }

theorem rayO5_of_matches (P : OP) : (rayO5_of P).matches P.ray := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [rayO5_of, OP.ray, OP.cone, No, Fin.reduceEq, ↓reduceIte]
    ring

def rayT5 (x : Shape) : Ray5 :=
  rayT5_of (tpOf x 133375 (bentLift 133375 x).2 (bentLift 133376 x).2)

def rayO5 (x : Shape) : Ray5 :=
  rayO5_of (opOf (chart 133380 x.chamber) (chart 133381 x.chamber))

theorem rayT5_matches (x : Shape) : (rayT5 x).matches (rayT2276 x) :=
  rayT5_of_matches _

theorem rayO5_matches (x : Shape) : (rayO5 x).matches (rayO2276 x) :=
  rayO5_of_matches _

private theorem chamber_eq_of_tiltedFits {x : Shape} (ht : tiltedFits x) : x.chamber = x := by
  obtain ⟨h1, h2⟩ := ht
  rcases x with ⟨b, j, t⟩
  dsimp only [K1_13.Shape.chamber] at h1 h2 ⊢
  congr 1; omega

theorem rayT5_evalCone_tiltedSurface {x : Shape} (ht : tiltedFits x) (q : Shape) :
    ((rayT5 x).evalCone x q).toNat = tiltedSurface x.chamber q := by
  rw [chamber_eq_of_tiltedFits ht]
  have hb : x.j + 1 ≤ x.b := ht.2
  have hj : 2 ≤ x.j := by have := ht.1; omega
  have hpair := tiltedPair_formula x x q hb hj 133375 (bentLift 133375 x).2 (bentLift 133376 x).2
    (by decide) rfl rfl
  change _ = Low6969Gate.tiltedPair x x q
  rw [hpair]
  unfold rayT5
  rw [rayT5_of_evalCone]
  rfl

/-! ### 3. Fast `nonGatePrice2276Fast`, `physicalPriceGenFast`, `sharedPrice2276Fast`, `rateFits12B` -/

def bestSurfaceCapGenFast (x q : Shape) : ℕ :=
  let s0 := ceilDivF (surfaceNumerator32GenF x.chamber q) 32
  if tiltedFitsB x then
    min s0 (ceilDivF ((rayT5 x).evalCone x q).toNat 1920)
  else s0

theorem bestSurfaceCapGenFast_eq (x q : Shape) :
    bestSurfaceCapGenFast x q = Koala6974.Left2276Prices.bestSurfaceCapGen x q := by
  unfold bestSurfaceCapGenFast Koala6974.Left2276Prices.bestSurfaceCapGen
  simp only [surfaceNumerator32GenF_eq, ceilDivF_eq]
  by_cases ht : tiltedFits x
  · rw [ite_eq_left ht, ite_eq_left ((tiltedFitsB_iff x).mpr ht), rayT5_evalCone_tiltedSurface ht]
  · have hb : tiltedFitsB x = false := by
      cases e : tiltedFitsB x
      · rfl
      · exact absurd ((tiltedFitsB_iff x).mp e) ht
    rw [ite_eq_right ht, hb]; simp

def physicalPriceGenFast (x q : Shape) (l : ℕ) : ℕ :=
  ceilDivF (bestSurfaceCapGenFast x q + continuedCapGen x q) l +
    surfaceCapGen x q + auxCapGenF x q l

theorem physicalPriceGenFast_eq (x q : Shape) (l : ℕ) :
    physicalPriceGenFast x q l = physicalPriceGen x q l := by
  unfold physicalPriceGenFast physicalPriceGen
  rw [bestSurfaceCapGenFast_eq, auxCapGenF_eq, ceilDivF_eq]

def bestContractedSurfaceCapGenFast (x h q : Shape) (l : ℕ) : ℕ :=
  let qh := chamberHull (residualBoxGen q h l)
  let s0 := ceilDivF (surfaceNumerator32GenF x.chamber q) 32
  let s1 := if 0 < qh.t then min s0 (ceilDivF (surfaceNumerator32GenF x.chamber qh) 32) else s0
  if tiltedFitsB x then
    let r := rayT5 x
    let s2 := min s1 (ceilDivF (r.evalCone x q).toNat 1920)
    if 0 < qh.t then min s2 (ceilDivF (r.evalCone x qh).toNat 1920) else s2
  else s1

theorem bestContractedSurfaceCapGenFast_eq (x h q : Shape) (l : ℕ) :
    bestContractedSurfaceCapGenFast x h q l =
      Koala6974.Left2276Prices.bestContractedSurfaceCapGen x h q l := by
  unfold bestContractedSurfaceCapGenFast Koala6974.Left2276Prices.bestContractedSurfaceCapGen
  simp only [surfaceNumerator32GenF_eq, ceilDivF_eq]
  by_cases ht : tiltedFits x
  · rw [ite_eq_left ht, ite_eq_left ((tiltedFitsB_iff x).mpr ht)]
    rw [rayT5_evalCone_tiltedSurface ht, rayT5_evalCone_tiltedSurface ht]
  · have hb : tiltedFitsB x = false := by
      cases e : tiltedFitsB x
      · rfl
      · exact absurd ((tiltedFitsB_iff x).mp e) ht
    rw [ite_eq_right ht, hb]; simp

def nonGatePrice2276Fast (x h q : Shape) (l : ℕ) : ℕ :=
  ceilDivF (bestContractedSurfaceCapGenFast x h q l + continuedCapGen x q) l +
    surfaceCapGen x q + auxCapGenF x q l

theorem nonGatePrice2276Fast_eq (x h q : Shape) (l : ℕ) :
    nonGatePrice2276Fast x h q l = nonGatePrice2276 x h q l := by
  unfold nonGatePrice2276Fast nonGatePrice2276
  rw [bestContractedSurfaceCapGenFast_eq, auxCapGenF_eq, ceilDivF_eq]

def sharedPrice2276Fast (x : Shape) (l : ℕ) (u : Rate) : ℕ :=
  ceilDivF (physicalPriceGenFast x primaryBox4 l + u.split * additiveBaseGenF x primaryBox4 l +
    u.split * u.amount + 1) (u.split + 1) + preciseFee1CGenF x primaryBox4 primaryBox12 l

theorem sharedPrice2276Fast_eq (x : Shape) (l : ℕ) (u : Rate) :
    sharedPrice2276Fast x l u = sharedPrice2276 x l u := by
  unfold sharedPrice2276Fast sharedPrice2276
  rw [physicalPriceGenFast_eq, additiveBaseGenF_eq, preciseFee1CGenF_eq, ceilDivF_eq]

def weightsFast (kind : Surface) (f : Shape) : Shape :=
  match kind with
  | .ordinary =>
    let p := f.chamber
    let c1 := chart (taylorLength + 1) p
    let c2 := chart (taylorLength + 2) p
    let b := mixF p ⟨1, 0, 0⟩ c1 c2
    let j := mixF p ⟨1, 1, 0⟩ c1 c2 - b
    let t := mixF p ⟨3, 3, 1⟩ c1 c2 - 3 * (b + j)
    ⟨b, j, t⟩
  | .tilted =>
    let r := rayT5 f
    let b := (r.evalCone f ⟨1, 0, 0⟩).toNat
    let j := (r.evalCone f ⟨1, 1, 0⟩).toNat - b
    let t := (r.evalCone f ⟨3, 3, 1⟩).toNat - 3 * (b + j)
    ⟨b, j, t⟩

theorem weightsFast_eq (kind : Surface) (f : Shape) (ht : kind = .tilted → tiltedFits f) :
    weightsFast kind f = Low6969SharedPrice.weights kind f := by
  cases kind with
  | ordinary =>
    simp only [weightsFast, Low6969SharedPrice.weights, Low6969SharedPrice.surface, mixF_eq]
  | tilted =>
    have htf := ht rfl
    simp only [weightsFast, Low6969SharedPrice.weights, Low6969SharedPrice.surface,
      rayT5_evalCone_tiltedSurface htf]

def rateFits12B (f : Shape) (u : Rate) : Bool :=
  if (match u.kind with | .ordinary => true | .tilted => tiltedFitsB f) then
    let p := coord slope12 u.pivot
    let q := coord f u.pivot
    if Nat.blt 0 u.split && Nat.blt (u.split * p) q &&
      Nat.ble (p * f.b) (q * slope12.b) &&
      Nat.ble (p * f.j) (q * slope12.j) &&
      Nat.ble (p * f.t) (q * slope12.t) then
      let w := weightsFast u.kind f
      let target := 3 * surfaceScale u.kind * u.amount
      Nat.ble (expression w slope12 false u.topIndex) target &&
      Nat.ble (expression w slope12 true u.topIndex) target &&
      Nat.ble (expression w (deficit12 q p f) false u.topIndex) (target * (q - u.split * p)) &&
      Nat.ble (expression w (deficit12 q p f) true u.topIndex) (target * (q - u.split * p))
    else false
  else false

theorem rateFits12B_sound {f : Shape} {u : Rate} (h : rateFits12B f u = true) :
    RateFits12 f u := by
  unfold rateFits12B at h
  by_cases htilt : (match u.kind with | .ordinary => true | .tilted => tiltedFitsB f) = true
  · rw [ite_eq_left htilt] at h
    have htf : u.kind = .tilted → tiltedFits f := by
      intro hk; rw [hk] at htilt; exact (tiltedFitsB_iff f).mp htilt
    set p := coord slope12 u.pivot
    set q := coord f u.pivot
    by_cases hpre : (Nat.blt 0 u.split && Nat.blt (u.split * p) q &&
        Nat.ble (p * f.b) (q * slope12.b) &&
        Nat.ble (p * f.j) (q * slope12.j) &&
        Nat.ble (p * f.t) (q * slope12.t)) = true
    · rw [ite_eq_left hpre] at h
      simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hpre h
      obtain ⟨⟨⟨⟨hs0, hsp⟩, hcb⟩, hcj⟩, hct⟩ := hpre
      obtain ⟨⟨⟨he0, he1⟩, hd0⟩, hd1⟩ := h
      unfold RateFits12
      dsimp only
      rw [← weightsFast_eq u.kind f htf]
      refine ⟨htf, hs0, hsp, ?_, ?_, ?_⟩
      · intro i; fin_cases i
        · exact hcb
        · exact hcj
        · exact hct
      · intro b; cases b
        · exact he0
        · exact he1
      · intro b; cases b
        · exact hd0
        · exact hd1
    · rw [ite_eq_right hpre] at h; cases h
  · rw [ite_eq_right htilt] at h; cases h

/-! ### 4. Fast Single-Pass Gate Evaluator (`gateEvalF`) -/

def ratioPair5 (r : Ray5) (G : Gt) : ℕ × ℕ :=
  let s1 := ratioStep (0, 1) r.r01 (G.m01 : ℤ)
  let s2 := ratioStep s1 r.r02 (G.m02 : ℤ)
  let s3 := ratioStep s2 r.r11 (G.m11 : ℤ)
  let s4 := ratioStep s3 r.r12 (G.m12 : ℤ)
  ratioStep s4 r.r22 (G.m22 : ℤ)

private theorem ratioStep_zero_left (acc : ℕ × ℕ) (b : ℤ) : ratioStep acc 0 b = acc := by
  unfold ratioStep
  split_ifs <;> first | rfl | omega

theorem ratioPair5_eq {r : Ray5} {M : Fin 3 → Fin 3 → ℤ} (hm : r.matches M) (G : Gt) :
    ratioPair5 r G = ratioPair M (Low6969GateCell.Gt.mat G) := by
  rcases hm with ⟨h00, h01, _, h02, _, h11, h12, _, h22⟩
  unfold ratioPair5 ratioPair
  have gm01 : Low6969GateCell.Gt.mat G 0 1 = (G.m01 : ℤ) := rfl
  have gm02 : Low6969GateCell.Gt.mat G 0 2 = (G.m02 : ℤ) := rfl
  have gm11 : Low6969GateCell.Gt.mat G 1 1 = (G.m11 : ℤ) := rfl
  have gm12 : Low6969GateCell.Gt.mat G 1 2 = (G.m12 : ℤ) := rfl
  have gm22 : Low6969GateCell.Gt.mat G 2 2 = (G.m22 : ℤ) := rfl
  rw [h00, h01, h02, h11, h12, h22, gm01, gm02, gm11, gm12, gm22, ratioStep_zero_left]

def ratioOK5 (r : Ray5) (G : Gt) (p : ℕ × ℕ) : Bool :=
  let num : ℤ := p.1
  let den : ℤ := p.2
  decide (den * r.r01 ≤ num * (G.m01 : ℤ)) &&
  decide (den * r.r02 ≤ num * (G.m02 : ℤ)) &&
  decide (den * r.r11 ≤ num * (G.m11 : ℤ)) &&
  decide (den * r.r12 ≤ num * (G.m12 : ℤ)) &&
  decide (den * r.r22 ≤ num * (G.m22 : ℤ))

theorem ratioOK5_eq {r : Ray5} {M : Fin 3 → Fin 3 → ℤ} (hm : r.matches M) (G : Gt) :
    ratioOK5 r G (ratioPair5 r G) = ratioOK M (Low6969GateCell.Gt.mat G) := by
  have hp := ratioPair5_eq hm G
  rcases hm with ⟨h00, h01, h10, h02, h20, h11, h12, h21, h22⟩
  unfold ratioOK5 ratioOK
  rw [hp]
  dsimp only
  have gm00 : Low6969GateCell.Gt.mat G 0 0 = (G.m00 : ℤ) := rfl
  have gm01 : Low6969GateCell.Gt.mat G 0 1 = (G.m01 : ℤ) := rfl
  have gm10 : Low6969GateCell.Gt.mat G 1 0 = (G.m01 : ℤ) := rfl
  have gm02 : Low6969GateCell.Gt.mat G 0 2 = (G.m02 : ℤ) := rfl
  have gm20 : Low6969GateCell.Gt.mat G 2 0 = (G.m02 : ℤ) := rfl
  have gm11 : Low6969GateCell.Gt.mat G 1 1 = (G.m11 : ℤ) := rfl
  have gm12 : Low6969GateCell.Gt.mat G 1 2 = (G.m12 : ℤ) := rfl
  have gm21 : Low6969GateCell.Gt.mat G 2 1 = (G.m12 : ℤ) := rfl
  have gm22 : Low6969GateCell.Gt.mat G 2 2 = (G.m22 : ℤ) := rfl
  rw [h00, h01, h10, h02, h20, h11, h12, h21, h22,
    gm00, gm01, gm10, gm02, gm20, gm11, gm12, gm21, gm22]
  have h00_le : ((ratioPair M (Low6969GateCell.Gt.mat G)).2 : ℤ) * 0 ≤
      ((ratioPair M (Low6969GateCell.Gt.mat G)).1 : ℤ) * (G.m00 : ℤ) := by
    rw [mul_zero]
    exact mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  rw [decide_eq_true h00_le]
  cases decide (((ratioPair M (Low6969GateCell.Gt.mat G)).2 : ℤ) * r.r01 ≤ ((ratioPair M (Low6969GateCell.Gt.mat G)).1 : ℤ) * (G.m01 : ℤ)) <;>
  cases decide (((ratioPair M (Low6969GateCell.Gt.mat G)).2 : ℤ) * r.r02 ≤ ((ratioPair M (Low6969GateCell.Gt.mat G)).1 : ℤ) * (G.m02 : ℤ)) <;>
  cases decide (((ratioPair M (Low6969GateCell.Gt.mat G)).2 : ℤ) * r.r11 ≤ ((ratioPair M (Low6969GateCell.Gt.mat G)).1 : ℤ) * (G.m11 : ℤ)) <;>
  cases decide (((ratioPair M (Low6969GateCell.Gt.mat G)).2 : ℤ) * r.r12 ≤ ((ratioPair M (Low6969GateCell.Gt.mat G)).1 : ℤ) * (G.m12 : ℤ)) <;>
  cases decide (((ratioPair M (Low6969GateCell.Gt.mat G)).2 : ℤ) * r.r22 ≤ ((ratioPair M (Low6969GateCell.Gt.mat G)).1 : ℤ) * (G.m22 : ℤ)) <;>
  rfl

def gateEvalF (pid : ℕ) (x : Shape) (l : ℕ) : Option ℕ :=
  if Nat.blt pid 43 then
    let G := gateGt pid
    if inBoxG G x && (G.lift || tfBool x) then
      let r := if G.lift then rayO5 x else rayT5 x
      let p := ratioPair5 r G
      if ratioOK5 r G p then
        some (additiveBaseGenF x primaryBox4 l +
          preciseFee1CGenF x primaryBox4 (if gateIs4 pid then primaryBox4 else primaryBox12) l +
          ceilDivF (p.1 * G.A) p.2)
      else none
    else none
  else none

theorem gateEvalF_sound {pid : ℕ} {x : Shape} {l fee : ℕ}
    (h : gateEvalF pid x l = some fee) :
    gateMatch pid x = true ∧ fee = gateQuote pid x l := by
  unfold gateEvalF at h
  by_cases hpid : Nat.blt pid 43 = true
  · rw [ite_eq_left hpid] at h
    dsimp only at h
    set G := gateGt pid
    by_cases hbox : (inBoxG G x && (G.lift || tfBool x)) = true
    · rw [ite_eq_left hbox] at h
      have hmat : (if G.lift then rayO5 x else rayT5 x).matches
          (if G.lift then rayO2276 x else rayT2276 x) := by
        cases G.lift
        · simpa using rayT5_matches x
        · simpa using rayO5_matches x
      by_cases hrat : ratioOK5 (if G.lift then rayO5 x else rayT5 x) G
          (ratioPair5 (if G.lift then rayO5 x else rayT5 x) G) = true
      · rw [ite_eq_left hrat] at h
        injection h with hfee
        have hpid' : pid < 43 := Nat.blt_eq.mp hpid
        have hrat' : ratioOK (if G.lift then rayO2276 x else rayT2276 x) (Low6969GateCell.Gt.mat G) = true := by
          rw [← ratioOK5_eq hmat G]; exact hrat
        have hp' : ratioPair5 (if G.lift then rayO5 x else rayT5 x) G =
            ratioPair (if G.lift then rayO2276 x else rayT2276 x) (Low6969GateCell.Gt.mat G) :=
          ratioPair5_eq hmat G
        constructor
        · unfold gateMatch
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          simp only [Bool.and_eq_true] at hbox
          exact ⟨⟨⟨hpid', hbox.1⟩, hbox.2⟩, hrat'⟩
        · rw [← hfee]
          unfold gateQuote quote2276
          rw [additiveBaseGenF_eq, preciseFee1CGenF_eq, ceilDivF_eq, hp']
      · rw [ite_eq_right hrat] at h; cases h
    · rw [ite_eq_right hbox] at h; cases h
  · rw [ite_eq_right hpid] at h; cases h

/-! ### 5. Compact 1D Tile Checker (`tileOK2276`, `rowOK2276`, `band_of_rows_split_2276`) -/

inductive Method2276
  | p4
  | shared (u : Rate)
  | gate (pid : ℕ)
  | p12

structure Tile2276 where
  lo : ℕ
  hi : ℕ
  m : ℕ
  how : Method2276
  debt : Option ℕ := none

structure Row2276 where
  j : ℕ
  t : ℕ
  tiles : List Tile2276

def roomOK2276 (k : Band2276) (lo hi j t fee : ℕ) (debt : Option ℕ) : Bool :=
  match debt with
  | none => Nat.ble fee (allowance2276 k ((start2276 k).t + t) lo j t)
  | some d =>
    Nat.beq lo hi &&
    match compDebt2276 k (residual2276 k ⟨hi, j, t⟩) with
    | none => false
    | some d' =>
      Nat.beq d' d &&
      Nat.ble (fee + d + reserve2276 k + lowerCap2276 ((start2276 k).t + t)) budget2276

def tileOK2276 (k : Band2276) (j t : ℕ) (tl : Tile2276) : Bool :=
  if Nat.blt 0 tl.m && Nat.ble tl.lo tl.hi && order4CheckF k tl.lo j tl.m then
    let y : Shape := ⟨tl.hi, j, t⟩
    match tl.how with
    | .p4 =>
      (Nat.ble tl.hi j || Nat.ble (j + 1) tl.lo || Nat.blt j (3 * t + 3)) &&
      roomOK2276 k tl.lo tl.hi j t (nonGatePrice2276Fast y (start2276 k) primaryBox4 tl.m) tl.debt
    | .shared u =>
      Nat.beq tl.lo tl.hi && rateFits12B y u &&
      roomOK2276 k tl.lo tl.hi j t (sharedPrice2276Fast y tl.m u) tl.debt
    | .gate pid =>
      if Nat.beq tl.lo tl.hi then
        match gateEvalF pid y tl.m with
        | none => false
        | some fee => roomOK2276 k tl.lo tl.hi j t fee tl.debt
      else false
    | .p12 =>
      Nat.beq tl.lo tl.hi && Nat.beq k.val 0 && Nat.ble 18 tl.hi && Nat.ble 50 j &&
      roomOK2276 k tl.lo tl.hi j t (physicalPriceGenFast y primaryBox12 129) tl.debt
  else false

def tilesSpan2276 (cur hi : ℕ) : List Tile2276 → Bool
  | [] => Nat.blt hi cur
  | tl :: rest => Nat.ble tl.lo cur && Nat.ble cur tl.hi && tilesSpan2276 (tl.hi + 1) hi rest

def rowOK2276 (k : Band2276) (r : Row2276) : Bool :=
  let bmax := 146 - (start2276 k).b
  let blo := max r.t ((r.j - r.t + 1) / 2)
  tilesSpan2276 blo bmax r.tiles && r.tiles.all (tileOK2276 k r.j r.t)

private theorem tilesSpan2276_mem {cur hi b : ℕ} {ts : List Tile2276}
    (hspan : tilesSpan2276 cur hi ts = true) (hlo : cur ≤ b) (hhi : b ≤ hi) :
    ∃ tl ∈ ts, tl.lo ≤ b ∧ b ≤ tl.hi := by
  induction ts generalizing cur with
  | nil =>
    simp only [tilesSpan2276, Nat.blt_eq] at hspan
    omega
  | cons tl rest ih =>
    simp only [tilesSpan2276, Bool.and_eq_true, Nat.ble_eq] at hspan
    by_cases hle : b ≤ tl.hi
    · exact ⟨tl, List.mem_cons_self, hspan.1.1.trans hlo, hle⟩
    · obtain ⟨tl', hmem, h1, h2⟩ := ih hspan.2 (by omega)
      exact ⟨tl', List.mem_cons_of_mem _ hmem, h1, h2⟩

private theorem roomOK2276_sound {k : Band2276} {b lo hi j t fee : ℕ} {debt : Option ℕ}
    (hlo : lo ≤ b) (hhi : b ≤ hi) (h : roomOK2276 k lo hi j t fee debt = true) :
    fee ≤ allowance2276 k ((start2276 k).t + t) b j t ∨
      ∃ d, compDebt2276 k (residual2276 k ⟨b, j, t⟩) = some d ∧
        fee + d + reserve2276 k + lowerCap2276 ((start2276 k).t + t) ≤ budget2276 := by
  unfold roomOK2276 at h
  cases debt with
  | none =>
    left
    exact (Nat.ble_eq.mp h).trans (allowance_mono_b_2276 k hlo)
  | some d =>
    simp only [Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨heq, hmatch⟩ := h
    have hbe : b = hi := by omega
    subst hbe
    cases hcd : compDebt2276 k (residual2276 k ⟨b, j, t⟩) with
    | none => rw [hcd] at hmatch; cases hmatch
    | some d' =>
      rw [hcd] at hmatch
      simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hmatch
      right
      exact ⟨d, by rw [hmatch.1], hmatch.2⟩

theorem tile_point_sound {k : Band2276} {b j t : ℕ} {tl : Tile2276}
    (ht : 1 ≤ t) (hj : 3 * t ≤ j) (hlo : tl.lo ≤ b) (hhi : b ≤ tl.hi)
    (hok : tileOK2276 k j t tl = true) :
    ∃ m fee, 0 < m ∧ order4Check k b j m = true ∧ Quote2276 k ⟨b, j, t⟩ m fee ∧
      (fee ≤ allowance2276 k ((start2276 k).t + t) b j t ∨
        ∃ d, compDebt2276 k (residual2276 k ⟨b, j, t⟩) = some d ∧
          fee + d + reserve2276 k + lowerCap2276 ((start2276 k).t + t) ≤ budget2276) := by
  unfold tileOK2276 at hok
  split at hok
  · rename_i hpre
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hpre
    obtain ⟨⟨hmpos, _⟩, hord⟩ := hpre
    rw [order4CheckF_eq] at hord
    have hordb := order4Check_mono k hlo hord
    cases hhow : tl.how with
    | p4 =>
      rw [hhow] at hok
      simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq] at hok
      obtain ⟨hstep, hroom⟩ := hok
      refine ⟨tl.m, nonGatePrice2276Fast ⟨tl.hi, j, t⟩ (start2276 k) primaryBox4 tl.m,
        hmpos, hordb, Or.inl ?_, roomOK2276_sound hlo hhi hroom⟩
      rw [nonGatePrice2276Fast_eq]
      exact nonGatePrice2276_mono_b (start2276 k) tl.m hhi ht hj
        (by rcases hstep with (h1 | h2) | h3
            · exact Or.inl h1
            · exact Or.inr (Or.inl (h2.trans hlo))
            · exact Or.inr (Or.inr h3))
    | shared u =>
      rw [hhow] at hok
      simp only [Bool.and_eq_true, Nat.beq_eq] at hok
      obtain ⟨⟨heq, hfit⟩, hroom⟩ := hok
      have hbe : b = tl.hi := by omega
      subst hbe
      refine ⟨tl.m, sharedPrice2276Fast ⟨tl.hi, j, t⟩ tl.m u, hmpos, hordb,
        Or.inr (Or.inl ⟨u, rateFits12B_sound hfit, ?_⟩), roomOK2276_sound hlo hhi hroom⟩
      rw [sharedPrice2276Fast_eq]
    | gate pid =>
      rw [hhow] at hok
      dsimp only at hok
      split at hok
      · rename_i heq
        have heq' : tl.lo = tl.hi := Nat.beq_eq.mp heq
        have hbe : b = tl.hi := by omega
        subst hbe
        cases hge : gateEvalF pid ⟨tl.hi, j, t⟩ tl.m with
        | none => rw [hge] at hok; cases hok
        | some fee =>
          rw [hge] at hok
          obtain ⟨hgm, hfq⟩ := gateEvalF_sound hge
          refine ⟨tl.m, fee, hmpos, hordb,
            Or.inr (Or.inr (Or.inl ⟨pid, hgm, hfq.symm.le⟩)), roomOK2276_sound hlo hhi hok⟩
      · cases hok
    | p12 =>
      rw [hhow] at hok
      simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hok
      obtain ⟨⟨⟨⟨heq, hk0⟩, hb18⟩, hj50⟩, hroom⟩ := hok
      have hbe : b = tl.hi := by omega
      subst hbe
      refine ⟨tl.m, physicalPriceGenFast ⟨tl.hi, j, t⟩ primaryBox12 129, hmpos, hordb,
        Or.inr (Or.inr (Or.inr ⟨hk0, hb18, hj50, ?_⟩)), roomOK2276_sound hlo hhi hroom⟩
      rw [physicalPriceGenFast_eq]
  · cases hok

def bandCov2276 (k : Band2276) (rows : List Row2276) : Bool :=
  let jmax := 61 - (start2276 k).j
  let tmax := 16 - (start2276 k).t
  let bmax := 146 - (start2276 k).b
  (List.range tmax).all fun t0 =>
    let t := t0 + 1
    if jmax < 3 * t then true
    else (List.range (jmax + 1 - 3 * t)).all fun j0 =>
      let j := 3 * t + j0
      let blo := max t ((j - t + 1) / 2)
      if bmax < blo then true
      else rows.any (fun r => Nat.beq r.j j && Nat.beq r.t t)

def bandOK2276 (k : Band2276) (rows : List Row2276) : Bool :=
  rows.all (rowOK2276 k) && bandCov2276 k rows

theorem rows_all_append {k : Band2276} {a b : List Row2276}
    (ha : a.all (rowOK2276 k) = true) (hb : b.all (rowOK2276 k) = true) :
    (a ++ b).all (rowOK2276 k) = true := by
  simp [List.all_append, ha, hb]

theorem band_of_rows_split_2276 (k : Band2276) (rows : List Row2276)
    (hrows_ok : rows.all (rowOK2276 k) = true)
    (hcov : bandCov2276 k rows = true) :
    ∀ x : Shape, Valid x → x.j ≤ 2 * x.b + x.t →
      InBox ((start2276 k).plus x) (fullCap2276 16) →
      ∃ m fee, 0 < m ∧ order4Check k x.b x.j m = true ∧ Quote2276 k x m fee ∧
        (fee ≤ allowance2276 k ((start2276 k).t + x.t) x.b x.j x.t ∨
          ∃ d, compDebt2276 k (residual2276 k x) = some d ∧
            fee + d + reserve2276 k + lowerCap2276 ((start2276 k).t + x.t) ≤ budget2276) := by
  intro x hvx hxs hbox
  unfold bandCov2276 at hcov
  have hbm : x.b ≤ 146 - (start2276 k).b := by have := hbox.1; change (start2276 k).b + x.b ≤ 146 at this; omega
  have hjm : x.j ≤ 61 - (start2276 k).j := by have := hbox.2.1; change (start2276 k).j + x.j ≤ 61 at this; omega
  have htm : x.t ≤ 16 - (start2276 k).t := by have := hbox.2.2; change (start2276 k).t + x.t ≤ 16 at this; omega
  have ht1 : 1 ≤ x.t := hvx.1
  have hj3 : 3 * x.t ≤ x.j := hvx.2.1
  have hblo : max x.t ((x.j - x.t + 1) / 2) ≤ x.b := by
    have htb : x.t ≤ x.b := by have := hvx.2.2; omega
    exact max_le htb (by omega)
  have h1 := (List.all_eq_true.mp hcov) (x.t - 1) (List.mem_range.mpr (by omega))
  have hte : x.t - 1 + 1 = x.t := by omega
  rw [hte, ite_eq_right (by omega : ¬ 61 - (start2276 k).j < 3 * x.t)] at h1
  have h2 := (List.all_eq_true.mp h1) (x.j - 3 * x.t) (List.mem_range.mpr (by omega))
  have hje : 3 * x.t + (x.j - 3 * x.t) = x.j := by omega
  rw [hje, ite_eq_right (by omega : ¬ 146 - (start2276 k).b < max x.t ((x.j - x.t + 1) / 2))] at h2
  obtain ⟨r, hr_mem, hr_hit⟩ := List.any_eq_true.mp h2
  simp only [Bool.and_eq_true, Nat.beq_eq] at hr_hit
  have hr_ok := (List.all_eq_true.mp hrows_ok) r hr_mem
  unfold rowOK2276 at hr_ok
  simp only [Bool.and_eq_true] at hr_ok
  rw [hr_hit.1, hr_hit.2] at hr_ok
  obtain ⟨tl, htl_mem, htl_lo, htl_hi⟩ := tilesSpan2276_mem hr_ok.1 hblo hbm
  have htl_ok := (List.all_eq_true.mp hr_ok.2) tl htl_mem
  have hx_mk : x = ⟨x.b, x.j, x.t⟩ := by cases x; rfl
  rw [hx_mk]
  exact tile_point_sound ht1 hj3 htl_lo htl_hi htl_ok

theorem band_of_rows_2276 (k : Band2276) (rows : List Row2276)
    (hok : bandOK2276 k rows = true) :
    ∀ x : Shape, Valid x → x.j ≤ 2 * x.b + x.t →
      InBox ((start2276 k).plus x) (fullCap2276 16) →
      ∃ m fee, 0 < m ∧ order4Check k x.b x.j m = true ∧ Quote2276 k x m fee ∧
        (fee ≤ allowance2276 k ((start2276 k).t + x.t) x.b x.j x.t ∨
          ∃ d, compDebt2276 k (residual2276 k x) = some d ∧
            fee + d + reserve2276 k + lowerCap2276 ((start2276 k).t + x.t) ≤ budget2276) := by
  unfold bandOK2276 at hok
  simp only [Bool.and_eq_true] at hok
  exact band_of_rows_split_2276 k rows hok.1 hok.2

end Koala6974.Left2276TileCore
