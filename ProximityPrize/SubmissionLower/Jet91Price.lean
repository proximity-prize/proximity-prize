import ProximityPrize.SubmissionLower.Jet91Caps
import ProximityPrize.SubmissionLower.Jet91PolarBase
import ProximityPrize.SubmissionLower.Port79_41

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Tight
noncomputable section
open K1_13 (Shape)
open Koala6978.Jet4.Subcase2bCore
open Contact83Low48Price (BentCap)
open Part41 (bank)
open Jet91 (priceZ caps delta)

private def dStep (dB dJ dT dH : ℤ) (f : ℤ → ℤ → ℤ → ℤ → ℤ) (b j t h : ℤ) : ℤ :=
  f (b + dB) (j + dJ) (t + dT) (h + dH) - f b j t h

private theorem dStep_comm (b1 j1 t1 h1 b2 j2 t2 h2 : ℤ) (f : ℤ → ℤ → ℤ → ℤ → ℤ) :
    dStep b1 j1 t1 h1 (dStep b2 j2 t2 h2 f) = dStep b2 j2 t2 h2 (dStep b1 j1 t1 h1 f) := by
  funext b j t h; unfold dStep
  have hb : b + b1 + b2 = b + b2 + b1 := by ring
  have hj : j + j1 + j2 = j + j2 + j1 := by ring
  have ht : t + t1 + t2 = t + t2 + t1 := by ring
  have hh : h + h1 + h2 = h + h2 + h1 := by ring
  rw [hb, hj, ht, hh]; ring

private theorem ambientMixZ_eq_d5 (c0 c1 c2 c3 c4 : Contact83Low48Price.BentCap) :
    ambientMixZ c0 c1 c2 c3 c4 =
      dStep c0.1.b c0.1.j c0.1.t c0.2
        (dStep c1.1.b c1.1.j c1.1.t c1.2
          (dStep c2.1.b c2.1.j c2.1.t c2.2
            (dStep c3.1.b c3.1.j c3.1.t c3.2
              (dStep c4.1.b c4.1.j c4.1.t c4.2 Contact83Low48Price.bentIntegral)))) 0 0 0 0 := by
  unfold ambientMixZ
  have hsub : [c0, c1, c2, c3, c4].sublists =
      [[], [c0], [c1], [c0, c1], [c2], [c0, c2], [c1, c2], [c0, c1, c2],
       [c3], [c0, c3], [c1, c3], [c0, c1, c3], [c2, c3], [c0, c2, c3], [c1, c2, c3], [c0, c1, c2, c3],
       [c4], [c0, c4], [c1, c4], [c0, c1, c4], [c2, c4], [c0, c2, c4], [c1, c2, c4], [c0, c1, c2, c4],
       [c3, c4], [c0, c3, c4], [c1, c3, c4], [c0, c1, c3, c4], [c2, c3, c4], [c0, c2, c3, c4],
       [c1, c2, c3, c4], [c0, c1, c2, c3, c4]] := rfl
  rw [hsub]
  rcases c0 with ⟨⟨b0, j0, t0⟩, h0⟩
  rcases c1 with ⟨⟨b1, j1, t1⟩, h1⟩
  rcases c2 with ⟨⟨b2, j2, t2⟩, h2⟩
  rcases c3 with ⟨⟨b3, j3, t3⟩, h3⟩
  rcases c4 with ⟨⟨b4, j4, t4⟩, h4⟩
  simp only [List.foldl, List.length, Contact83Low48Price.addBent, K1_13.Shape.plus, dStep,
    Nat.cast_add, Nat.cast_zero, zero_add]
  norm_num only
  ring

private def s3 (a2 a3 a4 b2 b3 b4 c2 c3 c4 : ℤ) : ℤ :=
  a2 * b3 * c4 + a2 * b4 * c3 + a3 * b2 * c4 + a3 * b4 * c2 + a4 * b2 * c3 + a4 * b3 * c2

private def chamberMixZ (pb pj pt qb qj qt u2 v2 w2 h2 u3 v3 w3 h3 u4 v4 w4 h4 : ℤ) : ℤ :=
  let cBJ := 15360 * (h2 * h3 * h4) +
    7680 * (w2 * h3 * h4 + w3 * h2 * h4 + w4 * h2 * h3) +
    2880 * (w2 * w3 * h4 + w2 * w4 * h3 + w3 * w4 * h2) +
    1920 * (v2 * h3 * h4 + v3 * h2 * h4 + v4 * h2 * h3) +
    960 * s3 v2 v3 v4 w2 w3 w4 h2 h3 h4
  let cBT := 3840 * (h2 * h3 * h4) +
    1920 * (v2 * h3 * h4 + v3 * h2 * h4 + v4 * h2 * h3) +
    960 * (v2 * v3 * h4 + v2 * v4 * h3 + v3 * v4 * h2)
  let cBJJJ := 21120 * (h2 * h3 * h4) +
    10560 * (w2 * h3 * h4 + w3 * h2 * h4 + w4 * h2 * h3) +
    3360 * (w2 * w3 * h4 + w2 * w4 * h3 + w3 * w4 * h2) +
    960 * (v2 * h3 * h4 + v3 * h2 * h4 + v4 * h2 * h3) +
    480 * s3 v2 v3 v4 w2 w3 w4 h2 h3 h4 +
    1920 * (u2 * h3 * h4 + u3 * h2 * h4 + u4 * h2 * h3) +
    960 * s3 u2 u3 u4 w2 w3 w4 h2 h3 h4
  let cJT := 21120 * (h2 * h3 * h4) +
    3840 * (w2 * h3 * h4 + w3 * h2 * h4 + w4 * h2 * h3) +
    7680 * (v2 * h3 * h4 + v3 * h2 * h4 + v4 * h2 * h3) +
    1920 * s3 v2 v3 v4 w2 w3 w4 h2 h3 h4 +
    480 * (v2 * v3 * h4 + v2 * v4 * h3 + v3 * v4 * h2) +
    1920 * (u2 * h3 * h4 + u3 * h2 * h4 + u4 * h2 * h3) +
    960 * s3 u2 u3 u4 v2 v3 v4 h2 h3 h4
  let uq := qb - qj
  let vq := qj - 3 * qt
  pb * (cBJ * qj + cBT * qt) +
  pj * (cBJ * uq + cBJJJ * qj + cJT * qt) +
  pt * (cBT * uq + (cBT + cJT) * vq + 2 * cBT * qt)

/-- Exact polynomial identity equating `ambientMixZ (p, 0) (q, 0) c₂ c₃ c₄` with the manifestly
Chamber-positive bilinear form `chamberMixZ`. -/
private theorem ambientMixZ_eq_chamberMixZ (p q : Shape) (c2 c3 c4 : Contact83Low48Price.BentCap) :
    ambientMixZ (p, 0) (q, 0) c2 c3 c4 =
      chamberMixZ p.b p.j p.t q.b q.j q.t
        (c2.1.b - c2.1.j) (c2.1.j - 3 * c2.1.t) (c2.1.t - 2 * c2.2) c2.2
        (c3.1.b - c3.1.j) (c3.1.j - 3 * c3.1.t) (c3.1.t - 2 * c3.2) c3.2
        (c4.1.b - c4.1.j) (c4.1.j - 3 * c4.1.t) (c4.1.t - 2 * c4.2) c4.2 := by
  rw [ambientMixZ_eq_d5]
  -- Eliminate all 32 `bentIntegral` evaluations via `dStep` on each monomial of `bentIntegral`
  -- Factor `dStep` directly on `(p, 0), (q, 0), c2, c3, c4` by generalizing the 18 integer coordinates!
  have hgen (pb pj pt qb qj qt b2 j2 t2 h2 b3 j3 t3 h3 b4 j4 t4 h4 : ℤ) :
      dStep pb pj pt 0
        (dStep qb qj qt 0
          (dStep b2 j2 t2 h2
            (dStep b3 j3 t3 h3
              (dStep b4 j4 t4 h4 Contact83Low48Price.bentIntegral)))) 0 0 0 0 =
      chamberMixZ pb pj pt qb qj qt
        (b2 - j2) (j2 - 3 * t2) (t2 - 2 * h2) h2
        (b3 - j3) (j3 - 3 * t3) (t3 - 2 * h3) h3
        (b4 - j4) (j4 - 3 * t4) (t4 - 2 * h4) h4 := by
    -- Compute `dStep pb pj pt 0 (dStep qb qj qt 0 bentIntegral)` explicitly as (deg-3 part) + (deg-≤ 2 remainder),
    -- then apply `dStep` for `c2, c3, c4` (which annihilates the deg-≤ 2 remainder!).
    let ch : ℤ := 2160 * pt * qt ^ 3 - 3600 * pt * qj * qt ^ 2 + 1680 * pt * qj ^ 2 * qt -
      240 * pt * qj ^ 3 + 4320 * pt * qb * qt ^ 2 - 2880 * pt * qb * qj * qt +
      480 * pt * qb * qj ^ 2 + 3240 * pt ^ 2 * qt ^ 2 - 3600 * pt ^ 2 * qj * qt +
      840 * pt ^ 2 * qj ^ 2 + 4320 * pt ^ 2 * qb * qt - 1440 * pt ^ 2 * qb * qj +
      2160 * pt ^ 3 * qt - 1200 * pt ^ 3 * qj + 1440 * pt ^ 3 * qb - 1200 * pj * qt ^ 3 +
      1680 * pj * qj * qt ^ 2 - 720 * pj * qj ^ 2 * qt - 1440 * pj * qb * qt ^ 2 +
      960 * pj * qb * qj * qt - 3600 * pj * pt * qt ^ 2 + 3360 * pj * pt * qj * qt -
      720 * pj * pt * qj ^ 2 - 2880 * pj * pt * qb * qt + 960 * pj * pt * qb * qj -
      3600 * pj * pt ^ 2 * qt + 1680 * pj * pt ^ 2 * qj - 1440 * pj * pt ^ 2 * qb +
      840 * pj ^ 2 * qt ^ 2 - 720 * pj ^ 2 * qj * qt + 480 * pj ^ 2 * qb * qt +
      1680 * pj ^ 2 * pt * qt - 720 * pj ^ 2 * pt * qj + 480 * pj ^ 2 * pt * qb -
      240 * pj ^ 3 * qt + 1440 * pb * qt ^ 3 - 1440 * pb * qj * qt ^ 2 +
      480 * pb * qj ^ 2 * qt + 4320 * pb * pt * qt ^ 2 - 2880 * pb * pt * qj * qt +
      480 * pb * pt * qj ^ 2 + 4320 * pb * pt ^ 2 * qt - 1440 * pb * pt ^ 2 * qj -
      1440 * pb * pj * qt ^ 2 + 960 * pb * pj * qj * qt - 2880 * pb * pj * pt * qt +
      960 * pb * pj * pt * qj + 480 * pb * pj ^ 2 * qt
    let chh : ℤ := -1440 * pt * qt ^ 2 + 1920 * pt * qj * qt - 480 * pt * qj ^ 2 -
      2880 * pt * qb * qt + 960 * pt * qb * qj - 1440 * pt ^ 2 * qt + 960 * pt ^ 2 * qj -
      1440 * pt ^ 2 * qb + 960 * pj * qt ^ 2 - 960 * pj * qj * qt + 720 * pj * qj ^ 2 +
      960 * pj * qb * qt - 960 * pj * qb * qj + 1920 * pj * pt * qt - 960 * pj * pt * qj +
      960 * pj * pt * qb - 480 * pj ^ 2 * qt + 720 * pj ^ 2 * qj - 480 * pj ^ 2 * qb -
      1440 * pb * qt ^ 2 + 960 * pb * qj * qt - 480 * pb * qj ^ 2 - 2880 * pb * pt * qt +
      960 * pb * pt * qj + 960 * pb * pj * qt - 960 * pb * pj * qj
    let cth : ℤ := 6480 * pt * qt ^ 2 - 7200 * pt * qj * qt + 1680 * pt * qj ^ 2 +
      8640 * pt * qb * qt - 2880 * pt * qb * qj + 6480 * pt ^ 2 * qt - 3600 * pt ^ 2 * qj +
      4320 * pt ^ 2 * qb - 3600 * pj * qt ^ 2 + 3360 * pj * qj * qt - 720 * pj * qj ^ 2 -
      2880 * pj * qb * qt + 960 * pj * qb * qj - 7200 * pj * pt * qt + 3360 * pj * pt * qj -
      2880 * pj * pt * qb + 1680 * pj ^ 2 * qt - 720 * pj ^ 2 * qj + 480 * pj ^ 2 * qb +
      4320 * pb * qt ^ 2 - 2880 * pb * qj * qt + 480 * pb * qj ^ 2 + 8640 * pb * pt * qt -
      2880 * pb * pt * qj - 2880 * pb * pj * qt + 960 * pb * pj * qj
    let cjh : ℤ := -3600 * pt * qt ^ 2 + 3360 * pt * qj * qt - 720 * pt * qj ^ 2 -
      2880 * pt * qb * qt + 960 * pt * qb * qj - 3600 * pt ^ 2 * qt + 1680 * pt ^ 2 * qj -
      1440 * pt ^ 2 * qb + 1680 * pj * qt ^ 2 - 1440 * pj * qj * qt + 960 * pj * qb * qt +
      3360 * pj * pt * qt - 1440 * pj * pt * qj + 960 * pj * pt * qb - 720 * pj ^ 2 * qt -
      1440 * pb * qt ^ 2 + 960 * pb * qj * qt - 2880 * pb * pt * qt + 960 * pb * pt * qj +
      960 * pb * pj * qt
    let cbh : ℤ := 4320 * pt * qt ^ 2 - 2880 * pt * qj * qt + 480 * pt * qj ^ 2 +
      4320 * pt ^ 2 * qt - 1440 * pt ^ 2 * qj - 1440 * pj * qt ^ 2 + 960 * pj * qj * qt -
      2880 * pj * pt * qt + 960 * pj * pt * qj + 480 * pj ^ 2 * qt
    have h2step : ∀ (b j t h : ℤ),
        dStep pb pj pt 0 (dStep qb qj qt 0 Contact83Low48Price.bentIntegral) b j t h =
        (pb * qj + pj * qb) * (640 * h ^ 3 + 960 * t * h ^ 2 - 1440 * t ^ 2 * h - 960 * j * h ^ 2 +
          960 * j * t * h) +
        (pb * qt + pt * qb) * (640 * h ^ 3 - 2880 * t * h ^ 2 + 4320 * t ^ 2 * h + 960 * j * h ^ 2 -
          2880 * j * t * h + 480 * j ^ 2 * h) +
        (pj * qj) * (-960 * h ^ 3 - 960 * t * h ^ 2 + 1680 * t ^ 2 * h + 1440 * j * h ^ 2 -
          1440 * j * t * h - 960 * b * h ^ 2 + 960 * b * t * h) +
        (pj * qt + pt * qj) * (-320 * h ^ 3 + 1920 * t * h ^ 2 - 3600 * t ^ 2 * h - 960 * j * h ^ 2 +
          3360 * j * t * h - 720 * j ^ 2 * h + 960 * b * h ^ 2 - 2880 * b * t * h + 960 * b * j * h) +
        (pt * qt) * (320 * h ^ 3 - 2880 * t * h ^ 2 + 6480 * t ^ 2 * h + 1920 * j * h ^ 2 -
          7200 * j * t * h + 1680 * j ^ 2 * h - 2880 * b * h ^ 2 + 8640 * b * t * h - 2880 * b * j * h) +
        (ch * h + chh * h ^ 2 + cth * t * h + cjh * j * h + cbh * b * h) := by
      intro b j t h
      unfold dStep Contact83Low48Price.bentIntegral
      dsimp only [ch, chh, cth, cjh, cbh]
      ring
    -- Commute `(qb,qj,qt,0)` inside `(c2, c3, c4)` first, then `(pb,pj,pt,0)` inside `(c2, c3, c4)`:
    rw [dStep_comm qb qj qt 0 b2 j2 t2 h2, dStep_comm qb qj qt 0 b3 j3 t3 h3,
      dStep_comm qb qj qt 0 b4 j4 t4 h4,
      dStep_comm pb pj pt 0 b2 j2 t2 h2, dStep_comm pb pj pt 0 b3 j3 t3 h3,
      dStep_comm pb pj pt 0 b4 j4 t4 h4]
    have hfun : dStep pb pj pt 0 (dStep qb qj qt 0 Contact83Low48Price.bentIntegral) = fun b j t h =>
        (pb * qj + pj * qb) * (640 * h ^ 3 + 960 * t * h ^ 2 - 1440 * t ^ 2 * h - 960 * j * h ^ 2 +
          960 * j * t * h) +
        (pb * qt + pt * qb) * (640 * h ^ 3 - 2880 * t * h ^ 2 + 4320 * t ^ 2 * h + 960 * j * h ^ 2 -
          2880 * j * t * h + 480 * j ^ 2 * h) +
        (pj * qj) * (-960 * h ^ 3 - 960 * t * h ^ 2 + 1680 * t ^ 2 * h + 1440 * j * h ^ 2 -
          1440 * j * t * h - 960 * b * h ^ 2 + 960 * b * t * h) +
        (pj * qt + pt * qj) * (-320 * h ^ 3 + 1920 * t * h ^ 2 - 3600 * t ^ 2 * h - 960 * j * h ^ 2 +
          3360 * j * t * h - 720 * j ^ 2 * h + 960 * b * h ^ 2 - 2880 * b * t * h + 960 * b * j * h) +
        (pt * qt) * (320 * h ^ 3 - 2880 * t * h ^ 2 + 6480 * t ^ 2 * h + 1920 * j * h ^ 2 -
          7200 * j * t * h + 1680 * j ^ 2 * h - 2880 * b * h ^ 2 + 8640 * b * t * h - 2880 * b * j * h) +
        (ch * h + chh * h ^ 2 + cth * t * h + cjh * j * h + cbh * b * h) := funext fun b =>
      funext fun j => funext fun t => funext fun h => h2step b j t h
    rw [hfun]
    -- Apply 3-fold `dStep` linearly to the 5 degree-3 basis polynomials + annihilate the deg-≤ 2 remainder!
    have hd3_add (f₁ f₂ : ℤ → ℤ → ℤ → ℤ → ℤ) :
        dStep b2 j2 t2 h2 (dStep b3 j3 t3 h3 (dStep b4 j4 t4 h4 (fun b j t h => f₁ b j t h + f₂ b j t h))) 0 0 0 0 =
        dStep b2 j2 t2 h2 (dStep b3 j3 t3 h3 (dStep b4 j4 t4 h4 f₁)) 0 0 0 0 +
        dStep b2 j2 t2 h2 (dStep b3 j3 t3 h3 (dStep b4 j4 t4 h4 f₂)) 0 0 0 0 := by
      simp only [dStep]; ring
    have hd3_mul (c : ℤ) (f₁ : ℤ → ℤ → ℤ → ℤ → ℤ) :
        dStep b2 j2 t2 h2 (dStep b3 j3 t3 h3 (dStep b4 j4 t4 h4 (fun b j t h => c * f₁ b j t h))) 0 0 0 0 =
        c * dStep b2 j2 t2 h2 (dStep b3 j3 t3 h3 (dStep b4 j4 t4 h4 f₁)) 0 0 0 0 := by
      simp only [dStep]; ring
    have hd3_rem :
        dStep b2 j2 t2 h2 (dStep b3 j3 t3 h3 (dStep b4 j4 t4 h4
          (fun b j t h => ch * h + chh * h ^ 2 + cth * t * h + cjh * j * h + cbh * b * h))) 0 0 0 0 = 0 := by
      simp only [dStep]; ring
    rw [hd3_add, hd3_add, hd3_add, hd3_add, hd3_add, hd3_rem, add_zero,
      hd3_mul, hd3_mul, hd3_mul, hd3_mul, hd3_mul]
    have hp1 : dStep b2 j2 t2 h2 (dStep b3 j3 t3 h3 (dStep b4 j4 t4 h4 (fun _ j t h =>
        640 * h ^ 3 + 960 * t * h ^ 2 - 1440 * t ^ 2 * h - 960 * j * h ^ 2 + 960 * j * t * h))) 0 0 0 0 =
      15360 * (h2 * h3 * h4) +
      7680 * ((t2 - 2 * h2) * h3 * h4 + (t3 - 2 * h3) * h2 * h4 + (t4 - 2 * h4) * h2 * h3) +
      2880 * ((t2 - 2 * h2) * (t3 - 2 * h3) * h4 + (t2 - 2 * h2) * (t4 - 2 * h4) * h3 +
        (t3 - 2 * h3) * (t4 - 2 * h4) * h2) +
      1920 * ((j2 - 3 * t2) * h3 * h4 + (j3 - 3 * t3) * h2 * h4 + (j4 - 3 * t4) * h2 * h3) +
      960 * s3 (j2 - 3 * t2) (j3 - 3 * t3) (j4 - 3 * t4) (t2 - 2 * h2) (t3 - 2 * h3) (t4 - 2 * h4) h2 h3 h4 := by
      simp only [dStep, s3]; ring
    have hp2 : dStep b2 j2 t2 h2 (dStep b3 j3 t3 h3 (dStep b4 j4 t4 h4 (fun _ j t h =>
        640 * h ^ 3 - 2880 * t * h ^ 2 + 4320 * t ^ 2 * h + 960 * j * h ^ 2 - 2880 * j * t * h +
          480 * j ^ 2 * h))) 0 0 0 0 =
      3840 * (h2 * h3 * h4) +
      1920 * ((j2 - 3 * t2) * h3 * h4 + (j3 - 3 * t3) * h2 * h4 + (j4 - 3 * t4) * h2 * h3) +
      960 * ((j2 - 3 * t2) * (j3 - 3 * t3) * h4 + (j2 - 3 * t2) * (j4 - 3 * t4) * h3 +
        (j3 - 3 * t3) * (j4 - 3 * t4) * h2) := by
      simp only [dStep]; ring
    have hp3 : dStep b2 j2 t2 h2 (dStep b3 j3 t3 h3 (dStep b4 j4 t4 h4 (fun b j t h =>
        -960 * h ^ 3 - 960 * t * h ^ 2 + 1680 * t ^ 2 * h + 1440 * j * h ^ 2 - 1440 * j * t * h -
          960 * b * h ^ 2 + 960 * b * t * h))) 0 0 0 0 =
      (21120 * (h2 * h3 * h4) +
        10560 * ((t2 - 2 * h2) * h3 * h4 + (t3 - 2 * h3) * h2 * h4 + (t4 - 2 * h4) * h2 * h3) +
        3360 * ((t2 - 2 * h2) * (t3 - 2 * h3) * h4 + (t2 - 2 * h2) * (t4 - 2 * h4) * h3 +
          (t3 - 2 * h3) * (t4 - 2 * h4) * h2) +
        960 * ((j2 - 3 * t2) * h3 * h4 + (j3 - 3 * t3) * h2 * h4 + (j4 - 3 * t4) * h2 * h3) +
        480 * s3 (j2 - 3 * t2) (j3 - 3 * t3) (j4 - 3 * t4) (t2 - 2 * h2) (t3 - 2 * h3) (t4 - 2 * h4) h2 h3 h4 +
        1920 * ((b2 - j2) * h3 * h4 + (b3 - j3) * h2 * h4 + (b4 - j4) * h2 * h3) +
        960 * s3 (b2 - j2) (b3 - j3) (b4 - j4) (t2 - 2 * h2) (t3 - 2 * h3) (t4 - 2 * h4) h2 h3 h4) -
      (15360 * (h2 * h3 * h4) +
        7680 * ((t2 - 2 * h2) * h3 * h4 + (t3 - 2 * h3) * h2 * h4 + (t4 - 2 * h4) * h2 * h3) +
        2880 * ((t2 - 2 * h2) * (t3 - 2 * h3) * h4 + (t2 - 2 * h2) * (t4 - 2 * h4) * h3 +
          (t3 - 2 * h3) * (t4 - 2 * h4) * h2) +
        1920 * ((j2 - 3 * t2) * h3 * h4 + (j3 - 3 * t3) * h2 * h4 + (j4 - 3 * t4) * h2 * h3) +
        960 * s3 (j2 - 3 * t2) (j3 - 3 * t3) (j4 - 3 * t4) (t2 - 2 * h2) (t3 - 2 * h3) (t4 - 2 * h4) h2 h3 h4) := by
      simp only [dStep, s3]; ring
    have hp4 : dStep b2 j2 t2 h2 (dStep b3 j3 t3 h3 (dStep b4 j4 t4 h4 (fun b j t h =>
        -320 * h ^ 3 + 1920 * t * h ^ 2 - 3600 * t ^ 2 * h - 960 * j * h ^ 2 + 3360 * j * t * h -
          720 * j ^ 2 * h + 960 * b * h ^ 2 - 2880 * b * t * h + 960 * b * j * h))) 0 0 0 0 =
      21120 * (h2 * h3 * h4) +
      3840 * ((t2 - 2 * h2) * h3 * h4 + (t3 - 2 * h3) * h2 * h4 + (t4 - 2 * h4) * h2 * h3) +
      7680 * ((j2 - 3 * t2) * h3 * h4 + (j3 - 3 * t3) * h2 * h4 + (j4 - 3 * t4) * h2 * h3) +
      1920 * s3 (j2 - 3 * t2) (j3 - 3 * t3) (j4 - 3 * t4) (t2 - 2 * h2) (t3 - 2 * h3) (t4 - 2 * h4) h2 h3 h4 +
      480 * ((j2 - 3 * t2) * (j3 - 3 * t3) * h4 + (j2 - 3 * t2) * (j4 - 3 * t4) * h3 +
        (j3 - 3 * t3) * (j4 - 3 * t4) * h2) +
      1920 * ((b2 - j2) * h3 * h4 + (b3 - j3) * h2 * h4 + (b4 - j4) * h2 * h3) +
      960 * s3 (b2 - j2) (b3 - j3) (b4 - j4) (j2 - 3 * t2) (j3 - 3 * t3) (j4 - 3 * t4) h2 h3 h4 := by
      simp only [dStep, s3]; ring
    have hp5 : dStep b2 j2 t2 h2 (dStep b3 j3 t3 h3 (dStep b4 j4 t4 h4 (fun b j t h =>
        320 * h ^ 3 - 2880 * t * h ^ 2 + 6480 * t ^ 2 * h + 1920 * j * h ^ 2 - 7200 * j * t * h +
          1680 * j ^ 2 * h - 2880 * b * h ^ 2 + 8640 * b * t * h - 2880 * b * j * h))) 0 0 0 0 =
      2 * (3840 * (h2 * h3 * h4) +
        1920 * ((j2 - 3 * t2) * h3 * h4 + (j3 - 3 * t3) * h2 * h4 + (j4 - 3 * t4) * h2 * h3) +
        960 * ((j2 - 3 * t2) * (j3 - 3 * t3) * h4 + (j2 - 3 * t2) * (j4 - 3 * t4) * h3 +
          (j3 - 3 * t3) * (j4 - 3 * t4) * h2)) -
      3 * ((3840 * (h2 * h3 * h4) +
        1920 * ((j2 - 3 * t2) * h3 * h4 + (j3 - 3 * t3) * h2 * h4 + (j4 - 3 * t4) * h2 * h3) +
        960 * ((j2 - 3 * t2) * (j3 - 3 * t3) * h4 + (j2 - 3 * t2) * (j4 - 3 * t4) * h3 +
          (j3 - 3 * t3) * (j4 - 3 * t4) * h2)) +
        (21120 * (h2 * h3 * h4) +
          3840 * ((t2 - 2 * h2) * h3 * h4 + (t3 - 2 * h3) * h2 * h4 + (t4 - 2 * h4) * h2 * h3) +
          7680 * ((j2 - 3 * t2) * h3 * h4 + (j3 - 3 * t3) * h2 * h4 + (j4 - 3 * t4) * h2 * h3) +
          1920 * s3 (j2 - 3 * t2) (j3 - 3 * t3) (j4 - 3 * t4) (t2 - 2 * h2) (t3 - 2 * h3) (t4 - 2 * h4) h2 h3 h4 +
          480 * ((j2 - 3 * t2) * (j3 - 3 * t3) * h4 + (j2 - 3 * t2) * (j4 - 3 * t4) * h3 +
            (j3 - 3 * t3) * (j4 - 3 * t4) * h2) +
          1920 * ((b2 - j2) * h3 * h4 + (b3 - j3) * h2 * h4 + (b4 - j4) * h2 * h3) +
          960 * s3 (b2 - j2) (b3 - j3) (b4 - j4) (j2 - 3 * t2) (j3 - 3 * t3) (j4 - 3 * t4) h2 h3 h4)) := by
      simp only [dStep, s3]; ring
    rw [hp1, hp2, hp3, hp4, hp5]
    unfold chamberMixZ
    ring
  simpa only [Nat.cast_zero] using hgen p.b p.j p.t q.b q.j q.t
    c2.1.b c2.1.j c2.1.t c2.2 c3.1.b c3.1.j c3.1.t c3.2 c4.1.b c4.1.j c4.1.t c4.2

private def q0 (a:Shape) (b j t u:ℕ) : ℕ :=
  a.b * (1959542014704537600 +
      148199098329446400*j*j +
      1078565601829017600*j +
      1432591283851315200*t*t +
      3342729071849932800*t +
      955060855900876800*j*t) +
  a.j * (5716008201969100800 +
      848030837730969600*b +
      74099549164723200*j*j +
      2192125417640524800*j +
      222298231731148800*b*j +
      3548545076666188800*t*t +
      9820278300689740800*t +
      716294302244812800*b*t +
      2321785873827993600*j*t +
      230534764098048000*u +
      74099964927744000*j*u +
      238766553656064000*t*u) +
  a.t * (2980429069187635200 +
      82332432041472000*b +
      971527422381926400*j*j +
      3350934314131046400*j +
      49399607051366400*b*j +
      214064532725760000*t +
      131732531848396800*j*t +
      24699834321408000*u +
      16466658872832000*j*u)

private def q1 (a:Shape) (b j t u:ℕ) : ℕ :=
  a.b * (7912229249675059200 +
      185249219378227200*j*j +
      2457643893790464000*j +
      1790742453989529600*t*t +
      7521130810493798400*t +
      1193828302659686400*j*t) +
  a.j * (22691033537129164800 +
      1794859226501529600*b +
      92624609689113600*j*j +
      5390762539441536000*j +
      259348352779929600*b*j +
      4435689641778662400*t*t +
      20799394678004659200*t +
      835678025624217600*b*t +
      2902237770258892800*j*t +
      662784667288934400*u +
      111150085976524800*j*u +
      358150277035468800*t*u) +
  a.t * (4845287995310131200 +
      107032512740659200*b +
      1214411549257267200*j*j +
      4775306188802457600*j +
      57632967284428800*b*j +
      296398258244812800*t +
      164665972780646400*j*t +
      41166616381747200*u +
      24700019105894400*j*u)

def fastPrice (g a:Shape):ℕ :=
  let b:=g.b-g.j
  let j:=g.j-(3*g.t+3)
  let u:=max g.b (g.j+1)-(g.j+1)
  if g.t < 2 then q0 a b j (g.t-1) u else q1 a b j (g.t-2) u

private theorem low_eq (g a:Shape) (ht:g.t=1) (hb:g.j≤g.b) (hj:3*g.t+3≤g.j) :
    ambientMixZ (a,0) (bank,0) (bentGraph77 g) (bentLift77 (K1_13.taylorLength-4) g)
      (bentLift77 (K1_13.taylorLength-3) g) = (fastPrice g a:ℤ) := by
  rw [ambientMixZ_eq_chamberMixZ]
  have hw : g.j+1 ≤ max g.b (g.j+1) := le_max_right _ _
  norm_num [fastPrice,q0,bank,bentGraph77,bentLift77,Contact83Low48BentSupport.graph,
    Contact83Low48BentSupport.lifted, K1_13.taylorLength, ht]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,
    Nat.cast_sub hb,Nat.cast_sub hw,Nat.cast_sub (show 1≤g.b by omega),
    Nat.cast_sub (show 2≤g.j by omega),Nat.cast_sub (show 6≤g.j by omega)]
  simp only [chamberMixZ,s3]
  ring

private theorem high_eq (g a:Shape) (ht:2≤g.t) (hb:g.j≤g.b) (hj:3*g.t+3≤g.j) :
    priceZ (delta g) (caps g a bank) = (fastPrice g a:ℤ) := by
  let c:=caps g a bank
  change ambientMixZ (a,0) (bank,0) (Jet91.cap (c 2)) (Jet91.cap (c 3)) (Jet91.cap (c 4))
    - 2 * ((c 3).v:ℤ) * (c 4).v *
      ambientMixZ (a,0) (bank,0) (⟨0,0,0⟩,1) (delta g,0) (Jet91.graphDown (c 2),0) = _
  rw [ambientMixZ_eq_chamberMixZ,ambientMixZ_eq_chamberMixZ]
  have hw : g.j+1 ≤ max g.b (g.j+1) := le_max_right _ _
  have hn : ¬g.t<2 := by omega
  norm_num [c,caps,Jet91.cap,Jet91.graphDown,Jet91.gamma,Jet91.lam,Jet91.Wide.H,delta,
    fastPrice,hn,q1,bank,Contact83Low48BentSupport.graph,Contact83Low48BentSupport.lifted,
    K1_13.taylorLength]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,
    Nat.cast_sub hb,Nat.cast_sub hw,Nat.cast_sub hj,Nat.cast_sub ht,
    Nat.cast_sub (show 1≤g.b by omega),Nat.cast_sub (show 2≤g.j by omega),
    Nat.cast_sub (show 6≤g.j by omega),Nat.cast_sub (show 2≤g.b by omega),
    Nat.cast_sub (show 1≤max g.b (g.j+1) by omega),
    Nat.cast_sub (show 3≤g.j by omega),Nat.cast_sub (show 1≤g.t by omega)]
  simp only [chamberMixZ,s3]
  ring

theorem fastPrice_raw (g a:Shape) (ht:1≤g.t) (hb:g.j≤g.b) (hj:3*g.t+3≤g.j) :
    fastPrice g a = (if g.t < 2 then
      ambientMixZ (a,0) (bank,0) (bentGraph77 g) (bentLift77 (K1_13.taylorLength-4) g)
        (bentLift77 (K1_13.taylorLength-3) g)
      else priceZ (delta g) (caps g a bank)).toNat := by
  split
  · rw [low_eq g a (by omega) hb hj,Int.toNat_natCast]
  · rw [high_eq g a (by omega) hb hj,Int.toNat_natCast]

#print axioms fastPrice_raw

def signed (g a : Shape) : ℤ :=
  if g.t < 2 then
    ambientMixZ (a,0) (bank,0) (bentGraph77 g) (bentLift77 (K1_13.taylorLength-4) g)
      (bentLift77 (K1_13.taylorLength-3) g)
  else priceZ (delta g) (caps g a bank)

theorem fastPrice_eq (g a:Shape) (ht:1≤g.t) (hb:g.j≤g.b) (hj:3*g.t+3≤g.j) :
    fastPrice g a = (signed g a).toNat := fastPrice_raw g a ht hb hj

#print axioms fastPrice_eq






end
end Koala6979.Solve12.Tight
