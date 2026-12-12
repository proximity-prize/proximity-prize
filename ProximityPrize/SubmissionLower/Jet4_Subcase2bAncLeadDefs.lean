import ProximityPrize.SubmissionLower.Jet4_Subcase2bPers24Base
import ProximityPrize.SubmissionLower.Jet4_Subcase2bPers24BDefs

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 50000

/-!
# Low-RAM `decide +kernel` Tables for `Jet4_Subcase2bAncLead` (`Jet4_Subcase2bAncLeadDefs`)

Isolates all pure-`ℕ` `decide +kernel` certificates (`pers_ba_24k_le`, 32-block Riemann
`boxKillBlock24K`, and `t2qCost` monotonicity/superadditivity up to `bq ≤ 21`) using a pure-`ℕ`
closed-form `baFastN` (proved identically equal to `B_A` on Chamber shapes via `ring`) so peak RSS
stays `≤ 4.5 GB` and compile time is `~10s`.
-/

namespace Koala6978.Jet4.Subcase2bAncLeadDefs

open K1_13 (Shape)
open Koala6978.Jet4.Row4Bank24000 (layerNeed24000 symCount24000 primaryBox24000)
open Koala6978.Jet4.Subcase2bCore (linWeight B_A ambientMixZ ambientMix_eq_toNat
  bentGraph77 bentLift77)
open Koala6978.Jet4.Subcase2bCertBase (CAP_UNIT capW8000 chShape g0Box g0Box_chamber chShape_chamber)
open Koala6978.Jet4.Subcase2bPers24Base (S4_24000 ambCount24000_ub_shift)
open Koala6978.Jet4.Subcase2bPers24BDefs (maxPersistentB24B)
open Koala6978.Jet4.Case2C (maxPersistentB)

/-! ### 0. Pure-`ℕ` Closed-Form `baFastN` = `B_A` on Chamber Shapes -/

private def s3N (a2 a3 a4 b2 b3 b4 c2 c3 c4 : ℕ) : ℕ :=
  a2 * b3 * c4 + a2 * b4 * c3 + a3 * b2 * c4 + a3 * b4 * c2 + a4 * b2 * c3 + a4 * b3 * c2

private def chamberMixN (pb pj pt qb qj qt u2 v2 w2 h2 u3 v3 w3 h3 u4 v4 w4 h4 : ℕ) : ℕ :=
  let cBJ := 15360 * (h2 * h3 * h4) +
    7680 * (w2 * h3 * h4 + w3 * h2 * h4 + w4 * h2 * h3) +
    2880 * (w2 * w3 * h4 + w2 * w4 * h3 + w3 * w4 * h2) +
    1920 * (v2 * h3 * h4 + v3 * h2 * h4 + v4 * h2 * h3) +
    960 * s3N v2 v3 v4 w2 w3 w4 h2 h3 h4
  let cBT := 3840 * (h2 * h3 * h4) +
    1920 * (v2 * h3 * h4 + v3 * h2 * h4 + v4 * h2 * h3) +
    960 * (v2 * v3 * h4 + v2 * v4 * h3 + v3 * v4 * h2)
  let cBJJJ := 21120 * (h2 * h3 * h4) +
    10560 * (w2 * h3 * h4 + w3 * h2 * h4 + w4 * h2 * h3) +
    3360 * (w2 * w3 * h4 + w2 * w4 * h3 + w3 * w4 * h2) +
    960 * (v2 * h3 * h4 + v3 * h2 * h4 + v4 * h2 * h3) +
    480 * s3N v2 v3 v4 w2 w3 w4 h2 h3 h4 +
    1920 * (u2 * h3 * h4 + u3 * h2 * h4 + u4 * h2 * h3) +
    960 * s3N u2 u3 u4 w2 w3 w4 h2 h3 h4
  let cJT := 21120 * (h2 * h3 * h4) +
    3840 * (w2 * h3 * h4 + w3 * h2 * h4 + w4 * h2 * h3) +
    7680 * (v2 * h3 * h4 + v3 * h2 * h4 + v4 * h2 * h3) +
    1920 * s3N v2 v3 v4 w2 w3 w4 h2 h3 h4 +
    480 * (v2 * v3 * h4 + v2 * v4 * h3 + v3 * v4 * h2) +
    1920 * (u2 * h3 * h4 + u3 * h2 * h4 + u4 * h2 * h3) +
    960 * s3N u2 u3 u4 v2 v3 v4 h2 h3 h4
  let uq := qb - qj
  let vq := qj - 3 * qt
  pb * (cBJ * qj + cBT * qt) +
  pj * (cBJ * uq + cBJJJ * qj + cJT * qt) +
  pt * (cBT * uq + (cBT + cJT) * vq + 2 * cBT * qt)

def baFastN (g₀ p q : Shape) : ℕ :=
  let c2 := bentGraph77 g₀
  let c3 := bentLift77 (K1_13.taylorLength - 4) g₀
  let c4 := bentLift77 (K1_13.taylorLength - 3) g₀
  chamberMixN p.b p.j p.t q.b q.j q.t
    (c2.1.b - c2.1.j) (c2.1.j - 3 * c2.1.t) (c2.1.t - 2 * c2.2) c2.2
    (c3.1.b - c3.1.j) (c3.1.j - 3 * c3.1.t) (c3.1.t - 2 * c3.2) c3.2
    (c4.1.b - c4.1.j) (c4.1.j - 3 * c4.1.t) (c4.1.t - 2 * c4.2) c4.2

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

private theorem ambientMixZ_eq_d5 (c0 c1 c2 c3 c4 : Low48Price.BentCap) :
    ambientMixZ c0 c1 c2 c3 c4 =
      dStep c0.1.b c0.1.j c0.1.t c0.2
        (dStep c1.1.b c1.1.j c1.1.t c1.2
          (dStep c2.1.b c2.1.j c2.1.t c2.2
            (dStep c3.1.b c3.1.j c3.1.t c3.2
              (dStep c4.1.b c4.1.j c4.1.t c4.2 Low48Price.bentIntegral)))) 0 0 0 0 := by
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
  simp only [List.foldl, List.length, Low48Price.addBent, K1_13.Shape.plus, dStep,
    Nat.cast_add, Nat.cast_zero, zero_add]
  norm_num only
  ring

private theorem ambientMixZ_eq_chamberMixZ (p q : Shape) (c2 c3 c4 : Low48Price.BentCap) :
    ambientMixZ (p, 0) (q, 0) c2 c3 c4 =
      chamberMixZ p.b p.j p.t q.b q.j q.t
        (c2.1.b - c2.1.j) (c2.1.j - 3 * c2.1.t) (c2.1.t - 2 * c2.2) c2.2
        (c3.1.b - c3.1.j) (c3.1.j - 3 * c3.1.t) (c3.1.t - 2 * c3.2) c3.2
        (c4.1.b - c4.1.j) (c4.1.j - 3 * c4.1.t) (c4.1.t - 2 * c4.2) c4.2 := by
  rw [ambientMixZ_eq_d5]
  have hgen (pb pj pt qb qj qt b2 j2 t2 h2 b3 j3 t3 h3 b4 j4 t4 h4 : ℤ) :
      dStep pb pj pt 0
        (dStep qb qj qt 0
          (dStep b2 j2 t2 h2
            (dStep b3 j3 t3 h3
              (dStep b4 j4 t4 h4 Low48Price.bentIntegral)))) 0 0 0 0 =
      chamberMixZ pb pj pt qb qj qt
        (b2 - j2) (j2 - 3 * t2) (t2 - 2 * h2) h2
        (b3 - j3) (j3 - 3 * t3) (t3 - 2 * h3) h3
        (b4 - j4) (j4 - 3 * t4) (t4 - 2 * h4) h4 := by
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
        dStep pb pj pt 0 (dStep qb qj qt 0 Low48Price.bentIntegral) b j t h =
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
      unfold dStep Low48Price.bentIntegral
      dsimp only [ch, chh, cth, cjh, cbh]
      ring
    rw [dStep_comm qb qj qt 0 b2 j2 t2 h2, dStep_comm qb qj qt 0 b3 j3 t3 h3,
      dStep_comm qb qj qt 0 b4 j4 t4 h4,
      dStep_comm pb pj pt 0 b2 j2 t2 h2, dStep_comm pb pj pt 0 b3 j3 t3 h3,
      dStep_comm pb pj pt 0 b4 j4 t4 h4]
    have hfun : dStep pb pj pt 0 (dStep qb qj qt 0 Low48Price.bentIntegral) = fun b j t h =>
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

theorem B_A_eq_baFastN {g₀ p q : Shape}
    (hgb : g₀.j ≤ g₀.b) (hgt : 1 ≤ g₀.t) (hgj : 3 * g₀.t + 3 ≤ g₀.j)
    (hqb : q.j ≤ q.b) (hqt : 3 * q.t ≤ q.j) :
    B_A g₀ p q = baFastN g₀ p q := by
  unfold B_A baFastN
  rw [ambientMix_eq_toNat, ambientMixZ_eq_chamberMixZ]
  have h2 := Low48BentSupport.graph_chamber hgt hgj
  have h3 := Low48BentSupport.lifted_chamber hgb hgj (k := K1_13.taylorLength - 4) (by decide)
  have h4 := Low48BentSupport.lifted_chamber hgb hgj (k := K1_13.taylorLength - 3) (by decide)
  change (chamberMixZ p.b p.j p.t q.b q.j q.t _ _ _ _ _ _ _ _ _ _ _ _).toNat = _
  suffices h : chamberMixZ p.b p.j p.t q.b q.j q.t
      ((bentGraph77 g₀).1.b - (bentGraph77 g₀).1.j)
      ((bentGraph77 g₀).1.j - 3 * (bentGraph77 g₀).1.t)
      ((bentGraph77 g₀).1.t - 2 * (bentGraph77 g₀).2) (bentGraph77 g₀).2
      ((bentLift77 (K1_13.taylorLength - 4) g₀).1.b - (bentLift77 (K1_13.taylorLength - 4) g₀).1.j)
      ((bentLift77 (K1_13.taylorLength - 4) g₀).1.j - 3 * (bentLift77 (K1_13.taylorLength - 4) g₀).1.t)
      ((bentLift77 (K1_13.taylorLength - 4) g₀).1.t - 2 * (bentLift77 (K1_13.taylorLength - 4) g₀).2)
      (bentLift77 (K1_13.taylorLength - 4) g₀).2
      ((bentLift77 (K1_13.taylorLength - 3) g₀).1.b - (bentLift77 (K1_13.taylorLength - 3) g₀).1.j)
      ((bentLift77 (K1_13.taylorLength - 3) g₀).1.j - 3 * (bentLift77 (K1_13.taylorLength - 3) g₀).1.t)
      ((bentLift77 (K1_13.taylorLength - 3) g₀).1.t - 2 * (bentLift77 (K1_13.taylorLength - 3) g₀).2)
      (bentLift77 (K1_13.taylorLength - 3) g₀).2 =
      ((chamberMixN p.b p.j p.t q.b q.j q.t
        ((bentGraph77 g₀).1.b - (bentGraph77 g₀).1.j)
        ((bentGraph77 g₀).1.j - 3 * (bentGraph77 g₀).1.t)
        ((bentGraph77 g₀).1.t - 2 * (bentGraph77 g₀).2) (bentGraph77 g₀).2
        ((bentLift77 (K1_13.taylorLength - 4) g₀).1.b - (bentLift77 (K1_13.taylorLength - 4) g₀).1.j)
        ((bentLift77 (K1_13.taylorLength - 4) g₀).1.j - 3 * (bentLift77 (K1_13.taylorLength - 4) g₀).1.t)
        ((bentLift77 (K1_13.taylorLength - 4) g₀).1.t - 2 * (bentLift77 (K1_13.taylorLength - 4) g₀).2)
        (bentLift77 (K1_13.taylorLength - 4) g₀).2
        ((bentLift77 (K1_13.taylorLength - 3) g₀).1.b - (bentLift77 (K1_13.taylorLength - 3) g₀).1.j)
        ((bentLift77 (K1_13.taylorLength - 3) g₀).1.j - 3 * (bentLift77 (K1_13.taylorLength - 3) g₀).1.t)
        ((bentLift77 (K1_13.taylorLength - 3) g₀).1.t - 2 * (bentLift77 (K1_13.taylorLength - 3) g₀).2)
        (bentLift77 (K1_13.taylorLength - 3) g₀).2 : ℕ) : ℤ) by
    rw [h, Int.toNat_natCast]
  unfold chamberMixZ chamberMixN s3 s3N
  have hc2 : (bentGraph77 g₀).1.j ≤ (bentGraph77 g₀).1.b ∧
      3 * (bentGraph77 g₀).1.t ≤ (bentGraph77 g₀).1.j ∧
      2 * (bentGraph77 g₀).2 ≤ (bentGraph77 g₀).1.t := h2
  have hc3 : (bentLift77 (K1_13.taylorLength - 4) g₀).1.j ≤ (bentLift77 (K1_13.taylorLength - 4) g₀).1.b ∧
      3 * (bentLift77 (K1_13.taylorLength - 4) g₀).1.t ≤ (bentLift77 (K1_13.taylorLength - 4) g₀).1.j ∧
      2 * (bentLift77 (K1_13.taylorLength - 4) g₀).2 ≤ (bentLift77 (K1_13.taylorLength - 4) g₀).1.t := h3
  have hc4 : (bentLift77 (K1_13.taylorLength - 3) g₀).1.j ≤ (bentLift77 (K1_13.taylorLength - 3) g₀).1.b ∧
      3 * (bentLift77 (K1_13.taylorLength - 3) g₀).1.t ≤ (bentLift77 (K1_13.taylorLength - 3) g₀).1.j ∧
      2 * (bentLift77 (K1_13.taylorLength - 3) g₀).2 ≤ (bentLift77 (K1_13.taylorLength - 3) g₀).1.t := h4
  push_cast [Nat.cast_sub hqb, Nat.cast_sub hqt,
    Nat.cast_sub hc2.1, Nat.cast_sub hc2.2.1, Nat.cast_sub hc2.2.2,
    Nat.cast_sub hc3.1, Nat.cast_sub hc3.2.1, Nat.cast_sub hc3.2.2,
    Nat.cast_sub hc4.1, Nat.cast_sub hc4.2.1, Nat.cast_sub hc4.2.2]
  rfl

/-! ### 1. 316-Shape Predicate & `needL24K` / `pow24K` -/

def isPers24BShape2b (b j t : ℕ) : Bool :=
  decide (1 ≤ t) && decide (t ≤ 3) && decide (3 * t ≤ j) && decide (j ≤ 10) &&
    decide (b ≤ maxPersistentB24B j)

def needL24K (b j t : ℕ) : ℕ :=
  if t = 2 ∧ 8 ≤ j ∧ 4 ≤ b then 67
  else if b = 3 ∧ j = 8 ∧ t = 2 then 159
  else if t = 1 ∧ 5 ≤ j then 182
  else 289

def pow24K (b j t : ℕ) : ℕ := 365 - needL24K b j t

/-! ### 2. `pers_ba_24k_le` via pure-`ℕ` `baFastN` split by `t ∈ {1, 2, 3}` -/

private def checkPersBA24K_t (t : ℕ) : Bool :=
  (List.range 11).all fun j =>
    if 3 * t ≤ j then
      (List.range (maxPersistentB j)).all fun b0 =>
        let b := b0 + 1
        if j - t ≤ 2 * b then
          let L := needL24K b j t + 1
          let g0 := g0Box b j t
          let lhs := 2 * baFastN g0 (chShape ⟨b, j, t⟩) primaryBox24000 +
            L * baFastN g0 (chShape ⟨b, j, t⟩) (chShape ⟨b - 1, j - 3, t - 1⟩)
          let rhs := 1920 * (2 * L) * capW8000 (linWeight 1 5 9 ⟨b, j, t⟩) * CAP_UNIT
          decide (lhs ≤ rhs)
        else true
    else true

private theorem checkPersBA24K_t1 : checkPersBA24K_t 1 = true := by decide +kernel
private theorem checkPersBA24K_t2 : checkPersBA24K_t 2 = true := by decide +kernel
private theorem checkPersBA24K_t3 : checkPersBA24K_t 3 = true := by decide +kernel

theorem pers_ba_24k_le {s : Shape}
    (ht1 : 1 ≤ s.t) (ht3 : s.t ≤ 3) (h3t : 3 * s.t ≤ s.j) (hj10 : s.j ≤ 10)
    (hb1 : 1 ≤ s.b) (hbM : s.b ≤ maxPersistentB s.j) (hjt : s.j - s.t ≤ 2 * s.b) :
    2 * B_A (g0Box s.b s.j s.t) (chShape s) primaryBox24000 +
      (needL24K s.b s.j s.t + 1) * B_A (g0Box s.b s.j s.t) (chShape s)
        (chShape ⟨s.b - 1, s.j - 3, s.t - 1⟩) ≤
      1920 * (2 * (needL24K s.b s.j s.t + 1)) * capW8000 (linWeight 1 5 9 s) * CAP_UNIT := by
  have hg := g0Box_chamber (b_hi := s.b) (j_hi := s.j) ht1
  have hp1 : primaryBox24000.j ≤ primaryBox24000.b ∧ 3 * primaryBox24000.t ≤ primaryBox24000.j := by
    decide
  have hp2 := chShape_chamber (p := ⟨s.b - 1, s.j - 3, s.t - 1⟩) (by dsimp only; omega)
  rw [B_A_eq_baFastN hg.1 hg.2.1 hg.2.2 hp1.1 hp1.2,
    B_A_eq_baFastN hg.1 hg.2.1 hg.2.2 hp2.1 hp2.2]
  rcases s with ⟨b, j, t⟩
  dsimp only at ht1 ht3 h3t hj10 hb1 hbM hjt ⊢
  have hchk : checkPersBA24K_t t = true := by
    have : t = 1 ∨ t = 2 ∨ t = 3 := by omega
    rcases this with rfl | rfl | rfl
    · exact checkPersBA24K_t1
    · exact checkPersBA24K_t2
    · exact checkPersBA24K_t3
  unfold checkPersBA24K_t at hchk
  have h2 := List.all_eq_true.mp hchk j (List.mem_range.mpr (by omega))
  rw [ite_eq_left h3t] at h2
  have h3 := List.all_eq_true.mp h2 (b - 1) (List.mem_range.mpr (by omega))
  simp only [Nat.sub_add_cancel hb1, ite_eq_left hjt] at h3
  exact of_decide_eq_true h3

/-! ### 3. 32-Block Riemann Upper Sum `boxKillBlock24K` (only 32 evals each!) -/

def boxKillBlock24K (sh db dj dt K_max : ℕ) : ℕ :=
  (List.range 32).foldl (fun acc i =>
    let lo := (K_max * i) / 32
    let hi := (K_max * (i + 1)) / 32
    if lo < hi then
      let k := lo + 1
      acc + (hi - lo) * ambCount24000_ub_shift (32160 - k * db) (13920 - k * dj) (4320 - k * dt) (k * db)
    else acc)
    (sh * S4_24000)

theorem boxKillBlock_67_chk : boxKillBlock24K 67 8 16 4 870 < layerNeed24000 - symCount24000 := by decide +kernel
theorem boxKillBlock_159_chk : boxKillBlock24K 159 9 24 6 580 < layerNeed24000 - symCount24000 := by decide +kernel

/-! ### 4. Fast `t2qCost` Table (`bq ≤ 21, jq ∈ 2..4`, pure-`ℕ` `baFastN`!) -/

def t2qCostFormula (bq jq : ℕ) : ℕ :=
  B_A (g0Box bq (jq + 1) 1) (chShape ⟨bq, jq + 1, 1⟩) (chShape ⟨bq, jq, 0⟩) / 1920 + 1 +
    2 * ((1 + 2 * K1_13.taylorLength * (bq - 1)) * (bq * bq)) + 2 * (133671 * (bq * bq))

private def t2qCostFast (bq jq : ℕ) : ℕ :=
  baFastN (g0Box bq (jq + 1) 1) (chShape ⟨bq, jq + 1, 1⟩) (chShape ⟨bq, jq, 0⟩) / 1920 + 1 +
    2 * ((1 + 2 * K1_13.taylorLength * (bq - 1)) * (bq * bq)) + 2 * (133671 * (bq * bq))

private theorem t2qCostFormula_eq_fast (bq jq : ℕ) :
    t2qCostFormula bq jq = t2qCostFast bq jq := by
  unfold t2qCostFormula t2qCostFast
  have hg := g0Box_chamber (b_hi := bq) (j_hi := jq + 1) (t_hi := 1) le_rfl
  have hq := chShape_chamber (p := ⟨bq, jq, 0⟩) (by dsimp only; omega)
  rw [B_A_eq_baFastN hg.1 hg.2.1 hg.2.2 hq.1 hq.2]

private def checkT2qMonoB : Bool :=
  (List.range 20).all fun b0 =>
    let b := b0 + 1
    (List.range 3).all fun j0 =>
      let j := j0 + 2
      decide (t2qCostFast b j ≤ t2qCostFast (b + 1) j)

private def checkT2qMonoJ : Bool :=
  (List.range 21).all fun b0 =>
    let b := b0 + 1
    (List.range 2).all fun j0 =>
      let j := j0 + 2
      decide (t2qCostFast b j ≤ t2qCostFast b (j + 1))

private def checkT2qSuper : Bool :=
  (List.range 20).all fun b10 =>
    let b1 := b10 + 1
    (List.range 20).all fun b20 =>
      let b2 := b20 + 1
      if b1 + b2 ≤ 21 then
        decide (t2qCostFast b1 2 + t2qCostFast b2 2 ≤ t2qCostFast (b1 + b2) 4)
      else true

private theorem checkT2qMonoB_ok : checkT2qMonoB = true := by decide +kernel
private theorem checkT2qMonoJ_ok : checkT2qMonoJ = true := by decide +kernel
private theorem checkT2qSuper_ok : checkT2qSuper = true := by decide +kernel

private theorem t2qCostFast_21_2_le : t2qCostFast 21 2 ≤ 12600000000000 := by decide +kernel
private theorem t2qCostFast_16_3_le : t2qCostFast 16 3 ≤ 12600000000000 := by decide +kernel
private theorem t2qCostFast_9_4_le : t2qCostFast 9 4 ≤ 12600000000000 := by decide +kernel
private theorem t2qCostFast_p382_pair : 2 * t2qCostFast 1 2 ≤ 2600000000000 := by decide +kernel

theorem t2qCostFormula_21_2_le : t2qCostFormula 21 2 ≤ 12600000000000 := by
  rw [t2qCostFormula_eq_fast]; exact t2qCostFast_21_2_le

theorem t2qCostFormula_16_3_le : t2qCostFormula 16 3 ≤ 12600000000000 := by
  rw [t2qCostFormula_eq_fast]; exact t2qCostFast_16_3_le

theorem t2qCostFormula_9_4_le : t2qCostFormula 9 4 ≤ 12600000000000 := by
  rw [t2qCostFormula_eq_fast]; exact t2qCostFast_9_4_le

theorem t2qCostFormula_p382_pair : 2 * t2qCostFormula 1 2 ≤ 2600000000000 := by
  rw [t2qCostFormula_eq_fast]; exact t2qCostFast_p382_pair

theorem t2qCostFormula_mono_b21 {b₁ b₂ j : ℕ} (hb1 : 1 ≤ b₁) (hb : b₁ ≤ b₂) (hb2 : b₂ ≤ 21)
    (hj2 : 2 ≤ j) (hj4 : j ≤ 4) : t2qCostFormula b₁ j ≤ t2qCostFormula b₂ j := by
  rw [t2qCostFormula_eq_fast, t2qCostFormula_eq_fast]
  have hstep : ∀ b, 1 ≤ b → b ≤ 20 → t2qCostFast b j ≤ t2qCostFast (b + 1) j := by
    intro b hb_lo hb_hi
    have h0 := checkT2qMonoB_ok
    unfold checkT2qMonoB at h0
    have h1 := List.all_eq_true.mp h0 (b - 1) (List.mem_range.mpr (by omega))
    simp only [Nat.sub_add_cancel hb_lo] at h1
    have h2 := List.all_eq_true.mp h1 (j - 2) (List.mem_range.mpr (by omega))
    simp only [Nat.sub_add_cancel hj2] at h2
    exact of_decide_eq_true h2
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hb
  induction k with
  | zero => simp
  | succ k ih =>
    exact (ih (by omega) (by omega)).trans (hstep (b₁ + k) (by omega) (by omega))

theorem t2qCostFormula_mono_j21 {b j₁ j₂ : ℕ} (hb1 : 1 ≤ b) (hb21 : b ≤ 21)
    (hj1 : 2 ≤ j₁) (hj : j₁ ≤ j₂) (hj2 : j₂ ≤ 4) : t2qCostFormula b j₁ ≤ t2qCostFormula b j₂ := by
  rw [t2qCostFormula_eq_fast, t2qCostFormula_eq_fast]
  have hstep : ∀ j, 2 ≤ j → j ≤ 3 → t2qCostFast b j ≤ t2qCostFast b (j + 1) := by
    intro j hj_lo hj_hi
    have h0 := checkT2qMonoJ_ok
    unfold checkT2qMonoJ at h0
    have h1 := List.all_eq_true.mp h0 (b - 1) (List.mem_range.mpr (by omega))
    simp only [Nat.sub_add_cancel hb1] at h1
    have h2 := List.all_eq_true.mp h1 (j - 2) (List.mem_range.mpr (by omega))
    simp only [Nat.sub_add_cancel hj_lo] at h2
    exact of_decide_eq_true h2
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  induction k with
  | zero => simp
  | succ k ih =>
    exact (ih (by omega) (by omega)).trans (hstep (j₁ + k) (by omega) (by omega))

theorem t2qCostFormula_superadd21 {b₁ b₂ : ℕ} (hb1 : 1 ≤ b₁) (hb2 : 1 ≤ b₂) (hsum : b₁ + b₂ ≤ 21) :
    t2qCostFormula b₁ 2 + t2qCostFormula b₂ 2 ≤ t2qCostFormula (b₁ + b₂) 4 := by
  rw [t2qCostFormula_eq_fast, t2qCostFormula_eq_fast, t2qCostFormula_eq_fast]
  have h0 := checkT2qSuper_ok
  unfold checkT2qSuper at h0
  have h1 := List.all_eq_true.mp h0 (b₁ - 1) (List.mem_range.mpr (by omega))
  simp only [Nat.sub_add_cancel hb1] at h1
  have h2 := List.all_eq_true.mp h1 (b₂ - 1) (List.mem_range.mpr (by omega))
  simp only [Nat.sub_add_cancel hb2, ite_eq_left hsum, decide_eq_true_eq] at h2
  exact h2

theorem t2qCostFormula_top_le {bR jR : ℕ} (hj8 : 8 ≤ jR) (hj10 : jR ≤ 10)
    (hb3 : 3 ≤ bR) (hbM : bR ≤ maxPersistentB24B jR) :
    t2qCostFormula (bR - 2) (jR - 6) ≤ 12600000000000 := by
  have h8 : maxPersistentB24B 8 = 23 := by decide
  have h9 : maxPersistentB24B 9 = 18 := by decide
  have h10 : maxPersistentB24B 10 = 11 := by decide
  have hcases : jR = 8 ∨ jR = 9 ∨ jR = 10 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact (t2qCostFormula_mono_b21 (by omega) (by omega) (by decide) (by decide) (by decide)).trans t2qCostFormula_21_2_le
  · exact (t2qCostFormula_mono_b21 (by omega) (by omega) (by decide) (by decide) (by decide)).trans t2qCostFormula_16_3_le
  · exact (t2qCostFormula_mono_b21 (by omega) (by omega) (by decide) (by decide) (by decide)).trans t2qCostFormula_9_4_le

end Koala6978.Jet4.Subcase2bAncLeadDefs
