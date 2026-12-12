import ProximityPrize.SubmissionLower.Jet4_Subcase2bSound24k_V4
import ProximityPrize.SubmissionLower.Jet4_BinarySum

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000

namespace Koala6977.BinaryLayers
open Koala6978.Jet4.Subcase2bCertBase Koala6978.Jet4.Subcase2bCertBase24k
open Koala6978.Jet4.Subcase2bSound24k Koala6978.Jet4.Subcase2bSound24k_V2
open Koala6978.Jet4.Subcase2bSound24k_V4 Koala6978.Jet4.Subcase2bSound24k_Alpha
open Koala6978.Jet4.Row4Bank24000

def budget : ℕ := 697538101107723082

def aCap (tile : TileCert) (MA1920 : ℕ) (wg : ℕ × ℕ × ℕ) (s : ℕ) : ℕ :=
  match typeAE0FindV4 tile.b_lo tile.j_lo tile.t_lo MA1920 tile.ex_num wg
      (Alpha14.ofList tile.alpha_N.toList) s (s + 1) 0 with
  | none => 0
  | some e =>
    if e == 0 then S4_24000 else min S4_24000
      (ambUb4Fast (B_MAX24000 - e * tile.b_lo) (J_MAX24000 - e * tile.j_lo)
        (T_MAX24000 - e * tile.t_lo) (e * tile.b_lo))

def pass (s v : ℕ) (tail : ℕ × Bool) : Bool :=
  tail.2 && decide ((s-1) * (2*S4_24000+v) + 3*tail.1 < 3*budget)

def checkCut (w : ℕ → ℕ × ℕ × ℕ × ℕ) (tile : TileCert) (s : ℕ) : Bool :=
  let W := tile.b_lo + 5 * tile.j_lo + 9 * tile.t_lo
  let wc := wCapCountN24kV4 w s W
  decide (3 ≤ s ∧ s ≤ maxOrder24000) &&
    (if tile.isTypeA then
      let MA := 1920 * capW8000F (min W W_CAP_EFF_MAX) * CAP_UNIT
      let g := g0Box tile.b_hi tile.j_hi tile.t_hi
      let wg := baLinWeightsFast tile.gram g.b g.j g.t
      pass s (min wc (aCap tile MA wg s))
        (typeALoop24kV4 w tile W MA wg (Alpha14.ofList tile.alpha_N.toList) 2000 s 0 S4_24000 0)
    else
      pass s (min wc (popBpsV4 s tile.bps.toList S4_24000).1)
        (typeBLoop24kV4 w W 1500 s tile.bps.toList S4_24000 0))

end Koala6977.BinaryLayers
