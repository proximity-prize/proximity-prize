import ProximityPrize.SubmissionBinaryLower.FourthRoofPlane48
import ProximityPrize.SubmissionBinaryLower.GroupOfAlphaTerminalLogArithmetic6430
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1R BetaKernel.Table B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
attribute [local irreducible] Ndom
set_option maxHeartbeats 3500000
set_option maxRecDepth 5500

local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}


open Fourth47 Fourth47.Family47 Fourth47.Family47.LinearJet.Pencil.Reduced.Roof47

structure RoofRows48 (x:ℕ→ℚ) (e:ℚ) : Prop where
  low : 0≤ e
  ldet : x 10+x 12+3*e+5≤2*x 1
  lphi : 2*x 13+x 12+5*e+3≤2*x 1
  ldeg : 2*x 13+1≤ x 8+x 9
  lbs : x 9+2*e+2≤ x 1
  fst : 2*(x 17+x 14)+e≤2*x 16+x 1-4 ∨
    4*(x 17+x 14)+3*e≤4*x 16+2*(x 9+x 1-x 13)-x 12-7
  sh : x 11+e≤ x 13+x 1-4 ∨ terminalSmall.Predicate33 x

theorem RoofRows48.cut {x:ℕ→ℚ} {e:ℚ} (h:RoofRows48 x e) (row:DegreeRows x) :
    x 11-x 13-x 1+7/2-x 12/2+e ≤ 0 ∨
      (terminalSmall.Predicate33 x ∧ terminalSmall.Predicate35 x ∧
        4*(x 17+x 14-x 16)-4*x 1+2*x 13+x 12+11+7*e ≤ 0) := by
  have n:=row.p8
  unfold terminalSmall.Predicate8 at n
  rcases h.sh with a|a
  · left;linarith only [a,n]
  rcases row.polar with b|b
  · left
    unfold terminalSmall.Predicate33 at a
    unfold terminalSmall.Predicate34 at b
    linarith only [a,b,h.ldet,h.low]
  right
  refine ⟨a,b,?_⟩
  rcases h.fst with c|c
  · linarith only [c,h.lphi]
  linarith only [c,h.lbs]

end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
