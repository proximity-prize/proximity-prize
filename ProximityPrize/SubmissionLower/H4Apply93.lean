/- Adapted for Koala6993 (A = 179506, window 2412..2669) from the 69.92
   middle-window suffix proof (Codex GPT-6 math/integration lanes) and
   gunjoh001's Apache-2.0 sources (8991a39f, d4cc60c3, e02d44a6, c11d6c77). -/
import ProximityPrize.SubmissionLower.H4Quote93
import ProximityPrize.SubmissionLower.H4Helper93

/- Applying the narrow-axis quote without any symmetric assumption on
   the second axis. Codex GPT-6, based on the Layer89 framework from
   gunjoh001 8991a39f-a753-47cb-aeb3-6ecbe7f1583e (Apache-2.0). -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

namespace Koala6978.Band78A1.H4Apply93
noncomputable section
open K1_14 (Jet L Shape)
open K1_14_1 (CRTLift PoleData)
open K1_14_2 (Ambient)
open K1_14_2_2 (RowCaps Active dual FixedPart fixedOn orderOn)
open K1_14_2_2_2_1 (rowCaps_iff)
open K1_14_2_2R (chainCompatible)
open K1_14_3 (NoMovingCommon)
open Koala6978.ShaveS2Core (axisLength)
open Layer89.Tier93
open scoped Classical

abbrev freeShape : Shape := ⟨2851,3962,873,337186⟩
abbrev helperSide : Shape := Dir.sideBank AX93.u 67984

theorem axis_222 {h:ℕ} {D:PoleData h} {Crt:CRTLift D} {word:K1.I→L}
    {S:Finset (Ideal Ambient)} {P H:Jet} (lo:2412≤h) (hi:h≤2669)
    (res:∀ J∈S,Dir.Reserve Crt word AX93.u.shape J)
    (nz:P≠0) (cap:RowCaps P freeShape) (fixed:FixedPart P freeShape)
    (live:∀ J∈S,Active J ∧ dual J)
    (clean:∀ J∈S,¬ fixedOn fixed.equation J)
    (compat:∀ J∈S,chainCompatible P P J)
    (short:Layer89.Ax.wid P 1≤18861)
    (fit:Layer89.Ax.Fit H helperSide 1)
    (safe:NoMovingCommon P H)
    (left:∀ J∈S,orderOn J P 222)
    (right:∀ J∈S,orderOn J H 59) :
    (∑ J∈S,axisLength 1 J)≤4191 := by
  have stage : Layer89.Stage S P helperSide :=
    Layer89.makeStage live (by decide) nz cap (by decide) fixed clean compat
  have hold : Dir.AxHolds S P Crt word AX93.u 1 67984 59 AX93.es H := by
    refine ⟨?_,stage,nz,fit,safe,right,res⟩
    refine ⟨⟨0,0,0⟩,by simp [AX93.es],1,H4Helper93.bank_ok,
      lo,hi,by decide,one_ne_zero,isRelPrime_one_left,⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩,?_⟩
    intro U sub W lt Q mem
    simp
  exact hold.limit (s:=⟨2851,3962,873,18861⟩) short ((rowCaps_iff ..).mp cap).2.1
    (by decide : 222 < K1.p) left (by decide) AX93.result222

#print axioms axis_222
end
end Koala6978.Band78A1.H4Apply93
