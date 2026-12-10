import ProximityPrize.SubmissionLower.Left2276Bands
import ProximityPrize.SubmissionLower.Z6970H2307OrderPackedTools

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000

namespace Koala6974.Left2276OrderTable

open K1_13 (Shape)
open Height2307Orders (Threshold PrefixEntry prefixFind prefixGood prefixFind_sound
  beforeSlice afterSlice)
open Koala6974.Left2276Base (layerNeed4)

def checkRow2276 (r : Shape) (map : List PrefixEntry) (p : Threshold) : Bool :=
  match prefixFind p.stride (p.m - 1) map with
  | none => false
  | some v => decide (0 < p.m ∧ 0 < p.j ∧ 0 < p.stride ∧
      v + afterSlice p.stride r ⟨p.b, p.j, 0⟩ (p.m - 1) < layerNeed4)

def thresholdValid2276 (r : Shape) (p : Threshold) : Prop :=
  0 < p.m ∧ 0 < p.j ∧ 0 < p.stride ∧
    beforeSlice p.stride r 0 (p.m - 1) + afterSlice p.stride r ⟨p.b, p.j, 0⟩ (p.m - 1) < layerNeed4

theorem valid_of_checkRow2276 (r : Shape) (map : List PrefixEntry) (ps : List Threshold)
    (hm : prefixGood r map = true) (hc : ps.all (checkRow2276 r map) = true) :
    ∀ p ∈ ps, thresholdValid2276 r p := by
  intro p hp
  have ck := List.all_eq_true.mp hc p hp
  cases he : prefixFind p.stride (p.m - 1) map with
  | none => simp [checkRow2276, he] at ck
  | some v =>
    have hpre := prefixFind_sound r map hm he
    have hd := of_decide_eq_true (by simpa only [checkRow2276, he] using ck)
    exact ⟨hd.1, hd.2.1, hd.2.2.1, hpre ▸ hd.2.2.2⟩

end Koala6974.Left2276OrderTable
