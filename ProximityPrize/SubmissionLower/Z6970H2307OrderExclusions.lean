import ProximityPrize.SubmissionLower.Z6969Pack0851
import ProximityPrize.SubmissionLower.E6970ReceiptBase
import ProximityPrize.SubmissionLower.E6970EulerAnchor
import ProximityPrize.SubmissionLower.Z6970ExpandedCappedArithmetic
import ProximityPrize.SubmissionLower.Fast068
import ProximityPrize.SubmissionLower.Wide50EulerPrimaryFamily
import ProximityPrize.SubmissionLower.Z6970H2307SlopeShape
import ProximityPrize.SubmissionLower.Z6970H2307Inventory
import ProximityPrize.SubmissionLower.Z6970ExpandedGateBox
set_option Elab.async false

-- merged module Z6970H2307CountEndpoint
section Merged_Z6970H2307CountEndpoint
set_option Elab.async false

namespace Height2307Count6970
open K1_13 (Shape)
open Low6969Prices (TrueWeightLE anchorCutoff)
open LowProfile6969 (trueWeight_iff differentialWeight_eq)
open scoped BigOperators Polynomial

theorem count_from_certificates {G : Shape → ℕ} {Gated : ℕ → Shape → Prop}
    (gate : GateProof G Gated) (allocate : Allocation 274779381265980820 179 G Gated)
    (hceil : Height2307Inventory.layerWidth*(Height2307Inventory.layerNeed-1) <
      ExpandedOrderH2307.sourceRank)
    (hfat : Low6969Fat.c2) {cap u del Γ}
    (M : P1.ModelAt cap u del) (F : P1.FamilyAt 179730 M Γ)
    (lo : 1 ≤ M.overhead) (hi : M.overhead ≤ 2307) :
    Γ.card ≤ 274779381266040420 := by
  have messages := Low6969Order.messages_of_family M F hi
  obtain ⟨P,nz,box,active,weight,zero⟩ := LowAnchor6970.anchor_of_family M F hi
  have hw : TrueWeightLE P anchorCutoff := by
    apply (trueWeight_iff P).mpr
    rw [←differentialWeight_eq,←PolynomialDifferential.differentialWeightedDegree]
    exact weight.trans (by decide)
  obtain ⟨book,E,booked,fat⟩ := LowProfile6969.fat_of_family hfat M F lo hi
  exact count_of_data gate allocate messages hceil
    P nz box hw active zero (fun _ ht => Height2307LeadingLeading.lower_count ht) book E booked fat

end Height2307Count6970

end Merged_Z6970H2307CountEndpoint

-- merged module Z6970H2307OrderTypes
section Merged_Z6970H2307OrderTypes

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

namespace Height2307Orders

structure Threshold where
  b : Nat
  j : Nat
  m : Nat
  stride : Nat

def lookup (b j : Nat) : List Threshold → Nat
  | [] => 1
  | p::rest => max (if p.b≤b ∧ p.j≤j then p.m else 1) (lookup b j rest)

end Height2307Orders

end Merged_Z6970H2307OrderTypes

-- merged module Bundle6970_18af1e93c2c85f1a
section Merged_Bundle6970_18af1e93c2c85f1a

section Pack_Z6970H2307OrderData00

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

namespace Height2307Orders

def thresholds0_0 : List Threshold := [⟨1,9,2,512⟩,⟨1,10,7,512⟩,⟨1,11,11,512⟩,⟨1,12,14,512⟩,⟨1,13,17,512⟩,⟨1,14,19,512⟩]

def thresholds0_6 : List Threshold := [⟨1,15,21,512⟩,⟨1,16,23,512⟩,⟨1,17,25,512⟩,⟨1,18,26,512⟩,⟨1,19,27,512⟩,⟨1,20,29,512⟩]

def thresholds0_12 : List Threshold := [⟨1,21,30,512⟩,⟨1,22,31,512⟩,⟨1,24,32,512⟩,⟨1,25,33,512⟩,⟨1,26,34,512⟩,⟨1,28,35,512⟩]

def thresholds0_18 : List Threshold := [⟨1,30,36,512⟩,⟨1,32,37,512⟩,⟨1,34,38,512⟩,⟨1,37,39,512⟩,⟨1,40,40,512⟩,⟨1,44,41,512⟩]

def thresholds0_24 : List Threshold := [⟨1,49,42,512⟩,⟨1,55,43,512⟩,⟨2,9,3,32⟩,⟨2,15,22,128⟩,⟨2,19,28,512⟩,⟨2,23,32,512⟩]

def thresholds0_30 : List Threshold := [⟨2,29,36,32⟩,⟨2,54,43,32⟩,⟨3,10,8,512⟩,⟨3,12,15,512⟩,⟨3,14,20,512⟩,⟨3,31,37,512⟩]

def thresholds0_36 : List Threshold := [⟨3,48,42,64⟩,⟨4,9,4,512⟩,⟨4,11,12,512⟩,⟨4,13,18,512⟩,⟨4,16,24,512⟩,⟨4,18,27,512⟩]

def thresholds0_42 : List Threshold := [⟨4,24,33,128⟩,⟨4,27,35,64⟩,⟨4,36,39,64⟩,⟨5,10,9,128⟩,⟨6,9,5,512⟩,⟨6,11,13,256⟩]

def thresholds0_48 : List Threshold := [⟨6,12,16,512⟩,⟨6,17,26,64⟩,⟨6,43,41,512⟩,⟨7,14,21,512⟩,⟨7,33,38,512⟩,⟨7,39,40,512⟩]

def thresholds0_54 : List Threshold := [⟨8,9,6,512⟩,⟨8,10,10,512⟩,⟨8,13,19,512⟩,⟨8,15,23,512⟩,⟨8,25,34,128⟩,⟨9,11,14,512⟩]

def thresholds0_60 : List Threshold := [⟨9,16,25,64⟩,⟨10,8,2,512⟩,⟨10,9,7,512⟩,⟨10,10,11,512⟩,⟨10,12,17,512⟩,⟨10,19,29,512⟩]

def thresholds0_66 : List Threshold := [⟨10,20,30,512⟩,⟨10,21,31,512⟩,⟨11,8,3,512⟩,⟨11,18,28,512⟩,⟨11,22,32,512⟩,⟨12,9,8,512⟩]

def thresholds0_72 : List Threshold := [⟨12,10,12,512⟩,⟨12,11,15,512⟩,⟨12,13,20,512⟩,⟨12,14,22,512⟩,⟨12,28,36,512⟩,⟨12,53,43,64⟩]

def thresholds0_78 : List Threshold := [⟨13,8,4,512⟩,⟨13,12,18,512⟩,⟨13,15,24,512⟩,⟨13,17,27,512⟩,⟨13,30,37,512⟩,⟨13,47,42,128⟩]

def thresholds0_84 : List Threshold := [⟨14,8,5,512⟩,⟨14,9,9,512⟩,⟨14,23,33,512⟩,⟨14,26,35,512⟩,⟨14,35,39,512⟩,⟨15,9,10,8⟩]

def thresholds0_90 : List Threshold := [⟨15,10,13,512⟩,⟨15,11,16,512⟩,⟨15,16,26,512⟩,⟨16,7,2,512⟩,⟨16,8,6,512⟩,⟨16,12,19,512⟩]

def thresholds0_96 : List Threshold := [⟨16,13,21,512⟩,⟨16,14,23,512⟩,⟨16,32,38,128⟩,⟨16,42,41,512⟩,⟨17,8,7,512⟩,⟨17,9,11,512⟩]

def thresholds0_102 : List Threshold := [⟨17,10,14,512⟩,⟨17,11,17,64⟩,⟨17,38,40,512⟩,⟨18,7,3,512⟩,⟨18,8,8,512⟩,⟨18,15,25,512⟩]

def thresholds0_108 : List Threshold := [⟨18,19,30,512⟩,⟨18,24,34,512⟩,⟨18,60,44,512⟩,⟨19,7,4,512⟩,⟨19,9,12,512⟩,⟨19,10,15,512⟩]

def thresholds0_114 : List Threshold := [⟨19,18,29,512⟩,⟨19,20,31,512⟩,⟨20,7,5,512⟩,⟨20,8,9,512⟩,⟨20,11,18,512⟩,⟨20,12,20,512⟩]

def thresholds0_120 : List Threshold := [⟨20,13,22,512⟩,⟨20,17,28,512⟩,⟨20,21,32,512⟩,⟨21,6,2,512⟩,⟨21,7,6,512⟩,⟨21,8,10,512⟩]

def thresholds0_126 : List Threshold := [⟨21,9,13,512⟩,⟨21,10,16,256⟩,⟨21,14,24,512⟩,⟨21,16,27,512⟩,⟨21,27,36,512⟩,⟨22,6,3,512⟩]

def thresholds0_132 : List Threshold := [⟨22,7,7,512⟩,⟨22,22,33,256⟩,⟨22,29,37,512⟩,⟨22,52,43,512⟩,⟨23,6,4,512⟩,⟨23,7,8,512⟩]

def thresholds0_138 : List Threshold := [⟨23,8,11,512⟩,⟨23,9,14,512⟩,⟨23,11,19,512⟩,⟨23,12,21,512⟩,⟨23,13,23,256⟩,⟨23,15,26,512⟩]

def thresholds0_144 : List Threshold := [⟨23,25,35,512⟩,⟨23,34,39,256⟩,⟨23,46,42,512⟩,⟨24,5,2,512⟩,⟨24,6,5,512⟩,⟨24,7,9,512⟩]

def thresholds0_150 : List Threshold := [⟨24,8,12,512⟩,⟨24,10,17,512⟩,⟨25,5,3,512⟩,⟨25,6,6,512⟩,⟨25,9,15,512⟩,⟨25,14,25,512⟩]

def thresholds0_156 : List Threshold := [⟨25,31,38,512⟩,⟨25,41,41,512⟩,⟨26,5,4,512⟩,⟨26,6,7,512⟩,⟨26,7,10,512⟩,⟨26,8,13,512⟩]

def thresholds0_162 : List Threshold := [⟨26,10,18,512⟩,⟨26,11,20,512⟩,⟨26,12,22,512⟩,⟨26,17,29,512⟩,⟨26,18,30,512⟩,⟨26,23,34,512⟩]

def thresholds0_168 : List Threshold := [⟨26,37,40,512⟩,⟨27,4,3,512⟩,⟨27,5,6,512⟩,⟨27,6,8,512⟩,⟨27,7,11,512⟩,⟨27,8,14,512⟩]

def thresholds0_174 : List Threshold := [⟨27,9,16,512⟩,⟨27,13,24,512⟩,⟨27,16,28,512⟩,⟨27,19,31,512⟩,⟨27,59,44,128⟩,⟨28,4,4,512⟩]

def thresholds0_180 : List Threshold := [⟨28,5,7,512⟩,⟨28,6,9,512⟩,⟨28,7,12,512⟩,⟨28,9,17,32⟩,⟨28,10,19,512⟩,⟨28,15,27,512⟩]

def thresholds0_186 : List Threshold := [⟨28,20,32,512⟩,⟨29,3,2,512⟩,⟨29,4,5,512⟩,⟨29,5,8,512⟩,⟨29,6,10,512⟩,⟨29,7,13,512⟩]

def thresholds0_192 : List Threshold := [⟨29,8,15,512⟩,⟨29,11,21,512⟩,⟨29,12,23,512⟩,⟨29,26,36,16⟩,⟨30,3,4,512⟩,⟨30,4,6,512⟩]

def thresholds0_198 : List Threshold := [⟨30,5,9,512⟩,⟨30,6,11,512⟩,⟨30,8,16,512⟩,⟨30,9,18,512⟩,⟨30,14,26,512⟩,⟨30,21,33,512⟩]

def thresholds0_204 : List Threshold := [⟨30,28,37,512⟩,⟨31,3,5,512⟩,⟨31,4,7,512⟩,⟨31,5,10,512⟩,⟨31,6,12,512⟩,⟨31,7,14,512⟩]

def thresholds0_210 : List Threshold := [⟨31,10,20,512⟩,⟨31,11,22,512⟩,⟨31,13,25,512⟩,⟨31,24,35,512⟩,⟨31,51,43,256⟩,⟨32,3,6,512⟩]

def thresholds0_216 : List Threshold := [⟨32,4,9,32⟩,⟨32,5,11,512⟩,⟨32,6,13,512⟩,⟨32,7,15,512⟩,⟨32,8,17,512⟩,⟨32,9,19,512⟩]

def thresholds0_222 : List Threshold := [⟨32,33,39,512⟩,⟨32,45,42,512⟩,⟨33,3,7,512⟩,⟨33,4,10,512⟩,⟨33,5,12,512⟩,⟨33,6,14,512⟩]

def thresholds0_228 : List Threshold := [⟨33,10,21,512⟩,⟨33,12,24,512⟩,⟨33,15,28,512⟩,⟨33,16,29,512⟩,⟨33,17,30,512⟩,⟨33,22,34,64⟩]

def thresholds0_234 : List Threshold := [⟨33,30,38,64⟩,⟨34,3,8,512⟩,⟨34,7,16,512⟩,⟨34,8,18,512⟩,⟨34,9,20,512⟩,⟨34,11,23,512⟩]

def thresholds0_240 : List Threshold := [⟨34,14,27,512⟩,⟨34,18,31,512⟩,⟨34,36,40,512⟩,⟨34,40,41,512⟩,⟨35,3,10,512⟩,⟨35,4,11,512⟩]

def thresholds0_246 : List Threshold := [⟨35,5,13,512⟩,⟨35,6,15,512⟩,⟨35,7,17,512⟩,⟨35,10,22,512⟩,⟨35,13,26,512⟩,⟨35,19,32,512⟩]

def thresholds0_252 : List Threshold := [⟨36,3,11,128⟩,⟨36,4,12,512⟩,⟨36,5,14,512⟩,⟨36,6,16,512⟩,⟨36,8,19,512⟩,⟨36,9,21,128⟩]

def thresholds0_258 : List Threshold := [⟨36,12,25,512⟩,⟨36,58,44,64⟩,⟨37,4,13,512⟩,⟨37,5,15,512⟩,⟨37,7,18,512⟩,⟨37,8,20,512⟩]

def thresholds0_264 : List Threshold := [⟨37,11,24,512⟩,⟨37,20,33,512⟩,⟨37,25,36,512⟩,⟨38,3,12,512⟩,⟨38,4,14,512⟩,⟨38,5,16,512⟩]

def thresholds0_270 : List Threshold := [⟨38,6,17,512⟩,⟨38,7,19,512⟩,⟨38,10,23,512⟩,⟨38,15,29,16⟩,⟨38,23,35,512⟩,⟨38,27,37,512⟩]

def thresholds0_276 : List Threshold := [⟨39,3,13,512⟩,⟨39,4,15,512⟩,⟨39,6,18,512⟩,⟨39,8,21,512⟩,⟨39,9,22,512⟩,⟨39,12,26,512⟩]

def thresholds0_282 : List Threshold := [⟨39,13,27,512⟩,⟨39,14,28,512⟩,⟨39,16,30,512⟩,⟨40,3,14,512⟩,⟨40,4,16,32⟩,⟨40,5,17,512⟩]

def thresholds0_288 : List Threshold := [⟨40,7,20,512⟩,⟨40,10,24,512⟩,⟨40,11,25,512⟩,⟨40,17,31,512⟩,⟨40,21,34,512⟩,⟨40,32,39,512⟩]

def thresholds0_294 : List Threshold := [⟨40,44,42,256⟩,⟨40,50,43,512⟩,⟨41,3,15,512⟩,⟨41,5,18,512⟩,⟨41,6,19,512⟩,⟨41,9,23,512⟩]

def thresholds0_300 : List Threshold := [⟨41,18,32,512⟩,⟨41,29,38,512⟩,⟨42,3,16,512⟩,⟨42,4,17,512⟩,⟨42,6,20,64⟩,⟨42,7,21,512⟩]

def thresholds0_306 : List Threshold := [⟨42,8,22,512⟩,⟨42,35,40,512⟩,⟨42,39,41,512⟩,⟨43,4,18,512⟩,⟨43,5,19,512⟩,⟨43,9,24,512⟩]

def thresholds0_312 : List Threshold := [⟨43,10,25,512⟩,⟨43,11,26,512⟩,⟨43,12,27,512⟩,⟨43,13,28,512⟩,⟨43,14,29,512⟩,⟨43,19,33,512⟩]

def thresholds0_318 : List Threshold := [⟨44,3,17,512⟩,⟨44,6,21,512⟩,⟨44,7,22,512⟩,⟨44,8,23,512⟩,⟨44,15,30,512⟩,⟨44,24,36,512⟩]

def thresholds0_324 : List Threshold := [⟨45,3,18,512⟩,⟨45,4,19,512⟩,⟨45,5,20,512⟩,⟨45,16,31,512⟩,⟨45,22,35,512⟩,⟨45,26,37,512⟩]

def thresholds0_330 : List Threshold := [⟨45,57,44,256⟩,⟨46,5,21,512⟩,⟨46,6,22,512⟩,⟨46,7,23,512⟩,⟨46,8,24,512⟩,⟨46,9,25,512⟩]

def thresholds0_336 : List Threshold := [⟨46,10,26,512⟩,⟨46,11,27,512⟩,⟨46,12,28,512⟩,⟨46,17,32,512⟩,⟨46,20,34,512⟩,⟨47,3,19,512⟩]

def thresholds0_342 : List Threshold := [⟨47,4,20,512⟩,⟨47,13,29,512⟩,⟨47,31,39,512⟩,⟨48,3,20,512⟩,⟨48,4,21,512⟩,⟨48,5,22,512⟩]

def thresholds0_348 : List Threshold := [⟨48,6,23,512⟩,⟨48,7,24,512⟩,⟨48,14,30,512⟩,⟨48,18,33,512⟩,⟨48,28,38,512⟩,⟨48,43,42,64⟩]

def thresholds0_354 : List Threshold := [⟨48,49,43,128⟩,⟨49,8,25,512⟩,⟨49,9,26,512⟩,⟨49,10,27,512⟩,⟨49,15,31,512⟩,⟨50,3,21,512⟩]

def thresholds0_360 : List Threshold := [⟨50,4,22,512⟩,⟨50,5,23,512⟩,⟨50,11,28,512⟩,⟨50,12,29,512⟩,⟨50,21,35,512⟩,⟨50,23,36,512⟩]

def thresholds0_366 : List Threshold := [⟨50,34,40,512⟩,⟨50,38,41,512⟩,⟨51,6,24,512⟩,⟨51,7,25,512⟩,⟨51,8,26,512⟩,⟨51,13,30,512⟩]

def thresholds0_372 : List Threshold := [⟨51,16,32,512⟩,⟨51,19,34,512⟩,⟨51,25,37,512⟩,⟨52,3,22,512⟩,⟨52,4,23,512⟩,⟨52,9,27,512⟩]

def thresholds0_378 : List Threshold := [⟨52,10,28,512⟩,⟨53,5,24,512⟩,⟨53,6,25,512⟩,⟨53,7,26,512⟩,⟨53,11,29,512⟩,⟨53,14,31,512⟩]

def thresholds0_384 : List Threshold := [⟨53,17,33,512⟩,⟨54,3,23,512⟩,⟨54,8,27,512⟩,⟨54,12,30,512⟩,⟨54,15,32,512⟩,⟨54,30,39,512⟩]

def thresholds0_390 : List Threshold := [⟨54,56,44,512⟩,⟨55,4,24,512⟩,⟨55,5,25,512⟩,⟨55,9,28,512⟩,⟨55,20,35,512⟩,⟨55,27,38,512⟩]

def thresholds0_396 : List Threshold := [⟨56,3,24,512⟩,⟨56,6,26,512⟩,⟨56,7,27,512⟩,⟨56,10,29,512⟩,⟨56,13,31,512⟩,⟨56,18,34,512⟩]

def thresholds0_402 : List Threshold := [⟨56,22,36,512⟩,⟨56,42,42,512⟩,⟨56,48,43,128⟩,⟨57,4,25,512⟩,⟨57,8,28,512⟩,⟨57,11,30,512⟩]

def thresholds0_408 : List Threshold := [⟨57,16,33,512⟩,⟨57,24,37,512⟩,⟨57,33,40,512⟩,⟨57,37,41,512⟩,⟨58,5,26,512⟩,⟨58,6,27,512⟩]

def thresholds0_414 : List Threshold := [⟨58,9,29,512⟩,⟨58,14,32,512⟩,⟨59,3,25,512⟩,⟨59,4,26,512⟩,⟨59,7,28,512⟩,⟨59,12,31,512⟩]

def thresholds0_420 : List Threshold := [⟨60,5,27,512⟩,⟨60,8,29,32⟩,⟨60,10,30,512⟩,⟨60,15,33,512⟩,⟨60,17,34,512⟩,⟨60,19,35,512⟩]

def thresholds0_426 : List Threshold := [⟨60,21,36,512⟩,⟨60,26,38,256⟩,⟨60,29,39,512⟩,⟨61,3,26,512⟩,⟨61,6,28,512⟩,⟨61,11,31,512⟩]

def thresholds0_432 : List Threshold := [⟨61,13,32,512⟩,⟨62,4,27,512⟩,⟨62,9,30,512⟩,⟨62,23,37,512⟩,⟨62,55,44,512⟩,⟨63,5,28,512⟩]

def thresholds0_438 : List Threshold := [⟨63,7,29,512⟩,⟨63,12,32,512⟩,⟨63,14,33,512⟩,⟨63,16,34,512⟩,⟨63,32,40,512⟩,⟨63,41,42,64⟩]

def thresholds0_444 : List Threshold := [⟨64,3,27,512⟩,⟨64,8,30,512⟩,⟨64,10,31,512⟩,⟨64,18,35,512⟩,⟨64,36,41,512⟩,⟨64,47,43,512⟩]

def thresholds0_450 : List Threshold := [⟨65,4,28,512⟩,⟨65,6,29,512⟩,⟨65,20,36,512⟩,⟨66,7,30,512⟩,⟨66,9,31,512⟩,⟨66,11,32,512⟩]

def thresholds0_456 : List Threshold := [⟨66,13,33,512⟩,⟨66,15,34,512⟩,⟨66,25,38,512⟩,⟨66,28,39,512⟩,⟨67,3,28,512⟩,⟨67,5,29,512⟩]

def thresholds0_462 : List Threshold := [⟨67,17,35,512⟩,⟨67,22,37,512⟩,⟨68,4,29,512⟩,⟨68,6,30,512⟩,⟨68,8,31,512⟩,⟨68,10,32,512⟩]

def thresholds0_468 : List Threshold := [⟨68,12,33,256⟩,⟨68,19,36,512⟩,⟨69,14,34,512⟩,⟨69,31,40,512⟩,⟨69,54,44,8⟩,⟨70,3,29,512⟩]

def thresholds0_474 : List Threshold := [⟨70,5,30,512⟩,⟨70,7,31,512⟩,⟨70,9,32,512⟩,⟨70,16,35,512⟩,⟨70,24,38,512⟩,⟨70,35,41,512⟩]

def thresholds0_480 : List Threshold := [⟨70,40,42,512⟩,⟨71,11,33,512⟩,⟨71,21,37,512⟩,⟨71,27,39,512⟩,⟨71,46,43,512⟩,⟨72,4,30,512⟩]

def thresholds0_486 : List Threshold := [⟨72,6,31,512⟩,⟨72,13,34,512⟩,⟨72,18,36,512⟩,⟨73,8,32,512⟩,⟨73,10,33,512⟩,⟨73,15,35,512⟩]

def thresholds0_492 : List Threshold := [⟨74,3,30,512⟩,⟨74,5,31,512⟩,⟨74,12,34,512⟩,⟨74,20,37,512⟩,⟨74,23,38,256⟩,⟨75,7,32,512⟩]

def thresholds0_498 : List Threshold := [⟨75,9,33,512⟩,⟨75,17,36,512⟩,⟨75,30,40,512⟩,⟨76,4,31,512⟩,⟨76,6,32,512⟩,⟨76,11,34,512⟩]

def thresholds0_504 : List Threshold := [⟨76,14,35,512⟩,⟨76,26,39,512⟩,⟨76,34,41,512⟩,⟨77,3,31,512⟩,⟨77,8,33,512⟩,⟨77,39,42,512⟩]

def thresholds0_510 : List Threshold := [⟨77,53,44,512⟩,⟨78,5,32,512⟩,⟨78,13,35,512⟩,⟨78,16,36,512⟩,⟨78,19,37,512⟩,⟨78,22,38,512⟩]

def thresholds0_516 : List Threshold := [⟨78,45,43,512⟩,⟨79,7,33,512⟩,⟨79,10,34,512⟩,⟨80,4,32,512⟩,⟨80,12,35,512⟩,⟨80,15,36,512⟩]

def thresholds0_522 : List Threshold := [⟨80,25,39,512⟩,⟨80,29,40,512⟩,⟨81,6,33,512⟩,⟨81,9,34,512⟩,⟨81,18,37,512⟩,⟨82,3,32,512⟩]

def thresholds0_528 : List Threshold := [⟨82,21,38,512⟩,⟨82,33,41,512⟩,⟨83,5,33,512⟩,⟨83,8,34,512⟩,⟨83,11,35,512⟩,⟨83,14,36,512⟩]

def thresholds0_534 : List Threshold := [⟨83,17,37,512⟩,⟨83,38,42,512⟩,⟨84,24,39,512⟩,⟨84,28,40,512⟩,⟨84,52,44,512⟩,⟨85,4,33,512⟩]

def thresholds0_540 : List Threshold := [⟨85,7,34,512⟩,⟨85,10,35,512⟩,⟨85,13,36,512⟩,⟨85,20,38,512⟩,⟨85,44,43,512⟩,⟨86,3,33,512⟩]

def thresholds0_546 : List Threshold := [⟨86,16,37,512⟩,⟨87,6,34,512⟩,⟨87,9,35,512⟩,⟨87,12,36,256⟩,⟨87,23,39,512⟩,⟨87,32,41,512⟩]

def thresholds0_552 : List Threshold := [⟨88,5,34,512⟩,⟨88,19,38,512⟩,⟨88,27,40,512⟩,⟨88,37,42,512⟩,⟨89,8,35,512⟩,⟨89,15,37,512⟩]

def thresholds0_558 : List Threshold := [⟨90,4,34,512⟩,⟨90,11,36,512⟩,⟨91,7,35,512⟩,⟨91,14,37,512⟩,⟨91,18,38,512⟩,⟨91,22,39,512⟩]

def thresholds0_564 : List Threshold := [⟨91,31,41,512⟩,⟨91,43,43,512⟩,⟨91,51,44,512⟩,⟨92,3,34,512⟩,⟨92,10,36,512⟩,⟨92,26,40,512⟩]

def thresholds0_570 : List Threshold := [⟨93,6,35,512⟩,⟨93,13,37,512⟩,⟨93,17,38,512⟩,⟨94,5,35,512⟩,⟨94,9,36,512⟩,⟨94,21,39,512⟩]

def thresholds0_576 : List Threshold := [⟨94,36,42,512⟩,⟨95,12,37,512⟩,⟨95,25,40,512⟩,⟨95,30,41,512⟩,⟨96,4,35,512⟩,⟨96,8,36,512⟩]

def thresholds0_582 : List Threshold := [⟨96,16,38,512⟩,⟨96,20,39,128⟩,⟨97,42,43,512⟩,⟨97,50,44,512⟩,⟨98,3,35,512⟩,⟨98,7,36,512⟩]

def thresholds0_588 : List Threshold := [⟨98,11,37,512⟩,⟨98,15,38,512⟩,⟨98,35,42,512⟩,⟨99,6,36,512⟩,⟨99,19,39,512⟩,⟨99,24,40,512⟩]

def thresholds0_594 : List Threshold := [⟨99,29,41,512⟩,⟨100,10,37,512⟩,⟨100,14,38,512⟩,⟨101,5,36,512⟩,⟨101,60,45,512⟩,⟨102,9,37,512⟩]

def thresholds0_600 : List Threshold := [⟨102,13,38,512⟩,⟨102,18,39,512⟩,⟨102,23,40,512⟩,⟨102,41,43,512⟩,⟨103,4,36,512⟩,⟨103,8,37,512⟩]

def thresholds0_606 : List Threshold := [⟨103,28,41,512⟩,⟨103,34,42,512⟩,⟨103,49,44,512⟩,⟨104,3,36,512⟩,⟨104,17,39,512⟩,⟨104,22,40,128⟩]

def thresholds0_612 : List Threshold := [⟨105,7,37,512⟩,⟨105,12,38,512⟩,⟨106,27,41,512⟩,⟨107,6,37,512⟩,⟨107,11,38,512⟩,⟨107,16,39,512⟩]

def thresholds0_618 : List Threshold := [⟨107,21,40,512⟩,⟨107,33,42,512⟩,⟨107,40,43,512⟩,⟨107,59,45,512⟩,⟨109,5,37,512⟩,⟨109,10,38,512⟩]

def thresholds0_624 : List Threshold := [⟨109,15,39,512⟩,⟨109,26,41,512⟩,⟨109,48,44,512⟩,⟨110,4,37,512⟩,⟨110,9,38,128⟩,⟨110,20,40,512⟩]

def thresholds0_630 : List Threshold := [⟨111,14,39,512⟩,⟨111,32,42,512⟩,⟨112,3,37,512⟩,⟨112,8,38,512⟩,⟨112,19,40,512⟩,⟨112,25,41,512⟩]

def thresholds0_636 : List Threshold := [⟨112,39,43,512⟩,⟨113,13,39,512⟩,⟨114,7,38,512⟩,⟨114,31,42,512⟩,⟨114,58,45,512⟩,⟨115,12,39,512⟩]

def thresholds0_642 : List Threshold := [⟨115,18,40,512⟩,⟨115,24,41,512⟩,⟨115,47,44,512⟩,⟨116,6,38,512⟩,⟨116,38,43,512⟩,⟨117,11,39,512⟩]

def thresholds0_648 : List Threshold := [⟨117,17,40,512⟩,⟨117,30,42,64⟩,⟨118,5,38,512⟩,⟨118,23,41,512⟩,⟨119,4,38,512⟩,⟨119,10,39,512⟩]

def thresholds0_654 : List Threshold := [⟨119,16,40,512⟩,⟨120,22,41,256⟩,⟨120,37,43,512⟩,⟨120,46,44,512⟩,⟨120,57,45,512⟩,⟨121,3,38,512⟩]

def thresholds0_660 : List Threshold := [⟨121,9,39,512⟩,⟨121,15,40,512⟩,⟨121,29,42,512⟩,⟨123,8,39,512⟩,⟨123,14,40,64⟩,⟨123,21,41,512⟩]

def thresholds0_666 : List Threshold := [⟨124,7,39,64⟩,⟨124,28,42,512⟩,⟨124,36,43,512⟩,⟨124,45,44,16⟩,⟨125,20,41,512⟩,⟨125,56,45,4⟩]

def thresholds0_672 : List Threshold := [⟨126,6,39,512⟩,⟨126,13,40,512⟩,⟨127,12,40,32⟩,⟨127,27,42,512⟩,⟨127,35,43,512⟩,⟨128,5,39,512⟩]

def thresholds0_678 : List Threshold := [⟨128,19,41,512⟩,⟨129,11,40,512⟩,⟨129,26,42,512⟩,⟨129,44,44,512⟩,⟨130,4,39,512⟩,⟨130,18,41,512⟩]

def thresholds0_684 : List Threshold := [⟨131,3,39,512⟩,⟨131,10,40,512⟩,⟨131,34,43,512⟩,⟨131,55,45,512⟩,⟨132,17,41,512⟩,⟨132,25,42,512⟩]

def thresholds0_690 : List Threshold := [⟨133,9,40,512⟩,⟨133,43,44,512⟩,⟨134,16,41,512⟩,⟨134,33,43,512⟩,⟨135,8,40,512⟩,⟨135,24,42,512⟩]

def thresholds0_696 : List Threshold := [⟨136,15,41,512⟩,⟨136,54,45,512⟩,⟨137,7,40,512⟩,⟨137,23,42,512⟩,⟨137,32,43,512⟩,⟨137,42,44,512⟩]

def thresholds0_702 : List Threshold := [⟨138,6,40,512⟩,⟨138,14,41,512⟩,⟨139,22,42,512⟩,⟨140,5,40,512⟩,⟨140,13,41,512⟩,⟨140,31,43,512⟩]

def thresholds0_708 : List Threshold := [⟨141,41,44,512⟩,⟨141,53,45,512⟩,⟨142,4,40,512⟩,⟨142,12,41,512⟩,⟨142,21,42,512⟩,⟨143,3,40,512⟩]

def thresholds0_714 : List Threshold := [⟨143,30,43,512⟩]

def band0 : List Threshold :=
  thresholds0_0 ++
  thresholds0_6 ++
  thresholds0_12 ++
  thresholds0_18 ++
  thresholds0_24 ++
  thresholds0_30 ++
  thresholds0_36 ++
  thresholds0_42 ++
  thresholds0_48 ++
  thresholds0_54 ++
  thresholds0_60 ++
  thresholds0_66 ++
  thresholds0_72 ++
  thresholds0_78 ++
  thresholds0_84 ++
  thresholds0_90 ++
  thresholds0_96 ++
  thresholds0_102 ++
  thresholds0_108 ++
  thresholds0_114 ++
  thresholds0_120 ++
  thresholds0_126 ++
  thresholds0_132 ++
  thresholds0_138 ++
  thresholds0_144 ++
  thresholds0_150 ++
  thresholds0_156 ++
  thresholds0_162 ++
  thresholds0_168 ++
  thresholds0_174 ++
  thresholds0_180 ++
  thresholds0_186 ++
  thresholds0_192 ++
  thresholds0_198 ++
  thresholds0_204 ++
  thresholds0_210 ++
  thresholds0_216 ++
  thresholds0_222 ++
  thresholds0_228 ++
  thresholds0_234 ++
  thresholds0_240 ++
  thresholds0_246 ++
  thresholds0_252 ++
  thresholds0_258 ++
  thresholds0_264 ++
  thresholds0_270 ++
  thresholds0_276 ++
  thresholds0_282 ++
  thresholds0_288 ++
  thresholds0_294 ++
  thresholds0_300 ++
  thresholds0_306 ++
  thresholds0_312 ++
  thresholds0_318 ++
  thresholds0_324 ++
  thresholds0_330 ++
  thresholds0_336 ++
  thresholds0_342 ++
  thresholds0_348 ++
  thresholds0_354 ++
  thresholds0_360 ++
  thresholds0_366 ++
  thresholds0_372 ++
  thresholds0_378 ++
  thresholds0_384 ++
  thresholds0_390 ++
  thresholds0_396 ++
  thresholds0_402 ++
  thresholds0_408 ++
  thresholds0_414 ++
  thresholds0_420 ++
  thresholds0_426 ++
  thresholds0_432 ++
  thresholds0_438 ++
  thresholds0_444 ++
  thresholds0_450 ++
  thresholds0_456 ++
  thresholds0_462 ++
  thresholds0_468 ++
  thresholds0_474 ++
  thresholds0_480 ++
  thresholds0_486 ++
  thresholds0_492 ++
  thresholds0_498 ++
  thresholds0_504 ++
  thresholds0_510 ++
  thresholds0_516 ++
  thresholds0_522 ++
  thresholds0_528 ++
  thresholds0_534 ++
  thresholds0_540 ++
  thresholds0_546 ++
  thresholds0_552 ++
  thresholds0_558 ++
  thresholds0_564 ++
  thresholds0_570 ++
  thresholds0_576 ++
  thresholds0_582 ++
  thresholds0_588 ++
  thresholds0_594 ++
  thresholds0_600 ++
  thresholds0_606 ++
  thresholds0_612 ++
  thresholds0_618 ++
  thresholds0_624 ++
  thresholds0_630 ++
  thresholds0_636 ++
  thresholds0_642 ++
  thresholds0_648 ++
  thresholds0_654 ++
  thresholds0_660 ++
  thresholds0_666 ++
  thresholds0_672 ++
  thresholds0_678 ++
  thresholds0_684 ++
  thresholds0_690 ++
  thresholds0_696 ++
  thresholds0_702 ++
  thresholds0_708 ++
  thresholds0_714

end Height2307Orders
end Pack_Z6970H2307OrderData00

section Pack_Z6970H2307OrderData01

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

namespace Height2307Orders

def thresholds1_0 : List Threshold := [⟨1,6,4,128⟩,⟨1,7,10,512⟩,⟨1,8,16,512⟩,⟨1,9,20,512⟩,⟨1,10,24,32⟩,⟨1,11,26,512⟩]

def thresholds1_6 : List Threshold := [⟨1,12,29,512⟩,⟨1,13,31,512⟩,⟨1,14,33,512⟩,⟨1,15,34,512⟩,⟨1,16,36,512⟩,⟨1,17,37,512⟩]

def thresholds1_12 : List Threshold := [⟨1,18,38,512⟩,⟨1,19,39,512⟩,⟨1,20,40,512⟩,⟨1,21,41,512⟩,⟨1,22,42,512⟩,⟨1,23,43,32⟩]

def thresholds1_18 : List Threshold := [⟨1,25,44,512⟩,⟨1,27,45,512⟩,⟨1,29,46,512⟩,⟨1,31,47,64⟩,⟨1,34,48,128⟩,⟨1,37,49,16⟩]

def thresholds1_24 : List Threshold := [⟨1,42,50,256⟩,⟨1,47,51,128⟩,⟨1,53,52,32⟩,⟨2,7,11,512⟩,⟨2,11,27,512⟩,⟨2,15,35,128⟩]

def thresholds1_30 : List Threshold := [⟨2,41,50,8⟩,⟨3,6,5,512⟩,⟨3,7,12,256⟩,⟨3,8,17,512⟩,⟨3,9,21,512⟩,⟨3,18,39,2⟩]

def thresholds1_36 : List Threshold := [⟨3,19,40,2⟩,⟨3,46,51,8⟩,⟨4,6,6,512⟩,⟨4,12,30,64⟩,⟨4,13,32,128⟩,⟨4,17,38,8⟩]

def thresholds1_42 : List Threshold := [⟨5,6,7,512⟩,⟨5,7,13,512⟩,⟨5,8,18,256⟩,⟨5,9,22,32⟩,⟨5,10,25,512⟩,⟨5,14,34,32⟩]

def thresholds1_48 : List Threshold := [⟨5,20,41,64⟩,⟨5,26,45,32⟩,⟨5,28,46,8⟩,⟨6,11,28,512⟩,⟨6,16,37,32⟩,⟨7,6,8,512⟩]

def thresholds1_54 : List Threshold := [⟨7,7,14,512⟩,⟨7,8,19,64⟩,⟨7,21,42,16⟩,⟨7,24,44,32⟩,⟨8,5,2,512⟩,⟨8,6,9,512⟩]

def thresholds1_60 : List Threshold := [⟨8,7,15,64⟩,⟨8,9,23,256⟩,⟨8,10,26,256⟩,⟨8,33,48,16⟩,⟨8,52,52,4⟩,⟨9,5,3,512⟩]

def thresholds1_66 : List Threshold := [⟨9,6,10,512⟩,⟨9,12,31,256⟩,⟨9,13,33,32⟩,⟨9,15,36,128⟩,⟨10,5,4,512⟩,⟨10,7,16,512⟩]

def thresholds1_72 : List Threshold := [⟨10,8,20,512⟩,⟨10,11,29,512⟩,⟨10,30,47,32⟩,⟨11,5,5,512⟩,⟨11,6,11,512⟩,⟨11,9,24,512⟩]

def thresholds1_78 : List Threshold := [⟨11,10,27,64⟩,⟨11,22,43,16⟩,⟨12,5,6,512⟩,⟨12,6,12,512⟩,⟨12,7,17,512⟩,⟨12,8,21,512⟩]

def thresholds1_84 : List Threshold := [⟨12,14,35,128⟩,⟨12,36,49,16⟩,⟨13,5,7,512⟩,⟨13,6,13,512⟩,⟨13,17,39,1⟩,⟨13,40,50,16⟩]

def thresholds1_90 : List Threshold := [⟨14,5,8,512⟩,⟨14,7,18,512⟩,⟨14,8,22,256⟩,⟨14,9,25,512⟩,⟨14,11,30,512⟩,⟨14,12,32,512⟩]

def thresholds1_96 : List Threshold := [⟨14,16,38,16⟩,⟨14,18,40,128⟩,⟨14,45,51,8⟩,⟨15,4,2,512⟩,⟨15,5,9,512⟩,⟨15,6,14,512⟩]

def thresholds1_102 : List Threshold := [⟨15,10,28,512⟩,⟨15,13,34,128⟩,⟨15,19,41,64⟩,⟨15,25,45,32⟩,⟨16,4,3,512⟩,⟨16,5,10,512⟩]

def thresholds1_108 : List Threshold := [⟨16,6,15,512⟩,⟨16,7,19,512⟩,⟨16,8,23,32⟩,⟨16,15,37,128⟩,⟨16,27,46,32⟩,⟨17,4,5,512⟩]

def thresholds1_114 : List Threshold := [⟨17,5,11,256⟩,⟨17,7,20,64⟩,⟨17,9,26,512⟩,⟨17,20,42,32⟩,⟨17,23,44,32⟩,⟨18,4,6,512⟩]

def thresholds1_120 : List Threshold := [⟨18,6,16,512⟩,⟨18,10,29,128⟩,⟨18,11,31,512⟩,⟨18,12,33,64⟩,⟨18,14,36,128⟩,⟨18,32,48,8⟩]

def thresholds1_126 : List Threshold := [⟨19,4,7,512⟩,⟨19,5,12,512⟩,⟨19,6,17,512⟩,⟨19,7,21,128⟩,⟨19,8,24,512⟩,⟨19,9,27,64⟩]

def thresholds1_132 : List Threshold := [⟨19,51,52,8⟩,⟨20,3,3,512⟩,⟨20,4,8,512⟩,⟨20,5,13,512⟩,⟨20,6,18,32⟩,⟨20,13,35,16⟩]

def thresholds1_138 : List Threshold := [⟨20,29,47,32⟩,⟨21,3,4,512⟩,⟨21,4,10,256⟩,⟨21,5,14,512⟩,⟨21,7,22,256⟩,⟨21,8,25,256⟩]

def thresholds1_144 : List Threshold := [⟨21,21,43,64⟩,⟨22,3,6,512⟩,⟨22,4,11,512⟩,⟨22,5,15,512⟩,⟨22,6,19,512⟩,⟨22,9,28,128⟩]

def thresholds1_150 : List Threshold := [⟨22,10,30,512⟩,⟨22,11,32,256⟩,⟨22,16,39,2⟩,⟨22,35,49,16⟩,⟨23,3,7,512⟩,⟨23,4,12,512⟩]

def thresholds1_156 : List Threshold := [⟨23,5,16,512⟩,⟨23,6,20,32⟩,⟨23,7,23,512⟩,⟨23,12,34,128⟩,⟨23,15,38,64⟩,⟨23,17,40,128⟩]

def thresholds1_162 : List Threshold := [⟨23,39,50,8⟩,⟨24,3,9,512⟩,⟨24,4,13,512⟩,⟨24,5,17,512⟩,⟨24,8,26,512⟩,⟨24,14,37,32⟩]

def thresholds1_168 : List Threshold := [⟨24,18,41,64⟩,⟨24,44,51,8⟩,⟨25,3,10,512⟩,⟨25,4,14,512⟩,⟨25,5,18,128⟩,⟨25,6,21,512⟩]

def thresholds1_174 : List Threshold := [⟨25,7,24,512⟩,⟨25,9,29,128⟩,⟨25,10,31,128⟩,⟨25,24,45,64⟩,⟨25,26,46,8⟩,⟨26,3,11,512⟩]

def thresholds1_180 : List Threshold := [⟨26,4,15,512⟩,⟨26,8,27,512⟩,⟨26,11,33,256⟩,⟨26,13,36,128⟩,⟨26,19,42,32⟩,⟨26,22,44,16⟩]

def thresholds1_186 : List Threshold := [⟨27,3,13,512⟩,⟨27,4,16,512⟩,⟨27,5,19,512⟩,⟨27,6,22,512⟩,⟨27,7,25,512⟩,⟨28,3,14,512⟩]

def thresholds1_192 : List Threshold := [⟨28,4,17,512⟩,⟨28,5,20,512⟩,⟨28,6,23,512⟩,⟨28,8,28,64⟩,⟨28,9,30,128⟩,⟨28,12,35,128⟩]

def thresholds1_198 : List Threshold := [⟨28,31,48,16⟩,⟨29,3,15,512⟩,⟨29,4,18,512⟩,⟨29,5,21,512⟩,⟨29,7,26,512⟩,⟨29,10,32,512⟩]

def thresholds1_204 : List Threshold := [⟨29,28,47,8⟩,⟨29,50,52,4⟩,⟨30,3,16,512⟩,⟨30,4,19,512⟩,⟨30,6,24,512⟩,⟨30,11,34,128⟩]

def thresholds1_210 : List Threshold := [⟨30,15,39,8⟩,⟨30,20,43,64⟩,⟨31,3,17,512⟩,⟨31,4,20,512⟩,⟨31,5,22,512⟩,⟨31,6,25,32⟩]

def thresholds1_216 : List Threshold := [⟨31,7,27,512⟩,⟨31,8,29,512⟩,⟨31,9,31,128⟩,⟨31,14,38,128⟩,⟨31,16,40,64⟩,⟨32,3,18,512⟩]

def thresholds1_222 : List Threshold := [⟨32,5,23,512⟩,⟨32,10,33,64⟩,⟨32,13,37,128⟩,⟨32,17,41,64⟩,⟨32,34,49,16⟩,⟨33,3,19,512⟩]

def thresholds1_228 : List Threshold := [⟨33,4,21,512⟩,⟨33,5,24,64⟩,⟨33,6,26,256⟩,⟨33,7,28,256⟩,⟨33,8,30,32⟩,⟨33,12,36,128⟩]

def thresholds1_234 : List Threshold := [⟨33,23,45,8⟩,⟨33,38,50,16⟩,⟨34,3,20,512⟩,⟨34,4,22,512⟩,⟨34,9,32,128⟩,⟨34,11,35,32⟩]

def thresholds1_240 : List Threshold := [⟨34,18,42,32⟩,⟨34,25,46,16⟩,⟨34,43,51,8⟩,⟨35,3,21,512⟩,⟨35,4,23,512⟩,⟨35,5,25,512⟩]

def thresholds1_246 : List Threshold := [⟨35,6,27,512⟩,⟨35,7,29,128⟩,⟨35,21,44,64⟩,⟨36,4,24,16⟩,⟨36,8,31,256⟩,⟨36,10,34,256⟩]

def thresholds1_252 : List Threshold := [⟨37,3,22,512⟩,⟨37,5,26,512⟩,⟨37,6,28,512⟩,⟨37,9,33,64⟩,⟨37,13,38,8⟩,⟨37,14,39,16⟩]

def thresholds1_258 : List Threshold := [⟨37,30,48,16⟩,⟨38,3,23,512⟩,⟨38,4,25,512⟩,⟨38,5,27,256⟩,⟨38,7,30,512⟩,⟨38,12,37,128⟩]

def thresholds1_264 : List Threshold := [⟨38,15,40,64⟩,⟨38,19,43,64⟩,⟨38,27,47,16⟩,⟨39,3,24,512⟩,⟨39,4,26,32⟩,⟨39,6,29,512⟩]

def thresholds1_270 : List Threshold := [⟨39,8,32,512⟩,⟨39,11,36,256⟩,⟨39,16,41,32⟩,⟨39,49,52,8⟩,⟨40,5,28,512⟩,⟨40,7,31,512⟩]

def thresholds1_276 : List Threshold := [⟨40,10,35,512⟩,⟨41,3,25,512⟩,⟨41,4,27,512⟩,⟨41,6,30,512⟩,⟨41,8,33,8⟩,⟨41,9,34,512⟩]

def thresholds1_282 : List Threshold := [⟨41,17,42,16⟩,⟨41,22,45,8⟩,⟨41,33,49,16⟩,⟨42,3,26,512⟩,⟨42,5,29,512⟩,⟨42,7,32,64⟩]

def thresholds1_288 : List Threshold := [⟨42,20,44,16⟩,⟨42,24,46,4⟩,⟨42,37,50,8⟩,⟨43,4,28,512⟩,⟨43,6,31,256⟩,⟨43,10,36,16⟩]

def thresholds1_294 : List Threshold := [⟨43,11,37,64⟩,⟨43,12,38,128⟩,⟨43,13,39,32⟩,⟨43,42,51,2⟩,⟨44,3,27,512⟩,⟨44,5,30,512⟩]

def thresholds1_300 : List Threshold := [⟨44,8,34,32⟩,⟨44,9,35,256⟩,⟨44,14,40,64⟩,⟨45,3,28,256⟩,⟨45,4,29,512⟩,⟨45,6,32,4⟩]

def thresholds1_306 : List Threshold := [⟨45,7,33,512⟩,⟨45,15,41,8⟩,⟨45,18,43,64⟩,⟨45,29,48,2⟩,⟨45,57,53,8⟩,⟨46,5,31,512⟩]

def thresholds1_312 : List Threshold := [⟨46,26,47,16⟩,⟨47,3,29,512⟩,⟨47,4,30,512⟩,⟨47,9,36,32⟩,⟨47,10,37,16⟩,⟨48,5,32,128⟩]

def thresholds1_318 : List Threshold := [⟨48,6,33,512⟩,⟨48,7,34,512⟩,⟨48,8,35,512⟩,⟨48,11,38,256⟩,⟨48,12,39,64⟩,⟨48,16,42,128⟩]

def thresholds1_324 : List Threshold := [⟨48,48,52,1⟩,⟨49,3,30,512⟩,⟨49,4,31,512⟩,⟨49,13,40,32⟩,⟨49,19,44,32⟩,⟨49,21,45,64⟩]

def thresholds1_330 : List Threshold := [⟨49,32,49,8⟩,⟨50,23,46,32⟩,⟨51,3,31,512⟩,⟨51,4,32,512⟩,⟨51,5,33,512⟩,⟨51,6,34,512⟩]

def thresholds1_336 : List Threshold := [⟨51,7,35,512⟩,⟨51,8,36,512⟩,⟨51,9,37,128⟩,⟨51,14,41,128⟩,⟨51,17,43,64⟩,⟨51,36,50,16⟩]

def thresholds1_342 : List Threshold := [⟨52,10,38,256⟩,⟨52,11,39,16⟩,⟨52,41,51,2⟩,⟨53,3,32,256⟩,⟨53,4,33,128⟩,⟨53,5,34,64⟩]

def thresholds1_348 : List Threshold := [⟨53,6,35,2⟩,⟨53,15,42,64⟩,⟨53,28,48,4⟩,⟨54,7,36,512⟩,⟨54,8,37,64⟩,⟨54,12,40,256⟩]

def thresholds1_354 : List Threshold := [⟨54,25,47,32⟩,⟨54,56,53,2⟩,⟨55,3,33,4⟩,⟨55,9,38,128⟩,⟨55,13,41,16⟩,⟨55,18,44,16⟩]

def thresholds1_360 : List Threshold := [⟨55,20,45,16⟩,⟨56,4,34,512⟩,⟨56,5,35,256⟩,⟨56,10,39,128⟩,⟨56,16,43,16⟩,⟨57,6,36,512⟩]

def thresholds1_366 : List Threshold := [⟨57,7,37,64⟩,⟨57,11,40,8⟩,⟨57,22,46,32⟩,⟨57,31,49,8⟩,⟨58,3,34,256⟩,⟨58,4,35,8⟩]

def thresholds1_372 : List Threshold := [⟨58,8,38,128⟩,⟨58,14,42,128⟩,⟨58,47,52,16⟩,⟨59,5,36,128⟩,⟨59,9,39,64⟩,⟨59,12,41,32⟩]

def thresholds1_378 : List Threshold := [⟨59,35,50,8⟩,⟨60,6,37,256⟩,⟨61,3,35,512⟩,⟨61,4,36,16⟩,⟨61,7,38,256⟩,⟨61,10,40,128⟩]

def thresholds1_384 : List Threshold := [⟨61,15,43,64⟩,⟨61,17,44,128⟩,⟨61,19,45,32⟩,⟨61,24,47,64⟩,⟨61,27,48,32⟩,⟨61,40,51,8⟩]

def thresholds1_390 : List Threshold := [⟨62,5,37,32⟩,⟨62,8,39,64⟩,⟨62,13,42,128⟩,⟨63,11,41,128⟩,⟨63,21,46,32⟩,⟨63,55,53,1⟩]

def thresholds1_396 : List Threshold := [⟨64,3,36,512⟩,⟨64,6,38,512⟩,⟨64,9,40,128⟩,⟨65,4,37,512⟩,⟨65,7,39,128⟩,⟨65,12,42,8⟩]

def thresholds1_402 : List Threshold := [⟨65,14,43,64⟩,⟨65,16,44,32⟩,⟨65,30,49,32⟩,⟨66,5,38,256⟩,⟨66,10,41,128⟩,⟨66,18,45,32⟩]

def thresholds1_408 : List Threshold := [⟨66,46,52,4⟩,⟨67,3,37,256⟩,⟨67,6,39,8⟩,⟨67,8,40,256⟩,⟨67,23,47,32⟩,⟨67,26,48,8⟩]

def thresholds1_414 : List Threshold := [⟨67,34,50,16⟩,⟨68,4,38,64⟩,⟨68,20,46,16⟩,⟨69,7,40,32⟩,⟨69,9,41,128⟩,⟨69,11,42,128⟩]

def thresholds1_420 : List Threshold := [⟨69,13,43,128⟩,⟨69,15,44,32⟩,⟨69,39,51,8⟩,⟨70,3,38,32⟩,⟨70,5,39,256⟩,⟨71,17,45,128⟩]

def thresholds1_426 : List Threshold := [⟨72,4,39,128⟩,⟨72,6,40,128⟩,⟨72,8,41,256⟩,⟨72,10,42,128⟩,⟨72,12,43,64⟩,⟨72,22,47,8⟩]

def thresholds1_432 : List Threshold := [⟨72,29,49,32⟩,⟨72,54,53,2⟩,⟨73,14,44,64⟩,⟨73,19,46,32⟩,⟨73,25,48,2⟩,⟨74,3,39,64⟩]

def thresholds1_438 : List Threshold := [⟨74,5,40,64⟩,⟨74,7,41,64⟩,⟨74,9,42,1⟩,⟨74,33,50,16⟩,⟨74,45,52,2⟩,⟨75,11,43,64⟩]

def thresholds1_444 : List Threshold := [⟨75,16,45,128⟩,⟨76,4,40,32⟩,⟨76,13,44,32⟩,⟨77,6,41,256⟩,⟨77,8,42,64⟩,⟨77,18,46,16⟩]

def thresholds1_450 : List Threshold := [⟨77,21,47,16⟩,⟨77,38,51,16⟩,⟨78,3,40,8⟩,⟨78,10,43,64⟩,⟨78,15,45,32⟩,⟨78,28,49,32⟩]

def thresholds1_456 : List Threshold := [⟨79,5,41,128⟩,⟨79,12,44,16⟩,⟨79,24,48,32⟩,⟨80,7,42,256⟩,⟨81,4,41,64⟩,⟨81,9,43,128⟩]

def thresholds1_462 : List Threshold := [⟨81,17,46,32⟩,⟨81,32,50,16⟩,⟨81,53,53,8⟩,⟨82,6,42,128⟩,⟨82,11,44,32⟩,⟨82,14,45,128⟩]

def thresholds1_468 : List Threshold := [⟨82,20,47,64⟩,⟨82,44,52,4⟩,⟨83,3,41,64⟩,⟨83,8,43,32⟩,⟨84,5,42,64⟩,⟨84,23,48,32⟩]

def thresholds1_474 : List Threshold := [⟨84,27,49,32⟩,⟨84,37,51,16⟩,⟨85,10,44,64⟩,⟨85,13,45,128⟩,⟨85,16,46,64⟩,⟨86,4,42,32⟩]

def thresholds1_480 : List Threshold := [⟨86,7,43,128⟩,⟨86,19,47,64⟩,⟨87,31,50,16⟩,⟨88,3,42,16⟩,⟨88,6,43,128⟩,⟨88,9,44,128⟩]

def thresholds1_486 : List Threshold := [⟨88,12,45,128⟩,⟨88,15,46,32⟩,⟨88,22,48,8⟩,⟨89,18,47,4⟩,⟨89,26,49,32⟩,⟨89,52,53,8⟩]

def thresholds1_492 : List Threshold := [⟨90,5,43,64⟩,⟨90,8,44,64⟩,⟨90,11,45,16⟩,⟨90,36,51,2⟩,⟨90,43,52,16⟩,⟨91,14,46,32⟩]

def thresholds1_498 : List Threshold := [⟨92,4,43,32⟩,⟨92,7,44,16⟩,⟨92,21,48,4⟩,⟨93,10,45,64⟩,⟨93,17,47,32⟩,⟨93,30,50,32⟩]

def thresholds1_504 : List Threshold := [⟨94,3,43,32⟩,⟨94,13,46,32⟩,⟨94,25,49,32⟩,⟨95,6,44,128⟩,⟨95,9,45,8⟩,⟨96,16,47,32⟩]

def thresholds1_510 : List Threshold := [⟨96,20,48,16⟩,⟨97,5,44,128⟩,⟨97,12,46,64⟩,⟨97,35,51,16⟩,⟨97,42,52,8⟩,⟨97,51,53,8⟩]

def thresholds1_516 : List Threshold := [⟨98,8,45,64⟩,⟨98,24,49,32⟩,⟨98,29,50,16⟩,⟨99,4,44,64⟩,⟨99,11,46,8⟩,⟨99,15,47,32⟩]

def thresholds1_522 : List Threshold := [⟨100,7,45,64⟩,⟨100,19,48,64⟩,⟨101,3,44,64⟩,⟨102,6,45,32⟩,⟨102,10,46,64⟩,⟨102,14,47,32⟩]

def thresholds1_528 : List Threshold := [⟨102,23,49,32⟩,⟨102,34,51,1⟩,⟨103,18,48,32⟩,⟨103,28,50,32⟩,⟨103,41,52,2⟩,⟨104,5,45,8⟩]

def thresholds1_534 : List Threshold := [⟨104,9,46,16⟩,⟨104,50,53,4⟩,⟨105,13,47,64⟩,⟨106,4,45,2⟩,⟨106,17,48,16⟩,⟨106,22,49,32⟩]

def thresholds1_540 : List Threshold := [⟨107,8,46,64⟩,⟨107,12,47,8⟩,⟨107,27,50,8⟩,⟨108,3,45,2⟩,⟨108,33,51,16⟩,⟨109,7,46,64⟩]

def thresholds1_546 : List Threshold := [⟨109,16,48,32⟩,⟨109,21,49,16⟩,⟨110,11,47,64⟩,⟨110,40,52,16⟩,⟨111,6,46,32⟩,⟨111,26,50,8⟩]

def thresholds1_552 : List Threshold := [⟨111,49,53,4⟩,⟨112,10,47,16⟩,⟨112,15,48,32⟩,⟨113,5,46,32⟩,⟨113,20,49,64⟩,⟨113,32,51,16⟩]

def thresholds1_558 : List Threshold := [⟨115,4,46,32⟩,⟨115,9,47,64⟩,⟨115,14,48,64⟩,⟨115,25,50,16⟩,⟨115,39,52,1⟩,⟨116,19,49,32⟩]

def thresholds1_564 : List Threshold := [⟨117,3,46,32⟩,⟨117,8,47,64⟩,⟨117,13,48,16⟩,⟨117,31,51,4⟩,⟨118,48,53,8⟩,⟨119,7,47,32⟩]

def thresholds1_570 : List Threshold := [⟨119,18,49,32⟩,⟨119,24,50,32⟩,⟨120,12,48,64⟩,⟨121,6,47,16⟩,⟨121,38,52,8⟩,⟨122,11,48,16⟩]

def thresholds1_576 : List Threshold := [⟨122,17,49,64⟩,⟨122,23,50,16⟩,⟨122,30,51,16⟩,⟨123,5,47,16⟩,⟨124,10,48,1⟩,⟨124,16,49,16⟩]

def thresholds1_582 : List Threshold := [⟨124,47,53,4⟩,⟨125,4,47,16⟩,⟨125,22,50,4⟩,⟨126,29,51,16⟩,⟨126,37,52,8⟩,⟨127,3,47,16⟩]

def thresholds1_588 : List Threshold := [⟨127,9,48,64⟩,⟨127,15,49,32⟩,⟨129,8,48,32⟩,⟨129,14,49,2⟩,⟨129,21,50,32⟩,⟨129,28,51,1⟩]

def thresholds1_594 : List Threshold := [⟨130,46,53,4⟩,⟨131,7,48,32⟩,⟨131,36,52,16⟩,⟨132,13,49,32⟩,⟨132,20,50,32⟩,⟨133,6,48,16⟩]

def thresholds1_600 : List Threshold := [⟨133,27,51,16⟩,⟨134,12,49,8⟩,⟨134,19,50,4⟩,⟨135,5,48,16⟩,⟨135,35,52,8⟩,⟨136,45,53,8⟩]

def thresholds1_606 : List Threshold := [⟨137,4,48,16⟩,⟨137,11,49,64⟩,⟨137,18,50,16⟩,⟨137,26,51,32⟩,⟨139,3,48,32⟩,⟨139,10,49,32⟩]

def thresholds1_612 : List Threshold := [⟨139,34,52,2⟩,⟨140,17,50,32⟩,⟨140,25,51,16⟩,⟨141,9,49,16⟩,⟨141,44,53,4⟩,⟨142,16,50,8⟩]

def thresholds1_618 : List Threshold := [⟨142,57,54,4⟩]

def band1 : List Threshold :=
  thresholds1_0 ++
  thresholds1_6 ++
  thresholds1_12 ++
  thresholds1_18 ++
  thresholds1_24 ++
  thresholds1_30 ++
  thresholds1_36 ++
  thresholds1_42 ++
  thresholds1_48 ++
  thresholds1_54 ++
  thresholds1_60 ++
  thresholds1_66 ++
  thresholds1_72 ++
  thresholds1_78 ++
  thresholds1_84 ++
  thresholds1_90 ++
  thresholds1_96 ++
  thresholds1_102 ++
  thresholds1_108 ++
  thresholds1_114 ++
  thresholds1_120 ++
  thresholds1_126 ++
  thresholds1_132 ++
  thresholds1_138 ++
  thresholds1_144 ++
  thresholds1_150 ++
  thresholds1_156 ++
  thresholds1_162 ++
  thresholds1_168 ++
  thresholds1_174 ++
  thresholds1_180 ++
  thresholds1_186 ++
  thresholds1_192 ++
  thresholds1_198 ++
  thresholds1_204 ++
  thresholds1_210 ++
  thresholds1_216 ++
  thresholds1_222 ++
  thresholds1_228 ++
  thresholds1_234 ++
  thresholds1_240 ++
  thresholds1_246 ++
  thresholds1_252 ++
  thresholds1_258 ++
  thresholds1_264 ++
  thresholds1_270 ++
  thresholds1_276 ++
  thresholds1_282 ++
  thresholds1_288 ++
  thresholds1_294 ++
  thresholds1_300 ++
  thresholds1_306 ++
  thresholds1_312 ++
  thresholds1_318 ++
  thresholds1_324 ++
  thresholds1_330 ++
  thresholds1_336 ++
  thresholds1_342 ++
  thresholds1_348 ++
  thresholds1_354 ++
  thresholds1_360 ++
  thresholds1_366 ++
  thresholds1_372 ++
  thresholds1_378 ++
  thresholds1_384 ++
  thresholds1_390 ++
  thresholds1_396 ++
  thresholds1_402 ++
  thresholds1_408 ++
  thresholds1_414 ++
  thresholds1_420 ++
  thresholds1_426 ++
  thresholds1_432 ++
  thresholds1_438 ++
  thresholds1_444 ++
  thresholds1_450 ++
  thresholds1_456 ++
  thresholds1_462 ++
  thresholds1_468 ++
  thresholds1_474 ++
  thresholds1_480 ++
  thresholds1_486 ++
  thresholds1_492 ++
  thresholds1_498 ++
  thresholds1_504 ++
  thresholds1_510 ++
  thresholds1_516 ++
  thresholds1_522 ++
  thresholds1_528 ++
  thresholds1_534 ++
  thresholds1_540 ++
  thresholds1_546 ++
  thresholds1_552 ++
  thresholds1_558 ++
  thresholds1_564 ++
  thresholds1_570 ++
  thresholds1_576 ++
  thresholds1_582 ++
  thresholds1_588 ++
  thresholds1_594 ++
  thresholds1_600 ++
  thresholds1_606 ++
  thresholds1_612 ++
  thresholds1_618

end Height2307Orders
end Pack_Z6970H2307OrderData01

section Pack_Z6970H2307OrderData02

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

namespace Height2307Orders

def thresholds2_0 : List Threshold := [⟨1,6,4,512⟩,⟨1,7,11,512⟩,⟨1,8,17,32⟩,⟨1,9,21,512⟩,⟨1,10,24,512⟩,⟨1,11,27,512⟩]

def thresholds2_6 : List Threshold := [⟨1,12,30,128⟩,⟨1,13,32,512⟩,⟨1,14,34,16⟩,⟨1,15,35,512⟩,⟨1,16,37,32⟩,⟨1,17,38,512⟩]

def thresholds2_12 : List Threshold := [⟨1,18,39,512⟩,⟨1,19,40,512⟩,⟨1,20,41,512⟩,⟨1,21,42,256⟩,⟨1,23,43,512⟩,⟨1,24,44,512⟩]

def thresholds2_18 : List Threshold := [⟨1,26,45,512⟩,⟨1,28,46,512⟩,⟨1,30,47,512⟩,⟨1,32,48,32⟩,⟨1,35,49,16⟩,⟨1,39,50,128⟩]

def thresholds2_24 : List Threshold := [⟨1,44,51,256⟩,⟨1,49,52,32⟩,⟨1,57,53,128⟩,⟨2,6,5,512⟩,⟨2,7,12,512⟩,⟨2,10,25,64⟩]

def thresholds2_30 : List Threshold := [⟨2,22,43,16⟩,⟨2,56,53,8⟩,⟨3,6,6,512⟩,⟨3,9,22,32⟩,⟨3,11,28,256⟩,⟨3,27,46,32⟩]

def thresholds2_36 : List Threshold := [⟨3,43,51,16⟩,⟨4,6,7,512⟩,⟨4,7,13,512⟩,⟨4,8,18,512⟩,⟨4,15,36,64⟩,⟨4,25,45,32⟩]

def thresholds2_42 : List Threshold := [⟨5,6,8,512⟩,⟨5,7,14,512⟩,⟨5,29,47,32⟩,⟨6,8,19,512⟩,⟨6,9,23,256⟩,⟨6,10,26,512⟩]

def thresholds2_48 : List Threshold := [⟨6,12,31,256⟩,⟨6,13,33,256⟩,⟨7,5,2,512⟩,⟨7,6,9,512⟩,⟨7,7,15,512⟩,⟨7,11,29,512⟩]

def thresholds2_54 : List Threshold := [⟨7,14,35,4⟩,⟨7,18,40,16⟩,⟨7,23,44,16⟩,⟨8,5,3,512⟩,⟨8,6,10,512⟩,⟨8,8,20,512⟩]

def thresholds2_60 : List Threshold := [⟨8,17,39,128⟩,⟨8,19,41,64⟩,⟨8,38,50,16⟩,⟨9,5,4,512⟩,⟨9,6,11,512⟩,⟨9,7,16,512⟩]

def thresholds2_66 : List Threshold := [⟨9,9,24,512⟩,⟨9,10,27,512⟩,⟨9,16,38,64⟩,⟨9,20,42,4⟩,⟨9,48,52,2⟩,⟨10,5,5,512⟩]

def thresholds2_72 : List Threshold := [⟨10,7,17,128⟩,⟨10,8,21,512⟩,⟨10,12,32,64⟩,⟨11,5,6,512⟩,⟨11,6,12,512⟩,⟨11,9,25,2⟩]

def thresholds2_78 : List Threshold := [⟨11,11,30,512⟩,⟨11,13,34,64⟩,⟨11,15,37,64⟩,⟨11,31,48,16⟩,⟨11,34,49,4⟩,⟨12,5,7,512⟩]

def thresholds2_84 : List Threshold := [⟨12,6,13,512⟩,⟨12,7,18,512⟩,⟨12,8,22,256⟩,⟨12,10,28,128⟩,⟨12,21,43,4⟩,⟨13,5,8,512⟩]

def thresholds2_90 : List Threshold := [⟨13,6,14,512⟩,⟨13,26,46,32⟩,⟨13,42,51,8⟩,⟨13,55,53,8⟩,⟨14,4,2,512⟩,⟨14,5,9,512⟩]

def thresholds2_96 : List Threshold := [⟨14,7,19,512⟩,⟨14,8,23,4⟩,⟨14,9,26,128⟩,⟨14,14,36,256⟩,⟨14,24,45,32⟩,⟨15,4,4,32⟩]

def thresholds2_102 : List Threshold := [⟨15,5,10,512⟩,⟨15,6,15,512⟩,⟨15,10,29,8⟩,⟨15,11,31,512⟩,⟨15,12,33,256⟩,⟨15,28,47,16⟩]

def thresholds2_108 : List Threshold := [⟨16,4,5,512⟩,⟨16,5,11,512⟩,⟨16,6,16,512⟩,⟨16,7,20,512⟩,⟨17,4,6,512⟩,⟨17,5,12,512⟩]

def thresholds2_114 : List Threshold := [⟨17,6,17,16⟩,⟨17,8,24,512⟩,⟨17,9,27,256⟩,⟨17,13,35,256⟩,⟨17,16,39,64⟩,⟨17,17,40,128⟩]

def thresholds2_120 : List Threshold := [⟨17,18,41,16⟩,⟨17,22,44,32⟩,⟨18,4,7,512⟩,⟨18,5,13,512⟩,⟨18,7,21,512⟩,⟨18,15,38,32⟩]

def thresholds2_126 : List Threshold := [⟨18,37,50,8⟩,⟨19,3,3,512⟩,⟨19,4,9,512⟩,⟨19,5,14,256⟩,⟨19,6,18,512⟩,⟨19,7,22,64⟩]

def thresholds2_132 : List Threshold := [⟨19,8,25,512⟩,⟨19,10,30,512⟩,⟨19,11,32,512⟩,⟨19,19,42,64⟩,⟨20,3,5,256⟩,⟨20,4,10,512⟩]

def thresholds2_138 : List Threshold := [⟨20,5,15,16⟩,⟨20,6,19,128⟩,⟨20,9,28,512⟩,⟨20,12,34,512⟩,⟨20,14,37,128⟩,⟨20,47,52,8⟩]

def thresholds2_144 : List Threshold := [⟨21,3,6,512⟩,⟨21,4,11,512⟩,⟨21,7,23,256⟩,⟨21,8,26,64⟩,⟨21,30,48,32⟩,⟨21,33,49,4⟩]

def thresholds2_150 : List Threshold := [⟨22,3,8,512⟩,⟨22,4,12,512⟩,⟨22,5,16,512⟩,⟨22,6,20,512⟩,⟨22,10,31,64⟩,⟨22,13,36,128⟩]

def thresholds2_156 : List Threshold := [⟨22,20,43,64⟩,⟨23,3,9,512⟩,⟨23,4,13,512⟩,⟨23,5,17,512⟩,⟨23,6,21,256⟩,⟨23,7,24,512⟩]

def thresholds2_162 : List Threshold := [⟨23,9,29,512⟩,⟨23,11,33,512⟩,⟨23,23,45,16⟩,⟨23,25,46,64⟩,⟨23,41,51,4⟩,⟨23,54,53,8⟩]

def thresholds2_168 : List Threshold := [⟨24,3,10,512⟩,⟨24,4,14,512⟩,⟨24,5,18,512⟩,⟨24,8,27,512⟩,⟨24,12,35,32⟩,⟨25,3,12,512⟩]

def thresholds2_174 : List Threshold := [⟨25,4,15,512⟩,⟨25,5,19,512⟩,⟨25,6,22,512⟩,⟨25,7,25,512⟩,⟨25,15,39,16⟩,⟨25,16,40,32⟩]

def thresholds2_180 : List Threshold := [⟨25,27,47,32⟩,⟨26,3,13,512⟩,⟨26,4,16,512⟩,⟨26,5,20,256⟩,⟨26,6,23,128⟩,⟨26,8,28,256⟩]

def thresholds2_186 : List Threshold := [⟨26,9,30,512⟩,⟨26,10,32,512⟩,⟨26,14,38,32⟩,⟨26,17,41,64⟩,⟨26,21,44,32⟩,⟨27,3,14,512⟩]

def thresholds2_192 : List Threshold := [⟨27,4,17,512⟩,⟨27,7,26,512⟩,⟨27,11,34,256⟩,⟨27,18,42,16⟩,⟨28,3,15,512⟩,⟨28,4,18,512⟩]

def thresholds2_198 : List Threshold := [⟨28,5,21,512⟩,⟨28,6,24,512⟩,⟨28,13,37,256⟩,⟨28,36,50,16⟩,⟨29,3,16,512⟩,⟨29,4,19,512⟩]

def thresholds2_204 : List Threshold := [⟨29,5,22,512⟩,⟨29,7,27,512⟩,⟨29,8,29,512⟩,⟨29,9,31,512⟩,⟨29,10,33,64⟩,⟨29,12,36,64⟩]

def thresholds2_210 : List Threshold := [⟨30,3,17,512⟩,⟨30,4,20,512⟩,⟨30,5,23,512⟩,⟨30,6,25,512⟩,⟨30,19,43,32⟩,⟨30,29,48,16⟩]

def thresholds2_216 : List Threshold := [⟨30,46,52,8⟩,⟨31,3,18,512⟩,⟨31,4,21,512⟩,⟨31,6,26,256⟩,⟨31,7,28,512⟩,⟨31,8,30,512⟩]

def thresholds2_222 : List Threshold := [⟨31,11,35,128⟩,⟨31,24,46,8⟩,⟨31,32,49,32⟩,⟨32,3,19,512⟩,⟨32,4,22,512⟩,⟨32,5,24,512⟩]

def thresholds2_228 : List Threshold := [⟨32,9,32,512⟩,⟨32,22,45,64⟩,⟨33,3,20,512⟩,⟨33,4,23,128⟩,⟨33,5,25,512⟩,⟨33,6,27,512⟩]

def thresholds2_234 : List Threshold := [⟨33,7,29,512⟩,⟨33,10,34,256⟩,⟨33,13,38,64⟩,⟨33,14,39,128⟩,⟨33,15,40,128⟩,⟨33,16,41,8⟩]

def thresholds2_240 : List Threshold := [⟨33,26,47,4⟩,⟨33,40,51,16⟩,⟨33,53,53,8⟩,⟨34,3,21,512⟩,⟨34,8,31,512⟩,⟨34,12,37,128⟩]

def thresholds2_246 : List Threshold := [⟨34,20,44,32⟩,⟨35,3,22,512⟩,⟨35,4,24,512⟩,⟨35,5,26,512⟩,⟨35,6,28,512⟩,⟨35,7,30,128⟩]

def thresholds2_252 : List Threshold := [⟨35,9,33,512⟩,⟨35,11,36,64⟩,⟨35,17,42,64⟩,⟨36,3,23,512⟩,⟨36,4,25,512⟩,⟨36,5,27,256⟩]

def thresholds2_258 : List Threshold := [⟨36,8,32,256⟩,⟨36,10,35,8⟩,⟨37,3,24,256⟩,⟨37,6,29,512⟩,⟨37,7,31,4⟩,⟨37,35,50,8⟩]

def thresholds2_264 : List Threshold := [⟨38,4,26,512⟩,⟨38,5,28,512⟩,⟨38,9,34,512⟩,⟨38,18,43,128⟩,⟨39,3,25,512⟩,⟨39,4,27,512⟩]

def thresholds2_270 : List Threshold := [⟨39,6,30,512⟩,⟨39,8,33,512⟩,⟨39,12,38,128⟩,⟨39,13,39,128⟩,⟨39,14,40,64⟩,⟨39,23,46,4⟩]

def thresholds2_276 : List Threshold := [⟨39,28,48,32⟩,⟨39,45,52,4⟩,⟨40,3,26,512⟩,⟨40,5,29,512⟩,⟨40,7,32,512⟩,⟨40,10,36,128⟩]

def thresholds2_282 : List Threshold := [⟨40,11,37,512⟩,⟨40,15,41,64⟩,⟨40,21,45,64⟩,⟨40,31,49,32⟩,⟨41,4,28,512⟩,⟨41,6,31,512⟩]

def thresholds2_288 : List Threshold := [⟨41,9,35,512⟩,⟨41,19,44,4⟩,⟨42,3,27,512⟩,⟨42,4,29,16⟩,⟨42,5,30,512⟩,⟨42,7,33,64⟩]

def thresholds2_294 : List Threshold := [⟨42,8,34,512⟩,⟨42,16,42,128⟩,⟨42,25,47,64⟩,⟨42,39,51,8⟩,⟨42,52,53,1⟩,⟨43,3,28,512⟩]

def thresholds2_300 : List Threshold := [⟨43,6,32,512⟩,⟨44,4,30,128⟩,⟨44,5,31,512⟩,⟨44,9,36,128⟩,⟨44,10,37,256⟩,⟨44,11,38,128⟩]

def thresholds2_306 : List Threshold := [⟨44,12,39,128⟩,⟨44,17,43,16⟩,⟨45,3,29,512⟩,⟨45,6,33,64⟩,⟨45,7,34,512⟩,⟨45,8,35,512⟩]

def thresholds2_312 : List Threshold := [⟨45,13,40,256⟩,⟨46,4,31,128⟩,⟨46,5,32,512⟩,⟨46,14,41,128⟩,⟨46,34,50,16⟩,⟨47,3,30,512⟩]

def thresholds2_318 : List Threshold := [⟨47,20,45,64⟩,⟨47,22,46,32⟩,⟨47,27,48,32⟩,⟨48,4,32,64⟩,⟨48,5,33,256⟩,⟨48,6,34,512⟩]

def thresholds2_324 : List Threshold := [⟨48,7,35,512⟩,⟨48,8,36,512⟩,⟨48,9,37,512⟩,⟨48,10,38,128⟩,⟨48,11,39,8⟩,⟨48,15,42,128⟩]

def thresholds2_330 : List Threshold := [⟨48,18,44,64⟩,⟨48,30,49,32⟩,⟨48,44,52,4⟩,⟨49,3,31,512⟩,⟨49,12,40,32⟩,⟨49,24,47,32⟩]

def thresholds2_336 : List Threshold := [⟨50,16,43,32⟩,⟨51,3,32,512⟩,⟨51,4,33,512⟩,⟨51,5,34,512⟩,⟨51,6,35,512⟩,⟨51,7,36,512⟩]

def thresholds2_342 : List Threshold := [⟨51,8,37,256⟩,⟨51,9,38,8⟩,⟨51,13,41,256⟩,⟨51,38,51,16⟩,⟨52,10,39,64⟩,⟨52,14,42,4⟩]

def thresholds2_348 : List Threshold := [⟨52,51,53,8⟩,⟨53,3,33,512⟩,⟨53,4,34,512⟩,⟨53,5,35,128⟩,⟨53,6,36,1⟩,⟨53,11,40,64⟩]

def thresholds2_354 : List Threshold := [⟨53,19,45,32⟩,⟨53,21,46,2⟩,⟨54,7,37,256⟩,⟨54,17,44,128⟩,⟨54,26,48,16⟩,⟨54,33,50,16⟩]

def thresholds2_360 : List Threshold := [⟨55,3,34,128⟩,⟨55,8,38,512⟩,⟨55,9,39,4⟩,⟨55,12,41,256⟩,⟨55,15,43,64⟩,⟨55,29,49,2⟩]

def thresholds2_366 : List Threshold := [⟨56,4,35,512⟩,⟨56,5,36,256⟩,⟨56,23,47,32⟩,⟨57,6,37,512⟩,⟨57,7,38,16⟩,⟨57,10,40,256⟩]

def thresholds2_372 : List Threshold := [⟨57,13,42,128⟩,⟨57,43,52,8⟩,⟨58,3,35,512⟩,⟨58,4,36,64⟩,⟨58,8,39,8⟩,⟨58,11,41,32⟩]

def thresholds2_378 : List Threshold := [⟨59,5,37,128⟩,⟨59,14,43,8⟩,⟨59,16,44,128⟩,⟨59,18,45,128⟩,⟨59,20,46,8⟩,⟨59,37,51,16⟩]

def thresholds2_384 : List Threshold := [⟨60,6,38,256⟩,⟨60,9,40,256⟩,⟨60,12,42,4⟩,⟨61,3,36,512⟩,⟨61,4,37,32⟩,⟨61,7,39,128⟩]

def thresholds2_390 : List Threshold := [⟨61,25,48,32⟩,⟨61,50,53,8⟩,⟨62,5,38,16⟩,⟨62,10,41,256⟩,⟨62,22,47,32⟩,⟨62,32,50,32⟩]

def thresholds2_396 : List Threshold := [⟨63,8,40,256⟩,⟨63,13,43,32⟩,⟨63,15,44,64⟩,⟨63,17,45,16⟩,⟨63,28,49,32⟩,⟨64,3,37,512⟩]

def thresholds2_402 : List Threshold := [⟨64,6,39,512⟩,⟨64,11,42,128⟩,⟨65,4,38,512⟩,⟨65,7,40,64⟩,⟨65,9,41,256⟩,⟨65,19,46,64⟩]

def thresholds2_408 : List Threshold := [⟨65,42,52,4⟩,⟨66,5,39,128⟩,⟨67,3,38,256⟩,⟨67,8,41,64⟩,⟨67,10,42,128⟩,⟨67,12,43,128⟩]

def thresholds2_414 : List Threshold := [⟨67,14,44,128⟩,⟨67,24,48,32⟩,⟨67,36,51,16⟩,⟨68,4,39,64⟩,⟨68,6,40,256⟩,⟨68,16,45,128⟩]

def thresholds2_420 : List Threshold := [⟨68,21,47,64⟩,⟨69,18,46,16⟩,⟨69,27,49,16⟩,⟨69,31,50,32⟩,⟨69,49,53,8⟩,⟨70,3,39,16⟩]

def thresholds2_426 : List Threshold := [⟨70,5,40,128⟩,⟨70,7,41,256⟩,⟨70,9,42,256⟩,⟨70,11,43,128⟩,⟨70,13,44,32⟩,⟨71,15,45,8⟩]

def thresholds2_432 : List Threshold := [⟨72,4,40,64⟩,⟨72,6,41,64⟩,⟨72,8,42,32⟩,⟨72,20,47,8⟩,⟨73,10,43,128⟩,⟨73,12,44,2⟩]

def thresholds2_438 : List Threshold := [⟨73,17,46,8⟩,⟨73,23,48,64⟩,⟨73,41,52,8⟩,⟨74,3,40,32⟩,⟨74,35,51,16⟩,⟨75,5,41,512⟩]

def thresholds2_444 : List Threshold := [⟨75,7,42,128⟩,⟨75,9,43,16⟩,⟨75,14,45,64⟩,⟨75,26,49,16⟩,⟨75,30,50,8⟩,⟨76,11,44,8⟩]

def thresholds2_450 : List Threshold := [⟨77,4,41,256⟩,⟨77,6,42,64⟩,⟨77,16,46,32⟩,⟨77,19,47,64⟩,⟨77,48,53,4⟩,⟨78,8,43,128⟩]

def thresholds2_456 : List Threshold := [⟨78,13,45,64⟩,⟨78,22,48,64⟩,⟨79,3,41,256⟩,⟨79,5,42,16⟩,⟨79,10,44,64⟩,⟨80,7,43,16⟩]

def thresholds2_462 : List Threshold := [⟨80,25,49,4⟩,⟨80,40,52,1⟩,⟨81,12,45,64⟩,⟨81,15,46,128⟩,⟨81,18,47,64⟩,⟨81,29,50,8⟩]

def thresholds2_468 : List Threshold := [⟨81,34,51,32⟩,⟨82,4,42,256⟩,⟨82,9,44,128⟩,⟨82,21,48,32⟩,⟨83,6,43,256⟩,⟨84,3,42,256⟩]

def thresholds2_474 : List Threshold := [⟨84,8,44,32⟩,⟨84,11,45,128⟩,⟨84,14,46,128⟩,⟨84,17,47,16⟩,⟨85,5,43,128⟩,⟨85,24,49,16⟩]

def thresholds2_480 : List Threshold := [⟨85,47,53,8⟩,⟨86,10,45,4⟩,⟨86,20,48,32⟩,⟨86,57,54,8⟩,⟨87,4,43,128⟩,⟨87,7,44,128⟩]

def thresholds2_486 : List Threshold := [⟨87,13,46,128⟩,⟨87,28,50,32⟩,⟨87,33,51,16⟩,⟨87,39,52,2⟩,⟨88,16,47,64⟩,⟨89,3,43,128⟩]

def thresholds2_492 : List Threshold := [⟨89,6,44,128⟩,⟨89,9,45,64⟩,⟨90,12,46,128⟩,⟨90,19,48,64⟩,⟨90,23,49,64⟩,⟨91,5,44,64⟩]

def thresholds2_498 : List Threshold := [⟨91,8,45,16⟩,⟨91,15,47,64⟩,⟨92,11,46,32⟩,⟨92,27,50,32⟩,⟨92,46,53,4⟩,⟨93,4,44,64⟩]

def thresholds2_504 : List Threshold := [⟨93,18,48,16⟩,⟨93,32,51,16⟩,⟨94,7,45,128⟩,⟨94,14,47,64⟩,⟨94,22,49,32⟩,⟨94,38,52,8⟩]

def thresholds2_510 : List Threshold := [⟨94,56,54,8⟩,⟨95,3,44,64⟩,⟨95,10,46,128⟩,⟨96,6,45,128⟩,⟨96,13,47,1⟩,⟨96,17,48,4⟩]

def thresholds2_516 : List Threshold := [⟨96,26,50,4⟩,⟨97,9,46,64⟩,⟨97,21,49,2⟩,⟨98,5,45,64⟩,⟨98,31,51,16⟩,⟨99,8,46,8⟩]

def thresholds2_522 : List Threshold := [⟨99,12,47,32⟩,⟨99,16,48,2⟩,⟨99,45,53,4⟩,⟨100,4,45,64⟩,⟨100,37,52,8⟩,⟨101,20,49,32⟩]

def thresholds2_528 : List Threshold := [⟨101,25,50,32⟩,⟨101,55,54,2⟩,⟨102,3,45,64⟩,⟨102,7,46,128⟩,⟨102,11,47,128⟩,⟨102,15,48,8⟩]

def thresholds2_534 : List Threshold := [⟨103,30,51,16⟩,⟨104,6,46,128⟩,⟨104,10,47,32⟩,⟨104,19,49,16⟩,⟨105,14,48,32⟩,⟨105,24,50,32⟩]

def thresholds2_540 : List Threshold := [⟨106,5,46,64⟩,⟨106,9,47,4⟩,⟨106,36,52,16⟩,⟨106,44,53,8⟩,⟨107,18,49,8⟩,⟨108,4,46,64⟩]

def thresholds2_546 : List Threshold := [⟨108,13,48,64⟩,⟨108,23,50,16⟩,⟨108,29,51,32⟩,⟨109,8,47,64⟩,⟨109,54,54,8⟩,⟨110,3,46,64⟩]

def thresholds2_552 : List Threshold := [⟨110,12,48,16⟩,⟨110,17,49,16⟩,⟨111,7,47,64⟩,⟨111,35,52,8⟩,⟨112,22,50,32⟩,⟨112,28,51,32⟩]

def thresholds2_558 : List Threshold := [⟨112,43,53,4⟩,⟨113,6,47,64⟩,⟨113,11,48,64⟩,⟨113,16,49,32⟩,⟨115,5,47,32⟩,⟨115,10,48,32⟩]

def thresholds2_564 : List Threshold := [⟨115,21,50,32⟩,⟨116,15,49,64⟩,⟨116,27,51,32⟩,⟨116,34,52,16⟩,⟨116,53,54,8⟩,⟨117,4,47,64⟩]

def thresholds2_570 : List Threshold := [⟨117,9,48,16⟩,⟨118,14,49,8⟩,⟨118,20,50,32⟩,⟨118,42,53,8⟩,⟨119,3,47,64⟩,⟨119,26,51,2⟩]

def thresholds2_576 : List Threshold := [⟨120,8,48,128⟩,⟨121,13,49,32⟩,⟨121,19,50,32⟩,⟨121,33,52,32⟩,⟨122,7,48,64⟩,⟨122,52,54,2⟩]

def thresholds2_582 : List Threshold := [⟨123,12,49,16⟩,⟨123,25,51,16⟩,⟨124,6,48,64⟩,⟨124,18,50,32⟩,⟨124,41,53,16⟩,⟨125,32,52,16⟩]

def thresholds2_588 : List Threshold := [⟨126,5,48,64⟩,⟨126,11,49,64⟩,⟨126,24,51,8⟩,⟨127,17,50,64⟩,⟨128,4,48,64⟩,⟨128,10,49,32⟩]

def thresholds2_594 : List Threshold := [⟨129,16,50,16⟩,⟨129,23,51,2⟩,⟨129,31,52,16⟩,⟨129,40,53,16⟩,⟨129,51,54,8⟩,⟨130,3,48,64⟩]

def thresholds2_600 : List Threshold := [⟨130,9,49,32⟩,⟨132,8,49,16⟩,⟨132,15,50,32⟩,⟨133,22,51,32⟩,⟨133,30,52,32⟩,⟨134,7,49,8⟩]

def thresholds2_606 : List Threshold := [⟨134,14,50,16⟩,⟨134,39,53,16⟩,⟨135,21,51,4⟩,⟨135,50,54,8⟩,⟨136,6,49,8⟩,⟨136,29,52,8⟩]

def thresholds2_612 : List Threshold := [⟨137,13,50,64⟩,⟨138,5,49,8⟩,⟨138,20,51,8⟩,⟨138,38,53,8⟩,⟨139,12,50,32⟩,⟨140,4,49,16⟩]

def thresholds2_618 : List Threshold := [⟨140,28,52,32⟩,⟨140,49,54,1⟩,⟨141,11,50,16⟩,⟨141,19,51,32⟩]

def band2 : List Threshold :=
  thresholds2_0 ++
  thresholds2_6 ++
  thresholds2_12 ++
  thresholds2_18 ++
  thresholds2_24 ++
  thresholds2_30 ++
  thresholds2_36 ++
  thresholds2_42 ++
  thresholds2_48 ++
  thresholds2_54 ++
  thresholds2_60 ++
  thresholds2_66 ++
  thresholds2_72 ++
  thresholds2_78 ++
  thresholds2_84 ++
  thresholds2_90 ++
  thresholds2_96 ++
  thresholds2_102 ++
  thresholds2_108 ++
  thresholds2_114 ++
  thresholds2_120 ++
  thresholds2_126 ++
  thresholds2_132 ++
  thresholds2_138 ++
  thresholds2_144 ++
  thresholds2_150 ++
  thresholds2_156 ++
  thresholds2_162 ++
  thresholds2_168 ++
  thresholds2_174 ++
  thresholds2_180 ++
  thresholds2_186 ++
  thresholds2_192 ++
  thresholds2_198 ++
  thresholds2_204 ++
  thresholds2_210 ++
  thresholds2_216 ++
  thresholds2_222 ++
  thresholds2_228 ++
  thresholds2_234 ++
  thresholds2_240 ++
  thresholds2_246 ++
  thresholds2_252 ++
  thresholds2_258 ++
  thresholds2_264 ++
  thresholds2_270 ++
  thresholds2_276 ++
  thresholds2_282 ++
  thresholds2_288 ++
  thresholds2_294 ++
  thresholds2_300 ++
  thresholds2_306 ++
  thresholds2_312 ++
  thresholds2_318 ++
  thresholds2_324 ++
  thresholds2_330 ++
  thresholds2_336 ++
  thresholds2_342 ++
  thresholds2_348 ++
  thresholds2_354 ++
  thresholds2_360 ++
  thresholds2_366 ++
  thresholds2_372 ++
  thresholds2_378 ++
  thresholds2_384 ++
  thresholds2_390 ++
  thresholds2_396 ++
  thresholds2_402 ++
  thresholds2_408 ++
  thresholds2_414 ++
  thresholds2_420 ++
  thresholds2_426 ++
  thresholds2_432 ++
  thresholds2_438 ++
  thresholds2_444 ++
  thresholds2_450 ++
  thresholds2_456 ++
  thresholds2_462 ++
  thresholds2_468 ++
  thresholds2_474 ++
  thresholds2_480 ++
  thresholds2_486 ++
  thresholds2_492 ++
  thresholds2_498 ++
  thresholds2_504 ++
  thresholds2_510 ++
  thresholds2_516 ++
  thresholds2_522 ++
  thresholds2_528 ++
  thresholds2_534 ++
  thresholds2_540 ++
  thresholds2_546 ++
  thresholds2_552 ++
  thresholds2_558 ++
  thresholds2_564 ++
  thresholds2_570 ++
  thresholds2_576 ++
  thresholds2_582 ++
  thresholds2_588 ++
  thresholds2_594 ++
  thresholds2_600 ++
  thresholds2_606 ++
  thresholds2_612 ++
  thresholds2_618

end Height2307Orders
end Pack_Z6970H2307OrderData02

section Pack_Z6970H2307OrderData03

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

namespace Height2307Orders

def thresholds3_0 : List Threshold := [⟨1,6,5,512⟩,⟨1,7,12,512⟩,⟨1,8,17,512⟩,⟨1,9,22,32⟩,⟨1,10,25,512⟩,⟨1,11,28,512⟩]

def thresholds3_6 : List Threshold := [⟨1,12,30,512⟩,⟨1,13,32,512⟩,⟨1,14,34,512⟩,⟨1,15,36,512⟩,⟨1,16,37,512⟩,⟨1,17,38,512⟩]

def thresholds3_12 : List Threshold := [⟨1,18,40,64⟩,⟨1,19,41,64⟩,⟨1,21,42,512⟩,⟨1,22,43,512⟩,⟨1,23,44,512⟩,⟨1,25,45,512⟩]

def thresholds3_18 : List Threshold := [⟨1,26,46,64⟩,⟨1,28,47,32⟩,⟨1,31,48,512⟩,⟨1,34,49,512⟩,⟨1,37,50,512⟩,⟨1,41,51,256⟩]

def thresholds3_24 : List Threshold := [⟨1,46,52,256⟩,⟨1,52,53,128⟩,⟨2,6,6,512⟩,⟨2,7,13,512⟩,⟨2,8,18,512⟩,⟨2,12,31,8⟩]

def thresholds3_30 : List Threshold := [⟨2,13,33,64⟩,⟨2,17,39,64⟩,⟨2,20,42,64⟩,⟨2,33,49,32⟩,⟨3,6,7,512⟩,⟨3,10,26,128⟩]

def thresholds3_36 : List Threshold := [⟨3,14,35,32⟩,⟨3,24,45,32⟩,⟨4,6,8,512⟩,⟨4,7,14,512⟩,⟨4,8,19,512⟩,⟨4,9,23,512⟩]

def thresholds3_42 : List Threshold := [⟨4,11,29,256⟩,⟨4,16,38,128⟩,⟨4,21,43,32⟩,⟨4,30,48,8⟩,⟨4,40,51,1⟩,⟨4,45,52,16⟩]

def thresholds3_48 : List Threshold := [⟨5,6,9,256⟩,⟨5,7,15,32⟩,⟨5,36,50,16⟩,⟨6,5,2,512⟩,⟨6,8,20,512⟩,⟨6,10,27,64⟩]

def thresholds3_54 : List Threshold := [⟨6,15,37,8⟩,⟨6,51,53,4⟩,⟨7,5,3,512⟩,⟨7,6,10,512⟩,⟨7,7,16,512⟩,⟨7,9,24,512⟩]

def thresholds3_60 : List Threshold := [⟨7,12,32,256⟩,⟨7,13,34,32⟩,⟨8,5,4,512⟩,⟨8,6,11,512⟩,⟨8,8,21,256⟩,⟨8,11,30,512⟩]

def thresholds3_66 : List Threshold := [⟨8,22,44,64⟩,⟨9,5,5,512⟩,⟨9,6,12,512⟩,⟨9,7,17,512⟩,⟨9,9,25,128⟩,⟨9,14,36,16⟩]

def thresholds3_72 : List Threshold := [⟨10,5,6,512⟩,⟨10,8,22,128⟩,⟨10,10,28,512⟩,⟨11,5,7,512⟩,⟨11,6,13,512⟩,⟨11,7,18,512⟩]

def thresholds3_78 : List Threshold := [⟨11,12,33,1⟩,⟨11,17,40,128⟩,⟨11,18,41,128⟩,⟨11,25,46,64⟩,⟨11,27,47,32⟩,⟨12,5,8,512⟩]

def thresholds3_84 : List Threshold := [⟨12,6,14,512⟩,⟨12,7,19,256⟩,⟨12,9,26,512⟩,⟨12,11,31,512⟩,⟨12,16,39,128⟩,⟨12,19,42,128⟩]

def thresholds3_90 : List Threshold := [⟨12,32,49,16⟩,⟨13,4,2,512⟩,⟨13,5,9,512⟩,⟨13,6,15,512⟩,⟨13,8,23,512⟩,⟨13,10,29,512⟩]

def thresholds3_96 : List Threshold := [⟨13,13,35,256⟩,⟨13,15,38,32⟩,⟨13,23,45,32⟩,⟨14,4,4,512⟩,⟨14,5,10,512⟩,⟨14,7,20,512⟩]

def thresholds3_102 : List Threshold := [⟨14,20,43,64⟩,⟨14,29,48,4⟩,⟨14,44,52,8⟩,⟨15,4,5,512⟩,⟨15,5,11,512⟩,⟨15,6,16,512⟩]

def thresholds3_108 : List Threshold := [⟨15,8,24,512⟩,⟨15,9,27,512⟩,⟨15,14,37,1⟩,⟨15,35,50,16⟩,⟨15,39,51,16⟩,⟨16,4,6,512⟩]

def thresholds3_114 : List Threshold := [⟨16,5,12,512⟩,⟨16,6,17,512⟩,⟨16,7,21,512⟩,⟨16,10,30,128⟩,⟨16,11,32,512⟩,⟨16,12,34,128⟩]

def thresholds3_120 : List Threshold := [⟨17,4,8,256⟩,⟨17,5,13,512⟩,⟨17,6,18,128⟩,⟨17,8,25,512⟩,⟨17,9,28,8⟩,⟨17,21,44,32⟩]

def thresholds3_126 : List Threshold := [⟨17,50,53,16⟩,⟨18,3,3,512⟩,⟨18,4,9,512⟩,⟨18,5,14,512⟩,⟨18,7,22,512⟩,⟨18,13,36,128⟩]

def thresholds3_132 : List Threshold := [⟨19,3,5,512⟩,⟨19,4,10,512⟩,⟨19,5,15,512⟩,⟨19,6,19,512⟩,⟨19,7,23,64⟩,⟨19,8,26,128⟩]

def thresholds3_138 : List Threshold := [⟨19,10,31,2⟩,⟨20,3,6,512⟩,⟨20,4,11,512⟩,⟨20,5,16,512⟩,⟨20,6,20,512⟩,⟨20,9,29,128⟩]

def thresholds3_144 : List Threshold := [⟨20,11,33,512⟩,⟨20,15,39,16⟩,⟨20,16,40,128⟩,⟨20,17,41,128⟩,⟨20,24,46,16⟩,⟨20,26,47,2⟩]

def thresholds3_150 : List Threshold := [⟨21,3,8,512⟩,⟨21,4,12,512⟩,⟨21,5,17,512⟩,⟨21,7,24,256⟩,⟨21,12,35,256⟩,⟨21,18,42,128⟩]

def thresholds3_156 : List Threshold := [⟨22,3,9,512⟩,⟨22,4,14,512⟩,⟨22,5,18,128⟩,⟨22,6,21,512⟩,⟨22,8,27,512⟩,⟨22,14,38,256⟩]

def thresholds3_162 : List Threshold := [⟨22,22,45,32⟩,⟨22,31,49,32⟩,⟨23,3,11,512⟩,⟨23,4,15,512⟩,⟨23,6,22,512⟩,⟨23,7,25,512⟩]

def thresholds3_168 : List Threshold := [⟨23,9,30,256⟩,⟨23,10,32,512⟩,⟨23,13,37,16⟩,⟨23,19,43,128⟩,⟨24,3,12,512⟩,⟨24,4,16,512⟩]

def thresholds3_174 : List Threshold := [⟨24,5,19,512⟩,⟨24,8,28,512⟩,⟨24,11,34,512⟩,⟨24,28,48,32⟩,⟨24,38,51,1⟩,⟨24,43,52,8⟩]

def thresholds3_180 : List Threshold := [⟨25,3,13,512⟩,⟨25,4,17,512⟩,⟨25,5,20,512⟩,⟨25,6,23,512⟩,⟨25,7,26,512⟩,⟨25,12,36,8⟩]

def thresholds3_186 : List Threshold := [⟨25,34,50,32⟩,⟨26,3,15,128⟩,⟨26,4,18,512⟩,⟨26,5,21,512⟩,⟨26,6,24,512⟩,⟨26,8,29,128⟩]

def thresholds3_192 : List Threshold := [⟨26,9,31,512⟩,⟨26,10,33,64⟩,⟨26,20,44,64⟩,⟨27,3,16,512⟩,⟨27,4,19,512⟩,⟨27,5,22,512⟩]

def thresholds3_198 : List Threshold := [⟨27,7,27,512⟩,⟨27,15,40,8⟩,⟨27,49,53,16⟩,⟨28,3,17,512⟩,⟨28,4,20,512⟩,⟨28,6,25,512⟩]

def thresholds3_204 : List Threshold := [⟨28,11,35,512⟩,⟨28,14,39,128⟩,⟨28,16,41,128⟩,⟨29,3,18,512⟩,⟨29,4,21,512⟩,⟨29,5,23,512⟩]

def thresholds3_210 : List Threshold := [⟨29,6,26,128⟩,⟨29,7,28,512⟩,⟨29,8,30,512⟩,⟨29,9,32,512⟩,⟨29,13,38,128⟩,⟨29,17,42,128⟩]

def thresholds3_216 : List Threshold := [⟨29,23,46,32⟩,⟨29,25,47,8⟩,⟨29,57,54,8⟩,⟨30,3,19,512⟩,⟨30,4,22,16⟩,⟨30,5,24,512⟩]

def thresholds3_222 : List Threshold := [⟨30,10,34,512⟩,⟨30,12,37,64⟩,⟨31,3,20,512⟩,⟨31,5,25,256⟩,⟨31,6,27,512⟩,⟨31,7,29,512⟩]

def thresholds3_228 : List Threshold := [⟨31,8,31,512⟩,⟨31,18,43,128⟩,⟨31,21,45,64⟩,⟨31,30,49,32⟩,⟨32,3,21,512⟩,⟨32,4,23,512⟩]

def thresholds3_234 : List Threshold := [⟨32,9,33,512⟩,⟨32,11,36,512⟩,⟨33,3,22,512⟩,⟨33,4,24,512⟩,⟨33,5,26,512⟩,⟨33,6,28,512⟩]

def thresholds3_240 : List Threshold := [⟨33,7,30,512⟩,⟨33,10,35,64⟩,⟨33,27,48,64⟩,⟨33,42,52,2⟩,⟨34,3,23,256⟩,⟨34,4,25,512⟩]

def thresholds3_246 : List Threshold := [⟨34,5,27,256⟩,⟨34,8,32,512⟩,⟨34,13,39,4⟩,⟨34,14,40,32⟩,⟨34,19,44,128⟩,⟨34,33,50,32⟩]

def thresholds3_252 : List Threshold := [⟨34,37,51,16⟩,⟨35,6,29,512⟩,⟨35,7,31,512⟩,⟨35,9,34,512⟩,⟨35,12,38,128⟩,⟨35,15,41,128⟩]

def thresholds3_258 : List Threshold := [⟨36,3,24,512⟩,⟨36,4,26,512⟩,⟨36,5,28,512⟩,⟨36,6,30,32⟩,⟨36,8,33,256⟩,⟨36,11,37,256⟩]

def thresholds3_264 : List Threshold := [⟨36,16,42,128⟩,⟨36,48,53,8⟩,⟨37,3,25,512⟩,⟨37,4,27,512⟩,⟨37,7,32,64⟩,⟨37,10,36,256⟩]

def thresholds3_270 : List Threshold := [⟨37,22,46,64⟩,⟨37,24,47,4⟩,⟨38,3,26,512⟩,⟨38,5,29,512⟩,⟨38,6,31,32⟩,⟨38,9,35,512⟩]

def thresholds3_276 : List Threshold := [⟨38,17,43,128⟩,⟨38,20,45,32⟩,⟨38,56,54,4⟩,⟨39,4,28,512⟩,⟨39,5,30,32⟩,⟨39,8,34,512⟩]

def thresholds3_282 : List Threshold := [⟨39,29,49,8⟩,⟨40,3,27,512⟩,⟨40,4,29,128⟩,⟨40,7,33,512⟩,⟨40,11,38,128⟩,⟨40,12,39,128⟩]

def thresholds3_288 : List Threshold := [⟨40,13,40,64⟩,⟨41,3,28,512⟩,⟨41,5,31,128⟩,⟨41,6,32,512⟩,⟨41,9,36,256⟩,⟨41,10,37,512⟩]

def thresholds3_294 : List Threshold := [⟨41,14,41,256⟩,⟨41,18,44,128⟩,⟨41,26,48,32⟩,⟨42,4,30,512⟩,⟨42,7,34,128⟩,⟨42,8,35,512⟩]

def thresholds3_300 : List Threshold := [⟨42,15,42,128⟩,⟨42,32,50,16⟩,⟨42,41,52,2⟩,⟨43,3,29,512⟩,⟨43,5,32,64⟩,⟨43,6,33,512⟩]

def thresholds3_306 : List Threshold := [⟨43,36,51,32⟩,⟨44,3,30,16⟩,⟨44,4,31,512⟩,⟨44,9,37,32⟩,⟨44,10,38,32⟩,⟨44,16,43,64⟩]

def thresholds3_312 : List Threshold := [⟨44,21,46,32⟩,⟨45,6,34,256⟩,⟨45,7,35,512⟩,⟨45,8,36,512⟩,⟨45,11,39,512⟩,⟨45,12,40,128⟩]

def thresholds3_318 : List Threshold := [⟨45,19,45,64⟩,⟨45,23,47,32⟩,⟨45,47,53,4⟩,⟨46,3,31,256⟩,⟨46,4,32,512⟩,⟨46,5,33,512⟩]

def thresholds3_324 : List Threshold := [⟨46,13,41,128⟩,⟨47,14,42,64⟩,⟨47,17,44,64⟩,⟨47,28,49,16⟩,⟨48,3,32,256⟩,⟨48,4,33,512⟩]

def thresholds3_330 : List Threshold := [⟨48,5,34,512⟩,⟨48,6,35,512⟩,⟨48,7,36,512⟩,⟨48,8,37,512⟩,⟨48,9,38,256⟩,⟨48,10,39,32⟩]

def thresholds3_336 : List Threshold := [⟨48,25,48,16⟩,⟨48,55,54,8⟩,⟨49,11,40,128⟩,⟨49,15,43,32⟩,⟨50,3,33,128⟩,⟨50,4,34,128⟩]

def thresholds3_342 : List Threshold := [⟨50,5,35,64⟩,⟨50,6,36,16⟩,⟨50,12,41,64⟩,⟨50,31,50,16⟩,⟨51,7,37,512⟩,⟨51,8,38,128⟩]

def thresholds3_348 : List Threshold := [⟨51,18,45,64⟩,⟨51,20,46,128⟩,⟨51,35,51,16⟩,⟨51,40,52,8⟩,⟨52,9,39,512⟩,⟨52,13,42,256⟩]

def thresholds3_354 : List Threshold := [⟨52,16,44,32⟩,⟨52,22,47,64⟩,⟨53,3,34,512⟩,⟨53,4,35,512⟩,⟨53,5,36,512⟩,⟨53,6,37,32⟩]

def thresholds3_360 : List Threshold := [⟨53,10,40,512⟩,⟨54,7,38,256⟩,⟨54,11,41,256⟩,⟨54,14,43,128⟩,⟨54,27,49,4⟩,⟨54,46,53,8⟩]

def thresholds3_366 : List Threshold := [⟨55,3,35,512⟩,⟨55,4,36,64⟩,⟨55,8,39,512⟩,⟨55,24,48,32⟩,⟨56,5,37,512⟩,⟨56,9,40,256⟩]

def thresholds3_372 : List Threshold := [⟨56,12,42,256⟩,⟨56,17,45,32⟩,⟨56,19,46,16⟩,⟨57,6,38,512⟩,⟨57,10,41,64⟩,⟨57,15,44,128⟩]

def thresholds3_378 : List Threshold := [⟨57,54,54,8⟩,⟨58,3,36,512⟩,⟨58,4,37,128⟩,⟨58,7,39,512⟩,⟨58,13,43,128⟩,⟨58,21,47,64⟩]

def thresholds3_384 : List Threshold := [⟨58,30,50,32⟩,⟨59,5,38,256⟩,⟨59,8,40,512⟩,⟨59,11,42,128⟩,⟨59,34,51,32⟩,⟨59,39,52,8⟩]

def thresholds3_390 : List Threshold := [⟨60,3,37,64⟩,⟨60,6,39,256⟩,⟨60,9,41,64⟩,⟨61,4,38,128⟩,⟨61,7,40,32⟩,⟨61,12,43,16⟩]

def thresholds3_396 : List Threshold := [⟨61,14,44,128⟩,⟨61,16,45,128⟩,⟨61,18,46,16⟩,⟨61,23,48,16⟩,⟨61,26,49,16⟩,⟨62,5,39,32⟩]

def thresholds3_402 : List Threshold := [⟨62,10,42,64⟩,⟨62,45,53,4⟩,⟨63,3,38,32⟩,⟨63,8,41,128⟩,⟨63,20,47,32⟩,⟨64,6,40,256⟩]

def thresholds3_408 : List Threshold := [⟨64,29,50,4⟩,⟨65,4,39,512⟩,⟨65,9,42,128⟩,⟨65,11,43,256⟩,⟨65,13,44,256⟩,⟨65,15,45,128⟩]

def thresholds3_414 : List Threshold := [⟨65,53,54,4⟩,⟨66,5,40,128⟩,⟨66,7,41,512⟩,⟨66,17,46,128⟩,⟨66,33,51,16⟩,⟨67,3,39,512⟩]

def thresholds3_420 : List Threshold := [⟨67,22,48,64⟩,⟨67,25,49,16⟩,⟨67,38,52,16⟩,⟨68,4,40,64⟩,⟨68,6,41,256⟩,⟨68,8,42,256⟩]

def thresholds3_426 : List Threshold := [⟨68,10,43,256⟩,⟨68,12,44,128⟩,⟨68,14,45,16⟩,⟨68,19,47,64⟩,⟨70,3,40,32⟩,⟨70,5,41,64⟩]

def thresholds3_432 : List Threshold := [⟨70,7,42,64⟩,⟨70,9,43,32⟩,⟨70,16,46,128⟩,⟨70,44,53,4⟩,⟨71,11,44,128⟩,⟨71,28,50,32⟩]

def thresholds3_438 : List Threshold := [⟨72,4,41,32⟩,⟨72,13,45,128⟩,⟨72,18,47,32⟩,⟨72,21,48,64⟩,⟨73,6,42,512⟩,⟨73,8,43,128⟩]

def thresholds3_444 : List Threshold := [⟨73,15,46,16⟩,⟨73,24,49,64⟩,⟨73,32,51,32⟩,⟨73,52,54,1⟩,⟨74,3,41,16⟩,⟨74,10,44,256⟩]

def thresholds3_450 : List Threshold := [⟨74,37,52,16⟩,⟨75,5,42,256⟩,⟨75,7,43,32⟩,⟨75,12,45,128⟩,⟨76,9,44,64⟩,⟨76,17,47,64⟩]

def thresholds3_456 : List Threshold := [⟨76,20,48,32⟩,⟨77,4,42,256⟩,⟨77,14,46,128⟩,⟨77,27,50,64⟩,⟨78,6,43,256⟩,⟨78,11,45,256⟩]

def thresholds3_462 : List Threshold := [⟨78,23,49,64⟩,⟨78,43,53,16⟩,⟨79,3,42,256⟩,⟨79,8,44,256⟩,⟨79,16,47,4⟩,⟨79,31,51,32⟩]

def thresholds3_468 : List Threshold := [⟨80,5,43,256⟩,⟨80,10,45,32⟩,⟨80,13,46,128⟩,⟨80,19,48,32⟩,⟨81,7,44,128⟩,⟨81,36,52,16⟩]

def thresholds3_474 : List Threshold := [⟨81,51,54,2⟩,⟨82,4,43,256⟩,⟨82,22,49,32⟩,⟨82,26,50,32⟩,⟨83,6,44,64⟩,⟨83,9,45,128⟩]

def thresholds3_480 : List Threshold := [⟨83,12,46,256⟩,⟨83,15,47,128⟩,⟨84,3,43,256⟩,⟨84,18,48,64⟩,⟨85,5,44,16⟩,⟨85,8,45,64⟩]

def thresholds3_486 : List Threshold := [⟨85,11,46,32⟩,⟨85,30,51,32⟩,⟨85,42,53,8⟩,⟨86,14,47,128⟩,⟨86,21,49,16⟩,⟨87,4,44,8⟩]

def thresholds3_492 : List Threshold := [⟨87,7,45,8⟩,⟨87,17,48,32⟩,⟨87,25,50,64⟩,⟨87,35,52,8⟩,⟨88,10,46,128⟩,⟨89,3,44,8⟩]

def thresholds3_498 : List Threshold := [⟨89,13,47,128⟩,⟨89,50,54,8⟩,⟨90,6,45,256⟩,⟨90,9,46,64⟩,⟨90,16,48,16⟩,⟨90,20,49,32⟩]

def thresholds3_504 : List Threshold := [⟨90,29,51,32⟩,⟨91,12,47,32⟩,⟨91,24,50,32⟩,⟨92,5,45,128⟩,⟨92,8,46,2⟩,⟨92,41,53,16⟩]

def thresholds3_510 : List Threshold := [⟨93,15,48,16⟩,⟨93,19,49,8⟩,⟨93,34,52,16⟩,⟨94,4,45,128⟩,⟨94,11,47,128⟩,⟨95,7,46,128⟩]

def thresholds3_516 : List Threshold := [⟨95,23,50,32⟩,⟨95,28,51,32⟩,⟨96,3,45,128⟩,⟨96,10,47,32⟩,⟨96,14,48,32⟩,⟨96,49,54,4⟩]

def thresholds3_522 : List Threshold := [⟨97,6,46,128⟩,⟨97,18,49,64⟩,⟨98,33,52,2⟩,⟨98,40,53,8⟩,⟨99,5,46,128⟩,⟨99,9,47,128⟩]

def thresholds3_528 : List Threshold := [⟨99,13,48,64⟩,⟨99,22,50,64⟩,⟨99,27,51,16⟩,⟨100,17,49,64⟩,⟨101,4,46,128⟩,⟨101,8,47,64⟩]

def thresholds3_534 : List Threshold := [⟨101,12,48,16⟩,⟨102,21,50,32⟩,⟨103,3,46,128⟩,⟨103,7,47,64⟩,⟨103,16,49,64⟩,⟨103,26,51,8⟩]

def thresholds3_540 : List Threshold := [⟨103,32,52,1⟩,⟨103,48,54,8⟩,⟨104,11,48,64⟩,⟨104,39,53,8⟩,⟨105,6,47,32⟩,⟨105,15,49,16⟩]

def thresholds3_546 : List Threshold := [⟨105,20,50,8⟩,⟨106,10,48,32⟩,⟨107,5,47,32⟩,⟨107,25,51,16⟩,⟨108,9,48,16⟩,⟨108,14,49,32⟩]

def thresholds3_552 : List Threshold := [⟨108,19,50,4⟩,⟨108,31,52,16⟩,⟨109,4,47,32⟩,⟨110,38,53,16⟩,⟨110,47,54,16⟩,⟨111,3,47,64⟩]

def thresholds3_558 : List Threshold := [⟨111,8,48,128⟩,⟨111,13,49,128⟩,⟨111,18,50,8⟩,⟨111,24,51,32⟩,⟨112,30,52,4⟩,⟨113,7,48,128⟩]

def thresholds3_564 : List Threshold := [⟨113,12,49,64⟩,⟨114,17,50,16⟩,⟨114,23,51,16⟩,⟨115,6,48,64⟩,⟨115,11,49,16⟩,⟨115,37,53,16⟩]

def thresholds3_570 : List Threshold := [⟨116,29,52,2⟩,⟨116,46,54,8⟩,⟨117,5,48,64⟩,⟨117,16,50,32⟩,⟨117,22,51,8⟩,⟨118,10,49,128⟩]

def thresholds3_576 : List Threshold := [⟨119,4,48,128⟩,⟨119,15,50,2⟩,⟨120,9,49,64⟩,⟨120,21,51,8⟩,⟨120,28,52,8⟩,⟨120,36,53,16⟩]

def thresholds3_582 : List Threshold := [⟨121,3,48,128⟩,⟨122,8,49,64⟩,⟨122,14,50,32⟩,⟨122,45,54,16⟩,⟨123,20,51,8⟩,⟨123,57,55,8⟩]

def thresholds3_588 : List Threshold := [⟨124,7,49,32⟩,⟨124,13,50,8⟩,⟨124,27,52,32⟩,⟨124,35,53,8⟩,⟨126,6,49,32⟩,⟨126,19,51,16⟩]

def thresholds3_594 : List Threshold := [⟨127,12,50,64⟩,⟨127,26,52,16⟩,⟨127,44,54,4⟩,⟨128,5,49,32⟩,⟨128,34,53,4⟩,⟨129,11,50,32⟩]

def thresholds3_600 : List Threshold := [⟨129,18,51,32⟩,⟨129,56,55,4⟩,⟨130,4,49,64⟩,⟨130,25,52,4⟩,⟨131,10,50,32⟩,⟨131,17,51,8⟩]

def thresholds3_606 : List Threshold := [⟨132,3,49,64⟩,⟨132,33,53,4⟩,⟨132,43,54,2⟩,⟨133,9,50,16⟩,⟨134,16,51,32⟩,⟨134,24,52,32⟩]

def thresholds3_612 : List Threshold := [⟨135,8,50,8⟩,⟨135,55,55,2⟩,⟨136,15,51,8⟩,⟨136,23,52,1⟩,⟨136,32,53,8⟩,⟨137,7,50,4⟩]

def thresholds3_618 : List Threshold := [⟨137,42,54,4⟩,⟨139,6,50,8⟩,⟨139,14,51,64⟩,⟨139,22,52,8⟩,⟨140,31,53,32⟩]

def band3 : List Threshold :=
  thresholds3_0 ++
  thresholds3_6 ++
  thresholds3_12 ++
  thresholds3_18 ++
  thresholds3_24 ++
  thresholds3_30 ++
  thresholds3_36 ++
  thresholds3_42 ++
  thresholds3_48 ++
  thresholds3_54 ++
  thresholds3_60 ++
  thresholds3_66 ++
  thresholds3_72 ++
  thresholds3_78 ++
  thresholds3_84 ++
  thresholds3_90 ++
  thresholds3_96 ++
  thresholds3_102 ++
  thresholds3_108 ++
  thresholds3_114 ++
  thresholds3_120 ++
  thresholds3_126 ++
  thresholds3_132 ++
  thresholds3_138 ++
  thresholds3_144 ++
  thresholds3_150 ++
  thresholds3_156 ++
  thresholds3_162 ++
  thresholds3_168 ++
  thresholds3_174 ++
  thresholds3_180 ++
  thresholds3_186 ++
  thresholds3_192 ++
  thresholds3_198 ++
  thresholds3_204 ++
  thresholds3_210 ++
  thresholds3_216 ++
  thresholds3_222 ++
  thresholds3_228 ++
  thresholds3_234 ++
  thresholds3_240 ++
  thresholds3_246 ++
  thresholds3_252 ++
  thresholds3_258 ++
  thresholds3_264 ++
  thresholds3_270 ++
  thresholds3_276 ++
  thresholds3_282 ++
  thresholds3_288 ++
  thresholds3_294 ++
  thresholds3_300 ++
  thresholds3_306 ++
  thresholds3_312 ++
  thresholds3_318 ++
  thresholds3_324 ++
  thresholds3_330 ++
  thresholds3_336 ++
  thresholds3_342 ++
  thresholds3_348 ++
  thresholds3_354 ++
  thresholds3_360 ++
  thresholds3_366 ++
  thresholds3_372 ++
  thresholds3_378 ++
  thresholds3_384 ++
  thresholds3_390 ++
  thresholds3_396 ++
  thresholds3_402 ++
  thresholds3_408 ++
  thresholds3_414 ++
  thresholds3_420 ++
  thresholds3_426 ++
  thresholds3_432 ++
  thresholds3_438 ++
  thresholds3_444 ++
  thresholds3_450 ++
  thresholds3_456 ++
  thresholds3_462 ++
  thresholds3_468 ++
  thresholds3_474 ++
  thresholds3_480 ++
  thresholds3_486 ++
  thresholds3_492 ++
  thresholds3_498 ++
  thresholds3_504 ++
  thresholds3_510 ++
  thresholds3_516 ++
  thresholds3_522 ++
  thresholds3_528 ++
  thresholds3_534 ++
  thresholds3_540 ++
  thresholds3_546 ++
  thresholds3_552 ++
  thresholds3_558 ++
  thresholds3_564 ++
  thresholds3_570 ++
  thresholds3_576 ++
  thresholds3_582 ++
  thresholds3_588 ++
  thresholds3_594 ++
  thresholds3_600 ++
  thresholds3_606 ++
  thresholds3_612 ++
  thresholds3_618

end Height2307Orders
end Pack_Z6970H2307OrderData03

section Pack_Z6970H2307OrderData04

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

namespace Height2307Orders

def thresholds4_0 : List Threshold := [⟨1,6,6,512⟩,⟨1,7,13,512⟩,⟨1,8,18,512⟩,⟨1,9,22,512⟩,⟨1,10,26,512⟩,⟨1,11,29,128⟩]

def thresholds4_6 : List Threshold := [⟨1,12,31,512⟩,⟨1,13,33,512⟩,⟨1,14,35,512⟩,⟨1,15,36,512⟩,⟨1,16,38,512⟩,⟨1,17,39,512⟩]

def thresholds4_12 : List Threshold := [⟨1,18,40,512⟩,⟨1,19,41,512⟩,⟨1,20,42,512⟩,⟨1,21,43,512⟩,⟨1,22,44,512⟩,⟨1,24,45,512⟩]

def thresholds4_18 : List Threshold := [⟨1,25,46,256⟩,⟨1,27,47,512⟩,⟨1,29,48,256⟩,⟨1,32,49,512⟩,⟨1,35,50,512⟩,⟨1,38,51,128⟩]

def thresholds4_24 : List Threshold := [⟨1,42,52,8⟩,⟨1,48,53,256⟩,⟨1,55,54,128⟩,⟨2,6,7,512⟩,⟨2,7,14,128⟩,⟨2,8,19,256⟩]

def thresholds4_30 : List Threshold := [⟨2,9,23,512⟩,⟨2,15,37,256⟩,⟨3,6,8,512⟩,⟨3,23,45,64⟩,⟨3,34,50,16⟩,⟨4,6,9,512⟩]

def thresholds4_36 : List Threshold := [⟨4,7,15,512⟩,⟨4,8,20,256⟩,⟨4,10,27,512⟩,⟨4,12,32,512⟩,⟨4,13,34,512⟩,⟨4,18,41,64⟩]

def thresholds4_42 : List Threshold := [⟨4,19,42,16⟩,⟨4,31,49,32⟩,⟨4,54,54,8⟩,⟨5,5,2,512⟩,⟨5,6,10,128⟩,⟨5,9,24,512⟩]

def thresholds4_48 : List Threshold := [⟨5,11,30,512⟩,⟨5,14,36,128⟩,⟨5,17,40,128⟩,⟨5,47,53,8⟩,⟨6,5,3,512⟩,⟨6,7,16,512⟩]

def thresholds4_54 : List Threshold := [⟨6,8,21,128⟩,⟨6,16,39,32⟩,⟨6,20,43,128⟩,⟨7,5,4,512⟩,⟨7,6,11,512⟩,⟨7,7,17,512⟩]

def thresholds4_60 : List Threshold := [⟨7,9,25,256⟩,⟨7,10,28,256⟩,⟨7,26,47,2⟩,⟨8,5,5,512⟩,⟨8,6,12,512⟩,⟨8,8,22,32⟩]

def thresholds4_66 : List Threshold := [⟨8,12,33,128⟩,⟨8,15,38,8⟩,⟨8,21,44,16⟩,⟨8,37,51,4⟩,⟨9,5,6,512⟩,⟨9,6,13,512⟩]

def thresholds4_72 : List Threshold := [⟨9,7,18,512⟩,⟨9,11,31,512⟩,⟨9,13,35,256⟩,⟨9,24,46,32⟩,⟨9,28,48,32⟩,⟨10,5,7,512⟩]

def thresholds4_78 : List Threshold := [⟨10,6,14,8⟩,⟨10,9,26,512⟩,⟨10,10,29,128⟩,⟨11,5,8,512⟩,⟨11,7,19,512⟩,⟨11,8,23,512⟩]

def thresholds4_84 : List Threshold := [⟨11,14,37,128⟩,⟨11,41,52,2⟩,⟨12,4,2,512⟩,⟨12,5,9,512⟩,⟨12,6,15,512⟩,⟨12,7,20,256⟩]

def thresholds4_90 : List Threshold := [⟨12,9,27,64⟩,⟨12,11,32,2⟩,⟨12,22,45,4⟩,⟨13,4,4,512⟩,⟨13,5,10,512⟩,⟨13,6,16,512⟩]

def thresholds4_96 : List Threshold := [⟨13,8,24,512⟩,⟨13,10,30,32⟩,⟨13,12,34,512⟩,⟨13,17,41,8⟩,⟨13,33,50,16⟩,⟨14,4,5,512⟩]

def thresholds4_102 : List Threshold := [⟨14,5,11,512⟩,⟨14,6,17,32⟩,⟨14,7,21,512⟩,⟨14,13,36,128⟩,⟨14,16,40,64⟩,⟨14,18,42,128⟩]

def thresholds4_108 : List Threshold := [⟨14,30,49,32⟩,⟨14,53,54,4⟩,⟨15,4,6,512⟩,⟨15,5,12,512⟩,⟨15,8,25,512⟩,⟨15,9,28,512⟩]

def thresholds4_114 : List Threshold := [⟨15,15,39,32⟩,⟨15,19,43,64⟩,⟨15,46,53,8⟩,⟨16,4,8,512⟩,⟨16,5,13,512⟩,⟨16,6,18,512⟩]

def thresholds4_120 : List Threshold := [⟨16,7,22,512⟩,⟨16,11,33,64⟩,⟨17,3,3,512⟩,⟨17,4,9,512⟩,⟨17,5,14,512⟩,⟨17,6,19,512⟩]

def thresholds4_126 : List Threshold := [⟨17,8,26,512⟩,⟨17,10,31,512⟩,⟨17,12,35,128⟩,⟨17,14,38,128⟩,⟨17,25,47,32⟩,⟨18,3,5,512⟩]

def thresholds4_132 : List Threshold := [⟨18,4,10,512⟩,⟨18,5,15,512⟩,⟨18,7,23,512⟩,⟨18,9,29,512⟩,⟨18,20,44,128⟩,⟨18,23,46,16⟩]

def thresholds4_138 : List Threshold := [⟨18,27,48,8⟩,⟨18,36,51,8⟩,⟨19,3,6,512⟩,⟨19,4,12,512⟩,⟨19,5,16,512⟩,⟨19,6,20,512⟩]

def thresholds4_144 : List Threshold := [⟨19,7,24,128⟩,⟨19,8,27,64⟩,⟨19,13,37,64⟩,⟨20,3,8,512⟩,⟨20,4,13,512⟩,⟨20,5,17,512⟩]

def thresholds4_150 : List Threshold := [⟨20,6,21,512⟩,⟨20,10,32,256⟩,⟨20,11,34,64⟩,⟨21,3,10,512⟩,⟨21,4,14,512⟩,⟨21,5,18,512⟩]

def thresholds4_156 : List Threshold := [⟨21,6,22,64⟩,⟨21,7,25,512⟩,⟨21,9,30,512⟩,⟨21,21,45,8⟩,⟨21,40,52,8⟩,⟨22,3,11,512⟩]

def thresholds4_162 : List Threshold := [⟨22,4,15,512⟩,⟨22,5,19,512⟩,⟨22,8,28,512⟩,⟨22,12,36,512⟩,⟨22,15,40,64⟩,⟨22,16,41,128⟩]

def thresholds4_168 : List Threshold := [⟨22,17,42,32⟩,⟨23,3,12,512⟩,⟨23,4,16,512⟩,⟨23,5,20,512⟩,⟨23,6,23,512⟩,⟨23,7,26,512⟩]

def thresholds4_174 : List Threshold := [⟨23,9,31,64⟩,⟨23,10,33,64⟩,⟨23,14,39,64⟩,⟨23,18,43,4⟩,⟨23,29,49,32⟩,⟨23,32,50,32⟩]

def thresholds4_180 : List Threshold := [⟨24,3,14,512⟩,⟨24,4,17,512⟩,⟨24,5,21,256⟩,⟨24,6,24,256⟩,⟨24,8,29,512⟩,⟨24,11,35,128⟩]

def thresholds4_186 : List Threshold := [⟨24,52,54,8⟩,⟨25,3,15,512⟩,⟨25,4,18,512⟩,⟨25,7,27,512⟩,⟨25,13,38,512⟩,⟨25,45,53,16⟩]

def thresholds4_192 : List Threshold := [⟨26,3,16,512⟩,⟨26,4,19,512⟩,⟨26,5,22,512⟩,⟨26,6,25,512⟩,⟨26,8,30,256⟩,⟨26,9,32,256⟩]

def thresholds4_198 : List Threshold := [⟨26,12,37,32⟩,⟨26,19,44,64⟩,⟨26,24,47,64⟩,⟨27,3,17,512⟩,⟨27,4,20,512⟩,⟨27,5,23,512⟩]

def thresholds4_204 : List Threshold := [⟨27,6,26,64⟩,⟨27,7,28,512⟩,⟨27,10,34,512⟩,⟨27,22,46,64⟩,⟨27,26,48,16⟩,⟨27,35,51,1⟩]

def thresholds4_210 : List Threshold := [⟨28,3,18,512⟩,⟨28,4,21,512⟩,⟨28,5,24,512⟩,⟨28,11,36,64⟩,⟨29,3,19,512⟩,⟨29,4,22,512⟩]

def thresholds4_216 : List Threshold := [⟨29,5,25,16⟩,⟨29,6,27,512⟩,⟨29,7,29,512⟩,⟨29,8,31,512⟩,⟨29,9,33,512⟩,⟨29,14,40,32⟩]

def thresholds4_222 : List Threshold := [⟨29,15,41,64⟩,⟨29,20,45,2⟩,⟨30,3,20,512⟩,⟨30,4,23,512⟩,⟨30,10,35,256⟩,⟨30,13,39,128⟩]

def thresholds4_228 : List Threshold := [⟨30,16,42,128⟩,⟨30,39,52,1⟩,⟨31,3,21,512⟩,⟨31,4,24,512⟩,⟨31,5,26,512⟩,⟨31,6,28,512⟩]

def thresholds4_234 : List Threshold := [⟨31,7,30,512⟩,⟨31,8,32,512⟩,⟨31,12,38,128⟩,⟨31,17,43,64⟩,⟨31,31,50,4⟩,⟨32,3,22,512⟩]

def thresholds4_240 : List Threshold := [⟨32,4,25,32⟩,⟨32,5,27,128⟩,⟨32,6,29,64⟩,⟨32,9,34,512⟩,⟨32,11,37,64⟩,⟨32,28,49,64⟩]

def thresholds4_246 : List Threshold := [⟨33,3,23,512⟩,⟨33,7,31,512⟩,⟨33,18,44,16⟩,⟨34,3,24,512⟩,⟨34,4,26,512⟩,⟨34,5,28,512⟩]

def thresholds4_252 : List Threshold := [⟨34,6,30,256⟩,⟨34,8,33,512⟩,⟨34,10,36,512⟩,⟨34,23,47,64⟩,⟨34,44,53,8⟩,⟨34,51,54,16⟩]

def thresholds4_258 : List Threshold := [⟨35,3,25,512⟩,⟨35,4,27,512⟩,⟨35,7,32,512⟩,⟨35,9,35,512⟩,⟨35,21,46,128⟩,⟨35,25,48,8⟩]

def thresholds4_264 : List Threshold := [⟨36,3,26,256⟩,⟨36,5,29,512⟩,⟨36,6,31,512⟩,⟨36,8,34,512⟩,⟨36,11,38,16⟩,⟨36,12,39,256⟩]

def thresholds4_270 : List Threshold := [⟨36,13,40,512⟩,⟨36,14,41,256⟩,⟨36,15,42,32⟩,⟨36,34,51,8⟩,⟨37,4,28,512⟩,⟨37,5,30,256⟩]

def thresholds4_276 : List Threshold := [⟨37,7,33,256⟩,⟨37,10,37,128⟩,⟨37,19,45,64⟩,⟨38,3,27,512⟩,⟨38,4,29,512⟩,⟨38,6,32,512⟩]

def thresholds4_282 : List Threshold := [⟨38,9,36,512⟩,⟨38,16,43,128⟩,⟨39,3,28,512⟩,⟨39,5,31,512⟩,⟨39,8,35,512⟩,⟨39,38,52,4⟩]

def thresholds4_288 : List Threshold := [⟨40,4,30,512⟩,⟨40,6,33,256⟩,⟨40,7,34,512⟩,⟨40,17,44,64⟩,⟨40,27,49,64⟩,⟨40,30,50,32⟩]

def thresholds4_294 : List Threshold := [⟨41,3,29,512⟩,⟨41,5,32,512⟩,⟨41,9,37,256⟩,⟨41,10,38,512⟩,⟨41,11,39,512⟩,⟨41,12,40,512⟩]

def thresholds4_300 : List Threshold := [⟨41,13,41,128⟩,⟨41,22,47,16⟩,⟨42,3,30,256⟩,⟨42,4,31,512⟩,⟨42,7,35,512⟩,⟨42,8,36,512⟩]

def thresholds4_306 : List Threshold := [⟨42,14,42,128⟩,⟨42,20,46,128⟩,⟨43,4,32,4⟩,⟨43,5,33,512⟩,⟨43,6,34,512⟩,⟨43,15,43,4⟩]

def thresholds4_312 : List Threshold := [⟨43,18,45,16⟩,⟨43,24,48,64⟩,⟨43,43,53,8⟩,⟨43,50,54,16⟩,⟨44,3,31,512⟩,⟨44,9,38,1⟩]

def thresholds4_318 : List Threshold := [⟨44,33,51,1⟩,⟨45,4,33,8⟩,⟨45,5,34,256⟩,⟨45,6,35,512⟩,⟨45,7,36,512⟩,⟨45,8,37,512⟩]

def thresholds4_324 : List Threshold := [⟨45,10,39,512⟩,⟨45,11,40,256⟩,⟨46,3,32,512⟩,⟨46,12,41,512⟩,⟨46,16,44,128⟩,⟨47,6,36,8⟩]

def thresholds4_330 : List Threshold := [⟨47,13,42,256⟩,⟨47,26,49,32⟩,⟨47,29,50,4⟩,⟨48,3,33,512⟩,⟨48,4,34,512⟩,⟨48,5,35,512⟩]

def thresholds4_336 : List Threshold := [⟨48,7,37,512⟩,⟨48,8,38,512⟩,⟨48,9,39,256⟩,⟨48,14,43,16⟩,⟨48,19,46,64⟩,⟨48,21,47,64⟩]

def thresholds4_342 : List Threshold := [⟨48,37,52,32⟩,⟨49,10,40,512⟩,⟨49,17,45,64⟩,⟨50,3,34,512⟩,⟨50,4,35,512⟩,⟨50,5,36,512⟩]

def thresholds4_348 : List Threshold := [⟨50,6,37,128⟩,⟨50,11,41,512⟩,⟨50,23,48,64⟩,⟨51,7,38,512⟩,⟨51,8,39,256⟩,⟨51,12,42,256⟩]

def thresholds4_354 : List Threshold := [⟨51,15,44,128⟩,⟨52,3,35,512⟩,⟨52,4,36,64⟩,⟨52,9,40,256⟩,⟨52,32,51,8⟩,⟨52,42,53,16⟩]

def thresholds4_360 : List Threshold := [⟨52,49,54,16⟩,⟨53,5,37,512⟩,⟨53,6,38,128⟩,⟨53,10,41,256⟩,⟨53,13,43,256⟩,⟨53,18,46,8⟩]

def thresholds4_366 : List Threshold := [⟨54,7,39,512⟩,⟨54,11,42,32⟩,⟨54,16,45,64⟩,⟨54,20,47,64⟩,⟨54,25,49,32⟩,⟨55,3,36,512⟩]

def thresholds4_372 : List Threshold := [⟨55,4,37,512⟩,⟨55,8,40,512⟩,⟨55,14,44,64⟩,⟨55,28,50,64⟩,⟨56,5,38,512⟩,⟨56,6,39,32⟩]

def thresholds4_378 : List Threshold := [⟨56,9,41,256⟩,⟨56,12,43,32⟩,⟨56,22,48,64⟩,⟨56,36,52,32⟩,⟨57,3,37,256⟩,⟨57,7,40,16⟩]

def thresholds4_384 : List Threshold := [⟨58,4,38,512⟩,⟨58,10,42,512⟩,⟨58,15,45,32⟩,⟨58,17,46,32⟩,⟨59,5,39,512⟩,⟨59,8,41,512⟩]

def thresholds4_390 : List Threshold := [⟨59,13,44,128⟩,⟨59,19,47,32⟩,⟨59,31,51,4⟩,⟨60,3,38,512⟩,⟨60,6,40,256⟩,⟨60,9,42,8⟩]

def thresholds4_396 : List Threshold := [⟨60,11,43,512⟩,⟨60,24,49,32⟩,⟨60,41,53,16⟩,⟨60,48,54,8⟩,⟨61,4,39,256⟩,⟨61,7,41,32⟩]

def thresholds4_402 : List Threshold := [⟨61,21,48,8⟩,⟨61,27,50,16⟩,⟨62,5,40,128⟩,⟨62,12,44,64⟩,⟨62,14,45,64⟩,⟨63,3,39,256⟩]

def thresholds4_408 : List Threshold := [⟨63,8,42,128⟩,⟨63,10,43,512⟩,⟨63,16,46,256⟩,⟨63,35,52,16⟩,⟨63,57,55,8⟩,⟨64,4,40,16⟩]

def thresholds4_414 : List Threshold := [⟨64,6,41,512⟩,⟨64,18,47,128⟩,⟨65,9,43,32⟩,⟨65,11,44,64⟩,⟨66,5,41,256⟩,⟨66,7,42,512⟩]

def thresholds4_420 : List Threshold := [⟨66,13,45,256⟩,⟨66,15,46,32⟩,⟨66,20,48,16⟩,⟨66,23,49,64⟩,⟨66,30,51,16⟩,⟨67,3,40,512⟩]

def thresholds4_426 : List Threshold := [⟨67,26,50,16⟩,⟨67,40,53,8⟩,⟨68,4,41,128⟩,⟨68,6,42,256⟩,⟨68,8,43,256⟩,⟨68,10,44,128⟩]

def thresholds4_432 : List Threshold := [⟨68,17,47,64⟩,⟨68,47,54,8⟩,⟨69,12,45,256⟩,⟨70,3,41,128⟩,⟨70,5,42,128⟩,⟨70,7,43,32⟩]

def thresholds4_438 : List Threshold := [⟨70,14,46,128⟩,⟨70,34,52,16⟩,⟨71,9,44,256⟩,⟨71,19,48,128⟩,⟨71,22,49,64⟩,⟨71,56,55,8⟩]

def thresholds4_444 : List Threshold := [⟨72,4,42,64⟩,⟨72,11,45,256⟩,⟨72,16,47,128⟩,⟨72,29,51,8⟩,⟨73,6,43,512⟩,⟨73,8,44,64⟩]

def thresholds4_450 : List Threshold := [⟨73,13,46,128⟩,⟨73,25,50,64⟩,⟨74,3,42,64⟩,⟨74,10,45,64⟩,⟨74,39,53,4⟩,⟨75,5,43,256⟩]

def thresholds4_456 : List Threshold := [⟨75,15,47,64⟩,⟨75,18,48,128⟩,⟨75,21,49,16⟩,⟨76,7,44,512⟩,⟨76,12,46,128⟩,⟨76,33,52,8⟩]

def thresholds4_462 : List Threshold := [⟨76,46,54,16⟩,⟨77,4,43,256⟩,⟨77,9,45,256⟩,⟨78,6,44,256⟩,⟨78,11,46,2⟩,⟨78,14,47,64⟩]

def thresholds4_468 : List Threshold := [⟨78,17,48,32⟩,⟨78,24,50,64⟩,⟨78,28,51,32⟩,⟨79,3,43,256⟩,⟨79,8,45,64⟩,⟨79,20,49,16⟩]

def thresholds4_474 : List Threshold := [⟨79,55,55,8⟩,⟨80,5,44,128⟩,⟨81,7,45,8⟩,⟨81,10,46,64⟩,⟨81,13,47,64⟩,⟨81,16,48,1⟩]

def thresholds4_480 : List Threshold := [⟨81,38,53,16⟩,⟨82,4,44,128⟩,⟨82,23,50,32⟩,⟨82,32,52,8⟩,⟨83,19,49,64⟩,⟨83,27,51,16⟩]

def thresholds4_486 : List Threshold := [⟨83,45,54,16⟩,⟨84,3,44,128⟩,⟨84,6,45,256⟩,⟨84,9,46,256⟩,⟨84,12,47,128⟩,⟨85,15,48,128⟩]

def thresholds4_492 : List Threshold := [⟨86,5,45,256⟩,⟨86,8,46,128⟩,⟨86,11,47,32⟩,⟨86,18,49,8⟩,⟨86,22,50,16⟩,⟨87,14,48,4⟩]

def thresholds4_498 : List Threshold := [⟨87,37,53,2⟩,⟨87,54,55,8⟩,⟨88,4,45,256⟩,⟨88,7,46,64⟩,⟨88,26,51,32⟩,⟨88,31,52,32⟩]

def thresholds4_504 : List Threshold := [⟨89,10,47,128⟩,⟨90,3,45,256⟩,⟨90,6,46,64⟩,⟨90,13,48,32⟩,⟨90,17,49,128⟩,⟨90,21,50,32⟩]

def thresholds4_510 : List Threshold := [⟨90,44,54,16⟩,⟨91,9,47,64⟩,⟨92,5,46,32⟩,⟨92,25,51,32⟩,⟨93,8,47,16⟩,⟨93,12,48,128⟩]

def thresholds4_516 : List Threshold := [⟨93,16,49,128⟩,⟨93,20,50,8⟩,⟨93,30,52,32⟩,⟨93,36,53,4⟩,⟨94,4,46,32⟩,⟨94,53,55,8⟩]

def thresholds4_522 : List Threshold := [⟨95,11,48,32⟩,⟨95,15,49,4⟩,⟨96,3,46,64⟩,⟨96,7,47,256⟩,⟨96,24,51,32⟩,⟨96,43,54,4⟩]

def thresholds4_528 : List Threshold := [⟨97,19,50,64⟩,⟨98,6,47,128⟩,⟨98,10,48,128⟩,⟨98,14,49,32⟩,⟨98,29,52,32⟩,⟨99,35,53,16⟩]

def thresholds4_534 : List Threshold := [⟨100,5,47,128⟩,⟨100,9,48,64⟩,⟨100,18,50,64⟩,⟨100,23,51,64⟩,⟨101,13,49,128⟩,⟨101,52,55,8⟩]

def thresholds4_540 : List Threshold := [⟨102,4,47,128⟩,⟨102,8,48,64⟩,⟨102,28,52,32⟩,⟨102,42,54,2⟩,⟨103,12,49,32⟩,⟨103,17,50,64⟩]

def thresholds4_546 : List Threshold := [⟨103,22,51,32⟩,⟨104,3,47,256⟩,⟨104,7,48,32⟩,⟨104,34,53,16⟩,⟨105,16,50,8⟩,⟨106,6,48,32⟩]

def thresholds4_552 : List Threshold := [⟨106,11,49,128⟩,⟨106,21,51,8⟩,⟨106,27,52,32⟩,⟨108,5,48,32⟩,⟨108,10,49,64⟩,⟨108,15,50,32⟩]

def thresholds4_558 : List Threshold := [⟨108,41,54,8⟩,⟨108,51,55,8⟩,⟨109,20,51,8⟩,⟨109,33,53,32⟩,⟨110,4,48,32⟩,⟨110,9,49,64⟩]

def thresholds4_564 : List Threshold := [⟨110,26,52,64⟩,⟨111,14,50,128⟩,⟨112,3,48,64⟩,⟨112,8,49,32⟩,⟨112,19,51,16⟩,⟨113,13,50,32⟩]

def thresholds4_570 : List Threshold := [⟨113,25,52,16⟩,⟨113,32,53,16⟩,⟨114,7,49,32⟩,⟨114,40,54,16⟩,⟨114,50,55,4⟩,⟨115,12,50,16⟩]

def thresholds4_576 : List Threshold := [⟨115,18,51,32⟩,⟨116,6,49,32⟩,⟨116,24,52,8⟩,⟨117,31,53,16⟩,⟨118,5,49,32⟩,⟨118,11,50,64⟩]

def thresholds4_582 : List Threshold := [⟨118,17,51,64⟩,⟨119,39,54,16⟩,⟨120,4,49,32⟩,⟨120,10,50,64⟩,⟨120,16,51,8⟩,⟨120,23,52,64⟩]

def thresholds4_588 : List Threshold := [⟨120,49,55,2⟩,⟨121,30,53,16⟩,⟨122,3,49,64⟩,⟨122,9,50,64⟩,⟨123,15,51,64⟩,⟨123,22,52,64⟩]

def thresholds4_594 : List Threshold := [⟨123,38,54,2⟩,⟨124,8,50,32⟩,⟨125,14,51,16⟩,⟨125,21,52,4⟩,⟨125,29,53,32⟩,⟨126,7,50,32⟩]

def thresholds4_600 : List Threshold := [⟨126,48,55,8⟩,⟨128,6,50,32⟩,⟨128,13,51,64⟩,⟨128,20,52,16⟩,⟨128,28,53,16⟩,⟨128,37,54,16⟩]

def thresholds4_606 : List Threshold := [⟨130,5,50,64⟩,⟨130,12,51,64⟩,⟨131,19,52,32⟩,⟨131,27,53,8⟩,⟨132,4,50,64⟩,⟨132,11,51,32⟩]

def thresholds4_612 : List Threshold := [⟨132,36,54,16⟩,⟨132,47,55,16⟩,⟨133,18,52,4⟩,⟨134,3,50,64⟩,⟨134,10,51,32⟩,⟨134,26,53,4⟩]

def thresholds4_618 : List Threshold := [⟨136,9,51,16⟩,⟨136,17,52,32⟩,⟨136,35,54,16⟩,⟨137,25,53,4⟩,⟨137,46,55,16⟩,⟨138,8,51,16⟩]

def thresholds4_624 : List Threshold := [⟨138,16,52,8⟩]

def band4 : List Threshold :=
  thresholds4_0 ++
  thresholds4_6 ++
  thresholds4_12 ++
  thresholds4_18 ++
  thresholds4_24 ++
  thresholds4_30 ++
  thresholds4_36 ++
  thresholds4_42 ++
  thresholds4_48 ++
  thresholds4_54 ++
  thresholds4_60 ++
  thresholds4_66 ++
  thresholds4_72 ++
  thresholds4_78 ++
  thresholds4_84 ++
  thresholds4_90 ++
  thresholds4_96 ++
  thresholds4_102 ++
  thresholds4_108 ++
  thresholds4_114 ++
  thresholds4_120 ++
  thresholds4_126 ++
  thresholds4_132 ++
  thresholds4_138 ++
  thresholds4_144 ++
  thresholds4_150 ++
  thresholds4_156 ++
  thresholds4_162 ++
  thresholds4_168 ++
  thresholds4_174 ++
  thresholds4_180 ++
  thresholds4_186 ++
  thresholds4_192 ++
  thresholds4_198 ++
  thresholds4_204 ++
  thresholds4_210 ++
  thresholds4_216 ++
  thresholds4_222 ++
  thresholds4_228 ++
  thresholds4_234 ++
  thresholds4_240 ++
  thresholds4_246 ++
  thresholds4_252 ++
  thresholds4_258 ++
  thresholds4_264 ++
  thresholds4_270 ++
  thresholds4_276 ++
  thresholds4_282 ++
  thresholds4_288 ++
  thresholds4_294 ++
  thresholds4_300 ++
  thresholds4_306 ++
  thresholds4_312 ++
  thresholds4_318 ++
  thresholds4_324 ++
  thresholds4_330 ++
  thresholds4_336 ++
  thresholds4_342 ++
  thresholds4_348 ++
  thresholds4_354 ++
  thresholds4_360 ++
  thresholds4_366 ++
  thresholds4_372 ++
  thresholds4_378 ++
  thresholds4_384 ++
  thresholds4_390 ++
  thresholds4_396 ++
  thresholds4_402 ++
  thresholds4_408 ++
  thresholds4_414 ++
  thresholds4_420 ++
  thresholds4_426 ++
  thresholds4_432 ++
  thresholds4_438 ++
  thresholds4_444 ++
  thresholds4_450 ++
  thresholds4_456 ++
  thresholds4_462 ++
  thresholds4_468 ++
  thresholds4_474 ++
  thresholds4_480 ++
  thresholds4_486 ++
  thresholds4_492 ++
  thresholds4_498 ++
  thresholds4_504 ++
  thresholds4_510 ++
  thresholds4_516 ++
  thresholds4_522 ++
  thresholds4_528 ++
  thresholds4_534 ++
  thresholds4_540 ++
  thresholds4_546 ++
  thresholds4_552 ++
  thresholds4_558 ++
  thresholds4_564 ++
  thresholds4_570 ++
  thresholds4_576 ++
  thresholds4_582 ++
  thresholds4_588 ++
  thresholds4_594 ++
  thresholds4_600 ++
  thresholds4_606 ++
  thresholds4_612 ++
  thresholds4_618 ++
  thresholds4_624

end Height2307Orders
end Pack_Z6970H2307OrderData04

section Pack_Z6970H2307OrderData05

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

namespace Height2307Orders

def thresholds5_0 : List Threshold := [⟨1,6,7,512⟩,⟨1,7,14,512⟩,⟨1,8,19,512⟩,⟨1,9,23,512⟩,⟨1,10,27,32⟩,⟨1,11,29,512⟩]

def thresholds5_6 : List Threshold := [⟨1,12,32,512⟩,⟨1,13,34,512⟩,⟨1,14,36,256⟩,⟨1,15,37,512⟩,⟨1,16,39,128⟩,⟨1,17,40,512⟩]

def thresholds5_12 : List Threshold := [⟨1,18,41,512⟩,⟨1,19,42,512⟩,⟨1,20,43,512⟩,⟨1,21,44,512⟩,⟨1,23,45,512⟩,⟨1,24,46,512⟩]

def thresholds5_18 : List Threshold := [⟨1,26,47,512⟩,⟨1,28,48,512⟩,⟨1,30,49,512⟩,⟨1,33,50,512⟩,⟨1,36,51,512⟩,⟨1,40,52,512⟩]

def thresholds5_24 : List Threshold := [⟨1,44,53,128⟩,⟨1,50,54,128⟩,⟨2,6,8,512⟩,⟨2,7,15,16⟩,⟨2,8,20,16⟩,⟨2,9,24,64⟩]

def thresholds5_30 : List Threshold := [⟨2,11,30,256⟩,⟨2,39,52,32⟩,⟨2,57,55,4⟩,⟨3,6,9,512⟩,⟨3,22,45,64⟩,⟨3,32,50,32⟩]

def thresholds5_36 : List Threshold := [⟨4,5,2,512⟩,⟨4,6,10,512⟩,⟨4,7,16,512⟩,⟨4,10,28,8⟩,⟨4,15,38,512⟩,⟨4,27,48,32⟩]

def thresholds5_42 : List Threshold := [⟨4,35,51,16⟩,⟨5,5,3,512⟩,⟨5,6,11,512⟩,⟨5,8,21,512⟩,⟨5,9,25,512⟩,⟨5,12,33,512⟩]

def thresholds5_48 : List Threshold := [⟨5,13,35,256⟩,⟨5,25,47,64⟩,⟨6,5,4,512⟩,⟨6,7,17,512⟩,⟨6,11,31,512⟩,⟨6,29,49,4⟩]

def thresholds5_54 : List Threshold := [⟨6,49,54,1⟩,⟨7,5,5,512⟩,⟨7,6,12,512⟩,⟨7,7,18,256⟩,⟨7,8,22,512⟩,⟨7,9,26,16⟩]

def thresholds5_60 : List Threshold := [⟨7,14,37,512⟩,⟨7,17,41,32⟩,⟨7,18,42,128⟩,⟨7,19,43,8⟩,⟨7,23,46,2⟩,⟨8,5,6,512⟩]

def thresholds5_66 : List Threshold := [⟨8,6,13,512⟩,⟨8,10,29,512⟩,⟨8,16,40,16⟩,⟨8,43,53,8⟩,⟨9,5,7,512⟩,⟨9,6,14,512⟩]

def thresholds5_72 : List Threshold := [⟨9,7,19,512⟩,⟨9,8,23,512⟩,⟨9,11,32,32⟩,⟨9,12,34,256⟩,⟨9,20,44,32⟩,⟨10,5,9,128⟩]

def thresholds5_78 : List Threshold := [⟨10,6,15,256⟩,⟨10,9,27,512⟩,⟨10,13,36,256⟩,⟨10,15,39,64⟩,⟨11,4,2,512⟩,⟨11,5,10,512⟩]

def thresholds5_84 : List Threshold := [⟨11,7,20,512⟩,⟨11,8,24,512⟩,⟨11,10,30,512⟩,⟨12,4,4,512⟩,⟨12,5,11,512⟩,⟨12,6,16,512⟩]

def thresholds5_90 : List Threshold := [⟨12,7,21,256⟩,⟨12,14,38,8⟩,⟨12,21,45,32⟩,⟨12,38,52,32⟩,⟨12,56,55,2⟩,⟨13,4,5,512⟩]

def thresholds5_96 : List Threshold := [⟨13,5,12,512⟩,⟨13,6,17,512⟩,⟨13,8,25,512⟩,⟨13,9,28,512⟩,⟨13,11,33,128⟩,⟨13,12,35,8⟩]

def thresholds5_102 : List Threshold := [⟨13,31,50,64⟩,⟨14,4,7,512⟩,⟨14,5,13,512⟩,⟨14,6,18,512⟩,⟨14,7,22,512⟩,⟨14,10,31,512⟩]

def thresholds5_108 : List Threshold := [⟨14,24,47,32⟩,⟨14,26,48,64⟩,⟨14,34,51,32⟩,⟨15,4,8,512⟩,⟨15,5,14,512⟩,⟨15,8,26,512⟩]

def thresholds5_114 : List Threshold := [⟨15,9,29,128⟩,⟨15,13,37,128⟩,⟨16,3,3,512⟩,⟨16,4,9,512⟩,⟨16,5,15,512⟩,⟨16,6,19,512⟩]

def thresholds5_120 : List Threshold := [⟨16,7,23,512⟩,⟨16,16,41,128⟩,⟨16,17,42,128⟩,⟨16,18,43,16⟩,⟨16,28,49,32⟩,⟨16,48,54,4⟩]

def thresholds5_126 : List Threshold := [⟨17,3,5,512⟩,⟨17,4,11,512⟩,⟨17,5,16,512⟩,⟨17,6,20,512⟩,⟨17,7,24,64⟩,⟨17,8,27,512⟩]

def thresholds5_132 : List Threshold := [⟨17,10,32,256⟩,⟨17,11,34,256⟩,⟨17,15,40,128⟩,⟨17,22,46,128⟩,⟨18,3,7,512⟩,⟨18,4,12,512⟩]

def thresholds5_138 : List Threshold := [⟨18,5,17,256⟩,⟨18,6,21,256⟩,⟨18,9,30,512⟩,⟨18,12,36,256⟩,⟨18,14,39,16⟩,⟨18,19,44,64⟩]

def thresholds5_144 : List Threshold := [⟨18,42,53,16⟩,⟨19,3,8,512⟩,⟨19,4,13,512⟩,⟨19,5,18,64⟩,⟨19,7,25,512⟩,⟨19,8,28,64⟩]

def thresholds5_150 : List Threshold := [⟨20,3,10,512⟩,⟨20,4,14,512⟩,⟨20,6,22,512⟩,⟨20,10,33,64⟩,⟨20,13,38,64⟩,⟨21,3,11,512⟩]

def thresholds5_156 : List Threshold := [⟨21,4,16,256⟩,⟨21,5,19,512⟩,⟨21,6,23,512⟩,⟨21,7,26,512⟩,⟨21,9,31,512⟩,⟨21,11,35,512⟩]

def thresholds5_162 : List Threshold := [⟨21,20,45,64⟩,⟨21,37,52,16⟩,⟨22,3,13,512⟩,⟨22,4,17,512⟩,⟨22,5,20,512⟩,⟨22,8,29,512⟩]

def thresholds5_168 : List Threshold := [⟨22,12,37,8⟩,⟨22,25,48,4⟩,⟨22,30,50,32⟩,⟨22,55,55,8⟩,⟨23,3,14,512⟩,⟨23,4,18,512⟩]

def thresholds5_174 : List Threshold := [⟨23,5,21,512⟩,⟨23,6,24,512⟩,⟨23,7,27,512⟩,⟨23,9,32,32⟩,⟨23,23,47,64⟩,⟨23,33,51,16⟩]

def thresholds5_180 : List Threshold := [⟨24,3,15,512⟩,⟨24,4,19,512⟩,⟨24,5,22,512⟩,⟨24,6,25,512⟩,⟨24,8,30,512⟩,⟨24,10,34,512⟩]

def thresholds5_186 : List Threshold := [⟨24,14,40,16⟩,⟨24,15,41,256⟩,⟨24,16,42,256⟩,⟨24,17,43,32⟩,⟨25,3,17,512⟩,⟨25,4,20,512⟩]

def thresholds5_192 : List Threshold := [⟨25,5,23,512⟩,⟨25,7,28,512⟩,⟨25,11,36,512⟩,⟨25,21,46,64⟩,⟨25,27,49,64⟩,⟨26,3,18,512⟩]

def thresholds5_198 : List Threshold := [⟨26,4,21,512⟩,⟨26,5,24,256⟩,⟨26,6,26,512⟩,⟨26,7,29,1⟩,⟨26,8,31,512⟩,⟨26,9,33,256⟩]

def thresholds5_204 : List Threshold := [⟨26,13,39,512⟩,⟨26,18,44,64⟩,⟨26,47,54,16⟩,⟨27,3,19,512⟩,⟨27,4,22,512⟩,⟨27,6,27,512⟩]

def thresholds5_210 : List Threshold := [⟨27,10,35,512⟩,⟨27,12,38,256⟩,⟨27,41,53,8⟩,⟨28,3,20,512⟩,⟨28,4,23,512⟩,⟨28,5,25,512⟩]

def thresholds5_216 : List Threshold := [⟨28,7,30,64⟩,⟨28,8,32,8⟩,⟨29,3,21,512⟩,⟨29,4,24,64⟩,⟨29,5,26,512⟩,⟨29,6,28,512⟩]

def thresholds5_222 : List Threshold := [⟨29,9,34,512⟩,⟨29,11,37,512⟩,⟨29,19,45,128⟩,⟨30,3,22,512⟩,⟨30,5,27,128⟩,⟨30,6,29,256⟩]

def thresholds5_228 : List Threshold := [⟨30,7,31,64⟩,⟨30,10,36,64⟩,⟨30,29,50,8⟩,⟨30,36,52,16⟩,⟨31,3,23,512⟩,⟨31,4,25,512⟩]

def thresholds5_234 : List Threshold := [⟨31,8,33,512⟩,⟨31,13,40,256⟩,⟨31,14,41,512⟩,⟨31,15,42,256⟩,⟨31,16,43,8⟩,⟨31,22,47,64⟩]

def thresholds5_240 : List Threshold := [⟨31,24,48,64⟩,⟨32,3,24,512⟩,⟨32,4,26,512⟩,⟨32,5,28,512⟩,⟨32,6,30,512⟩,⟨32,7,32,32⟩]

def thresholds5_246 : List Threshold := [⟨32,9,35,512⟩,⟨32,12,39,512⟩,⟨32,32,51,32⟩,⟨32,54,55,16⟩,⟨33,3,25,512⟩,⟨33,4,27,512⟩]

def thresholds5_252 : List Threshold := [⟨33,5,29,64⟩,⟨33,8,34,128⟩,⟨33,11,38,512⟩,⟨33,17,44,64⟩,⟨33,20,46,128⟩,⟨33,26,49,32⟩]

def thresholds5_258 : List Threshold := [⟨34,3,26,32⟩,⟨34,6,31,512⟩,⟨34,10,37,512⟩,⟨35,4,28,512⟩,⟨35,5,30,512⟩,⟨35,7,33,512⟩]

def thresholds5_264 : List Threshold := [⟨35,9,36,512⟩,⟨35,46,54,8⟩,⟨36,3,27,512⟩,⟨36,4,29,512⟩,⟨36,6,32,512⟩,⟨36,8,35,512⟩]

def thresholds5_270 : List Threshold := [⟨36,12,40,32⟩,⟨36,13,41,32⟩,⟨36,18,45,128⟩,⟨36,40,53,16⟩,⟨37,3,28,512⟩,⟨37,5,31,512⟩]

def thresholds5_276 : List Threshold := [⟨37,7,34,512⟩,⟨37,10,38,128⟩,⟨37,11,39,512⟩,⟨37,14,42,256⟩,⟨38,4,30,512⟩,⟨38,6,33,512⟩]

def thresholds5_282 : List Threshold := [⟨38,9,37,512⟩,⟨38,15,43,256⟩,⟨38,21,47,64⟩,⟨38,23,48,32⟩,⟨38,28,50,8⟩,⟨39,3,29,512⟩]

def thresholds5_288 : List Threshold := [⟨39,4,31,256⟩,⟨39,5,32,512⟩,⟨39,7,35,256⟩,⟨39,8,36,512⟩,⟨39,16,44,32⟩,⟨39,19,46,8⟩]

def thresholds5_294 : List Threshold := [⟨39,35,52,32⟩,⟨40,3,30,512⟩,⟨40,5,33,4⟩,⟨40,6,34,512⟩,⟨40,31,51,32⟩,⟨41,4,32,512⟩]

def thresholds5_300 : List Threshold := [⟨41,8,37,64⟩,⟨41,9,38,256⟩,⟨41,10,39,512⟩,⟨41,11,40,256⟩,⟨41,12,41,128⟩,⟨41,25,49,64⟩]

def thresholds5_306 : List Threshold := [⟨41,53,55,16⟩,⟨42,3,31,512⟩,⟨42,6,35,512⟩,⟨42,7,36,512⟩,⟨42,13,42,256⟩,⟨42,17,45,128⟩]

def thresholds5_312 : List Threshold := [⟨43,3,32,64⟩,⟨43,4,33,512⟩,⟨43,5,34,512⟩,⟨43,14,43,128⟩,⟨44,7,37,64⟩,⟨44,8,38,64⟩]

def thresholds5_318 : List Threshold := [⟨44,9,39,32⟩,⟨44,39,53,4⟩,⟨44,45,54,16⟩,⟨45,3,33,256⟩,⟨45,4,34,512⟩,⟨45,5,35,512⟩]

def thresholds5_324 : List Threshold := [⟨45,6,36,512⟩,⟨45,10,40,512⟩,⟨45,11,41,128⟩,⟨45,15,44,256⟩,⟨45,20,47,128⟩,⟨45,22,48,64⟩]

def thresholds5_330 : List Threshold := [⟨46,12,42,128⟩,⟨46,18,46,256⟩,⟨46,27,50,64⟩,⟨47,3,34,512⟩,⟨47,4,35,512⟩,⟨47,5,36,512⟩]

def thresholds5_336 : List Threshold := [⟨47,6,37,512⟩,⟨47,7,38,128⟩,⟨47,13,43,16⟩,⟨47,16,45,32⟩,⟨47,24,49,4⟩,⟨47,30,51,2⟩]

def thresholds5_342 : List Threshold := [⟨47,34,52,32⟩,⟨48,8,39,512⟩,⟨48,9,40,256⟩,⟨49,3,35,128⟩,⟨49,4,36,64⟩,⟨49,10,41,512⟩]

def thresholds5_348 : List Threshold := [⟨49,14,44,32⟩,⟨49,52,55,2⟩,⟨50,5,37,512⟩,⟨50,6,38,512⟩,⟨50,7,39,64⟩,⟨50,11,42,512⟩]

def thresholds5_354 : List Threshold := [⟨50,19,47,16⟩,⟨51,8,40,512⟩,⟨51,12,43,64⟩,⟨51,17,46,128⟩,⟨51,21,48,32⟩,⟨52,3,36,512⟩]

def thresholds5_360 : List Threshold := [⟨52,4,37,512⟩,⟨52,5,38,128⟩,⟨52,9,41,512⟩,⟨52,15,45,128⟩,⟨52,38,53,8⟩,⟨52,44,54,16⟩]

def thresholds5_366 : List Threshold := [⟨53,6,39,512⟩,⟨53,10,42,256⟩,⟨53,13,44,64⟩,⟨53,26,50,64⟩,⟨54,3,37,512⟩,⟨54,7,40,512⟩]

def thresholds5_372 : List Threshold := [⟨54,23,49,64⟩,⟨54,33,52,16⟩,⟨55,4,38,512⟩,⟨55,5,39,128⟩,⟨55,8,41,512⟩,⟨55,11,43,512⟩]

def thresholds5_378 : List Threshold := [⟨55,16,46,16⟩,⟨55,18,47,1⟩,⟨55,29,51,64⟩,⟨56,6,40,256⟩,⟨56,9,42,256⟩,⟨56,14,45,128⟩]

def thresholds5_384 : List Threshold := [⟨57,3,38,512⟩,⟨57,4,39,16⟩,⟨57,7,41,64⟩,⟨57,12,44,256⟩,⟨57,20,48,128⟩,⟨58,5,40,16⟩]

def thresholds5_390 : List Threshold := [⟨58,10,43,512⟩,⟨58,51,55,16⟩,⟨59,8,42,512⟩,⟨59,15,46,8⟩,⟨59,22,49,4⟩,⟨59,25,50,64⟩]

def thresholds5_396 : List Threshold := [⟨60,3,39,512⟩,⟨60,6,41,512⟩,⟨60,11,44,256⟩,⟨60,13,45,512⟩,⟨60,17,47,64⟩,⟨60,37,53,16⟩]

def thresholds5_402 : List Threshold := [⟨60,43,54,16⟩,⟨61,4,40,512⟩,⟨61,7,42,128⟩,⟨61,9,43,512⟩,⟨61,19,48,2⟩,⟨61,28,51,32⟩]

def thresholds5_408 : List Threshold := [⟨61,32,52,16⟩,⟨62,5,41,512⟩,⟨63,3,40,512⟩,⟨63,8,43,128⟩,⟨63,10,44,256⟩,⟨63,12,45,256⟩]

def thresholds5_414 : List Threshold := [⟨63,14,46,128⟩,⟨64,4,41,256⟩,⟨64,6,42,512⟩,⟨64,16,47,128⟩,⟨64,21,49,1⟩,⟨65,24,50,64⟩]

def thresholds5_420 : List Threshold := [⟨66,3,41,256⟩,⟨66,5,42,512⟩,⟨66,7,43,512⟩,⟨66,9,44,512⟩,⟨66,11,45,256⟩,⟨66,13,46,32⟩]

def thresholds5_426 : List Threshold := [⟨66,18,48,128⟩,⟨66,50,55,16⟩,⟨67,15,47,4⟩,⟨67,27,51,32⟩,⟨67,36,53,16⟩,⟨67,42,54,2⟩]

def thresholds5_432 : List Threshold := [⟨68,4,42,512⟩,⟨68,6,43,256⟩,⟨68,8,44,256⟩,⟨68,10,45,16⟩,⟨68,31,52,64⟩,⟨69,12,46,32⟩]

def thresholds5_438 : List Threshold := [⟨69,20,49,64⟩,⟨70,3,42,512⟩,⟨70,5,43,256⟩,⟨70,7,44,32⟩,⟨70,17,48,128⟩,⟨70,23,50,64⟩]

def thresholds5_444 : List Threshold := [⟨71,9,45,128⟩,⟨71,14,47,256⟩,⟨72,4,43,128⟩,⟨72,11,46,128⟩,⟨73,6,44,512⟩,⟨73,8,45,16⟩]

def thresholds5_450 : List Threshold := [⟨73,16,48,64⟩,⟨73,19,49,64⟩,⟨73,26,51,64⟩,⟨74,3,43,256⟩,⟨74,13,47,256⟩,⟨74,22,50,32⟩]

def thresholds5_456 : List Threshold := [⟨74,30,52,64⟩,⟨74,35,53,32⟩,⟨74,49,55,16⟩,⟨75,5,44,512⟩,⟨75,10,46,256⟩,⟨75,41,54,32⟩]

def thresholds5_462 : List Threshold := [⟨76,7,45,256⟩,⟨76,15,48,32⟩,⟨77,4,44,512⟩,⟨77,9,46,64⟩,⟨77,12,47,256⟩,⟨77,18,49,128⟩]

def thresholds5_468 : List Threshold := [⟨77,25,51,4⟩,⟨78,6,45,256⟩,⟨78,21,50,16⟩,⟨79,3,44,512⟩,⟨79,8,46,8⟩,⟨79,11,47,64⟩]

def thresholds5_474 : List Threshold := [⟨79,14,48,32⟩,⟨79,29,52,16⟩,⟨80,5,45,128⟩,⟨80,17,49,64⟩,⟨80,34,53,32⟩,⟨81,40,54,8⟩]

def thresholds5_480 : List Threshold := [⟨81,48,55,16⟩,⟨82,4,45,128⟩,⟨82,7,46,256⟩,⟨82,10,47,256⟩,⟨82,13,48,64⟩,⟨82,20,50,64⟩]

def thresholds5_486 : List Threshold := [⟨82,24,51,64⟩,⟨83,16,49,32⟩,⟨84,3,45,256⟩,⟨84,6,46,256⟩,⟨84,9,47,128⟩,⟨84,28,52,16⟩]

def thresholds5_492 : List Threshold := [⟨85,12,48,128⟩,⟨85,19,50,1⟩,⟨85,33,53,4⟩,⟨86,5,46,256⟩,⟨86,8,47,32⟩,⟨86,15,49,64⟩]

def thresholds5_498 : List Threshold := [⟨86,23,51,32⟩,⟨87,11,48,32⟩,⟨88,4,46,256⟩,⟨88,7,47,4⟩,⟨88,39,54,32⟩,⟨88,47,55,16⟩]

def thresholds5_504 : List Threshold := [⟨89,14,49,64⟩,⟨89,18,50,128⟩,⟨89,27,52,64⟩,⟨90,3,46,256⟩,⟨90,10,48,256⟩,⟨90,22,51,64⟩]

def thresholds5_510 : List Threshold := [⟨91,6,47,256⟩,⟨91,32,53,32⟩,⟨92,9,48,128⟩,⟨92,13,49,256⟩,⟨92,17,50,128⟩,⟨93,5,47,256⟩]

def thresholds5_516 : List Threshold := [⟨93,21,51,32⟩,⟨93,26,52,32⟩,⟨93,57,56,16⟩,⟨94,8,48,64⟩,⟨94,12,49,64⟩,⟨94,38,54,32⟩]

def thresholds5_522 : List Threshold := [⟨95,4,47,256⟩,⟨95,16,50,128⟩,⟨95,46,55,16⟩,⟨96,3,47,16⟩,⟨96,7,48,64⟩,⟨96,11,49,8⟩]

def thresholds5_528 : List Threshold := [⟨96,20,51,8⟩,⟨96,31,53,32⟩,⟨97,15,50,16⟩,⟨97,25,52,64⟩,⟨98,6,48,32⟩,⟨99,10,49,128⟩]

def thresholds5_534 : List Threshold := [⟨99,37,54,16⟩,⟨100,5,48,32⟩,⟨100,14,50,64⟩,⟨100,19,51,128⟩,⟨100,24,52,4⟩,⟨100,30,53,16⟩]

def thresholds5_540 : List Threshold := [⟨100,56,56,8⟩,⟨101,9,49,64⟩,⟨101,45,55,16⟩,⟨102,4,48,64⟩,⟨102,13,50,8⟩,⟨102,18,51,8⟩]

def thresholds5_546 : List Threshold := [⟨103,8,49,64⟩,⟨104,3,48,64⟩,⟨104,23,52,64⟩,⟨104,29,53,16⟩,⟨104,36,54,8⟩,⟨105,7,49,64⟩]

def thresholds5_552 : List Threshold := [⟨105,12,50,128⟩,⟨105,17,51,32⟩,⟨107,6,49,64⟩,⟨107,11,50,64⟩,⟨107,22,52,32⟩,⟨107,44,55,16⟩]

def thresholds5_558 : List Threshold := [⟨107,55,56,16⟩,⟨108,16,51,64⟩,⟨108,28,53,16⟩,⟨109,5,49,64⟩,⟨109,10,50,32⟩,⟨109,35,54,16⟩]

def thresholds5_564 : List Threshold := [⟨110,15,51,16⟩,⟨110,21,52,32⟩,⟨111,4,49,64⟩,⟨111,9,50,8⟩,⟨112,27,53,32⟩,⟨112,43,55,4⟩]

def thresholds5_570 : List Threshold := [⟨113,3,49,128⟩,⟨113,14,51,64⟩,⟨113,20,52,32⟩,⟨113,34,54,4⟩,⟨113,54,56,8⟩,⟨114,8,50,128⟩]

def thresholds5_576 : List Threshold := [⟨115,13,51,32⟩,⟨115,26,53,16⟩,⟨116,7,50,128⟩,⟨116,19,52,64⟩,⟨117,6,50,1⟩,⟨117,12,51,8⟩]

def thresholds5_582 : List Threshold := [⟨118,18,52,8⟩,⟨118,25,53,8⟩,⟨118,33,54,32⟩,⟨118,42,55,16⟩,⟨119,5,50,8⟩,⟨119,53,56,2⟩]

def thresholds5_588 : List Threshold := [⟨120,11,51,128⟩,⟨121,4,50,32⟩,⟨121,17,52,32⟩,⟨121,24,53,2⟩,⟨121,32,54,2⟩,⟨122,10,51,64⟩]

def thresholds5_594 : List Threshold := [⟨123,3,50,64⟩,⟨123,16,52,8⟩,⟨123,41,55,32⟩,⟨124,9,51,64⟩,⟨124,23,53,4⟩,⟨125,31,54,16⟩]

def thresholds5_600 : List Threshold := [⟨125,52,56,4⟩,⟨126,8,51,64⟩,⟨126,15,52,64⟩,⟨127,22,53,16⟩,⟨127,40,55,8⟩,⟨128,7,51,64⟩]

def thresholds5_606 : List Threshold := [⟨128,14,52,32⟩,⟨129,30,54,32⟩,⟨130,6,51,64⟩,⟨130,13,52,8⟩,⟨130,21,53,32⟩,⟨131,51,56,8⟩]

def thresholds5_612 : List Threshold := [⟨132,5,51,128⟩,⟨132,29,54,32⟩,⟨132,39,55,32⟩,⟨133,12,52,64⟩,⟨133,20,53,64⟩,⟨134,4,51,128⟩]

def thresholds5_618 : List Threshold := [⟨135,3,51,16⟩,⟨135,11,52,64⟩,⟨135,19,53,16⟩,⟨135,28,54,16⟩,⟨136,38,55,32⟩,⟨136,50,56,2⟩]

def thresholds5_624 : List Threshold := [⟨137,10,52,64⟩,⟨138,18,53,64⟩,⟨138,27,54,16⟩]

def band5 : List Threshold :=
  thresholds5_0 ++
  thresholds5_6 ++
  thresholds5_12 ++
  thresholds5_18 ++
  thresholds5_24 ++
  thresholds5_30 ++
  thresholds5_36 ++
  thresholds5_42 ++
  thresholds5_48 ++
  thresholds5_54 ++
  thresholds5_60 ++
  thresholds5_66 ++
  thresholds5_72 ++
  thresholds5_78 ++
  thresholds5_84 ++
  thresholds5_90 ++
  thresholds5_96 ++
  thresholds5_102 ++
  thresholds5_108 ++
  thresholds5_114 ++
  thresholds5_120 ++
  thresholds5_126 ++
  thresholds5_132 ++
  thresholds5_138 ++
  thresholds5_144 ++
  thresholds5_150 ++
  thresholds5_156 ++
  thresholds5_162 ++
  thresholds5_168 ++
  thresholds5_174 ++
  thresholds5_180 ++
  thresholds5_186 ++
  thresholds5_192 ++
  thresholds5_198 ++
  thresholds5_204 ++
  thresholds5_210 ++
  thresholds5_216 ++
  thresholds5_222 ++
  thresholds5_228 ++
  thresholds5_234 ++
  thresholds5_240 ++
  thresholds5_246 ++
  thresholds5_252 ++
  thresholds5_258 ++
  thresholds5_264 ++
  thresholds5_270 ++
  thresholds5_276 ++
  thresholds5_282 ++
  thresholds5_288 ++
  thresholds5_294 ++
  thresholds5_300 ++
  thresholds5_306 ++
  thresholds5_312 ++
  thresholds5_318 ++
  thresholds5_324 ++
  thresholds5_330 ++
  thresholds5_336 ++
  thresholds5_342 ++
  thresholds5_348 ++
  thresholds5_354 ++
  thresholds5_360 ++
  thresholds5_366 ++
  thresholds5_372 ++
  thresholds5_378 ++
  thresholds5_384 ++
  thresholds5_390 ++
  thresholds5_396 ++
  thresholds5_402 ++
  thresholds5_408 ++
  thresholds5_414 ++
  thresholds5_420 ++
  thresholds5_426 ++
  thresholds5_432 ++
  thresholds5_438 ++
  thresholds5_444 ++
  thresholds5_450 ++
  thresholds5_456 ++
  thresholds5_462 ++
  thresholds5_468 ++
  thresholds5_474 ++
  thresholds5_480 ++
  thresholds5_486 ++
  thresholds5_492 ++
  thresholds5_498 ++
  thresholds5_504 ++
  thresholds5_510 ++
  thresholds5_516 ++
  thresholds5_522 ++
  thresholds5_528 ++
  thresholds5_534 ++
  thresholds5_540 ++
  thresholds5_546 ++
  thresholds5_552 ++
  thresholds5_558 ++
  thresholds5_564 ++
  thresholds5_570 ++
  thresholds5_576 ++
  thresholds5_582 ++
  thresholds5_588 ++
  thresholds5_594 ++
  thresholds5_600 ++
  thresholds5_606 ++
  thresholds5_612 ++
  thresholds5_618 ++
  thresholds5_624

end Height2307Orders
end Pack_Z6970H2307OrderData05

section Pack_Z6970H2307OrderData06

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

namespace Height2307Orders

def thresholds6_0 : List Threshold := [⟨1,6,8,512⟩,⟨1,7,15,512⟩,⟨1,8,20,512⟩,⟨1,9,24,512⟩,⟨1,10,27,512⟩,⟨1,11,30,512⟩]

def thresholds6_6 : List Threshold := [⟨1,12,33,128⟩,⟨1,13,35,256⟩,⟨1,14,36,512⟩,⟨1,15,38,512⟩,⟨1,16,39,512⟩,⟨1,17,41,128⟩]

def thresholds6_12 : List Threshold := [⟨1,18,42,512⟩,⟨1,19,43,512⟩,⟨1,20,44,128⟩,⟨1,22,45,512⟩,⟨1,23,46,512⟩,⟨1,25,47,512⟩]

def thresholds6_18 : List Threshold := [⟨1,26,48,256⟩,⟨1,28,49,128⟩,⟨1,31,50,512⟩,⟨1,33,51,4⟩,⟨1,37,52,512⟩,⟨1,41,53,512⟩]

def thresholds6_24 : List Threshold := [⟨1,46,54,256⟩,⟨1,52,55,128⟩,⟨2,6,9,512⟩,⟨2,10,28,512⟩,⟨2,14,37,128⟩,⟨2,24,47,32⟩]

def thresholds6_30 : List Threshold := [⟨3,5,2,512⟩,⟨3,6,10,512⟩,⟨3,7,16,512⟩,⟨3,8,21,512⟩,⟨3,9,25,512⟩,⟨3,11,31,512⟩]

def thresholds6_36 : List Threshold := [⟨3,16,40,256⟩,⟨3,21,45,64⟩,⟨4,5,3,512⟩,⟨4,6,11,512⟩,⟨4,7,17,512⟩,⟨4,30,50,64⟩]

def thresholds6_42 : List Threshold := [⟨4,36,52,2⟩,⟨4,45,54,8⟩,⟨5,5,4,512⟩,⟨5,6,12,512⟩,⟨5,8,22,512⟩,⟨5,9,26,256⟩]

def thresholds6_48 : List Threshold := [⟨5,10,29,512⟩,⟨5,15,39,128⟩,⟨5,40,53,32⟩,⟨6,5,5,512⟩,⟨6,6,13,32⟩,⟨6,7,18,512⟩]

def thresholds6_54 : List Threshold := [⟨6,11,32,128⟩,⟨6,12,34,512⟩,⟨6,13,36,256⟩,⟨6,22,46,4⟩,⟨7,5,7,256⟩,⟨7,7,19,512⟩]

def thresholds6_60 : List Threshold := [⟨7,8,23,512⟩,⟨7,51,55,2⟩,⟨8,5,8,512⟩,⟨8,6,14,512⟩,⟨8,9,27,512⟩,⟨8,10,30,512⟩]

def thresholds6_66 : List Threshold := [⟨8,14,38,256⟩,⟨9,5,9,512⟩,⟨9,6,15,512⟩,⟨9,7,20,512⟩,⟨9,8,24,512⟩,⟨9,17,42,32⟩]

def thresholds6_72 : List Threshold := [⟨9,18,43,64⟩,⟨9,25,48,4⟩,⟨10,4,2,512⟩,⟨10,5,10,512⟩,⟨10,6,16,512⟩,⟨10,9,28,256⟩]

def thresholds6_78 : List Threshold := [⟨10,11,33,512⟩,⟨10,12,35,512⟩,⟨10,16,41,64⟩,⟨10,19,44,64⟩,⟨10,27,49,64⟩,⟨11,4,4,512⟩]

def thresholds6_84 : List Threshold := [⟨11,5,11,512⟩,⟨11,6,17,64⟩,⟨11,7,21,512⟩,⟨11,8,25,512⟩,⟨11,10,31,512⟩,⟨11,13,37,256⟩]

def thresholds6_90 : List Threshold := [⟨11,32,51,16⟩,⟨12,4,5,512⟩,⟨12,5,12,512⟩,⟨12,7,22,512⟩,⟨12,15,40,256⟩,⟨12,20,45,64⟩]

def thresholds6_96 : List Threshold := [⟨12,23,47,128⟩,⟨13,4,7,512⟩,⟨13,5,13,512⟩,⟨13,6,18,512⟩,⟨13,8,26,512⟩,⟨13,9,29,512⟩]

def thresholds6_102 : List Threshold := [⟨13,29,50,16⟩,⟨14,4,8,512⟩,⟨14,5,14,512⟩,⟨14,6,19,512⟩,⟨14,7,23,512⟩,⟨14,10,32,256⟩]

def thresholds6_108 : List Threshold := [⟨14,11,34,512⟩,⟨14,12,36,128⟩,⟨14,14,39,512⟩,⟨14,35,52,16⟩,⟨14,39,53,8⟩,⟨14,44,54,16⟩]

def thresholds6_114 : List Threshold := [⟨15,3,3,512⟩,⟨15,4,10,512⟩,⟨15,5,15,512⟩,⟨15,6,20,256⟩,⟨15,8,27,512⟩,⟨15,9,30,32⟩]

def thresholds6_120 : List Threshold := [⟨15,21,46,8⟩,⟨16,3,5,512⟩,⟨16,4,11,512⟩,⟨16,5,16,512⟩,⟨16,7,24,512⟩,⟨16,13,38,256⟩]

def thresholds6_126 : List Threshold := [⟨17,3,7,512⟩,⟨17,4,12,512⟩,⟨17,5,17,512⟩,⟨17,6,21,512⟩,⟨17,7,25,512⟩,⟨17,8,28,512⟩]

def thresholds6_132 : List Threshold := [⟨17,10,33,64⟩,⟨17,11,35,32⟩,⟨17,50,55,8⟩,⟨18,3,9,512⟩,⟨18,4,14,256⟩,⟨18,5,18,512⟩]

def thresholds6_138 : List Threshold := [⟨18,6,22,512⟩,⟨18,9,31,512⟩,⟨18,15,41,64⟩,⟨18,16,42,256⟩,⟨18,17,43,256⟩,⟨18,24,48,16⟩]

def thresholds6_144 : List Threshold := [⟨19,3,10,512⟩,⟨19,4,15,512⟩,⟨19,5,19,512⟩,⟨19,6,23,256⟩,⟨19,7,26,512⟩,⟨19,8,29,256⟩]

def thresholds6_150 : List Threshold := [⟨19,12,37,512⟩,⟨19,14,40,8⟩,⟨19,18,44,256⟩,⟨19,26,49,64⟩,⟨20,3,12,512⟩,⟨20,4,16,512⟩]

def thresholds6_156 : List Threshold := [⟨20,5,20,512⟩,⟨20,19,45,4⟩,⟨20,22,47,32⟩,⟨20,31,51,16⟩,⟨21,3,13,512⟩,⟨21,4,17,512⟩]

def thresholds6_162 : List Threshold := [⟨21,5,21,512⟩,⟨21,6,24,512⟩,⟨21,7,27,512⟩,⟨21,8,30,16⟩,⟨21,9,32,512⟩,⟨21,10,34,512⟩]

def thresholds6_168 : List Threshold := [⟨21,11,36,128⟩,⟨21,13,39,128⟩,⟨22,3,15,512⟩,⟨22,4,18,512⟩,⟨22,5,22,512⟩,⟨22,6,25,512⟩]

def thresholds6_174 : List Threshold := [⟨22,28,50,32⟩,⟨23,3,16,512⟩,⟨23,4,19,512⟩,⟨23,5,23,128⟩,⟨23,7,28,512⟩,⟨23,9,33,32⟩]

def thresholds6_180 : List Threshold := [⟨23,12,38,256⟩,⟨23,34,52,16⟩,⟨23,38,53,4⟩,⟨23,43,54,4⟩,⟨24,3,17,512⟩,⟨24,4,20,512⟩]

def thresholds6_186 : List Threshold := [⟨24,6,26,512⟩,⟨24,7,29,256⟩,⟨24,8,31,512⟩,⟨24,10,35,512⟩,⟨24,20,46,128⟩,⟨25,3,18,512⟩]

def thresholds6_192 : List Threshold := [⟨25,4,21,512⟩,⟨25,5,24,512⟩,⟨25,6,27,512⟩,⟨25,11,37,256⟩,⟨25,14,41,32⟩,⟨25,15,42,128⟩]

def thresholds6_198 : List Threshold := [⟨25,16,43,64⟩,⟨26,3,20,128⟩,⟨26,4,22,512⟩,⟨26,5,25,512⟩,⟨26,7,30,512⟩,⟨26,8,32,512⟩]

def thresholds6_204 : List Threshold := [⟨26,9,34,256⟩,⟨26,13,40,64⟩,⟨26,17,44,64⟩,⟨26,49,55,2⟩,⟨27,3,21,512⟩,⟨27,4,23,512⟩]

def thresholds6_210 : List Threshold := [⟨27,5,26,512⟩,⟨27,6,28,512⟩,⟨27,10,36,512⟩,⟨27,23,48,128⟩,⟨27,25,49,32⟩,⟨28,3,22,512⟩]

def thresholds6_216 : List Threshold := [⟨28,4,24,512⟩,⟨28,5,27,32⟩,⟨28,6,29,512⟩,⟨28,7,31,512⟩,⟨28,8,33,256⟩,⟨28,12,39,512⟩]

def thresholds6_222 : List Threshold := [⟨28,18,45,64⟩,⟨28,21,47,64⟩,⟨29,3,23,512⟩,⟨29,4,25,512⟩,⟨29,9,35,512⟩,⟨29,11,38,512⟩]

def thresholds6_228 : List Threshold := [⟨29,30,51,32⟩,⟨29,57,56,2⟩,⟨30,3,24,512⟩,⟨30,4,26,512⟩,⟨30,5,28,512⟩,⟨30,6,30,512⟩]

def thresholds6_234 : List Threshold := [⟨30,7,32,512⟩,⟨30,10,37,64⟩,⟨30,27,50,16⟩,⟨31,3,25,64⟩,⟨31,4,27,512⟩,⟨31,5,29,256⟩]

def thresholds6_240 : List Threshold := [⟨31,8,34,512⟩,⟨31,14,42,32⟩,⟨31,19,46,64⟩,⟨32,6,31,512⟩,⟨32,7,33,512⟩,⟨32,9,36,512⟩]

def thresholds6_246 : List Threshold := [⟨32,12,40,256⟩,⟨32,13,41,512⟩,⟨32,15,43,256⟩,⟨32,33,52,32⟩,⟨32,37,53,16⟩,⟨32,42,54,8⟩]

def thresholds6_252 : List Threshold := [⟨33,3,26,512⟩,⟨33,4,28,512⟩,⟨33,5,30,512⟩,⟨33,6,32,256⟩,⟨33,8,35,512⟩,⟨33,11,39,512⟩]

def thresholds6_258 : List Threshold := [⟨33,16,44,256⟩,⟨34,3,27,512⟩,⟨34,4,29,512⟩,⟨34,5,31,16⟩,⟨34,7,34,512⟩,⟨34,10,38,512⟩]

def thresholds6_264 : List Threshold := [⟨34,22,48,64⟩,⟨35,3,28,512⟩,⟨35,6,33,512⟩,⟨35,9,37,512⟩,⟨35,17,45,256⟩,⟨35,20,47,32⟩]

def thresholds6_270 : List Threshold := [⟨35,24,49,64⟩,⟨35,48,55,4⟩,⟨36,3,29,64⟩,⟨36,4,30,512⟩,⟨36,5,32,512⟩,⟨36,7,35,64⟩]

def thresholds6_276 : List Threshold := [⟨36,8,36,512⟩,⟨37,4,31,512⟩,⟨37,6,34,256⟩,⟨37,10,39,128⟩,⟨37,11,40,512⟩,⟨37,12,41,512⟩]

def thresholds6_282 : List Threshold := [⟨37,13,42,256⟩,⟨37,14,43,16⟩,⟨37,29,51,64⟩,⟨38,3,30,512⟩,⟨38,5,33,512⟩,⟨38,8,37,256⟩]

def thresholds6_288 : List Threshold := [⟨38,9,38,512⟩,⟨38,18,46,256⟩,⟨38,26,50,64⟩,⟨38,56,56,2⟩,⟨39,3,31,128⟩,⟨39,4,32,512⟩]

def thresholds6_294 : List Threshold := [⟨39,6,35,128⟩,⟨39,7,36,512⟩,⟨39,15,44,256⟩,⟨40,4,33,16⟩,⟨40,5,34,512⟩,⟨40,32,52,32⟩]

def thresholds6_300 : List Threshold := [⟨40,36,53,8⟩,⟨41,3,32,512⟩,⟨41,7,37,128⟩,⟨41,8,38,512⟩,⟨41,9,39,512⟩,⟨41,10,40,512⟩]

def thresholds6_306 : List Threshold := [⟨41,11,41,256⟩,⟨41,12,42,16⟩,⟨41,16,45,256⟩,⟨41,21,48,64⟩,⟨41,41,54,32⟩,⟨42,4,34,128⟩]

def thresholds6_312 : List Threshold := [⟨42,5,35,512⟩,⟨42,6,36,512⟩,⟨42,13,43,64⟩,⟨42,19,47,128⟩,⟨42,23,49,64⟩,⟨43,3,33,512⟩]

def thresholds6_318 : List Threshold := [⟨43,17,46,16⟩,⟨44,4,35,128⟩,⟨44,5,36,512⟩,⟨44,6,37,512⟩,⟨44,7,38,512⟩,⟨44,8,39,512⟩]

def thresholds6_324 : List Threshold := [⟨44,9,40,128⟩,⟨44,14,44,512⟩,⟨44,28,51,32⟩,⟨44,47,55,16⟩,⟨45,3,34,512⟩,⟨45,10,41,512⟩]

def thresholds6_330 : List Threshold := [⟨45,11,42,64⟩,⟨45,25,50,64⟩,⟨46,12,43,64⟩,⟨46,15,45,256⟩,⟨47,3,35,512⟩,⟨47,4,36,512⟩]

def thresholds6_336 : List Threshold := [⟨47,5,37,512⟩,⟨47,6,38,512⟩,⟨47,7,39,512⟩,⟨47,8,40,128⟩,⟨47,18,47,32⟩,⟨47,20,48,64⟩]

def thresholds6_342 : List Threshold := [⟨47,31,52,16⟩,⟨47,55,56,8⟩,⟨48,9,41,512⟩,⟨48,13,44,256⟩,⟨48,16,46,16⟩,⟨48,22,49,32⟩]

def thresholds6_348 : List Threshold := [⟨48,35,53,16⟩,⟨49,3,36,512⟩,⟨49,4,37,512⟩,⟨49,5,38,512⟩,⟨49,6,39,32⟩,⟨49,10,42,512⟩]

def thresholds6_354 : List Threshold := [⟨49,40,54,32⟩,⟨50,7,40,512⟩,⟨50,11,43,512⟩,⟨50,14,45,256⟩,⟨51,3,37,512⟩,⟨51,4,38,128⟩]

def thresholds6_360 : List Threshold := [⟨51,8,41,512⟩,⟨51,12,44,4⟩,⟨51,24,50,16⟩,⟨51,27,51,32⟩,⟨52,5,39,512⟩,⟨52,6,40,32⟩]

def thresholds6_366 : List Threshold := [⟨52,9,42,512⟩,⟨52,17,47,64⟩,⟨52,19,48,16⟩,⟨52,46,55,8⟩,⟨53,3,38,64⟩,⟨53,7,41,128⟩]

def thresholds6_372 : List Threshold := [⟨53,10,43,256⟩,⟨53,15,46,256⟩,⟨54,4,39,512⟩,⟨54,8,42,32⟩,⟨54,13,45,512⟩,⟨54,21,49,64⟩]

def thresholds6_378 : List Threshold := [⟨54,30,52,16⟩,⟨55,5,40,512⟩,⟨55,11,44,512⟩,⟨55,34,53,8⟩,⟨55,54,56,1⟩,⟨56,3,39,512⟩]

def thresholds6_384 : List Threshold := [⟨56,6,41,512⟩,⟨56,9,43,512⟩,⟨56,16,47,8⟩,⟨56,39,54,8⟩,⟨57,4,40,512⟩,⟨57,7,42,512⟩]

def thresholds6_390 : List Threshold := [⟨57,12,45,128⟩,⟨57,14,46,512⟩,⟨57,18,48,64⟩,⟨57,23,50,32⟩,⟨57,26,51,16⟩,⟨58,5,41,512⟩]

def thresholds6_396 : List Threshold := [⟨58,8,43,8⟩,⟨58,10,44,512⟩,⟨59,3,40,512⟩,⟨59,6,42,128⟩,⟨59,20,49,64⟩,⟨60,4,41,256⟩]

def thresholds6_402 : List Threshold := [⟨60,9,44,32⟩,⟨60,11,45,128⟩,⟨60,13,46,128⟩,⟨60,15,47,64⟩,⟨60,45,55,16⟩,⟨61,7,43,512⟩]

def thresholds6_408 : List Threshold := [⟨61,17,48,32⟩,⟨61,29,52,64⟩,⟨62,3,41,256⟩,⟨62,5,42,512⟩,⟨62,22,50,16⟩,⟨62,33,53,16⟩]

def thresholds6_414 : List Threshold := [⟨63,6,43,128⟩,⟨63,8,44,256⟩,⟨63,10,45,256⟩,⟨63,12,46,128⟩,⟨63,19,49,16⟩,⟨63,25,51,32⟩]

def thresholds6_420 : List Threshold := [⟨63,38,54,2⟩,⟨64,4,42,512⟩,⟨64,14,47,256⟩,⟨64,53,56,16⟩,⟨65,5,43,32⟩,⟨65,7,44,64⟩]

def thresholds6_426 : List Threshold := [⟨65,9,45,16⟩,⟨65,16,48,128⟩,⟨66,3,42,512⟩,⟨66,11,46,256⟩,⟨66,28,52,1⟩,⟨67,4,43,16⟩]

def thresholds6_432 : List Threshold := [⟨67,13,47,256⟩,⟨67,18,49,32⟩,⟨67,21,50,64⟩,⟨67,44,55,4⟩,⟨68,6,44,512⟩,⟨68,8,45,256⟩]

def thresholds6_438 : List Threshold := [⟨68,15,48,32⟩,⟨68,24,51,32⟩,⟨68,32,53,1⟩,⟨69,3,43,32⟩,⟨69,10,46,512⟩,⟨70,5,44,512⟩]

def thresholds6_444 : List Threshold := [⟨70,7,45,128⟩,⟨70,12,47,256⟩,⟨70,37,54,8⟩,⟨71,9,46,128⟩,⟨71,14,48,8⟩,⟨71,17,49,128⟩]

def thresholds6_450 : List Threshold := [⟨71,20,50,64⟩,⟨71,52,56,4⟩,⟨72,4,44,512⟩,⟨72,6,45,32⟩,⟨72,11,47,32⟩,⟨72,27,52,32⟩]

def thresholds6_456 : List Threshold := [⟨73,8,46,32⟩,⟨73,23,51,64⟩,⟨74,3,44,512⟩,⟨74,5,45,16⟩,⟨74,13,48,32⟩,⟨74,16,49,32⟩]

def thresholds6_462 : List Threshold := [⟨74,31,53,8⟩,⟨74,43,55,4⟩,⟨75,10,47,256⟩,⟨75,19,50,64⟩,⟨76,4,45,16⟩,⟨76,7,46,512⟩]

def thresholds6_468 : List Threshold := [⟨77,9,47,64⟩,⟨77,12,48,128⟩,⟨77,15,49,32⟩,⟨77,22,51,64⟩,⟨77,26,52,64⟩,⟨77,36,54,32⟩]

def thresholds6_474 : List Threshold := [⟨78,3,45,32⟩,⟨78,6,46,512⟩,⟨78,18,50,32⟩,⟨79,51,56,16⟩,⟨80,5,46,256⟩,⟨80,8,47,512⟩]

def thresholds6_480 : List Threshold := [⟨80,11,48,256⟩,⟨80,14,49,64⟩,⟨80,30,53,32⟩,⟨81,21,51,64⟩,⟨81,25,52,16⟩,⟨81,42,55,16⟩]

def thresholds6_486 : List Threshold := [⟨82,4,46,512⟩,⟨82,7,47,256⟩,⟨82,10,48,128⟩,⟨82,17,50,256⟩,⟨82,35,54,1⟩,⟨83,13,49,128⟩]

def thresholds6_492 : List Threshold := [⟨84,3,46,512⟩,⟨84,6,47,256⟩,⟨84,9,48,32⟩,⟨84,16,50,2⟩,⟨84,20,51,32⟩,⟨85,12,49,16⟩]

def thresholds6_498 : List Threshold := [⟨85,24,52,8⟩,⟨85,29,53,64⟩,⟨86,5,47,256⟩,⟨86,8,48,1⟩,⟨86,50,56,16⟩,⟨87,15,50,32⟩]

def thresholds6_504 : List Threshold := [⟨87,41,55,4⟩,⟨88,4,47,256⟩,⟨88,11,49,128⟩,⟨88,19,51,128⟩,⟨88,34,54,16⟩,⟨89,7,48,256⟩]

def thresholds6_510 : List Threshold := [⟨89,23,52,32⟩,⟨89,28,53,16⟩,⟨90,3,47,512⟩,⟨90,10,49,64⟩,⟨90,14,50,64⟩,⟨91,6,48,256⟩]

def thresholds6_516 : List Threshold := [⟨91,18,51,128⟩,⟨92,9,49,32⟩,⟨92,13,50,2⟩,⟨92,49,56,1⟩,⟨93,5,48,256⟩,⟨93,17,51,4⟩]

def thresholds6_522 : List Threshold := [⟨93,22,52,64⟩,⟨93,27,53,8⟩,⟨93,33,54,16⟩,⟨93,40,55,8⟩,⟨94,8,49,8⟩,⟨95,4,48,256⟩]

def thresholds6_528 : List Threshold := [⟨95,12,50,128⟩,⟨96,3,48,32⟩,⟨96,16,51,32⟩,⟨96,21,52,64⟩,⟨97,7,49,256⟩,⟨97,11,50,32⟩]

def thresholds6_534 : List Threshold := [⟨97,26,53,16⟩,⟨98,32,54,32⟩,⟨99,6,49,256⟩,⟨99,10,50,8⟩,⟨99,15,51,128⟩,⟨99,20,52,64⟩]

def thresholds6_540 : List Threshold := [⟨99,39,55,16⟩,⟨99,48,56,16⟩,⟨100,5,49,8⟩,⟨101,14,51,32⟩,⟨101,25,53,64⟩,⟨102,4,49,32⟩]

def thresholds6_546 : List Threshold := [⟨102,9,50,256⟩,⟨102,19,52,64⟩,⟨102,31,54,16⟩,⟨104,3,49,64⟩,⟨104,8,50,128⟩,⟨104,13,51,128⟩]

def thresholds6_552 : List Threshold := [⟨104,24,53,32⟩,⟨104,38,55,16⟩,⟨105,18,52,128⟩,⟨105,47,56,16⟩,⟨106,7,50,128⟩,⟨106,12,51,64⟩]

def thresholds6_558 : List Threshold := [⟨106,30,54,16⟩,⟨107,17,52,16⟩,⟨107,23,53,8⟩,⟨108,6,50,256⟩,⟨108,11,51,32⟩,⟨109,37,55,16⟩]

def thresholds6_564 : List Threshold := [⟨110,5,50,256⟩,⟨110,10,51,16⟩,⟨110,16,52,64⟩,⟨110,22,53,8⟩,⟨110,29,54,32⟩,⟨111,4,50,16⟩]

def thresholds6_570 : List Threshold := [⟨111,46,56,16⟩,⟨112,9,51,8⟩,⟨112,15,52,32⟩,⟨113,3,50,64⟩,⟨113,21,53,16⟩,⟨113,28,54,4⟩]

def thresholds6_576 : List Threshold := [⟨113,36,55,4⟩,⟨114,8,51,4⟩,⟨115,14,52,128⟩,⟨116,7,51,8⟩,⟨116,20,53,32⟩,⟨116,45,56,8⟩]

def thresholds6_582 : List Threshold := [⟨117,13,52,64⟩,⟨117,27,54,32⟩,⟨118,6,51,16⟩,⟨118,35,55,32⟩,⟨118,57,57,2⟩,⟨119,12,52,32⟩]

def thresholds6_588 : List Threshold := [⟨119,19,53,64⟩,⟨120,5,51,32⟩,⟨120,26,54,32⟩,⟨121,11,52,32⟩,⟨121,18,53,32⟩,⟨121,44,56,4⟩]

def thresholds6_594 : List Threshold := [⟨122,4,51,64⟩,⟨122,34,55,32⟩,⟨123,10,52,16⟩,⟨123,25,54,32⟩,⟨124,3,51,128⟩,⟨124,17,53,64⟩]

def thresholds6_600 : List Threshold := [⟨125,9,52,16⟩,⟨125,33,55,8⟩,⟨125,56,57,16⟩,⟨126,16,53,32⟩,⟨126,24,54,32⟩,⟨126,43,56,8⟩]

def thresholds6_606 : List Threshold := [⟨127,8,52,16⟩,⟨128,15,53,16⟩,⟨129,7,52,32⟩,⟨129,23,54,64⟩,⟨129,32,55,32⟩,⟨130,55,57,4⟩]

def thresholds6_612 : List Threshold := [⟨131,6,52,32⟩,⟨131,14,53,128⟩,⟨131,22,54,8⟩,⟨131,42,56,32⟩,⟨132,31,55,16⟩,⟨133,5,52,64⟩]

def thresholds6_618 : List Threshold := [⟨133,13,53,64⟩,⟨134,21,54,32⟩,⟨135,4,52,128⟩,⟨135,12,53,64⟩,⟨135,30,55,8⟩,⟨135,41,56,16⟩]

def thresholds6_624 : List Threshold := [⟨136,3,52,4⟩,⟨136,20,54,4⟩,⟨136,54,57,8⟩,⟨137,11,53,64⟩]

def band6 : List Threshold :=
  thresholds6_0 ++
  thresholds6_6 ++
  thresholds6_12 ++
  thresholds6_18 ++
  thresholds6_24 ++
  thresholds6_30 ++
  thresholds6_36 ++
  thresholds6_42 ++
  thresholds6_48 ++
  thresholds6_54 ++
  thresholds6_60 ++
  thresholds6_66 ++
  thresholds6_72 ++
  thresholds6_78 ++
  thresholds6_84 ++
  thresholds6_90 ++
  thresholds6_96 ++
  thresholds6_102 ++
  thresholds6_108 ++
  thresholds6_114 ++
  thresholds6_120 ++
  thresholds6_126 ++
  thresholds6_132 ++
  thresholds6_138 ++
  thresholds6_144 ++
  thresholds6_150 ++
  thresholds6_156 ++
  thresholds6_162 ++
  thresholds6_168 ++
  thresholds6_174 ++
  thresholds6_180 ++
  thresholds6_186 ++
  thresholds6_192 ++
  thresholds6_198 ++
  thresholds6_204 ++
  thresholds6_210 ++
  thresholds6_216 ++
  thresholds6_222 ++
  thresholds6_228 ++
  thresholds6_234 ++
  thresholds6_240 ++
  thresholds6_246 ++
  thresholds6_252 ++
  thresholds6_258 ++
  thresholds6_264 ++
  thresholds6_270 ++
  thresholds6_276 ++
  thresholds6_282 ++
  thresholds6_288 ++
  thresholds6_294 ++
  thresholds6_300 ++
  thresholds6_306 ++
  thresholds6_312 ++
  thresholds6_318 ++
  thresholds6_324 ++
  thresholds6_330 ++
  thresholds6_336 ++
  thresholds6_342 ++
  thresholds6_348 ++
  thresholds6_354 ++
  thresholds6_360 ++
  thresholds6_366 ++
  thresholds6_372 ++
  thresholds6_378 ++
  thresholds6_384 ++
  thresholds6_390 ++
  thresholds6_396 ++
  thresholds6_402 ++
  thresholds6_408 ++
  thresholds6_414 ++
  thresholds6_420 ++
  thresholds6_426 ++
  thresholds6_432 ++
  thresholds6_438 ++
  thresholds6_444 ++
  thresholds6_450 ++
  thresholds6_456 ++
  thresholds6_462 ++
  thresholds6_468 ++
  thresholds6_474 ++
  thresholds6_480 ++
  thresholds6_486 ++
  thresholds6_492 ++
  thresholds6_498 ++
  thresholds6_504 ++
  thresholds6_510 ++
  thresholds6_516 ++
  thresholds6_522 ++
  thresholds6_528 ++
  thresholds6_534 ++
  thresholds6_540 ++
  thresholds6_546 ++
  thresholds6_552 ++
  thresholds6_558 ++
  thresholds6_564 ++
  thresholds6_570 ++
  thresholds6_576 ++
  thresholds6_582 ++
  thresholds6_588 ++
  thresholds6_594 ++
  thresholds6_600 ++
  thresholds6_606 ++
  thresholds6_612 ++
  thresholds6_618 ++
  thresholds6_624

end Height2307Orders
end Pack_Z6970H2307OrderData06

section Pack_Z6970H2307OrderData07

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

namespace Height2307Orders

def thresholds7_0 : List Threshold := [⟨1,6,9,512⟩,⟨1,7,16,512⟩,⟨1,8,21,512⟩,⟨1,9,25,512⟩,⟨1,10,28,512⟩,⟨1,11,31,512⟩]

def thresholds7_6 : List Threshold := [⟨1,12,33,512⟩,⟨1,13,35,512⟩,⟨1,14,37,512⟩,⟨1,15,39,512⟩,⟨1,16,40,512⟩,⟨1,17,41,512⟩]

def thresholds7_12 : List Threshold := [⟨1,18,42,512⟩,⟨1,19,43,512⟩,⟨1,20,44,512⟩,⟨1,21,45,512⟩,⟨1,22,46,512⟩,⟨1,23,47,256⟩]

def thresholds7_18 : List Threshold := [⟨1,25,48,512⟩,⟨1,27,49,512⟩,⟨1,29,50,512⟩,⟨1,31,51,64⟩,⟨1,34,52,128⟩,⟨1,38,53,512⟩]

def thresholds7_24 : List Threshold := [⟨1,42,54,256⟩,⟨1,47,55,64⟩,⟨1,54,56,128⟩,⟨2,5,2,512⟩,⟨2,6,10,512⟩,⟨2,10,29,128⟩]

def thresholds7_30 : List Threshold := [⟨2,12,34,512⟩,⟨2,13,36,512⟩,⟨2,18,43,128⟩,⟨2,19,44,64⟩,⟨3,5,3,512⟩,⟨3,6,11,512⟩]

def thresholds7_36 : List Threshold := [⟨3,7,17,512⟩,⟨3,8,22,512⟩,⟨3,9,26,512⟩,⟨3,11,32,256⟩,⟨3,14,38,128⟩,⟨3,17,42,256⟩]

def thresholds7_42 : List Threshold := [⟨3,20,45,16⟩,⟨4,5,4,512⟩,⟨4,6,12,512⟩,⟨4,7,18,512⟩,⟨4,16,41,64⟩,⟨4,37,53,16⟩]

def thresholds7_48 : List Threshold := [⟨5,5,6,512⟩,⟨5,6,13,512⟩,⟨5,8,23,512⟩,⟨5,9,27,64⟩,⟨5,10,30,256⟩,⟨5,26,49,128⟩]

def thresholds7_54 : List Threshold := [⟨6,5,7,512⟩,⟨6,6,14,512⟩,⟨6,7,19,512⟩,⟨6,12,35,256⟩,⟨6,15,40,64⟩,⟨6,21,46,128⟩]

def thresholds7_60 : List Threshold := [⟨6,24,48,64⟩,⟨6,28,50,64⟩,⟨7,5,8,512⟩,⟨7,6,15,2⟩,⟨7,7,20,512⟩,⟨7,8,24,512⟩]

def thresholds7_66 : List Threshold := [⟨7,11,33,512⟩,⟨7,13,37,512⟩,⟨7,41,54,32⟩,⟨7,53,56,2⟩,⟨8,5,9,512⟩,⟨8,9,28,512⟩]

def thresholds7_72 : List Threshold := [⟨8,10,31,256⟩,⟨9,4,2,512⟩,⟨9,5,10,512⟩,⟨9,6,16,512⟩,⟨9,7,21,512⟩,⟨9,8,25,512⟩]

def thresholds7_78 : List Threshold := [⟨9,14,39,256⟩,⟨9,33,52,16⟩,⟨9,46,55,2⟩,⟨10,4,4,512⟩,⟨10,5,11,512⟩,⟨10,6,17,512⟩]

def thresholds7_84 : List Threshold := [⟨10,7,22,256⟩,⟨10,9,29,128⟩,⟨10,11,34,64⟩,⟨10,12,36,64⟩,⟨10,22,47,128⟩,⟨10,30,51,32⟩]

def thresholds7_90 : List Threshold := [⟨11,4,6,64⟩,⟨11,5,12,512⟩,⟨11,6,18,512⟩,⟨11,8,26,512⟩,⟨11,10,32,128⟩,⟨11,16,42,4⟩]

def thresholds7_96 : List Threshold := [⟨11,17,43,128⟩,⟨11,18,44,64⟩,⟨12,4,7,512⟩,⟨12,5,13,512⟩,⟨12,6,19,128⟩,⟨12,7,23,512⟩]

def thresholds7_102 : List Threshold := [⟨12,13,38,512⟩,⟨12,19,45,32⟩,⟨13,4,8,512⟩,⟨13,5,14,512⟩,⟨13,8,27,512⟩,⟨13,9,30,512⟩]

def thresholds7_108 : List Threshold := [⟨13,15,41,256⟩,⟨14,3,3,512⟩,⟨14,4,10,512⟩,⟨14,5,15,512⟩,⟨14,6,20,512⟩,⟨14,7,24,512⟩]

def thresholds7_114 : List Threshold := [⟨14,10,33,64⟩,⟨14,11,35,512⟩,⟨14,25,49,128⟩,⟨14,36,53,32⟩,⟨15,3,5,512⟩,⟨15,4,11,512⟩]

def thresholds7_120 : List Threshold := [⟨15,5,16,512⟩,⟨15,6,21,512⟩,⟨15,7,25,512⟩,⟨15,8,28,512⟩,⟨15,9,31,32⟩,⟨15,12,37,512⟩]

def thresholds7_126 : List Threshold := [⟨15,14,40,512⟩,⟨15,20,46,256⟩,⟨15,23,48,64⟩,⟨15,27,50,64⟩,⟨16,3,7,512⟩,⟨16,4,13,512⟩]

def thresholds7_132 : List Threshold := [⟨16,5,18,8⟩,⟨16,6,22,512⟩,⟨16,40,54,16⟩,⟨17,3,9,512⟩,⟨17,4,14,512⟩,⟨17,5,19,4⟩]

def thresholds7_138 : List Threshold := [⟨17,7,26,512⟩,⟨17,8,29,512⟩,⟨17,10,34,32⟩,⟨17,13,39,512⟩,⟨17,52,56,16⟩,⟨18,3,11,256⟩]

def thresholds7_144 : List Threshold := [⟨18,4,15,512⟩,⟨18,6,23,512⟩,⟨18,9,32,512⟩,⟨18,11,36,512⟩,⟨18,21,47,64⟩,⟨18,32,52,16⟩]

def thresholds7_150 : List Threshold := [⟨19,3,12,512⟩,⟨19,4,17,64⟩,⟨19,5,20,512⟩,⟨19,6,24,512⟩,⟨19,7,27,512⟩,⟨19,8,30,512⟩]

def thresholds7_156 : List Threshold := [⟨19,12,38,256⟩,⟨19,15,42,64⟩,⟨19,16,43,256⟩,⟨19,17,44,64⟩,⟨19,29,51,64⟩,⟨19,45,55,16⟩]

def thresholds7_162 : List Threshold := [⟨20,3,14,512⟩,⟨20,4,18,512⟩,⟨20,5,21,512⟩,⟨20,6,25,512⟩,⟨20,7,28,128⟩,⟨20,14,41,64⟩]

def thresholds7_168 : List Threshold := [⟨20,18,45,32⟩,⟨21,3,15,512⟩,⟨21,4,19,512⟩,⟨21,5,22,512⟩,⟨21,8,31,256⟩,⟨21,9,33,512⟩]

def thresholds7_174 : List Threshold := [⟨21,10,35,512⟩,⟨21,11,37,32⟩,⟨22,3,16,512⟩,⟨22,4,20,512⟩,⟨22,5,23,512⟩,⟨22,6,26,512⟩]

def thresholds7_180 : List Threshold := [⟨22,7,29,512⟩,⟨22,13,40,512⟩,⟨22,19,46,8⟩,⟨22,24,49,64⟩,⟨22,35,53,2⟩,⟨23,3,18,512⟩]

def thresholds7_186 : List Threshold := [⟨23,4,21,512⟩,⟨23,5,24,512⟩,⟨23,6,27,512⟩,⟨23,8,32,64⟩,⟨23,9,34,256⟩,⟨23,12,39,64⟩]

def thresholds7_192 : List Threshold := [⟨23,22,48,64⟩,⟨23,26,50,32⟩,⟨24,3,19,512⟩,⟨24,4,22,512⟩,⟨24,5,25,512⟩,⟨24,7,30,512⟩]

def thresholds7_198 : List Threshold := [⟨24,10,36,512⟩,⟨25,3,20,512⟩,⟨25,4,23,512⟩,⟨25,5,26,512⟩,⟨25,6,28,512⟩,⟨25,11,38,256⟩]

def thresholds7_204 : List Threshold := [⟨25,39,54,32⟩,⟨26,3,21,512⟩,⟨26,4,24,512⟩,⟨26,6,29,512⟩,⟨26,7,31,512⟩,⟨26,8,33,512⟩]

def thresholds7_210 : List Threshold := [⟨26,9,35,512⟩,⟨26,14,42,128⟩,⟨26,15,43,256⟩,⟨26,16,44,64⟩,⟨26,20,47,128⟩,⟨26,51,56,8⟩]

def thresholds7_216 : List Threshold := [⟨27,3,22,512⟩,⟨27,4,25,512⟩,⟨27,5,27,512⟩,⟨27,10,37,512⟩,⟨27,13,41,512⟩,⟨27,17,45,8⟩]

def thresholds7_222 : List Threshold := [⟨27,28,51,32⟩,⟨27,31,52,64⟩,⟨28,3,23,512⟩,⟨28,4,26,512⟩,⟨28,5,28,512⟩,⟨28,6,30,512⟩]

def thresholds7_228 : List Threshold := [⟨28,7,32,512⟩,⟨28,8,34,512⟩,⟨28,12,40,512⟩,⟨28,44,55,32⟩,⟨29,3,24,512⟩,⟨29,4,27,128⟩]

def thresholds7_234 : List Threshold := [⟨29,5,29,512⟩,⟨29,6,31,512⟩,⟨29,9,36,512⟩,⟨29,11,39,512⟩,⟨30,3,25,512⟩,⟨30,7,33,512⟩]

def thresholds7_240 : List Threshold := [⟨30,8,35,512⟩,⟨30,10,38,256⟩,⟨30,18,46,256⟩,⟨30,23,49,128⟩,⟨31,3,26,512⟩,⟨31,4,28,512⟩]

def thresholds7_246 : List Threshold := [⟨31,5,30,512⟩,⟨31,6,32,512⟩,⟨31,9,37,16⟩,⟨31,21,48,256⟩,⟨31,25,50,64⟩,⟨31,34,53,32⟩]

def thresholds7_252 : List Threshold := [⟨32,3,27,512⟩,⟨32,4,29,512⟩,⟨32,5,31,512⟩,⟨32,7,34,512⟩,⟨32,12,41,128⟩,⟨32,13,42,256⟩]

def thresholds7_258 : List Threshold := [⟨32,14,43,256⟩,⟨33,3,28,512⟩,⟨33,4,30,256⟩,⟨33,6,33,512⟩,⟨33,8,36,512⟩,⟨33,11,40,512⟩]

def thresholds7_264 : List Threshold := [⟨33,15,44,512⟩,⟨33,19,47,128⟩,⟨33,38,54,8⟩,⟨34,3,29,256⟩,⟨34,5,32,512⟩,⟨34,7,35,512⟩]

def thresholds7_270 : List Threshold := [⟨34,9,38,128⟩,⟨34,10,39,512⟩,⟨34,16,45,256⟩,⟨35,4,31,512⟩,⟨35,6,34,512⟩,⟨35,8,37,512⟩]

def thresholds7_276 : List Threshold := [⟨35,27,51,64⟩,⟨35,30,52,64⟩,⟨35,50,56,16⟩,⟨36,3,30,512⟩,⟨36,4,32,128⟩,⟨36,5,33,512⟩]

def thresholds7_282 : List Threshold := [⟨36,7,36,512⟩,⟨36,17,46,128⟩,⟨36,43,55,8⟩,⟨37,3,31,512⟩,⟨37,5,34,256⟩,⟨37,6,35,512⟩]

def thresholds7_288 : List Threshold := [⟨37,9,39,128⟩,⟨37,10,40,512⟩,⟨37,11,41,512⟩,⟨37,12,42,512⟩,⟨37,13,43,128⟩,⟨37,20,48,32⟩]

def thresholds7_294 : List Threshold := [⟨37,22,49,128⟩,⟨38,4,33,512⟩,⟨38,7,37,256⟩,⟨38,8,38,512⟩,⟨38,14,44,256⟩,⟨38,24,50,32⟩]

def thresholds7_300 : List Threshold := [⟨39,3,32,512⟩,⟨39,5,35,256⟩,⟨39,6,36,512⟩,⟨39,15,45,64⟩,⟨39,18,47,128⟩,⟨39,33,53,32⟩]

def thresholds7_306 : List Threshold := [⟨40,3,33,512⟩,⟨40,4,34,512⟩,⟨40,9,40,1⟩,⟨41,5,36,256⟩,⟨41,6,37,512⟩,⟨41,7,38,512⟩]

def thresholds7_312 : List Threshold := [⟨41,8,39,512⟩,⟨41,10,41,512⟩,⟨41,11,42,512⟩,⟨41,12,43,16⟩,⟨41,16,46,16⟩,⟨41,37,54,8⟩]

def thresholds7_318 : List Threshold := [⟨42,3,34,512⟩,⟨42,4,35,512⟩,⟨42,13,44,16⟩,⟨42,26,51,64⟩,⟨42,29,52,32⟩,⟨43,6,38,64⟩]

def thresholds7_324 : List Threshold := [⟨43,7,39,32⟩,⟨43,19,48,32⟩,⟨43,21,49,64⟩,⟨43,49,56,4⟩,⟨44,3,35,512⟩,⟨44,4,36,512⟩]

def thresholds7_330 : List Threshold := [⟨44,5,37,512⟩,⟨44,8,40,512⟩,⟨44,9,41,512⟩,⟨44,10,42,64⟩,⟨44,14,45,256⟩,⟨44,17,47,16⟩]

def thresholds7_336 : List Threshold := [⟨44,42,55,8⟩,⟨45,11,43,256⟩,⟨45,23,50,128⟩,⟨46,3,36,512⟩,⟨46,4,37,512⟩,⟨46,5,38,512⟩]

def thresholds7_342 : List Threshold := [⟨46,6,39,512⟩,⟨46,7,40,128⟩,⟨46,12,44,64⟩,⟨46,15,46,128⟩,⟨46,32,53,16⟩,⟨47,8,41,512⟩]

def thresholds7_348 : List Threshold := [⟨47,9,42,32⟩,⟨48,3,37,512⟩,⟨48,4,38,512⟩,⟨48,5,39,64⟩,⟨48,10,43,32⟩,⟨48,13,45,256⟩]

def thresholds7_354 : List Threshold := [⟨48,25,51,8⟩,⟨49,6,40,512⟩,⟨49,7,41,64⟩,⟨49,16,47,64⟩,⟨49,18,48,256⟩,⟨49,20,49,128⟩]

def thresholds7_360 : List Threshold := [⟨49,28,52,64⟩,⟨49,36,54,32⟩,⟨50,3,38,512⟩,⟨50,8,42,128⟩,⟨50,11,44,512⟩,⟨50,14,46,64⟩]

def thresholds7_366 : List Threshold := [⟨51,4,39,512⟩,⟨51,5,40,512⟩,⟨51,9,43,64⟩,⟨51,12,45,8⟩,⟨51,22,50,128⟩,⟨51,48,56,4⟩]

def thresholds7_372 : List Threshold := [⟨52,6,41,512⟩,⟨52,41,55,16⟩,⟨52,57,57,2⟩,⟨53,3,39,512⟩,⟨53,4,40,128⟩,⟨53,7,42,512⟩]

def thresholds7_378 : List Threshold := [⟨53,10,44,512⟩,⟨53,15,47,64⟩,⟨53,17,48,64⟩,⟨53,31,53,32⟩,⟨54,5,41,512⟩,⟨54,8,43,512⟩]

def thresholds7_384 : List Threshold := [⟨54,13,46,256⟩,⟨54,19,49,128⟩,⟨54,24,51,16⟩,⟨55,3,40,128⟩,⟨55,6,42,256⟩,⟨55,9,44,2⟩]

def thresholds7_390 : List Threshold := [⟨55,11,45,512⟩,⟨55,27,52,32⟩,⟨56,4,41,256⟩,⟨56,7,43,32⟩,⟨56,21,50,128⟩,⟨56,35,54,32⟩]

def thresholds7_396 : List Threshold := [⟨57,5,42,64⟩,⟨57,10,45,16⟩,⟨57,12,46,256⟩,⟨57,14,47,256⟩,⟨57,16,48,64⟩,⟨58,3,41,256⟩]

def thresholds7_402 : List Threshold := [⟨58,8,44,256⟩,⟨58,18,49,64⟩,⟨59,4,42,32⟩,⟨59,6,43,512⟩,⟨59,30,53,1⟩,⟨59,40,55,8⟩]

def thresholds7_408 : List Threshold := [⟨59,47,56,8⟩,⟨60,7,44,32⟩,⟨60,9,45,256⟩,⟨60,11,46,256⟩,⟨60,13,47,128⟩,⟨60,20,50,2⟩]

def thresholds7_414 : List Threshold := [⟨60,23,51,128⟩,⟨60,56,57,1⟩,⟨61,3,42,64⟩,⟨61,5,43,512⟩,⟨61,15,48,256⟩,⟨61,26,52,64⟩]

def thresholds7_420 : List Threshold := [⟨62,17,49,64⟩,⟨63,4,43,512⟩,⟨63,6,44,512⟩,⟨63,8,45,512⟩,⟨63,10,46,512⟩,⟨63,12,47,128⟩]

def thresholds7_426 : List Threshold := [⟨63,34,54,32⟩,⟨64,14,48,128⟩,⟨65,3,43,512⟩,⟨65,5,44,512⟩,⟨65,7,45,512⟩,⟨65,9,46,128⟩]

def thresholds7_432 : List Threshold := [⟨65,19,50,128⟩,⟨65,22,51,128⟩,⟨65,29,53,8⟩,⟨66,11,47,256⟩,⟨66,16,49,256⟩,⟨66,25,52,32⟩]

def thresholds7_438 : List Threshold := [⟨66,39,55,8⟩,⟨66,46,56,2⟩,⟨67,4,44,512⟩,⟨67,6,45,256⟩,⟨67,13,48,128⟩,⟨68,8,46,512⟩]

def thresholds7_444 : List Threshold := [⟨68,10,47,32⟩,⟨68,18,50,16⟩,⟨68,55,57,4⟩,⟨69,3,44,512⟩,⟨69,5,45,256⟩,⟨69,15,49,128⟩]

def thresholds7_450 : List Threshold := [⟨69,21,51,128⟩,⟨69,33,54,32⟩,⟨70,7,46,512⟩,⟨70,12,48,256⟩,⟨71,4,45,256⟩,⟨71,9,47,256⟩]

def thresholds7_456 : List Threshold := [⟨71,24,52,64⟩,⟨71,28,53,64⟩,⟨72,6,46,256⟩,⟨72,11,48,32⟩,⟨72,14,49,256⟩,⟨72,17,50,128⟩]

def thresholds7_462 : List Threshold := [⟨73,3,45,256⟩,⟨73,8,47,128⟩,⟨73,20,51,128⟩,⟨73,38,55,32⟩,⟨73,45,56,2⟩,⟨74,5,46,256⟩]

def thresholds7_468 : List Threshold := [⟨75,7,47,64⟩,⟨75,10,48,256⟩,⟨75,13,49,256⟩,⟨75,16,50,128⟩,⟨75,23,52,32⟩,⟨75,32,54,64⟩]

def thresholds7_474 : List Threshold := [⟨76,4,46,512⟩,⟨76,19,51,32⟩,⟨76,27,53,64⟩,⟨76,54,57,16⟩,⟨77,6,47,64⟩,⟨77,9,48,128⟩]

def thresholds7_480 : List Threshold := [⟨77,12,49,64⟩,⟨78,3,46,512⟩,⟨78,15,50,128⟩,⟨79,5,47,64⟩,⟨79,8,48,64⟩,⟨79,18,51,4⟩]

def thresholds7_486 : List Threshold := [⟨79,22,52,64⟩,⟨79,37,55,32⟩,⟨80,11,49,256⟩,⟨80,26,53,16⟩,⟨80,31,54,32⟩,⟨80,44,56,8⟩]

def thresholds7_492 : List Threshold := [⟨81,4,47,64⟩,⟨81,7,48,16⟩,⟨81,14,50,256⟩,⟨82,10,49,128⟩,⟨82,17,51,1⟩,⟨83,3,47,128⟩]

def thresholds7_498 : List Threshold := [⟨83,6,48,16⟩,⟨83,13,50,64⟩,⟨83,21,52,128⟩,⟨83,53,57,16⟩,⟨84,9,49,64⟩,⟨84,25,53,16⟩]

def thresholds7_504 : List Threshold := [⟨85,5,48,16⟩,⟨85,16,51,16⟩,⟨85,30,54,64⟩,⟨85,36,55,32⟩,⟨86,8,49,32⟩,⟨86,12,50,256⟩]

def thresholds7_510 : List Threshold := [⟨86,20,52,64⟩,⟨86,43,56,4⟩,⟨87,4,48,64⟩,⟨88,7,49,16⟩,⟨88,11,50,128⟩,⟨88,15,51,64⟩]

def thresholds7_516 : List Threshold := [⟨88,24,53,32⟩,⟨89,3,48,128⟩,⟨89,19,52,64⟩,⟨89,29,54,16⟩,⟨90,6,49,16⟩,⟨90,10,50,32⟩]

def thresholds7_522 : List Threshold := [⟨90,35,55,32⟩,⟨90,52,57,16⟩,⟨91,14,51,256⟩,⟨92,5,49,32⟩,⟨92,9,50,16⟩,⟨92,18,52,64⟩]

def thresholds7_528 : List Threshold := [⟨92,23,53,128⟩,⟨92,42,56,4⟩,⟨93,13,51,64⟩,⟨93,28,54,16⟩,⟨94,4,49,64⟩,⟨94,8,50,2⟩]

def thresholds7_534 : List Threshold := [⟨95,12,51,16⟩,⟨95,17,52,128⟩,⟨95,22,53,64⟩,⟨95,34,55,32⟩,⟨96,3,49,128⟩,⟨96,51,57,8⟩]

def thresholds7_540 : List Threshold := [⟨97,7,50,256⟩,⟨97,16,52,32⟩,⟨97,27,54,32⟩,⟨98,6,50,8⟩,⟨98,11,51,256⟩,⟨98,21,53,64⟩]

def thresholds7_546 : List Threshold := [⟨98,41,56,16⟩,⟨99,33,55,16⟩,⟨100,5,50,32⟩,⟨100,10,51,128⟩,⟨100,15,52,128⟩,⟨101,20,53,64⟩]

def thresholds7_552 : List Threshold := [⟨101,26,54,64⟩,⟨102,4,50,64⟩,⟨102,9,51,128⟩,⟨102,14,52,32⟩,⟨102,50,57,4⟩,⟨103,32,55,4⟩]

def thresholds7_558 : List Threshold := [⟨103,40,56,8⟩,⟨104,3,50,128⟩,⟨104,8,51,128⟩,⟨104,13,52,1⟩,⟨104,19,53,128⟩,⟨104,25,54,32⟩]

def thresholds7_564 : List Threshold := [⟨106,7,51,128⟩,⟨106,18,53,16⟩,⟨107,12,52,128⟩,⟨107,24,54,32⟩,⟨107,31,55,8⟩,⟨108,6,51,128⟩]

def thresholds7_570 : List Threshold := [⟨108,39,56,16⟩,⟨108,49,57,4⟩,⟨109,11,52,128⟩,⟨109,17,53,64⟩,⟨110,5,51,256⟩,⟨110,23,54,32⟩]

def thresholds7_576 : List Threshold := [⟨111,4,51,8⟩,⟨111,10,52,64⟩,⟨111,16,53,32⟩,⟨111,30,55,32⟩,⟨113,3,51,64⟩,⟨113,9,52,64⟩]

def thresholds7_582 : List Threshold := [⟨113,22,54,32⟩,⟨113,38,56,32⟩,⟨114,15,53,128⟩,⟨114,48,57,16⟩,⟨115,8,52,64⟩,⟨115,29,55,64⟩]

def thresholds7_588 : List Threshold := [⟨116,14,53,64⟩,⟨116,21,54,64⟩,⟨117,7,52,128⟩,⟨117,37,56,16⟩,⟨118,13,53,64⟩,⟨118,20,54,8⟩]

def thresholds7_594 : List Threshold := [⟨118,28,55,32⟩,⟨119,6,52,128⟩,⟨119,47,57,8⟩,⟨120,12,53,32⟩,⟨121,5,52,128⟩,⟨121,19,54,64⟩]

def thresholds7_600 : List Threshold := [⟨121,27,55,32⟩,⟨121,36,56,16⟩,⟨122,4,52,16⟩,⟨122,11,53,32⟩,⟨123,18,54,16⟩,⟨124,3,52,64⟩]

def thresholds7_606 : List Threshold := [⟨124,10,53,32⟩,⟨124,26,55,32⟩,⟨124,46,57,8⟩,⟨125,35,56,32⟩,⟨126,9,53,32⟩,⟨126,17,54,64⟩]

def thresholds7_612 : List Threshold := [⟨127,25,55,64⟩,⟨128,8,53,32⟩,⟨128,16,54,64⟩,⟨128,34,56,8⟩,⟨129,24,55,1⟩,⟨129,45,57,16⟩]

def thresholds7_618 : List Threshold := [⟨130,7,53,64⟩,⟨130,15,54,32⟩,⟨132,6,53,64⟩,⟨132,14,54,16⟩,⟨132,23,55,16⟩,⟨132,33,56,32⟩]

def thresholds7_624 : List Threshold := [⟨133,44,57,8⟩,⟨134,5,53,128⟩,⟨134,13,54,8⟩,⟨135,4,53,8⟩,⟨135,22,55,64⟩,⟨135,32,56,32⟩]

def thresholds7_630 : List Threshold := [⟨136,12,54,2⟩]

def band7 : List Threshold :=
  thresholds7_0 ++
  thresholds7_6 ++
  thresholds7_12 ++
  thresholds7_18 ++
  thresholds7_24 ++
  thresholds7_30 ++
  thresholds7_36 ++
  thresholds7_42 ++
  thresholds7_48 ++
  thresholds7_54 ++
  thresholds7_60 ++
  thresholds7_66 ++
  thresholds7_72 ++
  thresholds7_78 ++
  thresholds7_84 ++
  thresholds7_90 ++
  thresholds7_96 ++
  thresholds7_102 ++
  thresholds7_108 ++
  thresholds7_114 ++
  thresholds7_120 ++
  thresholds7_126 ++
  thresholds7_132 ++
  thresholds7_138 ++
  thresholds7_144 ++
  thresholds7_150 ++
  thresholds7_156 ++
  thresholds7_162 ++
  thresholds7_168 ++
  thresholds7_174 ++
  thresholds7_180 ++
  thresholds7_186 ++
  thresholds7_192 ++
  thresholds7_198 ++
  thresholds7_204 ++
  thresholds7_210 ++
  thresholds7_216 ++
  thresholds7_222 ++
  thresholds7_228 ++
  thresholds7_234 ++
  thresholds7_240 ++
  thresholds7_246 ++
  thresholds7_252 ++
  thresholds7_258 ++
  thresholds7_264 ++
  thresholds7_270 ++
  thresholds7_276 ++
  thresholds7_282 ++
  thresholds7_288 ++
  thresholds7_294 ++
  thresholds7_300 ++
  thresholds7_306 ++
  thresholds7_312 ++
  thresholds7_318 ++
  thresholds7_324 ++
  thresholds7_330 ++
  thresholds7_336 ++
  thresholds7_342 ++
  thresholds7_348 ++
  thresholds7_354 ++
  thresholds7_360 ++
  thresholds7_366 ++
  thresholds7_372 ++
  thresholds7_378 ++
  thresholds7_384 ++
  thresholds7_390 ++
  thresholds7_396 ++
  thresholds7_402 ++
  thresholds7_408 ++
  thresholds7_414 ++
  thresholds7_420 ++
  thresholds7_426 ++
  thresholds7_432 ++
  thresholds7_438 ++
  thresholds7_444 ++
  thresholds7_450 ++
  thresholds7_456 ++
  thresholds7_462 ++
  thresholds7_468 ++
  thresholds7_474 ++
  thresholds7_480 ++
  thresholds7_486 ++
  thresholds7_492 ++
  thresholds7_498 ++
  thresholds7_504 ++
  thresholds7_510 ++
  thresholds7_516 ++
  thresholds7_522 ++
  thresholds7_528 ++
  thresholds7_534 ++
  thresholds7_540 ++
  thresholds7_546 ++
  thresholds7_552 ++
  thresholds7_558 ++
  thresholds7_564 ++
  thresholds7_570 ++
  thresholds7_576 ++
  thresholds7_582 ++
  thresholds7_588 ++
  thresholds7_594 ++
  thresholds7_600 ++
  thresholds7_606 ++
  thresholds7_612 ++
  thresholds7_618 ++
  thresholds7_624 ++
  thresholds7_630

end Height2307Orders
end Pack_Z6970H2307OrderData07

section Pack_Z6970H2307OrderData08

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

namespace Height2307Orders

def thresholds8_0 : List Threshold := [⟨1,5,2,512⟩,⟨1,6,11,32⟩,⟨1,7,17,512⟩,⟨1,8,22,512⟩,⟨1,9,26,512⟩,⟨1,10,29,512⟩]

def thresholds8_6 : List Threshold := [⟨1,11,32,512⟩,⟨1,12,34,512⟩,⟨1,13,36,512⟩,⟨1,14,38,512⟩,⟨1,15,40,256⟩,⟨1,16,41,512⟩]

def thresholds8_12 : List Threshold := [⟨1,17,42,512⟩,⟨1,18,43,512⟩,⟨1,19,44,512⟩,⟨1,20,45,512⟩,⟨1,21,46,512⟩,⟨1,22,47,512⟩]

def thresholds8_18 : List Threshold := [⟨1,24,48,512⟩,⟨1,25,49,256⟩,⟨1,27,50,512⟩,⟨1,29,51,64⟩,⟨1,32,52,512⟩,⟨1,35,53,512⟩]

def thresholds8_24 : List Threshold := [⟨1,39,54,512⟩,⟨1,43,55,256⟩,⟨1,49,56,512⟩,⟨1,56,57,128⟩,⟨2,5,3,512⟩,⟨2,7,18,64⟩]

def thresholds8_30 : List Threshold := [⟨2,12,35,16⟩,⟨3,5,5,256⟩,⟨3,6,12,512⟩,⟨3,8,23,512⟩,⟨3,9,27,512⟩,⟨3,10,30,512⟩]

def thresholds8_36 : List Threshold := [⟨3,13,37,512⟩,⟨3,23,48,32⟩,⟨3,38,54,16⟩,⟨4,5,6,512⟩,⟨4,6,13,512⟩,⟨4,7,19,512⟩]

def thresholds8_42 : List Threshold := [⟨4,11,33,512⟩,⟨4,14,39,256⟩,⟨4,17,43,128⟩,⟨4,18,44,256⟩,⟨4,19,45,128⟩,⟨4,48,56,16⟩]

def thresholds8_48 : List Threshold := [⟨5,5,7,512⟩,⟨5,6,14,512⟩,⟨5,7,20,32⟩,⟨5,8,24,512⟩,⟨5,9,28,32⟩,⟨5,10,31,64⟩]

def thresholds8_54 : List Threshold := [⟨5,16,42,32⟩,⟨5,20,46,16⟩,⟨6,5,8,512⟩,⟨6,6,15,512⟩,⟨6,31,52,32⟩,⟨6,34,53,8⟩]

def thresholds8_60 : List Threshold := [⟨6,55,57,16⟩,⟨7,5,9,512⟩,⟨7,6,16,512⟩,⟨7,7,21,512⟩,⟨7,8,25,512⟩,⟨7,11,34,512⟩]

def thresholds8_66 : List Threshold := [⟨7,12,36,512⟩,⟨7,13,38,64⟩,⟨7,15,41,64⟩,⟨7,42,55,4⟩,⟨8,4,3,64⟩,⟨8,5,10,512⟩]

def thresholds8_72 : List Threshold := [⟨8,6,17,128⟩,⟨8,9,29,512⟩,⟨8,10,32,64⟩,⟨8,21,47,64⟩,⟨8,26,50,16⟩,⟨9,4,4,512⟩]

def thresholds8_78 : List Threshold := [⟨9,5,12,64⟩,⟨9,7,22,512⟩,⟨9,8,26,512⟩,⟨9,24,49,32⟩,⟨10,4,6,512⟩,⟨10,5,13,512⟩]

def thresholds8_84 : List Threshold := [⟨10,6,18,512⟩,⟨10,7,23,512⟩,⟨10,9,30,256⟩,⟨10,14,40,512⟩,⟨10,28,51,32⟩,⟨11,4,7,512⟩]

def thresholds8_90 : List Threshold := [⟨11,5,14,512⟩,⟨11,6,19,512⟩,⟨11,8,27,512⟩,⟨11,10,33,128⟩,⟨11,11,35,512⟩,⟨11,12,37,512⟩]

def thresholds8_96 : List Threshold := [⟨12,4,9,512⟩,⟨12,5,15,512⟩,⟨12,6,20,512⟩,⟨12,7,24,512⟩,⟨12,13,39,256⟩,⟨12,17,44,128⟩]

def thresholds8_102 : List Threshold := [⟨12,22,48,64⟩,⟨12,37,54,16⟩,⟨13,3,3,512⟩,⟨13,4,10,512⟩,⟨13,5,16,512⟩,⟨13,6,21,512⟩]

def thresholds8_108 : List Threshold := [⟨13,7,25,256⟩,⟨13,8,28,512⟩,⟨13,9,31,512⟩,⟨13,16,43,512⟩,⟨13,18,45,256⟩,⟨13,47,56,16⟩]

def thresholds8_114 : List Threshold := [⟨14,3,5,512⟩,⟨14,4,12,512⟩,⟨14,5,17,512⟩,⟨14,10,34,128⟩,⟨14,11,36,256⟩,⟨14,15,42,512⟩]

def thresholds8_120 : List Threshold := [⟨14,19,46,128⟩,⟨15,3,7,512⟩,⟨15,4,13,512⟩,⟨15,5,18,512⟩,⟨15,6,22,512⟩,⟨15,7,26,512⟩]

def thresholds8_126 : List Threshold := [⟨15,8,29,512⟩,⟨15,9,32,256⟩,⟨15,12,38,512⟩,⟨15,14,41,128⟩,⟨15,30,52,32⟩,⟨15,33,53,8⟩]

def thresholds8_132 : List Threshold := [⟨15,54,57,4⟩,⟨16,3,9,512⟩,⟨16,4,14,512⟩,⟨16,5,19,512⟩,⟨16,6,23,512⟩,⟨16,20,47,16⟩]

def thresholds8_138 : List Threshold := [⟨17,3,11,512⟩,⟨17,4,16,512⟩,⟨17,5,20,512⟩,⟨17,6,24,512⟩,⟨17,7,27,512⟩,⟨17,8,30,512⟩]

def thresholds8_144 : List Threshold := [⟨17,10,35,64⟩,⟨17,13,40,256⟩,⟨17,25,50,64⟩,⟨17,41,55,32⟩,⟨18,3,13,256⟩,⟨18,4,17,512⟩]

def thresholds8_150 : List Threshold := [⟨18,5,21,512⟩,⟨18,6,25,64⟩,⟨18,7,28,512⟩,⟨18,9,33,512⟩,⟨18,11,37,512⟩,⟨18,23,49,128⟩]

def thresholds8_156 : List Threshold := [⟨19,3,14,512⟩,⟨19,4,18,512⟩,⟨19,5,22,512⟩,⟨19,8,31,512⟩,⟨19,12,39,256⟩,⟨19,27,51,128⟩]

def thresholds8_162 : List Threshold := [⟨20,3,16,512⟩,⟨20,4,19,512⟩,⟨20,5,23,512⟩,⟨20,6,26,512⟩,⟨20,7,29,512⟩,⟨20,9,34,64⟩]

def thresholds8_168 : List Threshold := [⟨20,10,36,16⟩,⟨20,15,43,256⟩,⟨20,16,44,256⟩,⟨20,17,45,64⟩,⟨20,21,48,64⟩,⟨21,3,17,512⟩]

def thresholds8_174 : List Threshold := [⟨21,4,21,256⟩,⟨21,5,24,512⟩,⟨21,6,27,512⟩,⟨21,8,32,512⟩,⟨21,11,38,64⟩,⟨21,14,42,512⟩]

def thresholds8_180 : List Threshold := [⟨21,36,54,32⟩,⟨22,3,18,512⟩,⟨22,4,22,512⟩,⟨22,5,25,512⟩,⟨22,7,30,512⟩,⟨22,13,41,256⟩]

def thresholds8_186 : List Threshold := [⟨22,18,46,256⟩,⟨22,46,56,16⟩,⟨23,3,20,512⟩,⟨23,4,23,512⟩,⟨23,5,26,128⟩,⟨23,6,28,512⟩]

def thresholds8_192 : List Threshold := [⟨23,7,31,128⟩,⟨23,8,33,512⟩,⟨23,9,35,512⟩,⟨23,12,40,16⟩,⟨23,29,52,16⟩,⟨24,3,21,512⟩]

def thresholds8_198 : List Threshold := [⟨24,4,24,512⟩,⟨24,6,29,512⟩,⟨24,10,37,512⟩,⟨24,19,47,128⟩,⟨24,32,53,32⟩,⟨24,53,57,4⟩]

def thresholds8_204 : List Threshold := [⟨25,3,22,512⟩,⟨25,4,25,512⟩,⟨25,5,27,512⟩,⟨25,6,30,64⟩,⟨25,7,32,512⟩,⟨25,8,34,512⟩]

def thresholds8_210 : List Threshold := [⟨25,11,39,256⟩,⟨25,22,49,32⟩,⟨25,24,50,64⟩,⟨25,40,55,16⟩,⟨26,3,23,512⟩,⟨26,4,26,256⟩]

def thresholds8_216 : List Threshold := [⟨26,5,28,512⟩,⟨26,9,36,512⟩,⟨26,14,43,16⟩,⟨26,15,44,16⟩,⟨27,3,24,512⟩,⟨27,5,29,512⟩]

def thresholds8_222 : List Threshold := [⟨27,6,31,512⟩,⟨27,7,33,512⟩,⟨27,8,35,128⟩,⟨27,10,38,512⟩,⟨27,13,42,256⟩,⟨27,16,45,128⟩]

def thresholds8_228 : List Threshold := [⟨27,20,48,8⟩,⟨27,26,51,128⟩,⟨28,3,25,512⟩,⟨28,4,27,512⟩,⟨28,9,37,256⟩,⟨28,12,41,512⟩]

def thresholds8_234 : List Threshold := [⟨28,17,46,16⟩,⟨29,3,26,512⟩,⟨29,4,28,512⟩,⟨29,5,30,512⟩,⟨29,6,32,512⟩,⟨29,7,34,512⟩]

def thresholds8_240 : List Threshold := [⟨29,11,40,512⟩,⟨29,35,54,8⟩,⟨30,3,27,512⟩,⟨30,4,29,512⟩,⟨30,5,31,512⟩,⟨30,6,33,256⟩]

def thresholds8_246 : List Threshold := [⟨30,8,36,512⟩,⟨30,10,39,512⟩,⟨31,3,28,512⟩,⟨31,4,30,512⟩,⟨31,7,35,512⟩,⟨31,9,38,512⟩]

def thresholds8_252 : List Threshold := [⟨31,18,47,256⟩,⟨31,28,52,32⟩,⟨31,45,56,32⟩,⟨32,3,29,512⟩,⟨32,5,32,512⟩,⟨32,6,34,512⟩]

def thresholds8_258 : List Threshold := [⟨32,8,37,512⟩,⟨32,12,42,128⟩,⟨32,13,43,256⟩,⟨32,14,44,128⟩,⟨32,21,49,16⟩,⟨32,23,50,64⟩]

def thresholds8_264 : List Threshold := [⟨32,31,53,64⟩,⟨33,4,31,512⟩,⟨33,5,33,512⟩,⟨33,7,36,512⟩,⟨33,10,40,256⟩,⟨33,11,41,512⟩]

def thresholds8_270 : List Threshold := [⟨33,15,45,256⟩,⟨33,39,55,2⟩,⟨33,52,57,16⟩,⟨34,3,30,512⟩,⟨34,4,32,512⟩,⟨34,6,35,512⟩]

def thresholds8_276 : List Threshold := [⟨34,9,39,512⟩,⟨34,16,46,16⟩,⟨34,19,48,64⟩,⟨34,25,51,64⟩,⟨35,3,31,512⟩,⟨35,5,34,512⟩]

def thresholds8_282 : List Threshold := [⟨35,7,37,256⟩,⟨35,8,38,512⟩,⟨36,3,32,256⟩,⟨36,4,33,512⟩,⟨36,6,36,512⟩,⟨36,11,42,2⟩]

def thresholds8_288 : List Threshold := [⟨37,4,34,512⟩,⟨37,5,35,512⟩,⟨37,8,39,512⟩,⟨37,9,40,512⟩,⟨37,10,41,512⟩,⟨37,12,43,512⟩]

def thresholds8_294 : List Threshold := [⟨37,13,44,128⟩,⟨37,17,47,256⟩,⟨37,34,54,16⟩,⟨38,3,33,512⟩,⟨38,5,36,1⟩,⟨38,6,37,512⟩]

def thresholds8_300 : List Threshold := [⟨38,7,38,512⟩,⟨38,14,45,128⟩,⟨38,27,52,16⟩,⟨39,3,34,64⟩,⟨39,4,35,512⟩,⟨39,20,49,128⟩]

def thresholds8_306 : List Threshold := [⟨39,22,50,128⟩,⟨39,30,53,32⟩,⟨39,44,56,16⟩,⟨40,6,38,256⟩,⟨40,7,39,512⟩,⟨40,8,40,512⟩]

def thresholds8_312 : List Threshold := [⟨40,9,41,512⟩,⟨40,10,42,256⟩,⟨40,15,46,512⟩,⟨40,18,48,128⟩,⟨41,3,35,512⟩,⟨41,4,36,512⟩]

def thresholds8_318 : List Threshold := [⟨41,5,37,512⟩,⟨41,11,43,512⟩,⟨41,12,44,128⟩,⟨41,24,51,128⟩,⟨41,38,55,8⟩,⟨41,51,57,4⟩]

def thresholds8_324 : List Threshold := [⟨42,13,45,32⟩,⟨42,16,47,256⟩,⟨43,3,36,512⟩,⟨43,4,37,512⟩,⟨43,5,38,512⟩,⟨43,6,39,512⟩]

def thresholds8_330 : List Threshold := [⟨43,7,40,512⟩,⟨43,8,41,512⟩,⟨43,9,42,128⟩,⟨44,10,43,512⟩,⟨44,14,46,256⟩,⟨44,19,49,32⟩]

def thresholds8_336 : List Threshold := [⟨44,33,54,2⟩,⟨45,3,37,512⟩,⟨45,4,38,512⟩,⟨45,5,39,512⟩,⟨45,6,40,256⟩,⟨45,11,44,512⟩]

def thresholds8_342 : List Threshold := [⟨45,17,48,128⟩,⟨45,21,50,128⟩,⟨45,26,52,64⟩,⟨46,7,41,512⟩,⟨46,8,42,256⟩,⟨46,12,45,256⟩]

def thresholds8_348 : List Threshold := [⟨46,15,47,32⟩,⟨46,29,53,32⟩,⟨47,3,38,512⟩,⟨47,4,39,256⟩,⟨47,9,43,512⟩,⟨47,23,51,128⟩]

def thresholds8_354 : List Threshold := [⟨47,43,56,32⟩,⟨48,5,40,512⟩,⟨48,6,41,512⟩,⟨48,10,44,512⟩,⟨48,13,46,512⟩,⟨49,3,39,256⟩]

def thresholds8_360 : List Threshold := [⟨49,7,42,512⟩,⟨49,11,45,64⟩,⟨49,16,48,8⟩,⟨49,18,49,32⟩,⟨49,37,55,32⟩,⟨49,50,57,4⟩]

def thresholds8_366 : List Threshold := [⟨50,4,40,512⟩,⟨50,5,41,128⟩,⟨50,8,43,512⟩,⟨50,14,47,64⟩,⟨50,20,50,64⟩,⟨51,6,42,512⟩]

def thresholds8_372 : List Threshold := [⟨51,9,44,512⟩,⟨51,12,46,128⟩,⟨51,25,52,32⟩,⟨51,32,54,8⟩,⟨52,3,40,512⟩,⟨52,4,41,64⟩]

def thresholds8_378 : List Threshold := [⟨52,7,43,512⟩,⟨52,10,45,128⟩,⟨52,22,51,32⟩,⟨52,28,53,4⟩,⟨53,5,42,128⟩,⟨53,8,44,128⟩]

def thresholds8_384 : List Threshold := [⟨53,15,48,32⟩,⟨54,3,41,64⟩,⟨54,6,43,64⟩,⟨54,11,46,128⟩,⟨54,13,47,512⟩,⟨54,17,49,256⟩]

def thresholds8_390 : List Threshold := [⟨54,42,56,16⟩,⟨55,4,42,128⟩,⟨55,9,45,512⟩,⟨55,19,50,256⟩,⟨56,7,44,512⟩,⟨56,36,55,32⟩]

def thresholds8_396 : List Threshold := [⟨57,3,42,128⟩,⟨57,5,43,512⟩,⟨57,8,45,32⟩,⟨57,10,46,256⟩,⟨57,12,47,512⟩,⟨57,14,48,256⟩]

def thresholds8_402 : List Threshold := [⟨57,16,49,16⟩,⟨57,21,51,32⟩,⟨57,24,52,128⟩,⟨57,49,57,16⟩,⟨58,6,44,512⟩,⟨58,27,53,16⟩]

def thresholds8_408 : List Threshold := [⟨58,31,54,64⟩,⟨59,4,43,512⟩,⟨59,18,50,128⟩,⟨60,3,43,8⟩,⟨60,5,44,512⟩,⟨60,7,45,512⟩]

def thresholds8_414 : List Threshold := [⟨60,9,46,512⟩,⟨60,11,47,512⟩,⟨60,13,48,256⟩,⟨61,15,49,256⟩,⟨61,41,56,16⟩,⟨62,4,44,512⟩]

def thresholds8_420 : List Threshold := [⟨62,6,45,512⟩,⟨62,8,46,512⟩,⟨62,10,47,128⟩,⟨62,20,51,256⟩,⟨62,23,52,128⟩,⟨62,35,55,16⟩]

def thresholds8_426 : List Threshold := [⟨63,12,48,512⟩,⟨63,17,50,256⟩,⟨64,3,44,512⟩,⟨64,5,45,512⟩,⟨64,7,46,256⟩,⟨64,14,49,256⟩]

def thresholds8_432 : List Threshold := [⟨64,26,53,64⟩,⟨64,30,54,64⟩,⟨64,48,57,4⟩,⟨65,9,47,512⟩,⟨65,11,48,16⟩,⟨65,19,51,8⟩]

def thresholds8_438 : List Threshold := [⟨66,4,45,512⟩,⟨66,6,46,128⟩,⟨66,16,50,128⟩,⟨66,22,52,64⟩,⟨67,8,47,256⟩,⟨67,13,49,256⟩]

def thresholds8_444 : List Threshold := [⟨68,3,45,512⟩,⟨68,5,46,64⟩,⟨68,10,48,256⟩,⟨68,25,53,2⟩,⟨68,34,55,8⟩,⟨68,40,56,32⟩]

def thresholds8_450 : List Threshold := [⟨69,7,47,256⟩,⟨69,12,49,8⟩,⟨69,15,50,128⟩,⟨69,18,51,128⟩,⟨69,29,54,32⟩,⟨70,4,46,128⟩]

def thresholds8_456 : List Threshold := [⟨70,9,48,64⟩,⟨70,21,52,64⟩,⟨71,6,47,128⟩,⟨71,47,57,4⟩,⟨71,57,58,4⟩,⟨72,3,46,256⟩]

def thresholds8_462 : List Threshold := [⟨72,8,48,8⟩,⟨72,11,49,256⟩,⟨72,14,50,256⟩,⟨72,17,51,64⟩,⟨73,5,47,128⟩,⟨73,24,53,64⟩]

def thresholds8_468 : List Threshold := [⟨74,10,49,32⟩,⟨74,13,50,8⟩,⟨74,20,52,128⟩,⟨74,28,54,32⟩,⟨74,33,55,32⟩,⟨74,39,56,16⟩]

def thresholds8_474 : List Threshold := [⟨75,4,47,256⟩,⟨75,7,48,512⟩,⟨75,16,51,64⟩,⟨77,3,47,512⟩,⟨77,6,48,512⟩,⟨77,9,49,512⟩]

def thresholds8_480 : List Threshold := [⟨77,12,50,128⟩,⟨77,19,52,64⟩,⟨77,23,53,64⟩,⟨78,15,51,128⟩,⟨78,46,57,16⟩,⟨78,56,58,1⟩]

def thresholds8_486 : List Threshold := [⟨79,5,48,512⟩,⟨79,8,49,256⟩,⟨79,11,50,32⟩,⟨79,27,54,64⟩,⟨79,32,55,16⟩,⟨80,4,48,16⟩]

def thresholds8_492 : List Threshold := [⟨80,18,52,64⟩,⟨80,22,53,8⟩,⟨80,38,56,16⟩,⟨81,7,49,256⟩,⟨81,14,51,256⟩,⟨82,3,48,64⟩]

def thresholds8_498 : List Threshold := [⟨82,10,50,256⟩,⟨83,6,49,256⟩,⟨83,13,51,64⟩,⟨83,17,52,64⟩,⟨83,26,54,64⟩,⟨84,9,50,256⟩]

def thresholds8_504 : List Threshold := [⟨84,21,53,128⟩,⟨84,31,55,32⟩,⟨84,45,57,4⟩,⟨85,5,49,512⟩,⟨85,55,58,2⟩,⟨86,8,50,256⟩]

def thresholds8_510 : List Threshold := [⟨86,12,51,256⟩,⟨86,16,52,128⟩,⟨86,25,54,2⟩,⟨86,37,56,32⟩,⟨87,4,49,512⟩,⟨87,20,53,64⟩]

def thresholds8_516 : List Threshold := [⟨88,3,49,32⟩,⟨88,7,50,256⟩,⟨88,11,51,256⟩,⟨88,15,52,32⟩,⟨88,30,55,4⟩,⟨90,6,50,256⟩]

def thresholds8_522 : List Threshold := [⟨90,10,51,128⟩,⟨90,19,53,64⟩,⟨90,24,54,64⟩,⟨90,44,57,8⟩,⟨91,14,52,128⟩,⟨91,36,56,32⟩]

def thresholds8_528 : List Threshold := [⟨92,5,50,256⟩,⟨92,9,51,64⟩,⟨92,54,58,8⟩,⟨93,13,52,64⟩,⟨93,18,53,128⟩,⟨93,23,54,16⟩]

def thresholds8_534 : List Threshold := [⟨93,29,55,64⟩,⟨94,4,50,512⟩,⟨94,8,51,64⟩,⟨95,3,50,32⟩,⟨95,12,52,16⟩,⟨95,17,53,32⟩]

def thresholds8_540 : List Threshold := [⟨95,35,56,4⟩,⟨96,7,51,128⟩,⟨96,22,54,8⟩,⟨96,28,55,16⟩,⟨96,43,57,16⟩,⟨98,6,51,128⟩]

def thresholds8_546 : List Threshold := [⟨98,11,52,256⟩,⟨98,16,53,128⟩,⟨98,53,58,4⟩,⟨99,21,54,16⟩,⟨100,5,51,256⟩,⟨100,10,52,256⟩]

def thresholds8_552 : List Threshold := [⟨100,15,53,32⟩,⟨100,27,55,64⟩,⟨100,34,56,32⟩,⟨101,42,57,8⟩,⟨102,4,51,256⟩,⟨102,9,52,256⟩]

def thresholds8_558 : List Threshold := [⟨102,20,54,32⟩,⟨103,3,51,32⟩,⟨103,14,53,256⟩,⟨103,26,55,32⟩,⟨104,8,52,256⟩,⟨104,33,56,32⟩]

def thresholds8_564 : List Threshold := [⟨104,52,58,2⟩,⟨105,13,53,128⟩,⟨105,19,54,128⟩,⟨106,7,52,256⟩,⟨106,25,55,16⟩,⟨106,41,57,8⟩]

def thresholds8_570 : List Threshold := [⟨107,6,52,8⟩,⟨107,12,53,64⟩,⟨107,18,54,32⟩,⟨108,32,56,32⟩,⟨109,5,52,32⟩,⟨109,11,53,64⟩]

def thresholds8_576 : List Threshold := [⟨109,24,55,16⟩,⟨110,17,54,128⟩,⟨110,51,58,8⟩,⟨111,4,52,128⟩,⟨111,10,53,64⟩,⟨111,31,56,8⟩]

def thresholds8_582 : List Threshold := [⟨111,40,57,16⟩,⟨112,16,54,64⟩,⟨112,23,55,32⟩,⟨113,3,52,256⟩,⟨113,9,53,64⟩,⟨114,15,54,16⟩]

def thresholds8_588 : List Threshold := [⟨115,8,53,64⟩,⟨115,22,55,64⟩,⟨115,30,56,32⟩,⟨115,39,57,8⟩,⟨116,50,58,16⟩,⟨117,7,53,128⟩]

def thresholds8_594 : List Threshold := [⟨117,14,54,128⟩,⟨117,21,55,4⟩,⟨118,29,56,32⟩,⟨119,6,53,128⟩,⟨119,13,54,128⟩,⟨119,38,57,8⟩]

def thresholds8_600 : List Threshold := [⟨120,5,53,16⟩,⟨120,20,55,64⟩,⟨121,12,54,128⟩,⟨121,28,56,32⟩,⟨121,49,58,16⟩,⟨122,4,53,64⟩]

def thresholds8_606 : List Threshold := [⟨122,19,55,8⟩,⟨123,11,54,128⟩,⟨123,37,57,16⟩,⟨124,3,53,128⟩,⟨124,27,56,32⟩,⟨125,10,54,128⟩]

def thresholds8_612 : List Threshold := [⟨125,18,55,64⟩,⟨126,48,58,16⟩,⟨127,9,54,128⟩,⟨127,17,55,32⟩,⟨127,26,56,32⟩,⟨127,36,57,32⟩]

def thresholds8_618 : List Threshold := [⟨128,8,54,8⟩,⟨129,16,55,32⟩,⟨130,7,54,32⟩,⟨130,25,56,64⟩,⟨130,35,57,8⟩,⟨130,47,58,4⟩]

def thresholds8_624 : List Threshold := [⟨131,15,55,16⟩,⟨132,6,54,64⟩,⟨132,24,56,16⟩,⟨133,14,55,8⟩,⟨134,5,54,128⟩,⟨134,34,57,32⟩]

def thresholds8_630 : List Threshold := [⟨135,4,54,1⟩,⟨135,13,55,4⟩,⟨135,23,56,64⟩,⟨135,46,58,16⟩]

def band8 : List Threshold :=
  thresholds8_0 ++
  thresholds8_6 ++
  thresholds8_12 ++
  thresholds8_18 ++
  thresholds8_24 ++
  thresholds8_30 ++
  thresholds8_36 ++
  thresholds8_42 ++
  thresholds8_48 ++
  thresholds8_54 ++
  thresholds8_60 ++
  thresholds8_66 ++
  thresholds8_72 ++
  thresholds8_78 ++
  thresholds8_84 ++
  thresholds8_90 ++
  thresholds8_96 ++
  thresholds8_102 ++
  thresholds8_108 ++
  thresholds8_114 ++
  thresholds8_120 ++
  thresholds8_126 ++
  thresholds8_132 ++
  thresholds8_138 ++
  thresholds8_144 ++
  thresholds8_150 ++
  thresholds8_156 ++
  thresholds8_162 ++
  thresholds8_168 ++
  thresholds8_174 ++
  thresholds8_180 ++
  thresholds8_186 ++
  thresholds8_192 ++
  thresholds8_198 ++
  thresholds8_204 ++
  thresholds8_210 ++
  thresholds8_216 ++
  thresholds8_222 ++
  thresholds8_228 ++
  thresholds8_234 ++
  thresholds8_240 ++
  thresholds8_246 ++
  thresholds8_252 ++
  thresholds8_258 ++
  thresholds8_264 ++
  thresholds8_270 ++
  thresholds8_276 ++
  thresholds8_282 ++
  thresholds8_288 ++
  thresholds8_294 ++
  thresholds8_300 ++
  thresholds8_306 ++
  thresholds8_312 ++
  thresholds8_318 ++
  thresholds8_324 ++
  thresholds8_330 ++
  thresholds8_336 ++
  thresholds8_342 ++
  thresholds8_348 ++
  thresholds8_354 ++
  thresholds8_360 ++
  thresholds8_366 ++
  thresholds8_372 ++
  thresholds8_378 ++
  thresholds8_384 ++
  thresholds8_390 ++
  thresholds8_396 ++
  thresholds8_402 ++
  thresholds8_408 ++
  thresholds8_414 ++
  thresholds8_420 ++
  thresholds8_426 ++
  thresholds8_432 ++
  thresholds8_438 ++
  thresholds8_444 ++
  thresholds8_450 ++
  thresholds8_456 ++
  thresholds8_462 ++
  thresholds8_468 ++
  thresholds8_474 ++
  thresholds8_480 ++
  thresholds8_486 ++
  thresholds8_492 ++
  thresholds8_498 ++
  thresholds8_504 ++
  thresholds8_510 ++
  thresholds8_516 ++
  thresholds8_522 ++
  thresholds8_528 ++
  thresholds8_534 ++
  thresholds8_540 ++
  thresholds8_546 ++
  thresholds8_552 ++
  thresholds8_558 ++
  thresholds8_564 ++
  thresholds8_570 ++
  thresholds8_576 ++
  thresholds8_582 ++
  thresholds8_588 ++
  thresholds8_594 ++
  thresholds8_600 ++
  thresholds8_606 ++
  thresholds8_612 ++
  thresholds8_618 ++
  thresholds8_624 ++
  thresholds8_630

end Height2307Orders
end Pack_Z6970H2307OrderData08

section Pack_Z6970H2307OrderData09

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

namespace Height2307Orders

def thresholds9_0 : List Threshold := [⟨1,5,3,512⟩,⟨1,6,12,512⟩,⟨1,7,18,512⟩,⟨1,8,23,512⟩,⟨1,9,27,512⟩,⟨1,10,30,512⟩]

def thresholds9_6 : List Threshold := [⟨1,11,33,512⟩,⟨1,12,35,512⟩,⟨1,13,37,512⟩,⟨1,14,39,512⟩,⟨1,15,40,512⟩,⟨1,16,42,512⟩]

def thresholds9_12 : List Threshold := [⟨1,17,43,512⟩,⟨1,18,44,512⟩,⟨1,19,45,512⟩,⟨1,20,46,512⟩,⟨1,21,47,512⟩,⟨1,22,48,64⟩]

def thresholds9_18 : List Threshold := [⟨1,24,49,512⟩,⟨1,26,50,512⟩,⟨1,28,51,512⟩,⟨1,30,52,512⟩,⟨1,32,53,8⟩,⟨1,36,54,512⟩]

def thresholds9_24 : List Threshold := [⟨1,39,55,32⟩,⟨1,44,56,256⟩,⟨1,50,57,256⟩,⟨2,5,5,512⟩,⟨2,6,13,512⟩,⟨2,7,19,512⟩]

def thresholds9_30 : List Threshold := [⟨2,15,41,512⟩,⟨2,27,51,16⟩,⟨2,57,58,4⟩,⟨3,5,6,512⟩,⟨3,6,14,8⟩,⟨3,8,24,512⟩]

def thresholds9_36 : List Threshold := [⟨3,9,28,512⟩,⟨3,10,31,512⟩,⟨3,12,36,512⟩,⟨3,13,38,512⟩,⟨3,25,50,128⟩,⟨3,35,54,64⟩]

def thresholds9_42 : List Threshold := [⟨4,5,7,512⟩,⟨4,7,20,512⟩,⟨4,11,34,512⟩,⟨5,5,8,512⟩,⟨5,6,15,512⟩,⟨5,7,21,512⟩]

def thresholds9_48 : List Threshold := [⟨5,8,25,512⟩,⟨5,9,29,128⟩,⟨5,10,32,32⟩,⟨5,14,40,512⟩,⟨5,17,44,128⟩,⟨5,18,45,256⟩]

def thresholds9_54 : List Threshold := [⟨5,19,46,32⟩,⟨5,23,49,8⟩,⟨5,29,52,64⟩,⟨6,5,10,64⟩,⟨6,6,16,512⟩,⟨6,8,26,64⟩]

def thresholds9_60 : List Threshold := [⟨6,16,43,128⟩,⟨6,49,57,32⟩,⟨7,4,3,512⟩,⟨7,5,11,512⟩,⟨7,6,17,512⟩,⟨7,7,22,512⟩]

def thresholds9_66 : List Threshold := [⟨7,11,35,512⟩,⟨7,12,37,512⟩,⟨7,20,47,128⟩,⟨7,43,56,32⟩,⟨8,4,4,512⟩,⟨8,5,12,512⟩]

def thresholds9_72 : List Threshold := [⟨8,6,18,512⟩,⟨8,7,23,512⟩,⟨8,8,27,128⟩,⟨8,9,30,512⟩,⟨8,10,33,128⟩,⟨8,13,39,512⟩]

def thresholds9_78 : List Threshold := [⟨8,15,42,512⟩,⟨9,4,6,512⟩,⟨9,5,13,512⟩,⟨9,6,19,512⟩,⟨10,4,7,512⟩,⟨10,5,14,512⟩]

def thresholds9_84 : List Threshold := [⟨10,6,20,64⟩,⟨10,7,24,512⟩,⟨10,8,28,256⟩,⟨10,9,31,512⟩,⟨10,14,41,256⟩,⟨10,21,48,128⟩]

def thresholds9_90 : List Threshold := [⟨10,31,53,16⟩,⟨10,38,55,32⟩,⟨11,4,9,512⟩,⟨11,5,15,512⟩,⟨11,7,25,256⟩,⟨11,10,34,256⟩]

def thresholds9_96 : List Threshold := [⟨11,11,36,512⟩,⟨11,12,38,512⟩,⟨11,24,50,4⟩,⟨11,26,51,32⟩,⟨12,3,4,512⟩,⟨12,4,11,256⟩]

def thresholds9_102 : List Threshold := [⟨12,5,16,512⟩,⟨12,6,21,512⟩,⟨12,8,29,256⟩,⟨12,13,40,64⟩,⟨12,34,54,64⟩,⟨12,56,58,16⟩]

def thresholds9_108 : List Threshold := [⟨13,3,6,512⟩,⟨13,4,12,512⟩,⟨13,5,17,512⟩,⟨13,6,22,512⟩,⟨13,7,26,512⟩,⟨13,9,32,512⟩]

def thresholds9_114 : List Threshold := [⟨13,16,44,128⟩,⟨13,17,45,256⟩,⟨13,28,52,16⟩,⟨14,3,8,512⟩,⟨14,4,14,64⟩,⟨14,5,19,128⟩]

def thresholds9_120 : List Threshold := [⟨14,6,23,512⟩,⟨14,8,30,256⟩,⟨14,10,35,256⟩,⟨14,11,37,512⟩,⟨14,15,43,256⟩,⟨14,18,46,512⟩]

def thresholds9_126 : List Threshold := [⟨14,22,49,128⟩,⟨15,3,10,128⟩,⟨15,4,15,512⟩,⟨15,5,20,256⟩,⟨15,6,24,512⟩,⟨15,7,27,512⟩]

def thresholds9_132 : List Threshold := [⟨15,9,33,512⟩,⟨15,12,39,512⟩,⟨15,14,42,32⟩,⟨15,19,47,128⟩,⟨15,48,57,32⟩,⟨16,3,11,512⟩]

def thresholds9_138 : List Threshold := [⟨16,4,16,512⟩,⟨16,5,21,512⟩,⟨16,7,28,512⟩,⟨16,8,31,256⟩,⟨16,42,56,32⟩,⟨17,3,13,512⟩]

def thresholds9_144 : List Threshold := [⟨17,4,18,512⟩,⟨17,5,22,512⟩,⟨17,6,25,512⟩,⟨17,10,36,256⟩,⟨17,13,41,256⟩,⟨18,3,15,512⟩]

def thresholds9_150 : List Threshold := [⟨18,4,19,512⟩,⟨18,5,23,512⟩,⟨18,6,26,512⟩,⟨18,7,29,512⟩,⟨18,8,32,256⟩,⟨18,9,34,512⟩]

def thresholds9_156 : List Threshold := [⟨18,11,38,512⟩,⟨18,20,48,256⟩,⟨18,37,55,2⟩,⟨19,3,16,512⟩,⟨19,4,20,512⟩,⟨19,5,24,256⟩]

def thresholds9_162 : List Threshold := [⟨19,6,27,512⟩,⟨19,7,30,128⟩,⟨19,12,40,256⟩,⟨19,23,50,2⟩,⟨19,25,51,32⟩,⟨19,30,53,64⟩]

def thresholds9_168 : List Threshold := [⟨20,3,18,512⟩,⟨20,4,21,512⟩,⟨20,5,25,64⟩,⟨20,8,33,128⟩,⟨20,9,35,512⟩,⟨20,10,37,256⟩]

def thresholds9_174 : List Threshold := [⟨20,15,44,64⟩,⟨20,16,45,64⟩,⟨20,33,54,32⟩,⟨21,3,19,512⟩,⟨21,4,22,512⟩,⟨21,6,28,512⟩]

def thresholds9_180 : List Threshold := [⟨21,7,31,512⟩,⟨21,11,39,256⟩,⟨21,14,43,256⟩,⟨21,17,46,256⟩,⟨21,27,52,4⟩,⟨21,55,58,16⟩]

def thresholds9_186 : List Threshold := [⟨22,3,20,512⟩,⟨22,4,23,512⟩,⟨22,5,26,512⟩,⟨22,6,29,512⟩,⟨22,8,34,16⟩,⟨22,13,42,256⟩]

def thresholds9_192 : List Threshold := [⟨22,18,47,32⟩,⟨22,21,49,256⟩,⟨23,3,22,64⟩,⟨23,4,24,512⟩,⟨23,5,27,512⟩,⟨23,6,30,512⟩]

def thresholds9_198 : List Threshold := [⟨23,7,32,512⟩,⟨23,9,36,512⟩,⟨23,10,38,256⟩,⟨23,12,41,64⟩,⟨23,47,57,4⟩,⟨24,3,23,512⟩]

def thresholds9_204 : List Threshold := [⟨24,4,25,512⟩,⟨24,5,28,512⟩,⟨24,41,56,16⟩,⟨25,3,24,512⟩,⟨25,4,26,512⟩,⟨25,5,29,512⟩]

def thresholds9_210 : List Threshold := [⟨25,6,31,512⟩,⟨25,7,33,512⟩,⟨25,8,35,512⟩,⟨25,9,37,512⟩,⟨25,11,40,512⟩,⟨25,19,48,128⟩]

def thresholds9_216 : List Threshold := [⟨26,3,25,512⟩,⟨26,4,27,512⟩,⟨26,5,30,128⟩,⟨26,6,32,512⟩,⟨26,7,34,256⟩,⟨26,10,39,128⟩]

def thresholds9_222 : List Threshold := [⟨27,3,26,512⟩,⟨27,4,28,512⟩,⟨27,8,36,512⟩,⟨27,13,43,512⟩,⟨27,14,44,512⟩,⟨27,15,45,512⟩]

def thresholds9_228 : List Threshold := [⟨27,16,46,32⟩,⟨27,22,50,128⟩,⟨27,24,51,128⟩,⟨27,29,53,64⟩,⟨27,36,55,32⟩,⟨28,3,27,512⟩]

def thresholds9_234 : List Threshold := [⟨28,4,29,512⟩,⟨28,5,31,512⟩,⟨28,6,33,512⟩,⟨28,7,35,512⟩,⟨28,9,38,512⟩,⟨28,11,41,16⟩]

def thresholds9_240 : List Threshold := [⟨28,12,42,512⟩,⟨28,32,54,32⟩,⟨29,3,28,512⟩,⟨29,4,30,512⟩,⟨29,5,32,512⟩,⟨29,8,37,512⟩]

def thresholds9_246 : List Threshold := [⟨29,10,40,32⟩,⟨29,17,47,256⟩,⟨29,20,49,256⟩,⟨29,26,52,64⟩,⟨29,54,58,8⟩,⟨30,3,29,512⟩]

def thresholds9_252 : List Threshold := [⟨30,4,31,256⟩,⟨30,6,34,512⟩,⟨30,7,36,512⟩,⟨30,9,39,64⟩,⟨31,3,30,32⟩,⟨31,5,33,512⟩]

def thresholds9_258 : List Threshold := [⟨31,6,35,512⟩,⟨31,8,38,128⟩,⟨31,18,48,32⟩,⟨32,4,32,512⟩,⟨32,5,34,512⟩,⟨32,7,37,256⟩]

def thresholds9_264 : List Threshold := [⟨32,11,42,256⟩,⟨32,12,43,512⟩,⟨32,13,44,512⟩,⟨32,14,45,128⟩,⟨32,40,56,8⟩,⟨32,46,57,32⟩]

def thresholds9_270 : List Threshold := [⟨33,3,31,512⟩,⟨33,4,33,512⟩,⟨33,6,36,512⟩,⟨33,9,40,256⟩,⟨33,10,41,512⟩,⟨33,15,46,128⟩]

def thresholds9_276 : List Threshold := [⟨34,3,32,512⟩,⟨34,5,35,512⟩,⟨34,7,38,16⟩,⟨34,8,39,512⟩,⟨34,21,50,256⟩,⟨34,23,51,128⟩]

def thresholds9_282 : List Threshold := [⟨34,28,53,32⟩,⟨34,35,55,2⟩,⟨35,3,33,64⟩,⟨35,4,34,512⟩,⟨35,6,37,512⟩,⟨35,16,47,512⟩]

def thresholds9_288 : List Threshold := [⟨35,19,49,128⟩,⟨36,4,35,256⟩,⟨36,5,36,512⟩,⟨36,8,40,32⟩,⟨36,9,41,512⟩,⟨36,10,42,512⟩]

def thresholds9_294 : List Threshold := [⟨36,11,43,512⟩,⟨36,12,44,128⟩,⟨36,25,52,64⟩,⟨36,31,54,64⟩,⟨37,3,34,512⟩,⟨37,6,38,512⟩]

def thresholds9_300 : List Threshold := [⟨37,7,39,512⟩,⟨37,13,45,512⟩,⟨37,17,48,128⟩,⟨37,53,58,1⟩,⟨38,4,36,512⟩,⟨38,5,37,512⟩]

def thresholds9_306 : List Threshold := [⟨38,14,46,256⟩,⟨39,3,35,512⟩,⟨39,6,39,64⟩,⟨39,7,40,256⟩,⟨39,8,41,256⟩,⟨39,9,42,256⟩]

def thresholds9_312 : List Threshold := [⟨39,10,43,2⟩,⟨40,3,36,512⟩,⟨40,4,37,512⟩,⟨40,5,38,512⟩,⟨40,11,44,512⟩,⟨40,15,47,512⟩]

def thresholds9_318 : List Threshold := [⟨40,18,49,32⟩,⟨40,20,50,256⟩,⟨40,22,51,64⟩,⟨40,39,56,16⟩,⟨40,45,57,32⟩,⟨41,12,45,512⟩]

def thresholds9_324 : List Threshold := [⟨41,27,53,64⟩,⟨42,3,37,512⟩,⟨42,4,38,512⟩,⟨42,5,39,512⟩,⟨42,6,40,512⟩,⟨42,7,41,512⟩]

def thresholds9_330 : List Threshold := [⟨42,8,42,512⟩,⟨42,13,46,256⟩,⟨42,16,48,256⟩,⟨42,24,52,16⟩,⟨42,34,55,32⟩,⟨43,9,43,512⟩]

def thresholds9_336 : List Threshold := [⟨43,10,44,256⟩,⟨43,30,54,64⟩,⟨44,3,38,512⟩,⟨44,4,39,512⟩,⟨44,5,40,512⟩,⟨44,6,41,128⟩]

def thresholds9_342 : List Threshold := [⟨44,11,45,256⟩,⟨44,14,47,512⟩,⟨45,7,42,512⟩,⟨45,8,43,128⟩,⟨45,17,49,64⟩,⟨45,19,50,128⟩]

def thresholds9_348 : List Threshold := [⟨45,52,58,1⟩,⟨46,3,39,512⟩,⟨46,4,40,256⟩,⟨46,9,44,256⟩,⟨46,12,46,512⟩,⟨46,15,48,128⟩]

def thresholds9_354 : List Threshold := [⟨46,21,51,256⟩,⟨47,5,41,512⟩,⟨47,6,42,512⟩,⟨47,10,45,256⟩,⟨47,13,47,32⟩,⟨47,26,53,32⟩]

def thresholds9_360 : List Threshold := [⟨47,38,56,8⟩,⟨47,44,57,8⟩,⟨48,3,40,256⟩,⟨48,7,43,512⟩,⟨48,23,52,64⟩,⟨49,4,41,512⟩]

def thresholds9_366 : List Threshold := [⟨49,5,42,128⟩,⟨49,8,44,512⟩,⟨49,11,46,512⟩,⟨49,16,49,16⟩,⟨49,29,54,32⟩,⟨49,33,55,64⟩]

def thresholds9_372 : List Threshold := [⟨50,6,43,512⟩,⟨50,9,45,512⟩,⟨50,14,48,256⟩,⟨50,18,50,256⟩,⟨51,3,41,512⟩,⟨51,4,42,64⟩]

def thresholds9_378 : List Threshold := [⟨51,7,44,256⟩,⟨51,12,47,512⟩,⟨51,20,51,256⟩,⟨52,5,43,256⟩,⟨52,8,45,32⟩,⟨52,10,46,512⟩]

def thresholds9_384 : List Threshold := [⟨53,3,42,128⟩,⟨53,6,44,64⟩,⟨53,13,48,128⟩,⟨53,15,49,128⟩,⟨53,22,52,32⟩,⟨53,25,53,64⟩]

def thresholds9_390 : List Threshold := [⟨53,51,58,8⟩,⟨54,4,43,128⟩,⟨54,9,46,256⟩,⟨54,11,47,512⟩,⟨54,17,50,256⟩,⟨54,37,56,16⟩]

def thresholds9_396 : List Threshold := [⟨55,5,44,2⟩,⟨55,7,45,512⟩,⟨55,19,51,128⟩,⟨55,28,54,64⟩,⟨55,32,55,32⟩,⟨55,43,57,32⟩]

def thresholds9_402 : List Threshold := [⟨56,3,43,256⟩,⟨56,10,47,128⟩,⟨56,12,48,128⟩,⟨56,14,49,32⟩,⟨57,4,44,4⟩,⟨57,6,45,512⟩]

def thresholds9_408 : List Threshold := [⟨57,8,46,512⟩,⟨57,16,50,64⟩,⟨58,21,52,128⟩,⟨58,24,53,64⟩,⟨59,3,44,64⟩,⟨59,5,45,512⟩]

def thresholds9_414 : List Threshold := [⟨59,7,46,512⟩,⟨59,9,47,512⟩,⟨59,11,48,512⟩,⟨59,13,49,32⟩,⟨59,18,51,128⟩,⟨60,15,50,2⟩]

def thresholds9_420 : List Threshold := [⟨60,27,54,8⟩,⟨60,50,58,1⟩,⟨61,4,45,512⟩,⟨61,6,46,512⟩,⟨61,8,47,256⟩,⟨61,10,48,32⟩]

def thresholds9_426 : List Threshold := [⟨61,31,55,32⟩,⟨61,36,56,32⟩,⟨61,42,57,2⟩,⟨62,12,49,128⟩,⟨62,17,51,8⟩,⟨62,20,52,128⟩]

def thresholds9_432 : List Threshold := [⟨63,3,45,512⟩,⟨63,5,46,512⟩,⟨63,7,47,128⟩,⟨63,14,50,4⟩,⟨63,23,53,128⟩,⟨64,9,48,512⟩]

def thresholds9_438 : List Threshold := [⟨65,4,46,512⟩,⟨65,6,47,128⟩,⟨65,11,49,512⟩,⟨65,26,54,8⟩,⟨66,8,48,256⟩,⟨66,13,50,64⟩]

def thresholds9_444 : List Threshold := [⟨66,16,51,256⟩,⟨66,19,52,256⟩,⟨67,3,46,512⟩,⟨67,5,47,128⟩,⟨67,10,49,128⟩,⟨67,22,53,128⟩]

def thresholds9_450 : List Threshold := [⟨67,30,55,64⟩,⟨67,35,56,32⟩,⟨68,7,48,256⟩,⟨68,41,57,16⟩,⟨68,49,58,32⟩,⟨69,4,47,256⟩]

def thresholds9_456 : List Threshold := [⟨69,9,49,32⟩,⟨69,12,50,256⟩,⟨69,15,51,256⟩,⟨69,18,52,128⟩,⟨70,6,48,128⟩,⟨70,25,54,64⟩]

def thresholds9_462 : List Threshold := [⟨71,3,47,512⟩,⟨71,11,50,64⟩,⟨71,14,51,32⟩,⟨71,21,53,256⟩,⟨72,5,48,256⟩,⟨72,8,49,512⟩]

def thresholds9_468 : List Threshold := [⟨72,17,52,64⟩,⟨72,29,55,64⟩,⟨72,34,56,8⟩,⟨74,4,48,256⟩,⟨74,7,49,512⟩,⟨74,10,50,512⟩]

def thresholds9_474 : List Threshold := [⟨74,13,51,128⟩,⟨74,20,53,64⟩,⟨74,24,54,64⟩,⟨74,40,57,16⟩,⟨74,48,58,8⟩,⟨75,16,52,128⟩]

def thresholds9_480 : List Threshold := [⟨76,3,48,512⟩,⟨76,6,49,512⟩,⟨76,9,50,256⟩,⟨76,12,51,32⟩,⟨76,28,55,32⟩,⟨77,19,53,64⟩]

def thresholds9_486 : List Threshold := [⟨78,5,49,512⟩,⟨78,8,50,256⟩,⟨78,15,52,256⟩,⟨78,23,54,128⟩,⟨78,33,56,64⟩,⟨79,4,49,64⟩]

def thresholds9_492 : List Threshold := [⟨79,11,51,256⟩,⟨80,7,50,256⟩,⟨80,14,52,64⟩,⟨80,18,53,64⟩,⟨80,27,55,16⟩,⟨80,39,57,32⟩]

def thresholds9_498 : List Threshold := [⟨81,3,49,128⟩,⟨81,10,51,256⟩,⟨81,22,54,64⟩,⟨81,47,58,32⟩,⟨82,6,50,256⟩,⟨82,32,56,8⟩]

def thresholds9_504 : List Threshold := [⟨83,9,51,128⟩,⟨83,13,52,256⟩,⟨83,17,53,128⟩,⟨84,5,50,512⟩,⟨84,21,54,32⟩,⟨84,26,55,32⟩]

def thresholds9_510 : List Threshold := [⟨85,4,50,8⟩,⟨85,8,51,128⟩,⟨85,12,52,128⟩,⟨85,38,57,8⟩,⟨86,16,53,256⟩,⟨86,57,59,16⟩]

def thresholds9_516 : List Threshold := [⟨87,3,50,64⟩,⟨87,7,51,128⟩,⟨87,11,52,64⟩,⟨87,20,54,32⟩,⟨87,31,56,64⟩,⟨87,46,58,32⟩]

def thresholds9_522 : List Threshold := [⟨88,15,53,64⟩,⟨88,25,55,64⟩,⟨89,6,51,256⟩,⟨89,10,52,32⟩,⟨90,14,53,16⟩,⟨90,19,54,64⟩]

def thresholds9_528 : List Threshold := [⟨90,37,57,8⟩,⟨91,5,51,256⟩,⟨91,9,52,32⟩,⟨91,24,55,64⟩,⟨91,30,56,32⟩,⟨92,4,51,4⟩]

def thresholds9_534 : List Threshold := [⟨92,45,58,2⟩,⟨92,56,59,4⟩,⟨93,8,52,32⟩,⟨93,13,53,256⟩,⟨93,18,54,128⟩,⟨94,3,51,64⟩]

def thresholds9_540 : List Threshold := [⟨94,23,55,32⟩,⟨95,7,52,64⟩,⟨95,12,53,128⟩,⟨95,17,54,32⟩,⟨95,29,56,64⟩,⟨95,36,57,32⟩]

def thresholds9_546 : List Threshold := [⟨97,6,52,128⟩,⟨97,11,53,128⟩,⟨97,22,55,32⟩,⟨98,16,54,128⟩,⟨98,28,56,16⟩,⟨98,44,58,16⟩]

def thresholds9_552 : List Threshold := [⟨98,55,59,1⟩,⟨99,5,52,256⟩,⟨99,10,53,64⟩,⟨99,35,57,8⟩,⟨100,15,54,64⟩,⟨100,21,55,64⟩]

def thresholds9_558 : List Threshold := [⟨101,4,52,256⟩,⟨101,9,53,128⟩,⟨102,3,52,32⟩,⟨102,14,54,32⟩,⟨102,27,56,64⟩,⟨103,8,53,128⟩]

def thresholds9_564 : List Threshold := [⟨103,20,55,128⟩,⟨103,34,57,8⟩,⟨103,43,58,16⟩,⟨104,13,54,4⟩,⟨104,54,59,2⟩,⟨105,7,53,128⟩]

def thresholds9_570 : List Threshold := [⟨105,19,55,64⟩,⟨105,26,56,64⟩,⟨107,6,53,256⟩,⟨107,12,54,256⟩,⟨107,33,57,16⟩,⟨108,5,53,32⟩]

def thresholds9_576 : List Threshold := [⟨108,18,55,128⟩,⟨108,25,56,64⟩,⟨108,42,58,32⟩,⟨109,11,54,256⟩,⟨110,4,53,64⟩,⟨110,17,55,64⟩]

def thresholds9_582 : List Threshold := [⟨110,24,56,4⟩,⟨110,53,59,8⟩,⟨111,10,54,256⟩,⟨111,32,57,64⟩,⟨112,3,53,256⟩,⟨112,9,54,8⟩]

def thresholds9_588 : List Threshold := [⟨112,16,55,32⟩,⟨112,41,58,8⟩,⟨113,23,56,32⟩,⟨114,8,54,32⟩,⟨114,15,55,16⟩,⟨114,31,57,32⟩]

def thresholds9_594 : List Threshold := [⟨116,7,54,64⟩,⟨116,14,55,8⟩,⟨116,22,56,64⟩,⟨116,40,58,4⟩,⟨116,52,59,32⟩,⟨117,30,57,16⟩]

def thresholds9_600 : List Threshold := [⟨118,6,54,128⟩,⟨118,13,55,1⟩,⟨118,21,56,16⟩,⟨120,5,54,256⟩,⟨120,12,55,1⟩,⟨120,29,57,16⟩]

def thresholds9_606 : List Threshold := [⟨120,39,58,4⟩,⟨121,4,54,32⟩,⟨121,20,56,64⟩,⟨121,51,59,16⟩,⟨122,11,55,8⟩,⟨123,3,54,64⟩]

def thresholds9_612 : List Threshold := [⟨123,19,56,64⟩,⟨123,28,57,16⟩,⟨124,10,55,16⟩,⟨124,38,58,16⟩,⟨125,18,56,16⟩,⟨126,9,55,32⟩]

def thresholds9_618 : List Threshold := [⟨126,27,57,32⟩,⟨126,50,59,32⟩,⟨127,17,56,8⟩,⟨128,8,55,64⟩,⟨128,37,58,32⟩,⟨129,26,57,64⟩]

def thresholds9_624 : List Threshold := [⟨130,7,55,128⟩,⟨130,16,56,128⟩,⟨130,49,59,8⟩,⟨131,25,57,16⟩,⟨131,36,58,16⟩,⟨132,6,55,128⟩]

def thresholds9_630 : List Threshold := [⟨132,15,56,128⟩,⟨133,5,55,32⟩,⟨134,14,56,128⟩,⟨134,24,57,64⟩,⟨134,35,58,16⟩,⟨134,48,59,1⟩]

def band9 : List Threshold :=
  thresholds9_0 ++
  thresholds9_6 ++
  thresholds9_12 ++
  thresholds9_18 ++
  thresholds9_24 ++
  thresholds9_30 ++
  thresholds9_36 ++
  thresholds9_42 ++
  thresholds9_48 ++
  thresholds9_54 ++
  thresholds9_60 ++
  thresholds9_66 ++
  thresholds9_72 ++
  thresholds9_78 ++
  thresholds9_84 ++
  thresholds9_90 ++
  thresholds9_96 ++
  thresholds9_102 ++
  thresholds9_108 ++
  thresholds9_114 ++
  thresholds9_120 ++
  thresholds9_126 ++
  thresholds9_132 ++
  thresholds9_138 ++
  thresholds9_144 ++
  thresholds9_150 ++
  thresholds9_156 ++
  thresholds9_162 ++
  thresholds9_168 ++
  thresholds9_174 ++
  thresholds9_180 ++
  thresholds9_186 ++
  thresholds9_192 ++
  thresholds9_198 ++
  thresholds9_204 ++
  thresholds9_210 ++
  thresholds9_216 ++
  thresholds9_222 ++
  thresholds9_228 ++
  thresholds9_234 ++
  thresholds9_240 ++
  thresholds9_246 ++
  thresholds9_252 ++
  thresholds9_258 ++
  thresholds9_264 ++
  thresholds9_270 ++
  thresholds9_276 ++
  thresholds9_282 ++
  thresholds9_288 ++
  thresholds9_294 ++
  thresholds9_300 ++
  thresholds9_306 ++
  thresholds9_312 ++
  thresholds9_318 ++
  thresholds9_324 ++
  thresholds9_330 ++
  thresholds9_336 ++
  thresholds9_342 ++
  thresholds9_348 ++
  thresholds9_354 ++
  thresholds9_360 ++
  thresholds9_366 ++
  thresholds9_372 ++
  thresholds9_378 ++
  thresholds9_384 ++
  thresholds9_390 ++
  thresholds9_396 ++
  thresholds9_402 ++
  thresholds9_408 ++
  thresholds9_414 ++
  thresholds9_420 ++
  thresholds9_426 ++
  thresholds9_432 ++
  thresholds9_438 ++
  thresholds9_444 ++
  thresholds9_450 ++
  thresholds9_456 ++
  thresholds9_462 ++
  thresholds9_468 ++
  thresholds9_474 ++
  thresholds9_480 ++
  thresholds9_486 ++
  thresholds9_492 ++
  thresholds9_498 ++
  thresholds9_504 ++
  thresholds9_510 ++
  thresholds9_516 ++
  thresholds9_522 ++
  thresholds9_528 ++
  thresholds9_534 ++
  thresholds9_540 ++
  thresholds9_546 ++
  thresholds9_552 ++
  thresholds9_558 ++
  thresholds9_564 ++
  thresholds9_570 ++
  thresholds9_576 ++
  thresholds9_582 ++
  thresholds9_588 ++
  thresholds9_594 ++
  thresholds9_600 ++
  thresholds9_606 ++
  thresholds9_612 ++
  thresholds9_618 ++
  thresholds9_624 ++
  thresholds9_630

end Height2307Orders
end Pack_Z6970H2307OrderData09

section Pack_Z6970H2307OrderData10

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

namespace Height2307Orders

def thresholds10_0 : List Threshold := [⟨1,5,5,512⟩,⟨1,6,13,512⟩,⟨1,7,19,512⟩,⟨1,8,24,512⟩,⟨1,9,28,256⟩,⟨1,10,31,512⟩]

def thresholds10_6 : List Threshold := [⟨1,11,33,512⟩,⟨1,12,36,128⟩,⟨1,13,38,32⟩,⟨1,14,39,512⟩,⟨1,15,41,128⟩,⟨1,16,42,512⟩]

def thresholds10_12 : List Threshold := [⟨1,17,43,512⟩,⟨1,18,44,512⟩,⟨1,19,45,512⟩,⟨1,20,46,512⟩,⟨1,21,47,256⟩,⟨1,23,48,512⟩]

def thresholds10_18 : List Threshold := [⟨1,24,49,128⟩,⟨1,26,50,256⟩,⟨1,28,51,64⟩,⟨1,31,52,512⟩,⟨1,34,53,256⟩,⟨1,37,54,16⟩]

def thresholds10_24 : List Threshold := [⟨1,42,55,128⟩,⟨1,47,56,8⟩,⟨1,55,57,128⟩,⟨2,5,6,512⟩,⟨2,6,14,512⟩,⟨2,7,20,512⟩]

def thresholds10_30 : List Threshold := [⟨2,11,34,128⟩,⟨3,5,7,512⟩,⟨3,6,15,64⟩,⟨3,8,25,512⟩,⟨4,5,8,512⟩,⟨4,7,21,512⟩]

def thresholds10_36 : List Threshold := [⟨4,9,29,256⟩,⟨4,10,32,128⟩,⟨4,14,40,128⟩,⟨4,22,48,32⟩,⟨4,54,57,4⟩,⟨5,5,9,512⟩]

def thresholds10_42 : List Threshold := [⟨5,6,16,512⟩,⟨5,8,26,16⟩,⟨5,30,52,8⟩,⟨5,33,53,8⟩,⟨6,5,10,512⟩,⟨6,6,17,64⟩]

def thresholds10_48 : List Threshold := [⟨6,7,22,512⟩,⟨6,11,35,32⟩,⟨6,12,37,64⟩,⟨6,17,44,64⟩,⟨6,18,45,64⟩,⟨6,41,55,16⟩]

def thresholds10_54 : List Threshold := [⟨7,4,2,512⟩,⟨7,5,11,512⟩,⟨7,9,30,128⟩,⟨7,13,39,16⟩,⟨7,16,43,128⟩,⟨7,19,46,32⟩]

def thresholds10_60 : List Threshold := [⟨8,4,3,512⟩,⟨8,5,12,256⟩,⟨8,6,18,512⟩,⟨8,7,23,512⟩,⟨8,8,27,512⟩,⟨8,10,33,256⟩]

def thresholds10_66 : List Threshold := [⟨8,15,42,16⟩,⟨9,4,5,512⟩,⟨9,25,50,32⟩,⟨10,4,6,512⟩,⟨10,5,13,512⟩,⟨10,6,19,512⟩]

def thresholds10_72 : List Threshold := [⟨10,7,24,512⟩,⟨10,9,31,64⟩,⟨10,20,47,32⟩,⟨10,23,49,8⟩,⟨10,27,51,2⟩,⟨11,4,7,512⟩]

def thresholds10_78 : List Threshold := [⟨11,5,14,512⟩,⟨11,6,20,512⟩,⟨11,8,28,512⟩,⟨11,11,36,128⟩,⟨11,12,38,16⟩,⟨11,14,41,128⟩]

def thresholds10_84 : List Threshold := [⟨12,4,8,512⟩,⟨12,5,15,512⟩,⟨12,7,25,512⟩,⟨12,10,34,512⟩,⟨12,36,54,16⟩,⟨12,46,56,4⟩]

def thresholds10_90 : List Threshold := [⟨13,4,9,512⟩,⟨13,5,16,512⟩,⟨13,6,21,512⟩,⟨13,8,29,128⟩,⟨13,9,32,16⟩,⟨14,3,2,512⟩]

def thresholds10_96 : List Threshold := [⟨14,4,10,512⟩,⟨14,5,17,128⟩,⟨14,6,22,128⟩,⟨14,7,26,256⟩,⟨14,13,40,128⟩,⟨14,21,48,16⟩]

def thresholds10_102 : List Threshold := [⟨15,3,4,512⟩,⟨15,4,11,512⟩,⟨15,53,57,2⟩,⟨16,3,6,256⟩,⟨16,4,13,32⟩,⟨16,5,18,512⟩]

def thresholds10_108 : List Threshold := [⟨16,6,23,512⟩,⟨16,7,27,64⟩,⟨16,8,30,512⟩,⟨16,10,35,512⟩,⟨16,11,37,512⟩,⟨16,15,43,8⟩]

def thresholds10_114 : List Threshold := [⟨16,16,44,128⟩,⟨16,17,45,64⟩,⟨16,29,52,16⟩,⟨16,32,53,16⟩,⟨17,3,7,512⟩,⟨17,4,14,128⟩]

def thresholds10_120 : List Threshold := [⟨17,5,19,512⟩,⟨17,9,33,512⟩,⟨17,12,39,128⟩,⟨17,18,46,32⟩,⟨17,40,55,16⟩,⟨18,3,9,8⟩]

def thresholds10_126 : List Threshold := [⟨18,4,15,256⟩,⟨18,5,20,512⟩,⟨18,6,24,512⟩,⟨18,14,42,128⟩,⟨19,3,10,512⟩,⟨19,4,16,256⟩]

def thresholds10_132 : List Threshold := [⟨19,6,25,16⟩,⟨19,7,28,512⟩,⟨19,8,31,512⟩,⟨19,24,50,16⟩,⟨20,3,11,512⟩,⟨20,4,17,256⟩]

def thresholds10_138 : List Threshold := [⟨20,5,21,512⟩,⟨20,9,34,128⟩,⟨20,10,36,512⟩,⟨20,11,38,64⟩,⟨20,13,41,128⟩,⟨20,19,47,64⟩]

def thresholds10_144 : List Threshold := [⟨20,22,49,4⟩,⟨21,3,13,256⟩,⟨21,4,18,128⟩,⟨21,5,22,512⟩,⟨21,6,26,256⟩,⟨21,7,29,512⟩]

def thresholds10_150 : List Threshold := [⟨21,8,32,64⟩,⟨21,26,51,32⟩,⟨22,3,14,512⟩,⟨22,4,19,64⟩,⟨22,5,23,256⟩,⟨22,12,40,32⟩]

def thresholds10_156 : List Threshold := [⟨22,35,54,4⟩,⟨23,3,15,512⟩,⟨23,6,27,512⟩,⟨23,7,30,512⟩,⟨23,9,35,16⟩,⟨23,45,56,8⟩]

def thresholds10_162 : List Threshold := [⟨24,3,16,512⟩,⟨24,4,20,512⟩,⟨24,5,24,512⟩,⟨24,8,33,256⟩,⟨24,10,37,512⟩,⟨24,20,48,32⟩]

def thresholds10_168 : List Threshold := [⟨25,3,17,512⟩,⟨25,4,21,512⟩,⟨25,5,25,512⟩,⟨25,6,28,512⟩,⟨25,7,31,128⟩,⟨25,11,39,128⟩]

def thresholds10_174 : List Threshold := [⟨25,14,43,32⟩,⟨25,15,44,128⟩,⟨25,16,45,64⟩,⟨26,3,19,128⟩,⟨26,4,22,512⟩,⟨26,13,42,32⟩]

def thresholds10_180 : List Threshold := [⟨26,17,46,16⟩,⟨26,28,52,16⟩,⟨26,31,53,8⟩,⟨26,52,57,4⟩,⟨27,3,20,256⟩,⟨27,4,23,512⟩]

def thresholds10_186 : List Threshold := [⟨27,5,26,512⟩,⟨27,6,29,512⟩,⟨27,8,34,256⟩,⟨27,9,36,256⟩,⟨27,39,55,8⟩,⟨28,3,21,256⟩]

def thresholds10_192 : List Threshold := [⟨28,4,24,512⟩,⟨28,5,27,512⟩,⟨28,7,32,512⟩,⟨28,10,38,256⟩,⟨28,12,41,128⟩,⟨29,3,22,256⟩]

def thresholds10_198 : List Threshold := [⟨29,4,25,256⟩,⟨29,6,30,512⟩,⟨29,18,47,64⟩,⟨29,23,50,32⟩,⟨30,3,23,128⟩,⟨30,5,28,512⟩]

def thresholds10_204 : List Threshold := [⟨30,7,33,512⟩,⟨30,8,35,512⟩,⟨30,9,37,32⟩,⟨30,11,40,128⟩,⟨30,21,49,64⟩,⟨30,25,51,8⟩]

def thresholds10_210 : List Threshold := [⟨31,4,26,512⟩,⟨31,5,29,256⟩,⟨31,6,31,512⟩,⟨32,3,24,512⟩,⟨32,4,27,512⟩,⟨32,7,34,16⟩]

def thresholds10_216 : List Threshold := [⟨32,10,39,128⟩,⟨32,34,54,4⟩,⟨33,3,25,512⟩,⟨33,4,28,128⟩,⟨33,5,30,512⟩,⟨33,6,32,512⟩]

def thresholds10_222 : List Threshold := [⟨33,8,36,512⟩,⟨33,13,43,128⟩,⟨33,14,44,128⟩,⟨33,15,45,64⟩,⟨33,19,48,64⟩,⟨33,44,56,2⟩]

def thresholds10_228 : List Threshold := [⟨34,3,26,512⟩,⟨34,9,38,256⟩,⟨34,12,42,256⟩,⟨34,16,46,8⟩,⟨35,3,27,512⟩,⟨35,4,29,512⟩]

def thresholds10_234 : List Threshold := [⟨35,5,31,512⟩,⟨35,6,33,512⟩,⟨35,7,35,512⟩,⟨35,11,41,128⟩,⟨35,27,52,4⟩,⟨36,3,28,64⟩]

def thresholds10_240 : List Threshold := [⟨36,4,30,128⟩,⟨36,5,32,64⟩,⟨36,8,37,512⟩,⟨36,10,40,64⟩,⟨36,30,53,32⟩,⟨37,6,34,512⟩]

def thresholds10_246 : List Threshold := [⟨37,17,47,64⟩,⟨37,22,50,2⟩,⟨37,38,55,8⟩,⟨37,51,57,8⟩,⟨38,3,29,512⟩,⟨38,4,31,512⟩]

def thresholds10_252 : List Threshold := [⟨38,5,33,128⟩,⟨38,7,36,512⟩,⟨38,9,39,512⟩,⟨38,20,49,16⟩,⟨39,3,30,256⟩,⟨39,6,35,512⟩]

def thresholds10_258 : List Threshold := [⟨39,8,38,256⟩,⟨39,12,43,8⟩,⟨39,24,51,16⟩,⟨40,4,32,512⟩,⟨40,5,34,128⟩,⟨40,7,37,128⟩]

def thresholds10_264 : List Threshold := [⟨40,11,42,128⟩,⟨40,13,44,256⟩,⟨40,14,45,32⟩,⟨41,3,31,512⟩,⟨41,4,33,16⟩,⟨41,6,36,64⟩]

def thresholds10_270 : List Threshold := [⟨41,9,40,64⟩,⟨41,10,41,512⟩,⟨41,18,48,64⟩,⟨42,3,32,2⟩,⟨42,5,35,32⟩,⟨42,8,39,128⟩]

def thresholds10_276 : List Threshold := [⟨42,15,46,128⟩,⟨42,33,54,16⟩,⟨43,4,34,64⟩,⟨43,7,38,256⟩,⟨43,43,56,4⟩,⟨44,3,33,256⟩]

def thresholds10_282 : List Threshold := [⟨44,6,37,512⟩,⟨44,16,47,32⟩,⟨44,26,52,16⟩,⟨45,4,35,64⟩,⟨45,5,36,512⟩,⟨45,9,41,64⟩]

def thresholds10_288 : List Threshold := [⟨45,10,42,128⟩,⟨45,11,43,128⟩,⟨45,12,44,16⟩,⟨45,21,50,2⟩,⟨45,29,53,32⟩,⟨46,3,34,512⟩]

def thresholds10_294 : List Threshold := [⟨46,7,39,256⟩,⟨46,8,40,512⟩,⟨46,13,45,32⟩,⟨46,19,49,64⟩,⟨46,37,55,2⟩,⟨47,5,37,256⟩]

def thresholds10_300 : List Threshold := [⟨47,6,38,512⟩,⟨47,23,51,8⟩,⟨47,50,57,8⟩,⟨48,3,35,512⟩,⟨48,4,36,512⟩,⟨48,14,46,64⟩]

def thresholds10_306 : List Threshold := [⟨48,17,48,64⟩,⟨49,6,39,64⟩,⟨49,7,40,128⟩,⟨49,8,41,128⟩,⟨49,9,42,64⟩,⟨50,3,36,256⟩]

def thresholds10_312 : List Threshold := [⟨50,4,37,512⟩,⟨50,5,38,512⟩,⟨50,10,43,256⟩,⟨50,11,44,32⟩,⟨50,15,47,16⟩,⟨51,12,45,8⟩]

def thresholds10_318 : List Threshold := [⟨51,32,54,16⟩,⟨52,3,37,16⟩,⟨52,4,38,64⟩,⟨52,5,39,64⟩,⟨52,6,40,32⟩,⟨52,25,52,16⟩]

def thresholds10_324 : List Threshold := [⟨53,7,41,512⟩,⟨53,8,42,256⟩,⟨53,13,46,32⟩,⟨53,18,49,64⟩,⟨53,20,50,64⟩,⟨53,28,53,16⟩]

def thresholds10_330 : List Threshold := [⟨53,42,56,16⟩,⟨54,9,43,512⟩,⟨54,10,44,4⟩,⟨54,16,48,64⟩,⟨55,3,38,512⟩,⟨55,4,39,256⟩]

def thresholds10_336 : List Threshold := [⟨55,5,40,64⟩,⟨55,22,51,32⟩,⟨55,36,55,4⟩,⟨56,6,41,512⟩,⟨56,7,42,64⟩,⟨56,11,45,128⟩]

def thresholds10_342 : List Threshold := [⟨56,14,47,128⟩,⟨56,49,57,4⟩,⟨57,8,43,128⟩,⟨58,3,39,512⟩,⟨58,4,40,256⟩,⟨58,5,41,16⟩]

def thresholds10_348 : List Threshold := [⟨58,9,44,64⟩,⟨58,12,46,128⟩,⟨59,6,42,128⟩,⟨59,15,48,32⟩,⟨59,17,49,64⟩,⟨59,19,50,16⟩]

def thresholds10_354 : List Threshold := [⟨59,31,54,16⟩,⟨60,3,40,32⟩,⟨60,7,43,128⟩,⟨60,10,45,256⟩,⟨60,13,47,8⟩,⟨60,24,52,32⟩]

def thresholds10_360 : List Threshold := [⟨61,4,41,128⟩,⟨61,8,44,8⟩,⟨61,27,53,32⟩,⟨62,5,42,256⟩,⟨62,11,46,128⟩,⟨62,21,51,64⟩]

def thresholds10_366 : List Threshold := [⟨62,41,56,16⟩,⟨63,3,41,8⟩,⟨63,6,43,128⟩,⟨63,9,45,64⟩,⟨64,4,42,16⟩,⟨64,7,44,8⟩]

def thresholds10_372 : List Threshold := [⟨64,12,47,2⟩,⟨64,14,48,64⟩,⟨64,16,49,64⟩,⟨64,35,55,16⟩,⟨65,10,46,32⟩,⟨65,18,50,32⟩]

def thresholds10_378 : List Threshold := [⟨65,48,57,1⟩,⟨66,5,43,512⟩,⟨66,8,45,64⟩,⟨66,23,52,8⟩,⟨67,3,42,256⟩,⟨67,6,44,64⟩]

def thresholds10_384 : List Threshold := [⟨67,30,54,16⟩,⟨68,4,43,128⟩,⟨68,11,47,64⟩,⟨68,13,48,64⟩,⟨68,20,51,64⟩,⟨68,26,53,16⟩]

def thresholds10_390 : List Threshold := [⟨69,7,45,64⟩,⟨69,9,46,256⟩,⟨69,15,49,128⟩,⟨70,5,44,256⟩,⟨70,17,50,64⟩,⟨70,40,56,4⟩]

def thresholds10_396 : List Threshold := [⟨71,3,43,512⟩,⟨71,10,47,4⟩,⟨72,4,44,64⟩,⟨72,6,45,128⟩,⟨72,8,46,256⟩,⟨72,12,48,128⟩]

def thresholds10_402 : List Threshold := [⟨72,22,52,4⟩,⟨72,34,55,16⟩,⟨73,14,49,128⟩,⟨73,19,51,32⟩,⟨74,5,45,16⟩,⟨74,7,46,32⟩]

def thresholds10_408 : List Threshold := [⟨74,16,50,8⟩,⟨74,25,53,2⟩,⟨74,29,54,16⟩,⟨74,47,57,4⟩,⟨75,3,44,512⟩,⟨75,9,47,256⟩]

def thresholds10_414 : List Threshold := [⟨75,11,48,64⟩,⟨76,13,49,16⟩,⟨77,4,45,256⟩,⟨77,6,46,128⟩,⟨77,8,47,8⟩,⟨78,10,48,32⟩]

def thresholds10_420 : List Threshold := [⟨78,15,50,4⟩,⟨78,18,51,64⟩,⟨78,21,52,32⟩,⟨78,39,56,4⟩,⟨79,3,45,128⟩,⟨79,5,46,8⟩]

def thresholds10_426 : List Threshold := [⟨79,33,55,8⟩,⟨80,7,47,64⟩,⟨80,12,49,128⟩,⟨80,24,53,4⟩,⟨81,9,48,32⟩,⟨81,28,54,32⟩]

def thresholds10_432 : List Threshold := [⟨82,4,46,128⟩,⟨82,14,50,32⟩,⟨82,17,51,64⟩,⟨83,6,47,128⟩,⟨83,11,49,64⟩,⟨83,20,52,64⟩]

def thresholds10_438 : List Threshold := [⟨83,46,57,8⟩,⟨84,3,46,128⟩,⟨84,8,48,64⟩,⟨84,56,58,8⟩,⟨85,5,47,64⟩,⟨86,10,49,64⟩]

def thresholds10_444 : List Threshold := [⟨86,13,50,128⟩,⟨86,16,51,64⟩,⟨86,23,53,32⟩,⟨86,32,55,8⟩,⟨86,38,56,8⟩,⟨87,4,47,16⟩]

def thresholds10_450 : List Threshold := [⟨87,7,48,128⟩,⟨87,19,52,16⟩,⟨87,27,54,32⟩,⟨89,6,48,64⟩,⟨89,9,49,128⟩,⟨89,12,50,128⟩]

def thresholds10_456 : List Threshold := [⟨89,15,51,16⟩,⟨90,3,47,256⟩,⟨91,5,48,8⟩,⟨91,8,49,16⟩,⟨91,18,52,16⟩,⟨91,22,53,64⟩]

def thresholds10_462 : List Threshold := [⟨91,45,57,8⟩,⟨92,11,50,128⟩,⟨92,26,54,8⟩,⟨92,31,55,2⟩,⟨92,55,58,2⟩,⟨93,14,51,64⟩]

def thresholds10_468 : List Threshold := [⟨93,37,56,8⟩,⟨94,4,48,128⟩,⟨94,7,49,64⟩,⟨95,10,50,128⟩,⟨95,17,52,32⟩,⟨95,21,53,32⟩]

def thresholds10_474 : List Threshold := [⟨96,3,48,128⟩,⟨96,6,49,16⟩,⟨96,13,51,64⟩,⟨97,9,50,32⟩,⟨97,25,54,8⟩,⟨98,16,52,8⟩]

def thresholds10_480 : List Threshold := [⟨98,30,55,4⟩,⟨98,44,57,2⟩,⟨99,5,49,128⟩,⟨99,12,51,64⟩,⟨99,20,53,32⟩,⟨100,8,50,64⟩]

def thresholds10_486 : List Threshold := [⟨100,36,56,16⟩,⟨101,4,49,64⟩,⟨101,54,58,8⟩,⟨102,7,50,32⟩,⟨102,11,51,64⟩,⟨102,15,52,64⟩]

def thresholds10_492 : List Threshold := [⟨102,24,54,32⟩,⟨103,3,49,64⟩,⟨103,19,53,32⟩,⟨104,10,51,16⟩,⟨104,29,55,16⟩,⟨105,6,50,128⟩]

def thresholds10_498 : List Threshold := [⟨105,14,52,64⟩,⟨106,18,53,8⟩,⟨106,23,54,16⟩,⟨106,35,56,8⟩,⟨106,43,57,16⟩,⟨107,5,50,64⟩]

def thresholds10_504 : List Threshold := [⟨107,9,51,64⟩,⟨108,13,52,64⟩,⟨109,4,50,32⟩,⟨109,8,51,8⟩,⟨109,28,55,16⟩,⟨109,53,58,8⟩]

def thresholds10_510 : List Threshold := [⟨110,17,53,64⟩,⟨110,22,54,16⟩,⟨111,3,50,32⟩,⟨111,12,52,64⟩,⟨112,7,51,64⟩,⟨112,34,56,16⟩]

def thresholds10_516 : List Threshold := [⟨112,42,57,2⟩,⟨113,11,52,16⟩,⟨113,16,53,32⟩,⟨113,27,55,4⟩,⟨114,6,51,32⟩,⟨114,21,54,32⟩]

def thresholds10_522 : List Threshold := [⟨116,5,51,8⟩,⟨116,10,52,64⟩,⟨116,15,53,32⟩,⟨116,52,58,4⟩,⟨117,20,54,8⟩,⟨117,33,56,8⟩]

def thresholds10_528 : List Threshold := [⟨118,9,52,16⟩,⟨118,26,55,32⟩,⟨119,4,51,128⟩,⟨119,14,53,64⟩,⟨119,41,57,8⟩,⟨121,3,51,64⟩]

def thresholds10_534 : List Threshold := [⟨121,8,52,64⟩,⟨121,19,54,32⟩,⟨122,13,53,64⟩,⟨122,25,55,32⟩,⟨122,32,56,8⟩,⟨123,7,52,32⟩]

def thresholds10_540 : List Threshold := [⟨123,51,58,2⟩,⟨124,12,53,16⟩,⟨124,18,54,32⟩,⟨125,6,52,16⟩,⟨125,24,55,1⟩,⟨125,40,57,8⟩]

def thresholds10_546 : List Threshold := [⟨127,11,53,64⟩,⟨127,17,54,32⟩,⟨127,31,56,16⟩,⟨128,5,52,64⟩,⟨129,10,53,16⟩,⟨129,23,55,16⟩]

def thresholds10_552 : List Threshold := [⟨130,4,52,64⟩,⟨130,16,54,32⟩,⟨130,50,58,4⟩,⟨131,30,56,4⟩,⟨131,39,57,16⟩,⟨132,3,52,64⟩]

def thresholds10_558 : List Threshold := [⟨132,9,53,64⟩,⟨133,15,54,32⟩,⟨133,22,55,32⟩,⟨134,8,53,32⟩,⟨135,14,54,8⟩,⟨135,29,56,2⟩]

def thresholds10_564 : List Threshold := [⟨136,7,53,16⟩,⟨136,21,55,32⟩,⟨136,38,57,16⟩,⟨137,49,58,8⟩,⟨138,13,54,32⟩,⟨139,6,53,64⟩]

def thresholds10_570 : List Threshold := [⟨139,20,55,16⟩,⟨139,28,56,4⟩,⟨141,5,53,64⟩,⟨141,12,54,64⟩,⟨141,37,57,16⟩]

def band10 : List Threshold :=
  thresholds10_0 ++
  thresholds10_6 ++
  thresholds10_12 ++
  thresholds10_18 ++
  thresholds10_24 ++
  thresholds10_30 ++
  thresholds10_36 ++
  thresholds10_42 ++
  thresholds10_48 ++
  thresholds10_54 ++
  thresholds10_60 ++
  thresholds10_66 ++
  thresholds10_72 ++
  thresholds10_78 ++
  thresholds10_84 ++
  thresholds10_90 ++
  thresholds10_96 ++
  thresholds10_102 ++
  thresholds10_108 ++
  thresholds10_114 ++
  thresholds10_120 ++
  thresholds10_126 ++
  thresholds10_132 ++
  thresholds10_138 ++
  thresholds10_144 ++
  thresholds10_150 ++
  thresholds10_156 ++
  thresholds10_162 ++
  thresholds10_168 ++
  thresholds10_174 ++
  thresholds10_180 ++
  thresholds10_186 ++
  thresholds10_192 ++
  thresholds10_198 ++
  thresholds10_204 ++
  thresholds10_210 ++
  thresholds10_216 ++
  thresholds10_222 ++
  thresholds10_228 ++
  thresholds10_234 ++
  thresholds10_240 ++
  thresholds10_246 ++
  thresholds10_252 ++
  thresholds10_258 ++
  thresholds10_264 ++
  thresholds10_270 ++
  thresholds10_276 ++
  thresholds10_282 ++
  thresholds10_288 ++
  thresholds10_294 ++
  thresholds10_300 ++
  thresholds10_306 ++
  thresholds10_312 ++
  thresholds10_318 ++
  thresholds10_324 ++
  thresholds10_330 ++
  thresholds10_336 ++
  thresholds10_342 ++
  thresholds10_348 ++
  thresholds10_354 ++
  thresholds10_360 ++
  thresholds10_366 ++
  thresholds10_372 ++
  thresholds10_378 ++
  thresholds10_384 ++
  thresholds10_390 ++
  thresholds10_396 ++
  thresholds10_402 ++
  thresholds10_408 ++
  thresholds10_414 ++
  thresholds10_420 ++
  thresholds10_426 ++
  thresholds10_432 ++
  thresholds10_438 ++
  thresholds10_444 ++
  thresholds10_450 ++
  thresholds10_456 ++
  thresholds10_462 ++
  thresholds10_468 ++
  thresholds10_474 ++
  thresholds10_480 ++
  thresholds10_486 ++
  thresholds10_492 ++
  thresholds10_498 ++
  thresholds10_504 ++
  thresholds10_510 ++
  thresholds10_516 ++
  thresholds10_522 ++
  thresholds10_528 ++
  thresholds10_534 ++
  thresholds10_540 ++
  thresholds10_546 ++
  thresholds10_552 ++
  thresholds10_558 ++
  thresholds10_564 ++
  thresholds10_570

end Height2307Orders
end Pack_Z6970H2307OrderData10

section Pack_Z6970H2307OrderData11

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

namespace Height2307Orders

def thresholds11_0 : List Threshold := [⟨1,5,6,512⟩,⟨1,6,14,512⟩,⟨1,7,20,512⟩,⟨1,8,25,512⟩,⟨1,9,29,64⟩,⟨1,10,32,256⟩]

def thresholds11_6 : List Threshold := [⟨1,11,34,512⟩,⟨1,12,36,512⟩,⟨1,13,38,512⟩,⟨1,14,40,512⟩,⟨1,15,41,512⟩,⟨1,16,43,512⟩]

def thresholds11_12 : List Threshold := [⟨1,17,44,512⟩,⟨1,18,45,512⟩,⟨1,19,46,512⟩,⟨1,20,47,256⟩,⟨1,22,48,512⟩,⟨1,23,49,512⟩]

def thresholds11_18 : List Threshold := [⟨1,25,50,512⟩,⟨1,27,51,512⟩,⟨1,29,52,512⟩,⟨1,32,53,512⟩,⟨1,35,54,512⟩,⟨1,39,55,512⟩]

def thresholds11_24 : List Threshold := [⟨1,43,56,64⟩,⟨1,49,57,32⟩,⟨2,5,7,512⟩,⟨2,6,15,512⟩,⟨2,7,21,256⟩,⟨2,12,37,256⟩]

def thresholds11_30 : List Threshold := [⟨2,13,39,4⟩,⟨2,15,42,64⟩,⟨2,31,53,8⟩,⟨2,38,55,16⟩,⟨3,5,8,512⟩,⟨3,6,16,128⟩]

def thresholds11_36 : List Threshold := [⟨3,8,26,256⟩,⟨3,11,35,512⟩,⟨3,21,48,64⟩,⟨4,5,9,512⟩,⟨4,7,22,512⟩,⟨4,9,30,64⟩]

def thresholds11_42 : List Threshold := [⟨4,24,50,8⟩,⟨4,26,51,32⟩,⟨4,34,54,16⟩,⟨5,5,10,512⟩,⟨5,6,17,512⟩,⟨5,10,33,512⟩]

def thresholds11_48 : List Threshold := [⟨5,14,41,64⟩,⟨6,4,2,512⟩,⟨6,5,11,512⟩,⟨6,6,18,256⟩,⟨6,7,23,512⟩,⟨6,8,27,512⟩]

def thresholds11_54 : List Threshold := [⟨6,28,52,8⟩,⟨7,4,4,2⟩,⟨7,5,12,512⟩,⟨7,9,31,32⟩,⟨7,11,36,128⟩,⟨7,12,38,128⟩]

def thresholds11_60 : List Threshold := [⟨8,4,5,512⟩,⟨8,5,13,512⟩,⟨8,6,19,512⟩,⟨8,7,24,512⟩,⟨8,8,28,256⟩,⟨8,10,34,64⟩]

def thresholds11_66 : List Threshold := [⟨8,13,40,2⟩,⟨8,16,44,8⟩,⟨8,17,45,64⟩,⟨8,18,46,16⟩,⟨8,22,49,64⟩,⟨9,4,6,512⟩]

def thresholds11_72 : List Threshold := [⟨9,5,14,512⟩,⟨9,6,20,128⟩,⟨9,56,58,4⟩,⟨10,4,7,512⟩,⟨10,5,15,32⟩,⟨10,7,25,512⟩]

def thresholds11_78 : List Threshold := [⟨10,15,43,128⟩,⟨10,19,47,32⟩,⟨10,42,56,8⟩,⟨10,48,57,4⟩,⟨11,4,8,512⟩,⟨11,6,21,512⟩]

def thresholds11_84 : List Threshold := [⟨11,8,29,512⟩,⟨11,9,32,512⟩,⟨12,4,10,32⟩,⟨12,5,16,512⟩,⟨12,7,26,512⟩,⟨12,10,35,128⟩]

def thresholds11_90 : List Threshold := [⟨12,11,37,512⟩,⟨12,12,39,64⟩,⟨12,14,42,64⟩,⟨13,3,3,256⟩,⟨13,4,11,512⟩,⟨13,5,17,512⟩]

def thresholds11_96 : List Threshold := [⟨13,6,22,512⟩,⟨13,8,30,128⟩,⟨13,20,48,32⟩,⟨13,30,53,16⟩,⟨13,37,55,16⟩,⟨14,3,4,512⟩]

def thresholds11_102 : List Threshold := [⟨14,4,12,512⟩,⟨14,5,18,512⟩,⟨14,6,23,512⟩,⟨14,7,27,512⟩,⟨14,9,33,512⟩,⟨14,25,51,16⟩]

def thresholds11_108 : List Threshold := [⟨15,3,6,512⟩,⟨15,4,13,512⟩,⟨15,5,19,256⟩,⟨15,13,41,256⟩,⟨15,23,50,64⟩,⟨15,33,54,32⟩]

def thresholds11_114 : List Threshold := [⟨16,3,7,512⟩,⟨16,4,14,512⟩,⟨16,6,24,512⟩,⟨16,7,28,256⟩,⟨16,8,31,512⟩,⟨16,10,36,256⟩]

def thresholds11_120 : List Threshold := [⟨16,11,38,128⟩,⟨17,3,9,512⟩,⟨17,4,15,512⟩,⟨17,5,20,512⟩,⟨17,9,34,256⟩,⟨17,16,45,4⟩]

def thresholds11_126 : List Threshold := [⟨17,27,52,32⟩,⟨18,3,10,512⟩,⟨18,4,16,512⟩,⟨18,5,21,512⟩,⟨18,6,25,512⟩,⟨18,7,29,64⟩]

def thresholds11_132 : List Threshold := [⟨18,12,40,256⟩,⟨18,15,44,64⟩,⟨18,17,46,64⟩,⟨18,21,49,64⟩,⟨19,3,12,512⟩,⟨19,4,17,512⟩]

def thresholds11_138 : List Threshold := [⟨19,5,22,512⟩,⟨19,6,26,256⟩,⟨19,8,32,512⟩,⟨19,14,43,64⟩,⟨20,3,13,512⟩,⟨20,4,18,512⟩]

def thresholds11_144 : List Threshold := [⟨20,9,35,128⟩,⟨20,10,37,256⟩,⟨20,18,47,128⟩,⟨20,55,58,4⟩,⟨21,3,14,512⟩,⟨21,4,19,512⟩]

def thresholds11_150 : List Threshold := [⟨21,5,23,512⟩,⟨21,6,27,512⟩,⟨21,7,30,512⟩,⟨21,8,33,128⟩,⟨21,11,39,256⟩,⟨21,13,42,128⟩]

def thresholds11_156 : List Threshold := [⟨21,41,56,16⟩,⟨21,47,57,8⟩,⟨22,3,16,128⟩,⟨22,4,20,512⟩,⟨22,5,24,512⟩,⟨22,19,48,2⟩]

def thresholds11_162 : List Threshold := [⟨23,3,17,512⟩,⟨23,4,21,512⟩,⟨23,5,25,256⟩,⟨23,6,28,512⟩,⟨23,7,31,512⟩,⟨23,12,41,128⟩]

def thresholds11_168 : List Threshold := [⟨23,29,53,16⟩,⟨23,36,55,8⟩,⟨24,3,18,512⟩,⟨24,4,22,512⟩,⟨24,8,34,256⟩,⟨24,9,36,512⟩]

def thresholds11_174 : List Threshold := [⟨24,10,38,256⟩,⟨24,22,50,16⟩,⟨24,24,51,32⟩,⟨25,3,19,512⟩,⟨25,4,23,512⟩,⟨25,5,26,512⟩]

def thresholds11_180 : List Threshold := [⟨25,6,29,512⟩,⟨25,7,32,512⟩,⟨25,11,40,16⟩,⟨25,32,54,32⟩,⟨26,3,20,512⟩,⟨26,4,24,256⟩]

def thresholds11_186 : List Threshold := [⟨26,5,27,512⟩,⟨26,6,30,128⟩,⟨26,14,44,32⟩,⟨26,15,45,64⟩,⟨26,26,52,8⟩,⟨27,3,21,512⟩]

def thresholds11_192 : List Threshold := [⟨27,7,33,64⟩,⟨27,8,35,512⟩,⟨27,9,37,256⟩,⟨27,13,43,64⟩,⟨27,16,46,128⟩,⟨27,20,49,32⟩]

def thresholds11_198 : List Threshold := [⟨28,3,22,512⟩,⟨28,4,25,512⟩,⟨28,5,28,512⟩,⟨28,6,31,256⟩,⟨28,10,39,256⟩,⟨28,17,47,32⟩]

def thresholds11_204 : List Threshold := [⟨29,3,23,512⟩,⟨29,4,26,512⟩,⟨29,5,29,512⟩,⟨29,12,42,256⟩,⟨30,3,24,512⟩,⟨30,4,27,512⟩]

def thresholds11_210 : List Threshold := [⟨30,6,32,512⟩,⟨30,7,34,512⟩,⟨30,8,36,512⟩,⟨30,9,38,32⟩,⟨30,11,41,64⟩,⟨30,54,58,1⟩]

def thresholds11_216 : List Threshold := [⟨31,3,25,512⟩,⟨31,4,28,128⟩,⟨31,5,30,512⟩,⟨31,18,48,32⟩,⟨31,40,56,16⟩,⟨31,46,57,8⟩]

def thresholds11_222 : List Threshold := [⟨32,3,26,512⟩,⟨32,5,31,128⟩,⟨32,6,33,512⟩,⟨32,7,35,256⟩,⟨32,10,40,128⟩,⟨32,28,53,1⟩]

def thresholds11_228 : List Threshold := [⟨33,3,27,512⟩,⟨33,4,29,512⟩,⟨33,8,37,512⟩,⟨33,21,50,32⟩,⟨33,23,51,32⟩,⟨33,35,55,16⟩]

def thresholds11_234 : List Threshold := [⟨34,3,28,32⟩,⟨34,4,30,512⟩,⟨34,5,32,512⟩,⟨34,6,34,256⟩,⟨34,9,39,256⟩,⟨34,12,43,64⟩]

def thresholds11_240 : List Threshold := [⟨34,13,44,256⟩,⟨34,14,45,128⟩,⟨34,15,46,16⟩,⟨34,31,54,8⟩,⟨35,7,36,512⟩,⟨35,11,42,128⟩]

def thresholds11_246 : List Threshold := [⟨35,19,49,16⟩,⟨35,25,52,8⟩,⟨36,3,29,512⟩,⟨36,4,31,512⟩,⟨36,5,33,512⟩,⟨36,6,35,128⟩]

def thresholds11_252 : List Threshold := [⟨36,8,38,512⟩,⟨36,10,41,64⟩,⟨36,16,47,64⟩,⟨37,3,30,512⟩,⟨37,4,32,128⟩,⟨37,7,37,256⟩]

def thresholds11_258 : List Threshold := [⟨38,5,34,512⟩,⟨38,9,40,512⟩,⟨39,3,31,512⟩,⟨39,4,33,512⟩,⟨39,6,36,512⟩,⟨39,8,39,512⟩]

def thresholds11_264 : List Threshold := [⟨39,17,48,64⟩,⟨40,3,32,512⟩,⟨40,5,35,512⟩,⟨40,7,38,512⟩,⟨40,11,43,128⟩,⟨40,12,44,128⟩]

def thresholds11_270 : List Threshold := [⟨40,13,45,64⟩,⟨40,39,56,4⟩,⟨41,4,34,512⟩,⟨41,6,37,512⟩,⟨41,9,41,128⟩,⟨41,10,42,512⟩]

def thresholds11_276 : List Threshold := [⟨41,14,46,64⟩,⟨41,20,50,32⟩,⟨41,22,51,32⟩,⟨41,27,53,8⟩,⟨41,45,57,8⟩,⟨41,53,58,8⟩]

def thresholds11_282 : List Threshold := [⟨42,3,33,512⟩,⟨42,5,36,512⟩,⟨42,8,40,256⟩,⟨42,34,55,8⟩,⟨43,4,35,512⟩,⟨43,6,38,32⟩]

def thresholds11_288 : List Threshold := [⟨43,7,39,512⟩,⟨43,15,47,128⟩,⟨43,18,49,64⟩,⟨43,30,54,16⟩,⟨44,3,34,512⟩,⟨44,5,37,256⟩]

def thresholds11_294 : List Threshold := [⟨44,24,52,32⟩,⟨45,3,35,32⟩,⟨45,4,36,512⟩,⟨45,8,41,64⟩,⟨45,9,42,128⟩,⟨45,10,43,128⟩]

def thresholds11_300 : List Threshold := [⟨45,11,44,64⟩,⟨46,5,38,2⟩,⟨46,6,39,256⟩,⟨46,7,40,512⟩,⟨46,12,45,128⟩,⟨46,16,48,128⟩]

def thresholds11_306 : List Threshold := [⟨47,3,36,64⟩,⟨47,4,37,512⟩,⟨47,13,46,128⟩,⟨48,19,50,16⟩,⟨49,4,38,128⟩,⟨49,5,39,256⟩]

def thresholds11_312 : List Threshold := [⟨49,6,40,512⟩,⟨49,7,41,512⟩,⟨49,8,42,256⟩,⟨49,9,43,128⟩,⟨49,14,47,128⟩,⟨49,17,49,8⟩]

def thresholds11_318 : List Threshold := [⟨49,21,51,64⟩,⟨49,26,53,4⟩,⟨49,38,56,2⟩,⟨50,3,37,512⟩,⟨50,10,44,512⟩,⟨50,11,45,8⟩]

def thresholds11_324 : List Threshold := [⟨50,44,57,2⟩,⟨50,52,58,2⟩,⟨51,15,48,8⟩,⟨51,23,52,16⟩,⟨51,29,54,1⟩,⟨51,33,55,16⟩]

def thresholds11_330 : List Threshold := [⟨52,3,38,512⟩,⟨52,4,39,512⟩,⟨52,5,40,512⟩,⟨52,6,41,256⟩,⟨52,7,42,128⟩,⟨52,12,46,128⟩]

def thresholds11_336 : List Threshold := [⟨53,8,43,512⟩,⟨53,9,44,16⟩,⟨54,3,39,128⟩,⟨54,4,40,16⟩,⟨54,10,45,4⟩,⟨54,13,47,128⟩]

def thresholds11_342 : List Threshold := [⟨55,5,41,512⟩,⟨55,6,42,128⟩,⟨55,16,49,32⟩,⟨55,18,50,64⟩,⟨55,20,51,8⟩,⟨56,7,43,256⟩]

def thresholds11_348 : List Threshold := [⟨56,11,46,128⟩,⟨57,3,40,512⟩,⟨57,4,41,64⟩,⟨57,8,44,256⟩,⟨57,14,48,128⟩,⟨57,25,53,32⟩]

def thresholds11_354 : List Threshold := [⟨58,5,42,256⟩,⟨58,9,45,128⟩,⟨58,12,47,64⟩,⟨58,22,52,16⟩,⟨58,37,56,8⟩,⟨59,6,43,512⟩]

def thresholds11_360 : List Threshold := [⟨59,28,54,8⟩,⟨59,32,55,16⟩,⟨59,43,57,4⟩,⟨60,3,41,512⟩,⟨60,4,42,4⟩,⟨60,7,44,256⟩]

def thresholds11_366 : List Threshold := [⟨60,10,46,256⟩,⟨60,15,49,32⟩,⟨60,17,50,16⟩,⟨60,51,58,8⟩,⟨61,5,43,16⟩,⟨61,8,45,64⟩]

def thresholds11_372 : List Threshold := [⟨61,13,48,64⟩,⟨61,19,51,4⟩,⟨62,11,47,128⟩,⟨63,3,42,512⟩,⟨63,6,44,512⟩,⟨63,9,46,128⟩]

def thresholds11_378 : List Threshold := [⟨64,4,43,256⟩,⟨64,7,45,128⟩,⟨64,21,52,4⟩,⟨64,24,53,32⟩,⟨65,5,44,64⟩,⟨65,10,47,16⟩]

def thresholds11_384 : List Threshold := [⟨65,12,48,128⟩,⟨65,14,49,128⟩,⟨65,16,50,32⟩,⟨66,3,43,64⟩,⟨66,8,46,128⟩,⟨66,27,54,4⟩]

def thresholds11_390 : List Threshold := [⟨66,36,56,8⟩,⟨67,6,45,256⟩,⟨67,18,51,64⟩,⟨67,31,55,32⟩,⟨68,4,44,512⟩,⟨68,11,48,16⟩]

def thresholds11_396 : List Threshold := [⟨68,42,57,8⟩,⟨69,5,45,16⟩,⟨69,7,46,128⟩,⟨69,9,47,256⟩,⟨69,13,49,128⟩,⟨69,50,58,8⟩]

def thresholds11_402 : List Threshold := [⟨70,3,44,256⟩,⟨70,15,50,128⟩,⟨70,20,52,32⟩,⟨70,23,53,32⟩,⟨71,8,47,16⟩,⟨71,17,51,2⟩]

def thresholds11_408 : List Threshold := [⟨72,4,45,256⟩,⟨72,6,46,512⟩,⟨72,10,48,256⟩,⟨72,12,49,32⟩,⟨73,14,50,8⟩,⟨73,26,54,16⟩]

def thresholds11_414 : List Threshold := [⟨74,3,45,128⟩,⟨74,5,46,128⟩,⟨74,7,47,64⟩,⟨74,30,55,16⟩,⟨74,35,56,16⟩,⟨75,9,48,256⟩]

def thresholds11_420 : List Threshold := [⟨75,11,49,8⟩,⟨75,19,52,32⟩,⟨76,4,46,32⟩,⟨76,16,51,64⟩,⟨76,22,53,64⟩,⟨76,41,57,8⟩]

def thresholds11_426 : List Threshold := [⟨77,6,47,256⟩,⟨77,8,48,16⟩,⟨77,13,50,64⟩,⟨77,49,58,4⟩,⟨78,10,49,1⟩,⟨79,3,46,256⟩]

def thresholds11_432 : List Threshold := [⟨79,5,47,64⟩,⟨79,18,52,8⟩,⟨79,25,54,32⟩,⟨80,7,48,128⟩,⟨80,12,50,32⟩,⟨80,15,51,128⟩]

def thresholds11_438 : List Threshold := [⟨80,29,55,2⟩,⟨81,4,47,8⟩,⟨81,9,49,16⟩,⟨81,21,53,64⟩,⟨81,34,56,8⟩,⟨83,6,48,256⟩]

def thresholds11_444 : List Threshold := [⟨83,11,50,16⟩,⟨83,14,51,64⟩,⟨83,17,52,4⟩,⟨84,3,47,256⟩,⟨84,8,49,64⟩,⟨84,24,54,4⟩]

def thresholds11_450 : List Threshold := [⟨84,40,57,16⟩,⟨85,5,48,128⟩,⟨85,20,53,16⟩,⟨85,48,58,1⟩,⟨86,10,50,32⟩,⟨86,13,51,16⟩]

def thresholds11_456 : List Threshold := [⟨86,28,55,1⟩,⟨87,4,48,64⟩,⟨87,7,49,256⟩,⟨87,16,52,32⟩,⟨88,33,56,16⟩,⟨89,3,48,32⟩]

def thresholds11_462 : List Threshold := [⟨89,6,49,64⟩,⟨89,9,50,64⟩,⟨89,12,51,16⟩,⟨89,19,53,8⟩,⟨89,23,54,8⟩,⟨91,5,49,32⟩]

def thresholds11_468 : List Threshold := [⟨91,15,52,128⟩,⟨91,39,57,8⟩,⟨92,8,50,128⟩,⟨92,11,51,32⟩,⟨92,27,55,16⟩,⟨93,18,53,32⟩]

def thresholds11_474 : List Threshold := [⟨93,47,58,2⟩,⟨94,4,49,256⟩,⟨94,7,50,64⟩,⟨94,14,52,64⟩,⟨94,22,54,32⟩,⟨94,32,56,8⟩]

def thresholds11_480 : List Threshold := [⟨95,10,51,64⟩,⟨96,3,49,128⟩,⟨96,6,50,16⟩,⟨97,13,52,64⟩,⟨97,17,53,64⟩,⟨97,26,55,16⟩]

def thresholds11_486 : List Threshold := [⟨98,9,51,128⟩,⟨98,21,54,32⟩,⟨98,38,57,16⟩,⟨99,5,50,128⟩,⟨100,8,51,32⟩,⟨100,12,52,64⟩]

def thresholds11_492 : List Threshold := [⟨100,16,53,32⟩,⟨100,31,56,16⟩,⟨101,4,50,128⟩,⟨101,46,58,8⟩,⟨102,11,52,4⟩,⟨102,20,54,64⟩]

def thresholds11_498 : List Threshold := [⟨102,25,55,32⟩,⟨103,3,50,64⟩,⟨103,7,51,128⟩,⟨103,15,53,32⟩,⟨104,37,57,8⟩,⟨105,6,51,64⟩]

def thresholds11_504 : List Threshold := [⟨105,10,52,32⟩,⟨105,19,54,16⟩,⟨105,30,56,8⟩,⟨106,14,53,32⟩,⟨106,24,55,32⟩,⟨107,5,51,64⟩]

def thresholds11_510 : List Threshold := [⟨108,9,52,128⟩,⟨108,45,58,8⟩,⟨109,4,51,32⟩,⟨109,13,53,32⟩,⟨109,18,54,64⟩,⟨110,8,52,64⟩]

def thresholds11_516 : List Threshold := [⟨110,23,55,32⟩,⟨110,29,56,16⟩,⟨110,36,57,8⟩,⟨111,3,51,16⟩,⟨111,56,59,4⟩,⟨112,7,52,8⟩]

def thresholds11_522 : List Threshold := [⟨112,12,53,64⟩,⟨112,17,54,32⟩,⟨114,11,53,16⟩,⟨114,22,55,32⟩,⟨115,6,52,128⟩,⟨115,16,54,32⟩]

def thresholds11_528 : List Threshold := [⟨115,28,56,32⟩,⟨115,44,58,16⟩,⟨116,35,57,16⟩,⟨117,5,52,64⟩,⟨117,10,53,64⟩,⟨117,21,55,16⟩]

def thresholds11_534 : List Threshold := [⟨118,15,54,64⟩,⟨119,4,52,64⟩,⟨119,9,53,16⟩,⟨119,27,56,32⟩,⟨119,55,59,8⟩,⟨121,3,52,64⟩]

def thresholds11_540 : List Threshold := [⟨121,14,54,64⟩,⟨121,20,55,64⟩,⟨121,34,57,16⟩,⟨121,43,58,8⟩,⟨122,8,53,64⟩,⟨123,13,54,16⟩]

def thresholds11_546 : List Threshold := [⟨123,26,56,32⟩,⟨124,7,53,64⟩,⟨124,19,55,32⟩,⟨126,6,53,32⟩,⟨126,12,54,32⟩,⟨126,33,57,16⟩]

def thresholds11_552 : List Threshold := [⟨126,54,59,8⟩,⟨127,18,55,32⟩,⟨127,25,56,32⟩,⟨127,42,58,8⟩,⟨128,5,53,16⟩,⟨128,11,54,8⟩]

def thresholds11_558 : List Threshold := [⟨130,4,53,8⟩,⟨130,17,55,64⟩,⟨130,24,56,16⟩,⟨130,32,57,8⟩,⟨131,10,54,64⟩,⟨132,3,53,4⟩]

def thresholds11_564 : List Threshold := [⟨132,16,55,2⟩,⟨133,9,54,32⟩,⟨133,23,56,1⟩,⟨133,41,58,16⟩,⟨133,53,59,8⟩,⟨134,31,57,2⟩]

def thresholds11_570 : List Threshold := [⟨135,8,54,8⟩,⟨135,15,55,16⟩,⟨137,22,56,32⟩,⟨138,7,54,64⟩,⟨138,14,55,32⟩,⟨138,30,57,2⟩]

def thresholds11_576 : List Threshold := [⟨138,40,58,16⟩,⟨139,52,59,2⟩,⟨140,6,54,64⟩,⟨140,13,55,8⟩,⟨140,21,56,32⟩]

def band11 : List Threshold :=
  thresholds11_0 ++
  thresholds11_6 ++
  thresholds11_12 ++
  thresholds11_18 ++
  thresholds11_24 ++
  thresholds11_30 ++
  thresholds11_36 ++
  thresholds11_42 ++
  thresholds11_48 ++
  thresholds11_54 ++
  thresholds11_60 ++
  thresholds11_66 ++
  thresholds11_72 ++
  thresholds11_78 ++
  thresholds11_84 ++
  thresholds11_90 ++
  thresholds11_96 ++
  thresholds11_102 ++
  thresholds11_108 ++
  thresholds11_114 ++
  thresholds11_120 ++
  thresholds11_126 ++
  thresholds11_132 ++
  thresholds11_138 ++
  thresholds11_144 ++
  thresholds11_150 ++
  thresholds11_156 ++
  thresholds11_162 ++
  thresholds11_168 ++
  thresholds11_174 ++
  thresholds11_180 ++
  thresholds11_186 ++
  thresholds11_192 ++
  thresholds11_198 ++
  thresholds11_204 ++
  thresholds11_210 ++
  thresholds11_216 ++
  thresholds11_222 ++
  thresholds11_228 ++
  thresholds11_234 ++
  thresholds11_240 ++
  thresholds11_246 ++
  thresholds11_252 ++
  thresholds11_258 ++
  thresholds11_264 ++
  thresholds11_270 ++
  thresholds11_276 ++
  thresholds11_282 ++
  thresholds11_288 ++
  thresholds11_294 ++
  thresholds11_300 ++
  thresholds11_306 ++
  thresholds11_312 ++
  thresholds11_318 ++
  thresholds11_324 ++
  thresholds11_330 ++
  thresholds11_336 ++
  thresholds11_342 ++
  thresholds11_348 ++
  thresholds11_354 ++
  thresholds11_360 ++
  thresholds11_366 ++
  thresholds11_372 ++
  thresholds11_378 ++
  thresholds11_384 ++
  thresholds11_390 ++
  thresholds11_396 ++
  thresholds11_402 ++
  thresholds11_408 ++
  thresholds11_414 ++
  thresholds11_420 ++
  thresholds11_426 ++
  thresholds11_432 ++
  thresholds11_438 ++
  thresholds11_444 ++
  thresholds11_450 ++
  thresholds11_456 ++
  thresholds11_462 ++
  thresholds11_468 ++
  thresholds11_474 ++
  thresholds11_480 ++
  thresholds11_486 ++
  thresholds11_492 ++
  thresholds11_498 ++
  thresholds11_504 ++
  thresholds11_510 ++
  thresholds11_516 ++
  thresholds11_522 ++
  thresholds11_528 ++
  thresholds11_534 ++
  thresholds11_540 ++
  thresholds11_546 ++
  thresholds11_552 ++
  thresholds11_558 ++
  thresholds11_564 ++
  thresholds11_570 ++
  thresholds11_576

end Height2307Orders
end Pack_Z6970H2307OrderData11

section Pack_Z6970H2307OrderData12

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

namespace Height2307Orders

def thresholds12_0 : List Threshold := [⟨1,5,7,512⟩,⟨1,6,15,512⟩,⟨1,7,21,512⟩,⟨1,8,26,512⟩,⟨1,9,29,512⟩,⟨1,10,33,64⟩]

def thresholds12_6 : List Threshold := [⟨1,11,35,512⟩,⟨1,12,37,512⟩,⟨1,13,39,512⟩,⟨1,14,41,512⟩,⟨1,15,42,512⟩,⟨1,16,44,32⟩]

def thresholds12_12 : List Threshold := [⟨1,17,45,512⟩,⟨1,18,46,512⟩,⟨1,19,47,256⟩,⟨1,21,48,512⟩,⟨1,22,49,512⟩,⟨1,23,50,64⟩]

def thresholds12_18 : List Threshold := [⟨1,25,51,512⟩,⟨1,27,52,256⟩,⟨1,29,53,8⟩,⟨1,32,54,128⟩,⟨1,36,55,512⟩,⟨1,40,56,512⟩]

def thresholds12_24 : List Threshold := [⟨1,45,57,256⟩,⟨1,51,58,128⟩,⟨2,5,8,512⟩,⟨2,6,16,512⟩,⟨2,7,22,512⟩,⟨2,9,30,512⟩]

def thresholds12_30 : List Threshold := [⟨2,20,48,32⟩,⟨2,35,55,16⟩,⟨2,39,56,16⟩,⟨2,44,57,8⟩,⟨3,5,9,512⟩,⟨3,6,17,512⟩]

def thresholds12_36 : List Threshold := [⟨3,8,27,128⟩,⟨3,11,36,128⟩,⟨3,12,38,512⟩,⟨3,13,40,32⟩,⟨3,15,43,32⟩,⟨4,5,10,512⟩]

def thresholds12_42 : List Threshold := [⟨4,7,23,512⟩,⟨5,4,2,512⟩,⟨5,5,11,512⟩,⟨5,6,18,512⟩,⟨5,9,31,512⟩,⟨5,10,34,256⟩]

def thresholds12_48 : List Threshold := [⟨6,4,4,256⟩,⟨6,5,12,512⟩,⟨6,6,19,512⟩,⟨6,7,24,512⟩,⟨6,8,28,512⟩,⟨6,14,42,64⟩]

def thresholds12_54 : List Threshold := [⟨6,21,49,64⟩,⟨7,4,5,512⟩,⟨7,5,13,512⟩,⟨7,11,37,2⟩,⟨7,50,58,16⟩,⟨8,4,6,512⟩]

def thresholds12_60 : List Threshold := [⟨8,5,14,512⟩,⟨8,6,20,512⟩,⟨8,7,25,512⟩,⟨8,8,29,256⟩,⟨8,9,32,512⟩,⟨8,12,39,512⟩]

def thresholds12_66 : List Threshold := [⟨8,24,51,8⟩,⟨8,26,52,8⟩,⟨9,4,7,512⟩,⟨9,5,15,512⟩,⟨9,6,21,512⟩,⟨9,10,35,512⟩]

def thresholds12_72 : List Threshold := [⟨9,13,41,32⟩,⟨9,31,54,8⟩,⟨10,4,9,256⟩,⟨10,5,16,512⟩,⟨10,7,26,512⟩,⟨10,16,45,64⟩]

def thresholds12_78 : List Threshold := [⟨10,17,46,128⟩,⟨10,18,47,16⟩,⟨11,4,10,512⟩,⟨11,5,17,256⟩,⟨11,6,22,512⟩,⟨11,8,30,512⟩]

def thresholds12_84 : List Threshold := [⟨11,9,33,512⟩,⟨11,15,44,64⟩,⟨11,22,50,32⟩,⟨12,3,3,512⟩,⟨12,4,11,512⟩,⟨12,6,23,256⟩]

def thresholds12_90 : List Threshold := [⟨12,7,27,512⟩,⟨12,10,36,64⟩,⟨12,11,38,256⟩,⟨12,19,48,32⟩,⟨12,28,53,32⟩,⟨12,34,55,4⟩]

def thresholds12_96 : List Threshold := [⟨13,3,4,512⟩,⟨13,4,12,512⟩,⟨13,5,18,512⟩,⟨13,8,31,256⟩,⟨13,12,40,256⟩,⟨13,14,43,128⟩]

def thresholds12_102 : List Threshold := [⟨13,38,56,16⟩,⟨13,43,57,16⟩,⟨14,3,6,512⟩,⟨14,4,13,512⟩,⟨14,5,19,512⟩,⟨14,6,24,512⟩]

def thresholds12_108 : List Threshold := [⟨14,7,28,512⟩,⟨14,9,34,512⟩,⟨15,3,8,16⟩,⟨15,4,14,512⟩,⟨15,5,20,512⟩,⟨15,13,42,32⟩]

def thresholds12_114 : List Threshold := [⟨16,3,9,512⟩,⟨16,4,15,512⟩,⟨16,5,21,512⟩,⟨16,6,25,512⟩,⟨16,7,29,512⟩,⟨16,8,32,512⟩]

def thresholds12_120 : List Threshold := [⟨16,10,37,128⟩,⟨16,11,39,32⟩,⟨16,20,49,64⟩,⟨17,3,11,128⟩,⟨17,4,17,16⟩,⟨17,5,22,16⟩]

def thresholds12_126 : List Threshold := [⟨17,6,26,512⟩,⟨17,9,35,512⟩,⟨17,49,58,4⟩,⟨18,3,12,512⟩,⟨18,4,18,128⟩,⟨18,7,30,256⟩]

def thresholds12_132 : List Threshold := [⟨18,8,33,32⟩,⟨18,12,41,128⟩,⟨18,23,51,16⟩,⟨18,25,52,8⟩,⟨19,3,13,512⟩,⟨19,4,19,128⟩]

def thresholds12_138 : List Threshold := [⟨19,5,23,512⟩,⟨19,6,27,512⟩,⟨19,15,45,64⟩,⟨19,16,46,128⟩,⟨19,30,54,4⟩,⟨20,3,15,512⟩]

def thresholds12_144 : List Threshold := [⟨20,4,20,128⟩,⟨20,5,24,512⟩,⟨20,7,31,128⟩,⟨20,9,36,128⟩,⟨20,10,38,256⟩,⟨20,14,44,128⟩]

def thresholds12_150 : List Threshold := [⟨20,17,47,128⟩,⟨21,3,16,512⟩,⟨21,4,21,128⟩,⟨21,5,25,128⟩,⟨21,6,28,512⟩,⟨21,8,34,256⟩]

def thresholds12_156 : List Threshold := [⟨21,11,40,128⟩,⟨21,13,43,4⟩,⟨21,18,48,8⟩,⟨21,21,50,64⟩,⟨22,3,17,512⟩,⟨22,4,22,64⟩]

def thresholds12_162 : List Threshold := [⟨22,6,29,256⟩,⟨22,27,53,32⟩,⟨22,33,55,4⟩,⟨23,3,19,64⟩,⟨23,5,26,512⟩,⟨23,7,32,512⟩]

def thresholds12_168 : List Threshold := [⟨23,9,37,16⟩,⟨23,12,42,16⟩,⟨23,37,56,16⟩,⟨23,42,57,8⟩,⟨24,3,20,512⟩,⟨24,4,23,512⟩]

def thresholds12_174 : List Threshold := [⟨24,5,27,512⟩,⟨24,6,30,512⟩,⟨24,8,35,512⟩,⟨24,10,39,256⟩,⟨25,3,21,512⟩,⟨25,4,24,512⟩]

def thresholds12_180 : List Threshold := [⟨25,7,33,512⟩,⟨25,19,49,128⟩,⟨26,3,22,512⟩,⟨26,4,25,512⟩,⟨26,5,28,512⟩,⟨26,6,31,512⟩]

def thresholds12_186 : List Threshold := [⟨26,11,41,512⟩,⟨27,3,23,512⟩,⟨27,4,26,512⟩,⟨27,5,29,512⟩,⟨27,7,34,512⟩,⟨27,8,36,512⟩]

def thresholds12_192 : List Threshold := [⟨27,9,38,512⟩,⟨27,14,45,64⟩,⟨27,15,46,64⟩,⟨27,22,51,16⟩,⟨27,48,58,2⟩,⟨28,3,24,512⟩]

def thresholds12_198 : List Threshold := [⟨28,4,27,512⟩,⟨28,6,32,512⟩,⟨28,10,40,256⟩,⟨28,13,44,256⟩,⟨28,16,47,64⟩,⟨28,24,52,64⟩]

def thresholds12_204 : List Threshold := [⟨29,3,25,512⟩,⟨29,4,28,128⟩,⟨29,5,30,512⟩,⟨29,7,35,128⟩,⟨29,8,37,32⟩,⟨29,12,43,128⟩]

def thresholds12_210 : List Threshold := [⟨29,20,50,16⟩,⟨29,29,54,32⟩,⟨30,3,26,512⟩,⟨30,5,31,512⟩,⟨30,6,33,512⟩,⟨30,9,39,128⟩]

def thresholds12_216 : List Threshold := [⟨30,11,42,32⟩,⟨30,17,48,128⟩,⟨31,3,27,256⟩,⟨31,4,29,512⟩,⟨31,26,53,32⟩,⟨32,4,30,512⟩]

def thresholds12_222 : List Threshold := [⟨32,5,32,512⟩,⟨32,6,34,512⟩,⟨32,7,36,512⟩,⟨32,8,38,64⟩,⟨32,10,41,256⟩,⟨32,32,55,16⟩]

def thresholds12_228 : List Threshold := [⟨32,36,56,2⟩,⟨33,3,28,512⟩,⟨33,5,33,32⟩,⟨33,18,49,64⟩,⟨33,41,57,16⟩,⟨33,56,59,8⟩]

def thresholds12_234 : List Threshold := [⟨34,3,29,512⟩,⟨34,4,31,512⟩,⟨34,6,35,512⟩,⟨34,7,37,256⟩,⟨34,9,40,512⟩,⟨34,12,44,8⟩]

def thresholds12_240 : List Threshold := [⟨34,13,45,64⟩,⟨34,14,46,32⟩,⟨35,3,30,512⟩,⟨35,4,32,512⟩,⟨35,5,34,256⟩,⟨35,8,39,128⟩]

def thresholds12_246 : List Threshold := [⟨35,11,43,64⟩,⟨35,15,47,32⟩,⟨36,3,31,32⟩,⟨36,6,36,512⟩,⟨36,10,42,128⟩,⟨36,21,51,64⟩]

def thresholds12_252 : List Threshold := [⟨36,23,52,32⟩,⟨37,4,33,512⟩,⟨37,5,35,512⟩,⟨37,7,38,512⟩,⟨37,9,41,128⟩,⟨37,16,48,64⟩]

def thresholds12_258 : List Threshold := [⟨37,19,50,32⟩,⟨37,47,58,4⟩,⟨38,3,32,512⟩,⟨38,4,34,128⟩,⟨38,6,37,512⟩,⟨38,8,40,64⟩]

def thresholds12_264 : List Threshold := [⟨38,28,54,32⟩,⟨39,3,33,32⟩,⟨39,5,36,512⟩,⟨39,7,39,64⟩,⟨39,25,53,8⟩,⟨40,4,35,512⟩]

def thresholds12_270 : List Threshold := [⟨40,6,38,128⟩,⟨40,10,43,32⟩,⟨40,11,44,128⟩,⟨40,12,45,64⟩,⟨40,17,49,64⟩,⟨41,3,34,512⟩]

def thresholds12_276 : List Threshold := [⟨41,5,37,256⟩,⟨41,8,41,4⟩,⟨41,9,42,256⟩,⟨41,13,46,256⟩,⟨41,31,55,32⟩,⟨42,4,36,512⟩]

def thresholds12_282 : List Threshold := [⟨42,7,40,256⟩,⟨42,14,47,128⟩,⟨42,35,56,32⟩,⟨42,40,57,8⟩,⟨43,3,35,512⟩,⟨43,5,38,32⟩]

def thresholds12_288 : List Threshold := [⟨43,6,39,512⟩,⟨43,20,51,32⟩,⟨43,55,59,8⟩,⟨44,4,37,512⟩,⟨44,15,48,128⟩,⟨44,18,50,16⟩]

def thresholds12_294 : List Threshold := [⟨44,22,52,32⟩,⟨45,3,36,512⟩,⟨45,6,40,32⟩,⟨45,7,41,256⟩,⟨45,8,42,512⟩,⟨45,9,43,512⟩]

def thresholds12_300 : List Threshold := [⟨45,10,44,256⟩,⟨45,11,45,128⟩,⟨46,4,38,256⟩,⟨46,5,39,512⟩,⟨46,12,46,128⟩,⟨46,27,54,32⟩]

def thresholds12_306 : List Threshold := [⟨47,3,37,512⟩,⟨47,13,47,64⟩,⟨47,16,49,128⟩,⟨47,24,53,16⟩,⟨47,46,58,16⟩,⟨48,5,40,64⟩]

def thresholds12_312 : List Threshold := [⟨48,6,41,128⟩,⟨48,7,42,128⟩,⟨48,8,43,32⟩,⟨49,3,38,512⟩,⟨49,4,39,512⟩,⟨49,9,44,512⟩]

def thresholds12_318 : List Threshold := [⟨49,10,45,32⟩,⟨49,14,48,32⟩,⟨49,30,55,16⟩,⟨50,11,46,32⟩,⟨50,19,51,64⟩,⟨50,34,56,8⟩]

def thresholds12_324 : List Threshold := [⟨51,3,39,512⟩,⟨51,4,40,512⟩,⟨51,5,41,256⟩,⟨51,6,42,64⟩,⟨51,17,50,128⟩,⟨51,21,52,32⟩]

def thresholds12_330 : List Threshold := [⟨51,39,57,8⟩,⟨52,7,43,512⟩,⟨52,8,44,128⟩,⟨52,12,47,128⟩,⟨52,15,49,64⟩,⟨52,54,59,4⟩]

def thresholds12_336 : List Threshold := [⟨53,3,40,8⟩,⟨53,9,45,128⟩,⟨54,4,41,512⟩,⟨54,5,42,256⟩,⟨54,10,46,64⟩,⟨54,13,48,128⟩]

def thresholds12_342 : List Threshold := [⟨54,23,53,16⟩,⟨54,26,54,32⟩,⟨55,6,43,512⟩,⟨55,7,44,64⟩,⟨56,3,41,256⟩,⟨56,8,45,64⟩]

def thresholds12_348 : List Threshold := [⟨56,11,47,128⟩,⟨56,16,50,64⟩,⟨56,18,51,64⟩,⟨56,45,58,16⟩,⟨57,4,42,512⟩,⟨57,5,43,64⟩]

def thresholds12_354 : List Threshold := [⟨57,14,49,128⟩,⟨57,20,52,8⟩,⟨57,29,55,16⟩,⟨58,6,44,128⟩,⟨58,9,46,512⟩,⟨58,12,48,64⟩]

def thresholds12_360 : List Threshold := [⟨58,33,56,8⟩,⟨59,3,42,512⟩,⟨59,7,45,64⟩,⟨59,10,47,8⟩,⟨60,4,43,512⟩,⟨60,38,57,16⟩]

def thresholds12_366 : List Threshold := [⟨61,5,44,512⟩,⟨61,8,46,256⟩,⟨61,13,49,64⟩,⟨61,15,50,128⟩,⟨61,17,51,16⟩,⟨61,22,53,64⟩]

def thresholds12_372 : List Threshold := [⟨61,25,54,64⟩,⟨61,53,59,1⟩,⟨62,3,43,256⟩,⟨62,6,45,256⟩,⟨62,11,48,128⟩,⟨63,4,44,128⟩]

def thresholds12_378 : List Threshold := [⟨63,9,47,256⟩,⟨63,19,52,32⟩,⟨64,7,46,512⟩,⟨64,28,55,16⟩,⟨64,44,58,4⟩,⟨65,5,45,512⟩]

def thresholds12_384 : List Threshold := [⟨65,10,48,64⟩,⟨65,12,49,128⟩,⟨65,14,50,64⟩,⟨66,3,44,512⟩,⟨66,6,46,64⟩,⟨66,8,47,256⟩]

def thresholds12_390 : List Threshold := [⟨66,16,51,64⟩,⟨66,32,56,16⟩,⟨67,4,45,256⟩,⟨67,21,53,64⟩,⟨67,24,54,32⟩,⟨68,7,47,16⟩]

def thresholds12_396 : List Threshold := [⟨68,9,48,64⟩,⟨68,11,49,32⟩,⟨68,18,52,32⟩,⟨68,37,57,32⟩,⟨69,3,45,64⟩,⟨69,5,46,256⟩]

def thresholds12_402 : List Threshold := [⟨69,13,50,128⟩,⟨70,15,51,64⟩,⟨70,52,59,4⟩,⟨71,4,46,128⟩,⟨71,6,47,128⟩,⟨71,8,48,128⟩]

def thresholds12_408 : List Threshold := [⟨71,10,49,16⟩,⟨71,27,55,32⟩,⟨72,12,50,32⟩,⟨72,17,52,4⟩,⟨72,20,53,64⟩,⟨73,3,46,32⟩]

def thresholds12_414 : List Threshold := [⟨73,5,47,16⟩,⟨73,23,54,32⟩,⟨73,31,56,16⟩,⟨73,43,58,16⟩,⟨74,7,48,256⟩,⟨74,9,49,32⟩]

def thresholds12_420 : List Threshold := [⟨74,14,51,128⟩,⟨75,11,50,8⟩,⟨75,36,57,16⟩,⟨76,4,47,256⟩,⟨76,6,48,64⟩,⟨76,16,52,4⟩]

def thresholds12_426 : List Threshold := [⟨76,19,53,4⟩,⟨77,8,49,128⟩,⟨77,13,51,32⟩,⟨77,26,55,32⟩,⟨78,3,47,256⟩,⟨78,10,50,16⟩]

def thresholds12_432 : List Threshold := [⟨78,22,54,32⟩,⟨79,5,48,256⟩,⟨79,30,56,2⟩,⟨79,51,59,8⟩,⟨80,7,49,256⟩,⟨80,12,51,8⟩]

def thresholds12_438 : List Threshold := [⟨80,15,52,32⟩,⟨80,42,58,4⟩,⟨81,4,48,256⟩,⟨81,9,50,64⟩,⟨81,18,53,64⟩,⟨82,6,49,128⟩]

def thresholds12_444 : List Threshold := [⟨82,25,55,4⟩,⟨82,35,57,16⟩,⟨83,3,48,128⟩,⟨83,11,51,16⟩,⟨83,21,54,64⟩,⟨84,5,49,16⟩]

def thresholds12_450 : List Threshold := [⟨84,8,50,128⟩,⟨84,14,52,128⟩,⟨84,17,53,2⟩,⟨86,7,50,32⟩,⟨86,10,51,32⟩,⟨86,29,56,32⟩]

def thresholds12_456 : List Threshold := [⟨87,4,49,256⟩,⟨87,13,52,128⟩,⟨87,20,54,32⟩,⟨87,24,55,4⟩,⟨87,50,59,8⟩,⟨88,16,53,32⟩]

def thresholds12_462 : List Threshold := [⟨88,41,58,16⟩,⟨89,3,49,256⟩,⟨89,6,50,256⟩,⟨89,9,51,128⟩,⟨89,34,57,32⟩,⟨90,12,52,128⟩]

def thresholds12_468 : List Threshold := [⟨91,5,50,128⟩,⟨91,8,51,16⟩,⟨91,15,53,16⟩,⟨91,19,54,64⟩,⟨91,28,56,16⟩,⟨92,11,52,8⟩]

def thresholds12_474 : List Threshold := [⟨92,23,55,32⟩,⟨93,4,50,64⟩,⟨94,7,51,128⟩,⟨94,14,53,8⟩,⟨95,3,50,64⟩,⟨95,10,52,64⟩]

def thresholds12_480 : List Threshold := [⟨95,18,54,64⟩,⟨95,33,57,16⟩,⟨95,40,58,16⟩,⟨95,49,59,16⟩,⟨96,6,51,64⟩,⟨96,22,55,16⟩]

def thresholds12_486 : List Threshold := [⟨96,27,56,16⟩,⟨97,13,53,16⟩,⟨98,5,51,16⟩,⟨98,9,52,128⟩,⟨98,17,54,64⟩,⟨100,8,52,64⟩]

def thresholds12_492 : List Threshold := [⟨100,12,53,32⟩,⟨100,21,55,32⟩,⟨100,32,57,2⟩,⟨101,4,51,256⟩,⟨101,16,54,32⟩,⟨101,26,56,32⟩]

def thresholds12_498 : List Threshold := [⟨101,39,58,8⟩,⟨102,7,52,8⟩,⟨102,48,59,8⟩,⟨103,3,51,256⟩,⟨103,11,53,64⟩,⟨104,15,54,32⟩]

def thresholds12_504 : List Threshold := [⟨104,20,55,64⟩,⟨105,6,52,128⟩,⟨105,10,53,16⟩,⟨105,25,56,16⟩,⟨106,31,57,32⟩,⟨107,5,52,64⟩]

def thresholds12_510 : List Threshold := [⟨107,14,54,32⟩,⟨107,19,55,32⟩,⟨107,38,58,4⟩,⟨108,9,53,64⟩,⟨109,4,52,64⟩,⟨109,24,56,32⟩]

def thresholds12_516 : List Threshold := [⟨109,47,59,8⟩,⟨110,8,53,32⟩,⟨110,13,54,64⟩,⟨110,18,55,16⟩,⟨110,30,57,1⟩,⟨111,3,52,64⟩]

def thresholds12_522 : List Threshold := [⟨112,7,53,2⟩,⟨112,12,54,8⟩,⟨113,17,55,8⟩,⟨113,23,56,32⟩,⟨113,37,58,8⟩,⟨115,6,53,128⟩]

def thresholds12_528 : List Threshold := [⟨115,11,54,64⟩,⟨115,29,57,16⟩,⟨116,16,55,16⟩,⟨116,22,56,8⟩,⟨116,46,59,16⟩,⟨117,5,53,64⟩]

def thresholds12_534 : List Threshold := [⟨117,10,54,8⟩,⟨118,36,58,2⟩,⟨119,4,53,64⟩,⟨119,15,55,32⟩,⟨119,28,57,16⟩,⟨120,9,54,64⟩]

def thresholds12_540 : List Threshold := [⟨120,21,56,64⟩,⟨121,3,53,64⟩,⟨122,8,54,32⟩,⟨122,14,55,64⟩,⟨122,45,59,8⟩,⟨123,20,56,32⟩]

def thresholds12_546 : List Threshold := [⟨123,27,57,16⟩,⟨123,35,58,2⟩,⟨124,7,54,16⟩,⟨124,13,55,8⟩,⟨126,6,54,4⟩,⟨126,19,56,32⟩]

def thresholds12_552 : List Threshold := [⟨127,12,55,64⟩,⟨127,26,57,32⟩,⟨128,34,58,8⟩,⟨128,44,59,16⟩,⟨129,5,54,128⟩,⟨129,11,55,16⟩]

def thresholds12_558 : List Threshold := [⟨129,18,56,32⟩,⟨130,25,57,8⟩,⟨131,4,54,128⟩,⟨132,10,55,64⟩,⟨132,17,56,64⟩,⟨132,33,58,2⟩]

def thresholds12_564 : List Threshold := [⟨133,3,54,128⟩,⟨133,43,59,2⟩,⟨134,9,55,32⟩,⟨134,16,56,8⟩,⟨134,24,57,32⟩,⟨134,56,60,8⟩]

def thresholds12_570 : List Threshold := [⟨136,8,55,32⟩,⟨137,15,56,32⟩,⟨137,23,57,32⟩,⟨137,32,58,32⟩,⟨138,7,55,8⟩,⟨139,14,56,1⟩]

def thresholds12_576 : List Threshold := [⟨139,42,59,16⟩]

def band12 : List Threshold :=
  thresholds12_0 ++
  thresholds12_6 ++
  thresholds12_12 ++
  thresholds12_18 ++
  thresholds12_24 ++
  thresholds12_30 ++
  thresholds12_36 ++
  thresholds12_42 ++
  thresholds12_48 ++
  thresholds12_54 ++
  thresholds12_60 ++
  thresholds12_66 ++
  thresholds12_72 ++
  thresholds12_78 ++
  thresholds12_84 ++
  thresholds12_90 ++
  thresholds12_96 ++
  thresholds12_102 ++
  thresholds12_108 ++
  thresholds12_114 ++
  thresholds12_120 ++
  thresholds12_126 ++
  thresholds12_132 ++
  thresholds12_138 ++
  thresholds12_144 ++
  thresholds12_150 ++
  thresholds12_156 ++
  thresholds12_162 ++
  thresholds12_168 ++
  thresholds12_174 ++
  thresholds12_180 ++
  thresholds12_186 ++
  thresholds12_192 ++
  thresholds12_198 ++
  thresholds12_204 ++
  thresholds12_210 ++
  thresholds12_216 ++
  thresholds12_222 ++
  thresholds12_228 ++
  thresholds12_234 ++
  thresholds12_240 ++
  thresholds12_246 ++
  thresholds12_252 ++
  thresholds12_258 ++
  thresholds12_264 ++
  thresholds12_270 ++
  thresholds12_276 ++
  thresholds12_282 ++
  thresholds12_288 ++
  thresholds12_294 ++
  thresholds12_300 ++
  thresholds12_306 ++
  thresholds12_312 ++
  thresholds12_318 ++
  thresholds12_324 ++
  thresholds12_330 ++
  thresholds12_336 ++
  thresholds12_342 ++
  thresholds12_348 ++
  thresholds12_354 ++
  thresholds12_360 ++
  thresholds12_366 ++
  thresholds12_372 ++
  thresholds12_378 ++
  thresholds12_384 ++
  thresholds12_390 ++
  thresholds12_396 ++
  thresholds12_402 ++
  thresholds12_408 ++
  thresholds12_414 ++
  thresholds12_420 ++
  thresholds12_426 ++
  thresholds12_432 ++
  thresholds12_438 ++
  thresholds12_444 ++
  thresholds12_450 ++
  thresholds12_456 ++
  thresholds12_462 ++
  thresholds12_468 ++
  thresholds12_474 ++
  thresholds12_480 ++
  thresholds12_486 ++
  thresholds12_492 ++
  thresholds12_498 ++
  thresholds12_504 ++
  thresholds12_510 ++
  thresholds12_516 ++
  thresholds12_522 ++
  thresholds12_528 ++
  thresholds12_534 ++
  thresholds12_540 ++
  thresholds12_546 ++
  thresholds12_552 ++
  thresholds12_558 ++
  thresholds12_564 ++
  thresholds12_570 ++
  thresholds12_576

end Height2307Orders
end Pack_Z6970H2307OrderData12

section Pack_Z6970H2307OrderData13

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

namespace Height2307Orders

def thresholds13_0 : List Threshold := [⟨1,5,9,512⟩,⟨1,6,16,512⟩,⟨1,7,22,512⟩,⟨1,8,27,512⟩,⟨1,9,30,512⟩,⟨1,10,33,512⟩]

def thresholds13_6 : List Threshold := [⟨1,11,36,512⟩,⟨1,12,38,512⟩,⟨1,13,40,512⟩,⟨1,14,42,512⟩,⟨1,15,43,512⟩,⟨1,16,44,512⟩]

def thresholds13_12 : List Threshold := [⟨1,17,46,32⟩,⟨1,18,47,64⟩,⟨1,20,48,512⟩,⟨1,21,49,512⟩,⟨1,22,50,512⟩,⟨1,24,51,512⟩]

def thresholds13_18 : List Threshold := [⟨1,25,52,16⟩,⟨1,28,53,512⟩,⟨1,30,54,512⟩,⟨1,33,55,512⟩,⟨1,36,56,128⟩,⟨1,40,57,32⟩]

def thresholds13_24 : List Threshold := [⟨1,46,58,256⟩,⟨1,52,59,8⟩,⟨2,5,10,512⟩,⟨2,6,17,512⟩,⟨2,7,23,512⟩,⟨2,9,31,512⟩]

def thresholds13_30 : List Threshold := [⟨2,10,34,512⟩,⟨2,16,45,32⟩,⟨2,19,48,64⟩,⟨2,27,53,32⟩,⟨3,5,11,512⟩,⟨3,6,18,512⟩]

def thresholds13_36 : List Threshold := [⟨3,8,28,256⟩,⟨3,11,37,8⟩,⟨3,12,39,256⟩,⟨3,23,51,1⟩,⟨3,45,58,8⟩,⟨4,4,2,512⟩]

def thresholds13_42 : List Threshold := [⟨4,5,12,256⟩,⟨4,7,24,512⟩,⟨4,13,41,128⟩,⟨4,15,44,32⟩,⟨4,20,49,32⟩,⟨5,4,4,512⟩]

def thresholds13_48 : List Threshold := [⟨5,5,13,128⟩,⟨5,6,19,512⟩,⟨5,9,32,512⟩,⟨5,10,35,256⟩,⟨5,32,55,32⟩,⟨6,4,5,512⟩]

def thresholds13_54 : List Threshold := [⟨6,6,20,512⟩,⟨6,7,25,512⟩,⟨6,8,29,512⟩,⟨6,29,54,16⟩,⟨7,4,6,512⟩,⟨7,5,14,512⟩]

def thresholds13_60 : List Threshold := [⟨7,6,21,64⟩,⟨7,14,43,128⟩,⟨8,4,8,512⟩,⟨8,5,15,512⟩,⟨8,7,26,512⟩,⟨8,8,30,512⟩]

def thresholds13_66 : List Threshold := [⟨8,9,33,512⟩,⟨8,11,38,512⟩,⟨8,12,40,128⟩,⟨8,21,50,64⟩,⟨9,4,9,512⟩,⟨9,5,16,512⟩]

def thresholds13_72 : List Threshold := [⟨9,6,22,512⟩,⟨9,10,36,512⟩,⟨9,35,56,16⟩,⟨10,4,10,512⟩,⟨10,5,17,512⟩,⟨10,6,23,64⟩]

def thresholds13_78 : List Threshold := [⟨10,7,27,512⟩,⟨10,13,42,256⟩,⟨11,3,3,512⟩,⟨11,4,11,512⟩,⟨11,5,18,512⟩,⟨11,8,31,512⟩]

def thresholds13_84 : List Threshold := [⟨11,9,34,512⟩,⟨11,16,46,64⟩,⟨11,17,47,128⟩,⟨11,24,52,8⟩,⟨11,39,57,16⟩,⟨11,51,59,2⟩]

def thresholds13_90 : List Threshold := [⟨12,3,4,512⟩,⟨12,4,12,512⟩,⟨12,5,19,512⟩,⟨12,6,24,512⟩,⟨12,7,28,512⟩,⟨12,10,37,32⟩]

def thresholds13_96 : List Threshold := [⟨12,11,39,128⟩,⟨12,15,45,128⟩,⟨12,18,48,128⟩,⟨12,26,53,32⟩,⟨13,3,6,512⟩,⟨13,4,14,512⟩]

def thresholds13_102 : List Threshold := [⟨13,5,20,256⟩,⟨13,8,32,512⟩,⟨13,12,41,128⟩,⟨13,22,51,8⟩,⟨14,3,8,512⟩,⟨14,4,15,512⟩]

def thresholds13_108 : List Threshold := [⟨14,6,25,512⟩,⟨14,7,29,512⟩,⟨14,9,35,512⟩,⟨14,14,44,256⟩,⟨14,19,49,64⟩,⟨14,44,58,16⟩]

def thresholds13_114 : List Threshold := [⟨15,3,9,512⟩,⟨15,4,16,512⟩,⟨15,5,21,512⟩,⟨15,6,26,512⟩,⟨15,31,55,32⟩,⟨16,3,11,512⟩]

def thresholds13_120 : List Threshold := [⟨16,4,17,512⟩,⟨16,5,22,512⟩,⟨16,7,30,512⟩,⟨16,8,33,512⟩,⟨16,10,38,128⟩,⟨16,13,43,256⟩]

def thresholds13_126 : List Threshold := [⟨16,28,54,16⟩,⟨17,3,12,512⟩,⟨17,4,18,512⟩,⟨17,5,23,512⟩,⟨17,6,27,512⟩,⟨17,9,36,512⟩]

def thresholds13_132 : List Threshold := [⟨17,11,40,512⟩,⟨17,20,50,8⟩,⟨18,3,14,512⟩,⟨18,4,19,512⟩,⟨18,5,24,512⟩,⟨18,6,28,64⟩]

def thresholds13_138 : List Threshold := [⟨18,7,31,512⟩,⟨18,8,34,256⟩,⟨18,12,42,64⟩,⟨19,3,15,512⟩,⟨19,4,20,512⟩,⟨19,34,56,16⟩]

def thresholds13_144 : List Threshold := [⟨20,3,17,256⟩,⟨20,4,21,512⟩,⟨20,5,25,512⟩,⟨20,6,29,512⟩,⟨20,7,32,512⟩,⟨20,9,37,512⟩]

def thresholds13_150 : List Threshold := [⟨20,10,39,256⟩,⟨20,14,45,4⟩,⟨20,15,46,128⟩,⟨20,16,47,128⟩,⟨21,3,18,512⟩,⟨21,4,22,512⟩]

def thresholds13_156 : List Threshold := [⟨21,5,26,512⟩,⟨21,8,35,512⟩,⟨21,11,41,256⟩,⟨21,17,48,128⟩,⟨21,23,52,64⟩,⟨21,38,57,16⟩]

def thresholds13_162 : List Threshold := [⟨22,3,19,512⟩,⟨22,4,23,512⟩,⟨22,5,27,512⟩,⟨22,6,30,512⟩,⟨22,7,33,512⟩,⟨22,13,44,256⟩]

def thresholds13_168 : List Threshold := [⟨22,25,53,64⟩,⟨22,50,59,16⟩,⟨23,3,20,512⟩,⟨23,4,24,512⟩,⟨23,8,36,8⟩,⟨23,9,38,128⟩]

def thresholds13_174 : List Threshold := [⟨23,18,49,128⟩,⟨23,21,51,128⟩,⟨24,3,21,512⟩,⟨24,4,25,512⟩,⟨24,5,28,512⟩,⟨24,6,31,512⟩]

def thresholds13_180 : List Threshold := [⟨24,7,34,256⟩,⟨24,10,40,512⟩,⟨24,12,43,512⟩,⟨24,30,55,8⟩,⟨24,43,58,16⟩,⟨25,3,23,128⟩]

def thresholds13_186 : List Threshold := [⟨25,4,26,512⟩,⟨25,5,29,512⟩,⟨25,6,32,128⟩,⟨25,27,54,4⟩,⟨26,3,24,256⟩,⟨26,4,27,512⟩]

def thresholds13_192 : List Threshold := [⟨26,5,30,128⟩,⟨26,8,37,256⟩,⟨26,11,42,512⟩,⟨26,19,50,32⟩,⟨27,3,25,256⟩,⟨27,4,28,64⟩]

def thresholds13_198 : List Threshold := [⟨27,6,33,512⟩,⟨27,7,35,512⟩,⟨27,9,39,512⟩,⟨27,14,46,2⟩,⟨28,3,26,256⟩,⟨28,5,31,512⟩]

def thresholds13_204 : List Threshold := [⟨28,10,41,512⟩,⟨28,13,45,128⟩,⟨28,15,47,256⟩,⟨28,33,56,1⟩,⟨29,3,27,64⟩,⟨29,4,29,512⟩]

def thresholds13_210 : List Threshold := [⟨29,5,32,32⟩,⟨29,6,34,512⟩,⟨29,7,36,512⟩,⟨29,8,38,512⟩,⟨29,12,44,128⟩,⟨29,16,48,128⟩]

def thresholds13_216 : List Threshold := [⟨29,22,52,1⟩,⟨30,4,30,512⟩,⟨30,9,40,512⟩,⟨30,11,43,64⟩,⟨30,24,53,8⟩,⟨31,3,28,512⟩]

def thresholds13_222 : List Threshold := [⟨31,4,31,256⟩,⟨31,5,33,512⟩,⟨31,6,35,512⟩,⟨31,7,37,512⟩,⟨31,17,49,128⟩,⟨31,20,51,64⟩]

def thresholds13_228 : List Threshold := [⟨31,37,57,32⟩,⟨32,3,29,512⟩,⟨32,8,39,512⟩,⟨32,10,42,512⟩,⟨32,49,59,16⟩,⟨33,3,30,512⟩]

def thresholds13_234 : List Threshold := [⟨33,4,32,512⟩,⟨33,5,34,512⟩,⟨33,6,36,512⟩,⟨33,9,41,128⟩,⟨33,29,55,8⟩,⟨33,42,58,4⟩]

def thresholds13_240 : List Threshold := [⟨34,3,31,512⟩,⟨34,4,33,256⟩,⟨34,7,38,512⟩,⟨34,12,45,16⟩,⟨34,13,46,64⟩,⟨34,18,50,64⟩]

def thresholds13_246 : List Threshold := [⟨34,26,54,16⟩,⟨35,5,35,512⟩,⟨35,6,37,512⟩,⟨35,8,40,512⟩,⟨35,11,44,128⟩,⟨35,14,47,256⟩]

def thresholds13_252 : List Threshold := [⟨36,3,32,512⟩,⟨36,4,34,512⟩,⟨36,5,36,128⟩,⟨36,7,39,512⟩,⟨36,10,43,512⟩,⟨36,15,48,128⟩]

def thresholds13_258 : List Threshold := [⟨37,3,33,512⟩,⟨37,6,38,256⟩,⟨37,9,42,512⟩,⟨37,21,52,8⟩,⟨37,32,56,4⟩,⟨38,4,35,512⟩]

def thresholds13_264 : List Threshold := [⟨38,5,37,128⟩,⟨38,8,41,512⟩,⟨38,16,49,128⟩,⟨38,19,51,4⟩,⟨38,23,53,4⟩,⟨39,3,34,512⟩]

def thresholds13_270 : List Threshold := [⟨39,4,36,128⟩,⟨39,7,40,512⟩,⟨40,3,35,256⟩,⟨40,5,38,32⟩,⟨40,6,39,512⟩,⟨40,9,43,32⟩]

def thresholds13_276 : List Threshold := [⟨40,10,44,256⟩,⟨40,11,45,256⟩,⟨40,12,46,128⟩,⟨40,36,57,32⟩,⟨41,4,37,256⟩,⟨41,7,41,16⟩]

def thresholds13_282 : List Threshold := [⟨41,8,42,512⟩,⟨41,13,47,256⟩,⟨41,17,50,64⟩,⟨41,48,59,8⟩,⟨42,3,36,512⟩,⟨42,6,40,512⟩]

def thresholds13_288 : List Threshold := [⟨42,14,48,128⟩,⟨42,25,54,16⟩,⟨42,28,55,32⟩,⟨43,4,38,256⟩,⟨43,5,39,512⟩,⟨43,41,58,16⟩]

def thresholds13_294 : List Threshold := [⟨44,3,37,512⟩,⟨44,7,42,32⟩,⟨44,8,43,128⟩,⟨44,9,44,128⟩,⟨44,10,45,32⟩,⟨44,15,49,128⟩]

def thresholds13_300 : List Threshold := [⟨45,4,39,64⟩,⟨45,5,40,512⟩,⟨45,6,41,512⟩,⟨45,11,46,256⟩,⟨45,18,51,32⟩,⟨45,20,52,64⟩]

def thresholds13_306 : List Threshold := [⟨46,3,38,512⟩,⟨46,12,47,256⟩,⟨46,22,53,64⟩,⟨46,31,56,32⟩,⟨47,6,42,2⟩,⟨47,13,48,64⟩]

def thresholds13_312 : List Threshold := [⟨47,16,50,64⟩,⟨48,3,39,512⟩,⟨48,4,40,512⟩,⟨48,5,41,512⟩,⟨48,7,43,512⟩,⟨48,8,44,512⟩]

def thresholds13_318 : List Threshold := [⟨48,9,45,128⟩,⟨48,35,57,8⟩,⟨49,10,46,256⟩,⟨49,14,49,32⟩,⟨49,27,55,2⟩,⟨50,3,40,256⟩]

def thresholds13_324 : List Threshold := [⟨50,4,41,256⟩,⟨50,5,42,128⟩,⟨50,11,47,128⟩,⟨50,24,54,64⟩,⟨50,47,59,4⟩,⟨51,6,43,512⟩]

def thresholds13_330 : List Threshold := [⟨51,7,44,512⟩,⟨51,17,51,32⟩,⟨51,19,52,32⟩,⟨51,40,58,8⟩,⟨52,8,45,512⟩,⟨52,9,46,8⟩]

def thresholds13_336 : List Threshold := [⟨52,12,48,256⟩,⟨52,15,50,32⟩,⟨52,56,60,8⟩,⟨53,3,41,512⟩,⟨53,4,42,512⟩,⟨53,5,43,128⟩]

def thresholds13_342 : List Threshold := [⟨53,21,53,64⟩,⟨54,6,44,512⟩,⟨54,10,47,256⟩,⟨54,13,49,128⟩,⟨54,30,56,32⟩,⟨55,3,42,256⟩]

def thresholds13_348 : List Threshold := [⟨55,7,45,512⟩,⟨55,11,48,1⟩,⟨56,4,43,512⟩,⟨56,5,44,32⟩,⟨56,8,46,512⟩,⟨56,16,51,8⟩]

def thresholds13_354 : List Threshold := [⟨56,23,54,8⟩,⟨56,34,57,8⟩,⟨57,6,45,64⟩,⟨57,9,47,128⟩,⟨57,14,50,128⟩,⟨57,18,52,64⟩]

def thresholds13_360 : List Threshold := [⟨57,26,55,64⟩,⟨58,3,43,256⟩,⟨58,12,49,128⟩,⟨59,4,44,512⟩,⟨59,7,46,512⟩,⟨59,10,48,128⟩]

def thresholds13_366 : List Threshold := [⟨59,20,53,128⟩,⟨59,46,59,8⟩,⟨60,5,45,512⟩,⟨60,8,47,128⟩,⟨60,39,58,32⟩,⟨61,3,44,256⟩]

def thresholds13_372 : List Threshold := [⟨61,6,46,128⟩,⟨61,11,49,16⟩,⟨61,13,50,128⟩,⟨61,15,51,64⟩,⟨61,29,56,32⟩,⟨61,55,60,8⟩]

def thresholds13_378 : List Threshold := [⟨62,4,45,64⟩,⟨62,9,48,128⟩,⟨62,17,52,128⟩,⟨63,7,47,256⟩,⟨63,22,54,64⟩,⟨63,25,55,16⟩]

def thresholds13_384 : List Threshold := [⟨64,5,46,512⟩,⟨64,19,53,64⟩,⟨64,33,57,16⟩,⟨65,3,45,512⟩,⟨65,6,47,4⟩,⟨65,8,48,128⟩]

def thresholds13_390 : List Threshold := [⟨65,10,49,256⟩,⟨65,12,50,256⟩,⟨65,14,51,64⟩,⟨66,4,46,256⟩,⟨66,16,52,32⟩,⟨67,38,58,4⟩]

def thresholds13_396 : List Threshold := [⟨67,45,59,4⟩,⟨68,3,46,64⟩,⟨68,5,47,256⟩,⟨68,7,48,512⟩,⟨68,9,49,256⟩,⟨68,11,50,128⟩]

def thresholds13_402 : List Threshold := [⟨68,21,54,32⟩,⟨68,28,56,32⟩,⟨69,13,51,256⟩,⟨69,18,53,128⟩,⟨69,24,55,16⟩,⟨70,4,47,64⟩]

def thresholds13_408 : List Threshold := [⟨70,6,48,64⟩,⟨70,8,49,32⟩,⟨70,15,52,32⟩,⟨70,54,60,16⟩,⟨71,10,50,128⟩,⟨71,32,57,16⟩]

def thresholds13_414 : List Threshold := [⟨72,3,47,16⟩,⟨72,12,51,128⟩,⟨73,5,48,512⟩,⟨73,7,49,128⟩,⟨73,17,53,64⟩,⟨73,20,54,64⟩]

def thresholds13_420 : List Threshold := [⟨74,9,50,256⟩,⟨74,14,52,128⟩,⟨74,27,56,32⟩,⟨75,4,48,256⟩,⟨75,6,49,16⟩,⟨75,11,51,64⟩]

def thresholds13_426 : List Threshold := [⟨75,23,55,64⟩,⟨75,37,58,16⟩,⟨75,44,59,8⟩,⟨76,8,50,16⟩,⟨77,3,48,256⟩,⟨77,13,52,64⟩]

def thresholds13_432 : List Threshold := [⟨77,16,53,128⟩,⟨77,19,54,16⟩,⟨77,31,57,2⟩,⟨78,5,49,256⟩,⟨78,10,51,128⟩,⟨78,53,60,8⟩]

def thresholds13_438 : List Threshold := [⟨79,7,50,128⟩,⟨80,4,49,128⟩,⟨80,12,52,64⟩,⟨80,15,53,32⟩,⟨80,22,55,64⟩,⟨80,26,56,64⟩]

def thresholds13_444 : List Threshold := [⟨81,6,50,32⟩,⟨81,9,51,256⟩,⟨81,18,54,16⟩,⟨82,3,49,128⟩,⟨82,36,58,32⟩,⟨83,8,51,64⟩]

def thresholds13_450 : List Threshold := [⟨83,11,52,64⟩,⟨83,43,59,16⟩,⟨84,5,50,256⟩,⟨84,14,53,128⟩,⟨84,21,55,32⟩,⟨84,30,57,32⟩]

def thresholds13_456 : List Threshold := [⟨85,17,54,64⟩,⟨85,25,56,64⟩,⟨86,4,50,256⟩,⟨86,7,51,256⟩,⟨86,10,52,128⟩,⟨86,52,60,8⟩]

def thresholds13_462 : List Threshold := [⟨87,13,53,128⟩,⟨88,3,50,256⟩,⟨88,6,51,128⟩,⟨88,9,52,16⟩,⟨88,16,54,16⟩,⟨88,20,55,32⟩]

def thresholds13_468 : List Threshold := [⟨88,35,58,8⟩,⟨89,12,53,8⟩,⟨89,24,56,8⟩,⟨89,29,57,16⟩,⟨90,5,51,64⟩,⟨90,42,59,16⟩]

def thresholds13_474 : List Threshold := [⟨91,8,52,128⟩,⟨92,4,51,32⟩,⟨92,11,53,32⟩,⟨92,15,54,128⟩,⟨92,19,55,64⟩,⟨93,7,52,64⟩]

def thresholds13_480 : List Threshold := [⟨94,3,51,32⟩,⟨94,23,56,64⟩,⟨94,28,57,8⟩,⟨94,34,58,8⟩,⟨94,51,60,16⟩,⟨95,6,52,8⟩]

def thresholds13_486 : List Threshold := [⟨95,10,53,128⟩,⟨95,14,54,128⟩,⟨95,18,55,32⟩,⟨97,9,53,32⟩,⟨97,13,54,16⟩,⟨97,41,59,16⟩]

def thresholds13_492 : List Threshold := [⟨98,5,52,256⟩,⟨98,17,55,4⟩,⟨98,22,56,64⟩,⟨99,27,57,32⟩,⟨100,4,52,128⟩,⟨100,8,53,128⟩]

def thresholds13_498 : List Threshold := [⟨100,12,54,64⟩,⟨100,33,58,16⟩,⟨101,21,56,16⟩,⟨101,50,60,8⟩,⟨102,3,52,128⟩,⟨102,7,53,128⟩]

def thresholds13_504 : List Threshold := [⟨102,16,55,128⟩,⟨103,11,54,128⟩,⟨103,26,57,8⟩,⟨103,40,59,16⟩,⟨104,6,53,64⟩,⟨104,15,55,8⟩]

def thresholds13_510 : List Threshold := [⟨105,10,54,32⟩,⟨105,20,56,64⟩,⟨105,32,58,16⟩,⟨106,5,53,32⟩,⟨107,14,55,32⟩,⟨107,25,57,8⟩]

def thresholds13_516 : List Threshold := [⟨108,4,53,16⟩,⟨108,9,54,128⟩,⟨108,19,56,32⟩,⟨108,49,60,8⟩,⟨109,39,59,16⟩,⟨110,3,53,16⟩]

def thresholds13_522 : List Threshold := [⟨110,8,54,64⟩,⟨110,13,55,64⟩,⟨110,31,58,32⟩,⟨111,18,56,32⟩,⟨111,24,57,16⟩,⟨112,7,54,64⟩]

def thresholds13_528 : List Threshold := [⟨112,12,55,4⟩,⟨114,6,54,32⟩,⟨114,17,56,32⟩,⟨114,30,58,8⟩,⟨114,38,59,1⟩,⟨115,11,55,64⟩]

def thresholds13_534 : List Threshold := [⟨115,23,57,64⟩,⟨115,48,60,16⟩,⟨116,5,54,16⟩,⟨117,10,55,16⟩,⟨117,16,56,64⟩,⟨118,4,54,16⟩]

def thresholds13_540 : List Threshold := [⟨118,22,57,32⟩,⟨118,29,58,4⟩,⟨120,3,54,16⟩,⟨120,9,55,128⟩,⟨120,15,56,64⟩,⟨120,37,59,16⟩]

def thresholds13_546 : List Threshold := [⟨121,21,57,16⟩,⟨121,47,60,8⟩,⟨122,8,55,64⟩,⟨122,14,56,16⟩,⟨122,28,58,8⟩,⟨124,7,55,32⟩]

def thresholds13_552 : List Threshold := [⟨124,20,57,16⟩,⟨125,13,56,64⟩,⟨125,36,59,32⟩,⟨126,6,55,32⟩,⟨126,27,58,16⟩,⟨127,12,56,32⟩]

def thresholds13_558 : List Threshold := [⟨127,19,57,16⟩,⟨127,46,60,16⟩,⟨128,5,55,32⟩,⟨129,35,59,16⟩,⟨130,4,55,32⟩,⟨130,11,56,64⟩]

def thresholds13_564 : List Threshold := [⟨130,18,57,32⟩,⟨130,26,58,32⟩,⟨132,3,55,32⟩,⟨132,10,56,64⟩,⟨132,45,60,1⟩,⟨133,17,57,64⟩]

def thresholds13_570 : List Threshold := [⟨133,25,58,32⟩,⟨133,34,59,4⟩,⟨134,9,56,32⟩,⟨135,16,57,8⟩,⟨136,8,56,16⟩,⟨136,24,58,16⟩]

def thresholds13_576 : List Threshold := [⟨137,33,59,4⟩,⟨138,7,56,8⟩,⟨138,15,57,32⟩,⟨138,44,60,16⟩]

def band13 : List Threshold :=
  thresholds13_0 ++
  thresholds13_6 ++
  thresholds13_12 ++
  thresholds13_18 ++
  thresholds13_24 ++
  thresholds13_30 ++
  thresholds13_36 ++
  thresholds13_42 ++
  thresholds13_48 ++
  thresholds13_54 ++
  thresholds13_60 ++
  thresholds13_66 ++
  thresholds13_72 ++
  thresholds13_78 ++
  thresholds13_84 ++
  thresholds13_90 ++
  thresholds13_96 ++
  thresholds13_102 ++
  thresholds13_108 ++
  thresholds13_114 ++
  thresholds13_120 ++
  thresholds13_126 ++
  thresholds13_132 ++
  thresholds13_138 ++
  thresholds13_144 ++
  thresholds13_150 ++
  thresholds13_156 ++
  thresholds13_162 ++
  thresholds13_168 ++
  thresholds13_174 ++
  thresholds13_180 ++
  thresholds13_186 ++
  thresholds13_192 ++
  thresholds13_198 ++
  thresholds13_204 ++
  thresholds13_210 ++
  thresholds13_216 ++
  thresholds13_222 ++
  thresholds13_228 ++
  thresholds13_234 ++
  thresholds13_240 ++
  thresholds13_246 ++
  thresholds13_252 ++
  thresholds13_258 ++
  thresholds13_264 ++
  thresholds13_270 ++
  thresholds13_276 ++
  thresholds13_282 ++
  thresholds13_288 ++
  thresholds13_294 ++
  thresholds13_300 ++
  thresholds13_306 ++
  thresholds13_312 ++
  thresholds13_318 ++
  thresholds13_324 ++
  thresholds13_330 ++
  thresholds13_336 ++
  thresholds13_342 ++
  thresholds13_348 ++
  thresholds13_354 ++
  thresholds13_360 ++
  thresholds13_366 ++
  thresholds13_372 ++
  thresholds13_378 ++
  thresholds13_384 ++
  thresholds13_390 ++
  thresholds13_396 ++
  thresholds13_402 ++
  thresholds13_408 ++
  thresholds13_414 ++
  thresholds13_420 ++
  thresholds13_426 ++
  thresholds13_432 ++
  thresholds13_438 ++
  thresholds13_444 ++
  thresholds13_450 ++
  thresholds13_456 ++
  thresholds13_462 ++
  thresholds13_468 ++
  thresholds13_474 ++
  thresholds13_480 ++
  thresholds13_486 ++
  thresholds13_492 ++
  thresholds13_498 ++
  thresholds13_504 ++
  thresholds13_510 ++
  thresholds13_516 ++
  thresholds13_522 ++
  thresholds13_528 ++
  thresholds13_534 ++
  thresholds13_540 ++
  thresholds13_546 ++
  thresholds13_552 ++
  thresholds13_558 ++
  thresholds13_564 ++
  thresholds13_570 ++
  thresholds13_576

end Height2307Orders
end Pack_Z6970H2307OrderData13

section Pack_Z6970H2307OrderData14

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

namespace Height2307Orders

def thresholds14_0 : List Threshold := [⟨1,5,5,512⟩,⟨1,6,13,512⟩,⟨1,7,19,512⟩,⟨1,8,24,512⟩,⟨1,9,28,512⟩,⟨1,10,31,512⟩]

def thresholds14_6 : List Threshold := [⟨1,11,34,512⟩,⟨1,12,36,512⟩,⟨1,13,38,512⟩,⟨1,14,40,512⟩,⟨1,15,41,512⟩,⟨1,16,43,512⟩]

def thresholds14_12 : List Threshold := [⟨1,17,44,512⟩,⟨1,18,45,512⟩,⟨1,19,46,512⟩,⟨1,20,47,512⟩,⟨1,21,48,512⟩,⟨1,23,49,512⟩]

def thresholds14_18 : List Threshold := [⟨1,24,50,512⟩,⟨1,26,51,512⟩,⟨1,28,52,512⟩,⟨1,30,53,512⟩,⟨1,33,54,512⟩,⟨1,36,55,512⟩]

def thresholds14_24 : List Threshold := [⟨1,40,56,512⟩,⟨1,45,57,512⟩,⟨1,51,58,256⟩,⟨2,5,6,512⟩,⟨2,6,14,512⟩,⟨2,7,20,512⟩]

def thresholds14_30 : List Threshold := [⟨2,8,25,32⟩,⟨2,15,42,256⟩,⟨2,22,49,16⟩,⟨3,5,7,512⟩,⟨3,6,15,512⟩,⟨3,7,21,16⟩]

def thresholds14_36 : List Threshold := [⟨3,9,29,512⟩,⟨3,10,32,512⟩,⟨3,12,37,512⟩,⟨3,13,39,256⟩,⟨4,5,9,512⟩,⟨4,6,16,512⟩]

def thresholds14_42 : List Threshold := [⟨4,8,26,256⟩,⟨4,11,35,512⟩,⟨4,44,57,8⟩,⟨5,5,10,512⟩,⟨5,6,17,256⟩,⟨5,7,22,512⟩]

def thresholds14_48 : List Threshold := [⟨5,9,30,512⟩,⟨5,10,33,128⟩,⟨5,14,41,512⟩,⟨5,18,46,4⟩,⟨5,25,51,128⟩,⟨5,27,52,128⟩]

def thresholds14_54 : List Threshold := [⟨5,32,54,64⟩,⟨5,50,58,8⟩,⟨6,4,3,512⟩,⟨6,5,11,512⟩,⟨6,7,23,128⟩,⟨6,8,27,512⟩]

def thresholds14_60 : List Threshold := [⟨6,17,45,512⟩,⟨6,19,47,64⟩,⟨6,39,56,32⟩,⟨7,4,4,512⟩,⟨7,5,12,512⟩,⟨7,6,18,512⟩]

def thresholds14_66 : List Threshold := [⟨7,9,31,4⟩,⟨7,11,36,512⟩,⟨7,12,38,512⟩,⟨7,16,44,512⟩,⟨7,23,50,128⟩,⟨7,29,53,16⟩]

def thresholds14_72 : List Threshold := [⟨7,35,55,64⟩,⟨8,4,6,512⟩,⟨8,5,13,512⟩,⟨8,6,19,512⟩,⟨8,7,24,512⟩,⟨8,8,28,512⟩]

def thresholds14_78 : List Threshold := [⟨8,10,34,512⟩,⟨8,13,40,512⟩,⟨8,15,43,128⟩,⟨8,20,48,128⟩,⟨9,4,8,512⟩,⟨9,5,15,256⟩]

def thresholds14_84 : List Threshold := [⟨9,6,20,512⟩,⟨9,7,25,128⟩,⟨10,4,9,512⟩,⟨10,5,16,512⟩,⟨10,6,21,512⟩,⟨10,8,29,512⟩]

def thresholds14_90 : List Threshold := [⟨10,9,32,512⟩,⟨10,11,37,64⟩,⟨10,14,42,256⟩,⟨11,3,4,512⟩,⟨11,4,11,512⟩,⟨11,5,17,512⟩]

def thresholds14_96 : List Threshold := [⟨11,6,22,512⟩,⟨11,7,26,512⟩,⟨11,10,35,512⟩,⟨11,12,39,512⟩,⟨11,21,49,128⟩,⟨12,3,6,512⟩]

def thresholds14_102 : List Threshold := [⟨12,4,12,512⟩,⟨12,5,18,512⟩,⟨12,6,23,512⟩,⟨12,7,27,64⟩,⟨12,8,30,512⟩,⟨12,9,33,512⟩]

def thresholds14_108 : List Threshold := [⟨12,13,41,64⟩,⟨13,3,8,512⟩,⟨13,4,14,512⟩,⟨13,5,19,512⟩,⟨13,16,45,16⟩,⟨13,17,46,32⟩]

def thresholds14_114 : List Threshold := [⟨13,24,51,64⟩,⟨13,26,52,64⟩,⟨13,31,54,16⟩,⟨13,43,57,16⟩,⟨14,3,10,512⟩,⟨14,4,15,512⟩]

def thresholds14_120 : List Threshold := [⟨14,5,20,512⟩,⟨14,6,24,512⟩,⟨14,7,28,512⟩,⟨14,8,31,512⟩,⟨14,10,36,512⟩,⟨14,11,38,512⟩]

def thresholds14_126 : List Threshold := [⟨14,15,44,128⟩,⟨14,18,47,128⟩,⟨14,49,58,16⟩,⟨14,57,59,8⟩,⟨15,3,12,512⟩,⟨15,4,17,512⟩]

def thresholds14_132 : List Threshold := [⟨15,5,21,512⟩,⟨15,6,25,512⟩,⟨15,9,34,512⟩,⟨15,12,40,512⟩,⟨15,14,43,32⟩,⟨15,22,50,128⟩]

def thresholds14_138 : List Threshold := [⟨15,34,55,16⟩,⟨15,38,56,64⟩,⟨16,3,14,64⟩,⟨16,4,18,512⟩,⟨16,5,22,512⟩,⟨16,6,26,512⟩]

def thresholds14_144 : List Threshold := [⟨16,7,29,512⟩,⟨16,8,32,512⟩,⟨16,19,48,256⟩,⟨16,28,53,128⟩,⟨17,3,15,512⟩,⟨17,4,20,32⟩]

def thresholds14_150 : List Threshold := [⟨17,5,23,512⟩,⟨17,6,27,512⟩,⟨17,7,30,512⟩,⟨17,9,35,512⟩,⟨17,10,37,512⟩,⟨17,11,39,128⟩]

def thresholds14_156 : List Threshold := [⟨17,13,42,256⟩,⟨18,3,17,512⟩,⟨18,4,21,512⟩,⟨18,5,24,512⟩,⟨18,6,28,16⟩,⟨18,8,33,512⟩]

def thresholds14_162 : List Threshold := [⟨18,20,49,16⟩,⟨19,3,18,512⟩,⟨19,4,22,512⟩,⟨19,5,25,512⟩,⟨19,7,31,512⟩,⟨19,9,36,16⟩]

def thresholds14_168 : List Threshold := [⟨19,12,41,512⟩,⟨20,3,20,512⟩,⟨20,4,23,512⟩,⟨20,5,26,512⟩,⟨20,6,29,512⟩,⟨20,7,32,128⟩]

def thresholds14_174 : List Threshold := [⟨20,8,34,512⟩,⟨20,10,38,512⟩,⟨20,15,45,64⟩,⟨20,16,46,32⟩,⟨21,3,21,512⟩,⟨21,4,24,512⟩]

def thresholds14_180 : List Threshold := [⟨21,5,27,512⟩,⟨21,6,30,512⟩,⟨21,11,40,512⟩,⟨21,14,44,512⟩,⟨21,17,47,128⟩,⟨21,23,51,128⟩]

def thresholds14_186 : List Threshold := [⟨21,25,52,128⟩,⟨21,30,54,16⟩,⟨22,3,22,512⟩,⟨22,4,25,512⟩,⟨22,5,28,512⟩,⟨22,7,33,512⟩]

def thresholds14_192 : List Threshold := [⟨22,8,35,512⟩,⟨22,9,37,512⟩,⟨22,13,43,512⟩,⟨22,21,50,32⟩,⟨22,42,57,32⟩,⟨23,3,24,16⟩]

def thresholds14_198 : List Threshold := [⟨23,4,26,512⟩,⟨23,5,29,512⟩,⟨23,6,31,512⟩,⟨23,10,39,512⟩,⟨23,12,42,512⟩,⟨23,18,48,256⟩]

def thresholds14_204 : List Threshold := [⟨23,27,53,16⟩,⟨23,33,55,16⟩,⟨23,37,56,32⟩,⟨23,48,58,32⟩,⟨23,56,59,16⟩,⟨24,3,25,512⟩]

def thresholds14_210 : List Threshold := [⟨24,4,27,512⟩,⟨24,5,30,512⟩,⟨24,6,32,512⟩,⟨24,7,34,512⟩,⟨24,8,36,512⟩,⟨24,9,38,32⟩]

def thresholds14_216 : List Threshold := [⟨24,11,41,128⟩,⟨25,3,26,512⟩,⟨25,4,28,512⟩,⟨25,6,33,32⟩,⟨25,19,49,32⟩,⟨26,3,27,512⟩]

def thresholds14_222 : List Threshold := [⟨26,4,29,512⟩,⟨26,5,31,512⟩,⟨26,7,35,512⟩,⟨26,8,37,512⟩,⟨26,10,40,512⟩,⟨26,14,45,64⟩]

def thresholds14_228 : List Threshold := [⟨27,3,28,512⟩,⟨27,4,30,512⟩,⟨27,5,32,512⟩,⟨27,6,34,512⟩,⟨27,7,36,64⟩,⟨27,9,39,512⟩]

def thresholds14_234 : List Threshold := [⟨27,12,43,256⟩,⟨27,13,44,512⟩,⟨27,15,46,512⟩,⟨27,16,47,32⟩,⟨28,3,29,512⟩,⟨28,4,31,512⟩]

def thresholds14_240 : List Threshold := [⟨28,5,33,512⟩,⟨28,8,38,512⟩,⟨28,11,42,512⟩,⟨28,22,51,128⟩,⟨28,24,52,64⟩,⟨29,3,30,512⟩]

def thresholds14_246 : List Threshold := [⟨29,4,32,32⟩,⟨29,6,35,512⟩,⟨29,7,37,128⟩,⟨29,10,41,512⟩,⟨29,17,48,256⟩,⟨29,20,50,128⟩]

def thresholds14_252 : List Threshold := [⟨29,29,54,64⟩,⟨30,5,34,512⟩,⟨30,6,36,128⟩,⟨30,9,40,512⟩,⟨30,26,53,1⟩,⟨30,41,57,32⟩]

def thresholds14_258 : List Threshold := [⟨31,3,31,512⟩,⟨31,4,33,512⟩,⟨31,5,35,256⟩,⟨31,7,38,128⟩,⟨31,8,39,512⟩,⟨31,12,44,128⟩]

def thresholds14_264 : List Threshold := [⟨31,13,45,64⟩,⟨31,18,49,8⟩,⟨31,32,55,32⟩,⟨31,36,56,64⟩,⟨31,47,58,32⟩,⟨31,55,59,8⟩]

def thresholds14_270 : List Threshold := [⟨32,3,32,512⟩,⟨32,4,34,512⟩,⟨32,6,37,512⟩,⟨32,9,41,64⟩,⟨32,10,42,512⟩,⟨32,11,43,512⟩]

def thresholds14_276 : List Threshold := [⟨32,14,46,512⟩,⟨33,3,33,512⟩,⟨33,5,36,512⟩,⟨33,8,40,512⟩,⟨33,15,47,512⟩,⟨34,3,34,128⟩]

def thresholds14_282 : List Threshold := [⟨34,4,35,512⟩,⟨34,6,38,512⟩,⟨34,7,39,512⟩,⟨34,16,48,16⟩,⟨34,21,51,64⟩,⟨35,4,36,256⟩]

def thresholds14_288 : List Threshold := [⟨35,5,37,512⟩,⟨35,9,42,128⟩,⟨35,10,43,256⟩,⟨35,11,44,128⟩,⟨35,19,50,128⟩,⟨35,23,52,256⟩]

def thresholds14_294 : List Threshold := [⟨36,3,35,512⟩,⟨36,6,39,512⟩,⟨36,7,40,512⟩,⟨36,8,41,512⟩,⟨36,12,45,512⟩,⟨36,13,46,128⟩]

def thresholds14_300 : List Threshold := [⟨36,28,54,64⟩,⟨37,3,36,32⟩,⟨37,4,37,512⟩,⟨37,5,38,512⟩,⟨37,14,47,32⟩,⟨37,17,49,256⟩]

def thresholds14_306 : List Threshold := [⟨37,25,53,64⟩,⟨37,40,57,16⟩,⟨38,6,40,64⟩,⟨38,7,41,256⟩,⟨38,8,42,256⟩,⟨38,9,43,128⟩]

def thresholds14_312 : List Threshold := [⟨38,31,55,32⟩,⟨38,35,56,32⟩,⟨39,3,37,512⟩,⟨39,4,38,512⟩,⟨39,5,39,512⟩,⟨39,10,44,512⟩]

def thresholds14_318 : List Threshold := [⟨39,11,45,256⟩,⟨39,15,48,128⟩,⟨39,46,58,32⟩,⟨39,54,59,8⟩,⟨40,12,46,256⟩,⟨40,18,50,32⟩]

def thresholds14_324 : List Threshold := [⟨40,20,51,256⟩,⟨41,3,38,512⟩,⟨41,4,39,512⟩,⟨41,5,40,512⟩,⟨41,6,41,512⟩,⟨41,7,42,512⟩]

def thresholds14_330 : List Threshold := [⟨41,8,43,512⟩,⟨41,13,47,64⟩,⟨41,22,52,256⟩,⟨42,9,44,512⟩,⟨42,10,45,128⟩,⟨42,16,49,512⟩]

def thresholds14_336 : List Threshold := [⟨42,27,54,16⟩,⟨43,3,39,512⟩,⟨43,4,40,512⟩,⟨43,5,41,512⟩,⟨43,6,42,256⟩,⟨43,11,46,64⟩]

def thresholds14_342 : List Threshold := [⟨43,14,48,128⟩,⟨43,24,53,32⟩,⟨44,7,43,512⟩,⟨44,8,44,128⟩,⟨44,39,57,2⟩,⟨45,3,40,512⟩]

def thresholds14_348 : List Threshold := [⟨45,4,41,512⟩,⟨45,5,42,4⟩,⟨45,9,45,512⟩,⟨45,12,47,512⟩,⟨45,17,50,256⟩,⟨45,19,51,256⟩]

def thresholds14_354 : List Threshold := [⟨45,30,55,64⟩,⟨45,34,56,32⟩,⟨46,6,43,512⟩,⟨46,10,46,128⟩,⟨46,15,49,512⟩,⟨46,21,52,128⟩]

def thresholds14_360 : List Threshold := [⟨46,45,58,16⟩,⟨47,3,41,512⟩,⟨47,7,44,512⟩,⟨47,13,48,512⟩,⟨47,53,59,16⟩,⟨48,4,42,512⟩]

def thresholds14_366 : List Threshold := [⟨48,5,43,512⟩,⟨48,8,45,512⟩,⟨48,11,47,512⟩,⟨48,26,54,32⟩,⟨49,3,42,4⟩,⟨49,6,44,512⟩]

def thresholds14_372 : List Threshold := [⟨49,9,46,512⟩,⟨49,14,49,128⟩,⟨49,16,50,256⟩,⟨49,18,51,64⟩,⟨49,23,53,128⟩,⟨50,4,43,512⟩]

def thresholds14_378 : List Threshold := [⟨50,7,45,512⟩,⟨50,12,48,512⟩,⟨51,5,44,512⟩,⟨51,8,46,64⟩,⟨51,10,47,512⟩,⟨51,20,52,256⟩]

def thresholds14_384 : List Threshold := [⟨51,29,55,64⟩,⟨51,33,56,16⟩,⟨51,38,57,8⟩,⟨52,3,43,512⟩,⟨52,6,45,256⟩,⟨52,13,49,64⟩]

def thresholds14_390 : List Threshold := [⟨52,15,50,16⟩,⟨53,4,44,512⟩,⟨53,9,47,512⟩,⟨53,11,48,512⟩,⟨53,17,51,128⟩,⟨53,44,58,16⟩]

def thresholds14_396 : List Threshold := [⟨54,5,45,128⟩,⟨54,7,46,512⟩,⟨54,22,53,256⟩,⟨54,25,54,128⟩,⟨54,52,59,8⟩,⟨55,3,44,512⟩]

def thresholds14_402 : List Threshold := [⟨55,8,47,64⟩,⟨55,10,48,256⟩,⟨55,12,49,128⟩,⟨55,19,52,256⟩,⟨56,4,45,256⟩,⟨56,6,46,512⟩]

def thresholds14_408 : List Threshold := [⟨56,14,50,512⟩,⟨56,28,55,16⟩,⟨57,16,51,512⟩,⟨57,32,56,16⟩,⟨58,3,45,512⟩,⟨58,5,46,512⟩]

def thresholds14_414 : List Threshold := [⟨58,7,47,512⟩,⟨58,9,48,512⟩,⟨58,11,49,512⟩,⟨58,13,50,2⟩,⟨58,21,53,128⟩,⟨58,24,54,4⟩]

def thresholds14_420 : List Threshold := [⟨58,37,57,32⟩,⟨59,18,52,256⟩,⟨60,4,46,512⟩,⟨60,6,47,512⟩,⟨60,8,48,512⟩,⟨60,10,49,64⟩]

def thresholds14_426 : List Threshold := [⟨60,15,51,256⟩,⟨60,43,58,16⟩,⟨61,12,50,128⟩,⟨61,27,55,4⟩,⟨61,51,59,4⟩,⟨62,3,46,512⟩]

def thresholds14_432 : List Threshold := [⟨62,5,47,512⟩,⟨62,7,48,512⟩,⟨62,17,52,256⟩,⟨62,20,53,256⟩,⟨63,9,49,512⟩,⟨63,14,51,512⟩]

def thresholds14_438 : List Threshold := [⟨63,23,54,128⟩,⟨63,31,56,64⟩,⟨64,4,47,512⟩,⟨64,6,48,512⟩,⟨64,11,50,512⟩,⟨64,36,57,32⟩]

def thresholds14_444 : List Threshold := [⟨65,3,47,128⟩,⟨65,8,49,512⟩,⟨65,13,51,64⟩,⟨65,16,52,128⟩,⟨65,19,53,32⟩,⟨66,5,48,512⟩]

def thresholds14_450 : List Threshold := [⟨66,10,50,256⟩,⟨66,26,55,32⟩,⟨66,42,58,8⟩,⟨67,7,49,512⟩,⟨67,22,54,128⟩,⟨68,4,48,512⟩]

def thresholds14_456 : List Threshold := [⟨68,9,50,128⟩,⟨68,12,51,256⟩,⟨68,15,52,256⟩,⟨68,18,53,4⟩,⟨68,30,56,32⟩,⟨68,50,59,8⟩]

def thresholds14_462 : List Threshold := [⟨69,6,49,512⟩,⟨69,35,57,2⟩,⟨70,3,48,512⟩,⟨70,8,50,64⟩,⟨70,11,51,128⟩,⟨70,14,52,8⟩]

def thresholds14_468 : List Threshold := [⟨70,21,54,16⟩,⟨70,25,55,16⟩,⟨71,5,49,512⟩,⟨71,17,53,8⟩,⟨72,7,50,64⟩,⟨72,10,51,16⟩]

def thresholds14_474 : List Threshold := [⟨72,41,58,4⟩,⟨73,4,49,512⟩,⟨73,13,52,256⟩,⟨73,29,56,64⟩,⟨74,3,49,64⟩,⟨74,6,50,64⟩]

def thresholds14_480 : List Threshold := [⟨74,16,53,64⟩,⟨74,20,54,256⟩,⟨74,24,55,32⟩,⟨75,9,51,512⟩,⟨75,12,52,32⟩,⟨75,34,57,64⟩]

def thresholds14_486 : List Threshold := [⟨75,49,59,32⟩,⟨76,5,50,128⟩,⟨77,8,51,512⟩,⟨77,15,53,256⟩,⟨77,19,54,256⟩,⟨77,28,56,32⟩]

def thresholds14_492 : List Threshold := [⟨78,4,50,256⟩,⟨78,11,52,512⟩,⟨78,23,55,128⟩,⟨78,40,58,16⟩,⟨79,7,51,512⟩,⟨79,14,53,32⟩]

def thresholds14_498 : List Threshold := [⟨80,3,50,512⟩,⟨80,6,51,16⟩,⟨80,10,52,256⟩,⟨80,18,54,256⟩,⟨80,33,57,64⟩,⟨81,22,55,64⟩]

def thresholds14_504 : List Threshold := [⟨81,27,56,64⟩,⟨81,48,59,16⟩,⟨82,5,51,64⟩,⟨82,9,52,256⟩,⟨82,13,53,256⟩,⟨82,17,54,64⟩]

def thresholds14_510 : List Threshold := [⟨83,39,58,2⟩,⟨84,4,51,256⟩,⟨84,8,52,256⟩,⟨84,12,53,256⟩,⟨84,21,55,64⟩,⟨84,32,57,32⟩]

def thresholds14_516 : List Threshold := [⟨85,16,54,256⟩,⟨85,26,56,128⟩,⟨86,3,51,512⟩,⟨86,7,52,512⟩,⟨86,11,53,128⟩,⟨87,6,52,4⟩]

def thresholds14_522 : List Threshold := [⟨87,15,54,64⟩,⟨87,20,55,128⟩,⟨87,47,59,32⟩,⟨88,10,53,128⟩,⟨88,25,56,64⟩,⟨88,31,57,16⟩]

def thresholds14_528 : List Threshold := [⟨88,38,58,2⟩,⟨89,5,52,64⟩,⟨89,14,54,8⟩,⟨90,9,53,128⟩,⟨90,19,55,256⟩,⟨91,4,52,256⟩]

def thresholds14_534 : List Threshold := [⟨91,24,56,32⟩,⟨92,8,53,128⟩,⟨92,13,54,256⟩,⟨92,18,55,64⟩,⟨92,30,57,32⟩,⟨92,46,59,4⟩]

def thresholds14_540 : List Threshold := [⟨93,3,52,512⟩,⟨93,37,58,16⟩,⟨94,7,53,256⟩,⟨94,12,54,128⟩,⟨94,23,56,32⟩,⟨95,17,55,256⟩]

def thresholds14_546 : List Threshold := [⟨96,6,53,256⟩,⟨96,11,54,128⟩,⟨96,29,57,64⟩,⟨96,57,60,16⟩,⟨97,5,53,32⟩,⟨97,16,55,128⟩]

def thresholds14_552 : List Threshold := [⟨97,22,56,64⟩,⟨97,36,58,4⟩,⟨98,10,54,128⟩,⟨98,45,59,32⟩,⟨99,4,53,128⟩,⟨99,15,55,64⟩]

def thresholds14_558 : List Threshold := [⟨99,28,57,64⟩,⟨100,9,54,256⟩,⟨100,21,56,128⟩,⟨101,3,53,256⟩,⟨101,14,55,16⟩,⟨101,35,58,4⟩]

def thresholds14_564 : List Threshold := [⟨102,8,54,256⟩,⟨102,20,56,32⟩,⟨102,27,57,32⟩,⟨102,56,60,16⟩,⟨103,7,54,16⟩,⟨103,13,55,8⟩]

def thresholds14_570 : List Threshold := [⟨103,44,59,32⟩,⟨105,6,54,64⟩,⟨105,12,55,4⟩,⟨105,19,56,128⟩,⟨105,26,57,32⟩,⟨105,34,58,16⟩]

def thresholds14_576 : List Threshold := [⟨107,5,54,128⟩,⟨107,11,55,8⟩,⟨107,18,56,64⟩,⟨107,43,59,8⟩,⟨107,55,60,4⟩,⟨108,25,57,64⟩]

def thresholds14_582 : List Threshold := [⟨109,4,54,256⟩,⟨109,10,55,16⟩,⟨109,17,56,32⟩,⟨109,33,58,64⟩,⟨110,3,54,64⟩,⟨111,9,55,32⟩]

def thresholds14_588 : List Threshold := [⟨111,16,56,16⟩,⟨111,24,57,128⟩,⟨112,32,58,32⟩,⟨112,42,59,32⟩,⟨113,8,55,64⟩,⟨113,15,56,1⟩]

def thresholds14_594 : List Threshold := [⟨113,23,57,32⟩,⟨113,54,60,16⟩,⟨115,7,55,128⟩,⟨115,31,58,16⟩,⟨116,14,56,128⟩,⟨116,22,57,128⟩]

def thresholds14_600 : List Threshold := [⟨116,41,59,32⟩,⟨117,6,55,256⟩,⟨118,5,55,64⟩,⟨118,13,56,128⟩,⟨118,21,57,32⟩,⟨118,30,58,16⟩]

def thresholds14_606 : List Threshold := [⟨118,53,60,16⟩,⟨119,12,56,2⟩,⟨120,4,55,128⟩,⟨120,20,57,16⟩,⟨120,40,59,32⟩,⟨121,3,55,8⟩]

def thresholds14_612 : List Threshold := [⟨121,11,56,16⟩,⟨121,29,58,32⟩,⟨123,10,56,32⟩,⟨123,19,57,128⟩,⟨123,39,59,8⟩,⟨123,52,60,16⟩]

def thresholds14_618 : List Threshold := [⟨124,28,58,32⟩,⟨125,9,56,64⟩,⟨125,18,57,64⟩,⟨127,8,56,128⟩,⟨127,17,57,64⟩,⟨127,27,58,64⟩]

def thresholds14_624 : List Threshold := [⟨127,38,59,32⟩,⟨127,51,60,1⟩,⟨129,7,56,128⟩,⟨129,16,57,64⟩,⟨129,26,58,32⟩,⟨130,6,56,32⟩]

def thresholds14_630 : List Threshold := [⟨130,37,59,16⟩,⟨131,15,57,64⟩,⟨132,5,56,128⟩,⟨132,25,58,64⟩,⟨132,50,60,16⟩,⟨133,4,56,4⟩]

def thresholds14_636 : List Threshold := [⟨133,14,57,64⟩,⟨133,36,59,16⟩]

def band14 : List Threshold :=
  thresholds14_0 ++
  thresholds14_6 ++
  thresholds14_12 ++
  thresholds14_18 ++
  thresholds14_24 ++
  thresholds14_30 ++
  thresholds14_36 ++
  thresholds14_42 ++
  thresholds14_48 ++
  thresholds14_54 ++
  thresholds14_60 ++
  thresholds14_66 ++
  thresholds14_72 ++
  thresholds14_78 ++
  thresholds14_84 ++
  thresholds14_90 ++
  thresholds14_96 ++
  thresholds14_102 ++
  thresholds14_108 ++
  thresholds14_114 ++
  thresholds14_120 ++
  thresholds14_126 ++
  thresholds14_132 ++
  thresholds14_138 ++
  thresholds14_144 ++
  thresholds14_150 ++
  thresholds14_156 ++
  thresholds14_162 ++
  thresholds14_168 ++
  thresholds14_174 ++
  thresholds14_180 ++
  thresholds14_186 ++
  thresholds14_192 ++
  thresholds14_198 ++
  thresholds14_204 ++
  thresholds14_210 ++
  thresholds14_216 ++
  thresholds14_222 ++
  thresholds14_228 ++
  thresholds14_234 ++
  thresholds14_240 ++
  thresholds14_246 ++
  thresholds14_252 ++
  thresholds14_258 ++
  thresholds14_264 ++
  thresholds14_270 ++
  thresholds14_276 ++
  thresholds14_282 ++
  thresholds14_288 ++
  thresholds14_294 ++
  thresholds14_300 ++
  thresholds14_306 ++
  thresholds14_312 ++
  thresholds14_318 ++
  thresholds14_324 ++
  thresholds14_330 ++
  thresholds14_336 ++
  thresholds14_342 ++
  thresholds14_348 ++
  thresholds14_354 ++
  thresholds14_360 ++
  thresholds14_366 ++
  thresholds14_372 ++
  thresholds14_378 ++
  thresholds14_384 ++
  thresholds14_390 ++
  thresholds14_396 ++
  thresholds14_402 ++
  thresholds14_408 ++
  thresholds14_414 ++
  thresholds14_420 ++
  thresholds14_426 ++
  thresholds14_432 ++
  thresholds14_438 ++
  thresholds14_444 ++
  thresholds14_450 ++
  thresholds14_456 ++
  thresholds14_462 ++
  thresholds14_468 ++
  thresholds14_474 ++
  thresholds14_480 ++
  thresholds14_486 ++
  thresholds14_492 ++
  thresholds14_498 ++
  thresholds14_504 ++
  thresholds14_510 ++
  thresholds14_516 ++
  thresholds14_522 ++
  thresholds14_528 ++
  thresholds14_534 ++
  thresholds14_540 ++
  thresholds14_546 ++
  thresholds14_552 ++
  thresholds14_558 ++
  thresholds14_564 ++
  thresholds14_570 ++
  thresholds14_576 ++
  thresholds14_582 ++
  thresholds14_588 ++
  thresholds14_594 ++
  thresholds14_600 ++
  thresholds14_606 ++
  thresholds14_612 ++
  thresholds14_618 ++
  thresholds14_624 ++
  thresholds14_630 ++
  thresholds14_636

end Height2307Orders
end Pack_Z6970H2307OrderData14

section Pack_Z6970H2307OrderData15

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

namespace Height2307Orders

def thresholds15_0 : List Threshold := [⟨1,3,11,512⟩,⟨1,4,21,512⟩,⟨1,5,29,256⟩,⟨1,6,34,512⟩,⟨1,7,39,512⟩,⟨1,8,43,512⟩]

def thresholds15_6 : List Threshold := [⟨1,9,46,512⟩,⟨1,10,49,512⟩,⟨1,11,51,512⟩,⟨1,12,53,512⟩,⟨1,13,55,512⟩,⟨1,14,56,512⟩]

def thresholds15_12 : List Threshold := [⟨1,15,57,512⟩,⟨1,16,59,512⟩,⟨1,17,60,512⟩,⟨1,18,61,512⟩,⟨1,19,62,512⟩,⟨1,21,63,512⟩]

def thresholds15_18 : List Threshold := [⟨1,22,64,512⟩,⟨1,24,65,512⟩,⟨1,25,66,128⟩,⟨1,27,67,32⟩,⟨1,30,68,512⟩,⟨1,33,69,512⟩]

def thresholds15_24 : List Threshold := [⟨1,36,70,512⟩,⟨1,40,71,128⟩,⟨1,45,72,16⟩,⟨1,52,73,256⟩,⟨2,3,14,512⟩,⟨2,4,24,256⟩]

def thresholds15_30 : List Threshold := [⟨2,5,30,512⟩,⟨2,6,36,512⟩,⟨2,7,40,512⟩,⟨2,8,44,512⟩,⟨2,9,47,512⟩,⟨2,15,58,512⟩]

def thresholds15_36 : List Threshold := [⟨2,20,63,128⟩,⟨2,23,65,128⟩,⟨3,3,18,512⟩,⟨3,4,26,512⟩,⟨3,5,32,512⟩,⟨3,6,37,512⟩]

def thresholds15_42 : List Threshold := [⟨3,7,41,512⟩,⟨3,10,50,512⟩,⟨3,11,52,512⟩,⟨3,12,54,512⟩,⟨3,14,57,512⟩,⟨3,32,69,128⟩]

def thresholds15_48 : List Threshold := [⟨4,3,21,512⟩,⟨4,4,28,512⟩,⟨4,5,34,512⟩,⟨4,6,38,512⟩,⟨4,7,42,512⟩,⟨4,8,45,512⟩]

def thresholds15_54 : List Threshold := [⟨4,9,48,512⟩,⟨4,13,56,512⟩,⟨4,21,64,64⟩,⟨4,29,68,128⟩,⟨5,3,24,512⟩,⟨5,4,31,256⟩]

def thresholds15_60 : List Threshold := [⟨5,5,36,256⟩,⟨5,6,40,512⟩,⟨5,7,43,512⟩,⟨5,8,46,512⟩,⟨5,9,49,512⟩,⟨5,10,51,512⟩]

def thresholds15_66 : List Threshold := [⟨5,11,53,512⟩,⟨5,16,60,256⟩,⟨5,17,61,128⟩,⟨5,35,70,32⟩,⟨5,51,73,32⟩,⟨6,3,27,512⟩]

def thresholds15_72 : List Threshold := [⟨6,4,33,512⟩,⟨6,5,37,512⟩,⟨6,6,41,512⟩,⟨6,7,44,512⟩,⟨6,8,47,512⟩,⟨6,12,55,512⟩]

def thresholds15_78 : List Threshold := [⟨6,14,58,256⟩,⟨6,15,59,512⟩,⟨6,18,62,512⟩,⟨6,24,66,32⟩,⟨6,39,71,32⟩,⟨7,3,30,512⟩]

def thresholds15_84 : List Threshold := [⟨7,4,35,512⟩,⟨7,5,39,512⟩,⟨7,6,42,512⟩,⟨7,7,45,512⟩,⟨7,8,48,512⟩,⟨7,9,50,512⟩]

def thresholds15_90 : List Threshold := [⟨7,10,52,512⟩,⟨7,11,54,512⟩,⟨7,13,57,256⟩,⟨7,19,63,128⟩,⟨7,22,65,64⟩,⟨7,26,67,256⟩]

def thresholds15_96 : List Threshold := [⟨7,44,72,32⟩,⟨8,3,32,512⟩,⟨8,4,37,32⟩,⟨8,5,40,512⟩,⟨8,6,43,512⟩,⟨8,7,46,512⟩]

def thresholds15_102 : List Threshold := [⟨8,9,51,64⟩,⟨8,12,56,256⟩,⟨8,31,69,32⟩,⟨9,3,34,512⟩,⟨9,4,38,512⟩,⟨9,5,42,256⟩]

def thresholds15_108 : List Threshold := [⟨9,6,44,512⟩,⟨9,7,47,512⟩,⟨9,8,49,512⟩,⟨9,10,53,512⟩,⟨9,11,55,32⟩,⟨9,20,64,128⟩]

def thresholds15_114 : List Threshold := [⟨9,28,68,128⟩,⟨10,3,36,512⟩,⟨10,4,40,512⟩,⟨10,5,43,512⟩,⟨10,6,46,64⟩,⟨10,7,48,512⟩]

def thresholds15_120 : List Threshold := [⟨10,8,50,512⟩,⟨10,9,52,512⟩,⟨10,13,58,256⟩,⟨10,14,59,512⟩,⟨10,15,60,512⟩,⟨10,16,61,512⟩]

def thresholds15_126 : List Threshold := [⟨10,17,62,32⟩,⟨10,50,73,8⟩,⟨11,3,38,512⟩,⟨11,4,41,512⟩,⟨11,5,44,512⟩,⟨11,6,47,256⟩]

def thresholds15_132 : List Threshold := [⟨11,7,49,512⟩,⟨11,8,51,512⟩,⟨11,10,54,512⟩,⟨11,12,57,512⟩,⟨11,23,66,64⟩,⟨11,34,70,128⟩]

def thresholds15_138 : List Threshold := [⟨11,38,71,8⟩,⟨12,3,40,512⟩,⟨12,4,43,512⟩,⟨12,5,45,512⟩,⟨12,6,48,256⟩,⟨12,7,50,128⟩]

def thresholds15_144 : List Threshold := [⟨12,9,53,512⟩,⟨12,11,56,512⟩,⟨12,18,63,512⟩,⟨12,21,65,256⟩,⟨12,25,67,256⟩,⟨12,43,72,4⟩]

def thresholds15_150 : List Threshold := [⟨13,3,42,256⟩,⟨13,4,44,512⟩,⟨13,5,46,512⟩,⟨13,6,49,32⟩,⟨13,8,52,512⟩,⟨13,9,54,256⟩]

def thresholds15_156 : List Threshold := [⟨13,10,55,512⟩,⟨13,13,59,64⟩,⟨13,14,60,64⟩,⟨13,30,69,16⟩,⟨14,3,43,512⟩,⟨14,4,45,512⟩]

def thresholds15_162 : List Threshold := [⟨14,5,48,64⟩,⟨14,7,51,512⟩,⟨14,8,53,512⟩,⟨14,11,57,512⟩,⟨14,12,58,512⟩,⟨14,15,61,512⟩]

def thresholds15_168 : List Threshold := [⟨14,16,62,64⟩,⟨14,19,64,512⟩,⟨14,27,68,128⟩,⟨15,3,44,512⟩,⟨15,4,47,512⟩,⟨15,5,49,128⟩]

def thresholds15_174 : List Threshold := [⟨15,6,50,512⟩,⟨15,7,52,512⟩,⟨15,9,55,512⟩,⟨15,10,56,512⟩,⟨16,3,46,512⟩,⟨16,4,48,512⟩]

def thresholds15_180 : List Threshold := [⟨16,5,50,32⟩,⟨16,6,51,512⟩,⟨16,7,53,512⟩,⟨16,8,54,512⟩,⟨16,11,58,64⟩,⟨16,12,59,128⟩]

def thresholds15_186 : List Threshold := [⟨16,17,63,512⟩,⟨16,20,65,128⟩,⟨16,22,66,512⟩,⟨16,24,67,64⟩,⟨16,33,70,128⟩,⟨16,49,73,32⟩]

def thresholds15_192 : List Threshold := [⟨17,3,47,512⟩,⟨17,4,49,512⟩,⟨17,6,52,512⟩,⟨17,8,55,256⟩,⟨17,9,56,512⟩,⟨17,10,57,512⟩]

def thresholds15_198 : List Threshold := [⟨17,13,60,512⟩,⟨17,14,61,512⟩,⟨17,18,64,64⟩,⟨17,37,71,128⟩,⟨18,3,48,512⟩,⟨18,4,50,512⟩]

def thresholds15_204 : List Threshold := [⟨18,5,51,512⟩,⟨18,6,53,512⟩,⟨18,7,54,512⟩,⟨18,15,62,512⟩,⟨18,26,68,16⟩,⟨18,29,69,64⟩]

def thresholds15_210 : List Threshold := [⟨18,42,72,64⟩,⟨19,3,49,512⟩,⟨19,4,51,512⟩,⟨19,5,52,512⟩,⟨19,7,55,512⟩,⟨19,8,56,512⟩]

def thresholds15_216 : List Threshold := [⟨19,9,57,512⟩,⟨19,10,58,512⟩,⟨19,11,59,512⟩,⟨19,12,60,512⟩,⟨19,16,63,512⟩,⟨20,3,50,512⟩]

def thresholds15_222 : List Threshold := [⟨20,4,52,256⟩,⟨20,5,53,512⟩,⟨20,6,54,512⟩,⟨20,13,61,512⟩,⟨20,19,65,512⟩,⟨20,21,66,512⟩]

def thresholds15_228 : List Threshold := [⟨20,23,67,16⟩,⟨20,32,70,16⟩,⟨20,57,74,16⟩,⟨21,3,51,512⟩,⟨21,5,54,512⟩,⟨21,6,55,512⟩]

def thresholds15_234 : List Threshold := [⟨21,7,56,512⟩,⟨21,8,57,512⟩,⟨21,9,58,512⟩,⟨21,10,59,512⟩,⟨21,14,62,512⟩,⟨21,17,64,512⟩]

def thresholds15_240 : List Threshold := [⟨21,36,71,8⟩,⟨21,48,73,32⟩,⟨22,3,52,512⟩,⟨22,4,53,512⟩,⟨22,11,60,512⟩,⟨22,12,61,512⟩]

def thresholds15_246 : List Threshold := [⟨22,15,63,512⟩,⟨22,28,69,8⟩,⟨23,3,53,512⟩,⟨23,4,54,512⟩,⟨23,5,55,512⟩,⟨23,6,56,512⟩]

def thresholds15_252 : List Threshold := [⟨23,7,57,512⟩,⟨23,8,58,512⟩,⟨23,9,59,512⟩,⟨23,13,62,512⟩,⟨23,18,65,256⟩,⟨23,20,66,128⟩]

def thresholds15_258 : List Threshold := [⟨23,25,68,256⟩,⟨23,41,72,64⟩,⟨24,3,54,512⟩,⟨24,4,55,512⟩,⟨24,5,56,512⟩,⟨24,6,57,256⟩]

def thresholds15_264 : List Threshold := [⟨24,10,60,512⟩,⟨24,11,61,256⟩,⟨24,14,63,64⟩,⟨24,16,64,512⟩,⟨24,22,67,128⟩,⟨25,7,58,512⟩]

def thresholds15_270 : List Threshold := [⟨25,8,59,512⟩,⟨25,9,60,32⟩,⟨25,12,62,256⟩,⟨25,31,70,128⟩,⟨25,56,74,16⟩,⟨26,3,55,512⟩]

def thresholds15_276 : List Threshold := [⟨26,4,56,512⟩,⟨26,5,57,512⟩,⟨26,6,58,512⟩,⟨26,10,61,256⟩,⟨26,15,64,256⟩,⟨26,17,65,512⟩]

def thresholds15_282 : List Threshold := [⟨26,19,66,64⟩,⟨26,24,68,64⟩,⟨26,27,69,8⟩,⟨26,35,71,64⟩,⟨26,47,73,32⟩,⟨27,3,56,512⟩]

def thresholds15_288 : List Threshold := [⟨27,4,57,256⟩,⟨27,7,59,512⟩,⟨27,8,60,512⟩,⟨27,11,62,256⟩,⟨27,13,63,512⟩,⟨27,21,67,32⟩]

def thresholds15_294 : List Threshold := [⟨27,40,72,16⟩,⟨28,5,58,512⟩,⟨28,6,59,512⟩,⟨28,9,61,512⟩,⟨28,14,64,32⟩,⟨28,16,65,16⟩]

def thresholds15_300 : List Threshold := [⟨29,3,57,512⟩,⟨29,4,58,512⟩,⟨29,7,60,512⟩,⟨29,10,62,512⟩,⟨29,12,63,512⟩,⟨29,18,66,256⟩]

def thresholds15_306 : List Threshold := [⟨29,30,70,128⟩,⟨30,3,58,64⟩,⟨30,5,59,512⟩,⟨30,6,60,256⟩,⟨30,8,61,512⟩,⟨30,13,64,16⟩]

def thresholds15_312 : List Threshold := [⟨30,20,67,64⟩,⟨30,23,68,512⟩,⟨30,26,69,64⟩,⟨30,34,71,32⟩,⟨30,55,74,16⟩,⟨31,4,59,512⟩]

def thresholds15_318 : List Threshold := [⟨31,7,61,512⟩,⟨31,9,62,512⟩,⟨31,11,63,512⟩,⟨31,15,65,512⟩,⟨31,17,66,32⟩,⟨31,46,73,32⟩]

def thresholds15_324 : List Threshold := [⟨32,3,59,256⟩,⟨32,5,60,512⟩,⟨32,8,62,128⟩,⟨32,10,63,256⟩,⟨32,12,64,128⟩,⟨32,39,72,64⟩]

def thresholds15_330 : List Threshold := [⟨33,4,60,512⟩,⟨33,6,61,512⟩,⟨33,14,65,512⟩,⟨33,19,67,512⟩,⟨33,22,68,512⟩,⟨33,25,69,16⟩]

def thresholds15_336 : List Threshold := [⟨33,29,70,256⟩,⟨34,3,60,128⟩,⟨34,5,61,512⟩,⟨34,7,62,512⟩,⟨34,9,63,512⟩,⟨34,11,64,512⟩]

def thresholds15_342 : List Threshold := [⟨34,16,66,512⟩,⟨34,33,71,32⟩,⟨35,4,61,128⟩,⟨35,6,62,256⟩,⟨35,8,63,128⟩,⟨35,13,65,512⟩]

def thresholds15_348 : List Threshold := [⟨35,18,67,128⟩,⟨35,21,68,64⟩,⟨35,45,73,8⟩,⟨35,54,74,16⟩,⟨36,10,64,512⟩,⟨36,12,65,64⟩]

def thresholds15_354 : List Threshold := [⟨36,15,66,512⟩,⟨36,24,69,32⟩,⟨36,28,70,128⟩,⟨36,38,72,64⟩,⟨37,3,61,512⟩,⟨37,5,62,512⟩]

def thresholds15_360 : List Threshold := [⟨37,7,63,512⟩,⟨37,9,64,256⟩,⟨37,14,66,2⟩,⟨37,17,67,64⟩,⟨38,4,62,512⟩,⟨38,6,63,512⟩]

def thresholds15_366 : List Threshold := [⟨38,11,65,512⟩,⟨38,20,68,512⟩,⟨38,32,71,64⟩,⟨39,3,62,512⟩,⟨39,5,63,16⟩,⟨39,8,64,512⟩]

def thresholds15_372 : List Threshold := [⟨39,13,66,128⟩,⟨39,16,67,128⟩,⟨39,23,69,128⟩,⟨39,27,70,64⟩,⟨40,7,64,512⟩,⟨40,10,65,512⟩]

def thresholds15_378 : List Threshold := [⟨40,19,68,256⟩,⟨40,37,72,64⟩,⟨40,44,73,64⟩,⟨40,53,74,32⟩,⟨41,4,63,512⟩,⟨41,6,64,64⟩]

def thresholds15_384 : List Threshold := [⟨41,9,65,512⟩,⟨41,12,66,512⟩,⟨41,15,67,256⟩,⟨41,22,69,16⟩,⟨41,31,71,32⟩,⟨42,3,63,512⟩]

def thresholds15_390 : List Threshold := [⟨42,8,65,32⟩,⟨42,11,66,32⟩,⟨42,18,68,256⟩,⟨42,26,70,128⟩,⟨43,5,64,512⟩,⟨43,14,67,512⟩]

def thresholds15_396 : List Threshold := [⟨43,36,72,1⟩,⟨44,4,64,512⟩,⟨44,7,65,512⟩,⟨44,10,66,512⟩,⟨44,13,67,32⟩,⟨44,17,68,512⟩]

def thresholds15_402 : List Threshold := [⟨44,21,69,512⟩,⟨44,25,70,16⟩,⟨44,30,71,32⟩,⟨44,43,73,64⟩,⟨44,52,74,16⟩,⟨45,3,64,512⟩]

def thresholds15_408 : List Threshold := [⟨45,6,65,512⟩,⟨45,9,66,128⟩,⟨46,5,65,128⟩,⟨46,12,67,512⟩,⟨46,16,68,512⟩,⟨46,20,69,512⟩]

def thresholds15_414 : List Threshold := [⟨47,4,65,16⟩,⟨47,8,66,512⟩,⟨47,11,67,32⟩,⟨47,15,68,128⟩,⟨47,24,70,256⟩,⟨47,29,71,64⟩]

def thresholds15_420 : List Threshold := [⟨47,35,72,64⟩,⟨48,7,66,512⟩,⟨48,19,69,512⟩,⟨48,42,73,64⟩,⟨48,51,74,8⟩,⟨49,3,65,512⟩]

def thresholds15_426 : List Threshold := [⟨49,6,66,256⟩,⟨49,10,67,512⟩,⟨49,14,68,512⟩,⟨49,18,69,32⟩,⟨49,23,70,128⟩,⟨50,5,66,64⟩]

def thresholds15_432 : List Threshold := [⟨50,9,67,256⟩,⟨50,13,68,64⟩,⟨50,28,71,256⟩,⟨50,34,72,64⟩,⟨51,8,67,16⟩,⟨51,17,69,128⟩]

def thresholds15_438 : List Threshold := [⟨51,22,70,128⟩,⟨51,41,73,32⟩,⟨52,4,66,512⟩,⟨52,12,68,512⟩,⟨52,27,71,64⟩,⟨52,50,74,8⟩]

def thresholds15_444 : List Threshold := [⟨53,3,66,512⟩,⟨53,7,67,512⟩,⟨53,11,68,128⟩,⟨53,16,69,512⟩,⟨53,21,70,256⟩,⟨53,33,72,64⟩]

def thresholds15_450 : List Threshold := [⟨54,6,67,512⟩,⟨54,10,68,8⟩,⟨54,15,69,64⟩,⟨54,26,71,32⟩,⟨54,40,73,2⟩,⟨55,5,67,256⟩]

def thresholds15_456 : List Threshold := [⟨55,20,70,256⟩,⟨56,4,67,128⟩,⟨56,9,68,512⟩,⟨56,14,69,512⟩,⟨56,19,70,32⟩,⟨56,25,71,32⟩]

def thresholds15_462 : List Threshold := [⟨56,32,72,128⟩,⟨56,49,74,16⟩,⟨57,3,67,128⟩,⟨57,8,68,256⟩,⟨57,13,69,128⟩,⟨58,7,68,128⟩]

def thresholds15_468 : List Threshold := [⟨58,12,69,1⟩,⟨58,18,70,128⟩,⟨58,24,71,32⟩,⟨58,31,72,64⟩,⟨58,39,73,64⟩,⟨59,6,68,32⟩]

def thresholds15_474 : List Threshold := [⟨60,11,69,256⟩,⟨60,17,70,512⟩,⟨60,23,71,64⟩,⟨60,30,72,32⟩,⟨60,48,74,32⟩,⟨61,5,68,512⟩]

def thresholds15_480 : List Threshold := [⟨61,10,69,128⟩,⟨61,16,70,128⟩,⟨61,38,73,128⟩,⟨62,4,68,512⟩,⟨62,9,69,64⟩,⟨62,15,70,8⟩]

def thresholds15_486 : List Threshold := [⟨62,22,71,128⟩,⟨62,29,72,16⟩,⟨63,3,68,512⟩,⟨63,37,73,16⟩,⟨63,47,74,8⟩,⟨64,8,69,512⟩]

def thresholds15_492 : List Threshold := [⟨64,14,70,256⟩,⟨64,21,71,256⟩,⟨64,28,72,8⟩,⟨65,7,69,512⟩,⟨65,13,70,64⟩,⟨65,20,71,64⟩]

def thresholds15_498 : List Threshold := [⟨66,6,69,256⟩,⟨66,12,70,8⟩,⟨66,27,72,16⟩,⟨66,36,73,64⟩,⟨67,5,69,256⟩,⟨67,19,71,256⟩]

def thresholds15_504 : List Threshold := [⟨67,46,74,64⟩,⟨68,4,69,256⟩,⟨68,11,70,256⟩,⟨68,18,71,64⟩,⟨68,26,72,32⟩,⟨68,35,73,32⟩]

def thresholds15_510 : List Threshold := [⟨69,3,69,256⟩,⟨69,10,70,256⟩,⟨70,9,70,128⟩,⟨70,17,71,256⟩,⟨70,25,72,128⟩,⟨70,34,73,16⟩]

def thresholds15_516 : List Threshold := [⟨70,45,74,64⟩,⟨71,8,70,64⟩,⟨71,16,71,128⟩,⟨72,7,70,32⟩,⟨72,15,71,32⟩,⟨72,24,72,256⟩]

def thresholds15_522 : List Threshold := [⟨72,33,73,2⟩,⟨72,44,74,8⟩,⟨73,6,70,2⟩,⟨73,23,72,32⟩,⟨74,14,71,256⟩,⟨74,32,73,2⟩]

def thresholds15_528 : List Threshold := [⟨74,57,75,2⟩,⟨75,5,70,512⟩,⟨75,13,71,256⟩,⟨75,22,72,128⟩,⟨75,43,74,32⟩,⟨76,4,70,512⟩]

def thresholds15_534 : List Threshold := [⟨76,12,71,128⟩,⟨76,21,72,32⟩,⟨76,31,73,8⟩,⟨77,3,70,512⟩,⟨77,11,71,64⟩,⟨78,10,71,16⟩]

def thresholds15_540 : List Threshold := [⟨78,20,72,128⟩,⟨78,30,73,32⟩,⟨78,42,74,64⟩,⟨78,56,75,32⟩,⟨79,19,72,64⟩,⟨80,9,71,256⟩]

def thresholds15_546 : List Threshold := [⟨80,18,72,8⟩,⟨80,29,73,64⟩,⟨80,41,74,32⟩,⟨81,8,71,256⟩,⟨81,55,75,16⟩,⟨82,7,71,256⟩]

def thresholds15_552 : List Threshold := [⟨82,17,72,128⟩,⟨82,28,73,128⟩,⟨82,40,74,16⟩,⟨83,6,71,256⟩,⟨83,16,72,64⟩,⟨83,27,73,32⟩]

def thresholds15_558 : List Threshold := [⟨84,5,71,128⟩,⟨84,15,72,32⟩,⟨84,39,74,8⟩,⟨84,54,75,16⟩,⟨85,4,71,128⟩,⟨85,26,73,64⟩]

def thresholds15_564 : List Threshold := [⟨86,3,71,128⟩,⟨86,14,72,256⟩,⟨86,25,73,16⟩,⟨86,38,74,8⟩,⟨87,13,72,128⟩,⟨87,53,75,16⟩]

def thresholds15_570 : List Threshold := [⟨88,12,72,128⟩,⟨88,24,73,64⟩,⟨88,37,74,8⟩,⟨89,11,72,64⟩,⟨89,23,73,32⟩,⟨90,10,72,64⟩]

def thresholds15_576 : List Threshold := [⟨90,36,74,16⟩,⟨90,52,75,32⟩,⟨91,9,72,32⟩,⟨91,22,73,128⟩,⟨92,8,72,32⟩,⟨92,21,73,64⟩]

def thresholds15_582 : List Threshold := [⟨92,35,74,32⟩,⟨92,51,75,8⟩,⟨93,7,72,16⟩,⟨93,20,73,16⟩,⟨94,6,72,16⟩,⟨94,34,74,64⟩]

def thresholds15_588 : List Threshold := [⟨95,5,72,16⟩,⟨95,19,73,128⟩,⟨95,33,74,4⟩,⟨95,50,75,32⟩,⟨96,4,72,16⟩,⟨96,18,73,64⟩]

def thresholds15_594 : List Threshold := [⟨97,3,72,16⟩,⟨97,17,73,64⟩,⟨97,32,74,32⟩,⟨97,49,75,16⟩,⟨98,16,73,16⟩,⟨99,15,73,4⟩]

def thresholds15_600 : List Threshold := [⟨99,31,74,64⟩,⟨99,48,75,8⟩,⟨100,30,74,32⟩,⟨101,14,73,128⟩,⟨101,47,75,1⟩,⟨102,13,73,128⟩]

def thresholds15_606 : List Threshold := [⟨102,29,74,64⟩,⟨103,12,73,64⟩,⟨103,28,74,32⟩,⟨104,11,73,64⟩,⟨104,46,75,64⟩,⟨105,10,73,64⟩]

def thresholds15_612 : List Threshold := [⟨105,27,74,128⟩,⟨106,9,73,64⟩,⟨106,26,74,64⟩,⟨106,45,75,64⟩,⟨107,8,73,64⟩,⟨107,25,74,16⟩]

def thresholds15_618 : List Threshold := [⟨107,44,75,2⟩,⟨108,7,73,32⟩,⟨109,6,73,32⟩,⟨109,24,74,64⟩,⟨109,43,75,8⟩,⟨110,5,73,64⟩]

def thresholds15_624 : List Threshold := [⟨110,23,74,64⟩,⟨111,4,73,64⟩,⟨111,22,74,32⟩,⟨111,42,75,16⟩,⟨112,3,73,64⟩,⟨112,21,74,8⟩]

def thresholds15_630 : List Threshold := [⟨113,41,75,32⟩,⟨114,20,74,64⟩,⟨115,19,74,64⟩,⟨115,40,75,64⟩,⟨116,18,74,64⟩,⟨116,39,75,16⟩]

def thresholds15_636 : List Threshold := [⟨117,17,74,32⟩,⟨118,16,74,16⟩,⟨118,38,75,32⟩,⟨119,15,74,16⟩,⟨119,37,75,8⟩,⟨120,14,74,4⟩]

def thresholds15_642 : List Threshold := [⟨121,36,75,32⟩,⟨122,13,74,128⟩,⟨122,35,75,16⟩]

def band15 : List Threshold :=
  thresholds15_0 ++
  thresholds15_6 ++
  thresholds15_12 ++
  thresholds15_18 ++
  thresholds15_24 ++
  thresholds15_30 ++
  thresholds15_36 ++
  thresholds15_42 ++
  thresholds15_48 ++
  thresholds15_54 ++
  thresholds15_60 ++
  thresholds15_66 ++
  thresholds15_72 ++
  thresholds15_78 ++
  thresholds15_84 ++
  thresholds15_90 ++
  thresholds15_96 ++
  thresholds15_102 ++
  thresholds15_108 ++
  thresholds15_114 ++
  thresholds15_120 ++
  thresholds15_126 ++
  thresholds15_132 ++
  thresholds15_138 ++
  thresholds15_144 ++
  thresholds15_150 ++
  thresholds15_156 ++
  thresholds15_162 ++
  thresholds15_168 ++
  thresholds15_174 ++
  thresholds15_180 ++
  thresholds15_186 ++
  thresholds15_192 ++
  thresholds15_198 ++
  thresholds15_204 ++
  thresholds15_210 ++
  thresholds15_216 ++
  thresholds15_222 ++
  thresholds15_228 ++
  thresholds15_234 ++
  thresholds15_240 ++
  thresholds15_246 ++
  thresholds15_252 ++
  thresholds15_258 ++
  thresholds15_264 ++
  thresholds15_270 ++
  thresholds15_276 ++
  thresholds15_282 ++
  thresholds15_288 ++
  thresholds15_294 ++
  thresholds15_300 ++
  thresholds15_306 ++
  thresholds15_312 ++
  thresholds15_318 ++
  thresholds15_324 ++
  thresholds15_330 ++
  thresholds15_336 ++
  thresholds15_342 ++
  thresholds15_348 ++
  thresholds15_354 ++
  thresholds15_360 ++
  thresholds15_366 ++
  thresholds15_372 ++
  thresholds15_378 ++
  thresholds15_384 ++
  thresholds15_390 ++
  thresholds15_396 ++
  thresholds15_402 ++
  thresholds15_408 ++
  thresholds15_414 ++
  thresholds15_420 ++
  thresholds15_426 ++
  thresholds15_432 ++
  thresholds15_438 ++
  thresholds15_444 ++
  thresholds15_450 ++
  thresholds15_456 ++
  thresholds15_462 ++
  thresholds15_468 ++
  thresholds15_474 ++
  thresholds15_480 ++
  thresholds15_486 ++
  thresholds15_492 ++
  thresholds15_498 ++
  thresholds15_504 ++
  thresholds15_510 ++
  thresholds15_516 ++
  thresholds15_522 ++
  thresholds15_528 ++
  thresholds15_534 ++
  thresholds15_540 ++
  thresholds15_546 ++
  thresholds15_552 ++
  thresholds15_558 ++
  thresholds15_564 ++
  thresholds15_570 ++
  thresholds15_576 ++
  thresholds15_582 ++
  thresholds15_588 ++
  thresholds15_594 ++
  thresholds15_600 ++
  thresholds15_606 ++
  thresholds15_612 ++
  thresholds15_618 ++
  thresholds15_624 ++
  thresholds15_630 ++
  thresholds15_636 ++
  thresholds15_642

end Height2307Orders
end Pack_Z6970H2307OrderData15

section Pack_Z6970H2307OrderData16

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

namespace Height2307Orders

def thresholds16_0 : List Threshold := [⟨1,4,14,512⟩,⟨1,5,23,512⟩,⟨1,6,30,512⟩,⟨1,7,35,512⟩,⟨1,8,39,512⟩,⟨1,9,42,512⟩]

def thresholds16_6 : List Threshold := [⟨1,10,45,512⟩,⟨1,11,47,512⟩,⟨1,12,49,512⟩,⟨1,13,51,512⟩,⟨1,14,52,512⟩,⟨1,15,54,512⟩]

def thresholds16_12 : List Threshold := [⟨1,16,55,512⟩,⟨1,17,56,512⟩,⟨1,18,57,512⟩,⟨1,19,58,512⟩,⟨1,20,59,512⟩,⟨1,22,60,512⟩]

def thresholds16_18 : List Threshold := [⟨1,23,61,512⟩,⟨1,25,62,512⟩,⟨1,27,63,512⟩,⟨1,30,64,512⟩,⟨1,33,65,512⟩,⟨1,36,66,256⟩]

def thresholds16_24 : List Threshold := [⟨1,40,67,16⟩,⟨1,46,68,256⟩,⟨1,53,69,128⟩,⟨2,3,4,512⟩,⟨2,4,16,512⟩,⟨2,5,24,512⟩]

def thresholds16_30 : List Threshold := [⟨2,6,31,64⟩,⟨2,9,43,256⟩,⟨2,11,48,128⟩,⟨2,12,50,8⟩,⟨2,14,53,512⟩,⟨2,32,65,32⟩]

def thresholds16_36 : List Threshold := [⟨3,3,6,512⟩,⟨3,4,17,512⟩,⟨3,5,25,512⟩,⟨3,7,36,512⟩,⟨3,8,40,512⟩,⟨3,10,46,512⟩]

def thresholds16_42 : List Threshold := [⟨3,21,60,128⟩,⟨3,29,64,64⟩,⟨4,3,9,512⟩,⟨4,4,19,512⟩,⟨4,5,26,512⟩,⟨4,6,32,512⟩]

def thresholds16_48 : List Threshold := [⟨4,7,37,512⟩,⟨4,13,52,512⟩,⟨5,3,11,512⟩,⟨5,4,21,256⟩,⟨5,5,28,256⟩,⟨5,6,33,512⟩]

def thresholds16_54 : List Threshold := [⟨5,8,41,512⟩,⟨5,9,44,512⟩,⟨5,16,56,256⟩,⟨5,17,57,256⟩,⟨5,45,68,8⟩,⟨6,3,14,512⟩]

def thresholds16_60 : List Threshold := [⟨6,4,22,512⟩,⟨6,5,29,512⟩,⟨6,6,34,512⟩,⟨6,7,38,512⟩,⟨6,10,47,512⟩,⟨6,11,49,512⟩]

def thresholds16_66 : List Threshold := [⟨6,15,55,512⟩,⟨6,18,58,256⟩,⟨6,24,62,64⟩,⟨6,35,66,4⟩,⟨6,52,69,2⟩,⟨7,3,16,512⟩]

def thresholds16_72 : List Threshold := [⟨7,4,24,512⟩,⟨7,5,30,512⟩,⟨7,6,35,512⟩,⟨7,7,39,512⟩,⟨7,8,42,512⟩,⟨7,9,45,512⟩]

def thresholds16_78 : List Threshold := [⟨7,12,51,512⟩,⟨7,14,54,256⟩,⟨7,19,59,4⟩,⟨7,22,61,16⟩,⟨7,26,63,64⟩,⟨8,3,18,512⟩]

def thresholds16_84 : List Threshold := [⟨8,4,25,512⟩,⟨8,5,31,512⟩,⟨9,3,20,512⟩,⟨9,4,27,256⟩,⟨9,5,32,512⟩,⟨9,6,36,512⟩]

def thresholds16_90 : List Threshold := [⟨9,7,40,512⟩,⟨9,8,43,512⟩,⟨9,10,48,512⟩,⟨9,11,50,64⟩,⟨9,13,53,512⟩,⟨9,39,67,8⟩]

def thresholds16_96 : List Threshold := [⟨10,3,22,512⟩,⟨10,4,28,512⟩,⟨10,5,33,512⟩,⟨10,6,37,512⟩,⟨10,9,46,512⟩,⟨10,20,60,8⟩]

def thresholds16_102 : List Threshold := [⟨10,31,65,32⟩,⟨11,3,24,512⟩,⟨11,4,29,512⟩,⟨11,5,34,512⟩,⟨11,6,38,512⟩,⟨11,7,41,512⟩]

def thresholds16_108 : List Threshold := [⟨11,8,44,512⟩,⟨11,12,52,512⟩,⟨11,28,64,128⟩,⟨12,3,26,512⟩,⟨12,4,31,512⟩,⟨12,5,35,512⟩]

def thresholds16_114 : List Threshold := [⟨12,6,39,256⟩,⟨12,7,42,512⟩,⟨12,9,47,512⟩,⟨12,10,49,512⟩,⟨12,15,56,256⟩,⟨12,16,57,256⟩]

def thresholds16_120 : List Threshold := [⟨13,3,27,512⟩,⟨13,4,32,512⟩,⟨13,5,36,512⟩,⟨13,8,45,512⟩,⟨13,11,51,512⟩,⟨13,14,55,512⟩]

def thresholds16_126 : List Threshold := [⟨13,17,58,256⟩,⟨13,44,68,4⟩,⟨14,3,29,512⟩,⟨14,4,33,512⟩,⟨14,5,37,512⟩,⟨14,6,40,512⟩]

def thresholds16_132 : List Threshold := [⟨14,7,43,512⟩,⟨14,13,54,512⟩,⟨14,23,62,256⟩,⟨14,25,63,8⟩,⟨14,34,66,8⟩,⟨15,3,30,512⟩]

def thresholds16_138 : List Threshold := [⟨15,4,34,512⟩,⟨15,5,38,512⟩,⟨15,6,41,512⟩,⟨15,8,46,512⟩,⟨15,9,48,512⟩,⟨15,10,50,256⟩]

def thresholds16_144 : List Threshold := [⟨15,12,53,512⟩,⟨15,18,59,512⟩,⟨15,21,61,256⟩,⟨15,51,69,32⟩,⟨16,3,32,512⟩,⟨16,4,36,64⟩]

def thresholds16_150 : List Threshold := [⟨16,5,39,512⟩,⟨16,6,42,32⟩,⟨16,7,44,512⟩,⟨17,3,33,512⟩,⟨17,4,37,512⟩,⟨17,5,40,256⟩]

def thresholds16_156 : List Threshold := [⟨17,7,45,256⟩,⟨17,8,47,512⟩,⟨17,9,49,128⟩,⟨17,11,52,512⟩,⟨17,19,60,32⟩,⟨17,38,67,16⟩]

def thresholds16_162 : List Threshold := [⟨18,3,35,128⟩,⟨18,4,38,512⟩,⟨18,6,43,512⟩,⟨18,10,51,128⟩,⟨18,14,56,128⟩,⟨18,15,57,32⟩]

def thresholds16_168 : List Threshold := [⟨18,27,64,64⟩,⟨18,30,65,64⟩,⟨19,3,36,512⟩,⟨19,4,39,512⟩,⟨19,5,41,512⟩,⟨19,6,44,256⟩]

def thresholds16_174 : List Threshold := [⟨19,7,46,512⟩,⟨19,8,48,256⟩,⟨19,12,54,128⟩,⟨19,13,55,512⟩,⟨19,16,58,64⟩,⟨20,3,37,512⟩]

def thresholds16_180 : List Threshold := [⟨20,4,40,512⟩,⟨20,5,42,512⟩,⟨20,9,50,512⟩,⟨20,11,53,128⟩,⟨20,22,62,8⟩,⟨21,3,38,512⟩]

def thresholds16_186 : List Threshold := [⟨21,4,41,64⟩,⟨21,5,43,512⟩,⟨21,6,45,512⟩,⟨21,7,47,512⟩,⟨21,10,52,16⟩,⟨21,17,59,256⟩]

def thresholds16_192 : List Threshold := [⟨21,20,61,32⟩,⟨21,24,63,16⟩,⟨21,43,68,16⟩,⟨22,3,39,512⟩,⟨22,5,44,64⟩,⟨22,8,49,512⟩]

def thresholds16_198 : List Threshold := [⟨22,33,66,64⟩,⟨23,3,40,512⟩,⟨23,4,42,512⟩,⟨23,6,46,512⟩,⟨23,7,48,512⟩,⟨23,9,51,512⟩]

def thresholds16_204 : List Threshold := [⟨23,50,69,32⟩,⟨24,3,41,512⟩,⟨24,4,43,512⟩,⟨24,5,45,512⟩,⟨24,6,47,512⟩,⟨24,8,50,512⟩]

def thresholds16_210 : List Threshold := [⟨24,11,54,512⟩,⟨24,12,55,512⟩,⟨24,13,56,512⟩,⟨24,14,57,512⟩,⟨24,18,60,512⟩,⟨25,3,42,512⟩]

def thresholds16_216 : List Threshold := [⟨25,4,44,512⟩,⟨25,5,46,256⟩,⟨25,7,49,512⟩,⟨25,9,52,32⟩,⟨25,10,53,512⟩,⟨25,15,58,256⟩]

def thresholds16_222 : List Threshold := [⟨25,26,64,64⟩,⟨25,29,65,64⟩,⟨25,37,67,64⟩,⟨26,3,43,512⟩,⟨26,4,45,256⟩,⟨26,6,48,512⟩]

def thresholds16_228 : List Threshold := [⟨26,8,51,512⟩,⟨26,16,59,4⟩,⟨27,3,44,256⟩,⟨27,5,47,512⟩,⟨27,7,50,512⟩,⟨27,19,61,32⟩]

def thresholds16_234 : List Threshold := [⟨27,21,62,128⟩,⟨28,4,46,512⟩,⟨28,6,49,512⟩,⟨28,9,53,128⟩,⟨28,10,54,512⟩,⟨28,11,55,512⟩]

def thresholds16_240 : List Threshold := [⟨28,12,56,256⟩,⟨28,23,63,128⟩,⟨29,3,45,512⟩,⟨29,4,47,512⟩,⟨29,5,48,512⟩,⟨29,7,51,512⟩]

def thresholds16_246 : List Threshold := [⟨29,8,52,512⟩,⟨29,13,57,512⟩,⟨29,17,60,128⟩,⟨29,32,66,64⟩,⟨29,42,68,32⟩,⟨30,3,46,512⟩]

def thresholds16_252 : List Threshold := [⟨30,5,49,256⟩,⟨30,6,50,512⟩,⟨30,14,58,512⟩,⟨30,49,69,16⟩,⟨31,3,47,16⟩,⟨31,4,48,512⟩]

def thresholds16_258 : List Threshold := [⟨31,8,53,64⟩,⟨31,9,54,128⟩,⟨31,10,55,16⟩,⟨31,15,59,32⟩,⟨31,25,64,32⟩,⟨31,28,65,16⟩]

def thresholds16_264 : List Threshold := [⟨32,5,50,512⟩,⟨32,6,51,512⟩,⟨32,7,52,512⟩,⟨32,11,56,512⟩,⟨32,20,62,16⟩,⟨32,36,67,64⟩]

def thresholds16_270 : List Threshold := [⟨33,3,48,512⟩,⟨33,4,49,512⟩,⟨33,12,57,512⟩,⟨33,18,61,256⟩,⟨34,4,50,32⟩,⟨34,5,51,512⟩]

def thresholds16_276 : List Threshold := [⟨34,6,52,512⟩,⟨34,7,53,512⟩,⟨34,8,54,256⟩,⟨34,13,58,512⟩,⟨34,16,60,256⟩,⟨34,22,63,128⟩]

def thresholds16_282 : List Threshold := [⟨35,3,49,512⟩,⟨35,9,55,512⟩,⟨35,10,56,256⟩,⟨35,31,66,16⟩,⟨36,4,51,64⟩,⟨36,5,52,64⟩]

def thresholds16_288 : List Threshold := [⟨36,11,57,512⟩,⟨36,14,59,512⟩,⟨36,41,68,32⟩,⟨37,3,50,512⟩,⟨37,6,53,512⟩,⟨37,7,54,512⟩]

def thresholds16_294 : List Threshold := [⟨37,8,55,128⟩,⟨37,12,58,64⟩,⟨37,17,61,32⟩,⟨37,19,62,8⟩,⟨37,24,64,64⟩,⟨37,27,65,8⟩]

def thresholds16_300 : List Threshold := [⟨37,48,69,4⟩,⟨38,3,51,64⟩,⟨38,9,56,512⟩,⟨38,15,60,128⟩,⟨38,35,67,8⟩,⟨39,4,52,512⟩]

def thresholds16_306 : List Threshold := [⟨39,5,53,512⟩,⟨39,6,54,512⟩,⟨39,10,57,512⟩,⟨39,13,59,128⟩,⟨39,21,63,128⟩,⟨40,7,55,512⟩]

def thresholds16_312 : List Threshold := [⟨40,11,58,32⟩,⟨41,3,52,512⟩,⟨41,4,53,512⟩,⟨41,5,54,128⟩,⟨41,8,56,512⟩,⟨41,16,61,16⟩]

def thresholds16_318 : List Threshold := [⟨41,30,66,8⟩,⟨42,6,55,512⟩,⟨42,9,57,512⟩,⟨42,12,59,64⟩,⟨42,14,60,512⟩,⟨42,18,62,128⟩]

def thresholds16_324 : List Threshold := [⟨42,23,64,32⟩,⟨42,40,68,4⟩,⟨43,3,53,512⟩,⟨43,4,54,128⟩,⟨43,7,56,512⟩,⟨43,10,58,128⟩]

def thresholds16_330 : List Threshold := [⟨43,26,65,64⟩,⟨44,5,55,512⟩,⟨44,8,57,256⟩,⟨44,20,63,256⟩,⟨44,47,69,4⟩,⟨45,3,54,256⟩]

def thresholds16_336 : List Threshold := [⟨45,6,56,512⟩,⟨45,11,59,128⟩,⟨45,13,60,256⟩,⟨45,15,61,256⟩,⟨45,34,67,64⟩,⟨46,4,55,512⟩]

def thresholds16_342 : List Threshold := [⟨46,7,57,32⟩,⟨46,9,58,512⟩,⟨46,17,62,256⟩,⟨47,5,56,256⟩,⟨47,22,64,64⟩,⟨47,29,66,32⟩]

def thresholds16_348 : List Threshold := [⟨48,3,55,512⟩,⟨48,8,58,256⟩,⟨48,10,59,512⟩,⟨48,12,60,512⟩,⟨48,14,61,128⟩,⟨48,19,63,256⟩]

def thresholds16_354 : List Threshold := [⟨48,25,65,32⟩,⟨49,4,56,512⟩,⟨49,6,57,512⟩,⟨49,16,62,64⟩,⟨49,39,68,32⟩,⟨50,7,58,128⟩]

def thresholds16_360 : List Threshold := [⟨50,9,59,256⟩,⟨50,11,60,32⟩,⟨50,33,67,4⟩,⟨50,56,70,8⟩,⟨51,3,56,512⟩,⟨51,5,57,512⟩]

def thresholds16_366 : List Threshold := [⟨51,13,61,128⟩,⟨51,18,63,8⟩,⟨51,21,64,32⟩,⟨51,46,69,16⟩,⟨52,4,57,64⟩,⟨52,6,58,128⟩]

def thresholds16_372 : List Threshold := [⟨52,8,59,32⟩,⟨52,15,62,16⟩,⟨52,28,66,16⟩,⟨53,10,60,512⟩,⟨53,24,65,128⟩,⟨54,3,57,256⟩]

def thresholds16_378 : List Threshold := [⟨54,5,58,128⟩,⟨54,12,61,512⟩,⟨55,7,59,512⟩,⟨55,9,60,256⟩,⟨55,14,62,64⟩,⟨55,17,63,256⟩]

def thresholds16_384 : List Threshold := [⟨55,20,64,64⟩,⟨55,38,68,32⟩,⟨56,4,58,256⟩,⟨56,6,59,2⟩,⟨56,11,61,128⟩,⟨56,32,67,32⟩]

def thresholds16_390 : List Threshold := [⟨57,8,60,128⟩,⟨57,23,65,64⟩,⟨57,27,66,32⟩,⟨57,45,69,8⟩,⟨57,55,70,16⟩,⟨58,3,58,512⟩]

def thresholds16_396 : List Threshold := [⟨58,5,59,64⟩,⟨58,10,61,8⟩,⟨58,13,62,256⟩,⟨58,16,63,256⟩,⟨58,19,64,2⟩,⟨59,7,60,128⟩]

def thresholds16_402 : List Threshold := [⟨60,4,59,256⟩,⟨60,12,62,32⟩,⟨60,37,68,4⟩,⟨61,6,60,128⟩,⟨61,9,61,512⟩,⟨61,15,63,512⟩]

def thresholds16_408 : List Threshold := [⟨61,22,65,128⟩,⟨61,26,66,4⟩,⟨61,31,67,32⟩,⟨62,3,59,512⟩,⟨62,18,64,256⟩,⟨63,5,60,256⟩]

def thresholds16_414 : List Threshold := [⟨63,8,61,512⟩,⟨63,11,62,512⟩,⟨63,14,63,64⟩,⟨63,44,69,8⟩,⟨63,54,70,2⟩,⟨64,21,65,64⟩]

def thresholds16_420 : List Threshold := [⟨65,4,60,512⟩,⟨65,7,61,512⟩,⟨65,10,62,256⟩,⟨65,17,64,256⟩,⟨65,25,66,8⟩,⟨66,13,63,512⟩]

def thresholds16_426 : List Threshold := [⟨66,30,67,64⟩,⟨66,36,68,32⟩,⟨67,3,60,512⟩,⟨67,6,61,512⟩,⟨67,9,62,256⟩,⟨67,16,64,64⟩]

def thresholds16_432 : List Threshold := [⟨67,20,65,32⟩,⟨68,5,61,64⟩,⟨68,12,63,256⟩,⟨69,8,62,256⟩,⟨69,24,66,64⟩,⟨69,43,69,16⟩]

def thresholds16_438 : List Threshold := [⟨70,4,61,256⟩,⟨70,11,63,128⟩,⟨70,15,64,256⟩,⟨70,19,65,32⟩,⟨70,29,67,64⟩,⟨70,53,70,16⟩]

def thresholds16_444 : List Threshold := [⟨71,7,62,512⟩,⟨71,35,68,64⟩,⟨72,3,61,512⟩,⟨72,10,63,128⟩,⟨72,14,64,128⟩,⟨72,23,66,16⟩]

def thresholds16_450 : List Threshold := [⟨73,6,62,512⟩,⟨73,18,65,128⟩,⟨74,5,62,64⟩,⟨74,9,63,128⟩,⟨74,13,64,32⟩,⟨74,28,67,64⟩]

def thresholds16_456 : List Threshold := [⟨74,42,69,2⟩,⟨75,17,65,2⟩,⟨75,22,66,16⟩,⟨75,34,68,16⟩,⟨76,4,62,256⟩,⟨76,8,63,128⟩]

def thresholds16_462 : List Threshold := [⟨76,12,64,4⟩,⟨76,52,70,16⟩,⟨77,27,67,16⟩,⟨78,3,62,512⟩,⟨78,7,63,256⟩,⟨78,16,65,128⟩]

def thresholds16_468 : List Threshold := [⟨78,21,66,32⟩,⟨79,11,64,256⟩,⟨80,6,63,512⟩,⟨80,15,65,32⟩,⟨80,33,68,64⟩,⟨80,41,69,32⟩]

def thresholds16_474 : List Threshold := [⟨81,5,63,64⟩,⟨81,10,64,512⟩,⟨81,20,66,64⟩,⟨81,26,67,64⟩,⟨81,51,70,2⟩,⟨82,9,64,16⟩]

def thresholds16_480 : List Threshold := [⟨82,14,65,16⟩,⟨83,4,63,256⟩,⟨83,32,68,4⟩,⟨84,8,64,64⟩,⟨84,19,66,256⟩,⟨84,25,67,64⟩]

def thresholds16_486 : List Threshold := [⟨84,40,69,8⟩,⟨85,3,63,512⟩,⟨85,13,65,256⟩,⟨86,7,64,128⟩,⟨86,18,66,64⟩,⟨87,12,65,256⟩]

def thresholds16_492 : List Threshold := [⟨87,24,67,128⟩,⟨87,31,68,32⟩,⟨87,50,70,16⟩,⟨88,6,64,256⟩,⟨88,17,66,32⟩,⟨89,5,64,16⟩]

def thresholds16_498 : List Threshold := [⟨89,11,65,256⟩,⟨89,23,67,8⟩,⟨89,39,69,32⟩,⟨90,10,65,16⟩,⟨90,16,66,2⟩,⟨90,30,68,4⟩]

def thresholds16_504 : List Threshold := [⟨91,4,64,128⟩,⟨92,9,65,64⟩,⟨92,22,67,64⟩,⟨92,49,70,16⟩,⟨93,3,64,256⟩,⟨93,15,66,128⟩]

def thresholds16_510 : List Threshold := [⟨93,38,69,32⟩,⟨94,8,65,128⟩,⟨94,29,68,64⟩,⟨95,14,66,128⟩,⟨95,21,67,128⟩,⟨96,7,65,256⟩]

def thresholds16_516 : List Threshold := [⟨97,6,65,16⟩,⟨97,13,66,128⟩,⟨97,20,67,64⟩,⟨97,28,68,64⟩,⟨97,37,69,32⟩,⟨97,48,70,16⟩]

def thresholds16_522 : List Threshold := [⟨99,5,65,128⟩,⟨99,12,66,256⟩,⟨99,19,67,32⟩,⟨100,11,66,8⟩,⟨100,27,68,64⟩,⟨100,36,69,2⟩]

def thresholds16_528 : List Threshold := [⟨101,4,65,256⟩,⟨101,18,67,8⟩,⟨102,3,65,64⟩,⟨102,10,66,32⟩,⟨102,26,68,16⟩,⟨102,47,70,32⟩]

def thresholds16_534 : List Threshold := [⟨104,9,66,64⟩,⟨104,17,67,128⟩,⟨104,35,69,32⟩,⟨105,25,68,64⟩,⟨106,8,66,128⟩,⟨106,16,67,128⟩]

def thresholds16_540 : List Threshold := [⟨106,46,70,16⟩,⟨107,7,66,16⟩,⟨107,24,68,16⟩,⟨107,34,69,16⟩,⟨108,15,67,128⟩,⟨109,6,66,64⟩]

def thresholds16_546 : List Threshold := [⟨110,14,67,128⟩,⟨110,23,68,64⟩,⟨110,33,69,16⟩,⟨110,45,70,8⟩,⟨111,5,66,256⟩,⟨111,13,67,16⟩]

def thresholds16_552 : List Threshold := [⟨112,4,66,64⟩,⟨112,22,68,64⟩,⟨113,12,67,32⟩,⟨113,32,69,16⟩,⟨114,3,66,128⟩,⟨114,21,68,32⟩]

def thresholds16_558 : List Threshold := [⟨114,44,70,16⟩,⟨115,11,67,64⟩,⟨116,20,68,16⟩,⟨116,31,69,32⟩,⟨117,10,67,128⟩,⟨118,9,67,8⟩]

def thresholds16_564 : List Threshold := [⟨118,19,68,8⟩,⟨118,43,70,32⟩,⟨119,30,69,64⟩,⟨120,8,67,64⟩,⟨120,18,68,8⟩,⟨121,29,69,16⟩]

def thresholds16_570 : List Threshold := [⟨121,42,70,8⟩,⟨122,7,67,128⟩,⟨122,17,68,8⟩,⟨123,6,67,16⟩,⟨124,16,68,16⟩,⟨124,28,69,64⟩]

def thresholds16_576 : List Threshold := [⟨125,5,67,64⟩,⟨125,41,70,32⟩,⟨126,4,67,16⟩,⟨126,15,68,32⟩,⟨126,27,69,32⟩,⟨128,3,67,64⟩]

def thresholds16_582 : List Threshold := [⟨128,14,68,32⟩,⟨128,26,69,8⟩,⟨128,40,70,32⟩]

def band16 : List Threshold :=
  thresholds16_0 ++
  thresholds16_6 ++
  thresholds16_12 ++
  thresholds16_18 ++
  thresholds16_24 ++
  thresholds16_30 ++
  thresholds16_36 ++
  thresholds16_42 ++
  thresholds16_48 ++
  thresholds16_54 ++
  thresholds16_60 ++
  thresholds16_66 ++
  thresholds16_72 ++
  thresholds16_78 ++
  thresholds16_84 ++
  thresholds16_90 ++
  thresholds16_96 ++
  thresholds16_102 ++
  thresholds16_108 ++
  thresholds16_114 ++
  thresholds16_120 ++
  thresholds16_126 ++
  thresholds16_132 ++
  thresholds16_138 ++
  thresholds16_144 ++
  thresholds16_150 ++
  thresholds16_156 ++
  thresholds16_162 ++
  thresholds16_168 ++
  thresholds16_174 ++
  thresholds16_180 ++
  thresholds16_186 ++
  thresholds16_192 ++
  thresholds16_198 ++
  thresholds16_204 ++
  thresholds16_210 ++
  thresholds16_216 ++
  thresholds16_222 ++
  thresholds16_228 ++
  thresholds16_234 ++
  thresholds16_240 ++
  thresholds16_246 ++
  thresholds16_252 ++
  thresholds16_258 ++
  thresholds16_264 ++
  thresholds16_270 ++
  thresholds16_276 ++
  thresholds16_282 ++
  thresholds16_288 ++
  thresholds16_294 ++
  thresholds16_300 ++
  thresholds16_306 ++
  thresholds16_312 ++
  thresholds16_318 ++
  thresholds16_324 ++
  thresholds16_330 ++
  thresholds16_336 ++
  thresholds16_342 ++
  thresholds16_348 ++
  thresholds16_354 ++
  thresholds16_360 ++
  thresholds16_366 ++
  thresholds16_372 ++
  thresholds16_378 ++
  thresholds16_384 ++
  thresholds16_390 ++
  thresholds16_396 ++
  thresholds16_402 ++
  thresholds16_408 ++
  thresholds16_414 ++
  thresholds16_420 ++
  thresholds16_426 ++
  thresholds16_432 ++
  thresholds16_438 ++
  thresholds16_444 ++
  thresholds16_450 ++
  thresholds16_456 ++
  thresholds16_462 ++
  thresholds16_468 ++
  thresholds16_474 ++
  thresholds16_480 ++
  thresholds16_486 ++
  thresholds16_492 ++
  thresholds16_498 ++
  thresholds16_504 ++
  thresholds16_510 ++
  thresholds16_516 ++
  thresholds16_522 ++
  thresholds16_528 ++
  thresholds16_534 ++
  thresholds16_540 ++
  thresholds16_546 ++
  thresholds16_552 ++
  thresholds16_558 ++
  thresholds16_564 ++
  thresholds16_570 ++
  thresholds16_576 ++
  thresholds16_582

end Height2307Orders
end Pack_Z6970H2307OrderData16

section Pack_Z6970H2307OrderData17

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

namespace Height2307Orders

def thresholds17_0 : List Threshold := [⟨1,4,6,512⟩,⟨1,5,16,512⟩,⟨1,6,23,512⟩,⟨1,7,28,512⟩,⟨1,8,32,512⟩,⟨1,9,36,256⟩]

def thresholds17_6 : List Threshold := [⟨1,10,38,512⟩,⟨1,11,41,512⟩,⟨1,12,43,512⟩,⟨1,13,45,8⟩,⟨1,14,46,512⟩,⟨1,15,47,512⟩]

def thresholds17_12 : List Threshold := [⟨1,16,48,512⟩,⟨1,17,50,32⟩,⟨1,19,51,512⟩,⟨1,20,52,512⟩,⟨1,21,53,512⟩,⟨1,23,54,512⟩]

def thresholds17_18 : List Threshold := [⟨1,24,55,32⟩,⟨1,26,56,16⟩,⟨1,29,57,512⟩,⟨1,32,58,512⟩,⟨1,35,59,64⟩,⟨1,40,60,256⟩]

def thresholds17_24 : List Threshold := [⟨1,45,61,64⟩,⟨1,52,62,32⟩,⟨2,4,8,128⟩,⟨2,5,17,512⟩,⟨2,6,24,8⟩,⟨2,7,29,128⟩]

def thresholds17_30 : List Threshold := [⟨2,8,33,256⟩,⟨2,10,39,256⟩,⟨2,16,49,64⟩,⟨2,18,51,32⟩,⟨2,39,60,8⟩,⟨3,4,9,512⟩]

def thresholds17_36 : List Threshold := [⟨3,5,18,64⟩,⟨3,15,48,32⟩,⟨3,22,54,16⟩,⟨4,4,10,512⟩,⟨4,6,25,128⟩,⟨4,7,30,8⟩]

def thresholds17_42 : List Threshold := [⟨4,9,37,32⟩,⟨4,19,52,16⟩,⟨5,4,11,512⟩,⟨5,5,19,512⟩,⟨5,8,34,256⟩,⟨5,11,42,64⟩]

def thresholds17_48 : List Threshold := [⟨5,31,58,16⟩,⟨6,4,12,512⟩,⟨6,5,20,512⟩,⟨6,6,26,512⟩,⟨6,10,40,128⟩,⟨6,12,44,128⟩]

def thresholds17_54 : List Threshold := [⟨6,14,47,128⟩,⟨6,28,57,16⟩,⟨7,3,3,256⟩,⟨7,4,13,512⟩,⟨7,5,21,64⟩,⟨7,7,31,512⟩]

def thresholds17_60 : List Threshold := [⟨7,44,61,2⟩,⟨8,3,4,512⟩,⟨8,4,14,512⟩,⟨8,6,27,512⟩,⟨8,8,35,256⟩,⟨8,9,38,128⟩]

def thresholds17_66 : List Threshold := [⟨8,20,53,8⟩,⟨9,3,6,256⟩,⟨9,4,15,512⟩,⟨9,5,22,512⟩,⟨9,7,32,128⟩,⟨9,13,46,128⟩]

def thresholds17_72 : List Threshold := [⟨9,51,62,4⟩,⟨10,3,7,512⟩,⟨10,4,16,512⟩,⟨10,5,23,256⟩,⟨10,6,28,512⟩,⟨10,10,41,4⟩]

def thresholds17_78 : List Threshold := [⟨10,11,43,8⟩,⟨10,34,59,4⟩,⟨11,3,8,512⟩,⟨11,4,17,512⟩,⟨11,8,36,256⟩,⟨12,3,10,512⟩]

def thresholds17_84 : List Threshold := [⟨12,4,18,512⟩,⟨12,5,24,512⟩,⟨12,6,29,512⟩,⟨12,7,33,512⟩,⟨12,9,39,256⟩,⟨12,12,45,64⟩]

def thresholds17_90 : List Threshold := [⟨12,16,50,16⟩,⟨12,23,55,16⟩,⟨13,3,11,512⟩,⟨13,4,19,512⟩,⟨13,5,25,512⟩,⟨13,15,49,128⟩]

def thresholds17_96 : List Threshold := [⟨13,17,51,32⟩,⟨13,25,56,32⟩,⟨14,3,12,512⟩,⟨14,4,20,512⟩,⟨14,6,30,512⟩,⟨14,7,34,64⟩]

def thresholds17_102 : List Threshold := [⟨14,8,37,128⟩,⟨14,14,48,64⟩,⟨14,21,54,8⟩,⟨14,38,60,8⟩,⟨15,3,14,512⟩,⟨15,4,21,128⟩]

def thresholds17_108 : List Threshold := [⟨15,5,26,512⟩,⟨15,10,42,64⟩,⟨15,18,52,16⟩,⟨16,3,15,512⟩,⟨16,5,27,256⟩,⟨16,6,31,512⟩]

def thresholds17_114 : List Threshold := [⟨16,9,40,256⟩,⟨16,11,44,128⟩,⟨16,13,47,64⟩,⟨16,30,58,8⟩,⟨17,3,16,512⟩,⟨17,4,22,512⟩]

def thresholds17_120 : List Threshold := [⟨17,7,35,512⟩,⟨17,8,38,64⟩,⟨17,27,57,4⟩,⟨18,3,17,512⟩,⟨18,4,23,512⟩,⟨18,5,28,512⟩]

def thresholds17_126 : List Threshold := [⟨18,6,32,512⟩,⟨19,3,18,512⟩,⟨19,4,24,512⟩,⟨19,5,29,32⟩,⟨19,12,46,128⟩,⟨19,19,53,32⟩]

def thresholds17_132 : List Threshold := [⟨19,43,61,4⟩,⟨20,3,19,512⟩,⟨20,4,25,512⟩,⟨20,6,33,512⟩,⟨20,7,36,512⟩,⟨20,9,41,256⟩]

def thresholds17_138 : List Threshold := [⟨20,10,43,128⟩,⟨21,3,21,64⟩,⟨21,4,26,32⟩,⟨21,5,30,512⟩,⟨21,8,39,512⟩,⟨21,11,45,4⟩]

def thresholds17_144 : List Threshold := [⟨21,50,62,8⟩,⟨22,3,22,128⟩,⟨22,6,34,256⟩,⟨22,7,37,128⟩,⟨22,14,49,8⟩,⟨22,15,50,32⟩]

def thresholds17_150 : List Threshold := [⟨22,33,59,16⟩,⟨23,3,23,256⟩,⟨23,4,27,512⟩,⟨23,5,31,512⟩,⟨23,13,48,8⟩,⟨23,16,51,32⟩]

def thresholds17_156 : List Threshold := [⟨23,22,55,32⟩,⟨23,24,56,4⟩,⟨24,3,24,256⟩,⟨24,4,28,512⟩,⟨24,6,35,128⟩,⟨24,8,40,256⟩]

def thresholds17_162 : List Threshold := [⟨24,9,42,256⟩,⟨25,3,25,128⟩,⟨25,4,29,64⟩,⟨25,5,32,512⟩,⟨25,7,38,256⟩,⟨25,10,44,256⟩]

def thresholds17_168 : List Threshold := [⟨25,12,47,64⟩,⟨25,17,52,16⟩,⟨25,20,54,32⟩,⟨25,37,60,8⟩,⟨26,3,26,64⟩,⟨26,5,33,128⟩]

def thresholds17_174 : List Threshold := [⟨27,4,30,512⟩,⟨27,6,36,512⟩,⟨27,8,41,32⟩,⟨27,11,46,32⟩,⟨27,29,58,16⟩,⟨28,3,27,512⟩]

def thresholds17_180 : List Threshold := [⟨28,4,31,256⟩,⟨28,5,34,256⟩,⟨28,7,39,512⟩,⟨28,9,43,128⟩,⟨28,26,57,16⟩,⟨29,3,28,512⟩]

def thresholds17_186 : List Threshold := [⟨29,6,37,512⟩,⟨29,18,53,32⟩,⟨30,3,29,512⟩,⟨30,4,32,512⟩,⟨30,5,35,512⟩,⟨30,10,45,256⟩]

def thresholds17_192 : List Threshold := [⟨30,42,61,4⟩,⟨31,3,30,512⟩,⟨31,4,33,256⟩,⟨31,6,38,128⟩,⟨31,7,40,512⟩,⟨31,8,42,256⟩]

def thresholds17_198 : List Threshold := [⟨31,13,49,32⟩,⟨31,14,50,32⟩,⟨32,3,31,128⟩,⟨32,5,36,512⟩,⟨32,9,44,128⟩,⟨32,12,48,128⟩]

def thresholds17_204 : List Threshold := [⟨32,15,51,32⟩,⟨32,21,55,2⟩,⟨32,32,59,4⟩,⟨32,49,62,4⟩,⟨33,4,34,512⟩,⟨33,11,47,64⟩]

def thresholds17_210 : List Threshold := [⟨33,23,56,4⟩,⟨34,3,32,512⟩,⟨34,4,35,32⟩,⟨34,5,37,512⟩,⟨34,6,39,512⟩,⟨34,7,41,512⟩]

def thresholds17_216 : List Threshold := [⟨34,16,52,16⟩,⟨34,19,54,16⟩,⟨35,3,33,512⟩,⟨35,8,43,512⟩,⟨35,10,46,256⟩,⟨36,3,34,4⟩]

def thresholds17_222 : List Threshold := [⟨36,4,36,256⟩,⟨36,5,38,512⟩,⟨36,6,40,128⟩,⟨36,9,45,8⟩,⟨36,36,60,16⟩,⟨37,7,42,512⟩]

def thresholds17_228 : List Threshold := [⟨37,28,58,8⟩,⟨38,3,35,512⟩,⟨38,4,37,512⟩,⟨38,5,39,256⟩,⟨38,8,44,64⟩,⟨38,17,53,64⟩]

def thresholds17_234 : List Threshold := [⟨38,25,57,32⟩,⟨39,6,41,512⟩,⟨39,11,48,64⟩,⟨39,12,49,128⟩,⟨39,13,50,64⟩,⟨40,3,36,512⟩]

def thresholds17_240 : List Threshold := [⟨40,4,38,512⟩,⟨40,5,40,32⟩,⟨40,7,43,256⟩,⟨40,10,47,128⟩,⟨40,14,51,32⟩,⟨41,3,37,64⟩]

def thresholds17_246 : List Threshold := [⟨41,6,42,16⟩,⟨41,9,46,128⟩,⟨41,20,55,2⟩,⟨41,41,61,8⟩,⟨42,4,39,512⟩,⟨42,8,45,128⟩]

def thresholds17_252 : List Threshold := [⟨42,15,52,16⟩,⟨42,31,59,4⟩,⟨43,3,38,256⟩,⟨43,5,41,512⟩,⟨43,7,44,128⟩,⟨43,18,54,64⟩]

def thresholds17_258 : List Threshold := [⟨43,22,56,32⟩,⟨43,48,62,8⟩,⟨44,4,40,512⟩,⟨44,6,43,64⟩,⟨45,3,39,256⟩,⟨45,5,42,64⟩]

def thresholds17_264 : List Threshold := [⟨45,9,47,2⟩,⟨45,10,48,64⟩,⟨45,11,49,32⟩,⟨46,4,41,128⟩,⟨46,8,46,128⟩,⟨46,12,50,128⟩]

def thresholds17_270 : List Threshold := [⟨46,16,53,64⟩,⟨46,35,60,8⟩,⟨47,3,40,256⟩,⟨47,6,44,64⟩,⟨47,7,45,512⟩,⟨47,13,51,32⟩]

def thresholds17_276 : List Threshold := [⟨47,24,57,16⟩,⟨47,27,58,32⟩,⟨48,5,43,256⟩,⟨49,3,41,64⟩,⟨49,4,42,512⟩,⟨49,14,52,16⟩]

def thresholds17_282 : List Threshold := [⟨50,7,46,64⟩,⟨50,8,47,64⟩,⟨50,9,48,32⟩,⟨50,17,54,4⟩,⟨50,19,55,64⟩,⟨51,4,43,128⟩]

def thresholds17_288 : List Threshold := [⟨51,5,44,256⟩,⟨51,6,45,512⟩,⟨51,10,49,128⟩,⟨51,21,56,16⟩,⟨51,40,61,4⟩,⟨52,3,42,512⟩]

def thresholds17_294 : List Threshold := [⟨52,11,50,128⟩,⟨52,30,59,16⟩,⟨53,12,51,64⟩,⟨53,15,53,64⟩,⟨53,47,62,2⟩,⟨54,3,43,128⟩]

def thresholds17_300 : List Threshold := [⟨54,4,44,256⟩,⟨54,5,45,256⟩,⟨54,6,46,128⟩,⟨54,7,47,64⟩,⟨55,8,48,256⟩,⟨55,9,49,32⟩]

def thresholds17_306 : List Threshold := [⟨55,13,52,16⟩,⟨55,23,57,4⟩,⟨55,26,58,4⟩,⟨56,10,50,16⟩,⟨56,34,60,16⟩,⟨57,3,44,256⟩]

def thresholds17_312 : List Threshold := [⟨57,4,45,256⟩,⟨57,5,46,64⟩,⟨57,16,54,16⟩,⟨57,18,55,32⟩,⟨58,6,47,256⟩,⟨58,7,48,32⟩]

def thresholds17_318 : List Threshold := [⟨58,11,51,64⟩,⟨59,8,49,32⟩,⟨59,14,53,64⟩,⟨59,20,56,32⟩,⟨60,3,45,512⟩,⟨60,4,46,64⟩]

def thresholds17_324 : List Threshold := [⟨61,5,47,256⟩,⟨61,9,50,128⟩,⟨61,12,52,128⟩,⟨61,29,59,16⟩,⟨61,39,61,8⟩,⟨62,6,48,256⟩]

def thresholds17_330 : List Threshold := [⟨63,3,46,128⟩,⟨63,7,49,128⟩,⟨63,10,51,128⟩,⟨63,15,54,16⟩,⟨63,22,57,16⟩,⟨63,46,62,2⟩]

def thresholds17_336 : List Threshold := [⟨64,4,47,256⟩,⟨64,8,50,16⟩,⟨64,13,53,64⟩,⟨64,17,55,64⟩,⟨64,25,58,32⟩,⟨65,5,48,256⟩]

def thresholds17_342 : List Threshold := [⟨65,11,52,64⟩,⟨65,33,60,16⟩,⟨66,3,47,2⟩,⟨66,6,49,128⟩,⟨66,9,51,8⟩,⟨66,19,56,64⟩]

def thresholds17_348 : List Threshold := [⟨68,4,48,256⟩,⟨68,7,50,128⟩,⟨68,14,54,4⟩,⟨69,5,49,128⟩,⟨69,10,52,64⟩,⟨69,12,53,128⟩]

def thresholds17_354 : List Threshold := [⟨69,16,55,16⟩,⟨69,28,59,16⟩,⟨70,3,48,64⟩,⟨70,8,51,128⟩,⟨70,21,57,16⟩,⟨70,38,61,8⟩]

def thresholds17_360 : List Threshold := [⟨71,6,50,128⟩,⟨71,24,58,16⟩,⟨72,4,49,128⟩,⟨72,18,56,64⟩,⟨72,55,63,4⟩,⟨73,7,51,64⟩]

def thresholds17_366 : List Threshold := [⟨73,9,52,128⟩,⟨73,11,53,128⟩,⟨73,13,54,32⟩,⟨73,32,60,8⟩,⟨73,45,62,8⟩,⟨74,3,49,8⟩]

def thresholds17_372 : List Threshold := [⟨74,5,50,128⟩,⟨74,15,55,16⟩,⟨76,6,51,64⟩,⟨76,8,52,64⟩,⟨76,10,53,16⟩,⟨76,20,57,8⟩]

def thresholds17_378 : List Threshold := [⟨77,4,50,256⟩,⟨77,12,54,32⟩,⟨77,17,56,32⟩,⟨77,27,59,32⟩,⟨78,23,58,16⟩,⟨79,3,50,64⟩]

def thresholds17_384 : List Threshold := [⟨79,5,51,64⟩,⟨79,7,52,32⟩,⟨79,14,55,64⟩,⟨79,37,61,8⟩,⟨80,9,53,128⟩,⟨81,11,54,64⟩]

def thresholds17_390 : List Threshold := [⟨81,31,60,8⟩,⟨82,4,51,128⟩,⟨82,6,52,64⟩,⟨82,16,56,32⟩,⟨82,19,57,32⟩,⟨82,44,62,4⟩]

def thresholds17_396 : List Threshold := [⟨82,54,63,8⟩,⟨83,8,53,64⟩,⟨83,13,55,64⟩,⟨84,3,51,32⟩,⟨84,10,54,16⟩,⟨84,22,58,16⟩]

def thresholds17_402 : List Threshold := [⟨84,26,59,32⟩,⟨85,5,52,128⟩,⟨86,7,53,64⟩,⟨86,15,56,16⟩,⟨87,4,52,2⟩,⟨87,12,55,64⟩]

def thresholds17_408 : List Threshold := [⟨87,18,57,32⟩,⟨87,36,61,8⟩,⟨88,9,54,128⟩,⟨88,30,60,2⟩,⟨89,6,53,128⟩,⟨90,3,52,64⟩]

def thresholds17_414 : List Threshold := [⟨90,11,55,32⟩,⟨90,14,56,16⟩,⟨90,21,58,32⟩,⟨90,25,59,16⟩,⟨91,5,53,8⟩,⟨91,8,54,128⟩]

def thresholds17_420 : List Threshold := [⟨91,17,57,4⟩,⟨91,43,62,8⟩,⟨91,53,63,4⟩,⟨93,10,55,8⟩,⟨94,4,53,64⟩,⟨94,7,54,128⟩]

def thresholds17_426 : List Threshold := [⟨94,13,56,32⟩,⟨95,20,58,32⟩,⟨95,29,60,4⟩,⟨95,35,61,16⟩,⟨96,3,53,4⟩,⟨96,6,54,32⟩]

def thresholds17_432 : List Threshold := [⟨96,9,55,2⟩,⟨96,16,57,64⟩,⟨96,24,59,32⟩,⟨97,12,56,8⟩,⟨99,5,54,64⟩,⟨99,8,55,8⟩]

def thresholds17_438 : List Threshold := [⟨99,15,57,4⟩,⟨99,19,58,16⟩,⟨99,42,62,4⟩,⟨100,52,63,4⟩,⟨101,4,54,8⟩,⟨101,11,56,64⟩]

def thresholds17_444 : List Threshold := [⟨101,23,59,16⟩,⟨102,7,55,32⟩,⟨102,28,60,32⟩,⟨102,34,61,8⟩,⟨103,14,57,32⟩,⟨103,18,58,4⟩]

def thresholds17_450 : List Threshold := [⟨104,3,54,64⟩,⟨104,10,56,64⟩,⟨105,6,55,64⟩,⟨106,13,57,4⟩,⟨106,22,59,16⟩,⟨107,5,55,8⟩]

def thresholds17_456 : List Threshold := [⟨107,9,56,64⟩,⟨107,17,58,8⟩,⟨107,27,60,4⟩,⟨107,41,62,8⟩,⟨109,8,56,2⟩,⟨109,33,61,16⟩]

def thresholds17_462 : List Threshold := [⟨109,51,63,8⟩,⟨110,4,55,64⟩,⟨110,12,57,64⟩,⟨110,21,59,2⟩,⟨111,16,58,16⟩,⟨112,3,55,16⟩]

def thresholds17_468 : List Threshold := [⟨112,7,56,32⟩,⟨113,11,57,64⟩,⟨113,26,60,32⟩,⟨114,40,62,2⟩,⟨115,6,56,64⟩,⟨115,15,58,64⟩]

def thresholds17_474 : List Threshold := [⟨115,20,59,32⟩,⟨115,32,61,8⟩,⟨116,10,57,64⟩,⟨117,5,56,16⟩,⟨117,25,60,1⟩,⟨117,50,63,4⟩]

def thresholds17_480 : List Threshold := [⟨118,14,58,32⟩,⟨119,9,57,64⟩,⟨119,19,59,32⟩,⟨120,4,56,64⟩,⟨121,8,57,16⟩,⟨121,13,58,32⟩]

def thresholds17_486 : List Threshold := [⟨121,31,61,16⟩,⟨121,39,62,2⟩,⟨122,3,56,32⟩,⟨122,18,59,8⟩,⟨122,24,60,16⟩,⟨124,7,57,64⟩]

def thresholds17_492 : List Threshold := [⟨124,12,58,32⟩,⟨125,49,63,4⟩,⟨126,6,57,8⟩,⟨126,17,59,32⟩,⟨126,23,60,8⟩,⟨126,30,61,8⟩]

def thresholds17_498 : List Threshold := [⟨127,11,58,32⟩,⟨128,38,62,8⟩,⟨129,5,57,64⟩,⟨129,16,59,16⟩,⟨130,10,58,32⟩,⟨130,22,60,8⟩]

def thresholds17_504 : List Threshold := [⟨131,4,57,16⟩,⟨131,29,61,8⟩,⟨132,9,58,2⟩,⟨132,15,59,8⟩,⟨132,48,63,1⟩,⟨134,3,57,64⟩]

def thresholds17_510 : List Threshold := [⟨134,21,60,16⟩,⟨134,37,62,8⟩,⟨135,8,58,16⟩,⟨135,14,59,4⟩,⟨136,28,61,16⟩,⟨138,7,58,64⟩]

def thresholds17_516 : List Threshold := [⟨138,13,59,8⟩,⟨138,20,60,32⟩,⟨140,6,58,16⟩,⟨140,27,61,8⟩,⟨140,36,62,16⟩,⟨140,47,63,8⟩]

def thresholds17_522 : List Threshold := [⟨141,12,59,16⟩,⟨141,19,60,8⟩]

def band17 : List Threshold :=
  thresholds17_0 ++
  thresholds17_6 ++
  thresholds17_12 ++
  thresholds17_18 ++
  thresholds17_24 ++
  thresholds17_30 ++
  thresholds17_36 ++
  thresholds17_42 ++
  thresholds17_48 ++
  thresholds17_54 ++
  thresholds17_60 ++
  thresholds17_66 ++
  thresholds17_72 ++
  thresholds17_78 ++
  thresholds17_84 ++
  thresholds17_90 ++
  thresholds17_96 ++
  thresholds17_102 ++
  thresholds17_108 ++
  thresholds17_114 ++
  thresholds17_120 ++
  thresholds17_126 ++
  thresholds17_132 ++
  thresholds17_138 ++
  thresholds17_144 ++
  thresholds17_150 ++
  thresholds17_156 ++
  thresholds17_162 ++
  thresholds17_168 ++
  thresholds17_174 ++
  thresholds17_180 ++
  thresholds17_186 ++
  thresholds17_192 ++
  thresholds17_198 ++
  thresholds17_204 ++
  thresholds17_210 ++
  thresholds17_216 ++
  thresholds17_222 ++
  thresholds17_228 ++
  thresholds17_234 ++
  thresholds17_240 ++
  thresholds17_246 ++
  thresholds17_252 ++
  thresholds17_258 ++
  thresholds17_264 ++
  thresholds17_270 ++
  thresholds17_276 ++
  thresholds17_282 ++
  thresholds17_288 ++
  thresholds17_294 ++
  thresholds17_300 ++
  thresholds17_306 ++
  thresholds17_312 ++
  thresholds17_318 ++
  thresholds17_324 ++
  thresholds17_330 ++
  thresholds17_336 ++
  thresholds17_342 ++
  thresholds17_348 ++
  thresholds17_354 ++
  thresholds17_360 ++
  thresholds17_366 ++
  thresholds17_372 ++
  thresholds17_378 ++
  thresholds17_384 ++
  thresholds17_390 ++
  thresholds17_396 ++
  thresholds17_402 ++
  thresholds17_408 ++
  thresholds17_414 ++
  thresholds17_420 ++
  thresholds17_426 ++
  thresholds17_432 ++
  thresholds17_438 ++
  thresholds17_444 ++
  thresholds17_450 ++
  thresholds17_456 ++
  thresholds17_462 ++
  thresholds17_468 ++
  thresholds17_474 ++
  thresholds17_480 ++
  thresholds17_486 ++
  thresholds17_492 ++
  thresholds17_498 ++
  thresholds17_504 ++
  thresholds17_510 ++
  thresholds17_516 ++
  thresholds17_522

end Height2307Orders
end Pack_Z6970H2307OrderData17

section Pack_Z6970H2307OrderData18

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

namespace Height2307Orders

def thresholds18_0 : List Threshold := [⟨1,3,8,512⟩,⟨1,4,20,512⟩,⟨1,5,29,16⟩,⟨1,6,35,512⟩,⟨1,7,40,16⟩,⟨1,8,43,512⟩]

def thresholds18_6 : List Threshold := [⟨1,9,46,512⟩,⟨1,10,49,512⟩,⟨1,11,51,512⟩,⟨1,12,53,512⟩,⟨1,13,55,64⟩,⟨1,14,56,512⟩]

def thresholds18_12 : List Threshold := [⟨1,15,57,512⟩,⟨1,16,58,512⟩,⟨1,17,59,512⟩,⟨1,18,60,512⟩,⟨1,19,61,512⟩,⟨1,20,62,512⟩]

def thresholds18_18 : List Threshold := [⟨1,22,63,512⟩,⟨1,23,64,4⟩,⟨1,26,65,512⟩,⟨1,28,66,512⟩,⟨1,31,67,512⟩,⟨1,34,68,256⟩]

def thresholds18_24 : List Threshold := [⟨1,38,69,64⟩,⟨1,44,70,256⟩,⟨1,51,71,256⟩,⟨2,3,10,512⟩,⟨2,4,21,512⟩,⟨2,8,44,512⟩]

def thresholds18_30 : List Threshold := [⟨2,9,47,512⟩,⟨2,25,65,64⟩,⟨3,3,12,512⟩,⟨3,4,23,64⟩,⟨3,5,30,512⟩,⟨3,6,36,512⟩]

def thresholds18_36 : List Threshold := [⟨3,11,52,64⟩,⟨3,16,59,4⟩,⟨3,30,67,4⟩,⟨3,43,70,4⟩,⟨3,50,71,2⟩,⟨4,3,14,32⟩]

def thresholds18_42 : List Threshold := [⟨4,4,24,512⟩,⟨4,5,31,512⟩,⟨4,6,37,256⟩,⟨4,7,41,512⟩,⟨4,10,50,512⟩,⟨4,12,54,16⟩]

def thresholds18_48 : List Threshold := [⟨4,15,58,64⟩,⟨4,17,60,128⟩,⟨4,21,63,32⟩,⟨5,3,15,512⟩,⟨5,4,25,512⟩,⟨5,5,32,512⟩]

def thresholds18_54 : List Threshold := [⟨5,8,45,512⟩,⟨5,9,48,256⟩,⟨5,14,57,16⟩,⟨5,27,66,16⟩,⟨6,3,17,512⟩,⟨6,4,26,512⟩]

def thresholds18_60 : List Threshold := [⟨6,5,33,512⟩,⟨6,6,38,512⟩,⟨6,7,42,512⟩,⟨6,18,61,128⟩,⟨7,3,19,512⟩,⟨7,4,27,512⟩]

def thresholds18_66 : List Threshold := [⟨7,5,34,64⟩,⟨7,8,46,128⟩,⟨7,13,56,16⟩,⟨7,33,68,2⟩,⟨8,3,20,512⟩,⟨8,4,28,512⟩]

def thresholds18_72 : List Threshold := [⟨8,6,39,512⟩,⟨8,7,43,512⟩,⟨8,9,49,64⟩,⟨8,10,51,512⟩,⟨8,11,53,256⟩,⟨9,3,22,512⟩]

def thresholds18_78 : List Threshold := [⟨9,4,29,512⟩,⟨9,5,35,512⟩,⟨9,6,40,256⟩,⟨9,19,62,128⟩,⟨10,3,23,512⟩,⟨10,4,30,512⟩]

def thresholds18_84 : List Threshold := [⟨10,5,36,512⟩,⟨10,7,44,512⟩,⟨10,8,47,512⟩,⟨10,12,55,256⟩,⟨10,37,69,32⟩,⟨11,3,25,512⟩]

def thresholds18_90 : List Threshold := [⟨11,4,31,512⟩,⟨11,5,37,256⟩,⟨11,6,41,512⟩,⟨11,22,64,64⟩,⟨11,24,65,32⟩,⟨12,3,26,512⟩]

def thresholds18_96 : List Threshold := [⟨12,4,32,512⟩,⟨12,7,45,512⟩,⟨12,9,50,512⟩,⟨12,10,52,512⟩,⟨12,15,59,32⟩,⟨13,3,28,512⟩]

def thresholds18_102 : List Threshold := [⟨13,4,33,512⟩,⟨13,5,38,512⟩,⟨13,6,42,512⟩,⟨13,8,48,512⟩,⟨13,11,54,512⟩,⟨13,14,58,256⟩]

def thresholds18_108 : List Threshold := [⟨13,16,60,128⟩,⟨13,20,63,32⟩,⟨13,29,67,32⟩,⟨13,42,70,8⟩,⟨13,49,71,2⟩,⟨14,3,29,512⟩]

def thresholds18_114 : List Threshold := [⟨14,4,34,512⟩,⟨14,5,39,512⟩,⟨14,7,46,32⟩,⟨14,13,57,256⟩,⟨14,17,61,16⟩,⟨15,3,30,512⟩]

def thresholds18_120 : List Threshold := [⟨15,4,35,512⟩,⟨15,5,40,64⟩,⟨15,6,43,512⟩,⟨15,9,51,256⟩,⟨15,26,66,64⟩,⟨16,3,32,512⟩]

def thresholds18_126 : List Threshold := [⟨16,4,36,512⟩,⟨16,6,44,128⟩,⟨16,8,49,512⟩,⟨16,10,53,512⟩,⟨16,12,56,512⟩,⟨17,3,33,512⟩]

def thresholds18_132 : List Threshold := [⟨17,4,37,512⟩,⟨17,5,41,512⟩,⟨17,7,47,512⟩,⟨17,18,62,32⟩,⟨17,32,68,16⟩,⟨18,3,34,512⟩]

def thresholds18_138 : List Threshold := [⟨18,4,38,512⟩,⟨18,5,42,256⟩,⟨18,6,45,256⟩,⟨18,11,55,512⟩,⟨19,3,35,512⟩,⟨19,4,39,512⟩]

def thresholds18_144 : List Threshold := [⟨19,7,48,512⟩,⟨19,8,50,512⟩,⟨19,9,52,512⟩,⟨19,36,69,8⟩,⟨20,3,36,512⟩,⟨20,4,40,512⟩]

def thresholds18_150 : List Threshold := [⟨20,5,43,512⟩,⟨20,6,46,512⟩,⟨20,10,54,512⟩,⟨20,13,58,16⟩,⟨20,14,59,64⟩,⟨20,21,64,128⟩]

def thresholds18_156 : List Threshold := [⟨20,23,65,32⟩,⟨21,3,37,512⟩,⟨21,4,41,256⟩,⟨21,5,44,128⟩,⟨21,8,51,8⟩,⟨21,12,57,64⟩]

def thresholds18_162 : List Threshold := [⟨21,15,60,128⟩,⟨22,3,38,512⟩,⟨22,6,47,512⟩,⟨22,7,49,512⟩,⟨22,9,53,128⟩,⟨22,16,61,32⟩]

def thresholds18_168 : List Threshold := [⟨22,19,63,128⟩,⟨22,28,67,32⟩,⟨23,3,39,512⟩,⟨23,4,42,512⟩,⟨23,5,45,512⟩,⟨23,11,56,512⟩]

def thresholds18_174 : List Threshold := [⟨23,25,66,16⟩,⟨23,41,70,16⟩,⟨23,48,71,8⟩,⟨24,3,40,512⟩,⟨24,4,43,512⟩,⟨24,6,48,512⟩]

def thresholds18_180 : List Threshold := [⟨24,7,50,512⟩,⟨24,10,55,128⟩,⟨25,3,41,512⟩,⟨25,4,44,512⟩,⟨25,5,46,512⟩,⟨25,8,52,512⟩]

def thresholds18_186 : List Threshold := [⟨25,17,62,64⟩,⟨26,3,42,512⟩,⟨26,5,47,256⟩,⟨26,6,49,256⟩,⟨26,9,54,512⟩,⟨26,31,68,32⟩]

def thresholds18_192 : List Threshold := [⟨27,3,43,512⟩,⟨27,4,45,512⟩,⟨27,7,51,512⟩,⟨27,12,58,128⟩,⟨27,13,59,64⟩,⟨28,3,44,64⟩]

def thresholds18_198 : List Threshold := [⟨28,4,46,512⟩,⟨28,5,48,512⟩,⟨28,6,50,64⟩,⟨28,8,53,512⟩,⟨28,11,57,512⟩,⟨28,14,60,128⟩]

def thresholds18_204 : List Threshold := [⟨28,20,64,128⟩,⟨28,22,65,32⟩,⟨28,35,69,16⟩,⟨29,7,52,256⟩,⟨29,10,56,512⟩,⟨29,15,61,16⟩]

def thresholds18_210 : List Threshold := [⟨29,18,63,32⟩,⟨30,3,45,512⟩,⟨30,4,47,512⟩,⟨30,5,49,512⟩,⟨30,9,55,512⟩,⟨30,27,67,8⟩]

def thresholds18_216 : List Threshold := [⟨31,3,46,512⟩,⟨31,4,48,64⟩,⟨31,6,51,512⟩,⟨31,8,54,512⟩,⟨31,24,66,8⟩,⟨32,5,50,512⟩]

def thresholds18_222 : List Threshold := [⟨32,7,53,512⟩,⟨32,16,62,64⟩,⟨32,40,70,16⟩,⟨32,47,71,4⟩,⟨33,3,47,512⟩,⟨33,4,49,512⟩]

def thresholds18_228 : List Threshold := [⟨33,6,52,512⟩,⟨33,9,56,4⟩,⟨33,10,57,256⟩,⟨33,11,58,256⟩,⟨33,12,59,128⟩,⟨34,3,48,256⟩]

def thresholds18_234 : List Threshold := [⟨34,5,51,512⟩,⟨34,8,55,256⟩,⟨34,13,60,128⟩,⟨34,30,68,8⟩,⟨35,4,50,512⟩,⟨35,7,54,512⟩]

def thresholds18_240 : List Threshold := [⟨35,19,64,64⟩,⟨36,3,49,512⟩,⟨36,5,52,128⟩,⟨36,6,53,512⟩,⟨36,14,61,256⟩,⟨36,17,63,64⟩]

def thresholds18_246 : List Threshold := [⟨36,21,65,128⟩,⟨37,4,51,512⟩,⟨37,9,57,4⟩,⟨37,34,69,32⟩,⟨38,3,50,512⟩,⟨38,6,54,256⟩]

def thresholds18_252 : List Threshold := [⟨38,7,55,512⟩,⟨38,8,56,512⟩,⟨38,10,58,512⟩,⟨38,11,59,64⟩,⟨38,15,62,32⟩,⟨38,26,67,16⟩]

def thresholds18_258 : List Threshold := [⟨39,4,52,256⟩,⟨39,5,53,512⟩,⟨39,12,60,64⟩,⟨39,23,66,64⟩,⟨40,3,51,512⟩,⟨40,39,70,8⟩]

def thresholds18_264 : List Threshold := [⟨41,4,53,8⟩,⟨41,5,54,256⟩,⟨41,6,55,256⟩,⟨41,7,56,256⟩,⟨41,8,57,128⟩,⟨41,13,61,128⟩]

def thresholds18_270 : List Threshold := [⟨41,18,64,16⟩,⟨41,46,71,8⟩,⟨42,3,52,512⟩,⟨42,9,58,512⟩,⟨42,10,59,8⟩,⟨42,16,63,64⟩]

def thresholds18_276 : List Threshold := [⟨42,20,65,16⟩,⟨42,29,68,16⟩,⟨44,3,53,512⟩,⟨44,4,54,512⟩,⟨44,5,55,512⟩,⟨44,6,56,256⟩]

def thresholds18_282 : List Threshold := [⟨44,11,60,256⟩,⟨44,14,62,256⟩,⟨45,7,57,512⟩,⟨45,8,58,128⟩,⟨45,25,67,4⟩,⟨45,33,69,32⟩]

def thresholds18_288 : List Threshold := [⟨46,3,54,32⟩,⟨46,9,59,128⟩,⟨46,12,61,256⟩,⟨46,22,66,64⟩,⟨47,4,55,512⟩,⟨47,5,56,512⟩]

def thresholds18_294 : List Threshold := [⟨47,15,63,32⟩,⟨47,17,64,32⟩,⟨47,55,72,8⟩,⟨48,6,57,512⟩,⟨48,7,58,64⟩,⟨48,10,60,512⟩]

def thresholds18_300 : List Threshold := [⟨48,13,62,32⟩,⟨48,19,65,4⟩,⟨48,38,70,2⟩,⟨49,3,55,512⟩,⟨49,8,59,16⟩,⟨49,28,68,4⟩]

def thresholds18_306 : List Threshold := [⟨50,4,56,512⟩,⟨50,5,57,128⟩,⟨50,11,61,512⟩,⟨50,45,71,16⟩,⟨51,6,58,256⟩,⟨51,9,60,256⟩]

def thresholds18_312 : List Threshold := [⟨52,3,56,512⟩,⟨52,7,59,32⟩,⟨52,12,62,32⟩,⟨52,14,63,128⟩,⟨52,16,64,32⟩,⟨52,21,66,64⟩]

def thresholds18_318 : List Threshold := [⟨52,24,67,32⟩,⟨52,32,69,8⟩,⟨53,4,57,512⟩,⟨53,10,61,128⟩,⟨54,5,58,512⟩,⟨54,8,60,128⟩]

def thresholds18_324 : List Threshold := [⟨54,18,65,64⟩,⟨55,3,57,256⟩,⟨55,6,59,128⟩,⟨56,4,58,128⟩,⟨56,9,61,64⟩,⟨56,11,62,256⟩]

def thresholds18_330 : List Threshold := [⟨56,13,63,128⟩,⟨56,27,68,16⟩,⟨56,37,70,8⟩,⟨56,54,72,16⟩,⟨57,7,60,256⟩,⟨57,15,64,128⟩]

def thresholds18_336 : List Threshold := [⟨57,20,66,4⟩,⟨58,3,58,4⟩,⟨58,5,59,512⟩,⟨58,23,67,16⟩,⟨58,44,71,16⟩,⟨59,8,61,64⟩]

def thresholds18_342 : List Threshold := [⟨59,10,62,128⟩,⟨59,17,65,128⟩,⟨59,31,69,8⟩,⟨60,4,59,256⟩,⟨60,6,60,512⟩,⟨60,12,63,256⟩]

def thresholds18_348 : List Threshold := [⟨61,14,64,256⟩,⟨62,3,59,64⟩,⟨62,5,60,256⟩,⟨62,7,61,256⟩,⟨62,9,62,128⟩,⟨62,19,66,8⟩]

def thresholds18_354 : List Threshold := [⟨62,26,68,4⟩,⟨63,11,63,256⟩,⟨63,16,65,64⟩,⟨63,36,70,2⟩,⟨64,4,60,64⟩,⟨64,6,61,16⟩]

def thresholds18_360 : List Threshold := [⟨64,13,64,32⟩,⟨64,22,67,64⟩,⟨64,53,72,8⟩,⟨65,8,62,256⟩,⟨65,43,71,2⟩,⟨66,10,63,256⟩]

def thresholds18_366 : List Threshold := [⟨66,30,69,32⟩,⟨67,3,60,512⟩,⟨67,5,61,256⟩,⟨67,7,62,4⟩,⟨67,12,64,2⟩,⟨67,15,65,128⟩]

def thresholds18_372 : List Threshold := [⟨67,18,66,64⟩,⟨68,25,68,16⟩,⟨69,4,61,128⟩,⟨69,9,63,256⟩,⟨69,21,67,64⟩,⟨70,6,62,256⟩]

def thresholds18_378 : List Threshold := [⟨70,14,65,32⟩,⟨70,35,70,8⟩,⟨71,3,61,64⟩,⟨71,8,63,64⟩,⟨71,11,64,256⟩,⟨71,17,66,128⟩]

def thresholds18_384 : List Threshold := [⟨72,5,62,64⟩,⟨72,29,69,32⟩,⟨72,52,72,8⟩,⟨73,10,64,32⟩,⟨73,13,65,8⟩,⟨73,20,67,32⟩]

def thresholds18_390 : List Threshold := [⟨73,24,68,8⟩,⟨73,42,71,16⟩,⟨74,4,62,16⟩,⟨74,7,63,256⟩,⟨74,16,66,8⟩,⟨76,6,63,128⟩]

def thresholds18_396 : List Threshold := [⟨76,9,64,128⟩,⟨76,12,65,16⟩,⟨77,3,62,512⟩,⟨77,19,67,32⟩,⟨77,34,70,32⟩,⟨78,5,63,32⟩]

def thresholds18_402 : List Threshold := [⟨78,15,66,128⟩,⟨78,23,68,32⟩,⟨78,28,69,64⟩,⟨79,8,64,256⟩,⟨79,11,65,32⟩,⟨80,41,71,16⟩]

def thresholds18_408 : List Threshold := [⟨80,51,72,16⟩,⟨81,4,63,512⟩,⟨81,7,64,128⟩,⟨81,14,66,64⟩,⟨81,18,67,64⟩,⟨82,10,65,128⟩]

def thresholds18_414 : List Threshold := [⟨82,22,68,16⟩,⟨83,3,63,256⟩,⟨83,6,64,64⟩,⟨83,27,69,64⟩,⟨83,33,70,32⟩,⟨84,9,65,8⟩]

def thresholds18_420 : List Threshold := [⟨84,13,66,128⟩,⟨84,17,67,32⟩,⟨85,5,64,16⟩,⟨86,21,68,16⟩,⟨86,40,71,4⟩,⟨87,8,65,128⟩]

def thresholds18_426 : List Threshold := [⟨87,12,66,128⟩,⟨87,16,67,16⟩,⟨87,26,69,8⟩,⟨87,50,72,8⟩,⟨88,4,64,256⟩,⟨88,32,70,8⟩]

def thresholds18_432 : List Threshold := [⟨89,7,65,64⟩,⟨89,11,66,32⟩,⟨90,3,64,256⟩,⟨90,15,67,8⟩,⟨90,20,68,64⟩,⟨91,6,65,16⟩]

def thresholds18_438 : List Threshold := [⟨92,10,66,128⟩,⟨92,25,69,64⟩,⟨92,39,71,1⟩,⟨93,14,67,32⟩,⟨93,19,68,16⟩,⟨93,31,70,2⟩]

def thresholds18_444 : List Threshold := [⟨94,5,65,256⟩,⟨94,9,66,32⟩,⟨94,49,72,8⟩,⟨96,4,65,256⟩,⟨96,13,67,64⟩,⟨96,18,68,1⟩]

def thresholds18_450 : List Threshold := [⟨96,24,69,64⟩,⟨97,8,66,256⟩,⟨98,3,65,256⟩,⟨98,30,70,16⟩,⟨98,38,71,4⟩,⟨99,7,66,128⟩]

def thresholds18_456 : List Threshold := [⟨99,12,67,128⟩,⟨99,23,69,8⟩,⟨100,17,68,128⟩,⟨101,6,66,64⟩,⟨101,11,67,64⟩,⟨101,48,72,16⟩]

def thresholds18_462 : List Threshold := [⟨102,16,68,8⟩,⟨103,5,66,64⟩,⟨103,10,67,4⟩,⟨103,22,69,32⟩,⟨103,29,70,32⟩,⟨104,37,71,16⟩]

def thresholds18_468 : List Threshold := [⟨105,4,66,64⟩,⟨105,15,68,32⟩,⟨106,9,67,128⟩,⟨106,21,69,32⟩,⟨107,3,66,64⟩,⟨107,28,70,32⟩]

def thresholds18_474 : List Threshold := [⟨107,47,72,8⟩,⟨108,8,67,64⟩,⟨108,14,68,64⟩,⟨109,20,69,16⟩,⟨109,36,71,16⟩,⟨110,7,67,32⟩]

def thresholds18_480 : List Threshold := [⟨110,13,68,16⟩,⟨111,27,70,64⟩,⟨112,6,67,32⟩,⟨112,19,69,16⟩,⟨113,12,68,64⟩,⟨113,46,72,8⟩]

def thresholds18_486 : List Threshold := [⟨114,5,67,16⟩,⟨114,26,70,16⟩,⟨114,35,71,32⟩,⟨115,11,68,32⟩,⟨115,18,69,32⟩,⟨116,4,67,32⟩]

def thresholds18_492 : List Threshold := [⟨117,10,68,8⟩,⟨118,3,67,32⟩,⟨118,17,69,64⟩,⟨118,25,70,64⟩,⟨118,34,71,16⟩,⟨119,45,72,16⟩]

def thresholds18_498 : List Threshold := [⟨120,9,68,128⟩,⟨120,16,69,4⟩,⟨121,24,70,32⟩,⟨122,8,68,64⟩,⟨122,33,71,8⟩,⟨123,15,69,32⟩]

def thresholds18_504 : List Threshold := [⟨124,7,68,64⟩,⟨124,23,70,32⟩,⟨124,44,72,8⟩,⟨125,14,69,4⟩,⟨126,6,68,64⟩,⟨126,32,71,16⟩]

def thresholds18_510 : List Threshold := [⟨127,22,70,32⟩,⟨128,5,68,64⟩,⟨128,13,69,64⟩,⟨129,43,72,8⟩,⟨130,4,68,64⟩,⟨130,12,69,32⟩]

def thresholds18_516 : List Threshold := [⟨130,21,70,32⟩,⟨130,31,71,32⟩,⟨132,3,68,64⟩,⟨132,11,69,8⟩,⟨133,20,70,64⟩,⟨133,30,71,8⟩]

def band18 : List Threshold :=
  thresholds18_0 ++
  thresholds18_6 ++
  thresholds18_12 ++
  thresholds18_18 ++
  thresholds18_24 ++
  thresholds18_30 ++
  thresholds18_36 ++
  thresholds18_42 ++
  thresholds18_48 ++
  thresholds18_54 ++
  thresholds18_60 ++
  thresholds18_66 ++
  thresholds18_72 ++
  thresholds18_78 ++
  thresholds18_84 ++
  thresholds18_90 ++
  thresholds18_96 ++
  thresholds18_102 ++
  thresholds18_108 ++
  thresholds18_114 ++
  thresholds18_120 ++
  thresholds18_126 ++
  thresholds18_132 ++
  thresholds18_138 ++
  thresholds18_144 ++
  thresholds18_150 ++
  thresholds18_156 ++
  thresholds18_162 ++
  thresholds18_168 ++
  thresholds18_174 ++
  thresholds18_180 ++
  thresholds18_186 ++
  thresholds18_192 ++
  thresholds18_198 ++
  thresholds18_204 ++
  thresholds18_210 ++
  thresholds18_216 ++
  thresholds18_222 ++
  thresholds18_228 ++
  thresholds18_234 ++
  thresholds18_240 ++
  thresholds18_246 ++
  thresholds18_252 ++
  thresholds18_258 ++
  thresholds18_264 ++
  thresholds18_270 ++
  thresholds18_276 ++
  thresholds18_282 ++
  thresholds18_288 ++
  thresholds18_294 ++
  thresholds18_300 ++
  thresholds18_306 ++
  thresholds18_312 ++
  thresholds18_318 ++
  thresholds18_324 ++
  thresholds18_330 ++
  thresholds18_336 ++
  thresholds18_342 ++
  thresholds18_348 ++
  thresholds18_354 ++
  thresholds18_360 ++
  thresholds18_366 ++
  thresholds18_372 ++
  thresholds18_378 ++
  thresholds18_384 ++
  thresholds18_390 ++
  thresholds18_396 ++
  thresholds18_402 ++
  thresholds18_408 ++
  thresholds18_414 ++
  thresholds18_420 ++
  thresholds18_426 ++
  thresholds18_432 ++
  thresholds18_438 ++
  thresholds18_444 ++
  thresholds18_450 ++
  thresholds18_456 ++
  thresholds18_462 ++
  thresholds18_468 ++
  thresholds18_474 ++
  thresholds18_480 ++
  thresholds18_486 ++
  thresholds18_492 ++
  thresholds18_498 ++
  thresholds18_504 ++
  thresholds18_510 ++
  thresholds18_516

end Height2307Orders
end Pack_Z6970H2307OrderData18

section Pack_Z6970H2307OrderData19

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

namespace Height2307Orders

def thresholds19_0 : List Threshold := [⟨1,3,31,512⟩,⟨1,4,41,512⟩,⟨1,5,48,512⟩,⟨1,6,53,512⟩,⟨1,7,58,128⟩,⟨1,8,61,512⟩]

def thresholds19_6 : List Threshold := [⟨1,9,64,64⟩,⟨1,10,66,512⟩,⟨1,11,68,512⟩,⟨1,12,69,512⟩,⟨1,13,71,512⟩,⟨1,14,72,512⟩]

def thresholds19_12 : List Threshold := [⟨1,15,73,512⟩,⟨1,16,74,512⟩,⟨1,17,75,512⟩,⟨1,18,76,512⟩,⟨1,19,77,256⟩,⟨1,21,78,512⟩]

def thresholds19_18 : List Threshold := [⟨1,23,79,512⟩,⟨1,25,80,512⟩,⟨1,27,81,512⟩,⟨1,30,82,512⟩,⟨1,33,83,64⟩,⟨1,38,84,512⟩]

def thresholds19_24 : List Threshold := [⟨1,43,85,64⟩,⟨1,51,86,256⟩,⟨2,3,34,32⟩,⟨2,4,43,256⟩,⟨2,5,49,512⟩,⟨2,6,54,512⟩]

def thresholds19_30 : List Threshold := [⟨2,12,70,256⟩,⟨2,22,79,64⟩,⟨2,24,80,64⟩,⟨2,37,84,4⟩,⟨2,50,86,16⟩,⟨3,3,36,512⟩]

def thresholds19_36 : List Threshold := [⟨3,4,44,512⟩,⟨3,5,50,512⟩,⟨3,6,55,512⟩,⟨3,7,59,512⟩,⟨3,8,62,512⟩,⟨3,15,74,32⟩]

def thresholds19_42 : List Threshold := [⟨4,3,38,512⟩,⟨4,4,46,32⟩,⟨4,5,51,512⟩,⟨4,6,56,512⟩,⟨4,9,65,512⟩,⟨4,10,67,512⟩]

def thresholds19_48 : List Threshold := [⟨4,11,69,64⟩,⟨4,14,73,256⟩,⟨4,16,75,256⟩,⟨4,20,78,128⟩,⟨4,29,82,64⟩,⟨5,3,40,512⟩]

def thresholds19_54 : List Threshold := [⟨5,4,47,512⟩,⟨5,5,52,512⟩,⟨5,7,60,512⟩,⟨5,8,63,512⟩,⟨5,13,72,256⟩,⟨5,17,76,128⟩]

def thresholds19_60 : List Threshold := [⟨5,26,81,64⟩,⟨6,3,42,512⟩,⟨6,4,48,512⟩,⟨6,5,53,512⟩,⟨6,6,57,512⟩,⟨6,12,71,64⟩]

def thresholds19_66 : List Threshold := [⟨7,3,44,512⟩,⟨7,4,50,128⟩,⟨7,5,54,512⟩,⟨7,6,58,512⟩,⟨7,7,61,512⟩,⟨7,8,64,256⟩]

def thresholds19_72 : List Threshold := [⟨7,9,66,512⟩,⟨7,10,68,512⟩,⟨7,18,77,64⟩,⟨7,32,83,16⟩,⟨7,42,85,32⟩,⟨8,3,46,32⟩]

def thresholds19_78 : List Threshold := [⟨8,4,51,512⟩,⟨8,5,55,512⟩,⟨8,6,59,256⟩,⟨8,7,62,128⟩,⟨8,11,70,128⟩,⟨9,3,47,512⟩]

def thresholds19_84 : List Threshold := [⟨9,4,52,512⟩,⟨9,5,56,512⟩,⟨9,8,65,32⟩,⟨9,9,67,64⟩,⟨9,21,79,128⟩,⟨9,23,80,64⟩]

def thresholds19_90 : List Threshold := [⟨9,49,86,4⟩,⟨10,3,49,512⟩,⟨10,4,53,512⟩,⟨10,5,57,512⟩,⟨10,6,60,512⟩,⟨10,7,63,512⟩]

def thresholds19_96 : List Threshold := [⟨10,10,69,256⟩,⟨10,13,73,128⟩,⟨10,14,74,256⟩,⟨10,15,75,128⟩,⟨10,19,78,16⟩,⟨10,36,84,32⟩]

def thresholds19_102 : List Threshold := [⟨11,3,50,512⟩,⟨11,4,54,512⟩,⟨11,5,58,512⟩,⟨11,6,61,512⟩,⟨11,12,72,256⟩,⟨11,16,76,64⟩]

def thresholds19_108 : List Threshold := [⟨11,28,82,32⟩,⟨12,3,52,512⟩,⟨12,4,56,16⟩,⟨12,5,59,512⟩,⟨12,7,64,512⟩,⟨12,8,66,512⟩]

def thresholds19_114 : List Threshold := [⟨12,9,68,256⟩,⟨12,11,71,256⟩,⟨12,25,81,64⟩,⟨13,3,53,512⟩,⟨13,4,57,128⟩,⟨13,5,60,16⟩]

def thresholds19_120 : List Threshold := [⟨13,6,62,512⟩,⟨13,10,70,32⟩,⟨13,17,77,32⟩,⟨14,3,54,512⟩,⟨14,4,58,128⟩,⟨14,6,63,512⟩]

def thresholds19_126 : List Threshold := [⟨14,7,65,512⟩,⟨14,8,67,512⟩,⟨14,31,83,16⟩,⟨14,41,85,16⟩,⟨15,3,56,512⟩,⟨15,4,59,64⟩]

def thresholds19_132 : List Threshold := [⟨15,5,61,512⟩,⟨15,9,69,512⟩,⟨15,12,73,16⟩,⟨15,13,74,64⟩,⟨15,20,79,64⟩,⟨15,22,80,8⟩]

def thresholds19_138 : List Threshold := [⟨16,3,57,512⟩,⟨16,5,62,512⟩,⟨16,6,64,512⟩,⟨16,7,66,512⟩,⟨16,8,68,32⟩,⟨16,11,72,256⟩]

def thresholds19_144 : List Threshold := [⟨16,14,75,256⟩,⟨16,18,78,16⟩,⟨17,3,58,512⟩,⟨17,4,60,512⟩,⟨17,5,63,128⟩,⟨17,6,65,128⟩]

def thresholds19_150 : List Threshold := [⟨17,10,71,512⟩,⟨17,15,76,128⟩,⟨17,27,82,4⟩,⟨17,35,84,32⟩,⟨17,48,86,16⟩,⟨18,3,59,512⟩]

def thresholds19_156 : List Threshold := [⟨18,4,61,512⟩,⟨18,7,67,512⟩,⟨18,9,70,512⟩,⟨18,24,81,32⟩,⟨19,3,60,512⟩,⟨19,4,62,512⟩]

def thresholds19_162 : List Threshold := [⟨19,5,64,512⟩,⟨19,6,66,512⟩,⟨19,8,69,512⟩,⟨19,16,77,128⟩,⟨20,3,61,512⟩,⟨20,4,63,512⟩]

def thresholds19_168 : List Threshold := [⟨20,5,65,256⟩,⟨20,7,68,512⟩,⟨20,10,72,64⟩,⟨20,11,73,256⟩,⟨20,12,74,128⟩,⟨21,3,62,512⟩]

def thresholds19_174 : List Threshold := [⟨21,4,64,128⟩,⟨21,6,67,512⟩,⟨21,8,70,64⟩,⟨21,9,71,512⟩,⟨21,13,75,256⟩,⟨21,19,79,64⟩]

def thresholds19_180 : List Threshold := [⟨21,21,80,16⟩,⟨21,30,83,32⟩,⟨21,40,85,16⟩,⟨22,3,63,128⟩,⟨22,5,66,512⟩,⟨22,7,69,512⟩]

def thresholds19_186 : List Threshold := [⟨22,14,76,256⟩,⟨22,17,78,128⟩,⟨23,4,65,512⟩,⟨23,6,68,512⟩,⟨23,34,84,4⟩,⟨24,3,64,512⟩]

def thresholds19_192 : List Threshold := [⟨24,4,66,256⟩,⟨24,5,67,512⟩,⟨24,7,70,64⟩,⟨24,8,71,512⟩,⟨24,9,72,512⟩,⟨24,10,73,512⟩]

def thresholds19_198 : List Threshold := [⟨24,11,74,128⟩,⟨24,15,77,256⟩,⟨24,23,81,32⟩,⟨24,26,82,64⟩,⟨24,47,86,16⟩,⟨25,3,65,512⟩]

def thresholds19_204 : List Threshold := [⟨25,5,68,128⟩,⟨25,6,69,512⟩,⟨25,12,75,256⟩,⟨26,3,66,32⟩,⟨26,4,67,512⟩,⟨26,13,76,64⟩]

def thresholds19_210 : List Threshold := [⟨26,18,79,64⟩,⟨27,5,69,256⟩,⟨27,6,70,512⟩,⟨27,7,71,512⟩,⟨27,8,72,512⟩,⟨27,9,73,256⟩]

def thresholds19_216 : List Threshold := [⟨27,16,78,256⟩,⟨27,20,80,64⟩,⟨27,29,83,32⟩,⟨27,39,85,2⟩,⟨28,3,67,512⟩,⟨28,4,68,512⟩]

def thresholds19_222 : List Threshold := [⟨28,10,74,512⟩,⟨28,11,75,16⟩,⟨28,14,77,64⟩,⟨29,4,69,32⟩,⟨29,5,70,128⟩,⟨29,6,71,64⟩]

def thresholds19_228 : List Threshold := [⟨29,22,81,8⟩,⟨29,25,82,8⟩,⟨30,3,68,512⟩,⟨30,7,72,512⟩,⟨30,8,73,512⟩,⟨30,12,76,256⟩]

def thresholds19_234 : List Threshold := [⟨30,33,84,32⟩,⟨30,46,86,2⟩,⟨31,3,69,16⟩,⟨31,4,70,16⟩,⟨31,9,74,512⟩,⟨31,15,78,128⟩]

def thresholds19_240 : List Threshold := [⟨31,17,79,128⟩,⟨32,5,71,512⟩,⟨32,6,72,512⟩,⟨32,7,73,64⟩,⟨32,10,75,512⟩,⟨32,13,77,256⟩]

def thresholds19_246 : List Threshold := [⟨32,19,80,128⟩,⟨33,3,70,64⟩,⟨33,8,74,256⟩,⟨33,11,76,256⟩,⟨33,28,83,32⟩,⟨34,4,71,512⟩]

def thresholds19_252 : List Threshold := [⟨34,5,72,512⟩,⟨34,9,75,128⟩,⟨34,21,81,16⟩,⟨34,38,85,32⟩,⟨35,6,73,512⟩,⟨35,7,74,2⟩]

def thresholds19_258 : List Threshold := [⟨35,12,77,128⟩,⟨35,14,78,256⟩,⟨35,16,79,128⟩,⟨35,24,82,64⟩,⟨36,3,71,512⟩,⟨36,4,72,512⟩]

def thresholds19_264 : List Threshold := [⟨36,10,76,512⟩,⟨36,18,80,64⟩,⟨36,32,84,32⟩,⟨37,5,73,512⟩,⟨37,8,75,512⟩,⟨37,45,86,16⟩]

def thresholds19_270 : List Threshold := [⟨38,3,72,512⟩,⟨38,6,74,512⟩,⟨38,9,76,64⟩,⟨38,11,77,256⟩,⟨38,13,78,256⟩,⟨38,15,79,32⟩]

def thresholds19_276 : List Threshold := [⟨38,27,83,32⟩,⟨39,4,73,512⟩,⟨39,7,75,512⟩,⟨39,20,81,128⟩,⟨39,23,82,8⟩,⟨39,55,87,4⟩]

def thresholds19_282 : List Threshold := [⟨40,3,73,16⟩,⟨40,5,74,512⟩,⟨40,10,77,32⟩,⟨40,17,80,128⟩,⟨40,37,85,32⟩,⟨41,6,75,256⟩]

def thresholds19_288 : List Threshold := [⟨41,8,76,512⟩,⟨41,12,78,512⟩,⟨41,14,79,32⟩,⟨41,31,84,32⟩,⟨42,4,74,512⟩,⟨43,3,74,64⟩]

def thresholds19_294 : List Threshold := [⟨43,5,75,512⟩,⟨43,7,76,512⟩,⟨43,9,77,512⟩,⟨43,11,78,64⟩,⟨43,16,80,64⟩,⟨43,19,81,128⟩]

def thresholds19_300 : List Threshold := [⟨43,26,83,32⟩,⟨43,44,86,16⟩,⟨44,13,79,64⟩,⟨44,22,82,64⟩,⟨45,4,75,512⟩,⟨45,6,76,512⟩]

def thresholds19_306 : List Threshold := [⟨45,8,77,256⟩,⟨45,36,85,8⟩,⟨46,3,75,8⟩,⟨46,10,78,512⟩,⟨46,15,80,64⟩,⟨46,18,81,64⟩]

def thresholds19_312 : List Threshold := [⟨46,30,84,16⟩,⟨46,54,87,16⟩,⟨47,5,76,512⟩,⟨47,7,77,256⟩,⟨47,12,79,256⟩,⟨47,25,83,8⟩]

def thresholds19_318 : List Threshold := [⟨48,4,76,64⟩,⟨48,9,78,256⟩,⟨48,21,82,128⟩,⟨49,6,77,256⟩,⟨49,11,79,128⟩,⟨49,14,80,128⟩]

def thresholds19_324 : List Threshold := [⟨49,17,81,32⟩,⟨49,43,86,16⟩,⟨50,3,76,256⟩,⟨50,8,78,256⟩,⟨51,5,77,512⟩,⟨51,10,79,32⟩]

def thresholds19_330 : List Threshold := [⟨51,13,80,32⟩,⟨51,20,82,64⟩,⟨51,24,83,4⟩,⟨51,29,84,32⟩,⟨51,35,85,32⟩,⟨52,4,77,32⟩]

def thresholds19_336 : List Threshold := [⟨52,7,78,256⟩,⟨52,16,81,64⟩,⟨52,53,87,8⟩,⟨53,9,79,32⟩,⟨54,3,77,256⟩,⟨54,6,78,512⟩]

def thresholds19_342 : List Threshold := [⟨54,12,80,256⟩,⟨54,19,82,32⟩,⟨54,42,86,2⟩,⟨55,5,78,32⟩,⟨55,8,79,32⟩,⟨55,15,81,128⟩]

def thresholds19_348 : List Threshold := [⟨55,23,83,32⟩,⟨55,28,84,16⟩,⟨56,11,80,128⟩,⟨56,34,85,32⟩,⟨57,4,78,256⟩,⟨57,7,79,64⟩]

def thresholds19_354 : List Threshold := [⟨57,14,81,64⟩,⟨57,18,82,64⟩,⟨58,10,80,128⟩,⟨58,22,83,8⟩,⟨58,52,87,16⟩,⟨59,3,78,512⟩]

def thresholds19_360 : List Threshold := [⟨59,6,79,128⟩,⟨59,13,81,16⟩,⟨59,27,84,32⟩,⟨60,9,80,128⟩,⟨60,17,82,128⟩,⟨60,33,85,16⟩]

def thresholds19_366 : List Threshold := [⟨60,41,86,16⟩,⟨61,5,79,256⟩,⟨61,21,83,4⟩,⟨62,4,79,64⟩,⟨62,8,80,256⟩,⟨62,12,81,256⟩]

def thresholds19_372 : List Threshold := [⟨62,16,82,32⟩,⟨63,7,80,4⟩,⟨63,26,84,64⟩,⟨63,51,87,1⟩,⟨64,3,79,256⟩,⟨64,11,81,256⟩]

def thresholds19_378 : List Threshold := [⟨64,15,82,4⟩,⟨64,20,83,16⟩,⟨64,32,85,8⟩,⟨65,6,80,64⟩,⟨65,10,81,2⟩,⟨65,40,86,32⟩]

def thresholds19_384 : List Threshold := [⟨66,25,84,32⟩,⟨67,5,80,256⟩,⟨67,9,81,16⟩,⟨67,14,82,128⟩,⟨67,19,83,64⟩,⟨68,4,80,16⟩]

def thresholds19_390 : List Threshold := [⟨68,31,85,8⟩,⟨69,8,81,64⟩,⟨69,13,82,128⟩,⟨69,18,83,16⟩,⟨69,24,84,32⟩,⟨69,39,86,4⟩]

def thresholds19_396 : List Threshold := [⟨69,50,87,8⟩,⟨70,3,80,128⟩,⟨71,7,81,128⟩,⟨71,12,82,128⟩,⟨72,6,81,2⟩,⟨72,17,83,128⟩]

def thresholds19_402 : List Threshold := [⟨72,23,84,32⟩,⟨72,30,85,32⟩,⟨73,11,82,128⟩,⟨74,5,81,64⟩,⟨74,10,82,2⟩,⟨74,16,83,64⟩]

def thresholds19_408 : List Threshold := [⟨74,38,86,32⟩,⟨74,49,87,8⟩,⟨75,22,84,64⟩,⟨75,29,85,16⟩,⟨76,4,81,256⟩,⟨76,9,82,32⟩]

def thresholds19_414 : List Threshold := [⟨76,15,83,64⟩,⟨77,3,81,64⟩,⟨77,21,84,32⟩,⟨78,8,82,64⟩,⟨78,14,83,64⟩,⟨78,28,85,8⟩]

def thresholds19_420 : List Threshold := [⟨78,37,86,16⟩,⟨79,20,84,1⟩,⟨79,48,87,8⟩,⟨80,7,82,128⟩,⟨80,13,83,64⟩,⟨81,6,82,32⟩]

def thresholds19_426 : List Threshold := [⟨81,27,85,16⟩,⟨82,12,83,64⟩,⟨82,19,84,64⟩,⟨82,36,86,32⟩,⟨83,5,82,128⟩,⟨84,4,82,32⟩]

def thresholds19_432 : List Threshold := [⟨84,11,83,128⟩,⟨84,18,84,64⟩,⟨84,26,85,32⟩,⟨84,47,87,16⟩,⟨85,10,83,16⟩,⟨85,35,86,16⟩]

def thresholds19_438 : List Threshold := [⟨86,3,82,128⟩,⟨86,17,84,32⟩,⟨87,9,83,64⟩,⟨87,25,85,64⟩,⟨88,16,84,32⟩,⟨88,34,86,1⟩]

def thresholds19_444 : List Threshold := [⟨88,46,87,8⟩,⟨89,8,83,128⟩,⟨89,24,85,32⟩,⟨90,7,83,32⟩,⟨90,15,84,64⟩,⟨91,23,85,4⟩]

def thresholds19_450 : List Threshold := [⟨92,6,83,128⟩,⟨92,14,84,64⟩,⟨92,33,86,32⟩,⟨92,45,87,4⟩,⟨93,5,83,32⟩,⟨94,13,84,64⟩]

def thresholds19_456 : List Threshold := [⟨94,22,85,64⟩,⟨95,4,83,128⟩,⟨95,12,84,16⟩,⟨95,32,86,32⟩,⟨96,3,83,32⟩,⟨96,21,85,32⟩]

def thresholds19_462 : List Threshold := [⟨96,44,87,8⟩,⟨97,11,84,32⟩,⟨97,31,86,8⟩,⟨98,20,85,32⟩,⟨99,10,84,64⟩,⟨100,9,84,16⟩]

def thresholds19_468 : List Threshold := [⟨100,19,85,32⟩,⟨100,30,86,16⟩,⟨100,43,87,16⟩,⟨102,8,84,64⟩,⟨102,18,85,32⟩,⟨102,29,86,1⟩]

def thresholds19_474 : List Threshold := [⟨103,7,84,8⟩,⟨103,42,87,2⟩,⟨104,17,85,64⟩,⟨105,6,84,64⟩,⟨105,28,86,32⟩,⟨106,5,84,16⟩]

def thresholds19_480 : List Threshold := [⟨106,16,85,64⟩,⟨107,15,85,8⟩,⟨107,27,86,8⟩,⟨107,41,87,16⟩,⟨108,4,84,64⟩,⟨109,3,84,32⟩]

def thresholds19_486 : List Threshold := [⟨109,14,85,32⟩,⟨109,26,86,2⟩,⟨110,40,87,16⟩,⟨111,13,85,64⟩,⟨112,12,85,4⟩,⟨112,25,86,32⟩]

def thresholds19_492 : List Threshold := [⟨113,39,87,16⟩,⟨114,11,85,32⟩,⟨114,24,86,32⟩,⟨116,10,85,64⟩,⟨116,23,86,32⟩,⟨116,38,87,32⟩]

def thresholds19_498 : List Threshold := [⟨117,9,85,32⟩,⟨118,22,86,32⟩,⟨118,37,87,4⟩,⟨119,8,85,64⟩,⟨120,7,85,32⟩,⟨120,21,86,32⟩]

def thresholds19_504 : List Threshold := [⟨121,20,86,1⟩,⟨121,36,87,16⟩,⟨121,55,88,4⟩,⟨122,6,85,64⟩,⟨123,5,85,32⟩,⟨123,19,86,8⟩]

def thresholds19_510 : List Threshold := [⟨123,35,87,2⟩,⟨124,4,85,8⟩,⟨125,18,86,16⟩,⟨125,54,88,8⟩,⟨126,3,85,64⟩,⟨126,34,87,16⟩]

def band19 : List Threshold :=
  thresholds19_0 ++
  thresholds19_6 ++
  thresholds19_12 ++
  thresholds19_18 ++
  thresholds19_24 ++
  thresholds19_30 ++
  thresholds19_36 ++
  thresholds19_42 ++
  thresholds19_48 ++
  thresholds19_54 ++
  thresholds19_60 ++
  thresholds19_66 ++
  thresholds19_72 ++
  thresholds19_78 ++
  thresholds19_84 ++
  thresholds19_90 ++
  thresholds19_96 ++
  thresholds19_102 ++
  thresholds19_108 ++
  thresholds19_114 ++
  thresholds19_120 ++
  thresholds19_126 ++
  thresholds19_132 ++
  thresholds19_138 ++
  thresholds19_144 ++
  thresholds19_150 ++
  thresholds19_156 ++
  thresholds19_162 ++
  thresholds19_168 ++
  thresholds19_174 ++
  thresholds19_180 ++
  thresholds19_186 ++
  thresholds19_192 ++
  thresholds19_198 ++
  thresholds19_204 ++
  thresholds19_210 ++
  thresholds19_216 ++
  thresholds19_222 ++
  thresholds19_228 ++
  thresholds19_234 ++
  thresholds19_240 ++
  thresholds19_246 ++
  thresholds19_252 ++
  thresholds19_258 ++
  thresholds19_264 ++
  thresholds19_270 ++
  thresholds19_276 ++
  thresholds19_282 ++
  thresholds19_288 ++
  thresholds19_294 ++
  thresholds19_300 ++
  thresholds19_306 ++
  thresholds19_312 ++
  thresholds19_318 ++
  thresholds19_324 ++
  thresholds19_330 ++
  thresholds19_336 ++
  thresholds19_342 ++
  thresholds19_348 ++
  thresholds19_354 ++
  thresholds19_360 ++
  thresholds19_366 ++
  thresholds19_372 ++
  thresholds19_378 ++
  thresholds19_384 ++
  thresholds19_390 ++
  thresholds19_396 ++
  thresholds19_402 ++
  thresholds19_408 ++
  thresholds19_414 ++
  thresholds19_420 ++
  thresholds19_426 ++
  thresholds19_432 ++
  thresholds19_438 ++
  thresholds19_444 ++
  thresholds19_450 ++
  thresholds19_456 ++
  thresholds19_462 ++
  thresholds19_468 ++
  thresholds19_474 ++
  thresholds19_480 ++
  thresholds19_486 ++
  thresholds19_492 ++
  thresholds19_498 ++
  thresholds19_504 ++
  thresholds19_510

end Height2307Orders
end Pack_Z6970H2307OrderData19

section Pack_Z6970H2307OrderData20

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

namespace Height2307Orders

def thresholds20_0 : List Threshold := [⟨1,3,8,512⟩,⟨1,4,20,512⟩,⟨1,5,29,128⟩,⟨1,6,35,64⟩,⟨1,7,39,512⟩,⟨1,8,43,256⟩]

def thresholds20_6 : List Threshold := [⟨1,9,46,128⟩,⟨1,10,48,512⟩,⟨1,11,50,512⟩,⟨1,12,52,512⟩,⟨1,13,53,512⟩,⟨1,14,55,256⟩]

def thresholds20_12 : List Threshold := [⟨1,15,56,512⟩,⟨1,16,57,512⟩,⟨1,17,58,512⟩,⟨1,18,59,256⟩,⟨1,20,60,512⟩,⟨1,21,61,256⟩]

def thresholds20_18 : List Threshold := [⟨1,23,62,512⟩,⟨1,25,63,512⟩,⟨1,27,64,64⟩,⟨1,30,65,128⟩,⟨1,34,66,256⟩,⟨1,38,67,64⟩]

def thresholds20_24 : List Threshold := [⟨1,44,68,128⟩,⟨1,51,69,16⟩,⟨2,3,10,512⟩,⟨2,4,21,512⟩,⟨2,7,40,4⟩,⟨2,13,54,16⟩]

def thresholds20_30 : List Threshold := [⟨3,3,11,512⟩,⟨3,4,22,512⟩,⟨3,5,30,512⟩,⟨3,6,36,8⟩,⟨3,19,60,32⟩,⟨4,3,13,512⟩]

def thresholds20_36 : List Threshold := [⟨4,4,23,512⟩,⟨4,5,31,4⟩,⟨4,8,44,64⟩,⟨4,10,49,128⟩,⟨4,11,51,128⟩,⟨4,33,66,16⟩]

def thresholds20_42 : List Threshold := [⟨4,43,68,2⟩,⟨5,3,14,512⟩,⟨5,4,24,512⟩,⟨5,7,41,32⟩,⟨5,9,47,64⟩,⟨6,3,15,512⟩]

def thresholds20_48 : List Threshold := [⟨6,4,25,512⟩,⟨6,5,32,256⟩,⟨6,6,37,512⟩,⟨6,12,53,64⟩,⟨6,22,62,32⟩,⟨6,24,63,8⟩]

def thresholds20_54 : List Threshold := [⟨7,3,17,128⟩,⟨7,4,26,256⟩,⟨8,3,18,512⟩,⟨8,4,27,4⟩,⟨8,5,33,512⟩,⟨8,6,38,256⟩]

def thresholds20_60 : List Threshold := [⟨8,7,42,32⟩,⟨8,8,45,128⟩,⟨8,15,57,8⟩,⟨9,3,19,512⟩,⟨9,10,50,64⟩,⟨9,14,56,16⟩]

def thresholds20_66 : List Threshold := [⟨9,16,58,32⟩,⟨9,20,61,32⟩,⟨9,37,67,8⟩,⟨10,3,20,512⟩,⟨10,4,28,512⟩,⟨10,5,34,512⟩]

def thresholds20_72 : List Threshold := [⟨10,6,39,32⟩,⟨10,9,48,128⟩,⟨10,11,52,32⟩,⟨10,29,65,16⟩,⟨11,3,21,512⟩,⟨11,4,29,512⟩]

def thresholds20_78 : List Threshold := [⟨11,5,35,16⟩,⟨11,7,43,32⟩,⟨11,13,55,32⟩,⟨11,17,59,32⟩,⟨11,26,64,8⟩,⟨11,50,69,2⟩]

def thresholds20_84 : List Threshold := [⟨12,3,22,512⟩,⟨12,4,30,64⟩,⟨12,8,46,256⟩,⟨13,3,23,512⟩,⟨13,5,36,64⟩,⟨13,6,40,512⟩]

def thresholds20_90 : List Threshold := [⟨14,3,24,512⟩,⟨14,4,31,512⟩,⟨14,9,49,4⟩,⟨14,12,54,64⟩,⟨15,3,25,512⟩,⟨15,4,32,256⟩]

def thresholds20_96 : List Threshold := [⟨15,5,37,128⟩,⟨15,6,41,64⟩,⟨15,7,44,512⟩,⟨15,10,51,128⟩,⟨15,18,60,32⟩,⟨16,3,26,512⟩]

def thresholds20_102 : List Threshold := [⟨16,8,47,256⟩,⟨16,32,66,4⟩,⟨17,3,27,512⟩,⟨17,4,33,512⟩,⟨17,5,38,128⟩,⟨17,11,53,64⟩]

def thresholds20_108 : List Threshold := [⟨17,42,68,4⟩,⟨18,3,28,512⟩,⟨18,4,34,256⟩,⟨18,6,42,256⟩,⟨18,7,45,256⟩,⟨18,21,62,32⟩]

def thresholds20_114 : List Threshold := [⟨18,23,63,8⟩,⟨19,3,29,512⟩,⟨19,5,39,128⟩,⟨19,9,50,16⟩,⟨20,3,30,512⟩,⟨20,4,35,512⟩]

def thresholds20_120 : List Threshold := [⟨20,8,48,256⟩,⟨20,13,56,32⟩,⟨20,14,57,64⟩,⟨20,15,58,32⟩,⟨20,19,61,1⟩,⟨21,3,31,512⟩]

def thresholds20_126 : List Threshold := [⟨21,4,36,128⟩,⟨21,5,40,64⟩,⟨21,6,43,512⟩,⟨21,7,46,128⟩,⟨21,10,52,128⟩,⟨21,36,67,4⟩]

def thresholds20_132 : List Threshold := [⟨22,3,32,128⟩,⟨22,12,55,64⟩,⟨22,16,59,32⟩,⟨22,28,65,16⟩,⟨23,4,37,512⟩,⟨23,5,41,8⟩]

def thresholds20_138 : List Threshold := [⟨23,6,44,64⟩,⟨23,25,64,8⟩,⟨24,3,33,512⟩,⟨24,8,49,128⟩,⟨24,9,51,16⟩,⟨24,11,54,64⟩]

def thresholds20_144 : List Threshold := [⟨24,49,69,4⟩,⟨25,3,34,512⟩,⟨25,4,38,512⟩,⟨25,7,47,512⟩,⟨26,3,35,512⟩,⟨26,4,39,128⟩]

def thresholds20_150 : List Threshold := [⟨26,5,42,512⟩,⟨26,6,45,128⟩,⟨26,17,60,32⟩,⟨27,3,36,64⟩,⟨27,10,53,128⟩,⟨28,4,40,256⟩]

def thresholds20_156 : List Threshold := [⟨28,5,43,256⟩,⟨28,7,48,128⟩,⟨28,8,50,64⟩,⟨28,31,66,4⟩,⟨29,3,37,512⟩,⟨29,6,46,256⟩]

def thresholds20_162 : List Threshold := [⟨29,20,62,32⟩,⟨29,22,63,2⟩,⟨29,41,68,1⟩,⟨30,3,38,256⟩,⟨30,4,41,512⟩,⟨30,5,44,64⟩]

def thresholds20_168 : List Threshold := [⟨30,9,52,128⟩,⟨30,12,56,64⟩,⟨30,13,57,64⟩,⟨30,14,58,16⟩,⟨31,11,55,32⟩,⟨31,18,61,16⟩]

def thresholds20_174 : List Threshold := [⟨32,3,39,512⟩,⟨32,4,42,512⟩,⟨32,6,47,256⟩,⟨32,7,49,256⟩,⟨32,15,59,16⟩,⟨33,3,40,256⟩]

def thresholds20_180 : List Threshold := [⟨33,5,45,512⟩,⟨33,8,51,256⟩,⟨33,10,54,128⟩,⟨33,27,65,4⟩,⟨33,35,67,4⟩,⟨34,4,43,512⟩]

def thresholds20_186 : List Threshold := [⟨34,24,64,8⟩,⟨35,3,41,512⟩,⟨35,5,46,128⟩,⟨35,6,48,128⟩,⟨35,9,53,128⟩,⟨36,3,42,8⟩]

def thresholds20_192 : List Threshold := [⟨36,4,44,512⟩,⟨36,7,50,512⟩,⟨36,16,60,64⟩,⟨36,48,69,2⟩,⟨37,8,52,64⟩,⟨38,3,43,128⟩]

def thresholds20_198 : List Threshold := [⟨38,4,45,512⟩,⟨38,5,47,512⟩,⟨38,6,49,128⟩,⟨38,11,56,4⟩,⟨38,12,57,8⟩,⟨39,7,51,32⟩]

def thresholds20_204 : List Threshold := [⟨39,10,55,32⟩,⟨39,13,58,16⟩,⟨39,19,62,16⟩,⟨40,3,44,256⟩,⟨40,4,46,256⟩,⟨40,5,48,16⟩]

def thresholds20_210 : List Threshold := [⟨40,9,54,16⟩,⟨40,21,63,16⟩,⟨40,30,66,16⟩,⟨41,6,50,16⟩,⟨41,14,59,16⟩,⟨41,17,61,32⟩]

def thresholds20_216 : List Threshold := [⟨41,40,68,4⟩,⟨42,3,45,256⟩,⟨42,4,47,32⟩,⟨42,8,53,128⟩,⟨43,5,49,64⟩,⟨43,7,52,16⟩]

def thresholds20_222 : List Threshold := [⟨44,3,46,256⟩,⟨44,26,65,8⟩,⟨45,4,48,512⟩,⟨45,6,51,256⟩,⟨45,15,60,64⟩,⟨45,23,64,32⟩]

def thresholds20_228 : List Threshold := [⟨45,34,67,16⟩,⟨46,3,47,64⟩,⟨46,5,50,64⟩,⟨46,9,55,64⟩,⟨46,10,56,64⟩,⟨46,11,57,32⟩]

def thresholds20_234 : List Threshold := [⟨47,4,49,8⟩,⟨47,8,54,128⟩,⟨47,12,58,32⟩,⟨48,6,52,8⟩,⟨48,7,53,256⟩,⟨48,18,62,8⟩]

def thresholds20_240 : List Threshold := [⟨48,47,69,4⟩,⟨49,3,48,512⟩,⟨49,5,51,32⟩,⟨49,13,59,16⟩,⟨49,20,63,2⟩,⟨50,4,50,64⟩]

def thresholds20_246 : List Threshold := [⟨50,16,61,32⟩,⟨50,29,66,8⟩,⟨51,3,49,128⟩,⟨52,6,53,64⟩,⟨52,7,54,128⟩,⟨52,8,55,128⟩]

def thresholds20_252 : List Threshold := [⟨52,9,56,64⟩,⟨52,39,68,1⟩,⟨53,4,51,64⟩,⟨53,5,52,256⟩,⟨53,10,57,128⟩,⟨53,14,60,64⟩]

def thresholds20_258 : List Threshold := [⟨54,3,50,512⟩,⟨54,11,58,64⟩,⟨54,22,64,16⟩,⟨54,25,65,16⟩,⟨55,33,67,4⟩,⟨56,4,52,8⟩]

def thresholds20_264 : List Threshold := [⟨56,5,53,32⟩,⟨56,6,54,32⟩,⟨56,12,59,32⟩,⟨57,3,51,512⟩,⟨57,7,55,256⟩,⟨57,8,56,64⟩]

def thresholds20_270 : List Threshold := [⟨57,15,61,2⟩,⟨57,17,62,32⟩,⟨58,9,57,64⟩,⟨58,19,63,16⟩,⟨59,46,69,1⟩,⟨60,3,52,256⟩]

def thresholds20_276 : List Threshold := [⟨60,4,53,128⟩,⟨60,5,54,64⟩,⟨60,10,58,128⟩,⟨60,13,60,64⟩,⟨60,28,66,8⟩,⟨61,6,55,128⟩]

def thresholds20_282 : List Threshold := [⟨62,7,56,128⟩,⟨62,11,59,32⟩,⟨63,3,53,64⟩,⟨63,8,57,128⟩,⟨63,21,64,16⟩,⟨63,24,65,8⟩]

def thresholds20_288 : List Threshold := [⟨63,38,68,4⟩,⟨64,4,54,256⟩,⟨64,5,55,8⟩,⟨64,14,61,8⟩,⟨64,16,62,16⟩,⟨65,9,58,128⟩]

def thresholds20_294 : List Threshold := [⟨65,32,67,4⟩,⟨66,6,56,256⟩,⟨66,12,60,64⟩,⟨66,18,63,16⟩,⟨67,3,54,128⟩,⟨67,7,57,64⟩]

def thresholds20_300 : List Threshold := [⟨67,10,59,32⟩,⟨68,4,55,128⟩,⟨69,5,56,64⟩,⟨69,8,58,64⟩,⟨69,27,66,4⟩,⟨70,13,61,16⟩]

def thresholds20_306 : List Threshold := [⟨70,45,69,2⟩,⟨71,3,55,128⟩,⟨71,6,57,128⟩,⟨71,11,60,64⟩,⟨71,15,62,32⟩,⟨71,20,64,32⟩]

def thresholds20_312 : List Threshold := [⟨72,4,56,16⟩,⟨72,9,59,128⟩,⟨72,23,65,16⟩,⟨73,7,58,64⟩,⟨73,17,63,16⟩,⟨73,37,68,2⟩]

def thresholds20_318 : List Threshold := [⟨74,5,57,64⟩,⟨75,3,56,8⟩,⟨75,10,60,16⟩,⟨75,12,61,4⟩,⟨75,31,67,8⟩,⟨76,8,59,64⟩]

def thresholds20_324 : List Threshold := [⟨77,4,57,16⟩,⟨77,6,58,128⟩,⟨77,14,62,64⟩,⟨78,19,64,16⟩,⟨78,26,66,8⟩,⟨79,7,59,1⟩]

def thresholds20_330 : List Threshold := [⟨79,9,60,1⟩,⟨79,16,63,16⟩,⟨79,22,65,2⟩,⟨80,3,57,16⟩,⟨80,5,58,128⟩,⟨80,11,61,32⟩]

def thresholds20_336 : List Threshold := [⟨81,44,69,8⟩,⟨82,13,62,64⟩,⟨83,4,58,64⟩,⟨83,6,59,64⟩,⟨83,8,60,16⟩,⟨83,36,68,8⟩]

def thresholds20_342 : List Threshold := [⟨84,10,61,16⟩,⟨84,18,64,8⟩,⟨84,30,67,16⟩,⟨85,15,63,32⟩,⟨86,3,58,128⟩,⟨86,5,59,32⟩]

def thresholds20_348 : List Threshold := [⟨86,12,62,16⟩,⟨86,21,65,1⟩,⟨86,25,66,16⟩,⟨87,7,60,64⟩,⟨88,9,61,32⟩,⟨89,4,59,32⟩]

def thresholds20_354 : List Threshold := [⟨89,54,70,4⟩,⟨90,6,60,32⟩,⟨90,11,62,8⟩,⟨90,14,63,64⟩,⟨90,17,64,16⟩,⟨91,43,69,8⟩]

def thresholds20_360 : List Threshold := [⟨92,3,59,64⟩,⟨92,8,61,64⟩,⟨92,29,67,8⟩,⟨92,35,68,8⟩,⟨93,5,60,32⟩,⟨93,20,65,32⟩]

def thresholds20_366 : List Threshold := [⟨93,24,66,8⟩,⟨94,10,62,16⟩,⟨94,13,63,16⟩,⟨95,7,61,32⟩,⟨95,16,64,16⟩,⟨96,4,60,32⟩]

def thresholds20_372 : List Threshold := [⟨98,6,61,16⟩,⟨98,9,62,32⟩,⟨98,12,63,16⟩,⟨99,3,60,64⟩,⟨99,19,65,32⟩,⟨99,53,70,4⟩]

def thresholds20_378 : List Threshold := [⟨100,15,64,32⟩,⟨100,23,66,16⟩,⟨100,28,67,16⟩,⟨100,42,69,4⟩,⟨101,5,61,16⟩,⟨101,8,62,8⟩]

def thresholds20_384 : List Threshold := [⟨101,34,68,16⟩,⟨102,11,63,32⟩,⟨104,4,61,32⟩,⟨104,14,64,16⟩,⟨104,18,65,32⟩,⟨105,7,62,64⟩]

def thresholds20_390 : List Threshold := [⟨106,10,63,64⟩,⟨106,22,66,16⟩,⟨107,3,61,64⟩,⟨107,27,67,16⟩,⟨108,6,62,64⟩,⟨108,13,64,16⟩]

def thresholds20_396 : List Threshold := [⟨108,17,65,4⟩,⟨109,9,63,16⟩,⟨109,33,68,16⟩,⟨109,41,69,4⟩,⟨109,52,70,4⟩,⟨111,5,62,64⟩]

def thresholds20_402 : List Threshold := [⟨111,21,66,8⟩,⟨112,8,63,4⟩,⟨112,12,64,32⟩,⟨113,4,62,8⟩,⟨113,16,65,32⟩,⟨113,26,67,8⟩]

def thresholds20_408 : List Threshold := [⟨116,3,62,32⟩,⟨116,7,63,64⟩,⟨116,11,64,64⟩,⟨116,20,66,8⟩,⟨116,32,68,8⟩,⟨117,15,65,16⟩]

def thresholds20_414 : List Threshold := [⟨117,40,69,1⟩,⟨118,51,70,2⟩,⟨119,6,63,64⟩,⟨119,10,64,32⟩,⟨119,25,67,8⟩,⟨121,5,63,8⟩]

def thresholds20_420 : List Threshold := [⟨121,14,65,32⟩,⟨121,19,66,16⟩,⟨122,9,64,16⟩,⟨123,31,68,8⟩,⟨124,4,63,32⟩,⟨125,8,64,8⟩]

def thresholds20_426 : List Threshold := [⟨125,13,65,32⟩,⟨125,18,66,4⟩,⟨125,24,67,32⟩,⟨126,39,69,8⟩,⟨127,3,63,64⟩,⟨127,50,70,2⟩]

def thresholds20_432 : List Threshold := [⟨128,7,64,8⟩,⟨128,12,65,16⟩,⟨129,17,66,2⟩,⟨129,30,68,4⟩,⟨130,23,67,16⟩,⟨131,6,64,16⟩]

def thresholds20_438 : List Threshold := [⟨131,11,65,2⟩,⟨133,16,66,4⟩,⟨133,38,69,4⟩,⟨134,5,64,32⟩,⟨134,22,67,4⟩,⟨135,10,65,32⟩]

def thresholds20_444 : List Threshold := [⟨135,29,68,4⟩,⟨136,49,70,4⟩,⟨137,4,64,32⟩,⟨137,15,66,16⟩,⟨138,9,65,32⟩,⟨139,3,64,8⟩]

def thresholds20_450 : List Threshold := [⟨139,21,67,16⟩,⟨140,37,69,4⟩,⟨141,8,65,32⟩,⟨141,14,66,32⟩,⟨141,28,68,16⟩]

def band20 : List Threshold :=
  thresholds20_0 ++
  thresholds20_6 ++
  thresholds20_12 ++
  thresholds20_18 ++
  thresholds20_24 ++
  thresholds20_30 ++
  thresholds20_36 ++
  thresholds20_42 ++
  thresholds20_48 ++
  thresholds20_54 ++
  thresholds20_60 ++
  thresholds20_66 ++
  thresholds20_72 ++
  thresholds20_78 ++
  thresholds20_84 ++
  thresholds20_90 ++
  thresholds20_96 ++
  thresholds20_102 ++
  thresholds20_108 ++
  thresholds20_114 ++
  thresholds20_120 ++
  thresholds20_126 ++
  thresholds20_132 ++
  thresholds20_138 ++
  thresholds20_144 ++
  thresholds20_150 ++
  thresholds20_156 ++
  thresholds20_162 ++
  thresholds20_168 ++
  thresholds20_174 ++
  thresholds20_180 ++
  thresholds20_186 ++
  thresholds20_192 ++
  thresholds20_198 ++
  thresholds20_204 ++
  thresholds20_210 ++
  thresholds20_216 ++
  thresholds20_222 ++
  thresholds20_228 ++
  thresholds20_234 ++
  thresholds20_240 ++
  thresholds20_246 ++
  thresholds20_252 ++
  thresholds20_258 ++
  thresholds20_264 ++
  thresholds20_270 ++
  thresholds20_276 ++
  thresholds20_282 ++
  thresholds20_288 ++
  thresholds20_294 ++
  thresholds20_300 ++
  thresholds20_306 ++
  thresholds20_312 ++
  thresholds20_318 ++
  thresholds20_324 ++
  thresholds20_330 ++
  thresholds20_336 ++
  thresholds20_342 ++
  thresholds20_348 ++
  thresholds20_354 ++
  thresholds20_360 ++
  thresholds20_366 ++
  thresholds20_372 ++
  thresholds20_378 ++
  thresholds20_384 ++
  thresholds20_390 ++
  thresholds20_396 ++
  thresholds20_402 ++
  thresholds20_408 ++
  thresholds20_414 ++
  thresholds20_420 ++
  thresholds20_426 ++
  thresholds20_432 ++
  thresholds20_438 ++
  thresholds20_444 ++
  thresholds20_450

end Height2307Orders
end Pack_Z6970H2307OrderData20

section Pack_Z6970H2307OrderData21

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

namespace Height2307Orders

def thresholds21_0 : List Threshold := [⟨1,3,8,512⟩,⟨1,4,20,512⟩,⟨1,5,29,128⟩,⟨1,6,35,64⟩,⟨1,7,39,512⟩,⟨1,8,43,256⟩]

def thresholds21_6 : List Threshold := [⟨1,9,46,128⟩,⟨1,10,48,512⟩,⟨1,11,50,512⟩,⟨1,12,52,512⟩,⟨1,13,53,512⟩,⟨1,14,55,256⟩]

def thresholds21_12 : List Threshold := [⟨1,15,56,512⟩,⟨1,16,57,512⟩,⟨1,17,58,512⟩,⟨1,18,59,256⟩,⟨1,20,60,512⟩,⟨1,21,61,256⟩]

def thresholds21_18 : List Threshold := [⟨1,23,62,512⟩,⟨1,25,63,512⟩,⟨1,27,64,64⟩,⟨1,30,65,128⟩,⟨1,34,66,256⟩,⟨1,38,67,64⟩]

def thresholds21_24 : List Threshold := [⟨1,44,68,128⟩,⟨1,51,69,16⟩,⟨2,3,10,512⟩,⟨2,4,21,512⟩,⟨2,7,40,4⟩,⟨2,13,54,16⟩]

def thresholds21_30 : List Threshold := [⟨3,3,11,512⟩,⟨3,4,22,512⟩,⟨3,5,30,512⟩,⟨3,6,36,8⟩,⟨3,19,60,32⟩,⟨4,3,13,512⟩]

def thresholds21_36 : List Threshold := [⟨4,4,23,512⟩,⟨4,5,31,4⟩,⟨4,8,44,64⟩,⟨4,10,49,128⟩,⟨4,11,51,128⟩,⟨4,33,66,16⟩]

def thresholds21_42 : List Threshold := [⟨4,43,68,2⟩,⟨5,3,14,512⟩,⟨5,4,24,512⟩,⟨5,7,41,32⟩,⟨5,9,47,64⟩,⟨6,3,15,512⟩]

def thresholds21_48 : List Threshold := [⟨6,4,25,512⟩,⟨6,5,32,256⟩,⟨6,6,37,512⟩,⟨6,12,53,64⟩,⟨6,22,62,32⟩,⟨6,24,63,8⟩]

def thresholds21_54 : List Threshold := [⟨7,3,17,128⟩,⟨7,4,26,256⟩,⟨8,3,18,512⟩,⟨8,4,27,4⟩,⟨8,5,33,512⟩,⟨8,6,38,256⟩]

def thresholds21_60 : List Threshold := [⟨8,7,42,32⟩,⟨8,8,45,128⟩,⟨8,15,57,8⟩,⟨9,3,19,512⟩,⟨9,10,50,64⟩,⟨9,14,56,16⟩]

def thresholds21_66 : List Threshold := [⟨9,16,58,32⟩,⟨9,20,61,32⟩,⟨9,37,67,8⟩,⟨10,3,20,512⟩,⟨10,4,28,512⟩,⟨10,5,34,512⟩]

def thresholds21_72 : List Threshold := [⟨10,6,39,32⟩,⟨10,9,48,128⟩,⟨10,11,52,32⟩,⟨10,29,65,16⟩,⟨11,3,21,512⟩,⟨11,4,29,512⟩]

def thresholds21_78 : List Threshold := [⟨11,5,35,16⟩,⟨11,7,43,32⟩,⟨11,13,55,32⟩,⟨11,17,59,32⟩,⟨11,26,64,8⟩,⟨11,50,69,2⟩]

def thresholds21_84 : List Threshold := [⟨12,3,22,512⟩,⟨12,4,30,64⟩,⟨12,8,46,256⟩,⟨13,3,23,512⟩,⟨13,5,36,64⟩,⟨13,6,40,512⟩]

def thresholds21_90 : List Threshold := [⟨14,3,24,512⟩,⟨14,4,31,512⟩,⟨14,9,49,4⟩,⟨14,12,54,64⟩,⟨15,3,25,512⟩,⟨15,4,32,256⟩]

def thresholds21_96 : List Threshold := [⟨15,5,37,128⟩,⟨15,6,41,64⟩,⟨15,7,44,512⟩,⟨15,10,51,128⟩,⟨15,18,60,32⟩,⟨16,3,26,512⟩]

def thresholds21_102 : List Threshold := [⟨16,8,47,256⟩,⟨16,32,66,4⟩,⟨17,3,27,512⟩,⟨17,4,33,512⟩,⟨17,5,38,128⟩,⟨17,11,53,64⟩]

def thresholds21_108 : List Threshold := [⟨17,42,68,4⟩,⟨18,3,28,512⟩,⟨18,4,34,256⟩,⟨18,6,42,256⟩,⟨18,7,45,256⟩,⟨18,21,62,32⟩]

def thresholds21_114 : List Threshold := [⟨18,23,63,8⟩,⟨19,3,29,512⟩,⟨19,5,39,128⟩,⟨19,9,50,16⟩,⟨20,3,30,512⟩,⟨20,4,35,512⟩]

def thresholds21_120 : List Threshold := [⟨20,8,48,256⟩,⟨20,13,56,32⟩,⟨20,14,57,64⟩,⟨20,15,58,32⟩,⟨20,19,61,1⟩,⟨21,3,31,512⟩]

def thresholds21_126 : List Threshold := [⟨21,4,36,128⟩,⟨21,5,40,64⟩,⟨21,6,43,512⟩,⟨21,7,46,128⟩,⟨21,10,52,128⟩,⟨21,36,67,4⟩]

def thresholds21_132 : List Threshold := [⟨22,3,32,128⟩,⟨22,12,55,64⟩,⟨22,16,59,32⟩,⟨22,28,65,16⟩,⟨23,4,37,512⟩,⟨23,5,41,8⟩]

def thresholds21_138 : List Threshold := [⟨23,6,44,64⟩,⟨23,25,64,8⟩,⟨24,3,33,512⟩,⟨24,8,49,128⟩,⟨24,9,51,16⟩,⟨24,11,54,64⟩]

def thresholds21_144 : List Threshold := [⟨24,49,69,4⟩,⟨25,3,34,512⟩,⟨25,4,38,512⟩,⟨25,7,47,512⟩,⟨26,3,35,512⟩,⟨26,4,39,128⟩]

def thresholds21_150 : List Threshold := [⟨26,5,42,512⟩,⟨26,6,45,128⟩,⟨26,17,60,32⟩,⟨27,3,36,64⟩,⟨27,10,53,128⟩,⟨28,4,40,256⟩]

def thresholds21_156 : List Threshold := [⟨28,5,43,256⟩,⟨28,7,48,128⟩,⟨28,8,50,64⟩,⟨28,31,66,4⟩,⟨29,3,37,512⟩,⟨29,6,46,256⟩]

def thresholds21_162 : List Threshold := [⟨29,20,62,32⟩,⟨29,22,63,2⟩,⟨29,41,68,1⟩,⟨30,3,38,256⟩,⟨30,4,41,512⟩,⟨30,5,44,64⟩]

def thresholds21_168 : List Threshold := [⟨30,9,52,128⟩,⟨30,12,56,64⟩,⟨30,13,57,64⟩,⟨30,14,58,16⟩,⟨31,11,55,32⟩,⟨31,18,61,16⟩]

def thresholds21_174 : List Threshold := [⟨32,3,39,512⟩,⟨32,4,42,512⟩,⟨32,6,47,256⟩,⟨32,7,49,256⟩,⟨32,15,59,16⟩,⟨33,3,40,256⟩]

def thresholds21_180 : List Threshold := [⟨33,5,45,512⟩,⟨33,8,51,256⟩,⟨33,10,54,128⟩,⟨33,27,65,4⟩,⟨33,35,67,4⟩,⟨34,4,43,512⟩]

def thresholds21_186 : List Threshold := [⟨34,24,64,8⟩,⟨35,3,41,512⟩,⟨35,5,46,128⟩,⟨35,6,48,128⟩,⟨35,9,53,128⟩,⟨36,3,42,8⟩]

def thresholds21_192 : List Threshold := [⟨36,4,44,512⟩,⟨36,7,50,512⟩,⟨36,16,60,64⟩,⟨36,48,69,2⟩,⟨37,8,52,64⟩,⟨38,3,43,128⟩]

def thresholds21_198 : List Threshold := [⟨38,4,45,512⟩,⟨38,5,47,512⟩,⟨38,6,49,128⟩,⟨38,11,56,4⟩,⟨38,12,57,8⟩,⟨39,7,51,32⟩]

def thresholds21_204 : List Threshold := [⟨39,10,55,32⟩,⟨39,13,58,16⟩,⟨39,19,62,16⟩,⟨40,3,44,256⟩,⟨40,4,46,256⟩,⟨40,5,48,16⟩]

def thresholds21_210 : List Threshold := [⟨40,9,54,16⟩,⟨40,21,63,16⟩,⟨40,30,66,16⟩,⟨41,6,50,16⟩,⟨41,14,59,16⟩,⟨41,17,61,32⟩]

def thresholds21_216 : List Threshold := [⟨41,40,68,4⟩,⟨42,3,45,256⟩,⟨42,4,47,32⟩,⟨42,8,53,128⟩,⟨43,5,49,64⟩,⟨43,7,52,16⟩]

def thresholds21_222 : List Threshold := [⟨44,3,46,256⟩,⟨44,26,65,8⟩,⟨45,4,48,512⟩,⟨45,6,51,256⟩,⟨45,15,60,64⟩,⟨45,23,64,32⟩]

def thresholds21_228 : List Threshold := [⟨45,34,67,16⟩,⟨46,3,47,64⟩,⟨46,5,50,64⟩,⟨46,9,55,64⟩,⟨46,10,56,64⟩,⟨46,11,57,32⟩]

def thresholds21_234 : List Threshold := [⟨47,4,49,8⟩,⟨47,8,54,128⟩,⟨47,12,58,32⟩,⟨48,6,52,8⟩,⟨48,7,53,256⟩,⟨48,18,62,8⟩]

def thresholds21_240 : List Threshold := [⟨48,47,69,4⟩,⟨49,3,48,512⟩,⟨49,5,51,32⟩,⟨49,13,59,16⟩,⟨49,20,63,2⟩,⟨50,4,50,64⟩]

def thresholds21_246 : List Threshold := [⟨50,16,61,32⟩,⟨50,29,66,8⟩,⟨51,3,49,128⟩,⟨52,6,53,64⟩,⟨52,7,54,128⟩,⟨52,8,55,128⟩]

def thresholds21_252 : List Threshold := [⟨52,9,56,64⟩,⟨52,39,68,1⟩,⟨53,4,51,64⟩,⟨53,5,52,256⟩,⟨53,10,57,128⟩,⟨53,14,60,64⟩]

def thresholds21_258 : List Threshold := [⟨54,3,50,512⟩,⟨54,11,58,64⟩,⟨54,22,64,16⟩,⟨54,25,65,16⟩,⟨55,33,67,4⟩,⟨56,4,52,8⟩]

def thresholds21_264 : List Threshold := [⟨56,5,53,32⟩,⟨56,6,54,32⟩,⟨56,12,59,32⟩,⟨57,3,51,512⟩,⟨57,7,55,256⟩,⟨57,8,56,64⟩]

def thresholds21_270 : List Threshold := [⟨57,15,61,2⟩,⟨57,17,62,32⟩,⟨58,9,57,64⟩,⟨58,19,63,16⟩,⟨59,46,69,1⟩,⟨60,3,52,256⟩]

def thresholds21_276 : List Threshold := [⟨60,4,53,128⟩,⟨60,5,54,64⟩,⟨60,10,58,128⟩,⟨60,13,60,64⟩,⟨60,28,66,8⟩,⟨61,6,55,128⟩]

def thresholds21_282 : List Threshold := [⟨62,7,56,128⟩,⟨62,11,59,32⟩,⟨63,3,53,64⟩,⟨63,8,57,128⟩,⟨63,21,64,16⟩,⟨63,24,65,8⟩]

def thresholds21_288 : List Threshold := [⟨63,38,68,4⟩,⟨64,4,54,256⟩,⟨64,5,55,8⟩,⟨64,14,61,8⟩,⟨64,16,62,16⟩,⟨65,9,58,128⟩]

def thresholds21_294 : List Threshold := [⟨65,32,67,4⟩,⟨66,6,56,256⟩,⟨66,12,60,64⟩,⟨66,18,63,16⟩,⟨67,3,54,128⟩,⟨67,7,57,64⟩]

def thresholds21_300 : List Threshold := [⟨67,10,59,32⟩,⟨68,4,55,128⟩,⟨69,5,56,64⟩,⟨69,8,58,64⟩,⟨69,27,66,4⟩,⟨70,13,61,16⟩]

def thresholds21_306 : List Threshold := [⟨70,45,69,2⟩,⟨71,3,55,128⟩,⟨71,6,57,128⟩,⟨71,11,60,64⟩,⟨71,15,62,32⟩,⟨71,20,64,32⟩]

def thresholds21_312 : List Threshold := [⟨72,4,56,16⟩,⟨72,9,59,128⟩,⟨72,23,65,16⟩,⟨73,7,58,64⟩,⟨73,17,63,16⟩,⟨73,37,68,2⟩]

def thresholds21_318 : List Threshold := [⟨74,5,57,64⟩,⟨75,3,56,8⟩,⟨75,10,60,16⟩,⟨75,12,61,4⟩,⟨75,31,67,8⟩,⟨76,8,59,64⟩]

def thresholds21_324 : List Threshold := [⟨77,4,57,16⟩,⟨77,6,58,128⟩,⟨77,14,62,64⟩,⟨78,19,64,16⟩,⟨78,26,66,8⟩,⟨79,7,59,1⟩]

def thresholds21_330 : List Threshold := [⟨79,9,60,1⟩,⟨79,16,63,16⟩,⟨79,22,65,2⟩,⟨80,3,57,16⟩,⟨80,5,58,128⟩,⟨80,11,61,32⟩]

def thresholds21_336 : List Threshold := [⟨81,44,69,8⟩,⟨82,13,62,64⟩,⟨83,4,58,64⟩,⟨83,6,59,64⟩,⟨83,8,60,16⟩,⟨83,36,68,8⟩]

def thresholds21_342 : List Threshold := [⟨84,10,61,16⟩,⟨84,18,64,8⟩,⟨84,30,67,16⟩,⟨85,15,63,32⟩,⟨86,3,58,128⟩,⟨86,5,59,32⟩]

def thresholds21_348 : List Threshold := [⟨86,12,62,16⟩,⟨86,21,65,1⟩,⟨86,25,66,16⟩,⟨87,7,60,64⟩,⟨88,9,61,32⟩,⟨89,4,59,32⟩]

def thresholds21_354 : List Threshold := [⟨89,54,70,4⟩,⟨90,6,60,32⟩,⟨90,11,62,8⟩,⟨90,14,63,64⟩,⟨90,17,64,16⟩,⟨91,43,69,8⟩]

def thresholds21_360 : List Threshold := [⟨92,3,59,64⟩,⟨92,8,61,64⟩,⟨92,29,67,8⟩,⟨92,35,68,8⟩,⟨93,5,60,32⟩,⟨93,20,65,32⟩]

def thresholds21_366 : List Threshold := [⟨93,24,66,8⟩,⟨94,10,62,16⟩,⟨94,13,63,16⟩,⟨95,7,61,32⟩,⟨95,16,64,16⟩,⟨96,4,60,32⟩]

def thresholds21_372 : List Threshold := [⟨98,6,61,16⟩,⟨98,9,62,32⟩,⟨98,12,63,16⟩,⟨99,3,60,64⟩,⟨99,19,65,32⟩,⟨99,53,70,4⟩]

def thresholds21_378 : List Threshold := [⟨100,15,64,32⟩,⟨100,23,66,16⟩,⟨100,28,67,16⟩,⟨100,42,69,4⟩,⟨101,5,61,16⟩,⟨101,8,62,8⟩]

def thresholds21_384 : List Threshold := [⟨101,34,68,16⟩,⟨102,11,63,32⟩,⟨104,4,61,32⟩,⟨104,14,64,16⟩,⟨104,18,65,32⟩,⟨105,7,62,64⟩]

def thresholds21_390 : List Threshold := [⟨106,10,63,64⟩,⟨106,22,66,16⟩,⟨107,3,61,64⟩,⟨107,27,67,16⟩,⟨108,6,62,64⟩,⟨108,13,64,16⟩]

def thresholds21_396 : List Threshold := [⟨108,17,65,4⟩,⟨109,9,63,16⟩,⟨109,33,68,16⟩,⟨109,41,69,4⟩,⟨109,52,70,4⟩,⟨111,5,62,64⟩]

def thresholds21_402 : List Threshold := [⟨111,21,66,8⟩,⟨112,8,63,4⟩,⟨112,12,64,32⟩,⟨113,4,62,8⟩,⟨113,16,65,32⟩,⟨113,26,67,8⟩]

def thresholds21_408 : List Threshold := [⟨116,3,62,32⟩,⟨116,7,63,64⟩,⟨116,11,64,64⟩,⟨116,20,66,8⟩,⟨116,32,68,8⟩,⟨117,15,65,16⟩]

def thresholds21_414 : List Threshold := [⟨117,40,69,1⟩,⟨118,51,70,2⟩,⟨119,6,63,64⟩,⟨119,10,64,32⟩,⟨119,25,67,8⟩,⟨121,5,63,8⟩]

def thresholds21_420 : List Threshold := [⟨121,14,65,32⟩,⟨121,19,66,16⟩,⟨122,9,64,16⟩,⟨123,31,68,8⟩,⟨124,4,63,32⟩,⟨125,8,64,8⟩]

def thresholds21_426 : List Threshold := [⟨125,13,65,32⟩,⟨125,18,66,4⟩,⟨125,24,67,32⟩,⟨126,39,69,8⟩,⟨127,3,63,64⟩,⟨127,50,70,2⟩]

def thresholds21_432 : List Threshold := [⟨128,7,64,8⟩,⟨128,12,65,16⟩,⟨129,17,66,2⟩,⟨129,30,68,4⟩,⟨130,23,67,16⟩,⟨131,6,64,16⟩]

def thresholds21_438 : List Threshold := [⟨131,11,65,2⟩,⟨133,16,66,4⟩,⟨133,38,69,4⟩,⟨134,5,64,32⟩,⟨134,22,67,4⟩,⟨135,10,65,32⟩]

def thresholds21_444 : List Threshold := [⟨135,29,68,4⟩,⟨136,49,70,4⟩,⟨137,4,64,32⟩,⟨137,15,66,16⟩,⟨138,9,65,32⟩,⟨139,3,64,8⟩]

def thresholds21_450 : List Threshold := [⟨139,21,67,16⟩,⟨140,37,69,4⟩,⟨141,8,65,32⟩,⟨141,14,66,32⟩,⟨141,28,68,16⟩]

def band21 : List Threshold :=
  thresholds21_0 ++
  thresholds21_6 ++
  thresholds21_12 ++
  thresholds21_18 ++
  thresholds21_24 ++
  thresholds21_30 ++
  thresholds21_36 ++
  thresholds21_42 ++
  thresholds21_48 ++
  thresholds21_54 ++
  thresholds21_60 ++
  thresholds21_66 ++
  thresholds21_72 ++
  thresholds21_78 ++
  thresholds21_84 ++
  thresholds21_90 ++
  thresholds21_96 ++
  thresholds21_102 ++
  thresholds21_108 ++
  thresholds21_114 ++
  thresholds21_120 ++
  thresholds21_126 ++
  thresholds21_132 ++
  thresholds21_138 ++
  thresholds21_144 ++
  thresholds21_150 ++
  thresholds21_156 ++
  thresholds21_162 ++
  thresholds21_168 ++
  thresholds21_174 ++
  thresholds21_180 ++
  thresholds21_186 ++
  thresholds21_192 ++
  thresholds21_198 ++
  thresholds21_204 ++
  thresholds21_210 ++
  thresholds21_216 ++
  thresholds21_222 ++
  thresholds21_228 ++
  thresholds21_234 ++
  thresholds21_240 ++
  thresholds21_246 ++
  thresholds21_252 ++
  thresholds21_258 ++
  thresholds21_264 ++
  thresholds21_270 ++
  thresholds21_276 ++
  thresholds21_282 ++
  thresholds21_288 ++
  thresholds21_294 ++
  thresholds21_300 ++
  thresholds21_306 ++
  thresholds21_312 ++
  thresholds21_318 ++
  thresholds21_324 ++
  thresholds21_330 ++
  thresholds21_336 ++
  thresholds21_342 ++
  thresholds21_348 ++
  thresholds21_354 ++
  thresholds21_360 ++
  thresholds21_366 ++
  thresholds21_372 ++
  thresholds21_378 ++
  thresholds21_384 ++
  thresholds21_390 ++
  thresholds21_396 ++
  thresholds21_402 ++
  thresholds21_408 ++
  thresholds21_414 ++
  thresholds21_420 ++
  thresholds21_426 ++
  thresholds21_432 ++
  thresholds21_438 ++
  thresholds21_444 ++
  thresholds21_450

end Height2307Orders
end Pack_Z6970H2307OrderData21

section Pack_Z6970H2307OrderData22

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

namespace Height2307Orders

def thresholds22_0 : List Threshold := [⟨1,3,15,32⟩,⟨1,4,26,512⟩,⟨1,5,34,512⟩,⟨1,6,40,16⟩,⟨1,7,44,512⟩,⟨1,8,47,512⟩]

def thresholds22_6 : List Threshold := [⟨1,9,50,512⟩,⟨1,10,53,64⟩,⟨1,11,55,64⟩,⟨1,12,56,512⟩,⟨1,13,58,512⟩,⟨1,14,59,512⟩]

def thresholds22_12 : List Threshold := [⟨1,15,60,512⟩,⟨1,16,61,512⟩,⟨1,17,62,512⟩,⟨1,18,63,512⟩,⟨1,19,64,128⟩,⟨1,21,65,512⟩]

def thresholds22_18 : List Threshold := [⟨1,23,66,512⟩,⟨1,25,67,512⟩,⟨1,27,68,256⟩,⟨1,30,69,256⟩,⟨1,34,70,512⟩,⟨1,38,71,64⟩]

def thresholds22_24 : List Threshold := [⟨1,44,72,128⟩,⟨1,52,73,128⟩,⟨2,3,16,512⟩,⟨2,4,27,512⟩,⟨2,8,48,256⟩,⟨3,3,17,512⟩]

def thresholds22_30 : List Threshold := [⟨3,4,28,512⟩,⟨3,5,35,512⟩,⟨3,7,45,128⟩,⟨3,9,51,256⟩,⟨3,12,57,32⟩,⟨3,22,66,16⟩]

def thresholds22_36 : List Threshold := [⟨3,33,70,16⟩,⟨4,3,19,512⟩,⟨4,4,29,256⟩,⟨4,5,36,256⟩,⟨4,6,41,512⟩,⟨4,24,67,32⟩]

def thresholds22_42 : List Threshold := [⟨4,51,73,4⟩,⟨5,3,20,512⟩,⟨5,4,30,128⟩,⟨5,8,49,32⟩,⟨5,15,61,8⟩,⟨6,3,22,32⟩]

def thresholds22_48 : List Threshold := [⟨6,5,37,512⟩,⟨6,6,42,512⟩,⟨6,7,46,256⟩,⟨6,10,54,32⟩,⟨6,14,60,32⟩,⟨6,16,62,64⟩]

def thresholds22_54 : List Threshold := [⟨6,20,65,32⟩,⟨7,3,23,512⟩,⟨7,4,31,512⟩,⟨7,5,38,16⟩,⟨7,9,52,128⟩,⟨7,11,56,16⟩]

def thresholds22_60 : List Threshold := [⟨7,43,72,8⟩,⟨8,3,24,512⟩,⟨8,4,32,512⟩,⟨8,6,43,256⟩,⟨8,13,59,64⟩,⟨8,17,63,64⟩]

def thresholds22_66 : List Threshold := [⟨8,29,69,16⟩,⟨9,3,25,512⟩,⟨9,4,33,512⟩,⟨9,5,39,256⟩,⟨9,7,47,256⟩,⟨9,8,50,128⟩]

def thresholds22_72 : List Threshold := [⟨9,26,68,16⟩,⟨9,37,71,8⟩,⟨10,3,26,512⟩,⟨10,4,34,256⟩,⟨10,6,44,64⟩,⟨11,3,27,512⟩]

def thresholds22_78 : List Threshold := [⟨11,5,40,512⟩,⟨11,12,58,128⟩,⟨11,18,64,4⟩,⟨12,3,29,16⟩,⟨12,4,35,512⟩,⟨12,7,48,256⟩]

def thresholds22_84 : List Threshold := [⟨12,9,53,256⟩,⟨12,10,55,128⟩,⟨13,3,30,64⟩,⟨13,4,36,512⟩,⟨13,5,41,512⟩,⟨13,6,45,512⟩]

def thresholds22_90 : List Threshold := [⟨13,8,51,256⟩,⟨14,3,31,128⟩,⟨14,4,37,256⟩,⟨14,11,57,128⟩,⟨15,3,32,64⟩,⟨15,5,42,512⟩]

def thresholds22_96 : List Threshold := [⟨15,6,46,256⟩,⟨15,7,49,256⟩,⟨15,21,66,32⟩,⟨15,23,67,8⟩,⟨15,32,70,16⟩,⟨16,3,33,64⟩]

def thresholds22_102 : List Threshold := [⟨16,4,38,512⟩,⟨16,9,54,64⟩,⟨16,14,61,32⟩,⟨16,50,73,2⟩,⟨17,3,34,4⟩,⟨17,4,39,512⟩]

def thresholds22_108 : List Threshold := [⟨17,5,43,512⟩,⟨17,8,52,512⟩,⟨17,10,56,32⟩,⟨17,13,60,64⟩,⟨17,15,62,64⟩,⟨17,19,65,16⟩]

def thresholds22_114 : List Threshold := [⟨18,6,47,512⟩,⟨18,7,50,128⟩,⟨18,12,59,32⟩,⟨19,3,35,512⟩,⟨19,4,40,512⟩,⟨19,5,44,512⟩]

def thresholds22_120 : List Threshold := [⟨19,16,63,64⟩,⟨19,28,69,2⟩,⟨19,42,72,8⟩,⟨20,3,36,512⟩,⟨20,4,41,512⟩,⟨20,6,48,128⟩]

def thresholds22_126 : List Threshold := [⟨20,11,58,4⟩,⟨20,25,68,8⟩,⟨21,3,37,512⟩,⟨21,5,45,512⟩,⟨21,7,51,32⟩,⟨21,8,53,512⟩]

def thresholds22_132 : List Threshold := [⟨21,9,55,128⟩,⟨21,36,71,16⟩,⟨22,3,38,512⟩,⟨22,4,42,512⟩,⟨22,17,64,32⟩,⟨23,3,39,256⟩]

def thresholds22_138 : List Threshold := [⟨23,4,43,128⟩,⟨23,5,46,512⟩,⟨23,6,49,512⟩,⟨23,10,57,64⟩,⟨24,3,40,8⟩,⟨25,4,44,512⟩]

def thresholds22_144 : List Threshold := [⟨25,5,47,512⟩,⟨25,7,52,512⟩,⟨25,8,54,256⟩,⟨25,20,66,16⟩,⟨26,3,41,512⟩,⟨26,6,50,512⟩]

def thresholds22_150 : List Threshold := [⟨26,9,56,128⟩,⟨26,12,60,32⟩,⟨26,13,61,64⟩,⟨26,14,62,8⟩,⟨26,22,67,16⟩,⟨26,31,70,8⟩]

def thresholds22_156 : List Threshold := [⟨27,3,42,512⟩,⟨27,4,45,512⟩,⟨27,5,48,512⟩,⟨27,11,59,16⟩,⟨27,18,65,8⟩,⟨28,6,51,16⟩]

def thresholds22_162 : List Threshold := [⟨28,7,53,64⟩,⟨28,15,63,16⟩,⟨28,49,73,4⟩,⟨29,3,43,512⟩,⟨29,4,46,512⟩,⟨29,5,49,128⟩]

def thresholds22_168 : List Threshold := [⟨29,8,55,128⟩,⟨29,10,58,64⟩,⟨30,3,44,512⟩,⟨30,4,47,64⟩,⟨30,27,69,4⟩,⟨30,41,72,4⟩]

def thresholds22_174 : List Threshold := [⟨31,3,45,32⟩,⟨31,6,52,32⟩,⟨31,9,57,64⟩,⟨31,24,68,32⟩,⟨32,4,48,128⟩,⟨32,5,50,512⟩]

def thresholds22_180 : List Threshold := [⟨32,7,54,256⟩,⟨32,16,64,64⟩,⟨32,35,71,8⟩,⟨33,3,46,512⟩,⟨33,8,56,32⟩,⟨34,4,49,128⟩]

def thresholds22_186 : List Threshold := [⟨34,5,51,256⟩,⟨34,6,53,32⟩,⟨34,11,60,16⟩,⟨34,12,61,16⟩,⟨35,3,47,512⟩,⟨35,7,55,8⟩]

def thresholds22_192 : List Threshold := [⟨35,10,59,64⟩,⟨35,13,62,32⟩,⟨35,19,66,32⟩,⟨36,3,48,32⟩,⟨36,4,50,64⟩,⟨36,9,58,32⟩]

def thresholds22_198 : List Threshold := [⟨36,21,67,16⟩,⟨37,5,52,512⟩,⟨37,6,54,8⟩,⟨37,14,63,64⟩,⟨37,17,65,64⟩,⟨37,30,70,16⟩]

def thresholds22_204 : List Threshold := [⟨38,3,49,128⟩,⟨38,8,57,256⟩,⟨39,4,51,512⟩,⟨39,5,53,64⟩,⟨39,7,56,64⟩,⟨40,3,50,128⟩]

def thresholds22_210 : List Threshold := [⟨40,15,64,16⟩,⟨40,26,69,1⟩,⟨40,48,73,8⟩,⟨41,4,52,512⟩,⟨41,6,55,512⟩,⟨41,10,60,8⟩]

def thresholds22_216 : List Threshold := [⟨41,23,68,32⟩,⟨41,40,72,4⟩,⟨42,3,51,128⟩,⟨42,5,54,256⟩,⟨42,8,58,16⟩,⟨42,9,59,128⟩]

def thresholds22_222 : List Threshold := [⟨42,11,61,128⟩,⟨43,4,53,64⟩,⟨43,7,57,64⟩,⟨43,12,62,128⟩,⟨43,34,71,16⟩,⟨44,6,56,128⟩]

def thresholds22_228 : List Threshold := [⟨44,18,66,32⟩,⟨45,3,52,512⟩,⟨45,5,55,128⟩,⟨45,13,63,128⟩,⟨45,16,65,32⟩,⟨45,20,67,16⟩]

def thresholds22_234 : List Threshold := [⟨46,4,54,256⟩,⟨47,3,53,512⟩,⟨47,7,58,16⟩,⟨47,8,59,64⟩,⟨47,9,60,32⟩,⟨47,29,70,16⟩]

def thresholds22_240 : List Threshold := [⟨48,5,56,64⟩,⟨48,6,57,256⟩,⟨48,10,61,64⟩,⟨48,14,64,64⟩,⟨49,3,54,32⟩,⟨49,4,55,512⟩]

def thresholds22_246 : List Threshold := [⟨49,11,62,32⟩,⟨50,22,68,32⟩,⟨50,25,69,16⟩,⟨51,12,63,16⟩,⟨51,47,73,8⟩,⟨52,3,55,128⟩]

def thresholds22_252 : List Threshold := [⟨52,4,56,256⟩,⟨52,5,57,512⟩,⟨52,6,58,512⟩,⟨52,7,59,256⟩,⟨52,8,60,32⟩,⟨52,17,66,32⟩]

def thresholds22_258 : List Threshold := [⟨52,39,72,8⟩,⟨53,9,61,32⟩,⟨53,15,65,64⟩,⟨53,19,67,4⟩,⟨53,33,71,16⟩,⟨55,3,56,128⟩]

def thresholds22_264 : List Threshold := [⟨55,4,57,128⟩,⟨55,5,58,32⟩,⟨55,10,62,128⟩,⟨55,13,64,128⟩,⟨56,6,59,256⟩,⟨56,28,70,4⟩]

def thresholds22_270 : List Threshold := [⟨57,7,60,256⟩,⟨57,11,63,64⟩,⟨58,3,57,64⟩,⟨58,8,61,128⟩,⟨58,21,68,16⟩,⟨59,4,58,512⟩]

def thresholds22_276 : List Threshold := [⟨59,5,59,16⟩,⟨59,9,62,8⟩,⟨59,14,65,32⟩,⟨59,16,66,32⟩,⟨59,24,69,32⟩,⟨60,6,60,32⟩]

def thresholds22_282 : List Threshold := [⟨60,12,64,16⟩,⟨61,18,67,32⟩,⟨61,46,73,4⟩,⟨62,3,58,256⟩,⟨62,7,61,256⟩,⟨62,10,63,64⟩]

def thresholds22_288 : List Threshold := [⟨62,32,71,8⟩,⟨62,38,72,8⟩,⟨63,4,59,512⟩,⟨64,5,60,256⟩,⟨64,8,62,256⟩,⟨65,6,61,32⟩]

def thresholds22_294 : List Threshold := [⟨65,11,64,32⟩,⟨65,13,65,64⟩,⟨65,15,66,16⟩,⟨65,27,70,8⟩,⟨66,3,59,512⟩,⟨66,9,63,32⟩]

def thresholds22_300 : List Threshold := [⟨66,20,68,32⟩,⟨67,4,60,128⟩,⟨67,7,62,16⟩,⟨67,23,69,32⟩,⟨68,17,67,64⟩,⟨69,5,61,256⟩]

def thresholds22_306 : List Threshold := [⟨70,3,60,256⟩,⟨70,8,63,64⟩,⟨70,10,64,128⟩,⟨70,12,65,64⟩,⟨71,6,62,128⟩,⟨71,14,66,64⟩]

def thresholds22_312 : List Threshold := [⟨71,31,71,8⟩,⟨71,37,72,4⟩,⟨71,45,73,4⟩,⟨72,4,61,256⟩,⟨72,19,68,4⟩,⟨73,16,67,4⟩]

def thresholds22_318 : List Threshold := [⟨73,26,70,8⟩,⟨74,5,62,128⟩,⟨74,7,63,128⟩,⟨74,9,64,128⟩,⟨74,11,65,32⟩,⟨74,22,69,16⟩]

def thresholds22_324 : List Threshold := [⟨75,3,61,256⟩,⟨76,13,66,64⟩,⟨77,4,62,128⟩,⟨77,6,63,128⟩,⟨77,8,64,32⟩,⟨78,10,65,32⟩]

def thresholds22_330 : List Threshold := [⟨78,18,68,2⟩,⟨79,15,67,64⟩,⟨79,30,71,1⟩,⟨80,3,62,128⟩,⟨80,5,63,64⟩,⟨80,12,66,32⟩]

def thresholds22_336 : List Threshold := [⟨80,36,72,4⟩,⟨81,7,64,128⟩,⟨81,21,69,32⟩,⟨81,25,70,16⟩,⟨81,44,73,8⟩,⟨82,9,65,64⟩]

def thresholds22_342 : List Threshold := [⟨83,4,63,128⟩,⟨83,14,67,8⟩,⟨84,6,64,128⟩,⟨84,11,66,32⟩,⟨84,17,68,32⟩,⟨85,8,65,16⟩]

def thresholds22_348 : List Threshold := [⟨86,3,63,256⟩,⟨87,5,64,128⟩,⟨87,20,69,32⟩,⟨87,29,71,8⟩,⟨88,10,66,64⟩,⟨88,13,67,64⟩]

def thresholds22_354 : List Threshold := [⟨88,24,70,32⟩,⟨89,7,65,128⟩,⟨89,16,68,32⟩,⟨89,35,72,8⟩,⟨90,4,64,128⟩,⟨90,43,73,8⟩]

def thresholds22_360 : List Threshold := [⟨91,9,66,32⟩,⟨92,3,64,32⟩,⟨92,6,65,128⟩,⟨92,12,67,64⟩,⟨92,19,69,16⟩,⟨93,15,68,16⟩]

def thresholds22_366 : List Threshold := [⟨93,54,74,4⟩,⟨94,5,65,2⟩,⟨94,23,70,16⟩,⟨94,28,71,2⟩,⟨95,8,66,128⟩,⟨95,11,67,16⟩]

def thresholds22_372 : List Threshold := [⟨97,4,65,32⟩,⟨97,14,68,8⟩,⟨97,18,69,16⟩,⟨97,34,72,16⟩,⟨98,7,66,128⟩,⟨99,10,67,64⟩]

def thresholds22_378 : List Threshold := [⟨99,42,73,8⟩,⟨100,3,65,64⟩,⟨100,22,70,32⟩,⟨101,6,66,128⟩,⟨101,13,68,16⟩,⟨101,27,71,8⟩]

def thresholds22_384 : List Threshold := [⟨102,9,67,32⟩,⟨102,17,69,32⟩,⟨102,53,74,1⟩,⟨103,5,66,16⟩,⟨104,33,72,4⟩,⟨105,8,67,32⟩]

def thresholds22_390 : List Threshold := [⟨105,12,68,64⟩,⟨105,21,70,32⟩,⟨106,4,66,64⟩,⟨106,16,69,32⟩,⟨107,26,71,8⟩,⟨107,41,73,4⟩]

def thresholds22_396 : List Threshold := [⟨108,7,67,32⟩,⟨108,11,68,16⟩,⟨109,3,66,128⟩,⟨109,20,70,4⟩,⟨110,15,69,32⟩,⟨111,6,67,64⟩]

def thresholds22_402 : List Threshold := [⟨111,10,68,4⟩,⟨111,32,72,8⟩,⟨112,52,74,8⟩,⟨113,14,69,4⟩,⟨113,25,71,16⟩,⟨114,5,67,64⟩]

def thresholds22_408 : List Threshold := [⟨114,19,70,32⟩,⟨115,9,68,64⟩,⟨115,40,73,8⟩,⟨116,4,67,16⟩,⟨117,13,69,32⟩,⟨118,8,68,64⟩]

def thresholds22_414 : List Threshold := [⟨118,18,70,16⟩,⟨118,24,71,16⟩,⟨118,31,72,16⟩,⟨119,3,67,64⟩,⟨120,7,68,8⟩,⟨120,12,69,16⟩]

def thresholds22_420 : List Threshold := [⟨120,51,74,2⟩,⟨122,17,70,32⟩,⟨122,39,73,2⟩,⟨123,6,68,32⟩,⟨123,11,69,2⟩,⟨123,23,71,32⟩]

def thresholds22_426 : List Threshold := [⟨124,30,72,16⟩,⟨126,5,68,64⟩,⟨126,16,70,32⟩,⟨127,10,69,64⟩,⟨127,22,71,16⟩,⟨128,4,68,8⟩]

def thresholds22_432 : List Threshold := [⟨129,9,69,1⟩,⟨129,15,70,16⟩,⟨129,29,72,8⟩,⟨129,38,73,4⟩,⟨129,50,74,8⟩,⟨131,3,68,64⟩]

def thresholds22_438 : List Threshold := [⟨131,21,71,8⟩,⟨132,8,69,8⟩,⟨133,14,70,32⟩,⟨134,28,72,8⟩,⟨135,7,69,32⟩,⟨135,20,71,8⟩]

def thresholds22_444 : List Threshold := [⟨136,13,70,32⟩,⟨136,37,73,8⟩,⟨137,49,74,8⟩,⟨138,6,69,32⟩]

def band22 : List Threshold :=
  thresholds22_0 ++
  thresholds22_6 ++
  thresholds22_12 ++
  thresholds22_18 ++
  thresholds22_24 ++
  thresholds22_30 ++
  thresholds22_36 ++
  thresholds22_42 ++
  thresholds22_48 ++
  thresholds22_54 ++
  thresholds22_60 ++
  thresholds22_66 ++
  thresholds22_72 ++
  thresholds22_78 ++
  thresholds22_84 ++
  thresholds22_90 ++
  thresholds22_96 ++
  thresholds22_102 ++
  thresholds22_108 ++
  thresholds22_114 ++
  thresholds22_120 ++
  thresholds22_126 ++
  thresholds22_132 ++
  thresholds22_138 ++
  thresholds22_144 ++
  thresholds22_150 ++
  thresholds22_156 ++
  thresholds22_162 ++
  thresholds22_168 ++
  thresholds22_174 ++
  thresholds22_180 ++
  thresholds22_186 ++
  thresholds22_192 ++
  thresholds22_198 ++
  thresholds22_204 ++
  thresholds22_210 ++
  thresholds22_216 ++
  thresholds22_222 ++
  thresholds22_228 ++
  thresholds22_234 ++
  thresholds22_240 ++
  thresholds22_246 ++
  thresholds22_252 ++
  thresholds22_258 ++
  thresholds22_264 ++
  thresholds22_270 ++
  thresholds22_276 ++
  thresholds22_282 ++
  thresholds22_288 ++
  thresholds22_294 ++
  thresholds22_300 ++
  thresholds22_306 ++
  thresholds22_312 ++
  thresholds22_318 ++
  thresholds22_324 ++
  thresholds22_330 ++
  thresholds22_336 ++
  thresholds22_342 ++
  thresholds22_348 ++
  thresholds22_354 ++
  thresholds22_360 ++
  thresholds22_366 ++
  thresholds22_372 ++
  thresholds22_378 ++
  thresholds22_384 ++
  thresholds22_390 ++
  thresholds22_396 ++
  thresholds22_402 ++
  thresholds22_408 ++
  thresholds22_414 ++
  thresholds22_420 ++
  thresholds22_426 ++
  thresholds22_432 ++
  thresholds22_438 ++
  thresholds22_444

end Height2307Orders
end Pack_Z6970H2307OrderData22

section Pack_Z6970H2307OrderData23

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

namespace Height2307Orders

def thresholds23_0 : List Threshold := [⟨1,3,22,512⟩,⟨1,4,33,512⟩,⟨1,5,40,512⟩,⟨1,6,46,256⟩,⟨1,7,50,512⟩,⟨1,8,53,512⟩]

def thresholds23_6 : List Threshold := [⟨1,9,56,512⟩,⟨1,10,58,512⟩,⟨1,11,60,512⟩,⟨1,12,62,512⟩,⟨1,13,63,512⟩,⟨1,14,64,512⟩]

def thresholds23_12 : List Threshold := [⟨1,15,65,512⟩,⟨1,16,66,512⟩,⟨1,17,67,512⟩,⟨1,18,68,512⟩,⟨1,19,69,512⟩,⟨1,21,70,512⟩]

def thresholds23_18 : List Threshold := [⟨1,22,71,128⟩,⟨1,24,72,64⟩,⟨1,27,73,512⟩,⟨1,30,74,512⟩,⟨1,33,75,16⟩,⟨1,38,76,128⟩]

def thresholds23_24 : List Threshold := [⟨1,44,77,64⟩,⟨1,52,78,64⟩,⟨2,3,23,512⟩,⟨2,4,34,256⟩,⟨2,5,41,512⟩,⟨2,15,66,64⟩]

def thresholds23_30 : List Threshold := [⟨2,16,67,16⟩,⟨2,20,70,8⟩,⟨3,3,25,512⟩,⟨3,4,35,256⟩,⟨3,5,42,2⟩,⟨3,6,47,128⟩]

def thresholds23_36 : List Threshold := [⟨3,7,51,128⟩,⟨3,8,54,512⟩,⟨3,10,59,64⟩,⟨3,14,65,128⟩,⟨4,3,26,512⟩,⟨4,4,36,64⟩]

def thresholds23_42 : List Threshold := [⟨4,9,57,128⟩,⟨4,11,61,64⟩,⟨4,17,68,32⟩,⟨5,3,28,256⟩,⟨5,5,43,512⟩,⟨5,6,48,64⟩]

def thresholds23_48 : List Threshold := [⟨5,13,64,128⟩,⟨5,26,73,2⟩,⟨5,29,74,16⟩,⟨6,3,29,512⟩,⟨6,4,37,512⟩,⟨6,7,52,256⟩]

def thresholds23_54 : List Threshold := [⟨6,8,55,256⟩,⟨7,3,30,512⟩,⟨7,4,38,512⟩,⟨7,5,44,512⟩,⟨7,12,63,64⟩,⟨7,43,77,2⟩]

def thresholds23_60 : List Threshold := [⟨8,3,32,16⟩,⟨8,4,39,512⟩,⟨8,5,45,128⟩,⟨8,6,49,512⟩,⟨8,9,58,64⟩,⟨8,10,60,32⟩]

def thresholds23_66 : List Threshold := [⟨8,18,69,64⟩,⟨8,37,76,16⟩,⟨8,51,78,4⟩,⟨9,3,33,512⟩,⟨9,4,40,512⟩,⟨9,7,53,512⟩]

def thresholds23_72 : List Threshold := [⟨10,3,34,512⟩,⟨10,4,41,128⟩,⟨10,5,46,512⟩,⟨10,6,50,512⟩,⟨10,8,56,512⟩,⟨10,11,62,64⟩]

def thresholds23_78 : List Threshold := [⟨11,3,35,512⟩,⟨11,21,71,32⟩,⟨11,23,72,4⟩,⟨12,3,36,512⟩,⟨12,4,42,512⟩,⟨12,5,47,512⟩]

def thresholds23_84 : List Threshold := [⟨12,6,51,256⟩,⟨12,7,54,512⟩,⟨12,14,66,32⟩,⟨12,32,75,8⟩,⟨13,3,37,512⟩,⟨13,4,43,512⟩]

def thresholds23_90 : List Threshold := [⟨13,8,57,64⟩,⟨13,9,59,256⟩,⟨13,13,65,128⟩,⟨13,15,67,128⟩,⟨13,19,70,32⟩,⟨14,3,38,512⟩]

def thresholds23_96 : List Threshold := [⟨14,4,44,256⟩,⟨14,5,48,512⟩,⟨14,6,52,16⟩,⟨14,10,61,256⟩,⟨14,12,64,16⟩,⟨14,16,68,16⟩]

def thresholds23_102 : List Threshold := [⟨15,3,39,512⟩,⟨15,5,49,32⟩,⟨15,7,55,512⟩,⟨16,3,40,512⟩,⟨16,4,45,512⟩,⟨16,11,63,1⟩]

def thresholds23_108 : List Threshold := [⟨16,25,73,8⟩,⟨16,28,74,16⟩,⟨17,3,41,512⟩,⟨17,4,46,512⟩,⟨17,5,50,128⟩,⟨17,6,53,512⟩]

def thresholds23_114 : List Threshold := [⟨17,8,58,256⟩,⟨17,9,60,64⟩,⟨18,3,42,512⟩,⟨18,7,56,512⟩,⟨18,17,69,64⟩,⟨19,3,43,512⟩]

def thresholds23_120 : List Threshold := [⟨19,4,47,512⟩,⟨19,5,51,128⟩,⟨19,6,54,64⟩,⟨19,10,62,64⟩,⟨19,36,76,16⟩,⟨19,42,77,16⟩]

def thresholds23_126 : List Threshold := [⟨20,3,44,512⟩,⟨20,4,48,512⟩,⟨20,50,78,8⟩,⟨21,3,45,256⟩,⟨21,5,52,128⟩,⟨21,7,57,256⟩]

def thresholds23_132 : List Threshold := [⟨21,8,59,256⟩,⟨21,13,66,8⟩,⟨21,20,71,32⟩,⟨22,4,49,512⟩,⟨22,6,55,512⟩,⟨22,9,61,128⟩]

def thresholds23_138 : List Threshold := [⟨22,12,65,128⟩,⟨22,14,67,64⟩,⟨22,22,72,32⟩,⟨23,3,46,512⟩,⟨23,4,50,256⟩,⟨23,5,53,64⟩]

def thresholds23_144 : List Threshold := [⟨23,11,64,64⟩,⟨23,18,70,64⟩,⟨23,31,75,16⟩,⟨24,3,47,512⟩,⟨24,7,58,64⟩,⟨24,15,68,64⟩]

def thresholds23_150 : List Threshold := [⟨25,3,48,512⟩,⟨25,4,51,512⟩,⟨25,6,56,512⟩,⟨25,8,60,256⟩,⟨25,10,63,256⟩,⟨26,3,49,128⟩]

def thresholds23_156 : List Threshold := [⟨26,5,54,512⟩,⟨26,24,73,8⟩,⟨26,27,74,8⟩,⟨27,4,52,512⟩,⟨27,6,57,64⟩,⟨27,9,62,256⟩]

def thresholds23_162 : List Threshold := [⟨27,16,69,64⟩,⟨28,3,50,512⟩,⟨28,4,53,64⟩,⟨28,5,55,512⟩,⟨28,7,59,512⟩,⟨29,3,51,256⟩]

def thresholds23_168 : List Threshold := [⟨29,8,61,256⟩,⟨29,35,76,4⟩,⟨29,41,77,2⟩,⟨30,4,54,128⟩,⟨30,5,56,512⟩,⟨30,6,58,128⟩]

def thresholds23_174 : List Threshold := [⟨30,11,65,128⟩,⟨30,12,66,128⟩,⟨30,13,67,32⟩,⟨30,19,71,32⟩,⟨31,3,52,512⟩,⟨31,7,60,128⟩]

def thresholds23_180 : List Threshold := [⟨31,10,64,256⟩,⟨31,21,72,16⟩,⟨31,49,78,8⟩,⟨32,3,53,64⟩,⟨32,4,55,256⟩,⟨32,5,57,64⟩]

def thresholds23_186 : List Threshold := [⟨32,9,63,256⟩,⟨32,14,68,64⟩,⟨32,17,70,64⟩,⟨33,6,59,256⟩,⟨33,8,62,128⟩,⟨33,30,75,16⟩]

def thresholds23_192 : List Threshold := [⟨34,3,54,512⟩,⟨34,4,56,128⟩,⟨35,5,58,512⟩,⟨35,7,61,512⟩,⟨35,15,69,32⟩,⟨36,3,55,512⟩]

def thresholds23_198 : List Threshold := [⟨36,4,57,16⟩,⟨36,6,60,128⟩,⟨36,10,65,4⟩,⟨36,23,73,32⟩,⟨36,26,74,16⟩,⟨37,9,64,256⟩]

def thresholds23_204 : List Threshold := [⟨37,11,66,256⟩,⟨38,3,56,512⟩,⟨38,5,59,512⟩,⟨38,7,62,32⟩,⟨38,8,63,512⟩,⟨38,12,67,128⟩]

def thresholds23_210 : List Threshold := [⟨39,4,58,512⟩,⟨39,6,61,64⟩,⟨39,13,68,16⟩,⟨39,18,71,64⟩,⟨39,34,76,4⟩,⟨40,3,57,512⟩]

def thresholds23_216 : List Threshold := [⟨40,5,60,64⟩,⟨40,16,70,64⟩,⟨40,20,72,32⟩,⟨40,40,77,16⟩,⟨41,4,59,128⟩,⟨41,48,78,4⟩]

def thresholds23_222 : List Threshold := [⟨42,3,58,256⟩,⟨42,7,63,32⟩,⟨42,8,64,128⟩,⟨42,9,65,64⟩,⟨42,14,69,8⟩,⟨42,29,75,1⟩]

def thresholds23_228 : List Threshold := [⟨43,5,61,64⟩,⟨43,6,62,512⟩,⟨43,10,66,256⟩,⟨44,4,60,512⟩,⟨44,11,67,128⟩,⟨44,22,73,8⟩]

def thresholds23_234 : List Threshold := [⟨45,3,59,512⟩,⟨45,25,74,32⟩,⟨46,5,62,2⟩,⟨46,6,63,32⟩,⟨46,7,64,4⟩,⟨46,12,68,128⟩]

def thresholds23_240 : List Threshold := [⟨46,17,71,16⟩,⟨47,3,60,256⟩,⟨47,4,61,512⟩,⟨47,8,65,256⟩,⟨47,15,70,64⟩,⟨48,9,66,256⟩]

def thresholds23_246 : List Threshold := [⟨48,19,72,64⟩,⟨49,10,67,64⟩,⟨49,13,69,128⟩,⟨49,33,76,16⟩,⟨49,39,77,1⟩,⟨50,3,61,512⟩]

def thresholds23_252 : List Threshold := [⟨50,4,62,512⟩,⟨50,5,63,256⟩,⟨50,6,64,64⟩,⟨51,7,65,128⟩,⟨51,11,68,64⟩,⟨51,28,75,4⟩]

def thresholds23_258 : List Threshold := [⟨51,47,78,4⟩,⟨52,8,66,128⟩,⟨52,21,73,16⟩,⟨53,3,62,512⟩,⟨53,4,63,128⟩,⟨53,14,70,32⟩]

def thresholds23_264 : List Threshold := [⟨53,16,71,32⟩,⟨53,24,74,16⟩,⟨54,5,64,512⟩,⟨54,9,67,256⟩,⟨54,12,69,32⟩,⟨55,6,65,512⟩]

def thresholds23_270 : List Threshold := [⟨55,18,72,32⟩,⟨56,3,63,128⟩,⟨56,7,66,256⟩,⟨56,10,68,128⟩,⟨57,4,64,256⟩,⟨58,5,65,256⟩]

def thresholds23_276 : List Threshold := [⟨58,8,67,256⟩,⟨58,32,76,16⟩,⟨59,6,66,64⟩,⟨59,11,69,64⟩,⟨59,13,70,128⟩,⟨59,15,71,32⟩]

def thresholds23_282 : List Threshold := [⟨59,20,73,8⟩,⟨59,38,77,8⟩,⟨60,3,64,512⟩,⟨60,9,68,128⟩,⟨60,27,75,32⟩,⟨61,4,65,256⟩]

def thresholds23_288 : List Threshold := [⟨61,7,67,64⟩,⟨61,17,72,16⟩,⟨61,23,74,32⟩,⟨61,46,78,8⟩,⟨62,5,66,16⟩,⟨63,10,69,32⟩]

def thresholds23_294 : List Threshold := [⟨63,12,70,32⟩,⟨64,3,65,512⟩,⟨64,6,67,16⟩,⟨64,8,68,256⟩,⟨64,14,71,32⟩,⟨65,4,66,32⟩]

def thresholds23_300 : List Threshold := [⟨66,19,73,32⟩,⟨66,31,76,8⟩,⟨67,5,67,16⟩,⟨67,7,68,128⟩,⟨67,9,69,64⟩,⟨67,11,70,8⟩]

def thresholds23_306 : List Threshold := [⟨67,16,72,64⟩,⟨67,26,75,8⟩,⟨68,3,66,128⟩,⟨68,22,74,32⟩,⟨68,37,77,16⟩,⟨69,13,71,64⟩]

def thresholds23_312 : List Threshold := [⟨70,4,67,64⟩,⟨70,6,68,64⟩,⟨70,8,69,16⟩,⟨70,45,78,4⟩,⟨71,10,70,32⟩,⟨72,15,72,64⟩]

def thresholds23_318 : List Threshold := [⟨72,18,73,64⟩,⟨73,3,67,128⟩,⟨73,5,68,64⟩,⟨73,12,71,64⟩,⟨74,7,69,256⟩,⟨74,21,74,16⟩]

def thresholds23_324 : List Threshold := [⟨74,25,75,4⟩,⟨74,30,76,16⟩,⟨75,9,70,128⟩,⟨76,4,68,128⟩,⟨76,14,72,32⟩,⟨76,36,77,8⟩]

def thresholds23_330 : List Threshold := [⟨77,6,69,256⟩,⟨77,11,71,64⟩,⟨77,17,73,64⟩,⟨78,3,68,8⟩,⟨78,8,70,64⟩,⟨79,5,69,8⟩]

def thresholds23_336 : List Threshold := [⟨79,44,78,4⟩,⟨80,10,71,16⟩,⟨80,13,72,32⟩,⟨80,20,74,32⟩,⟨81,7,70,64⟩,⟨81,16,73,8⟩]

def thresholds23_342 : List Threshold := [⟨81,24,75,32⟩,⟨81,29,76,8⟩,⟨82,4,69,64⟩,⟨84,6,70,64⟩,⟨84,9,71,128⟩,⟨84,12,72,64⟩]

def thresholds23_348 : List Threshold := [⟨84,35,77,8⟩,⟨85,3,69,256⟩,⟨85,19,74,32⟩,⟨86,15,73,64⟩,⟨87,5,70,128⟩,⟨87,8,71,128⟩]

def thresholds23_354 : List Threshold := [⟨87,11,72,8⟩,⟨87,23,75,32⟩,⟨88,28,76,16⟩,⟨88,43,78,8⟩,⟨89,4,70,32⟩,⟨89,14,73,4⟩]

def thresholds23_360 : List Threshold := [⟨89,18,74,8⟩,⟨90,7,71,128⟩,⟨91,10,72,64⟩,⟨91,34,77,4⟩,⟨92,3,70,128⟩,⟨92,6,71,16⟩]

def thresholds23_366 : List Threshold := [⟨92,22,75,16⟩,⟨93,13,73,32⟩,⟨94,9,72,64⟩,⟨94,17,74,64⟩,⟨94,27,76,16⟩,⟨95,5,71,64⟩]

def thresholds23_372 : List Threshold := [⟨95,54,79,1⟩,⟨96,12,73,1⟩,⟨96,42,78,8⟩,⟨97,8,72,64⟩,⟨97,21,75,32⟩,⟨98,4,71,128⟩]

def thresholds23_378 : List Threshold := [⟨98,16,74,64⟩,⟨98,33,77,4⟩,⟨100,3,71,64⟩,⟨100,7,72,128⟩,⟨100,11,73,64⟩,⟨100,26,76,32⟩]

def thresholds23_384 : List Threshold := [⟨101,15,74,16⟩,⟨101,20,75,8⟩,⟨102,6,72,32⟩,⟨103,10,73,64⟩,⟨103,41,78,4⟩,⟨104,53,79,4⟩]

def thresholds23_390 : List Threshold := [⟨105,5,72,64⟩,⟨105,14,74,64⟩,⟨105,19,75,2⟩,⟨105,25,76,16⟩,⟨105,32,77,16⟩,⟨106,9,73,64⟩]

def thresholds23_396 : List Threshold := [⟨107,4,72,32⟩,⟨108,8,73,1⟩,⟨108,13,74,32⟩,⟨109,18,75,8⟩,⟨110,3,72,128⟩,⟨110,24,76,32⟩]

def thresholds23_402 : List Threshold := [⟨111,7,73,32⟩,⟨111,12,74,16⟩,⟨111,31,77,16⟩,⟨111,40,78,16⟩,⟨112,52,79,2⟩,⟨113,17,75,16⟩]

def thresholds23_408 : List Threshold := [⟨114,6,73,64⟩,⟨114,11,74,16⟩,⟨114,23,76,8⟩,⟨116,5,73,16⟩,⟨116,30,77,8⟩,⟨117,10,74,32⟩]

def thresholds23_414 : List Threshold := [⟨117,16,75,64⟩,⟨117,39,78,4⟩,⟨118,22,76,4⟩,⟨119,4,73,64⟩,⟨120,9,74,32⟩,⟨120,15,75,32⟩]

def thresholds23_420 : List Threshold := [⟨120,51,79,4⟩,⟨121,3,73,32⟩,⟨121,29,77,4⟩,⟨122,21,76,4⟩,⟨123,8,74,64⟩,⟨123,14,75,32⟩]

def thresholds23_426 : List Threshold := [⟨124,38,78,16⟩,⟨125,7,74,16⟩,⟨126,13,75,32⟩,⟨126,20,76,16⟩,⟨126,28,77,8⟩,⟨128,6,74,64⟩]

def thresholds23_432 : List Threshold := [⟨128,50,79,8⟩,⟨129,12,75,32⟩,⟨130,5,74,32⟩,⟨130,19,76,32⟩,⟨130,37,78,16⟩,⟨131,27,77,32⟩]

def thresholds23_438 : List Threshold := [⟨132,4,74,2⟩,⟨132,11,75,32⟩,⟨133,18,76,16⟩,⟨135,3,74,64⟩,⟨135,10,75,64⟩,⟨135,26,77,16⟩]

def thresholds23_444 : List Threshold := [⟨135,36,78,4⟩,⟨135,49,79,8⟩]

def band23 : List Threshold :=
  thresholds23_0 ++
  thresholds23_6 ++
  thresholds23_12 ++
  thresholds23_18 ++
  thresholds23_24 ++
  thresholds23_30 ++
  thresholds23_36 ++
  thresholds23_42 ++
  thresholds23_48 ++
  thresholds23_54 ++
  thresholds23_60 ++
  thresholds23_66 ++
  thresholds23_72 ++
  thresholds23_78 ++
  thresholds23_84 ++
  thresholds23_90 ++
  thresholds23_96 ++
  thresholds23_102 ++
  thresholds23_108 ++
  thresholds23_114 ++
  thresholds23_120 ++
  thresholds23_126 ++
  thresholds23_132 ++
  thresholds23_138 ++
  thresholds23_144 ++
  thresholds23_150 ++
  thresholds23_156 ++
  thresholds23_162 ++
  thresholds23_168 ++
  thresholds23_174 ++
  thresholds23_180 ++
  thresholds23_186 ++
  thresholds23_192 ++
  thresholds23_198 ++
  thresholds23_204 ++
  thresholds23_210 ++
  thresholds23_216 ++
  thresholds23_222 ++
  thresholds23_228 ++
  thresholds23_234 ++
  thresholds23_240 ++
  thresholds23_246 ++
  thresholds23_252 ++
  thresholds23_258 ++
  thresholds23_264 ++
  thresholds23_270 ++
  thresholds23_276 ++
  thresholds23_282 ++
  thresholds23_288 ++
  thresholds23_294 ++
  thresholds23_300 ++
  thresholds23_306 ++
  thresholds23_312 ++
  thresholds23_318 ++
  thresholds23_324 ++
  thresholds23_330 ++
  thresholds23_336 ++
  thresholds23_342 ++
  thresholds23_348 ++
  thresholds23_354 ++
  thresholds23_360 ++
  thresholds23_366 ++
  thresholds23_372 ++
  thresholds23_378 ++
  thresholds23_384 ++
  thresholds23_390 ++
  thresholds23_396 ++
  thresholds23_402 ++
  thresholds23_408 ++
  thresholds23_414 ++
  thresholds23_420 ++
  thresholds23_426 ++
  thresholds23_432 ++
  thresholds23_438 ++
  thresholds23_444

end Height2307Orders
end Pack_Z6970H2307OrderData23

section Pack_Z6970H2307OrderData24

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

namespace Height2307Orders

def thresholds24_0 : List Threshold := [⟨1,3,31,512⟩,⟨1,4,42,4⟩,⟨1,5,48,512⟩,⟨1,6,54,128⟩,⟨1,7,58,128⟩,⟨1,8,61,512⟩]

def thresholds24_6 : List Threshold := [⟨1,9,63,512⟩,⟨1,10,65,512⟩,⟨1,11,67,512⟩,⟨1,12,69,512⟩,⟨1,13,70,512⟩,⟨1,14,71,512⟩]

def thresholds24_12 : List Threshold := [⟨1,15,72,512⟩,⟨1,16,73,512⟩,⟨1,17,74,512⟩,⟨1,18,75,512⟩,⟨1,19,76,256⟩,⟨1,21,77,512⟩]

def thresholds24_18 : List Threshold := [⟨1,23,78,512⟩,⟨1,25,79,512⟩,⟨1,28,80,512⟩,⟨1,31,81,256⟩,⟨1,35,82,128⟩,⟨1,40,83,32⟩]

def thresholds24_24 : List Threshold := [⟨1,47,84,32⟩,⟨2,3,33,512⟩,⟨2,5,49,512⟩,⟨2,9,64,128⟩,⟨2,10,66,256⟩,⟨2,14,72,16⟩]

def thresholds24_30 : List Threshold := [⟨2,15,73,64⟩,⟨3,3,34,512⟩,⟨3,4,43,512⟩,⟨3,5,50,512⟩,⟨3,6,55,128⟩,⟨3,11,68,256⟩]

def thresholds24_36 : List Threshold := [⟨3,16,74,64⟩,⟨3,27,80,8⟩,⟨4,3,36,512⟩,⟨4,4,44,512⟩,⟨4,7,59,512⟩,⟨4,8,62,256⟩]

def thresholds24_42 : List Threshold := [⟨4,13,71,128⟩,⟨4,22,78,16⟩,⟨5,3,37,512⟩,⟨5,4,45,512⟩,⟨5,5,51,512⟩,⟨5,6,56,128⟩]

def thresholds24_48 : List Threshold := [⟨5,17,75,32⟩,⟨5,20,77,16⟩,⟨6,3,39,128⟩,⟨6,4,46,512⟩,⟨6,5,52,512⟩,⟨6,9,65,64⟩]

def thresholds24_54 : List Threshold := [⟨6,10,67,16⟩,⟨6,12,70,128⟩,⟨6,30,81,8⟩,⟨7,3,40,512⟩,⟨7,4,47,512⟩,⟨7,6,57,64⟩]

def thresholds24_60 : List Threshold := [⟨7,7,60,512⟩,⟨7,8,63,64⟩,⟨7,24,79,32⟩,⟨7,34,82,8⟩,⟨8,3,41,512⟩,⟨8,4,48,512⟩]

def thresholds24_66 : List Threshold := [⟨8,5,53,512⟩,⟨8,11,69,16⟩,⟨9,3,42,512⟩,⟨9,4,49,512⟩,⟨9,5,54,256⟩,⟨9,7,61,128⟩]

def thresholds24_72 : List Threshold := [⟨9,18,76,32⟩,⟨10,3,44,64⟩,⟨10,4,50,64⟩,⟨10,6,58,512⟩,⟨10,9,66,32⟩,⟨10,39,83,16⟩]

def thresholds24_78 : List Threshold := [⟨10,46,84,8⟩,⟨11,3,45,256⟩,⟨11,5,55,512⟩,⟨11,8,64,512⟩,⟨11,10,68,8⟩,⟨11,14,73,16⟩]

def thresholds24_84 : List Threshold := [⟨12,3,46,512⟩,⟨12,4,51,512⟩,⟨12,6,59,512⟩,⟨12,7,62,256⟩,⟨12,13,72,128⟩,⟨12,15,74,32⟩]

def thresholds24_90 : List Threshold := [⟨13,3,47,512⟩,⟨13,4,52,512⟩,⟨13,5,56,512⟩,⟨13,12,71,128⟩,⟨13,26,80,4⟩,⟨14,3,48,512⟩]

def thresholds24_96 : List Threshold := [⟨14,4,53,256⟩,⟨14,5,57,32⟩,⟨14,6,60,256⟩,⟨14,8,65,64⟩,⟨14,11,70,8⟩,⟨14,16,75,16⟩]

def thresholds24_102 : List Threshold := [⟨14,21,78,32⟩,⟨15,3,49,512⟩,⟨15,7,63,256⟩,⟨15,9,67,256⟩,⟨15,19,77,32⟩,⟨16,3,50,512⟩]

def thresholds24_108 : List Threshold := [⟨16,4,54,512⟩,⟨16,5,58,128⟩,⟨16,6,61,32⟩,⟨16,23,79,8⟩,⟨16,29,81,8⟩,⟨17,3,51,512⟩]

def thresholds24_114 : List Threshold := [⟨17,4,55,512⟩,⟨17,10,69,256⟩,⟨17,33,82,8⟩,⟨18,3,52,512⟩,⟨18,4,56,8⟩,⟨18,5,59,256⟩]

def thresholds24_120 : List Threshold := [⟨18,7,64,256⟩,⟨18,8,66,256⟩,⟨18,17,76,32⟩,⟨19,3,53,256⟩,⟨19,6,62,512⟩,⟨19,9,68,128⟩]

def thresholds24_126 : List Threshold := [⟨20,3,54,32⟩,⟨20,4,57,512⟩,⟨20,5,60,512⟩,⟨20,12,72,128⟩,⟨20,13,73,128⟩,⟨20,38,83,8⟩]

def thresholds24_132 : List Threshold := [⟨20,45,84,8⟩,⟨21,6,63,64⟩,⟨21,7,65,256⟩,⟨21,11,71,256⟩,⟨21,14,74,128⟩,⟨22,3,55,512⟩]

def thresholds24_138 : List Threshold := [⟨22,4,58,512⟩,⟨22,5,61,512⟩,⟨22,8,67,512⟩,⟨22,10,70,128⟩,⟨23,3,56,512⟩,⟨23,4,59,512⟩]

def thresholds24_144 : List Threshold := [⟨23,15,75,64⟩,⟨23,20,78,32⟩,⟨23,25,80,32⟩,⟨24,3,57,512⟩,⟨24,5,62,256⟩,⟨24,6,64,512⟩]

def thresholds24_150 : List Threshold := [⟨24,7,66,128⟩,⟨24,9,69,256⟩,⟨24,18,77,64⟩,⟨25,4,60,512⟩,⟨25,22,79,8⟩,⟨26,3,58,512⟩]

def thresholds24_156 : List Threshold := [⟨26,5,63,128⟩,⟨26,8,68,512⟩,⟨26,16,76,16⟩,⟨26,28,81,32⟩,⟨27,3,59,512⟩,⟨27,4,61,512⟩]

def thresholds24_162 : List Threshold := [⟨27,6,65,512⟩,⟨27,7,67,4⟩,⟨27,10,71,4⟩,⟨27,11,72,64⟩,⟨27,12,73,64⟩,⟨27,32,82,16⟩]

def thresholds24_168 : List Threshold := [⟨28,4,62,64⟩,⟨28,9,70,16⟩,⟨28,13,74,32⟩,⟨28,54,85,4⟩,⟨29,3,60,512⟩,⟨29,5,64,512⟩]

def thresholds24_174 : List Threshold := [⟨29,6,66,128⟩,⟨30,3,61,512⟩,⟨30,4,63,128⟩,⟨30,8,69,512⟩,⟨30,14,75,32⟩,⟨30,37,83,16⟩]

def thresholds24_180 : List Threshold := [⟨30,44,84,8⟩,⟨31,5,65,512⟩,⟨31,7,68,256⟩,⟨31,17,77,1⟩,⟨31,19,78,16⟩,⟨32,3,62,512⟩]

def thresholds24_186 : List Threshold := [⟨32,4,64,64⟩,⟨32,6,67,128⟩,⟨32,24,80,32⟩,⟨33,5,66,64⟩,⟨33,9,71,64⟩,⟨33,10,72,64⟩]

def thresholds24_192 : List Threshold := [⟨34,3,63,512⟩,⟨34,7,69,32⟩,⟨34,8,70,256⟩,⟨34,11,73,256⟩,⟨34,15,76,64⟩,⟨34,21,79,64⟩]

def thresholds24_198 : List Threshold := [⟨34,27,81,4⟩,⟨35,4,65,512⟩,⟨35,6,68,128⟩,⟨35,12,74,128⟩,⟨36,3,64,512⟩,⟨36,5,67,256⟩]

def thresholds24_204 : List Threshold := [⟨36,31,82,16⟩,⟨37,4,66,512⟩,⟨37,13,75,64⟩,⟨38,3,65,512⟩,⟨38,6,69,32⟩,⟨38,7,70,128⟩]

def thresholds24_210 : List Threshold := [⟨38,8,71,128⟩,⟨38,9,72,32⟩,⟨38,53,85,4⟩,⟨39,4,67,64⟩,⟨39,5,68,512⟩,⟨39,10,73,128⟩]

def thresholds24_216 : List Threshold := [⟨39,16,77,64⟩,⟨39,18,78,64⟩,⟨39,36,83,16⟩,⟨39,43,84,2⟩,⟨40,3,66,512⟩,⟨40,11,74,16⟩]

def thresholds24_222 : List Threshold := [⟨40,14,76,32⟩,⟨40,23,80,32⟩,⟨41,20,79,16⟩,⟨42,3,67,64⟩,⟨42,4,68,256⟩,⟨42,5,69,512⟩]

def thresholds24_228 : List Threshold := [⟨42,6,70,256⟩,⟨42,7,71,128⟩,⟨43,8,72,256⟩,⟨43,12,75,128⟩,⟨43,26,81,32⟩,⟨44,9,73,256⟩]

def thresholds24_234 : List Threshold := [⟨44,30,82,4⟩,⟨45,3,68,512⟩,⟨45,4,69,256⟩,⟨45,5,70,128⟩,⟨45,10,74,64⟩,⟨45,15,77,64⟩]

def thresholds24_240 : List Threshold := [⟨45,17,78,8⟩,⟨46,6,71,512⟩,⟨46,7,72,32⟩,⟨46,13,76,64⟩,⟨47,11,75,8⟩,⟨47,22,80,16⟩]

def thresholds24_246 : List Threshold := [⟨47,35,83,2⟩,⟨47,52,85,1⟩,⟨48,3,69,512⟩,⟨48,4,70,128⟩,⟨48,8,73,512⟩,⟨48,19,79,32⟩]

def thresholds24_252 : List Threshold := [⟨48,42,84,1⟩,⟨49,5,71,512⟩,⟨49,9,74,64⟩,⟨50,6,72,256⟩,⟨50,14,77,8⟩,⟨50,25,81,8⟩]

def thresholds24_258 : List Threshold := [⟨51,3,70,256⟩,⟨51,7,73,128⟩,⟨51,12,76,128⟩,⟨51,16,78,16⟩,⟨52,4,71,512⟩,⟨52,10,75,256⟩]

def thresholds24_264 : List Threshold := [⟨52,29,82,8⟩,⟨53,5,72,256⟩,⟨53,8,74,128⟩,⟨54,3,71,64⟩,⟨54,6,73,64⟩,⟨54,18,79,16⟩]

def thresholds24_270 : List Threshold := [⟨54,21,80,32⟩,⟨55,9,75,16⟩,⟨55,11,76,64⟩,⟨55,13,77,32⟩,⟨56,4,72,512⟩,⟨56,7,74,64⟩]

def thresholds24_276 : List Threshold := [⟨56,34,83,16⟩,⟨57,5,73,128⟩,⟨57,15,78,128⟩,⟨57,24,81,8⟩,⟨57,41,84,8⟩,⟨57,51,85,8⟩]

def thresholds24_282 : List Threshold := [⟨58,3,72,128⟩,⟨59,6,74,64⟩,⟨59,8,75,128⟩,⟨59,10,76,128⟩,⟨59,12,77,8⟩,⟨60,4,73,256⟩]

def thresholds24_288 : List Threshold := [⟨60,17,79,64⟩,⟨60,20,80,32⟩,⟨60,28,82,32⟩,⟨61,14,78,32⟩,⟨62,3,73,32⟩,⟨62,5,74,128⟩]

def thresholds24_294 : List Threshold := [⟨62,7,75,128⟩,⟨62,9,76,32⟩,⟨63,11,77,32⟩,⟨63,33,83,2⟩,⟨64,23,81,32⟩,⟨65,4,74,256⟩]

def thresholds24_300 : List Threshold := [⟨65,6,75,256⟩,⟨65,8,76,16⟩,⟨65,13,78,32⟩,⟨65,16,79,64⟩,⟨65,19,80,2⟩,⟨65,40,84,2⟩]

def thresholds24_306 : List Threshold := [⟨65,50,85,1⟩,⟨67,3,74,128⟩,⟨67,5,75,8⟩,⟨67,10,77,128⟩,⟨67,27,82,32⟩,⟨68,7,76,32⟩]

def thresholds24_312 : List Threshold := [⟨69,12,78,64⟩,⟨69,15,79,64⟩,⟨70,4,75,128⟩,⟨70,9,77,128⟩,⟨70,18,80,8⟩,⟨70,22,81,32⟩]

def thresholds24_318 : List Threshold := [⟨71,6,76,64⟩,⟨71,32,83,16⟩,⟨72,3,75,16⟩,⟨72,11,78,16⟩,⟨73,8,77,128⟩,⟨73,14,79,64⟩]

def thresholds24_324 : List Threshold := [⟨73,26,82,16⟩,⟨73,39,84,8⟩,⟨74,5,76,256⟩,⟨74,49,85,8⟩,⟨75,17,80,64⟩,⟨75,21,81,32⟩]

def thresholds24_330 : List Threshold := [⟨76,4,76,64⟩,⟨76,7,77,128⟩,⟨76,10,78,128⟩,⟨76,13,79,8⟩,⟨77,31,83,2⟩,⟨78,3,76,4⟩]

def thresholds24_336 : List Threshold := [⟨78,6,77,32⟩,⟨79,9,78,128⟩,⟨79,16,80,64⟩,⟨79,25,82,32⟩,⟨80,12,79,64⟩,⟨80,20,81,64⟩]

def thresholds24_342 : List Threshold := [⟨81,5,77,128⟩,⟨81,8,78,16⟩,⟨81,38,84,16⟩,⟨82,48,85,8⟩,⟨83,4,77,64⟩,⟨83,11,79,64⟩]

def thresholds24_348 : List Threshold := [⟨83,15,80,64⟩,⟨84,7,78,64⟩,⟨84,19,81,32⟩,⟨84,24,82,16⟩,⟨84,30,83,16⟩,⟨85,3,77,4⟩]

def thresholds24_354 : List Threshold := [⟨86,10,79,64⟩,⟨86,14,80,32⟩,⟨87,6,78,128⟩,⟨88,18,81,32⟩,⟨88,37,84,16⟩,⟨89,5,78,64⟩]

def thresholds24_360 : List Threshold := [⟨89,9,79,128⟩,⟨89,13,80,16⟩,⟨89,23,82,32⟩,⟨90,29,83,32⟩,⟨90,47,85,8⟩,⟨91,4,78,16⟩]

def thresholds24_366 : List Threshold := [⟨91,8,79,16⟩,⟨92,12,80,16⟩,⟨92,17,81,64⟩,⟨93,22,82,16⟩,⟨94,3,78,128⟩,⟨94,7,79,64⟩]

def thresholds24_372 : List Threshold := [⟨94,36,84,8⟩,⟨95,11,80,16⟩,⟨95,16,81,32⟩,⟨95,28,83,16⟩,⟨96,6,79,16⟩,⟨97,21,82,8⟩]

def thresholds24_378 : List Threshold := [⟨97,46,85,4⟩,⟨98,10,80,32⟩,⟨98,15,81,8⟩,⟨99,5,79,64⟩,⟨100,27,83,16⟩,⟨100,35,84,8⟩]

def thresholds24_384 : List Threshold := [⟨101,4,79,64⟩,⟨101,9,80,64⟩,⟨101,14,81,4⟩,⟨101,20,82,16⟩,⟨103,3,79,32⟩,⟨103,8,80,32⟩]

def thresholds24_390 : List Threshold := [⟨104,13,81,8⟩,⟨104,26,83,4⟩,⟨104,45,85,4⟩,⟨105,19,82,32⟩,⟨106,7,80,64⟩,⟨106,34,84,16⟩]

def thresholds24_396 : List Threshold := [⟨107,12,81,16⟩,⟨108,6,80,32⟩,⟨108,18,82,16⟩,⟨109,25,83,32⟩,⟨110,5,80,16⟩,⟨110,11,81,32⟩]

def thresholds24_402 : List Threshold := [⟨111,17,82,8⟩,⟨111,33,84,8⟩,⟨111,44,85,8⟩,⟨113,4,80,128⟩,⟨113,10,81,64⟩,⟨113,24,83,32⟩]

def thresholds24_408 : List Threshold := [⟨114,16,82,8⟩,⟨115,3,80,64⟩,⟨115,9,81,32⟩,⟨116,23,83,4⟩,⟨116,32,84,8⟩,⟨117,8,81,2⟩]

def thresholds24_414 : List Threshold := [⟨117,15,82,8⟩,⟨117,43,85,8⟩,⟨120,7,81,32⟩,⟨120,14,82,16⟩,⟨120,22,83,16⟩,⟨121,31,84,16⟩]

def thresholds24_420 : List Threshold := [⟨122,6,81,32⟩,⟨123,13,82,32⟩,⟨123,21,83,8⟩,⟨123,42,85,8⟩,⟨124,5,81,8⟩,⟨125,12,82,2⟩]

def thresholds24_426 : List Threshold := [⟨125,30,84,8⟩,⟨127,4,81,64⟩,⟨127,20,83,32⟩,⟨128,11,82,32⟩,⟨129,3,81,64⟩,⟨129,29,84,8⟩]

def thresholds24_432 : List Threshold := [⟨129,41,85,16⟩,⟨130,10,82,1⟩,⟨130,19,83,32⟩]

def band24 : List Threshold :=
  thresholds24_0 ++
  thresholds24_6 ++
  thresholds24_12 ++
  thresholds24_18 ++
  thresholds24_24 ++
  thresholds24_30 ++
  thresholds24_36 ++
  thresholds24_42 ++
  thresholds24_48 ++
  thresholds24_54 ++
  thresholds24_60 ++
  thresholds24_66 ++
  thresholds24_72 ++
  thresholds24_78 ++
  thresholds24_84 ++
  thresholds24_90 ++
  thresholds24_96 ++
  thresholds24_102 ++
  thresholds24_108 ++
  thresholds24_114 ++
  thresholds24_120 ++
  thresholds24_126 ++
  thresholds24_132 ++
  thresholds24_138 ++
  thresholds24_144 ++
  thresholds24_150 ++
  thresholds24_156 ++
  thresholds24_162 ++
  thresholds24_168 ++
  thresholds24_174 ++
  thresholds24_180 ++
  thresholds24_186 ++
  thresholds24_192 ++
  thresholds24_198 ++
  thresholds24_204 ++
  thresholds24_210 ++
  thresholds24_216 ++
  thresholds24_222 ++
  thresholds24_228 ++
  thresholds24_234 ++
  thresholds24_240 ++
  thresholds24_246 ++
  thresholds24_252 ++
  thresholds24_258 ++
  thresholds24_264 ++
  thresholds24_270 ++
  thresholds24_276 ++
  thresholds24_282 ++
  thresholds24_288 ++
  thresholds24_294 ++
  thresholds24_300 ++
  thresholds24_306 ++
  thresholds24_312 ++
  thresholds24_318 ++
  thresholds24_324 ++
  thresholds24_330 ++
  thresholds24_336 ++
  thresholds24_342 ++
  thresholds24_348 ++
  thresholds24_354 ++
  thresholds24_360 ++
  thresholds24_366 ++
  thresholds24_372 ++
  thresholds24_378 ++
  thresholds24_384 ++
  thresholds24_390 ++
  thresholds24_396 ++
  thresholds24_402 ++
  thresholds24_408 ++
  thresholds24_414 ++
  thresholds24_420 ++
  thresholds24_426 ++
  thresholds24_432

end Height2307Orders
end Pack_Z6970H2307OrderData24

section Pack_Z6970H2307OrderData25

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

namespace Height2307Orders

def thresholds25_0 : List Threshold := [⟨1,3,40,256⟩,⟨1,4,49,512⟩,⟨1,5,56,512⟩,⟨1,6,61,256⟩,⟨1,7,64,512⟩,⟨1,8,67,512⟩]

def thresholds25_6 : List Threshold := [⟨1,9,70,512⟩,⟨1,10,72,512⟩,⟨1,11,74,512⟩,⟨1,12,75,512⟩,⟨1,13,77,16⟩,⟨1,14,78,256⟩]

def thresholds25_12 : List Threshold := [⟨1,15,79,256⟩,⟨1,16,80,64⟩,⟨1,18,81,512⟩,⟨1,19,82,512⟩,⟨1,21,83,512⟩,⟨1,23,84,512⟩]

def thresholds25_18 : List Threshold := [⟨1,25,85,256⟩,⟨1,28,86,512⟩,⟨1,31,87,64⟩,⟨1,36,88,256⟩,⟨1,41,89,64⟩,⟨1,49,90,128⟩]

def thresholds25_24 : List Threshold := [⟨2,3,41,512⟩,⟨2,4,50,512⟩,⟨2,7,65,512⟩,⟨2,8,68,512⟩,⟨2,35,88,8⟩,⟨3,3,43,512⟩]

def thresholds25_30 : List Threshold := [⟨3,4,51,512⟩,⟨3,5,57,512⟩,⟨3,6,62,256⟩,⟨3,12,76,16⟩,⟨3,17,81,32⟩,⟨4,3,44,512⟩]

def thresholds25_36 : List Threshold := [⟨4,4,52,512⟩,⟨4,5,58,512⟩,⟨4,7,66,128⟩,⟨4,9,71,256⟩,⟨4,10,73,128⟩,⟨4,20,83,32⟩]

def thresholds25_42 : List Threshold := [⟨4,22,84,64⟩,⟨4,27,86,2⟩,⟨4,48,90,4⟩,⟨5,3,46,128⟩,⟨5,4,53,512⟩,⟨5,5,59,2⟩]

def thresholds25_48 : List Threshold := [⟨5,6,63,256⟩,⟨5,8,69,256⟩,⟨6,3,47,512⟩,⟨6,4,54,512⟩,⟨6,11,75,128⟩,⟨6,24,85,2⟩]

def thresholds25_54 : List Threshold := [⟨7,3,48,512⟩,⟨7,4,55,512⟩,⟨7,5,60,512⟩,⟨7,6,64,256⟩,⟨7,7,67,512⟩,⟨7,18,82,32⟩]

def thresholds25_60 : List Threshold := [⟨8,3,50,64⟩,⟨8,4,56,512⟩,⟨8,8,70,128⟩,⟨8,9,72,256⟩,⟨8,40,89,8⟩,⟨9,3,51,512⟩]

def thresholds25_66 : List Threshold := [⟨9,4,57,64⟩,⟨9,5,61,512⟩,⟨9,6,65,128⟩,⟨9,7,68,8⟩,⟨9,10,74,256⟩,⟨9,13,78,64⟩]

def thresholds25_72 : List Threshold := [⟨9,14,79,64⟩,⟨9,30,87,32⟩,⟨10,3,52,512⟩,⟨10,5,62,256⟩,⟨10,12,77,64⟩,⟨10,15,80,64⟩]

def thresholds25_78 : List Threshold := [⟨11,3,53,512⟩,⟨11,4,58,512⟩,⟨11,6,66,32⟩,⟨11,8,71,1⟩,⟨12,3,54,512⟩,⟨12,4,59,512⟩]

def thresholds25_84 : List Threshold := [⟨12,5,63,512⟩,⟨12,7,69,128⟩,⟨12,9,73,256⟩,⟨12,11,76,256⟩,⟨12,16,81,64⟩,⟨12,34,88,16⟩]

def thresholds25_90 : List Threshold := [⟨13,3,55,512⟩,⟨13,4,60,512⟩,⟨13,19,83,32⟩,⟨13,21,84,64⟩,⟨14,3,56,512⟩,⟨14,4,61,32⟩]

def thresholds25_96 : List Threshold := [⟨14,5,64,512⟩,⟨14,6,67,512⟩,⟨14,10,75,256⟩,⟨14,26,86,32⟩,⟨14,47,90,8⟩,⟨15,3,57,512⟩]

def thresholds25_102 : List Threshold := [⟨15,5,65,64⟩,⟨15,7,70,256⟩,⟨15,8,72,256⟩,⟨15,23,85,2⟩,⟨16,3,58,512⟩,⟨16,4,62,512⟩]

def thresholds25_108 : List Threshold := [⟨16,6,68,512⟩,⟨16,9,74,128⟩,⟨16,17,82,64⟩,⟨17,3,59,512⟩,⟨17,4,63,512⟩,⟨17,5,66,256⟩]

def thresholds25_114 : List Threshold := [⟨17,12,78,128⟩,⟨17,13,79,128⟩,⟨18,3,60,512⟩,⟨18,6,69,128⟩,⟨18,7,71,256⟩,⟨18,11,77,256⟩]

def thresholds25_120 : List Threshold := [⟨18,14,80,64⟩,⟨18,29,87,16⟩,⟨18,39,89,16⟩,⟨19,3,61,512⟩,⟨19,4,64,512⟩,⟨19,5,67,512⟩]

def thresholds25_126 : List Threshold := [⟨19,8,73,512⟩,⟨19,10,76,256⟩,⟨20,3,62,512⟩,⟨20,4,65,512⟩,⟨20,9,75,16⟩,⟨20,15,81,64⟩]

def thresholds25_132 : List Threshold := [⟨21,3,63,512⟩,⟨21,5,68,512⟩,⟨21,6,70,512⟩,⟨21,7,72,256⟩,⟨21,18,83,16⟩,⟨21,20,84,32⟩]

def thresholds25_138 : List Threshold := [⟨21,33,88,16⟩,⟨22,3,64,4⟩,⟨22,4,66,512⟩,⟨22,8,74,64⟩,⟨22,25,86,2⟩,⟨23,4,67,128⟩]

def thresholds25_144 : List Threshold := [⟨23,5,69,512⟩,⟨23,6,71,128⟩,⟨23,16,82,8⟩,⟨23,46,90,2⟩,⟨24,3,65,512⟩,⟨24,7,73,256⟩]

def thresholds25_150 : List Threshold := [⟨24,10,77,128⟩,⟨24,11,78,256⟩,⟨24,12,79,128⟩,⟨24,22,85,32⟩,⟨25,3,66,256⟩,⟨25,4,68,512⟩]

def thresholds25_156 : List Threshold := [⟨25,5,70,256⟩,⟨25,9,76,256⟩,⟨25,13,80,64⟩,⟨26,6,72,512⟩,⟨26,8,75,128⟩,⟨26,28,87,4⟩]

def thresholds25_162 : List Threshold := [⟨27,3,67,512⟩,⟨27,4,69,512⟩,⟨27,5,71,64⟩,⟨27,7,74,64⟩,⟨27,14,81,64⟩,⟨27,38,89,16⟩]

def thresholds25_168 : List Threshold := [⟨28,3,68,128⟩,⟨28,6,73,16⟩,⟨29,4,70,512⟩,⟨29,9,77,2⟩,⟨29,10,78,16⟩,⟨29,17,83,64⟩]

def thresholds25_174 : List Threshold := [⟨29,19,84,64⟩,⟨30,3,69,512⟩,⟨30,5,72,512⟩,⟨30,8,76,256⟩,⟨30,11,79,128⟩,⟨30,15,82,16⟩]

def thresholds25_180 : List Threshold := [⟨30,32,88,16⟩,⟨31,4,71,512⟩,⟨31,6,74,64⟩,⟨31,7,75,512⟩,⟨31,12,80,64⟩,⟨31,24,86,32⟩]

def thresholds25_186 : List Threshold := [⟨32,3,70,512⟩,⟨32,5,73,256⟩,⟨32,21,85,64⟩,⟨32,45,90,1⟩,⟨33,4,72,512⟩,⟨33,13,81,32⟩]

def thresholds25_192 : List Threshold := [⟨34,3,71,512⟩,⟨34,6,75,32⟩,⟨34,7,76,128⟩,⟨34,8,77,128⟩,⟨34,9,78,32⟩,⟨34,27,87,1⟩]

def thresholds25_198 : List Threshold := [⟨35,4,73,64⟩,⟨35,5,74,512⟩,⟨35,10,79,128⟩,⟨35,16,83,16⟩,⟨35,37,89,2⟩,⟨36,3,72,512⟩]

def thresholds25_204 : List Threshold := [⟨36,11,80,32⟩,⟨36,14,82,8⟩,⟨36,18,84,64⟩,⟨38,3,73,256⟩,⟨38,4,74,512⟩,⟨38,5,75,512⟩]

def thresholds25_210 : List Threshold := [⟨38,6,76,512⟩,⟨38,7,77,256⟩,⟨38,8,78,32⟩,⟨38,23,86,16⟩,⟨38,31,88,16⟩,⟨39,9,79,32⟩]

def thresholds25_216 : List Threshold := [⟨39,12,81,256⟩,⟨39,20,85,64⟩,⟨41,3,74,512⟩,⟨41,4,75,512⟩,⟨41,5,76,512⟩,⟨41,6,77,128⟩]

def thresholds25_222 : List Threshold := [⟨41,10,80,128⟩,⟨41,15,83,32⟩,⟨41,44,90,4⟩,⟨42,7,78,256⟩,⟨42,13,82,128⟩,⟨42,17,84,32⟩]

def thresholds25_228 : List Threshold := [⟨42,26,87,16⟩,⟨43,3,75,128⟩,⟨43,8,79,128⟩,⟨43,11,81,64⟩,⟨44,4,76,512⟩,⟨44,5,77,128⟩]

def thresholds25_234 : List Threshold := [⟨44,36,89,16⟩,⟨45,6,78,128⟩,⟨45,9,80,256⟩,⟨45,19,85,32⟩,⟨45,22,86,32⟩,⟨45,30,88,2⟩]

def thresholds25_240 : List Threshold := [⟨46,3,76,128⟩,⟨46,7,79,32⟩,⟨46,12,82,32⟩,⟨46,14,83,32⟩,⟨47,4,77,256⟩,⟨47,10,81,64⟩]

def thresholds25_246 : List Threshold := [⟨47,16,84,8⟩,⟨48,5,78,256⟩,⟨48,8,80,64⟩,⟨49,3,77,16⟩,⟨49,6,79,32⟩,⟨49,25,87,16⟩]

def thresholds25_252 : List Threshold := [⟨49,54,91,2⟩,⟨50,11,82,32⟩,⟨50,43,90,16⟩,⟨51,4,78,512⟩,⟨51,7,80,64⟩,⟨51,9,81,256⟩]

def thresholds25_258 : List Threshold := [⟨51,13,83,128⟩,⟨51,18,85,64⟩,⟨51,21,86,16⟩,⟨51,35,89,4⟩,⟨52,5,79,128⟩,⟨52,15,84,16⟩]

def thresholds25_264 : List Threshold := [⟨53,3,78,256⟩,⟨53,29,88,32⟩,⟨54,6,80,128⟩,⟨54,8,81,256⟩,⟨54,10,82,128⟩,⟨55,4,79,512⟩]

def thresholds25_270 : List Threshold := [⟨55,12,83,128⟩,⟨55,24,87,8⟩,⟨56,17,85,64⟩,⟨57,3,79,128⟩,⟨57,5,80,256⟩,⟨57,7,81,256⟩]

def thresholds25_276 : List Threshold := [⟨57,9,82,64⟩,⟨57,14,84,128⟩,⟨57,20,86,64⟩,⟨57,42,90,1⟩,⟨58,11,83,32⟩,⟨58,53,91,8⟩]

def thresholds25_282 : List Threshold := [⟨59,4,80,64⟩,⟨59,6,81,32⟩,⟨59,28,88,8⟩,⟨59,34,89,16⟩,⟨60,8,82,64⟩,⟨60,13,84,16⟩]

def thresholds25_288 : List Threshold := [⟨60,16,85,32⟩,⟨61,3,80,8⟩,⟨61,10,83,16⟩,⟨61,23,87,16⟩,⟨62,5,81,128⟩,⟨62,19,86,64⟩]

def thresholds25_294 : List Threshold := [⟨63,7,82,128⟩,⟨64,4,81,32⟩,⟨64,9,83,16⟩,⟨64,12,84,64⟩,⟨64,15,85,32⟩,⟨65,6,82,16⟩]

def thresholds25_300 : List Threshold := [⟨65,27,88,2⟩,⟨65,41,90,8⟩,⟨66,18,86,16⟩,⟨66,22,87,4⟩,⟨66,33,89,16⟩,⟨66,52,91,4⟩]

def thresholds25_306 : List Threshold := [⟨67,3,81,256⟩,⟨67,8,83,32⟩,⟨67,11,84,64⟩,⟨68,5,82,128⟩,⟨68,14,85,64⟩,⟨70,4,82,64⟩]

def thresholds25_312 : List Threshold := [⟨70,7,83,128⟩,⟨70,10,84,64⟩,⟨70,17,86,16⟩,⟨71,13,85,32⟩,⟨71,21,87,16⟩,⟨71,26,88,16⟩]

def thresholds25_318 : List Threshold := [⟨72,3,82,32⟩,⟨72,6,83,32⟩,⟨72,32,89,16⟩,⟨72,40,90,4⟩,⟨73,9,84,128⟩,⟨74,12,85,32⟩]

def thresholds25_324 : List Threshold := [⟨74,16,86,32⟩,⟨74,51,91,8⟩,⟨75,5,83,128⟩,⟨75,8,84,16⟩,⟨76,20,87,64⟩,⟨76,25,88,8⟩]

def thresholds25_330 : List Threshold := [⟨77,4,83,128⟩,⟨77,11,85,32⟩,⟨77,15,86,8⟩,⟨78,7,84,64⟩,⟨78,31,89,16⟩,⟨79,3,83,64⟩]

def thresholds25_336 : List Threshold := [⟨79,19,87,2⟩,⟨79,39,90,8⟩,⟨80,6,84,32⟩,⟨80,10,85,64⟩,⟨81,14,86,64⟩,⟨81,24,88,16⟩]

def thresholds25_342 : List Threshold := [⟨81,50,91,2⟩,⟨83,5,84,128⟩,⟨83,9,85,128⟩,⟨83,18,87,16⟩,⟨83,30,89,1⟩,⟨84,13,86,64⟩]

def thresholds25_348 : List Threshold := [⟨85,4,84,128⟩,⟨85,8,85,64⟩,⟨85,23,88,8⟩,⟨85,38,90,2⟩,⟨86,12,86,8⟩,⟨87,3,84,128⟩]

def thresholds25_354 : List Threshold := [⟨87,7,85,8⟩,⟨87,17,87,64⟩,⟨88,49,91,1⟩,⟨89,11,86,32⟩,⟨89,22,88,8⟩,⟨89,29,89,32⟩]

def thresholds25_360 : List Threshold := [⟨90,6,85,128⟩,⟨90,16,87,32⟩,⟨91,37,90,2⟩,⟨92,5,85,64⟩,⟨92,10,86,64⟩,⟨93,15,87,32⟩]

def thresholds25_366 : List Threshold := [⟨93,21,88,16⟩,⟨93,28,89,4⟩,⟨94,4,85,64⟩,⟨94,9,86,32⟩,⟨95,48,91,2⟩,⟨96,3,85,32⟩]

def thresholds25_372 : List Threshold := [⟨96,8,86,2⟩,⟨96,14,87,64⟩,⟨96,20,88,1⟩,⟨97,36,90,8⟩,⟨98,13,87,8⟩,⟨98,27,89,32⟩]

def thresholds25_378 : List Threshold := [⟨99,7,86,64⟩,⟨100,19,88,32⟩,⟨101,6,86,32⟩,⟨101,12,87,32⟩,⟨102,26,89,32⟩,⟨102,35,90,4⟩]

def thresholds25_384 : List Threshold := [⟨102,47,91,8⟩,⟨103,5,86,32⟩,⟨103,11,87,4⟩,⟨103,18,88,32⟩,⟨105,4,86,32⟩,⟨106,10,87,32⟩]

def thresholds25_390 : List Threshold := [⟨106,17,88,32⟩,⟨106,25,89,32⟩,⟨107,3,86,32⟩,⟨107,34,90,8⟩,⟨108,9,87,16⟩,⟨108,46,91,8⟩]

def thresholds25_396 : List Threshold := [⟨109,16,88,32⟩,⟨109,24,89,16⟩,⟨110,8,87,2⟩,⟨111,15,88,8⟩,⟨112,23,89,2⟩,⟨112,33,90,16⟩]

def thresholds25_402 : List Threshold := [⟨113,7,87,64⟩,⟨114,14,88,32⟩,⟨114,45,91,8⟩,⟨115,6,87,64⟩,⟨116,13,88,1⟩,⟨116,22,89,32⟩]

def thresholds25_408 : List Threshold := [⟨116,32,90,8⟩,⟨117,5,87,32⟩,⟨119,4,87,32⟩,⟨119,12,88,32⟩,⟨119,21,89,32⟩,⟨119,44,91,2⟩]

def thresholds25_414 : List Threshold := [⟨120,31,90,8⟩,⟨121,3,87,32⟩,⟨121,11,88,8⟩,⟨122,20,89,32⟩,⟨124,10,88,64⟩,⟨124,30,90,16⟩]

def thresholds25_420 : List Threshold := [⟨125,19,89,32⟩,⟨125,43,91,8⟩,⟨126,9,88,32⟩,⟨127,18,89,8⟩,⟨127,29,90,1⟩,⟨128,8,88,32⟩]

def thresholds25_426 : List Threshold := [⟨130,7,88,16⟩,⟨130,17,89,16⟩,⟨130,42,91,16⟩]

def band25 : List Threshold :=
  thresholds25_0 ++
  thresholds25_6 ++
  thresholds25_12 ++
  thresholds25_18 ++
  thresholds25_24 ++
  thresholds25_30 ++
  thresholds25_36 ++
  thresholds25_42 ++
  thresholds25_48 ++
  thresholds25_54 ++
  thresholds25_60 ++
  thresholds25_66 ++
  thresholds25_72 ++
  thresholds25_78 ++
  thresholds25_84 ++
  thresholds25_90 ++
  thresholds25_96 ++
  thresholds25_102 ++
  thresholds25_108 ++
  thresholds25_114 ++
  thresholds25_120 ++
  thresholds25_126 ++
  thresholds25_132 ++
  thresholds25_138 ++
  thresholds25_144 ++
  thresholds25_150 ++
  thresholds25_156 ++
  thresholds25_162 ++
  thresholds25_168 ++
  thresholds25_174 ++
  thresholds25_180 ++
  thresholds25_186 ++
  thresholds25_192 ++
  thresholds25_198 ++
  thresholds25_204 ++
  thresholds25_210 ++
  thresholds25_216 ++
  thresholds25_222 ++
  thresholds25_228 ++
  thresholds25_234 ++
  thresholds25_240 ++
  thresholds25_246 ++
  thresholds25_252 ++
  thresholds25_258 ++
  thresholds25_264 ++
  thresholds25_270 ++
  thresholds25_276 ++
  thresholds25_282 ++
  thresholds25_288 ++
  thresholds25_294 ++
  thresholds25_300 ++
  thresholds25_306 ++
  thresholds25_312 ++
  thresholds25_318 ++
  thresholds25_324 ++
  thresholds25_330 ++
  thresholds25_336 ++
  thresholds25_342 ++
  thresholds25_348 ++
  thresholds25_354 ++
  thresholds25_360 ++
  thresholds25_366 ++
  thresholds25_372 ++
  thresholds25_378 ++
  thresholds25_384 ++
  thresholds25_390 ++
  thresholds25_396 ++
  thresholds25_402 ++
  thresholds25_408 ++
  thresholds25_414 ++
  thresholds25_420 ++
  thresholds25_426

end Height2307Orders
end Pack_Z6970H2307OrderData25

section Pack_Z6970H2307OrderData26

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

namespace Height2307Orders

def thresholds26_0 : List Threshold := [⟨1,3,51,256⟩,⟨1,4,59,512⟩,⟨1,5,66,32⟩,⟨1,6,70,512⟩,⟨1,7,74,128⟩,⟨1,8,76,512⟩]

def thresholds26_6 : List Threshold := [⟨1,9,79,512⟩,⟨1,10,81,256⟩,⟨1,11,82,512⟩,⟨1,12,84,512⟩,⟨1,13,85,512⟩,⟨1,14,86,512⟩]

def thresholds26_12 : List Threshold := [⟨1,15,87,512⟩,⟨1,16,88,512⟩,⟨1,17,89,256⟩,⟨1,19,90,512⟩,⟨1,20,91,64⟩,⟨1,22,92,64⟩]

def thresholds26_18 : List Threshold := [⟨1,25,93,512⟩,⟨1,28,94,512⟩,⟨1,31,95,128⟩,⟨1,36,96,256⟩,⟨1,41,97,2⟩,⟨1,50,98,64⟩]

def thresholds26_24 : List Threshold := [⟨2,3,52,512⟩,⟨2,4,60,512⟩,⟨2,6,71,128⟩,⟨2,8,77,512⟩,⟨2,11,83,64⟩,⟨2,27,94,16⟩]

def thresholds26_30 : List Threshold := [⟨2,35,96,4⟩,⟨2,49,98,1⟩,⟨3,3,54,512⟩,⟨3,4,61,512⟩,⟨3,5,67,512⟩,⟨3,18,90,32⟩]

def thresholds26_36 : List Threshold := [⟨3,24,93,16⟩,⟨4,3,55,512⟩,⟨4,4,62,512⟩,⟨4,5,68,256⟩,⟨4,6,72,256⟩,⟨4,7,75,512⟩]

def thresholds26_42 : List Threshold := [⟨4,9,80,128⟩,⟨5,3,57,256⟩,⟨5,4,63,512⟩,⟨5,8,78,512⟩,⟨5,10,82,128⟩,⟨5,13,86,64⟩]

def thresholds26_48 : List Threshold := [⟨5,14,87,128⟩,⟨5,15,88,4⟩,⟨6,3,58,512⟩,⟨6,4,64,512⟩,⟨6,5,69,512⟩,⟨6,6,73,256⟩]

def thresholds26_54 : List Threshold := [⟨6,7,76,256⟩,⟨6,12,85,128⟩,⟨7,3,59,512⟩,⟨7,4,65,512⟩,⟨7,5,70,256⟩,⟨7,11,84,8⟩]

def thresholds26_60 : List Threshold := [⟨7,30,95,16⟩,⟨8,3,61,512⟩,⟨8,4,66,512⟩,⟨8,6,74,256⟩,⟨8,8,79,256⟩,⟨8,9,81,128⟩]

def thresholds26_66 : List Threshold := [⟨8,16,89,64⟩,⟨8,21,92,2⟩,⟨9,3,62,512⟩,⟨9,4,67,512⟩,⟨9,5,71,512⟩,⟨9,7,77,512⟩]

def thresholds26_72 : List Threshold := [⟨9,19,91,64⟩,⟨10,3,63,512⟩,⟨10,4,68,512⟩,⟨10,5,72,128⟩,⟨10,6,75,256⟩,⟨10,10,83,256⟩]

def thresholds26_78 : List Threshold := [⟨10,26,94,4⟩,⟨10,40,97,2⟩,⟨11,3,64,512⟩,⟨11,4,69,256⟩,⟨11,7,78,128⟩,⟨11,8,80,256⟩]

def thresholds26_84 : List Threshold := [⟨11,17,90,32⟩,⟨11,23,93,2⟩,⟨11,34,96,8⟩,⟨12,3,65,512⟩,⟨12,4,70,32⟩,⟨12,5,73,512⟩]

def thresholds26_90 : List Threshold := [⟨12,6,76,128⟩,⟨12,9,82,256⟩,⟨12,12,86,32⟩,⟨12,13,87,32⟩,⟨12,48,98,8⟩,⟨13,3,67,64⟩]

def thresholds26_96 : List Threshold := [⟨13,11,85,64⟩,⟨13,14,88,64⟩,⟨14,3,68,64⟩,⟨14,4,71,512⟩,⟨14,5,74,512⟩,⟨14,6,77,64⟩]

def thresholds26_102 : List Threshold := [⟨14,7,79,256⟩,⟨14,8,81,64⟩,⟨14,10,84,32⟩,⟨15,3,69,64⟩,⟨15,4,72,512⟩,⟨15,5,75,128⟩]

def thresholds26_108 : List Threshold := [⟨15,15,89,32⟩,⟨15,29,95,16⟩,⟨16,3,70,32⟩,⟨16,4,73,64⟩,⟨16,9,83,128⟩,⟨16,18,91,16⟩]

def thresholds26_114 : List Threshold := [⟨16,20,92,8⟩,⟨17,5,76,512⟩,⟨17,6,78,512⟩,⟨17,7,80,512⟩,⟨18,3,71,512⟩,⟨18,4,74,512⟩]

def thresholds26_120 : List Threshold := [⟨18,8,82,256⟩,⟨18,16,90,16⟩,⟨18,25,94,2⟩,⟨19,3,72,512⟩,⟨19,4,75,128⟩,⟨19,5,77,512⟩]

def thresholds26_126 : List Threshold := [⟨19,6,79,512⟩,⟨19,10,85,64⟩,⟨19,11,86,128⟩,⟨19,12,87,128⟩,⟨19,22,93,8⟩,⟨19,33,96,4⟩]

def thresholds26_132 : List Threshold := [⟨19,39,97,8⟩,⟨20,3,73,512⟩,⟨20,7,81,512⟩,⟨20,9,84,128⟩,⟨20,13,88,128⟩,⟨20,47,98,2⟩]

def thresholds26_138 : List Threshold := [⟨21,3,74,256⟩,⟨21,4,76,512⟩,⟨21,5,78,512⟩,⟨21,6,80,128⟩,⟨21,8,83,64⟩,⟨22,4,77,4⟩]

def thresholds26_144 : List Threshold := [⟨22,7,82,2⟩,⟨22,14,89,64⟩,⟨23,3,75,512⟩,⟨23,5,79,512⟩,⟨23,17,91,16⟩,⟨23,19,92,1⟩]

def thresholds26_150 : List Threshold := [⟨23,28,95,16⟩,⟨24,3,76,512⟩,⟨24,4,78,128⟩,⟨24,6,81,512⟩,⟨24,9,85,16⟩,⟨24,10,86,64⟩]

def thresholds26_156 : List Threshold := [⟨25,5,80,512⟩,⟨25,8,84,256⟩,⟨25,11,87,256⟩,⟨25,15,90,64⟩,⟨26,3,77,512⟩,⟨26,4,79,256⟩]

def thresholds26_162 : List Threshold := [⟨26,6,82,32⟩,⟨26,7,83,512⟩,⟨26,12,88,128⟩,⟨26,21,93,4⟩,⟨26,24,94,16⟩,⟨27,3,78,256⟩]

def thresholds26_168 : List Threshold := [⟨27,5,81,128⟩,⟨27,32,96,4⟩,⟨27,38,97,4⟩,⟨28,4,80,256⟩,⟨28,13,89,128⟩,⟨29,3,79,512⟩]

def thresholds26_174 : List Threshold := [⟨29,6,83,128⟩,⟨29,7,84,256⟩,⟨29,8,85,256⟩,⟨29,9,86,128⟩,⟨29,10,87,16⟩,⟨29,16,91,2⟩]

def thresholds26_180 : List Threshold := [⟨29,46,98,8⟩,⟨30,4,81,128⟩,⟨30,5,82,512⟩,⟨30,18,92,32⟩,⟨30,27,95,4⟩,⟨31,3,80,512⟩]

def thresholds26_186 : List Threshold := [⟨31,11,88,128⟩,⟨31,14,90,128⟩,⟨32,5,83,64⟩,⟨32,6,84,128⟩,⟨32,7,85,64⟩,⟨33,3,81,512⟩]

def thresholds26_192 : List Threshold := [⟨33,4,82,512⟩,⟨33,8,86,256⟩,⟨33,9,87,2⟩,⟨33,12,89,128⟩,⟨33,20,93,32⟩,⟨33,23,94,32⟩]

def thresholds26_198 : List Threshold := [⟨35,3,82,256⟩,⟨35,4,83,256⟩,⟨35,5,84,128⟩,⟨35,6,85,16⟩,⟨35,10,88,128⟩,⟨35,15,91,32⟩]

def thresholds26_204 : List Threshold := [⟨35,31,96,16⟩,⟨35,37,97,8⟩,⟨36,7,86,128⟩,⟨36,13,90,128⟩,⟨36,17,92,32⟩,⟨37,8,87,128⟩]

def thresholds26_210 : List Threshold := [⟨37,11,89,64⟩,⟨37,26,95,8⟩,⟨37,45,98,8⟩,⟨38,3,83,512⟩,⟨38,4,84,512⟩,⟨38,5,85,64⟩]

def thresholds26_216 : List Threshold := [⟨38,9,88,4⟩,⟨39,6,86,128⟩,⟨39,19,93,32⟩,⟨39,22,94,16⟩,⟨40,3,84,128⟩,⟨40,7,87,64⟩]

def thresholds26_222 : List Threshold := [⟨40,12,90,64⟩,⟨40,14,91,64⟩,⟨41,4,85,256⟩,⟨41,10,89,128⟩,⟨41,16,92,32⟩,⟨42,5,86,256⟩]

def thresholds26_228 : List Threshold := [⟨42,8,88,256⟩,⟨42,30,96,16⟩,⟨42,36,97,4⟩,⟨43,3,85,128⟩,⟨43,6,87,128⟩,⟨44,4,86,128⟩]

def thresholds26_234 : List Threshold := [⟨44,9,89,128⟩,⟨44,11,90,128⟩,⟨44,13,91,64⟩,⟨44,18,93,16⟩,⟨44,25,95,32⟩,⟨44,44,98,2⟩]

def thresholds26_240 : List Threshold := [⟨45,5,87,16⟩,⟨45,7,88,256⟩,⟨45,21,94,32⟩,⟨46,3,86,32⟩,⟨46,15,92,64⟩,⟨47,6,88,64⟩]

def thresholds26_246 : List Threshold := [⟨47,8,89,128⟩,⟨47,10,90,64⟩,⟨48,4,87,256⟩,⟨48,12,91,128⟩,⟨48,29,96,8⟩,⟨49,14,92,2⟩]

def thresholds26_252 : List Threshold := [⟨49,17,93,32⟩,⟨49,24,95,2⟩,⟨49,35,97,4⟩,⟨50,3,87,128⟩,⟨50,5,88,256⟩,⟨50,7,89,256⟩]

def thresholds26_258 : List Threshold := [⟨50,9,90,64⟩,⟨50,20,94,16⟩,⟨51,11,91,64⟩,⟨52,4,88,128⟩,⟨52,6,89,64⟩,⟨52,43,98,8⟩]

def thresholds26_264 : List Threshold := [⟨53,8,90,128⟩,⟨53,13,92,32⟩,⟨53,16,93,32⟩,⟨54,3,88,64⟩,⟨54,5,89,8⟩,⟨54,10,91,64⟩]

def thresholds26_270 : List Threshold := [⟨54,28,96,8⟩,⟨55,7,90,32⟩,⟨55,19,94,32⟩,⟨55,23,95,32⟩,⟨56,12,92,16⟩,⟨56,34,97,16⟩]

def thresholds26_276 : List Threshold := [⟨57,4,89,256⟩,⟨57,9,91,128⟩,⟨57,15,93,64⟩,⟨58,6,90,128⟩,⟨59,3,89,256⟩,⟨59,8,91,32⟩]

def thresholds26_282 : List Threshold := [⟨59,11,92,32⟩,⟨59,18,94,32⟩,⟨59,42,98,8⟩,⟨60,5,90,128⟩,⟨60,14,93,32⟩,⟨60,22,95,32⟩]

def thresholds26_288 : List Threshold := [⟨60,27,96,16⟩,⟨60,54,99,8⟩,⟨62,4,90,64⟩,⟨62,7,91,128⟩,⟨62,10,92,64⟩,⟨62,33,97,8⟩]

def thresholds26_294 : List Threshold := [⟨63,13,93,32⟩,⟨63,17,94,64⟩,⟨64,3,90,64⟩,⟨64,6,91,64⟩,⟨64,21,95,16⟩,⟨65,9,92,128⟩]

def thresholds26_300 : List Threshold := [⟨65,26,96,16⟩,⟨65,41,98,4⟩,⟨66,5,91,32⟩,⟨66,12,93,32⟩,⟨66,16,94,32⟩,⟨67,8,92,64⟩]

def thresholds26_306 : List Threshold := [⟨67,53,99,4⟩,⟨68,4,91,32⟩,⟨68,20,95,32⟩,⟨68,32,97,16⟩,⟨69,7,92,32⟩,⟨69,11,93,64⟩]

def thresholds26_312 : List Threshold := [⟨69,15,94,16⟩,⟨70,3,91,32⟩,⟨70,25,96,32⟩,⟨71,6,92,8⟩,⟨71,10,93,16⟩,⟨72,14,94,32⟩]

def thresholds26_318 : List Threshold := [⟨72,19,95,32⟩,⟨72,40,98,16⟩,⟨73,5,92,1⟩,⟨73,31,97,8⟩,⟨74,9,93,64⟩,⟨74,24,96,16⟩]

def thresholds26_324 : List Threshold := [⟨74,52,99,4⟩,⟨75,13,94,64⟩,⟨75,18,95,32⟩,⟨76,4,92,128⟩,⟨76,8,93,64⟩,⟨77,3,92,8⟩]

def thresholds26_330 : List Threshold := [⟨77,12,94,8⟩,⟨78,7,93,32⟩,⟨78,17,95,32⟩,⟨78,23,96,32⟩,⟨78,30,97,16⟩,⟨78,39,98,16⟩]

def thresholds26_336 : List Threshold := [⟨80,6,93,32⟩,⟨80,11,94,32⟩,⟨81,16,95,32⟩,⟨81,22,96,4⟩,⟨81,51,99,8⟩,⟨82,5,93,32⟩]

def thresholds26_342 : List Threshold := [⟨82,10,94,16⟩,⟨82,29,97,2⟩,⟨83,38,98,8⟩,⟨84,4,93,32⟩,⟨84,9,94,2⟩,⟨84,15,95,32⟩]

def thresholds26_348 : List Threshold := [⟨85,21,96,32⟩,⟨86,3,93,32⟩,⟨86,14,95,8⟩,⟨87,8,94,64⟩,⟨87,28,97,16⟩,⟨87,50,99,4⟩]

def thresholds26_354 : List Threshold := [⟨88,20,96,16⟩,⟨88,37,98,2⟩,⟨89,7,94,64⟩,⟨89,13,95,32⟩,⟨91,6,94,64⟩,⟨91,12,95,16⟩]

def thresholds26_360 : List Threshold := [⟨91,19,96,32⟩,⟨91,27,97,32⟩,⟨93,5,94,64⟩,⟨93,11,95,4⟩,⟨93,36,98,4⟩,⟨93,49,99,4⟩]

def thresholds26_366 : List Threshold := [⟨94,18,96,32⟩,⟨94,26,97,8⟩,⟨95,4,94,64⟩,⟨96,3,94,4⟩,⟨96,10,95,64⟩,⟨96,17,96,4⟩]

def thresholds26_372 : List Threshold := [⟨98,9,95,32⟩,⟨98,25,97,32⟩,⟨98,35,98,8⟩,⟨99,16,96,16⟩,⟨99,48,99,8⟩,⟨100,8,95,32⟩]

def thresholds26_378 : List Threshold := [⟨101,15,96,4⟩,⟨101,24,97,16⟩,⟨102,7,95,32⟩,⟨102,34,98,8⟩,⟨104,6,95,32⟩,⟨104,14,96,32⟩]

def thresholds26_384 : List Threshold := [⟨104,23,97,16⟩,⟨104,47,99,2⟩,⟨106,5,95,64⟩,⟨106,13,96,16⟩,⟨106,33,98,8⟩,⟨107,4,95,1⟩]

def thresholds26_390 : List Threshold := [⟨107,22,97,32⟩,⟨108,12,96,8⟩,⟨109,3,95,16⟩,⟨109,21,97,2⟩,⟨110,11,96,4⟩,⟨110,32,98,16⟩]

def thresholds26_396 : List Threshold := [⟨110,46,99,8⟩,⟨112,10,96,2⟩,⟨112,20,97,16⟩,⟨113,31,98,4⟩,⟨114,9,96,1⟩,⟨114,45,99,1⟩]

def thresholds26_402 : List Threshold := [⟨115,19,97,32⟩,⟨116,8,96,2⟩,⟨117,18,97,16⟩,⟨117,30,98,16⟩,⟨118,7,96,8⟩,⟨119,17,97,1⟩]

def thresholds26_408 : List Threshold := [⟨119,44,99,4⟩,⟨120,6,96,16⟩,⟨120,29,98,16⟩,⟨122,5,96,16⟩,⟨122,16,97,16⟩,⟨123,28,98,16⟩]

def thresholds26_414 : List Threshold := [⟨124,4,96,32⟩,⟨124,15,97,16⟩,⟨124,43,99,8⟩,⟨126,3,96,32⟩,⟨126,14,97,8⟩,⟨126,27,98,16⟩]

def thresholds26_420 : List Threshold := [⟨128,13,97,8⟩,⟨128,42,99,8⟩]

def band26 : List Threshold :=
  thresholds26_0 ++
  thresholds26_6 ++
  thresholds26_12 ++
  thresholds26_18 ++
  thresholds26_24 ++
  thresholds26_30 ++
  thresholds26_36 ++
  thresholds26_42 ++
  thresholds26_48 ++
  thresholds26_54 ++
  thresholds26_60 ++
  thresholds26_66 ++
  thresholds26_72 ++
  thresholds26_78 ++
  thresholds26_84 ++
  thresholds26_90 ++
  thresholds26_96 ++
  thresholds26_102 ++
  thresholds26_108 ++
  thresholds26_114 ++
  thresholds26_120 ++
  thresholds26_126 ++
  thresholds26_132 ++
  thresholds26_138 ++
  thresholds26_144 ++
  thresholds26_150 ++
  thresholds26_156 ++
  thresholds26_162 ++
  thresholds26_168 ++
  thresholds26_174 ++
  thresholds26_180 ++
  thresholds26_186 ++
  thresholds26_192 ++
  thresholds26_198 ++
  thresholds26_204 ++
  thresholds26_210 ++
  thresholds26_216 ++
  thresholds26_222 ++
  thresholds26_228 ++
  thresholds26_234 ++
  thresholds26_240 ++
  thresholds26_246 ++
  thresholds26_252 ++
  thresholds26_258 ++
  thresholds26_264 ++
  thresholds26_270 ++
  thresholds26_276 ++
  thresholds26_282 ++
  thresholds26_288 ++
  thresholds26_294 ++
  thresholds26_300 ++
  thresholds26_306 ++
  thresholds26_312 ++
  thresholds26_318 ++
  thresholds26_324 ++
  thresholds26_330 ++
  thresholds26_336 ++
  thresholds26_342 ++
  thresholds26_348 ++
  thresholds26_354 ++
  thresholds26_360 ++
  thresholds26_366 ++
  thresholds26_372 ++
  thresholds26_378 ++
  thresholds26_384 ++
  thresholds26_390 ++
  thresholds26_396 ++
  thresholds26_402 ++
  thresholds26_408 ++
  thresholds26_414 ++
  thresholds26_420

end Height2307Orders
end Pack_Z6970H2307OrderData26

section Pack_Z6970H2307OrderData27

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

namespace Height2307Orders

def thresholds27_0 : List Threshold := [⟨1,3,67,512⟩,⟨1,4,75,512⟩,⟨1,5,81,8⟩,⟨1,6,85,64⟩,⟨1,7,88,256⟩,⟨1,8,90,512⟩]

def thresholds27_6 : List Threshold := [⟨1,9,92,512⟩,⟨1,10,94,512⟩,⟨1,11,96,256⟩,⟨1,12,97,512⟩,⟨1,13,98,512⟩,⟨1,14,99,512⟩]

def thresholds27_12 : List Threshold := [⟨1,15,100,512⟩,⟨1,16,101,512⟩,⟨1,17,102,32⟩,⟨1,19,103,256⟩,⟨1,21,104,256⟩,⟨1,23,105,64⟩]

def thresholds27_18 : List Threshold := [⟨1,26,106,128⟩,⟨1,29,107,16⟩,⟨1,34,108,128⟩,⟨1,39,109,2⟩,⟨1,47,110,4⟩,⟨2,3,69,512⟩]

def thresholds27_24 : List Threshold := [⟨2,4,76,512⟩,⟨2,8,91,256⟩,⟨2,9,93,256⟩,⟨3,3,71,64⟩,⟨3,4,77,512⟩,⟨3,5,82,512⟩]

def thresholds27_30 : List Threshold := [⟨3,6,86,256⟩,⟨3,7,89,128⟩,⟨3,10,95,256⟩,⟨3,33,108,4⟩,⟨4,3,72,512⟩,⟨4,4,78,512⟩]

def thresholds27_36 : List Threshold := [⟨4,5,83,256⟩,⟨4,12,98,32⟩,⟨4,13,99,64⟩,⟨4,14,100,32⟩,⟨5,3,74,128⟩,⟨5,4,79,512⟩]

def thresholds27_42 : List Threshold := [⟨5,5,84,8⟩,⟨5,6,87,512⟩,⟨5,7,90,16⟩,⟨5,8,92,256⟩,⟨5,9,94,64⟩,⟨5,11,97,32⟩]

def thresholds27_48 : List Threshold := [⟨5,15,101,8⟩,⟨5,18,103,8⟩,⟨5,20,104,32⟩,⟨5,25,106,16⟩,⟨6,3,75,512⟩,⟨6,4,80,512⟩]

def thresholds27_54 : List Threshold := [⟨7,3,76,512⟩,⟨7,4,81,512⟩,⟨7,5,85,512⟩,⟨7,6,88,512⟩,⟨7,10,96,128⟩,⟨7,22,105,32⟩]

def thresholds27_60 : List Threshold := [⟨8,3,78,256⟩,⟨8,4,82,512⟩,⟨8,5,86,64⟩,⟨8,7,91,256⟩,⟨8,8,93,256⟩,⟨8,16,102,32⟩]

def thresholds27_66 : List Threshold := [⟨8,28,107,8⟩,⟨9,3,79,512⟩,⟨9,4,83,512⟩,⟨9,6,89,512⟩,⟨9,9,95,256⟩,⟨9,38,109,4⟩]

def thresholds27_72 : List Threshold := [⟨9,46,110,4⟩,⟨10,3,80,512⟩,⟨10,4,84,512⟩,⟨10,5,87,512⟩,⟨10,7,92,64⟩,⟨10,11,98,16⟩]

def thresholds27_78 : List Threshold := [⟨10,12,99,32⟩,⟨10,13,100,2⟩,⟨11,3,81,512⟩,⟨11,4,85,256⟩,⟨11,5,88,32⟩,⟨11,6,90,512⟩]

def thresholds27_84 : List Threshold := [⟨11,8,94,256⟩,⟨11,10,97,32⟩,⟨11,32,108,8⟩,⟨12,3,82,512⟩,⟨12,4,86,32⟩,⟨12,9,96,8⟩]

def thresholds27_90 : List Threshold := [⟨12,14,101,64⟩,⟨12,17,103,16⟩,⟨12,19,104,32⟩,⟨12,24,106,16⟩,⟨13,3,83,512⟩,⟨13,5,89,256⟩]

def thresholds27_96 : List Threshold := [⟨13,6,91,512⟩,⟨13,7,93,256⟩,⟨13,21,105,1⟩,⟨14,3,84,512⟩,⟨14,4,87,512⟩,⟨14,8,95,128⟩]

def thresholds27_102 : List Threshold := [⟨14,15,102,16⟩,⟨15,3,85,512⟩,⟨15,4,88,512⟩,⟨15,5,90,512⟩,⟨15,6,92,512⟩,⟨15,7,94,32⟩]

def thresholds27_108 : List Threshold := [⟨15,27,107,8⟩,⟨16,3,86,512⟩,⟨16,4,89,32⟩,⟨16,5,91,32⟩,⟨16,9,97,32⟩,⟨16,10,98,128⟩]

def thresholds27_114 : List Threshold := [⟨16,11,99,128⟩,⟨16,12,100,32⟩,⟨17,3,87,512⟩,⟨17,6,93,256⟩,⟨17,8,96,64⟩,⟨17,37,109,8⟩]

def thresholds27_120 : List Threshold := [⟨17,45,110,8⟩,⟨18,3,88,512⟩,⟨18,4,90,512⟩,⟨18,5,92,128⟩,⟨18,7,95,128⟩,⟨18,13,101,128⟩]

def thresholds27_126 : List Threshold := [⟨18,16,103,16⟩,⟨18,18,104,32⟩,⟨18,31,108,8⟩,⟨19,3,89,128⟩,⟨19,4,91,16⟩,⟨19,6,94,128⟩]

def thresholds27_132 : List Threshold := [⟨19,23,106,32⟩,⟨20,5,93,128⟩,⟨20,8,97,8⟩,⟨20,9,98,32⟩,⟨20,10,99,16⟩,⟨20,14,102,32⟩]

def thresholds27_138 : List Threshold := [⟨20,20,105,32⟩,⟨21,3,90,512⟩,⟨21,4,92,128⟩,⟨21,7,96,128⟩,⟨21,11,100,32⟩,⟨22,3,91,256⟩]

def thresholds27_144 : List Threshold := [⟨22,5,94,128⟩,⟨22,6,95,512⟩,⟨22,12,101,1⟩,⟨22,26,107,16⟩,⟨23,4,93,256⟩,⟨24,3,92,512⟩]

def thresholds27_150 : List Threshold := [⟨24,5,95,16⟩,⟨24,6,96,128⟩,⟨24,7,97,128⟩,⟨24,8,98,128⟩,⟨24,9,99,16⟩,⟨24,15,103,64⟩]

def thresholds27_156 : List Threshold := [⟨24,17,104,64⟩,⟨24,36,109,8⟩,⟨24,44,110,8⟩,⟨25,3,93,64⟩,⟨25,4,94,256⟩,⟨25,10,100,32⟩]

def thresholds27_162 : List Threshold := [⟨25,13,102,64⟩,⟨25,22,106,16⟩,⟨25,30,108,16⟩,⟨26,19,105,32⟩,⟨27,3,94,128⟩,⟨27,4,95,256⟩]

def thresholds27_168 : List Threshold := [⟨27,5,96,256⟩,⟨27,6,97,256⟩,⟨27,7,98,64⟩,⟨27,11,101,128⟩,⟨28,8,99,128⟩,⟨28,14,103,16⟩]

def thresholds27_174 : List Threshold := [⟨28,25,107,16⟩,⟨29,3,95,64⟩,⟨29,4,96,64⟩,⟨29,5,97,16⟩,⟨29,9,100,128⟩,⟨29,12,102,32⟩]

def thresholds27_180 : List Threshold := [⟨29,16,104,64⟩,⟨30,6,98,128⟩,⟨30,10,101,32⟩,⟨30,21,106,4⟩,⟨30,35,109,4⟩,⟨31,3,96,16⟩]

def thresholds27_186 : List Threshold := [⟨31,7,99,256⟩,⟨31,18,105,32⟩,⟨31,29,108,8⟩,⟨31,43,110,8⟩,⟨32,4,97,256⟩,⟨32,5,98,32⟩]

def thresholds27_192 : List Threshold := [⟨32,8,100,128⟩,⟨32,13,103,8⟩,⟨33,6,99,64⟩,⟨33,9,101,16⟩,⟨33,11,102,128⟩,⟨33,15,104,32⟩]

def thresholds27_198 : List Threshold := [⟨34,3,97,256⟩,⟨34,7,100,16⟩,⟨34,24,107,32⟩,⟨35,4,98,256⟩,⟨35,5,99,8⟩,⟨35,17,105,8⟩]

def thresholds27_204 : List Threshold := [⟨35,20,106,2⟩,⟨36,8,101,64⟩,⟨36,10,102,64⟩,⟨36,12,103,64⟩,⟨37,3,98,256⟩,⟨37,6,100,128⟩]

def thresholds27_210 : List Threshold := [⟨37,14,104,32⟩,⟨37,28,108,16⟩,⟨37,34,109,16⟩,⟨37,42,110,1⟩,⟨37,54,111,4⟩,⟨38,4,99,256⟩]

def thresholds27_216 : List Threshold := [⟨39,5,100,64⟩,⟨39,7,101,128⟩,⟨39,9,102,128⟩,⟨39,11,103,64⟩,⟨39,16,105,4⟩,⟨39,23,107,16⟩]

def thresholds27_222 : List Threshold := [⟨40,3,99,256⟩,⟨40,13,104,16⟩,⟨40,19,106,16⟩,⟨41,4,100,64⟩,⟨41,6,101,128⟩,⟨41,8,102,64⟩]

def thresholds27_228 : List Threshold := [⟨42,10,103,64⟩,⟨42,27,108,8⟩,⟨42,33,109,1⟩,⟨43,3,100,128⟩,⟨43,5,101,64⟩,⟨43,7,102,16⟩]

def thresholds27_234 : List Threshold := [⟨43,12,104,16⟩,⟨43,15,105,32⟩,⟨44,9,103,16⟩,⟨44,18,106,16⟩,⟨44,22,107,32⟩,⟨44,41,110,8⟩]

def thresholds27_240 : List Threshold := [⟨44,53,111,8⟩,⟨45,4,101,64⟩,⟨46,6,102,128⟩,⟨46,11,104,32⟩,⟨46,14,105,16⟩,⟨47,3,101,128⟩]

def thresholds27_246 : List Threshold := [⟨47,8,103,128⟩,⟨47,26,108,8⟩,⟨48,5,102,128⟩,⟨48,17,106,32⟩,⟨48,21,107,16⟩,⟨48,32,109,8⟩]

def thresholds27_252 : List Threshold := [⟨49,4,102,4⟩,⟨49,7,103,64⟩,⟨49,10,104,64⟩,⟨49,13,105,32⟩,⟨50,40,110,8⟩,⟨50,52,111,4⟩]

def thresholds27_258 : List Threshold := [⟨51,3,102,32⟩,⟨51,6,103,64⟩,⟨51,9,104,64⟩,⟨51,16,106,32⟩,⟨52,12,105,64⟩,⟨52,20,107,32⟩]

def thresholds27_264 : List Threshold := [⟨52,25,108,16⟩,⟨53,5,103,64⟩,⟨53,8,104,32⟩,⟨53,31,109,4⟩,⟨54,11,105,32⟩,⟨54,15,106,32⟩]

def thresholds27_270 : List Threshold := [⟨55,4,103,128⟩,⟨55,7,104,32⟩,⟨55,19,107,16⟩,⟨56,3,103,8⟩,⟨56,10,105,4⟩,⟨56,24,108,16⟩]

def thresholds27_276 : List Threshold := [⟨56,39,110,8⟩,⟨56,51,111,2⟩,⟨57,6,104,32⟩,⟨57,14,106,64⟩,⟨58,18,107,8⟩,⟨58,30,109,8⟩]

def thresholds27_282 : List Threshold := [⟨59,5,104,64⟩,⟨59,9,105,64⟩,⟨59,13,106,16⟩,⟨60,23,108,16⟩,⟨61,4,104,64⟩,⟨61,8,105,64⟩]

def thresholds27_288 : List Threshold := [⟨61,12,106,4⟩,⟨61,17,107,16⟩,⟨61,38,110,8⟩,⟨62,3,104,8⟩,⟨62,29,109,2⟩,⟨62,50,111,1⟩]

def thresholds27_294 : List Threshold := [⟨63,7,105,64⟩,⟨63,22,108,8⟩,⟨64,6,105,4⟩,⟨64,11,106,64⟩,⟨64,16,107,32⟩,⟨66,5,105,16⟩]

def thresholds27_300 : List Threshold := [⟨66,10,106,32⟩,⟨66,15,107,8⟩,⟨66,21,108,4⟩,⟨66,28,109,1⟩,⟨66,37,110,8⟩,⟨68,4,105,32⟩]

def thresholds27_306 : List Threshold := [⟨68,9,106,32⟩,⟨68,49,111,4⟩,⟨69,14,107,32⟩,⟨69,20,108,8⟩,⟨70,3,105,64⟩,⟨70,8,106,64⟩]

def thresholds27_312 : List Threshold := [⟨70,27,109,8⟩,⟨71,13,107,32⟩,⟨71,36,110,8⟩,⟨72,7,106,64⟩,⟨72,19,108,16⟩,⟨73,6,106,8⟩]

def thresholds27_318 : List Threshold := [⟨73,12,107,16⟩,⟨74,26,109,16⟩,⟨74,48,111,8⟩,⟨75,5,106,32⟩,⟨75,11,107,16⟩,⟨75,18,108,32⟩]

def thresholds27_324 : List Threshold := [⟨75,35,110,4⟩,⟨77,4,106,64⟩,⟨77,10,107,16⟩,⟨77,17,108,16⟩,⟨77,25,109,16⟩,⟨78,3,106,8⟩]

def thresholds27_330 : List Threshold := [⟨79,9,107,16⟩,⟨79,16,108,8⟩,⟨79,34,110,4⟩,⟨79,47,111,4⟩,⟨80,24,109,16⟩,⟨81,8,107,32⟩]

def thresholds27_336 : List Threshold := [⟨82,15,108,32⟩,⟨83,7,107,32⟩,⟨83,23,109,16⟩,⟨83,33,110,8⟩,⟨84,6,107,8⟩,⟨84,14,108,32⟩]

def thresholds27_342 : List Threshold := [⟨84,46,111,4⟩,⟨85,22,109,4⟩,⟨86,5,107,32⟩,⟨86,13,108,32⟩,⟨87,32,110,16⟩,⟨88,4,107,64⟩]

def thresholds27_348 : List Threshold := [⟨88,12,108,32⟩,⟨88,21,109,16⟩,⟨89,3,107,16⟩,⟨89,45,111,8⟩,⟨90,11,108,32⟩,⟨90,20,109,8⟩]

def thresholds27_354 : List Threshold := [⟨90,31,110,8⟩,⟨91,10,108,4⟩,⟨93,9,108,16⟩,⟨93,19,109,32⟩,⟨93,30,110,8⟩,⟨93,44,111,4⟩]

def thresholds27_360 : List Threshold := [⟨95,8,108,32⟩,⟨95,18,109,16⟩,⟨96,29,110,8⟩,⟨97,7,108,32⟩,⟨97,17,109,16⟩,⟨97,43,111,2⟩]

def thresholds27_366 : List Threshold := [⟨98,6,108,16⟩,⟨99,16,109,16⟩,⟨99,28,110,16⟩,⟨100,5,108,32⟩,⟨101,4,108,8⟩,⟨101,15,109,16⟩]

def thresholds27_372 : List Threshold := [⟨101,27,110,1⟩,⟨101,42,111,4⟩,⟨103,3,108,32⟩,⟨103,14,109,16⟩,⟨104,26,110,8⟩,⟨105,13,109,32⟩]

def thresholds27_378 : List Threshold := [⟨105,41,111,4⟩,⟨106,12,109,2⟩,⟨106,25,110,1⟩,⟨108,11,109,8⟩,⟨108,40,111,1⟩,⟨109,24,110,16⟩]

def thresholds27_384 : List Threshold := [⟨110,10,109,16⟩,⟨111,23,110,8⟩,⟨112,9,109,32⟩,⟨112,39,111,8⟩,⟨113,8,109,8⟩,⟨113,22,110,4⟩]

def thresholds27_390 : List Threshold := [⟨115,7,109,16⟩,⟨115,21,110,2⟩,⟨115,38,111,8⟩,⟨116,6,109,4⟩,⟨117,20,110,2⟩,⟨118,5,109,16⟩]

def thresholds27_396 : List Threshold := [⟨118,37,111,8⟩,⟨119,4,109,2⟩,⟨119,19,110,2⟩,⟨121,3,109,16⟩,⟨121,18,110,4⟩,⟨121,36,111,8⟩]

def thresholds27_402 : List Threshold := [⟨123,17,110,4⟩,⟨124,35,111,8⟩,⟨125,16,110,8⟩,⟨126,34,111,4⟩]

def band27 : List Threshold :=
  thresholds27_0 ++
  thresholds27_6 ++
  thresholds27_12 ++
  thresholds27_18 ++
  thresholds27_24 ++
  thresholds27_30 ++
  thresholds27_36 ++
  thresholds27_42 ++
  thresholds27_48 ++
  thresholds27_54 ++
  thresholds27_60 ++
  thresholds27_66 ++
  thresholds27_72 ++
  thresholds27_78 ++
  thresholds27_84 ++
  thresholds27_90 ++
  thresholds27_96 ++
  thresholds27_102 ++
  thresholds27_108 ++
  thresholds27_114 ++
  thresholds27_120 ++
  thresholds27_126 ++
  thresholds27_132 ++
  thresholds27_138 ++
  thresholds27_144 ++
  thresholds27_150 ++
  thresholds27_156 ++
  thresholds27_162 ++
  thresholds27_168 ++
  thresholds27_174 ++
  thresholds27_180 ++
  thresholds27_186 ++
  thresholds27_192 ++
  thresholds27_198 ++
  thresholds27_204 ++
  thresholds27_210 ++
  thresholds27_216 ++
  thresholds27_222 ++
  thresholds27_228 ++
  thresholds27_234 ++
  thresholds27_240 ++
  thresholds27_246 ++
  thresholds27_252 ++
  thresholds27_258 ++
  thresholds27_264 ++
  thresholds27_270 ++
  thresholds27_276 ++
  thresholds27_282 ++
  thresholds27_288 ++
  thresholds27_294 ++
  thresholds27_300 ++
  thresholds27_306 ++
  thresholds27_312 ++
  thresholds27_318 ++
  thresholds27_324 ++
  thresholds27_330 ++
  thresholds27_336 ++
  thresholds27_342 ++
  thresholds27_348 ++
  thresholds27_354 ++
  thresholds27_360 ++
  thresholds27_366 ++
  thresholds27_372 ++
  thresholds27_378 ++
  thresholds27_384 ++
  thresholds27_390 ++
  thresholds27_396 ++
  thresholds27_402

end Height2307Orders
end Pack_Z6970H2307OrderData27

section Pack_Z6970H2307OrderData28

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

namespace Height2307Orders

def thresholds28_0 : List Threshold := [⟨1,3,105,256⟩,⟨1,4,111,32⟩,⟨1,5,115,64⟩,⟨1,6,118,64⟩,⟨1,7,120,256⟩,⟨1,8,122,256⟩]

def thresholds28_6 : List Threshold := [⟨1,9,124,128⟩,⟨1,10,125,256⟩,⟨1,11,126,512⟩,⟨1,12,128,4⟩,⟨1,14,129,256⟩,⟨1,15,130,128⟩]

def thresholds28_12 : List Threshold := [⟨1,16,131,16⟩,⟨1,18,132,32⟩,⟨1,20,133,16⟩,⟨1,23,134,32⟩,⟨1,26,135,8⟩,⟨1,31,136,32⟩]

def thresholds28_18 : List Threshold := [⟨1,37,137,32⟩,⟨1,45,138,8⟩,⟨2,3,107,128⟩,⟨2,4,112,128⟩,⟨2,5,116,32⟩,⟨2,7,121,64⟩]

def thresholds28_24 : List Threshold := [⟨2,8,123,32⟩,⟨2,10,126,16⟩,⟨2,11,127,64⟩,⟨2,13,129,16⟩,⟨2,30,136,1⟩,⟨2,36,137,4⟩]

def thresholds28_30 : List Threshold := [⟨3,3,109,64⟩,⟨3,4,113,256⟩,⟨3,5,117,4⟩,⟨3,6,119,256⟩,⟨3,9,125,16⟩,⟨3,14,130,8⟩]

def thresholds28_36 : List Threshold := [⟨4,3,111,2⟩,⟨4,4,114,256⟩,⟨4,6,120,64⟩,⟨4,7,122,64⟩,⟨4,22,134,8⟩,⟨4,44,138,2⟩]

def thresholds28_42 : List Threshold := [⟨5,3,112,128⟩,⟨5,4,115,256⟩,⟨5,5,118,256⟩,⟨5,8,124,128⟩,⟨5,17,132,16⟩,⟨6,3,114,2⟩]

def thresholds28_48 : List Threshold := [⟨6,4,117,8⟩,⟨6,5,119,128⟩,⟨6,6,121,128⟩,⟨6,7,123,64⟩,⟨6,9,126,16⟩,⟨6,10,127,32⟩]

def thresholds28_54 : List Threshold := [⟨6,11,128,32⟩,⟨6,12,129,8⟩,⟨6,15,131,32⟩,⟨6,19,133,16⟩,⟨6,25,135,8⟩,⟨7,3,115,64⟩]

def thresholds28_60 : List Threshold := [⟨7,4,118,8⟩,⟨7,5,120,64⟩,⟨7,6,122,32⟩,⟨7,8,125,32⟩,⟨7,35,137,2⟩,⟨8,3,116,128⟩]

def thresholds28_66 : List Threshold := [⟨8,5,121,4⟩,⟨8,7,124,64⟩,⟨8,13,130,32⟩,⟨8,29,136,8⟩,⟨9,3,117,256⟩,⟨9,4,119,256⟩]

def thresholds28_72 : List Threshold := [⟨9,6,123,64⟩,⟨9,9,127,4⟩,⟨9,16,132,8⟩,⟨9,21,134,16⟩,⟨10,3,118,256⟩,⟨10,4,120,256⟩]

def thresholds28_78 : List Threshold := [⟨10,5,122,128⟩,⟨10,7,125,32⟩,⟨10,8,126,64⟩,⟨10,10,128,64⟩,⟨10,11,129,16⟩,⟨10,14,131,16⟩]

def thresholds28_84 : List Threshold := [⟨10,18,133,8⟩,⟨10,43,138,4⟩,⟨11,3,119,256⟩,⟨11,4,121,128⟩,⟨11,5,123,16⟩,⟨11,6,124,128⟩]

def thresholds28_90 : List Threshold := [⟨11,12,130,4⟩,⟨11,24,135,8⟩,⟨12,3,120,256⟩,⟨12,4,122,64⟩,⟨12,7,126,8⟩,⟨12,8,127,8⟩]

def thresholds28_96 : List Threshold := [⟨12,34,137,1⟩,⟨13,3,121,128⟩,⟨13,4,123,8⟩,⟨13,5,124,64⟩,⟨13,6,125,128⟩,⟨13,9,128,64⟩]

def thresholds28_102 : List Threshold := [⟨13,10,129,8⟩,⟨13,15,132,8⟩,⟨13,20,134,4⟩,⟨13,28,136,8⟩,⟨14,3,122,128⟩,⟨14,13,131,32⟩]

def thresholds28_108 : List Threshold := [⟨14,17,133,8⟩,⟨15,3,123,32⟩,⟨15,4,124,64⟩,⟨15,5,125,128⟩,⟨15,6,126,128⟩,⟨15,7,127,64⟩]

def thresholds28_114 : List Threshold := [⟨15,8,128,16⟩,⟨15,11,130,32⟩,⟨15,23,135,8⟩,⟨15,42,138,4⟩,⟨16,9,129,32⟩,⟨17,3,124,128⟩]

def thresholds28_120 : List Threshold := [⟨17,4,125,128⟩,⟨17,5,126,128⟩,⟨17,6,127,64⟩,⟨17,7,128,8⟩,⟨17,10,130,8⟩,⟨17,12,131,32⟩]

def thresholds28_126 : List Threshold := [⟨17,14,132,32⟩,⟨17,19,134,8⟩,⟨17,27,136,4⟩,⟨17,33,137,2⟩,⟨18,3,125,32⟩,⟨18,4,126,16⟩]

def thresholds28_132 : List Threshold := [⟨18,8,129,16⟩,⟨18,16,133,16⟩,⟨19,5,127,64⟩,⟨19,6,128,16⟩,⟨19,11,131,8⟩,⟨19,22,135,4⟩]

def thresholds28_138 : List Threshold := [⟨20,3,126,64⟩,⟨20,4,127,16⟩,⟨20,7,129,16⟩,⟨20,9,130,64⟩,⟨20,13,132,32⟩,⟨20,41,138,4⟩]

def thresholds28_144 : List Threshold := [⟨21,5,128,32⟩,⟨21,15,133,16⟩,⟨21,18,134,16⟩,⟨21,26,136,2⟩,⟨21,54,139,4⟩,⟨22,3,127,64⟩]

def thresholds28_150 : List Threshold := [⟨22,6,129,32⟩,⟨22,8,130,64⟩,⟨22,10,131,32⟩,⟨22,12,132,8⟩,⟨22,32,137,8⟩,⟨23,4,128,64⟩]

def thresholds28_156 : List Threshold := [⟨23,21,135,8⟩,⟨24,3,128,32⟩,⟨24,5,129,64⟩,⟨24,7,130,64⟩,⟨24,9,131,32⟩,⟨24,11,132,4⟩]

def thresholds28_162 : List Threshold := [⟨24,14,133,32⟩,⟨24,17,134,16⟩,⟨24,40,138,1⟩,⟨25,4,129,16⟩,⟨25,6,130,16⟩,⟨25,25,136,4⟩]

def thresholds28_168 : List Threshold := [⟨26,8,131,64⟩,⟨26,10,132,4⟩,⟨26,13,133,16⟩,⟨26,20,135,4⟩,⟨26,31,137,4⟩,⟨26,53,139,4⟩]

def thresholds28_174 : List Threshold := [⟨27,3,129,64⟩,⟨27,5,130,64⟩,⟨27,7,131,16⟩,⟨27,16,134,16⟩,⟨28,4,130,32⟩,⟨28,9,132,8⟩]

def thresholds28_180 : List Threshold := [⟨28,12,133,8⟩,⟨29,3,130,4⟩,⟨29,6,131,32⟩,⟨29,15,134,8⟩,⟨29,19,135,4⟩,⟨29,24,136,8⟩]

def thresholds28_186 : List Threshold := [⟨29,39,138,4⟩,⟨30,5,131,16⟩,⟨30,8,132,32⟩,⟨30,11,133,16⟩,⟨30,30,137,4⟩,⟨30,52,139,1⟩]

def thresholds28_192 : List Threshold := [⟨31,7,132,4⟩,⟨31,14,134,4⟩,⟨32,4,131,64⟩,⟨32,10,133,16⟩,⟨32,18,135,16⟩,⟨32,23,136,8⟩]

def thresholds28_198 : List Threshold := [⟨33,3,131,32⟩,⟨33,6,132,32⟩,⟨33,13,134,8⟩,⟨33,38,138,2⟩,⟨34,5,132,16⟩,⟨34,9,133,32⟩]

def thresholds28_204 : List Threshold := [⟨34,17,135,8⟩,⟨34,29,137,8⟩,⟨35,8,133,16⟩,⟨35,12,134,8⟩,⟨35,22,136,8⟩,⟨35,51,139,2⟩]

def thresholds28_210 : List Threshold := [⟨36,4,132,64⟩,⟨36,7,133,2⟩,⟨36,16,135,4⟩,⟨37,3,132,32⟩,⟨37,11,134,16⟩,⟨37,28,137,4⟩]

def thresholds28_216 : List Threshold := [⟨37,37,138,2⟩,⟨38,6,133,32⟩,⟨38,10,134,4⟩,⟨38,15,135,4⟩,⟨38,21,136,16⟩,⟨39,5,133,16⟩]

def thresholds28_222 : List Threshold := [⟨39,50,139,1⟩,⟨40,4,133,8⟩,⟨40,9,134,16⟩,⟨40,14,135,8⟩,⟨40,20,136,8⟩,⟨40,27,137,4⟩]

def thresholds28_228 : List Threshold := [⟨41,8,134,8⟩,⟨41,36,138,4⟩,⟨42,3,133,32⟩,⟨42,13,135,16⟩,⟨42,19,136,8⟩,⟨43,7,134,32⟩]

def thresholds28_234 : List Threshold := [⟨43,12,135,4⟩,⟨43,26,137,8⟩,⟨44,6,134,16⟩,⟨44,18,136,8⟩,⟨44,35,138,2⟩,⟨44,49,139,4⟩]

def thresholds28_240 : List Threshold := [⟨45,5,134,16⟩,⟨45,11,135,16⟩,⟨45,25,137,2⟩,⟨46,4,134,8⟩,⟨46,10,135,8⟩,⟨46,17,136,8⟩]

def thresholds28_246 : List Threshold := [⟨47,3,134,4⟩,⟨48,9,135,16⟩,⟨48,16,136,16⟩,⟨48,24,137,8⟩,⟨48,34,138,4⟩,⟨48,48,139,4⟩]

def thresholds28_252 : List Threshold := [⟨49,8,135,16⟩,⟨49,15,136,4⟩,⟨50,7,135,8⟩,⟨50,23,137,8⟩,⟨51,6,135,4⟩,⟨51,14,136,16⟩]

def thresholds28_258 : List Threshold := [⟨51,33,138,8⟩,⟨52,5,135,2⟩,⟨52,13,136,4⟩,⟨52,22,137,8⟩,⟨52,47,139,4⟩,⟨53,32,138,1⟩]

def thresholds28_264 : List Threshold := [⟨54,4,135,16⟩,⟨54,12,136,16⟩,⟨54,21,137,8⟩,⟨55,3,135,16⟩,⟨55,11,136,8⟩,⟨55,46,139,2⟩]

def thresholds28_270 : List Threshold := [⟨56,10,136,4⟩,⟨56,20,137,16⟩,⟨56,31,138,4⟩,⟨57,9,136,1⟩,⟨57,19,137,4⟩,⟨58,30,138,2⟩]

def thresholds28_276 : List Threshold := [⟨59,8,136,16⟩,⟨59,18,137,8⟩,⟨59,45,139,4⟩,⟨60,7,136,16⟩,⟨60,17,137,2⟩,⟨61,6,136,8⟩]

def thresholds28_282 : List Threshold := [⟨61,29,138,8⟩,⟨62,5,136,8⟩,⟨62,16,137,8⟩,⟨62,44,139,2⟩,⟨63,4,136,8⟩,⟨63,15,137,4⟩]

def thresholds28_288 : List Threshold := [⟨63,28,138,8⟩,⟨64,3,136,8⟩,⟨65,14,137,16⟩,⟨65,27,138,8⟩,⟨65,43,139,2⟩,⟨66,13,137,8⟩]

def thresholds28_294 : List Threshold := [⟨66,26,138,1⟩,⟨67,12,137,4⟩,⟨68,11,137,2⟩,⟨68,25,138,2⟩,⟨68,42,139,4⟩,⟨70,10,137,16⟩]

def thresholds28_300 : List Threshold := [⟨70,24,138,4⟩,⟨71,9,137,8⟩,⟨71,41,139,4⟩,⟨72,8,137,8⟩,⟨72,23,138,8⟩,⟨73,7,137,8⟩]

def thresholds28_306 : List Threshold := [⟨73,22,138,4⟩,⟨73,40,139,2⟩,⟨74,6,137,8⟩,⟨75,5,137,8⟩,⟨75,21,138,8⟩,⟨75,39,139,1⟩]

def thresholds28_312 : List Threshold := [⟨76,4,137,8⟩,⟨76,20,138,4⟩,⟨77,3,137,8⟩,⟨77,19,138,2⟩,⟨78,38,139,4⟩,⟨79,18,138,8⟩]

def thresholds28_318 : List Threshold := [⟨80,17,138,4⟩,⟨80,37,139,4⟩,⟨81,16,138,2⟩,⟨82,15,138,1⟩,⟨82,36,139,4⟩,⟨84,14,138,8⟩]

def thresholds28_324 : List Threshold := [⟨84,35,139,4⟩,⟨85,13,138,8⟩,⟨86,12,138,4⟩,⟨86,34,139,4⟩,⟨87,11,138,4⟩,⟨87,33,139,1⟩]

def thresholds28_330 : List Threshold := [⟨88,10,138,4⟩,⟨89,9,138,2⟩,⟨89,32,139,2⟩,⟨90,8,138,2⟩,⟨91,7,138,2⟩,⟨91,31,139,4⟩]

def thresholds28_336 : List Threshold := [⟨92,6,138,2⟩,⟨92,30,139,2⟩,⟨93,5,138,2⟩,⟨94,4,138,2⟩,⟨94,29,139,4⟩,⟨95,3,138,4⟩]

def thresholds28_342 : List Threshold := [⟨95,28,139,1⟩,⟨97,27,139,4⟩,⟨98,26,139,2⟩,⟨100,25,139,4⟩,⟨101,24,139,4⟩,⟨102,23,139,2⟩]

def thresholds28_348 : List Threshold := [⟨103,22,139,1⟩,⟨105,21,139,4⟩,⟨106,20,139,4⟩,⟨107,19,139,4⟩,⟨107,54,140,1⟩,⟨108,18,139,2⟩]

def thresholds28_354 : List Threshold := [⟨109,17,139,1⟩,⟨110,16,139,1⟩,⟨110,53,140,2⟩,⟨112,15,139,8⟩,⟨112,52,140,2⟩,⟨113,14,139,4⟩]

def thresholds28_360 : List Threshold := [⟨114,13,139,4⟩,⟨114,51,140,2⟩,⟨115,12,139,4⟩,⟨116,11,139,4⟩,⟨116,50,140,2⟩,⟨117,10,139,4⟩]

def thresholds28_366 : List Threshold := [⟨118,9,139,4⟩,⟨118,49,140,2⟩,⟨119,8,139,4⟩,⟨119,48,140,1⟩,⟨120,7,139,4⟩,⟨121,6,139,4⟩]

def thresholds28_372 : List Threshold := [⟨121,47,140,1⟩,⟨122,4,139,1⟩,⟨123,3,139,2⟩,⟨123,46,140,2⟩]

def band28 : List Threshold :=
  thresholds28_0 ++
  thresholds28_6 ++
  thresholds28_12 ++
  thresholds28_18 ++
  thresholds28_24 ++
  thresholds28_30 ++
  thresholds28_36 ++
  thresholds28_42 ++
  thresholds28_48 ++
  thresholds28_54 ++
  thresholds28_60 ++
  thresholds28_66 ++
  thresholds28_72 ++
  thresholds28_78 ++
  thresholds28_84 ++
  thresholds28_90 ++
  thresholds28_96 ++
  thresholds28_102 ++
  thresholds28_108 ++
  thresholds28_114 ++
  thresholds28_120 ++
  thresholds28_126 ++
  thresholds28_132 ++
  thresholds28_138 ++
  thresholds28_144 ++
  thresholds28_150 ++
  thresholds28_156 ++
  thresholds28_162 ++
  thresholds28_168 ++
  thresholds28_174 ++
  thresholds28_180 ++
  thresholds28_186 ++
  thresholds28_192 ++
  thresholds28_198 ++
  thresholds28_204 ++
  thresholds28_210 ++
  thresholds28_216 ++
  thresholds28_222 ++
  thresholds28_228 ++
  thresholds28_234 ++
  thresholds28_240 ++
  thresholds28_246 ++
  thresholds28_252 ++
  thresholds28_258 ++
  thresholds28_264 ++
  thresholds28_270 ++
  thresholds28_276 ++
  thresholds28_282 ++
  thresholds28_288 ++
  thresholds28_294 ++
  thresholds28_300 ++
  thresholds28_306 ++
  thresholds28_312 ++
  thresholds28_318 ++
  thresholds28_324 ++
  thresholds28_330 ++
  thresholds28_336 ++
  thresholds28_342 ++
  thresholds28_348 ++
  thresholds28_354 ++
  thresholds28_360 ++
  thresholds28_366 ++
  thresholds28_372

end Height2307Orders
end Pack_Z6970H2307OrderData28

section Pack_Z6970H2307OrderData29

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

namespace Height2307Orders

def thresholds29_0 : List Threshold := [⟨1,3,31,512⟩,⟨1,4,41,512⟩,⟨1,5,48,64⟩,⟨1,6,53,8⟩,⟨1,7,56,512⟩,⟨1,8,59,512⟩]

def thresholds29_6 : List Threshold := [⟨1,9,62,128⟩,⟨1,10,64,128⟩,⟨1,11,65,512⟩,⟨1,12,67,512⟩,⟨1,13,68,512⟩,⟨1,14,69,512⟩]

def thresholds29_12 : List Threshold := [⟨1,15,70,512⟩,⟨1,16,71,512⟩,⟨1,17,72,512⟩,⟨1,18,73,16⟩,⟨1,20,74,256⟩,⟨1,22,75,256⟩]

def thresholds29_18 : List Threshold := [⟨1,24,76,64⟩,⟨1,27,77,128⟩,⟨1,30,78,32⟩,⟨1,34,79,2⟩,⟨1,40,80,64⟩,⟨1,48,81,64⟩]

def thresholds29_24 : List Threshold := [⟨2,3,32,512⟩,⟨2,4,42,128⟩,⟨2,7,57,16⟩,⟨2,47,81,4⟩,⟨3,3,33,512⟩,⟨3,5,49,32⟩]

def thresholds29_30 : List Threshold := [⟨3,8,60,128⟩,⟨3,11,66,64⟩,⟨4,3,34,512⟩,⟨4,4,43,512⟩,⟨4,6,54,16⟩,⟨5,3,35,512⟩]

def thresholds29_36 : List Threshold := [⟨5,4,44,64⟩,⟨5,14,70,8⟩,⟨6,3,36,512⟩,⟨6,5,50,512⟩,⟨6,7,58,32⟩,⟨6,13,69,16⟩]

def thresholds29_42 : List Threshold := [⟨6,15,71,8⟩,⟨7,3,37,512⟩,⟨7,4,45,512⟩,⟨7,6,55,8⟩,⟨7,9,63,128⟩,⟨7,10,65,2⟩]

def thresholds29_48 : List Threshold := [⟨7,26,77,4⟩,⟨8,3,38,512⟩,⟨8,5,51,256⟩,⟨8,8,61,128⟩,⟨8,12,68,16⟩,⟨8,21,75,16⟩]

def thresholds29_54 : List Threshold := [⟨9,3,39,512⟩,⟨9,4,46,512⟩,⟨9,16,72,16⟩,⟨9,19,74,8⟩,⟨9,39,80,4⟩,⟨10,3,40,512⟩]

def thresholds29_60 : List Threshold := [⟨10,4,47,64⟩,⟨10,5,52,64⟩,⟨10,7,59,16⟩,⟨11,3,41,128⟩,⟨11,6,56,256⟩,⟨11,11,67,16⟩]

def thresholds29_66 : List Threshold := [⟨11,23,76,8⟩,⟨12,3,42,16⟩,⟨12,4,48,128⟩,⟨12,29,78,4⟩,⟨13,5,53,256⟩,⟨13,8,62,64⟩]

def thresholds29_72 : List Threshold := [⟨13,9,64,64⟩,⟨14,3,43,512⟩,⟨14,4,49,256⟩,⟨14,6,57,128⟩,⟨14,17,73,8⟩,⟨15,3,44,256⟩]

def thresholds29_78 : List Threshold := [⟨15,5,54,64⟩,⟨15,7,60,128⟩,⟨15,10,66,32⟩,⟨16,3,45,8⟩,⟨16,4,50,256⟩,⟨16,33,79,8⟩]

def thresholds29_84 : List Threshold := [⟨16,46,81,2⟩,⟨17,6,58,32⟩,⟨18,3,46,512⟩,⟨18,4,51,256⟩,⟨18,5,55,128⟩,⟨18,8,63,32⟩]

def thresholds29_90 : List Threshold := [⟨18,13,70,16⟩,⟨19,3,47,32⟩,⟨19,7,61,128⟩,⟨19,9,65,16⟩,⟨19,12,69,64⟩,⟨19,14,71,16⟩]

def thresholds29_96 : List Threshold := [⟨20,4,52,256⟩,⟨20,11,68,16⟩,⟨21,3,48,512⟩,⟨21,5,56,256⟩,⟨21,6,59,128⟩,⟨21,20,75,16⟩]

def thresholds29_102 : List Threshold := [⟨21,25,77,8⟩,⟨22,4,53,128⟩,⟨22,15,72,32⟩,⟨22,18,74,8⟩,⟨23,3,49,512⟩,⟨23,7,62,8⟩]

def thresholds29_108 : List Threshold := [⟨23,10,67,64⟩,⟨23,38,80,4⟩,⟨24,3,50,128⟩,⟨24,4,54,64⟩,⟨24,5,57,256⟩,⟨24,8,64,128⟩]

def thresholds29_114 : List Threshold := [⟨24,22,76,4⟩,⟨25,6,60,256⟩,⟨26,3,51,512⟩,⟨26,9,66,64⟩,⟨26,28,78,8⟩,⟨27,4,55,512⟩]

def thresholds29_120 : List Threshold := [⟨27,5,58,256⟩,⟨27,16,73,32⟩,⟨28,3,52,512⟩,⟨28,6,61,16⟩,⟨28,7,63,64⟩,⟨29,3,53,8⟩]

def thresholds29_126 : List Threshold := [⟨29,4,56,128⟩,⟨29,8,65,4⟩,⟨29,12,70,4⟩,⟨29,32,79,4⟩,⟨30,5,59,256⟩,⟨30,11,69,64⟩]

def thresholds29_132 : List Threshold := [⟨30,13,71,2⟩,⟨30,45,81,2⟩,⟨31,3,54,32⟩,⟨31,4,57,16⟩,⟨31,10,68,32⟩,⟨32,6,62,16⟩]

def thresholds29_138 : List Threshold := [⟨33,3,55,64⟩,⟨33,5,60,128⟩,⟨33,7,64,64⟩,⟨33,9,67,32⟩,⟨33,14,72,16⟩,⟨33,19,75,8⟩]

def thresholds29_144 : List Threshold := [⟨34,4,58,128⟩,⟨34,17,74,16⟩,⟨34,24,77,16⟩,⟨35,3,56,32⟩,⟨35,8,66,8⟩,⟨36,5,61,64⟩]

def thresholds29_150 : List Threshold := [⟨36,6,63,2⟩,⟨37,4,59,256⟩,⟨37,21,76,16⟩,⟨37,37,80,8⟩,⟨38,3,57,512⟩,⟨38,7,65,64⟩]

def thresholds29_156 : List Threshold := [⟨38,15,73,32⟩,⟨39,4,60,8⟩,⟨39,10,69,4⟩,⟨39,11,70,1⟩,⟨39,27,78,16⟩,⟨40,3,58,256⟩]

def thresholds29_162 : List Threshold := [⟨40,5,62,256⟩,⟨40,9,68,16⟩,⟨41,6,64,128⟩,⟨41,12,71,32⟩,⟨42,3,59,128⟩,⟨42,4,61,32⟩]

def thresholds29_168 : List Threshold := [⟨42,8,67,128⟩,⟨42,31,79,4⟩,⟨43,5,63,32⟩,⟨43,7,66,8⟩,⟨43,13,72,4⟩,⟨44,18,75,2⟩]

def thresholds29_174 : List Threshold := [⟨44,44,81,4⟩,⟨45,3,60,512⟩,⟨45,4,62,16⟩,⟨45,6,65,32⟩,⟨45,16,74,16⟩,⟨46,23,77,16⟩]

def thresholds29_180 : List Threshold := [⟨47,3,61,32⟩,⟨47,5,64,64⟩,⟨48,8,68,32⟩,⟨48,9,69,64⟩,⟨48,10,70,16⟩,⟨48,14,73,32⟩]

def thresholds29_186 : List Threshold := [⟨48,20,76,16⟩,⟨49,4,63,256⟩,⟨49,7,67,64⟩,⟨49,36,80,1⟩,⟨50,3,62,64⟩,⟨50,6,66,64⟩]

def thresholds29_192 : List Threshold := [⟨50,11,71,64⟩,⟨51,5,65,64⟩,⟨51,26,78,16⟩,⟨52,4,64,64⟩,⟨52,12,72,2⟩,⟨53,3,63,64⟩]

def thresholds29_198 : List Threshold := [⟨54,30,79,4⟩,⟨55,5,66,32⟩,⟨55,6,67,64⟩,⟨55,7,68,128⟩,⟨55,8,69,64⟩,⟨55,15,74,32⟩]

def thresholds29_204 : List Threshold := [⟨55,17,75,32⟩,⟨56,4,65,128⟩,⟨56,9,70,64⟩,⟨57,3,64,256⟩,⟨57,10,71,4⟩,⟨57,13,73,32⟩]

def thresholds29_210 : List Threshold := [⟨57,22,77,16⟩,⟨57,43,81,4⟩,⟨58,19,76,4⟩,⟨60,3,65,64⟩,⟨60,4,66,128⟩,⟨60,5,67,128⟩]

def thresholds29_216 : List Threshold := [⟨60,6,68,32⟩,⟨60,11,72,8⟩,⟨61,7,69,64⟩,⟨62,8,70,32⟩,⟨62,25,78,16⟩,⟨62,35,80,8⟩]

def thresholds29_222 : List Threshold := [⟨63,14,74,8⟩,⟨64,3,66,64⟩,⟨64,4,67,32⟩,⟨64,9,71,32⟩,⟨64,16,75,16⟩,⟨65,5,68,64⟩]

def thresholds29_228 : List Threshold := [⟨65,12,73,32⟩,⟨66,6,69,64⟩,⟨66,29,79,8⟩,⟨67,7,70,8⟩,⟨67,10,72,32⟩,⟨67,21,77,16⟩]

def thresholds29_234 : List Threshold := [⟨68,3,67,32⟩,⟨68,18,76,16⟩,⟨68,53,82,4⟩,⟨69,4,68,64⟩,⟨69,42,81,4⟩,⟨70,5,69,16⟩]

def thresholds29_240 : List Threshold := [⟨70,8,71,64⟩,⟨71,11,73,4⟩,⟨71,13,74,32⟩,⟨72,6,70,32⟩,⟨72,15,75,16⟩,⟨72,24,78,8⟩]

def thresholds29_246 : List Threshold := [⟨73,3,68,64⟩,⟨73,9,72,64⟩,⟨73,34,80,4⟩,⟨74,4,69,8⟩,⟨75,7,71,64⟩,⟨76,5,70,16⟩]

def thresholds29_252 : List Threshold := [⟨76,17,76,8⟩,⟨76,20,77,8⟩,⟨76,28,79,2⟩,⟨77,10,73,8⟩,⟨78,3,69,32⟩,⟨78,8,72,32⟩]

def thresholds29_258 : List Threshold := [⟨78,12,74,64⟩,⟨79,6,71,32⟩,⟨79,14,75,4⟩,⟨80,4,70,16⟩,⟨80,52,82,1⟩,⟨81,41,81,4⟩]

def thresholds29_264 : List Threshold := [⟨82,23,78,16⟩,⟨83,5,71,32⟩,⟨83,7,72,64⟩,⟨83,9,73,64⟩,⟨83,11,74,8⟩,⟨84,3,70,64⟩]

def thresholds29_270 : List Threshold := [⟨84,16,76,16⟩,⟨84,33,80,4⟩,⟨85,19,77,32⟩,⟨86,13,75,32⟩,⟨86,27,79,2⟩,⟨87,4,71,64⟩]

def thresholds29_276 : List Threshold := [⟨87,6,72,64⟩,⟨87,8,73,16⟩,⟨89,10,74,64⟩,⟨90,3,71,8⟩,⟨90,22,78,4⟩,⟨91,5,72,64⟩]

def thresholds29_282 : List Threshold := [⟨91,7,73,1⟩,⟨91,12,75,4⟩,⟨91,15,76,32⟩,⟨92,18,77,8⟩,⟨92,40,81,2⟩,⟨92,51,82,1⟩]

def thresholds29_288 : List Threshold := [⟨93,9,74,16⟩,⟨94,4,72,16⟩,⟨94,32,80,1⟩,⟨95,6,73,1⟩,⟨96,11,75,1⟩,⟨96,14,76,2⟩]

def thresholds29_294 : List Threshold := [⟨96,26,79,16⟩,⟨98,3,72,64⟩,⟨98,8,74,64⟩,⟨98,21,78,4⟩,⟨99,5,73,16⟩,⟨99,17,77,16⟩]

def thresholds29_300 : List Threshold := [⟨101,10,75,16⟩,⟨102,7,74,64⟩,⟨102,13,76,16⟩,⟨103,4,73,64⟩,⟨103,39,81,4⟩,⟨104,25,79,4⟩]

def thresholds29_306 : List Threshold := [⟨104,31,80,4⟩,⟨104,50,82,2⟩,⟨105,6,74,1⟩,⟨105,16,77,16⟩,⟨105,20,78,1⟩,⟨106,3,73,32⟩]

def thresholds29_312 : List Threshold := [⟨106,9,75,64⟩,⟨107,12,76,32⟩,⟨109,5,74,32⟩,⟨110,8,75,32⟩,⟨110,15,77,2⟩,⟨111,11,76,2⟩]

def thresholds29_318 : List Threshold := [⟨112,19,78,8⟩,⟨112,24,79,8⟩,⟨113,4,74,64⟩,⟨113,7,75,2⟩,⟨113,30,80,4⟩,⟨113,38,81,4⟩]

def thresholds29_324 : List Threshold := [⟨115,49,82,2⟩,⟨116,3,74,32⟩,⟨116,10,76,32⟩,⟨116,14,77,32⟩,⟨117,6,75,16⟩,⟨118,18,78,16⟩]

def thresholds29_330 : List Threshold := [⟨119,23,79,8⟩,⟨120,9,76,32⟩,⟨120,13,77,8⟩,⟨121,5,75,64⟩,⟨121,29,80,1⟩,⟨123,17,78,4⟩]

def thresholds29_336 : List Threshold := [⟨123,37,81,4⟩,⟨124,4,75,32⟩,⟨124,8,76,32⟩,⟨125,12,77,32⟩,⟨126,22,79,16⟩,⟨126,48,82,4⟩]

def thresholds29_342 : List Threshold := [⟨127,3,75,16⟩,⟨127,7,76,8⟩,⟨128,16,78,1⟩,⟨129,11,77,16⟩,⟨129,28,80,4⟩,⟨131,6,76,32⟩]

def thresholds29_348 : List Threshold := [⟨132,21,79,16⟩,⟨132,36,81,4⟩,⟨133,10,77,16⟩,⟨133,15,78,8⟩,⟨134,5,76,16⟩,⟨136,27,80,2⟩]

def thresholds29_354 : List Threshold := [⟨136,47,82,2⟩,⟨137,4,76,4⟩,⟨137,9,77,32⟩,⟨137,20,79,4⟩,⟨138,14,78,16⟩,⟨140,8,77,4⟩]

def thresholds29_360 : List Threshold := [⟨140,35,81,2⟩]

def band29 : List Threshold :=
  thresholds29_0 ++
  thresholds29_6 ++
  thresholds29_12 ++
  thresholds29_18 ++
  thresholds29_24 ++
  thresholds29_30 ++
  thresholds29_36 ++
  thresholds29_42 ++
  thresholds29_48 ++
  thresholds29_54 ++
  thresholds29_60 ++
  thresholds29_66 ++
  thresholds29_72 ++
  thresholds29_78 ++
  thresholds29_84 ++
  thresholds29_90 ++
  thresholds29_96 ++
  thresholds29_102 ++
  thresholds29_108 ++
  thresholds29_114 ++
  thresholds29_120 ++
  thresholds29_126 ++
  thresholds29_132 ++
  thresholds29_138 ++
  thresholds29_144 ++
  thresholds29_150 ++
  thresholds29_156 ++
  thresholds29_162 ++
  thresholds29_168 ++
  thresholds29_174 ++
  thresholds29_180 ++
  thresholds29_186 ++
  thresholds29_192 ++
  thresholds29_198 ++
  thresholds29_204 ++
  thresholds29_210 ++
  thresholds29_216 ++
  thresholds29_222 ++
  thresholds29_228 ++
  thresholds29_234 ++
  thresholds29_240 ++
  thresholds29_246 ++
  thresholds29_252 ++
  thresholds29_258 ++
  thresholds29_264 ++
  thresholds29_270 ++
  thresholds29_276 ++
  thresholds29_282 ++
  thresholds29_288 ++
  thresholds29_294 ++
  thresholds29_300 ++
  thresholds29_306 ++
  thresholds29_312 ++
  thresholds29_318 ++
  thresholds29_324 ++
  thresholds29_330 ++
  thresholds29_336 ++
  thresholds29_342 ++
  thresholds29_348 ++
  thresholds29_354 ++
  thresholds29_360

end Height2307Orders
end Pack_Z6970H2307OrderData29

section Pack_Z6970H2307OrderData30

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

namespace Height2307Orders

def thresholds30_0 : List Threshold := [⟨1,3,31,512⟩,⟨1,4,41,512⟩,⟨1,5,48,64⟩,⟨1,6,53,8⟩,⟨1,7,56,512⟩,⟨1,8,59,512⟩]

def thresholds30_6 : List Threshold := [⟨1,9,62,128⟩,⟨1,10,64,128⟩,⟨1,11,65,512⟩,⟨1,12,67,512⟩,⟨1,13,68,512⟩,⟨1,14,69,512⟩]

def thresholds30_12 : List Threshold := [⟨1,15,70,512⟩,⟨1,16,71,512⟩,⟨1,17,72,512⟩,⟨1,18,73,16⟩,⟨1,20,74,256⟩,⟨1,22,75,256⟩]

def thresholds30_18 : List Threshold := [⟨1,24,76,64⟩,⟨1,27,77,128⟩,⟨1,30,78,32⟩,⟨1,34,79,2⟩,⟨1,40,80,64⟩,⟨1,48,81,64⟩]

def thresholds30_24 : List Threshold := [⟨2,3,32,512⟩,⟨2,4,42,128⟩,⟨2,7,57,16⟩,⟨2,47,81,4⟩,⟨3,3,33,512⟩,⟨3,5,49,32⟩]

def thresholds30_30 : List Threshold := [⟨3,8,60,128⟩,⟨3,11,66,64⟩,⟨4,3,34,512⟩,⟨4,4,43,512⟩,⟨4,6,54,16⟩,⟨5,3,35,512⟩]

def thresholds30_36 : List Threshold := [⟨5,4,44,64⟩,⟨5,14,70,8⟩,⟨6,3,36,512⟩,⟨6,5,50,512⟩,⟨6,7,58,32⟩,⟨6,13,69,16⟩]

def thresholds30_42 : List Threshold := [⟨6,15,71,8⟩,⟨7,3,37,512⟩,⟨7,4,45,512⟩,⟨7,6,55,8⟩,⟨7,9,63,128⟩,⟨7,10,65,2⟩]

def thresholds30_48 : List Threshold := [⟨7,26,77,4⟩,⟨8,3,38,512⟩,⟨8,5,51,256⟩,⟨8,8,61,128⟩,⟨8,12,68,16⟩,⟨8,21,75,16⟩]

def thresholds30_54 : List Threshold := [⟨9,3,39,512⟩,⟨9,4,46,512⟩,⟨9,16,72,16⟩,⟨9,19,74,8⟩,⟨9,39,80,4⟩,⟨10,3,40,512⟩]

def thresholds30_60 : List Threshold := [⟨10,4,47,64⟩,⟨10,5,52,64⟩,⟨10,7,59,16⟩,⟨11,3,41,128⟩,⟨11,6,56,256⟩,⟨11,11,67,16⟩]

def thresholds30_66 : List Threshold := [⟨11,23,76,8⟩,⟨12,3,42,16⟩,⟨12,4,48,128⟩,⟨12,29,78,4⟩,⟨13,5,53,256⟩,⟨13,8,62,64⟩]

def thresholds30_72 : List Threshold := [⟨13,9,64,64⟩,⟨14,3,43,512⟩,⟨14,4,49,256⟩,⟨14,6,57,128⟩,⟨14,17,73,8⟩,⟨15,3,44,256⟩]

def thresholds30_78 : List Threshold := [⟨15,5,54,64⟩,⟨15,7,60,128⟩,⟨15,10,66,32⟩,⟨16,3,45,8⟩,⟨16,4,50,256⟩,⟨16,33,79,8⟩]

def thresholds30_84 : List Threshold := [⟨16,46,81,2⟩,⟨17,6,58,32⟩,⟨18,3,46,512⟩,⟨18,4,51,256⟩,⟨18,5,55,128⟩,⟨18,8,63,32⟩]

def thresholds30_90 : List Threshold := [⟨18,13,70,16⟩,⟨19,3,47,32⟩,⟨19,7,61,128⟩,⟨19,9,65,16⟩,⟨19,12,69,64⟩,⟨19,14,71,16⟩]

def thresholds30_96 : List Threshold := [⟨20,4,52,256⟩,⟨20,11,68,16⟩,⟨21,3,48,512⟩,⟨21,5,56,256⟩,⟨21,6,59,128⟩,⟨21,20,75,16⟩]

def thresholds30_102 : List Threshold := [⟨21,25,77,8⟩,⟨22,4,53,128⟩,⟨22,15,72,32⟩,⟨22,18,74,8⟩,⟨23,3,49,512⟩,⟨23,7,62,8⟩]

def thresholds30_108 : List Threshold := [⟨23,10,67,64⟩,⟨23,38,80,4⟩,⟨24,3,50,128⟩,⟨24,4,54,64⟩,⟨24,5,57,256⟩,⟨24,8,64,128⟩]

def thresholds30_114 : List Threshold := [⟨24,22,76,4⟩,⟨25,6,60,256⟩,⟨26,3,51,512⟩,⟨26,9,66,64⟩,⟨26,28,78,8⟩,⟨27,4,55,512⟩]

def thresholds30_120 : List Threshold := [⟨27,5,58,256⟩,⟨27,16,73,32⟩,⟨28,3,52,512⟩,⟨28,6,61,16⟩,⟨28,7,63,64⟩,⟨29,3,53,8⟩]

def thresholds30_126 : List Threshold := [⟨29,4,56,128⟩,⟨29,8,65,4⟩,⟨29,12,70,4⟩,⟨29,32,79,4⟩,⟨30,5,59,256⟩,⟨30,11,69,64⟩]

def thresholds30_132 : List Threshold := [⟨30,13,71,2⟩,⟨30,45,81,2⟩,⟨31,3,54,32⟩,⟨31,4,57,16⟩,⟨31,10,68,32⟩,⟨32,6,62,16⟩]

def thresholds30_138 : List Threshold := [⟨33,3,55,64⟩,⟨33,5,60,128⟩,⟨33,7,64,64⟩,⟨33,9,67,32⟩,⟨33,14,72,16⟩,⟨33,19,75,8⟩]

def thresholds30_144 : List Threshold := [⟨34,4,58,128⟩,⟨34,17,74,16⟩,⟨34,24,77,16⟩,⟨35,3,56,32⟩,⟨35,8,66,8⟩,⟨36,5,61,64⟩]

def thresholds30_150 : List Threshold := [⟨36,6,63,2⟩,⟨37,4,59,256⟩,⟨37,21,76,16⟩,⟨37,37,80,8⟩,⟨38,3,57,512⟩,⟨38,7,65,64⟩]

def thresholds30_156 : List Threshold := [⟨38,15,73,32⟩,⟨39,4,60,8⟩,⟨39,10,69,4⟩,⟨39,11,70,1⟩,⟨39,27,78,16⟩,⟨40,3,58,256⟩]

def thresholds30_162 : List Threshold := [⟨40,5,62,256⟩,⟨40,9,68,16⟩,⟨41,6,64,128⟩,⟨41,12,71,32⟩,⟨42,3,59,128⟩,⟨42,4,61,32⟩]

def thresholds30_168 : List Threshold := [⟨42,8,67,128⟩,⟨42,31,79,4⟩,⟨43,5,63,32⟩,⟨43,7,66,8⟩,⟨43,13,72,4⟩,⟨44,18,75,2⟩]

def thresholds30_174 : List Threshold := [⟨44,44,81,4⟩,⟨45,3,60,512⟩,⟨45,4,62,16⟩,⟨45,6,65,32⟩,⟨45,16,74,16⟩,⟨46,23,77,16⟩]

def thresholds30_180 : List Threshold := [⟨47,3,61,32⟩,⟨47,5,64,64⟩,⟨48,8,68,32⟩,⟨48,9,69,64⟩,⟨48,10,70,16⟩,⟨48,14,73,32⟩]

def thresholds30_186 : List Threshold := [⟨48,20,76,16⟩,⟨49,4,63,256⟩,⟨49,7,67,64⟩,⟨49,36,80,1⟩,⟨50,3,62,64⟩,⟨50,6,66,64⟩]

def thresholds30_192 : List Threshold := [⟨50,11,71,64⟩,⟨51,5,65,64⟩,⟨51,26,78,16⟩,⟨52,4,64,64⟩,⟨52,12,72,2⟩,⟨53,3,63,64⟩]

def thresholds30_198 : List Threshold := [⟨54,30,79,4⟩,⟨55,5,66,32⟩,⟨55,6,67,64⟩,⟨55,7,68,128⟩,⟨55,8,69,64⟩,⟨55,15,74,32⟩]

def thresholds30_204 : List Threshold := [⟨55,17,75,32⟩,⟨56,4,65,128⟩,⟨56,9,70,64⟩,⟨57,3,64,256⟩,⟨57,10,71,4⟩,⟨57,13,73,32⟩]

def thresholds30_210 : List Threshold := [⟨57,22,77,16⟩,⟨57,43,81,4⟩,⟨58,19,76,4⟩,⟨60,3,65,64⟩,⟨60,4,66,128⟩,⟨60,5,67,128⟩]

def thresholds30_216 : List Threshold := [⟨60,6,68,32⟩,⟨60,11,72,8⟩,⟨61,7,69,64⟩,⟨62,8,70,32⟩,⟨62,25,78,16⟩,⟨62,35,80,8⟩]

def thresholds30_222 : List Threshold := [⟨63,14,74,8⟩,⟨64,3,66,64⟩,⟨64,4,67,32⟩,⟨64,9,71,32⟩,⟨64,16,75,16⟩,⟨65,5,68,64⟩]

def thresholds30_228 : List Threshold := [⟨65,12,73,32⟩,⟨66,6,69,64⟩,⟨66,29,79,8⟩,⟨67,7,70,8⟩,⟨67,10,72,32⟩,⟨67,21,77,16⟩]

def thresholds30_234 : List Threshold := [⟨68,3,67,32⟩,⟨68,18,76,16⟩,⟨68,53,82,4⟩,⟨69,4,68,64⟩,⟨69,42,81,4⟩,⟨70,5,69,16⟩]

def thresholds30_240 : List Threshold := [⟨70,8,71,64⟩,⟨71,11,73,4⟩,⟨71,13,74,32⟩,⟨72,6,70,32⟩,⟨72,15,75,16⟩,⟨72,24,78,8⟩]

def thresholds30_246 : List Threshold := [⟨73,3,68,64⟩,⟨73,9,72,64⟩,⟨73,34,80,4⟩,⟨74,4,69,8⟩,⟨75,7,71,64⟩,⟨76,5,70,16⟩]

def thresholds30_252 : List Threshold := [⟨76,17,76,8⟩,⟨76,20,77,8⟩,⟨76,28,79,2⟩,⟨77,10,73,8⟩,⟨78,3,69,32⟩,⟨78,8,72,32⟩]

def thresholds30_258 : List Threshold := [⟨78,12,74,64⟩,⟨79,6,71,32⟩,⟨79,14,75,4⟩,⟨80,4,70,16⟩,⟨80,52,82,1⟩,⟨81,41,81,4⟩]

def thresholds30_264 : List Threshold := [⟨82,23,78,16⟩,⟨83,5,71,32⟩,⟨83,7,72,64⟩,⟨83,9,73,64⟩,⟨83,11,74,8⟩,⟨84,3,70,64⟩]

def thresholds30_270 : List Threshold := [⟨84,16,76,16⟩,⟨84,33,80,4⟩,⟨85,19,77,32⟩,⟨86,13,75,32⟩,⟨86,27,79,2⟩,⟨87,4,71,64⟩]

def thresholds30_276 : List Threshold := [⟨87,6,72,64⟩,⟨87,8,73,16⟩,⟨89,10,74,64⟩,⟨90,3,71,8⟩,⟨90,22,78,4⟩,⟨91,5,72,64⟩]

def thresholds30_282 : List Threshold := [⟨91,7,73,1⟩,⟨91,12,75,4⟩,⟨91,15,76,32⟩,⟨92,18,77,8⟩,⟨92,40,81,2⟩,⟨92,51,82,1⟩]

def thresholds30_288 : List Threshold := [⟨93,9,74,16⟩,⟨94,4,72,16⟩,⟨94,32,80,1⟩,⟨95,6,73,1⟩,⟨96,11,75,1⟩,⟨96,14,76,2⟩]

def thresholds30_294 : List Threshold := [⟨96,26,79,16⟩,⟨98,3,72,64⟩,⟨98,8,74,64⟩,⟨98,21,78,4⟩,⟨99,5,73,16⟩,⟨99,17,77,16⟩]

def thresholds30_300 : List Threshold := [⟨101,10,75,16⟩,⟨102,7,74,64⟩,⟨102,13,76,16⟩,⟨103,4,73,64⟩,⟨103,39,81,4⟩,⟨104,25,79,4⟩]

def thresholds30_306 : List Threshold := [⟨104,31,80,4⟩,⟨104,50,82,2⟩,⟨105,6,74,1⟩,⟨105,16,77,16⟩,⟨105,20,78,1⟩,⟨106,3,73,32⟩]

def thresholds30_312 : List Threshold := [⟨106,9,75,64⟩,⟨107,12,76,32⟩,⟨109,5,74,32⟩,⟨110,8,75,32⟩,⟨110,15,77,2⟩,⟨111,11,76,2⟩]

def thresholds30_318 : List Threshold := [⟨112,19,78,8⟩,⟨112,24,79,8⟩,⟨113,4,74,64⟩,⟨113,7,75,2⟩,⟨113,30,80,4⟩,⟨113,38,81,4⟩]

def thresholds30_324 : List Threshold := [⟨115,49,82,2⟩,⟨116,3,74,32⟩,⟨116,10,76,32⟩,⟨116,14,77,32⟩,⟨117,6,75,16⟩,⟨118,18,78,16⟩]

def thresholds30_330 : List Threshold := [⟨119,23,79,8⟩,⟨120,9,76,32⟩,⟨120,13,77,8⟩,⟨121,5,75,64⟩,⟨121,29,80,1⟩,⟨123,17,78,4⟩]

def thresholds30_336 : List Threshold := [⟨123,37,81,4⟩,⟨124,4,75,32⟩,⟨124,8,76,32⟩,⟨125,12,77,32⟩,⟨126,22,79,16⟩,⟨126,48,82,4⟩]

def thresholds30_342 : List Threshold := [⟨127,3,75,16⟩,⟨127,7,76,8⟩,⟨128,16,78,1⟩,⟨129,11,77,16⟩,⟨129,28,80,4⟩,⟨131,6,76,32⟩]

def thresholds30_348 : List Threshold := [⟨132,21,79,16⟩,⟨132,36,81,4⟩,⟨133,10,77,16⟩,⟨133,15,78,8⟩,⟨134,5,76,16⟩,⟨136,27,80,2⟩]

def thresholds30_354 : List Threshold := [⟨136,47,82,2⟩,⟨137,4,76,4⟩,⟨137,9,77,32⟩,⟨137,20,79,4⟩,⟨138,14,78,16⟩,⟨140,8,77,4⟩]

def thresholds30_360 : List Threshold := [⟨140,35,81,2⟩]

def band30 : List Threshold :=
  thresholds30_0 ++
  thresholds30_6 ++
  thresholds30_12 ++
  thresholds30_18 ++
  thresholds30_24 ++
  thresholds30_30 ++
  thresholds30_36 ++
  thresholds30_42 ++
  thresholds30_48 ++
  thresholds30_54 ++
  thresholds30_60 ++
  thresholds30_66 ++
  thresholds30_72 ++
  thresholds30_78 ++
  thresholds30_84 ++
  thresholds30_90 ++
  thresholds30_96 ++
  thresholds30_102 ++
  thresholds30_108 ++
  thresholds30_114 ++
  thresholds30_120 ++
  thresholds30_126 ++
  thresholds30_132 ++
  thresholds30_138 ++
  thresholds30_144 ++
  thresholds30_150 ++
  thresholds30_156 ++
  thresholds30_162 ++
  thresholds30_168 ++
  thresholds30_174 ++
  thresholds30_180 ++
  thresholds30_186 ++
  thresholds30_192 ++
  thresholds30_198 ++
  thresholds30_204 ++
  thresholds30_210 ++
  thresholds30_216 ++
  thresholds30_222 ++
  thresholds30_228 ++
  thresholds30_234 ++
  thresholds30_240 ++
  thresholds30_246 ++
  thresholds30_252 ++
  thresholds30_258 ++
  thresholds30_264 ++
  thresholds30_270 ++
  thresholds30_276 ++
  thresholds30_282 ++
  thresholds30_288 ++
  thresholds30_294 ++
  thresholds30_300 ++
  thresholds30_306 ++
  thresholds30_312 ++
  thresholds30_318 ++
  thresholds30_324 ++
  thresholds30_330 ++
  thresholds30_336 ++
  thresholds30_342 ++
  thresholds30_348 ++
  thresholds30_354 ++
  thresholds30_360

end Height2307Orders
end Pack_Z6970H2307OrderData30

section Pack_Z6970H2307OrderData31

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

namespace Height2307Orders

def thresholds31_0 : List Threshold := [⟨1,3,41,512⟩,⟨1,4,50,512⟩,⟨1,5,56,512⟩,⟨1,6,61,512⟩,⟨1,7,64,512⟩,⟨1,8,67,512⟩]

def thresholds31_6 : List Threshold := [⟨1,9,69,512⟩,⟨1,10,71,512⟩,⟨1,11,73,512⟩,⟨1,12,74,512⟩,⟨1,13,76,64⟩,⟨1,14,77,128⟩]

def thresholds31_12 : List Threshold := [⟨1,15,78,32⟩,⟨1,17,79,512⟩,⟨1,18,80,512⟩,⟨1,20,81,512⟩,⟨1,22,82,512⟩,⟨1,24,83,256⟩]

def thresholds31_18 : List Threshold := [⟨1,27,84,256⟩,⟨1,30,85,64⟩,⟨1,35,86,128⟩,⟨1,40,87,2⟩,⟨1,49,88,64⟩,⟨2,3,42,512⟩]

def thresholds31_24 : List Threshold := [⟨2,4,51,128⟩,⟨2,5,57,256⟩,⟨2,7,65,128⟩,⟨2,9,70,128⟩,⟨2,10,72,16⟩,⟨3,3,43,512⟩]

def thresholds31_30 : List Threshold := [⟨3,6,62,16⟩,⟨3,8,68,64⟩,⟨3,12,75,64⟩,⟨3,16,79,4⟩,⟨3,21,82,16⟩,⟨3,34,86,4⟩]

def thresholds31_36 : List Threshold := [⟨3,48,88,4⟩,⟨4,3,44,512⟩,⟨4,4,52,512⟩,⟨4,5,58,64⟩,⟨4,19,81,16⟩,⟨4,26,84,8⟩]

def thresholds31_42 : List Threshold := [⟨5,3,45,512⟩,⟨5,4,53,64⟩,⟨6,3,46,512⟩,⟨6,5,59,4⟩,⟨6,6,63,4⟩,⟨6,7,66,128⟩]

def thresholds31_48 : List Threshold := [⟨6,11,74,64⟩,⟨7,3,47,512⟩,⟨7,4,54,512⟩,⟨7,23,83,16⟩,⟨8,3,48,128⟩,⟨8,8,69,64⟩]

def thresholds31_54 : List Threshold := [⟨8,9,71,128⟩,⟨9,3,49,32⟩,⟨9,4,55,512⟩,⟨9,5,60,256⟩,⟨9,17,80,32⟩,⟨10,4,56,32⟩]

def thresholds31_60 : List Threshold := [⟨10,6,64,256⟩,⟨10,7,67,128⟩,⟨10,10,73,64⟩,⟨11,3,50,512⟩,⟨11,5,61,32⟩,⟨11,29,85,8⟩]

def thresholds31_66 : List Threshold := [⟨12,3,51,512⟩,⟨12,4,57,128⟩,⟨12,13,77,8⟩,⟨13,3,52,128⟩,⟨13,6,65,128⟩,⟨13,8,70,32⟩]

def thresholds31_72 : List Threshold := [⟨13,12,76,32⟩,⟨13,14,78,16⟩,⟨14,4,58,128⟩,⟨14,5,62,256⟩,⟨14,7,68,64⟩,⟨14,9,72,64⟩]

def thresholds31_78 : List Threshold := [⟨15,3,53,512⟩,⟨15,11,75,64⟩,⟨15,39,87,4⟩,⟨16,3,54,512⟩,⟨16,4,59,128⟩,⟨16,6,66,32⟩]

def thresholds31_84 : List Threshold := [⟨16,15,79,32⟩,⟨16,20,82,16⟩,⟨17,3,55,32⟩,⟨17,5,63,512⟩,⟨17,10,74,16⟩,⟨17,18,81,32⟩]

def thresholds31_90 : List Threshold := [⟨17,25,84,4⟩,⟨17,33,86,8⟩,⟨17,47,88,4⟩,⟨18,4,60,128⟩,⟨19,3,56,512⟩,⟨19,5,64,64⟩]

def thresholds31_96 : List Threshold := [⟨19,7,69,256⟩,⟨19,8,71,128⟩,⟨20,3,57,4⟩,⟨20,4,61,64⟩,⟨20,6,67,128⟩,⟨20,22,83,16⟩]

def thresholds31_102 : List Threshold := [⟨21,9,73,128⟩,⟨21,16,80,32⟩,⟨22,3,58,256⟩,⟨22,4,62,8⟩,⟨22,5,65,64⟩,⟨23,7,70,64⟩]

def thresholds31_108 : List Threshold := [⟨24,3,59,512⟩,⟨24,6,68,256⟩,⟨24,8,72,32⟩,⟨24,11,76,32⟩,⟨24,12,77,64⟩,⟨24,28,85,16⟩]

def thresholds31_114 : List Threshold := [⟨25,4,63,512⟩,⟨25,5,66,128⟩,⟨25,10,75,16⟩,⟨25,13,78,64⟩,⟨26,3,60,512⟩,⟨27,3,61,64⟩]

def thresholds31_120 : List Threshold := [⟨27,4,64,128⟩,⟨27,6,69,8⟩,⟨27,9,74,8⟩,⟨27,14,79,16⟩,⟨28,5,67,64⟩,⟨28,7,71,128⟩]

def thresholds31_126 : List Threshold := [⟨28,17,81,8⟩,⟨28,19,82,16⟩,⟨28,38,87,2⟩,⟨29,3,62,128⟩,⟨30,4,65,512⟩,⟨30,8,73,64⟩]

def thresholds31_132 : List Threshold := [⟨30,24,84,16⟩,⟨30,32,86,8⟩,⟨30,46,88,2⟩,⟨31,3,63,128⟩,⟨31,5,68,16⟩,⟨31,6,70,8⟩]

def thresholds31_138 : List Threshold := [⟨32,4,66,128⟩,⟨32,15,80,32⟩,⟨32,21,83,16⟩,⟨33,3,64,128⟩,⟨33,7,72,128⟩,⟨34,10,76,64⟩]

def thresholds31_144 : List Threshold := [⟨34,11,77,64⟩,⟨35,3,65,64⟩,⟨35,4,67,256⟩,⟨35,5,69,256⟩,⟨35,9,75,128⟩,⟨35,12,78,64⟩]

def thresholds31_150 : List Threshold := [⟨36,6,71,256⟩,⟨36,8,74,32⟩,⟨36,27,85,8⟩,⟨37,13,79,8⟩,⟨38,3,66,512⟩,⟨38,4,68,512⟩]

def thresholds31_156 : List Threshold := [⟨38,5,70,64⟩,⟨38,7,73,64⟩,⟨39,16,81,16⟩,⟨39,18,82,16⟩,⟨40,3,67,256⟩,⟨40,6,72,128⟩]

def thresholds31_162 : List Threshold := [⟨41,4,69,512⟩,⟨41,23,84,8⟩,⟨41,37,87,4⟩,⟨42,5,71,128⟩,⟨42,8,75,8⟩,⟨42,9,76,64⟩]

def thresholds31_168 : List Threshold := [⟨42,10,77,16⟩,⟨42,14,80,32⟩,⟨42,31,86,8⟩,⟨43,3,68,512⟩,⟨43,7,74,16⟩,⟨43,20,83,16⟩]

def thresholds31_174 : List Threshold := [⟨43,45,88,4⟩,⟨44,4,70,256⟩,⟨44,6,73,8⟩,⟨44,11,78,64⟩,⟨45,3,69,64⟩,⟨46,5,72,256⟩]

def thresholds31_180 : List Threshold := [⟨46,12,79,16⟩,⟨47,4,71,128⟩,⟨47,26,85,4⟩,⟨48,3,70,128⟩,⟨48,15,81,2⟩,⟨49,6,74,32⟩]

def thresholds31_186 : List Threshold := [⟨49,7,75,64⟩,⟨49,8,76,64⟩,⟨49,17,82,32⟩,⟨50,5,73,128⟩,⟨50,9,77,64⟩,⟨51,3,71,64⟩]

def thresholds31_192 : List Threshold := [⟨51,4,72,256⟩,⟨51,10,78,16⟩,⟨51,13,80,32⟩,⟨52,22,84,16⟩,⟨53,19,83,16⟩,⟨53,30,86,4⟩]

def thresholds31_198 : List Threshold := [⟨53,36,87,4⟩,⟨54,4,73,16⟩,⟨54,5,74,32⟩,⟨54,6,75,16⟩,⟨54,11,79,32⟩,⟨55,3,72,256⟩]

def thresholds31_204 : List Threshold := [⟨55,7,76,64⟩,⟨55,44,88,1⟩,⟨56,8,77,64⟩,⟨57,14,81,16⟩,⟨58,3,73,16⟩,⟨58,9,78,64⟩]

def thresholds31_210 : List Threshold := [⟨58,12,80,8⟩,⟨58,16,82,32⟩,⟨58,25,85,8⟩,⟨59,4,74,256⟩,⟨59,5,75,64⟩,⟨60,6,76,64⟩]

def thresholds31_216 : List Threshold := [⟨61,7,77,32⟩,⟨61,10,79,64⟩,⟨62,3,74,8⟩,⟨62,18,83,16⟩,⟨62,21,84,16⟩,⟨63,4,75,64⟩]

def thresholds31_222 : List Threshold := [⟨63,8,78,16⟩,⟨64,5,76,32⟩,⟨64,13,81,2⟩,⟨64,29,86,4⟩,⟨64,35,87,2⟩,⟨65,11,80,32⟩]

def thresholds31_228 : List Threshold := [⟨66,6,77,64⟩,⟨66,9,79,8⟩,⟨66,15,82,32⟩,⟨67,3,75,128⟩,⟨67,43,88,2⟩,⟨68,4,76,32⟩]

def thresholds31_234 : List Threshold := [⟨68,7,78,32⟩,⟨68,24,85,8⟩,⟨70,5,77,64⟩,⟨70,17,83,16⟩,⟨71,8,79,8⟩,⟨71,10,80,64⟩]

def thresholds31_240 : List Threshold := [⟨71,12,81,32⟩,⟨71,20,84,16⟩,⟨72,3,76,128⟩,⟨73,6,78,128⟩,⟨73,14,82,32⟩,⟨74,4,77,64⟩]

def thresholds31_246 : List Threshold := [⟨74,28,86,4⟩,⟨75,34,87,4⟩,⟨76,7,79,64⟩,⟨76,9,80,64⟩,⟨77,3,77,16⟩,⟨77,5,78,128⟩]

def thresholds31_252 : List Threshold := [⟨77,11,81,64⟩,⟨77,16,83,2⟩,⟨77,23,85,8⟩,⟨79,13,82,16⟩,⟨79,19,84,16⟩,⟨79,42,88,8⟩]

def thresholds31_258 : List Threshold := [⟨80,4,78,32⟩,⟨80,6,79,32⟩,⟨80,8,80,8⟩,⟨82,10,81,32⟩,⟨84,3,78,128⟩,⟨84,5,79,64⟩]

def thresholds31_264 : List Threshold := [⟨84,15,83,16⟩,⟨84,27,86,16⟩,⟨85,7,80,64⟩,⟨85,12,82,32⟩,⟨85,22,85,2⟩,⟨85,33,87,2⟩]

def thresholds31_270 : List Threshold := [⟨86,9,81,8⟩,⟨86,18,84,16⟩,⟨87,4,79,16⟩,⟨88,6,80,2⟩,⟨89,41,88,1⟩,⟨90,11,82,64⟩]

def thresholds31_276 : List Threshold := [⟨90,14,83,32⟩,⟨91,3,79,64⟩,⟨91,8,81,64⟩,⟨92,5,80,32⟩,⟨92,26,86,2⟩,⟨92,53,89,2⟩]

def thresholds31_282 : List Threshold := [⟨93,17,84,32⟩,⟨93,21,85,8⟩,⟨94,10,82,16⟩,⟨95,7,81,64⟩,⟨95,13,83,16⟩,⟨95,32,87,8⟩]

def thresholds31_288 : List Threshold := [⟨96,4,80,64⟩,⟨98,6,81,16⟩,⟨98,9,82,8⟩,⟨98,16,84,4⟩,⟨99,3,80,64⟩,⟨100,12,83,32⟩]

def thresholds31_294 : List Threshold := [⟨100,20,85,16⟩,⟨100,25,86,2⟩,⟨100,40,88,4⟩,⟨102,5,81,64⟩,⟨102,8,82,8⟩,⟨103,52,89,2⟩]

def thresholds31_300 : List Threshold := [⟨104,11,83,8⟩,⟨104,15,84,32⟩,⟨104,31,87,8⟩,⟨105,4,81,32⟩,⟨106,7,82,32⟩,⟨106,19,85,8⟩]

def thresholds31_306 : List Threshold := [⟨108,3,81,16⟩,⟨108,10,83,4⟩,⟨108,24,86,8⟩,⟨109,14,84,32⟩,⟨109,39,88,1⟩,⟨110,6,82,64⟩]

def thresholds31_312 : List Threshold := [⟨112,9,83,8⟩,⟨112,18,85,16⟩,⟨112,30,87,4⟩,⟨113,5,82,32⟩,⟨113,13,84,8⟩,⟨114,51,89,4⟩]

def thresholds31_318 : List Threshold := [⟨115,23,86,16⟩,⟨116,4,82,16⟩,⟨116,8,83,16⟩,⟨117,12,84,1⟩,⟨117,17,85,16⟩,⟨119,3,82,16⟩]

def thresholds31_324 : List Threshold := [⟨119,38,88,8⟩,⟨120,7,83,32⟩,⟨120,29,87,8⟩,⟨121,22,86,16⟩,⟨122,11,84,32⟩,⟨122,16,85,16⟩]

def thresholds31_330 : List Threshold := [⟨123,6,83,32⟩,⟨124,50,89,2⟩,⟨125,10,84,4⟩,⟨126,5,83,16⟩,⟨126,15,85,2⟩,⟨126,21,86,2⟩]

def thresholds31_336 : List Threshold := [⟨127,28,87,4⟩,⟨127,37,88,1⟩,⟨129,4,83,8⟩,⟨129,9,84,16⟩,⟨131,14,85,16⟩,⟨132,3,83,8⟩]

def thresholds31_342 : List Threshold := [⟨132,20,86,16⟩,⟨133,8,84,32⟩,⟨134,27,87,8⟩,⟨134,49,89,4⟩,⟨135,13,85,16⟩,⟨136,7,84,16⟩]

def thresholds31_348 : List Threshold := [⟨136,36,88,8⟩,⟨137,19,86,16⟩]

def band31 : List Threshold :=
  thresholds31_0 ++
  thresholds31_6 ++
  thresholds31_12 ++
  thresholds31_18 ++
  thresholds31_24 ++
  thresholds31_30 ++
  thresholds31_36 ++
  thresholds31_42 ++
  thresholds31_48 ++
  thresholds31_54 ++
  thresholds31_60 ++
  thresholds31_66 ++
  thresholds31_72 ++
  thresholds31_78 ++
  thresholds31_84 ++
  thresholds31_90 ++
  thresholds31_96 ++
  thresholds31_102 ++
  thresholds31_108 ++
  thresholds31_114 ++
  thresholds31_120 ++
  thresholds31_126 ++
  thresholds31_132 ++
  thresholds31_138 ++
  thresholds31_144 ++
  thresholds31_150 ++
  thresholds31_156 ++
  thresholds31_162 ++
  thresholds31_168 ++
  thresholds31_174 ++
  thresholds31_180 ++
  thresholds31_186 ++
  thresholds31_192 ++
  thresholds31_198 ++
  thresholds31_204 ++
  thresholds31_210 ++
  thresholds31_216 ++
  thresholds31_222 ++
  thresholds31_228 ++
  thresholds31_234 ++
  thresholds31_240 ++
  thresholds31_246 ++
  thresholds31_252 ++
  thresholds31_258 ++
  thresholds31_264 ++
  thresholds31_270 ++
  thresholds31_276 ++
  thresholds31_282 ++
  thresholds31_288 ++
  thresholds31_294 ++
  thresholds31_300 ++
  thresholds31_306 ++
  thresholds31_312 ++
  thresholds31_318 ++
  thresholds31_324 ++
  thresholds31_330 ++
  thresholds31_336 ++
  thresholds31_342 ++
  thresholds31_348

end Height2307Orders
end Pack_Z6970H2307OrderData31

section Pack_Z6970H2307OrderData32

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

namespace Height2307Orders

def thresholds32_0 : List Threshold := [⟨1,3,55,32⟩,⟨1,4,63,256⟩,⟨1,5,69,2⟩,⟨1,6,73,128⟩,⟨1,7,76,512⟩,⟨1,8,79,32⟩]

def thresholds32_6 : List Threshold := [⟨1,9,81,128⟩,⟨1,10,82,512⟩,⟨1,11,84,512⟩,⟨1,12,85,512⟩,⟨1,13,86,512⟩,⟨1,14,87,512⟩]

def thresholds32_12 : List Threshold := [⟨1,15,88,512⟩,⟨1,16,89,512⟩,⟨1,17,90,64⟩,⟨1,19,91,256⟩,⟨1,21,92,256⟩,⟨1,23,93,64⟩]

def thresholds32_18 : List Threshold := [⟨1,26,94,64⟩,⟨1,30,95,128⟩,⟨1,34,96,4⟩,⟨1,41,97,64⟩,⟨1,50,98,64⟩,⟨2,3,56,32⟩]

def thresholds32_24 : List Threshold := [⟨2,10,83,32⟩,⟨3,3,57,32⟩,⟨3,4,64,512⟩,⟨4,3,58,4⟩,⟨4,4,65,128⟩,⟨4,5,70,256⟩]

def thresholds32_30 : List Threshold := [⟨4,6,74,128⟩,⟨4,7,77,128⟩,⟨4,13,87,32⟩,⟨4,14,88,2⟩,⟨4,49,98,1⟩,⟨5,12,86,64⟩]

def thresholds32_36 : List Threshold := [⟨5,29,95,4⟩,⟨5,40,97,4⟩,⟨6,3,59,512⟩,⟨6,4,66,512⟩,⟨6,5,71,128⟩,⟨6,8,80,16⟩]

def thresholds32_42 : List Threshold := [⟨7,3,60,512⟩,⟨7,6,75,64⟩,⟨7,9,82,64⟩,⟨7,11,85,64⟩,⟨7,15,89,16⟩,⟨7,20,92,16⟩]

def thresholds32_48 : List Threshold := [⟨8,3,61,512⟩,⟨8,4,67,512⟩,⟨8,7,78,128⟩,⟨8,18,91,32⟩,⟨9,3,62,256⟩,⟨9,4,68,64⟩]

def thresholds32_54 : List Threshold := [⟨9,5,72,512⟩,⟨10,3,63,64⟩,⟨10,6,76,32⟩,⟨10,10,84,64⟩,⟨10,25,94,8⟩,⟨11,4,69,128⟩]

def thresholds32_60 : List Threshold := [⟨11,5,73,128⟩,⟨11,22,93,4⟩,⟨12,3,64,512⟩,⟨12,7,79,64⟩,⟨12,8,81,128⟩,⟨12,16,90,16⟩]

def thresholds32_66 : List Threshold := [⟨13,3,65,256⟩,⟨13,4,70,128⟩,⟨13,9,83,32⟩,⟨14,3,66,32⟩,⟨14,5,74,256⟩,⟨14,6,77,128⟩]

def thresholds32_72 : List Threshold := [⟨14,33,96,4⟩,⟨15,4,71,128⟩,⟨15,12,87,16⟩,⟨16,3,67,512⟩,⟨16,5,75,16⟩,⟨16,7,80,16⟩]

def thresholds32_78 : List Threshold := [⟨16,11,86,64⟩,⟨16,13,88,32⟩,⟨17,3,68,32⟩,⟨17,4,72,64⟩,⟨17,6,78,32⟩,⟨17,8,82,64⟩]

def thresholds32_84 : List Threshold := [⟨17,10,85,8⟩,⟨18,14,89,8⟩,⟨18,28,95,8⟩,⟨18,39,97,4⟩,⟨18,48,98,4⟩,⟨19,3,69,256⟩]

def thresholds32_90 : List Threshold := [⟨19,4,73,32⟩,⟨19,5,76,64⟩,⟨19,17,91,8⟩,⟨19,19,92,16⟩,⟨20,9,84,64⟩,⟨21,3,70,512⟩]

def thresholds32_96 : List Threshold := [⟨21,6,79,64⟩,⟨21,7,81,64⟩,⟨22,3,71,64⟩,⟨22,4,74,512⟩,⟨22,5,77,64⟩,⟨22,24,94,8⟩]

def thresholds32_102 : List Threshold := [⟨23,8,83,128⟩,⟨23,15,90,16⟩,⟨23,21,93,8⟩,⟨24,3,72,256⟩,⟨24,4,75,256⟩,⟨25,5,78,32⟩]

def thresholds32_108 : List Threshold := [⟨25,6,80,128⟩,⟨25,11,87,16⟩,⟨26,3,73,256⟩,⟨26,4,76,32⟩,⟨26,7,82,128⟩,⟨26,10,86,64⟩]

def thresholds32_114 : List Threshold := [⟨26,12,88,16⟩,⟨26,32,96,2⟩,⟨27,9,85,64⟩,⟨28,3,74,512⟩,⟨28,5,79,8⟩,⟨29,4,77,256⟩]

def thresholds32_120 : List Threshold := [⟨29,6,81,128⟩,⟨29,8,84,128⟩,⟨29,13,89,32⟩,⟨29,27,95,1⟩,⟨30,3,75,256⟩,⟨30,16,91,16⟩]

def thresholds32_126 : List Threshold := [⟨30,18,92,16⟩,⟨30,38,97,1⟩,⟨30,47,98,2⟩,⟨31,7,83,128⟩,⟨32,3,76,256⟩,⟨32,4,78,512⟩]

def thresholds32_132 : List Threshold := [⟨32,5,80,128⟩,⟨33,6,82,64⟩,⟨33,14,90,32⟩,⟨33,23,94,4⟩,⟨34,3,77,64⟩,⟨34,4,79,32⟩]

def thresholds32_138 : List Threshold := [⟨34,9,86,32⟩,⟨34,10,87,32⟩,⟨34,20,93,16⟩,⟨35,5,81,32⟩,⟨35,8,85,64⟩,⟨35,11,88,16⟩]

def thresholds32_144 : List Threshold := [⟨36,7,84,64⟩,⟨37,3,78,512⟩,⟨37,4,80,32⟩,⟨37,6,83,4⟩,⟨38,12,89,64⟩,⟨38,31,96,8⟩]

def thresholds32_150 : List Threshold := [⟨39,3,79,128⟩,⟨39,5,82,128⟩,⟨39,15,91,2⟩,⟨40,4,81,8⟩,⟨40,17,92,16⟩,⟨41,7,85,4⟩]

def thresholds32_156 : List Threshold := [⟨41,8,86,16⟩,⟨41,26,95,16⟩,⟨42,3,80,256⟩,⟨42,6,84,64⟩,⟨42,9,87,64⟩,⟨42,13,90,32⟩]

def thresholds32_162 : List Threshold := [⟨42,37,97,2⟩,⟨43,5,83,128⟩,⟨43,10,88,32⟩,⟨43,46,98,4⟩,⟨44,4,82,128⟩,⟨44,19,93,16⟩]

def thresholds32_168 : List Threshold := [⟨44,22,94,16⟩,⟨45,3,81,256⟩,⟨46,11,89,64⟩,⟨47,4,83,8⟩,⟨47,5,84,64⟩,⟨47,6,85,64⟩]

def thresholds32_174 : List Threshold := [⟨47,7,86,32⟩,⟨48,3,82,128⟩,⟨48,8,87,32⟩,⟨48,14,91,16⟩,⟨49,16,92,16⟩,⟨49,30,96,8⟩]

def thresholds32_180 : List Threshold := [⟨50,9,88,64⟩,⟨50,12,90,32⟩,⟨51,3,83,16⟩,⟨51,4,84,16⟩,⟨51,25,95,8⟩,⟨52,5,85,128⟩]

def thresholds32_186 : List Threshold := [⟨52,6,86,32⟩,⟨52,10,89,16⟩,⟨53,7,87,16⟩,⟨53,18,93,16⟩,⟨53,21,94,4⟩,⟨53,36,97,1⟩]

def thresholds32_192 : List Threshold := [⟨54,45,98,2⟩,⟨55,3,84,32⟩,⟨55,8,88,16⟩,⟨56,4,85,128⟩,⟨56,11,90,8⟩,⟨56,13,91,32⟩]

def thresholds32_198 : List Threshold := [⟨57,5,86,128⟩,⟨57,15,92,32⟩,⟨58,6,87,64⟩,⟨58,9,89,32⟩,⟨59,3,85,16⟩,⟨59,29,96,4⟩]

def thresholds32_204 : List Threshold := [⟨60,7,88,32⟩,⟨61,4,86,128⟩,⟨61,17,93,8⟩,⟨61,24,95,16⟩,⟨62,5,87,32⟩,⟨62,10,90,16⟩]

def thresholds32_210 : List Threshold := [⟨62,12,91,16⟩,⟨62,20,94,8⟩,⟨63,8,89,32⟩,⟨64,3,86,64⟩,⟨64,6,88,16⟩,⟨64,14,92,16⟩]

def thresholds32_216 : List Threshold := [⟨64,35,97,4⟩,⟨65,44,98,1⟩,⟨66,4,87,64⟩,⟨67,7,89,2⟩,⟨67,9,90,16⟩,⟨68,5,88,16⟩]

def thresholds32_222 : List Threshold := [⟨68,11,91,32⟩,⟨68,16,93,1⟩,⟨69,3,87,16⟩,⟨69,23,95,2⟩,⟨69,28,96,8⟩,⟨70,13,92,16⟩]

def thresholds32_228 : List Threshold := [⟨70,19,94,8⟩,⟨71,6,89,1⟩,⟨72,4,88,64⟩,⟨72,8,90,64⟩,⟨73,10,91,32⟩,⟨74,34,97,2⟩]

def thresholds32_234 : List Threshold := [⟨75,3,88,32⟩,⟨75,5,89,32⟩,⟨75,15,93,16⟩,⟨76,7,90,64⟩,⟨76,12,92,32⟩,⟨76,43,98,2⟩]

def thresholds32_240 : List Threshold := [⟨77,9,91,8⟩,⟨77,18,94,8⟩,⟨78,22,95,16⟩,⟨78,27,96,8⟩,⟨79,4,89,64⟩,⟨80,6,90,64⟩]

def thresholds32_246 : List Threshold := [⟨80,11,92,2⟩,⟨81,14,93,32⟩,⟨82,3,89,64⟩,⟨82,8,91,64⟩,⟨83,5,90,32⟩,⟨84,17,94,16⟩]

def thresholds32_252 : List Threshold := [⟨84,33,97,8⟩,⟨85,7,91,8⟩,⟨85,10,92,32⟩,⟨85,21,95,8⟩,⟨86,4,90,4⟩,⟨86,13,93,32⟩]

def thresholds32_258 : List Threshold := [⟨86,26,96,4⟩,⟨86,42,98,1⟩,⟨89,6,91,32⟩,⟨89,9,92,16⟩,⟨89,16,94,4⟩,⟨90,3,90,64⟩]

def thresholds32_264 : List Threshold := [⟨91,12,93,32⟩,⟨92,5,91,8⟩,⟨92,20,95,16⟩,⟨93,8,92,32⟩,⟨93,32,97,8⟩,⟨94,25,96,8⟩]

def thresholds32_270 : List Threshold := [⟨95,11,93,32⟩,⟨95,15,94,32⟩,⟨96,4,91,64⟩,⟨96,7,92,2⟩,⟨96,41,98,2⟩,⟨98,19,95,16⟩]

def thresholds32_276 : List Threshold := [⟨99,3,91,64⟩,⟨99,10,93,32⟩,⟨99,14,94,4⟩,⟨100,6,92,32⟩,⟨101,24,96,8⟩,⟨101,31,97,4⟩]

def thresholds32_282 : List Threshold := [⟨103,5,92,16⟩,⟨103,9,93,32⟩,⟨103,18,95,8⟩,⟨104,13,94,16⟩,⟨106,4,92,16⟩,⟨106,8,93,8⟩]

def thresholds32_288 : List Threshold := [⟨106,40,98,8⟩,⟨107,23,96,2⟩,⟨108,12,94,16⟩,⟨108,17,95,8⟩,⟨109,3,92,16⟩,⟨109,30,97,8⟩]

def thresholds32_294 : List Threshold := [⟨110,7,93,32⟩,⟨112,11,94,16⟩,⟨113,6,93,32⟩,⟨113,16,95,16⟩,⟨113,22,96,4⟩,⟨114,39,98,2⟩]

def thresholds32_300 : List Threshold := [⟨116,5,93,16⟩,⟨116,10,94,32⟩,⟨116,29,97,8⟩,⟨117,15,95,8⟩,⟨117,53,99,1⟩,⟨119,4,93,16⟩]

def thresholds32_306 : List Threshold := [⟨119,9,94,16⟩,⟨119,21,96,16⟩,⟨121,14,95,4⟩,⟨122,3,93,32⟩,⟨122,8,94,2⟩,⟨123,28,97,8⟩]

def thresholds32_312 : List Threshold := [⟨123,38,98,8⟩,⟨124,20,96,16⟩,⟨125,13,95,8⟩,⟨126,7,94,32⟩,⟨127,52,99,2⟩,⟨128,19,96,2⟩]

def thresholds32_318 : List Threshold := [⟨129,6,94,32⟩,⟨129,12,95,16⟩,⟨129,27,97,8⟩,⟨130,37,98,1⟩,⟨132,5,94,32⟩,⟨133,11,95,32⟩]

def thresholds32_324 : List Threshold := [⟨133,18,96,16⟩,⟨134,26,97,2⟩]

def band32 : List Threshold :=
  thresholds32_0 ++
  thresholds32_6 ++
  thresholds32_12 ++
  thresholds32_18 ++
  thresholds32_24 ++
  thresholds32_30 ++
  thresholds32_36 ++
  thresholds32_42 ++
  thresholds32_48 ++
  thresholds32_54 ++
  thresholds32_60 ++
  thresholds32_66 ++
  thresholds32_72 ++
  thresholds32_78 ++
  thresholds32_84 ++
  thresholds32_90 ++
  thresholds32_96 ++
  thresholds32_102 ++
  thresholds32_108 ++
  thresholds32_114 ++
  thresholds32_120 ++
  thresholds32_126 ++
  thresholds32_132 ++
  thresholds32_138 ++
  thresholds32_144 ++
  thresholds32_150 ++
  thresholds32_156 ++
  thresholds32_162 ++
  thresholds32_168 ++
  thresholds32_174 ++
  thresholds32_180 ++
  thresholds32_186 ++
  thresholds32_192 ++
  thresholds32_198 ++
  thresholds32_204 ++
  thresholds32_210 ++
  thresholds32_216 ++
  thresholds32_222 ++
  thresholds32_228 ++
  thresholds32_234 ++
  thresholds32_240 ++
  thresholds32_246 ++
  thresholds32_252 ++
  thresholds32_258 ++
  thresholds32_264 ++
  thresholds32_270 ++
  thresholds32_276 ++
  thresholds32_282 ++
  thresholds32_288 ++
  thresholds32_294 ++
  thresholds32_300 ++
  thresholds32_306 ++
  thresholds32_312 ++
  thresholds32_318 ++
  thresholds32_324

end Height2307Orders
end Pack_Z6970H2307OrderData32

section Pack_Z6970H2307OrderData33

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

namespace Height2307Orders

def thresholds33_0 : List Threshold := [⟨1,3,68,512⟩,⟨1,4,76,16⟩,⟨1,5,81,128⟩,⟨1,6,85,64⟩,⟨1,7,88,32⟩,⟨1,8,90,512⟩]

def thresholds33_6 : List Threshold := [⟨1,9,92,512⟩,⟨1,10,94,16⟩,⟨1,11,95,512⟩,⟨1,12,96,512⟩,⟨1,13,97,512⟩,⟨1,14,98,512⟩]

def thresholds33_12 : List Threshold := [⟨1,15,99,256⟩,⟨1,16,100,16⟩,⟨1,18,101,128⟩,⟨1,20,102,128⟩,⟨1,22,103,32⟩,⟨1,25,104,64⟩]

def thresholds33_18 : List Threshold := [⟨1,29,105,128⟩,⟨1,34,106,64⟩,⟨1,40,107,16⟩,⟨1,50,108,32⟩,⟨2,3,69,256⟩,⟨3,3,70,256⟩]

def thresholds33_24 : List Threshold := [⟨3,4,77,128⟩,⟨3,5,82,64⟩,⟨3,33,106,2⟩,⟨4,3,71,256⟩,⟨4,6,86,16⟩,⟨4,8,91,32⟩]

def thresholds33_30 : List Threshold := [⟨4,49,108,4⟩,⟨5,3,72,64⟩,⟨5,4,78,256⟩,⟨5,7,89,32⟩,⟨5,9,93,16⟩,⟨6,3,73,16⟩]

def thresholds33_36 : List Threshold := [⟨6,5,83,256⟩,⟨6,12,97,32⟩,⟨6,13,98,16⟩,⟨6,28,105,8⟩,⟨7,4,79,512⟩,⟨7,11,96,32⟩]

def thresholds33_42 : List Threshold := [⟨7,19,102,8⟩,⟨8,3,74,512⟩,⟨8,4,80,32⟩,⟨8,5,84,64⟩,⟨8,6,87,128⟩,⟨8,14,99,16⟩]

def thresholds33_48 : List Threshold := [⟨8,17,101,16⟩,⟨9,3,75,256⟩,⟨9,10,95,32⟩,⟨10,3,76,64⟩,⟨10,4,81,64⟩,⟨10,7,90,128⟩]

def thresholds33_54 : List Threshold := [⟨10,8,92,64⟩,⟨10,24,104,8⟩,⟨10,39,107,2⟩,⟨11,5,85,128⟩,⟨11,6,88,64⟩,⟨11,21,103,8⟩]

def thresholds33_60 : List Threshold := [⟨12,3,77,512⟩,⟨12,4,82,64⟩,⟨12,9,94,64⟩,⟨12,15,100,8⟩,⟨13,3,78,128⟩,⟨14,4,83,32⟩]

def thresholds33_66 : List Threshold := [⟨14,5,86,256⟩,⟨14,7,91,32⟩,⟨15,3,79,512⟩,⟨15,6,89,128⟩,⟨15,8,93,32⟩,⟨15,32,106,1⟩]

def thresholds33_72 : List Threshold := [⟨16,3,80,128⟩,⟨16,4,84,4⟩,⟨16,5,87,16⟩,⟨16,11,97,16⟩,⟨16,48,108,1⟩,⟨17,10,96,32⟩]

def thresholds33_78 : List Threshold := [⟨17,12,98,32⟩,⟨18,3,81,512⟩,⟨18,6,90,4⟩,⟨18,18,102,2⟩,⟨18,27,105,8⟩,⟨19,3,82,16⟩]

def thresholds33_84 : List Threshold := [⟨19,4,85,256⟩,⟨19,5,88,16⟩,⟨19,7,92,64⟩,⟨19,9,95,64⟩,⟨19,13,99,32⟩,⟨19,16,101,16⟩]

def thresholds33_90 : List Threshold := [⟨21,3,83,128⟩,⟨21,4,86,128⟩,⟨21,8,94,32⟩,⟨21,23,104,4⟩,⟨22,6,91,16⟩,⟨22,20,103,4⟩]

def thresholds33_96 : List Threshold := [⟨22,38,107,1⟩,⟨23,3,84,256⟩,⟨23,5,89,256⟩,⟨23,14,100,32⟩,⟨24,4,87,256⟩,⟨24,7,93,64⟩]

def thresholds33_102 : List Threshold := [⟨25,3,85,256⟩,⟨25,10,97,1⟩,⟨26,4,88,128⟩,⟨26,5,90,128⟩,⟨26,6,92,2⟩,⟨26,9,96,32⟩]

def thresholds33_108 : List Threshold := [⟨26,11,98,16⟩,⟨27,3,86,256⟩,⟨27,8,95,32⟩,⟨27,31,106,4⟩,⟨28,12,99,16⟩,⟨29,3,87,128⟩]

def thresholds33_114 : List Threshold := [⟨29,4,89,256⟩,⟨29,5,91,64⟩,⟨29,7,94,64⟩,⟨29,15,101,16⟩,⟨29,17,102,16⟩,⟨29,26,105,8⟩]

def thresholds33_120 : List Threshold := [⟨29,47,108,4⟩,⟨31,3,88,64⟩,⟨31,6,93,128⟩,⟨32,4,90,256⟩,⟨32,13,100,16⟩,⟨32,22,104,8⟩]

def thresholds33_126 : List Threshold := [⟨33,5,92,128⟩,⟨33,9,97,2⟩,⟨33,19,103,16⟩,⟨34,3,89,256⟩,⟨34,7,95,32⟩,⟨34,8,96,64⟩]

def thresholds33_132 : List Threshold := [⟨34,10,98,8⟩,⟨34,37,107,4⟩,⟨35,4,91,256⟩,⟨35,6,94,32⟩,⟨36,3,90,64⟩,⟨36,5,93,4⟩]

def thresholds33_138 : List Threshold := [⟨36,11,99,2⟩,⟨38,4,92,128⟩,⟨38,14,101,16⟩,⟨38,16,102,8⟩,⟨38,30,106,4⟩,⟨39,3,91,128⟩]

def thresholds33_144 : List Threshold := [⟨39,25,105,1⟩,⟨40,5,94,4⟩,⟨40,6,95,64⟩,⟨40,7,96,64⟩,⟨40,8,97,16⟩,⟨40,12,100,16⟩]

def thresholds33_150 : List Threshold := [⟨40,46,108,1⟩,⟨41,4,93,64⟩,⟨41,9,98,8⟩,⟨42,3,92,128⟩,⟨42,18,103,8⟩,⟨42,21,104,8⟩]

def thresholds33_156 : List Threshold := [⟨44,10,99,32⟩,⟨45,3,93,64⟩,⟨45,4,94,64⟩,⟨45,5,95,64⟩,⟨45,6,96,32⟩,⟨45,36,107,2⟩]

def thresholds33_162 : List Threshold := [⟨46,7,97,64⟩,⟨46,13,101,16⟩,⟨47,8,98,16⟩,⟨47,11,100,8⟩,⟨47,15,102,32⟩,⟨49,3,94,128⟩]

def thresholds33_168 : List Threshold := [⟨49,4,95,64⟩,⟨49,24,105,4⟩,⟨49,29,106,8⟩,⟨50,5,96,128⟩,⟨50,9,99,64⟩,⟨50,17,103,1⟩]

def thresholds33_174 : List Threshold := [⟨51,6,97,64⟩,⟨51,20,104,8⟩,⟨52,7,98,16⟩,⟨52,45,108,4⟩,⟨53,3,95,128⟩,⟨53,4,96,4⟩]

def thresholds33_180 : List Threshold := [⟨53,10,100,4⟩,⟨53,12,101,32⟩,⟨54,14,102,16⟩,⟨55,5,97,64⟩,⟨55,8,99,32⟩,⟨56,35,107,4⟩]

def thresholds33_186 : List Threshold := [⟨57,3,96,64⟩,⟨57,6,98,64⟩,⟨58,16,103,8⟩,⟨58,23,105,4⟩,⟨58,28,106,2⟩,⟨59,4,97,128⟩]

def thresholds33_192 : List Threshold := [⟨59,7,99,8⟩,⟨59,9,100,64⟩,⟨59,11,101,32⟩,⟨59,19,104,4⟩,⟨60,13,102,2⟩,⟨61,5,98,64⟩]

def thresholds33_198 : List Threshold := [⟨62,3,97,64⟩,⟨63,6,99,2⟩,⟨63,8,100,16⟩,⟨63,44,108,4⟩,⟨64,4,98,32⟩,⟨64,10,101,32⟩]

def thresholds33_204 : List Threshold := [⟨65,15,103,16⟩,⟨66,12,102,16⟩,⟨66,34,107,8⟩,⟨67,3,98,4⟩,⟨67,5,99,16⟩,⟨67,7,100,4⟩]

def thresholds33_210 : List Threshold := [⟨67,18,104,16⟩,⟨67,22,105,16⟩,⟨67,27,106,2⟩,⟨69,9,101,64⟩,⟨71,4,99,64⟩,⟨71,6,100,16⟩]

def thresholds33_216 : List Threshold := [⟨71,11,102,16⟩,⟨71,14,103,16⟩,⟨73,8,101,32⟩,⟨73,17,104,4⟩,⟨73,43,108,2⟩,⟨74,3,99,64⟩]

def thresholds33_222 : List Threshold := [⟨74,21,105,4⟩,⟨75,5,100,64⟩,⟨75,33,107,4⟩,⟨76,10,102,32⟩,⟨76,13,103,16⟩,⟨76,26,106,8⟩]

def thresholds33_228 : List Threshold := [⟨77,7,101,64⟩,⟨78,4,100,32⟩,⟨79,16,104,8⟩,⟨80,6,101,16⟩,⟨80,9,102,32⟩,⟨81,3,100,32⟩]

def thresholds33_234 : List Threshold := [⟨81,12,103,16⟩,⟨81,20,105,8⟩,⟨83,5,101,4⟩,⟨83,42,108,4⟩,⟨84,8,102,32⟩,⟨84,25,106,8⟩]

def thresholds33_240 : List Threshold := [⟨84,32,107,4⟩,⟨85,11,103,8⟩,⟨85,15,104,32⟩,⟨87,4,101,64⟩,⟨87,7,102,16⟩,⟨87,19,105,4⟩]

def thresholds33_246 : List Threshold := [⟨89,10,103,8⟩,⟨89,14,104,4⟩,⟨90,3,101,64⟩,⟨91,6,102,32⟩,⟨91,24,106,8⟩,⟨92,31,107,4⟩]

def thresholds33_252 : List Threshold := [⟨92,41,108,2⟩,⟨93,9,103,16⟩,⟨93,18,105,16⟩,⟨94,5,102,32⟩,⟨94,13,104,16⟩,⟨97,4,102,32⟩]

def thresholds33_258 : List Threshold := [⟨97,8,103,32⟩,⟨97,23,106,4⟩,⟨98,12,104,16⟩,⟨98,17,105,8⟩,⟨100,3,102,32⟩,⟨100,7,103,16⟩]

def thresholds33_264 : List Threshold := [⟨100,30,107,8⟩,⟨101,40,108,2⟩,⟨102,11,104,16⟩,⟨103,6,103,16⟩,⟨103,16,105,16⟩,⟨103,22,106,8⟩]

def thresholds33_270 : List Threshold := [⟨105,10,104,2⟩,⟨106,5,103,16⟩,⟨107,15,105,8⟩,⟨107,29,107,4⟩,⟨108,21,106,1⟩,⟨109,4,103,16⟩]

def thresholds33_276 : List Threshold := [⟨109,9,104,16⟩,⟨110,39,108,4⟩,⟨111,14,105,8⟩,⟨112,3,103,16⟩,⟨112,8,104,8⟩,⟨113,28,107,1⟩]

def thresholds33_282 : List Threshold := [⟨114,20,106,16⟩,⟨115,7,104,4⟩,⟨115,13,105,16⟩,⟨118,6,104,2⟩,⟨118,19,106,4⟩,⟨118,38,108,4⟩]

def thresholds33_288 : List Threshold := [⟨119,12,105,16⟩,⟨120,27,107,8⟩,⟨121,5,104,4⟩,⟨122,11,105,8⟩,⟨123,18,106,16⟩,⟨124,4,104,8⟩]

def thresholds33_294 : List Threshold := [⟨125,10,105,1⟩,⟨125,26,107,4⟩,⟨125,37,108,4⟩,⟨125,53,109,1⟩,⟨127,3,104,16⟩,⟨127,17,106,16⟩]

def thresholds33_300 : List Threshold := [⟨129,9,105,16⟩,⟨130,25,107,2⟩,⟨131,16,106,16⟩,⟨132,8,105,16⟩,⟨132,36,108,2⟩]

def band33 : List Threshold :=
  thresholds33_0 ++
  thresholds33_6 ++
  thresholds33_12 ++
  thresholds33_18 ++
  thresholds33_24 ++
  thresholds33_30 ++
  thresholds33_36 ++
  thresholds33_42 ++
  thresholds33_48 ++
  thresholds33_54 ++
  thresholds33_60 ++
  thresholds33_66 ++
  thresholds33_72 ++
  thresholds33_78 ++
  thresholds33_84 ++
  thresholds33_90 ++
  thresholds33_96 ++
  thresholds33_102 ++
  thresholds33_108 ++
  thresholds33_114 ++
  thresholds33_120 ++
  thresholds33_126 ++
  thresholds33_132 ++
  thresholds33_138 ++
  thresholds33_144 ++
  thresholds33_150 ++
  thresholds33_156 ++
  thresholds33_162 ++
  thresholds33_168 ++
  thresholds33_174 ++
  thresholds33_180 ++
  thresholds33_186 ++
  thresholds33_192 ++
  thresholds33_198 ++
  thresholds33_204 ++
  thresholds33_210 ++
  thresholds33_216 ++
  thresholds33_222 ++
  thresholds33_228 ++
  thresholds33_234 ++
  thresholds33_240 ++
  thresholds33_246 ++
  thresholds33_252 ++
  thresholds33_258 ++
  thresholds33_264 ++
  thresholds33_270 ++
  thresholds33_276 ++
  thresholds33_282 ++
  thresholds33_288 ++
  thresholds33_294 ++
  thresholds33_300

end Height2307Orders
end Pack_Z6970H2307OrderData33

section Pack_Z6970H2307OrderData34

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

namespace Height2307Orders

def thresholds34_0 : List Threshold := [⟨1,3,77,512⟩,⟨1,4,85,8⟩,⟨1,5,89,512⟩,⟨1,6,93,512⟩,⟨1,7,96,256⟩,⟨1,8,98,512⟩]

def thresholds34_6 : List Threshold := [⟨1,9,100,256⟩,⟨1,10,101,512⟩,⟨1,11,103,128⟩,⟨1,12,104,256⟩,⟨1,13,105,256⟩,⟨1,14,106,64⟩]

def thresholds34_12 : List Threshold := [⟨1,16,107,512⟩,⟨1,17,108,128⟩,⟨1,19,109,128⟩,⟨1,21,110,32⟩,⟨1,24,111,64⟩,⟨1,28,112,128⟩]

def thresholds34_18 : List Threshold := [⟨1,32,113,16⟩,⟨1,39,114,32⟩,⟨1,48,115,16⟩,⟨2,3,78,512⟩,⟨2,5,90,128⟩,⟨2,10,102,32⟩]

def thresholds34_24 : List Threshold := [⟨3,3,79,512⟩,⟨3,4,86,64⟩,⟨3,6,94,64⟩,⟨3,15,107,32⟩,⟨3,27,112,4⟩,⟨4,3,80,512⟩]

def thresholds34_30 : List Threshold := [⟨4,5,91,64⟩,⟨4,7,97,16⟩,⟨4,8,99,64⟩,⟨4,38,114,1⟩,⟨5,3,81,256⟩,⟨5,4,87,128⟩]

def thresholds34_36 : List Threshold := [⟨5,9,101,8⟩,⟨6,3,82,128⟩,⟨6,6,95,16⟩,⟨7,3,83,32⟩,⟨7,4,88,256⟩,⟨7,5,92,128⟩]

def thresholds34_42 : List Threshold := [⟨7,18,109,4⟩,⟨8,23,111,4⟩,⟨9,3,84,512⟩,⟨9,4,89,256⟩,⟨9,5,93,16⟩,⟨9,7,98,64⟩]

def thresholds34_48 : List Threshold := [⟨9,8,100,16⟩,⟨9,11,104,32⟩,⟨9,12,105,32⟩,⟨9,16,108,16⟩,⟨10,3,85,128⟩,⟨10,6,96,64⟩]

def thresholds34_54 : List Threshold := [⟨10,10,103,32⟩,⟨10,13,106,16⟩,⟨10,20,110,4⟩,⟨10,47,115,4⟩,⟨11,4,90,256⟩,⟨11,31,113,2⟩]

def thresholds34_60 : List Threshold := [⟨12,3,86,512⟩,⟨12,5,94,32⟩,⟨12,9,102,16⟩,⟨13,3,87,128⟩,⟨13,4,91,128⟩,⟨13,7,99,8⟩]

def thresholds34_66 : List Threshold := [⟨13,14,107,1⟩,⟨14,6,97,128⟩,⟨15,3,88,512⟩,⟨15,4,92,128⟩,⟨15,5,95,64⟩,⟨15,8,101,32⟩]

def thresholds34_72 : List Threshold := [⟨15,26,112,8⟩,⟨16,3,89,64⟩,⟨17,4,93,32⟩,⟨17,6,98,2⟩,⟨17,37,114,4⟩,⟨18,3,90,256⟩]

def thresholds34_78 : List Threshold := [⟨18,5,96,32⟩,⟨18,7,100,16⟩,⟨18,10,104,4⟩,⟨18,17,109,8⟩,⟨19,9,103,8⟩,⟨19,11,105,32⟩]

def thresholds34_84 : List Threshold := [⟨19,15,108,4⟩,⟨19,22,111,2⟩,⟨20,3,91,256⟩,⟨20,4,94,256⟩,⟨20,12,106,16⟩,⟨21,3,92,4⟩]

def thresholds34_90 : List Threshold := [⟨21,5,97,16⟩,⟨21,8,102,32⟩,⟨21,19,110,4⟩,⟨22,4,95,64⟩,⟨22,6,99,128⟩,⟨22,46,115,2⟩]

def thresholds34_96 : List Threshold := [⟨23,3,93,16⟩,⟨23,7,101,16⟩,⟨23,13,107,4⟩,⟨23,30,113,4⟩,⟨25,3,94,8⟩,⟨25,4,96,128⟩]

def thresholds34_102 : List Threshold := [⟨25,5,98,128⟩,⟨26,6,100,64⟩,⟨26,25,112,8⟩,⟨27,4,97,4⟩,⟨27,8,103,2⟩,⟨27,9,104,32⟩]

def thresholds34_108 : List Threshold := [⟨27,10,105,8⟩,⟨28,3,95,256⟩,⟨28,5,99,32⟩,⟨28,16,109,8⟩,⟨28,36,114,2⟩,⟨29,7,102,64⟩]

def thresholds34_114 : List Threshold := [⟨29,11,106,16⟩,⟨29,14,108,16⟩,⟨30,3,96,128⟩,⟨30,4,98,16⟩,⟨30,6,101,32⟩,⟨30,21,111,8⟩]

def thresholds34_120 : List Threshold := [⟨31,18,110,8⟩,⟨32,3,97,32⟩,⟨32,5,100,64⟩,⟨32,12,107,8⟩,⟨33,4,99,8⟩,⟨34,7,103,16⟩]

def thresholds34_126 : List Threshold := [⟨34,8,104,16⟩,⟨34,29,113,8⟩,⟨34,45,115,4⟩,⟨35,3,98,128⟩,⟨35,6,102,64⟩,⟨35,9,105,32⟩]

def thresholds34_132 : List Threshold := [⟨36,5,101,64⟩,⟨36,24,112,4⟩,⟨37,4,100,128⟩,⟨37,10,106,32⟩,⟨37,13,108,4⟩,⟨37,15,109,8⟩]

def thresholds34_138 : List Threshold := [⟨38,3,99,128⟩,⟨39,20,111,2⟩,⟨39,35,114,2⟩,⟨40,4,101,16⟩,⟨40,5,102,64⟩,⟨40,6,103,64⟩]

def thresholds34_144 : List Threshold := [⟨40,7,104,16⟩,⟨40,11,107,32⟩,⟨40,17,110,4⟩,⟨41,3,100,128⟩,⟨41,8,105,16⟩,⟨43,9,106,16⟩]

def thresholds34_150 : List Threshold := [⟨44,3,101,32⟩,⟨44,4,102,32⟩,⟨44,5,103,4⟩,⟨44,28,113,4⟩,⟨45,6,104,32⟩,⟨45,12,108,16⟩]

def thresholds34_156 : List Threshold := [⟨45,14,109,8⟩,⟨45,44,115,2⟩,⟨46,7,105,4⟩,⟨46,10,107,4⟩,⟨46,23,112,8⟩,⟨48,3,102,64⟩]

def thresholds34_162 : List Threshold := [⟨48,4,103,2⟩,⟨48,16,110,2⟩,⟨48,19,111,4⟩,⟨49,5,104,4⟩,⟨49,8,106,64⟩,⟨50,34,114,4⟩]

def thresholds34_168 : List Threshold := [⟨51,6,105,32⟩,⟨51,11,108,8⟩,⟨52,3,103,32⟩,⟨52,9,107,32⟩,⟨52,13,109,8⟩,⟨53,4,104,16⟩]

def thresholds34_174 : List Threshold := [⟨53,7,106,8⟩,⟨54,27,113,8⟩,⟨55,5,105,32⟩,⟨55,22,112,8⟩,⟨56,15,110,16⟩,⟨56,18,111,4⟩]

def thresholds34_180 : List Threshold := [⟨56,43,115,4⟩,⟨57,3,104,64⟩,⟨57,8,107,32⟩,⟨57,10,108,32⟩,⟨58,6,106,64⟩,⟨58,12,109,8⟩]

def thresholds34_186 : List Threshold := [⟨59,4,105,64⟩,⟨60,33,114,4⟩,⟨61,5,106,16⟩,⟨61,7,107,16⟩,⟨62,3,105,32⟩,⟨62,9,108,32⟩]

def thresholds34_192 : List Threshold := [⟨62,14,110,8⟩,⟨62,26,113,1⟩,⟨63,17,111,2⟩,⟨63,21,112,8⟩,⟨64,11,109,32⟩,⟨65,4,106,64⟩]

def thresholds34_198 : List Threshold := [⟨65,6,107,32⟩,⟨66,8,108,32⟩,⟨66,42,115,2⟩,⟨68,3,106,32⟩,⟨68,5,107,2⟩,⟨68,10,109,8⟩]

def thresholds34_204 : List Threshold := [⟨68,13,110,16⟩,⟨69,32,114,4⟩,⟨70,7,108,32⟩,⟨70,16,111,16⟩,⟨70,20,112,4⟩,⟨71,25,113,8⟩]

def thresholds34_210 : List Threshold := [⟨72,4,107,32⟩,⟨72,9,109,1⟩,⟨73,6,108,4⟩,⟨73,12,110,16⟩,⟨75,3,107,32⟩,⟨75,15,111,2⟩]

def thresholds34_216 : List Threshold := [⟨76,8,109,4⟩,⟨76,41,115,4⟩,⟨77,5,108,32⟩,⟨77,11,110,8⟩,⟨77,19,112,8⟩,⟨78,24,113,2⟩]

def thresholds34_222 : List Threshold := [⟨78,31,114,4⟩,⟨80,4,108,32⟩,⟨80,7,109,16⟩,⟨80,14,111,1⟩,⟨81,10,110,4⟩,⟨83,3,108,32⟩]

def thresholds34_228 : List Threshold := [⟨83,6,109,4⟩,⟨83,18,112,16⟩,⟨85,9,110,8⟩,⟨85,13,111,8⟩,⟨85,23,113,2⟩,⟨85,40,115,2⟩]

def thresholds34_234 : List Threshold := [⟨86,30,114,4⟩,⟨87,5,109,32⟩,⟨88,17,112,8⟩,⟨89,8,110,16⟩,⟨89,12,111,4⟩,⟨90,4,109,32⟩]

def thresholds34_240 : List Threshold := [⟨92,7,110,8⟩,⟨92,22,113,8⟩,⟨93,3,109,32⟩,⟨93,11,111,4⟩,⟨93,16,112,8⟩,⟨93,29,114,1⟩]

def thresholds34_246 : List Threshold := [⟨94,39,115,4⟩,⟨95,6,110,4⟩,⟨97,10,111,16⟩,⟨97,15,112,2⟩,⟨97,21,113,1⟩,⟨98,5,110,4⟩]

def thresholds34_252 : List Threshold := [⟨100,9,111,1⟩,⟨100,28,114,1⟩,⟨101,4,110,4⟩,⟨102,14,112,16⟩,⟨102,38,115,2⟩,⟨103,20,113,8⟩]

def thresholds34_258 : List Threshold := [⟨104,3,110,16⟩,⟨104,8,111,16⟩,⟨106,13,112,16⟩,⟨107,7,111,16⟩,⟨107,27,114,4⟩,⟨108,19,113,8⟩]

def thresholds34_264 : List Threshold := [⟨109,12,112,4⟩,⟨109,53,116,2⟩,⟨110,6,111,16⟩,⟨110,37,115,2⟩,⟨112,18,113,4⟩,⟨113,5,111,16⟩]

def thresholds34_270 : List Threshold := [⟨113,11,112,16⟩,⟨113,26,114,4⟩,⟨116,4,111,16⟩,⟨116,10,112,4⟩,⟨116,17,113,2⟩,⟨118,3,111,2⟩]

def thresholds34_276 : List Threshold := [⟨118,25,114,2⟩,⟨118,36,115,4⟩,⟨118,52,116,2⟩,⟨119,9,112,1⟩,⟨120,16,113,2⟩,⟨123,8,112,16⟩]

def thresholds34_282 : List Threshold := [⟨124,15,113,4⟩,⟨124,24,114,8⟩,⟨125,35,115,4⟩,⟨126,7,112,16⟩,⟨127,51,116,2⟩,⟨128,6,112,2⟩]

def thresholds34_288 : List Threshold := [⟨128,14,113,8⟩,⟨128,23,114,2⟩,⟨131,5,112,4⟩,⟨131,13,113,2⟩,⟨131,34,115,2⟩]

def band34 : List Threshold :=
  thresholds34_0 ++
  thresholds34_6 ++
  thresholds34_12 ++
  thresholds34_18 ++
  thresholds34_24 ++
  thresholds34_30 ++
  thresholds34_36 ++
  thresholds34_42 ++
  thresholds34_48 ++
  thresholds34_54 ++
  thresholds34_60 ++
  thresholds34_66 ++
  thresholds34_72 ++
  thresholds34_78 ++
  thresholds34_84 ++
  thresholds34_90 ++
  thresholds34_96 ++
  thresholds34_102 ++
  thresholds34_108 ++
  thresholds34_114 ++
  thresholds34_120 ++
  thresholds34_126 ++
  thresholds34_132 ++
  thresholds34_138 ++
  thresholds34_144 ++
  thresholds34_150 ++
  thresholds34_156 ++
  thresholds34_162 ++
  thresholds34_168 ++
  thresholds34_174 ++
  thresholds34_180 ++
  thresholds34_186 ++
  thresholds34_192 ++
  thresholds34_198 ++
  thresholds34_204 ++
  thresholds34_210 ++
  thresholds34_216 ++
  thresholds34_222 ++
  thresholds34_228 ++
  thresholds34_234 ++
  thresholds34_240 ++
  thresholds34_246 ++
  thresholds34_252 ++
  thresholds34_258 ++
  thresholds34_264 ++
  thresholds34_270 ++
  thresholds34_276 ++
  thresholds34_282 ++
  thresholds34_288

end Height2307Orders
end Pack_Z6970H2307OrderData34

end Merged_Bundle6970_18af1e93c2c85f1a

-- merged module Bundle6970_be63a5e74efda8da
section Merged_Bundle6970_be63a5e74efda8da

section Pack_Z6970H2307OrderData35

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

namespace Height2307Orders

def thresholds35_0 : List Threshold := [⟨1,3,91,64⟩,⟨1,4,97,256⟩,⟨1,5,102,32⟩,⟨1,6,105,128⟩,⟨1,7,107,512⟩,⟨1,8,110,8⟩]

def thresholds35_6 : List Threshold := [⟨1,9,111,512⟩,⟨1,10,113,32⟩,⟨1,11,114,128⟩,⟨1,12,115,128⟩,⟨1,13,116,64⟩,⟨1,15,117,512⟩]

def thresholds35_12 : List Threshold := [⟨1,16,118,128⟩,⟨1,18,119,128⟩,⟨1,20,120,64⟩,⟨1,23,121,64⟩,⟨1,26,122,16⟩,⟨1,31,123,32⟩]

def thresholds35_18 : List Threshold := [⟨1,37,124,4⟩,⟨1,47,125,8⟩,⟨2,3,92,16⟩,⟨2,4,98,64⟩,⟨2,7,108,64⟩,⟨2,14,117,16⟩]

def thresholds35_24 : List Threshold := [⟨4,3,93,256⟩,⟨4,4,99,64⟩,⟨4,5,103,64⟩,⟨4,6,106,64⟩,⟨4,9,112,32⟩,⟨4,22,121,4⟩]

def thresholds35_30 : List Threshold := [⟨5,3,94,256⟩,⟨5,17,119,8⟩,⟨6,3,95,64⟩,⟨6,4,100,64⟩,⟨6,7,109,16⟩,⟨6,30,123,2⟩]

def thresholds35_36 : List Threshold := [⟨7,5,104,128⟩,⟨7,6,107,16⟩,⟨7,8,111,16⟩,⟨7,15,118,8⟩,⟨7,19,120,4⟩,⟨8,3,96,256⟩]

def thresholds35_42 : List Threshold := [⟨8,4,101,64⟩,⟨9,3,97,128⟩,⟨9,5,105,8⟩,⟨9,10,114,16⟩,⟨9,11,115,32⟩,⟨9,46,125,2⟩]

def thresholds35_48 : List Threshold := [⟨10,3,98,8⟩,⟨10,4,102,64⟩,⟨10,12,116,32⟩,⟨10,25,122,4⟩,⟨11,6,108,32⟩,⟨11,7,110,32⟩]

def thresholds35_54 : List Threshold := [⟨11,9,113,32⟩,⟨12,3,99,128⟩,⟨12,4,103,16⟩,⟨12,5,106,8⟩,⟨12,13,117,4⟩,⟨12,36,124,1⟩]

def thresholds35_60 : List Threshold := [⟨13,8,112,16⟩,⟨14,3,100,256⟩,⟨15,3,101,16⟩,⟨15,4,104,128⟩,⟨15,6,109,32⟩,⟨15,21,121,2⟩]

def thresholds35_66 : List Threshold := [⟨16,5,107,128⟩,⟨16,7,111,16⟩,⟨16,16,119,16⟩,⟨17,3,102,64⟩,⟨17,4,105,64⟩,⟨17,14,118,1⟩]

def thresholds35_72 : List Threshold := [⟨18,9,114,4⟩,⟨18,10,115,8⟩,⟨18,18,120,8⟩,⟨18,29,123,4⟩,⟨19,3,103,64⟩,⟨19,5,108,64⟩]

def thresholds35_78 : List Threshold := [⟨19,6,110,16⟩,⟨19,11,116,8⟩,⟨20,4,106,128⟩,⟨20,8,113,32⟩,⟨21,3,104,64⟩,⟨21,24,122,4⟩]

def thresholds35_84 : List Threshold := [⟨21,45,125,2⟩,⟨22,4,107,16⟩,⟨22,5,109,16⟩,⟨22,7,112,64⟩,⟨22,12,117,16⟩,⟨23,3,105,64⟩]

def thresholds35_90 : List Threshold := [⟨24,6,111,64⟩,⟨24,35,124,2⟩,⟨25,3,106,32⟩,⟨25,4,108,32⟩,⟨25,15,119,2⟩,⟨26,5,110,32⟩]

def thresholds35_96 : List Threshold := [⟨26,8,114,4⟩,⟨26,9,115,2⟩,⟨26,20,121,8⟩,⟨27,7,113,16⟩,⟨27,13,118,16⟩,⟨28,3,107,128⟩]

def thresholds35_102 : List Threshold := [⟨28,4,109,32⟩,⟨28,6,112,8⟩,⟨28,10,116,32⟩,⟨28,17,120,8⟩,⟨29,28,123,4⟩,⟨30,3,108,64⟩]

def thresholds35_108 : List Threshold := [⟨30,5,111,64⟩,⟨30,11,117,4⟩,⟨31,4,110,16⟩,⟨31,23,122,1⟩,⟨32,44,125,1⟩,⟨33,3,109,64⟩]

def thresholds35_114 : List Threshold := [⟨33,6,113,16⟩,⟨33,7,114,16⟩,⟨34,5,112,32⟩,⟨34,8,115,32⟩,⟨34,14,119,4⟩,⟨35,4,111,64⟩]

def thresholds35_120 : List Threshold := [⟨35,9,116,16⟩,⟨35,12,118,8⟩,⟨35,19,121,2⟩,⟨35,34,124,2⟩,⟨36,3,110,128⟩,⟨37,16,120,8⟩]

def thresholds35_126 : List Threshold := [⟨38,4,112,4⟩,⟨38,5,113,16⟩,⟨38,10,117,32⟩,⟨39,3,111,64⟩,⟨39,6,114,64⟩,⟨39,7,115,8⟩]

def thresholds35_132 : List Threshold := [⟨39,27,123,4⟩,⟨41,8,116,16⟩,⟨41,22,122,4⟩,⟨42,3,112,8⟩,⟨42,11,118,8⟩,⟨42,13,119,8⟩]

def thresholds35_138 : List Threshold := [⟨43,4,113,64⟩,⟨43,5,114,16⟩,⟨43,43,125,1⟩,⟨44,6,115,16⟩,⟨44,9,117,16⟩,⟨44,18,121,8⟩]

def thresholds35_144 : List Threshold := [⟨45,15,120,16⟩,⟨45,33,124,2⟩,⟨46,3,113,16⟩,⟨46,7,116,16⟩,⟨47,4,114,32⟩,⟨48,5,115,4⟩]

def thresholds35_150 : List Threshold := [⟨48,10,118,8⟩,⟨48,26,123,1⟩,⟨49,8,117,16⟩,⟨49,12,119,16⟩,⟨50,21,122,8⟩,⟨51,3,114,64⟩]

def thresholds35_156 : List Threshold := [⟨51,6,116,32⟩,⟨52,4,115,16⟩,⟨52,14,120,8⟩,⟨52,17,121,8⟩,⟨53,9,118,2⟩,⟨54,5,116,4⟩]

def thresholds35_162 : List Threshold := [⟨54,7,117,32⟩,⟨54,42,125,2⟩,⟨55,11,119,16⟩,⟨55,32,124,2⟩,⟨56,3,115,64⟩,⟨57,25,123,2⟩]

def thresholds35_168 : List Threshold := [⟨58,4,116,32⟩,⟨58,6,117,32⟩,⟨58,8,118,16⟩,⟨58,13,120,8⟩,⟨58,20,122,8⟩,⟨59,16,121,8⟩]

def thresholds35_174 : List Threshold := [⟨60,10,119,16⟩,⟨61,3,116,16⟩,⟨61,5,117,8⟩,⟨62,7,118,16⟩,⟨63,12,120,2⟩,⟨64,9,119,8⟩]

def thresholds35_180 : List Threshold := [⟨64,31,124,2⟩,⟨64,41,125,2⟩,⟨65,4,117,32⟩,⟨65,15,121,8⟩,⟨65,19,122,4⟩,⟨66,6,118,32⟩]

def thresholds35_186 : List Threshold := [⟨66,24,123,8⟩,⟨68,3,117,32⟩,⟨68,8,119,8⟩,⟨68,11,120,8⟩,⟨69,5,118,8⟩,⟨71,14,121,16⟩]

def thresholds35_192 : List Threshold := [⟨72,4,118,2⟩,⟨72,7,119,16⟩,⟨72,18,122,8⟩,⟨73,10,120,16⟩,⟨73,23,123,4⟩,⟨73,30,124,4⟩]

def thresholds35_198 : List Threshold := [⟨74,40,125,2⟩,⟨75,3,118,2⟩,⟨75,6,119,4⟩,⟨75,13,121,1⟩,⟨77,9,120,16⟩,⟨77,17,122,2⟩]

def thresholds35_204 : List Threshold := [⟨79,5,119,32⟩,⟨80,8,120,8⟩,⟨80,12,121,8⟩,⟨80,22,123,4⟩,⟨81,29,124,4⟩,⟨82,4,119,32⟩]

def thresholds35_210 : List Threshold := [⟨83,16,122,8⟩,⟨83,39,125,2⟩,⟨84,7,120,16⟩,⟨84,11,121,8⟩,⟨85,3,119,32⟩,⟨86,21,123,4⟩]

def thresholds35_216 : List Threshold := [⟨87,6,120,16⟩,⟨87,15,122,2⟩,⟨88,10,121,16⟩,⟨88,28,124,2⟩,⟨90,5,120,16⟩,⟨91,9,121,2⟩]

def thresholds35_222 : List Threshold := [⟨91,38,125,1⟩,⟨92,14,122,8⟩,⟨92,20,123,8⟩,⟨93,4,120,16⟩,⟨95,8,121,16⟩,⟨95,27,124,2⟩]

def thresholds35_228 : List Threshold := [⟨96,3,120,16⟩,⟨96,13,122,8⟩,⟨97,19,123,4⟩,⟨98,7,121,8⟩,⟨99,37,125,1⟩,⟨100,12,122,16⟩]

def thresholds35_234 : List Threshold := [⟨101,6,121,8⟩,⟨102,18,123,8⟩,⟨102,26,124,4⟩,⟨103,11,122,4⟩,⟨104,5,121,8⟩,⟨106,17,123,4⟩]

def thresholds35_240 : List Threshold := [⟨106,53,126,1⟩,⟨107,4,121,16⟩,⟨107,10,122,16⟩,⟨107,25,124,1⟩,⟨107,36,125,2⟩,⟨109,3,121,1⟩]

def thresholds35_246 : List Threshold := [⟨110,9,122,8⟩,⟨110,16,123,4⟩,⟨113,8,122,8⟩,⟨113,24,124,4⟩,⟨114,15,123,4⟩,⟨114,35,125,1⟩]

def thresholds35_252 : List Threshold := [⟨115,52,126,1⟩,⟨116,7,122,8⟩,⟨118,14,123,8⟩,⟨118,23,124,4⟩,⟨119,6,122,8⟩,⟨121,13,123,2⟩]

def thresholds35_258 : List Threshold := [⟨121,34,125,2⟩,⟨122,5,122,16⟩,⟨122,22,124,1⟩,⟨124,4,122,2⟩,⟨124,51,126,2⟩,⟨125,12,123,8⟩]

def thresholds35_264 : List Threshold := [⟨127,3,122,8⟩,⟨127,21,124,4⟩,⟨127,33,125,1⟩,⟨128,11,123,8⟩]

def band35 : List Threshold :=
  thresholds35_0 ++
  thresholds35_6 ++
  thresholds35_12 ++
  thresholds35_18 ++
  thresholds35_24 ++
  thresholds35_30 ++
  thresholds35_36 ++
  thresholds35_42 ++
  thresholds35_48 ++
  thresholds35_54 ++
  thresholds35_60 ++
  thresholds35_66 ++
  thresholds35_72 ++
  thresholds35_78 ++
  thresholds35_84 ++
  thresholds35_90 ++
  thresholds35_96 ++
  thresholds35_102 ++
  thresholds35_108 ++
  thresholds35_114 ++
  thresholds35_120 ++
  thresholds35_126 ++
  thresholds35_132 ++
  thresholds35_138 ++
  thresholds35_144 ++
  thresholds35_150 ++
  thresholds35_156 ++
  thresholds35_162 ++
  thresholds35_168 ++
  thresholds35_174 ++
  thresholds35_180 ++
  thresholds35_186 ++
  thresholds35_192 ++
  thresholds35_198 ++
  thresholds35_204 ++
  thresholds35_210 ++
  thresholds35_216 ++
  thresholds35_222 ++
  thresholds35_228 ++
  thresholds35_234 ++
  thresholds35_240 ++
  thresholds35_246 ++
  thresholds35_252 ++
  thresholds35_258 ++
  thresholds35_264

end Height2307Orders
end Pack_Z6970H2307OrderData35

section Pack_Z6970H2307OrderData36

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

namespace Height2307Orders

def thresholds36_0 : List Threshold := [⟨1,3,114,2⟩,⟨1,4,119,64⟩,⟨1,5,123,32⟩,⟨1,6,125,256⟩,⟨1,7,128,16⟩,⟨1,8,129,256⟩]

def thresholds36_6 : List Threshold := [⟨1,9,131,64⟩,⟨1,10,132,64⟩,⟨1,11,133,64⟩,⟨1,12,134,64⟩,⟨1,13,135,16⟩,⟨1,15,136,64⟩]

def thresholds36_12 : List Threshold := [⟨1,17,137,64⟩,⟨1,19,138,16⟩,⟨1,22,139,16⟩,⟨1,26,140,8⟩,⟨1,32,141,16⟩,⟨1,40,142,1⟩]

def thresholds36_18 : List Threshold := [⟨2,6,126,32⟩,⟨2,8,130,4⟩,⟨3,3,115,64⟩,⟨3,4,120,64⟩,⟨4,3,116,16⟩,⟨4,5,124,16⟩]

def thresholds36_24 : List Threshold := [⟨5,4,121,32⟩,⟨5,16,137,4⟩,⟨6,3,117,64⟩,⟨6,6,127,32⟩,⟨6,7,129,8⟩,⟨6,14,136,4⟩]

def thresholds36_30 : List Threshold := [⟨7,3,118,8⟩,⟨7,4,122,16⟩,⟨7,5,125,8⟩,⟨7,9,132,2⟩,⟨7,10,133,16⟩,⟨7,31,141,2⟩]

def thresholds36_36 : List Threshold := [⟨8,11,134,8⟩,⟨9,3,119,32⟩,⟨9,8,131,4⟩,⟨9,18,138,4⟩,⟨9,21,139,1⟩,⟨10,4,123,32⟩]

def thresholds36_42 : List Threshold := [⟨10,6,128,8⟩,⟨10,25,140,2⟩,⟨11,3,120,64⟩,⟨11,5,126,32⟩,⟨11,12,135,8⟩,⟨12,4,124,8⟩]

def thresholds36_48 : List Threshold := [⟨12,7,130,16⟩,⟨13,3,121,64⟩,⟨13,39,142,1⟩,⟨14,5,127,8⟩,⟨15,3,122,64⟩,⟨15,4,125,16⟩]

def thresholds36_54 : List Threshold := [⟨15,6,129,16⟩,⟨15,15,137,2⟩,⟨16,9,133,4⟩,⟨16,13,136,4⟩,⟨16,53,143,1⟩,⟨17,3,123,64⟩]

def thresholds36_60 : List Threshold := [⟨17,8,132,16⟩,⟨17,10,134,4⟩,⟨18,4,126,16⟩,⟨18,5,128,16⟩,⟨18,7,131,16⟩,⟨18,30,141,2⟩]

def thresholds36_66 : List Threshold := [⟨19,3,124,32⟩,⟨19,17,138,2⟩,⟨20,6,130,16⟩,⟨20,11,135,4⟩,⟨20,20,139,2⟩,⟨21,3,125,16⟩]

def thresholds36_72 : List Threshold := [⟨21,4,127,16⟩,⟨21,24,140,2⟩,⟨22,5,129,16⟩,⟨24,3,126,32⟩,⟨24,4,128,8⟩,⟨24,7,132,4⟩]

def thresholds36_78 : List Threshold := [⟨24,8,133,4⟩,⟨25,6,131,8⟩,⟨25,12,136,2⟩,⟨25,14,137,4⟩,⟨25,38,142,2⟩,⟨26,3,127,4⟩]

def thresholds36_84 : List Threshold := [⟨26,5,130,4⟩,⟨26,9,134,16⟩,⟨28,4,129,32⟩,⟨28,10,135,2⟩,⟨28,52,143,1⟩,⟨29,3,128,8⟩]

def thresholds36_90 : List Threshold := [⟨29,16,138,4⟩,⟨29,29,141,2⟩,⟨30,19,139,4⟩,⟨31,5,131,16⟩,⟨31,6,132,16⟩,⟨31,7,133,8⟩]

def thresholds36_96 : List Threshold := [⟨31,23,140,1⟩,⟨32,3,129,4⟩,⟨32,4,130,32⟩,⟨33,8,134,16⟩,⟨33,11,136,2⟩,⟨33,13,137,2⟩]

def thresholds36_102 : List Threshold := [⟨35,9,135,1⟩,⟨36,3,130,32⟩,⟨36,4,131,32⟩,⟨36,5,132,16⟩,⟨36,37,142,2⟩,⟨37,6,133,16⟩]

def thresholds36_108 : List Threshold := [⟨37,15,138,1⟩,⟨38,7,134,2⟩,⟨39,18,139,4⟩,⟨39,28,141,1⟩,⟨39,51,143,1⟩,⟨40,3,131,32⟩]

def thresholds36_114 : List Threshold := [⟨40,4,132,8⟩,⟨40,10,136,4⟩,⟨41,5,133,4⟩,⟨41,8,135,2⟩,⟨41,12,137,8⟩,⟨41,22,140,4⟩]

def thresholds36_120 : List Threshold := [⟨43,6,134,4⟩,⟨44,3,132,16⟩,⟨45,4,133,2⟩,⟨45,14,138,4⟩,⟨46,7,135,2⟩,⟨46,9,136,8⟩]

def thresholds36_126 : List Threshold := [⟨46,36,142,1⟩,⟨47,11,137,2⟩,⟨47,17,139,2⟩,⟨48,5,134,16⟩,⟨49,3,133,16⟩,⟨49,27,141,2⟩]

def thresholds36_132 : List Threshold := [⟨50,21,140,4⟩,⟨50,50,143,1⟩,⟨51,4,134,4⟩,⟨51,6,135,16⟩,⟨51,8,136,8⟩,⟨52,13,138,8⟩]

def thresholds36_138 : List Threshold := [⟨53,10,137,8⟩,⟨54,16,139,1⟩,⟨55,3,134,16⟩,⟨55,5,135,16⟩,⟨55,7,136,2⟩,⟨56,35,142,2⟩]

def thresholds36_144 : List Threshold := [⟨57,20,140,1⟩,⟨58,4,135,8⟩,⟨58,9,137,8⟩,⟨58,12,138,8⟩,⟨58,26,141,4⟩,⟨59,6,136,4⟩]

def thresholds36_150 : List Threshold := [⟨61,3,135,4⟩,⟨61,15,139,4⟩,⟨61,49,143,1⟩,⟨62,8,137,8⟩,⟨63,5,136,8⟩,⟨63,11,138,8⟩]

def thresholds36_156 : List Threshold := [⟨65,19,140,4⟩,⟨65,34,142,1⟩,⟨66,4,136,4⟩,⟨66,7,137,8⟩,⟨66,25,141,2⟩,⟨67,10,138,4⟩]

def thresholds36_162 : List Threshold := [⟨67,14,139,8⟩,⟨69,3,136,4⟩,⟨69,6,137,1⟩,⟨71,9,138,4⟩,⟨71,18,140,2⟩,⟨71,48,143,1⟩]

def thresholds36_168 : List Threshold := [⟨72,13,139,8⟩,⟨73,5,137,8⟩,⟨73,24,141,1⟩,⟨74,33,142,1⟩,⟨75,8,138,4⟩,⟨76,4,137,8⟩]

def thresholds36_174 : List Threshold := [⟨76,12,139,4⟩,⟨77,17,140,4⟩,⟨79,3,137,8⟩,⟨79,7,138,8⟩,⟨80,11,139,2⟩,⟨80,23,141,1⟩]

def thresholds36_180 : List Threshold := [⟨81,47,143,1⟩,⟨82,6,138,8⟩,⟨82,16,140,4⟩,⟨82,32,142,1⟩,⟨84,10,139,2⟩,⟨85,5,138,8⟩]

def thresholds36_186 : List Threshold := [⟨87,15,140,4⟩,⟨87,22,141,4⟩,⟨88,4,138,8⟩,⟨88,9,139,8⟩,⟨90,31,142,1⟩,⟨90,46,143,1⟩]

def thresholds36_192 : List Threshold := [⟨91,3,138,8⟩,⟨91,8,139,2⟩,⟨91,14,140,2⟩,⟨92,21,141,1⟩,⟨95,7,139,8⟩,⟨95,13,140,2⟩]

def thresholds36_198 : List Threshold := [⟨97,30,142,1⟩,⟨98,6,139,8⟩,⟨98,20,141,4⟩,⟨99,12,140,4⟩,⟨99,45,143,1⟩,⟨101,5,139,8⟩]

def thresholds36_204 : List Threshold := [⟨102,19,141,1⟩,⟨103,4,139,2⟩,⟨103,11,140,8⟩,⟨104,29,142,2⟩,⟨106,3,139,4⟩,⟨106,10,140,4⟩]

def thresholds36_210 : List Threshold := [⟨107,18,141,2⟩,⟨107,44,143,1⟩,⟨109,9,140,2⟩,⟨110,28,142,2⟩,⟨111,17,141,2⟩,⟨112,8,140,2⟩]

def thresholds36_216 : List Threshold := [⟨115,7,140,2⟩,⟨115,16,141,2⟩,⟨115,43,143,1⟩,⟨116,27,142,2⟩,⟨118,6,140,2⟩,⟨119,15,141,4⟩]

def thresholds36_222 : List Threshold := [⟨121,5,140,4⟩,⟨121,26,142,2⟩,⟨122,14,141,1⟩,⟨123,42,143,1⟩,⟨124,4,140,8⟩,⟨126,3,140,2⟩]

def thresholds36_228 : List Threshold := [⟨126,13,141,4⟩,⟨126,25,142,2⟩,⟨129,12,141,2⟩]

def band36 : List Threshold :=
  thresholds36_0 ++
  thresholds36_6 ++
  thresholds36_12 ++
  thresholds36_18 ++
  thresholds36_24 ++
  thresholds36_30 ++
  thresholds36_36 ++
  thresholds36_42 ++
  thresholds36_48 ++
  thresholds36_54 ++
  thresholds36_60 ++
  thresholds36_66 ++
  thresholds36_72 ++
  thresholds36_78 ++
  thresholds36_84 ++
  thresholds36_90 ++
  thresholds36_96 ++
  thresholds36_102 ++
  thresholds36_108 ++
  thresholds36_114 ++
  thresholds36_120 ++
  thresholds36_126 ++
  thresholds36_132 ++
  thresholds36_138 ++
  thresholds36_144 ++
  thresholds36_150 ++
  thresholds36_156 ++
  thresholds36_162 ++
  thresholds36_168 ++
  thresholds36_174 ++
  thresholds36_180 ++
  thresholds36_186 ++
  thresholds36_192 ++
  thresholds36_198 ++
  thresholds36_204 ++
  thresholds36_210 ++
  thresholds36_216 ++
  thresholds36_222 ++
  thresholds36_228

end Height2307Orders
end Pack_Z6970H2307OrderData36

section Pack_Z6970H2307OrderData37

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

namespace Height2307Orders

def thresholds37_0 : List Threshold := [⟨1,3,67,512⟩,⟨1,4,74,512⟩,⟨1,5,79,256⟩,⟨1,6,83,16⟩,⟨1,7,85,512⟩,⟨1,8,87,512⟩]

def thresholds37_6 : List Threshold := [⟨1,9,89,512⟩,⟨1,10,91,64⟩,⟨1,11,92,128⟩,⟨1,12,93,256⟩,⟨1,13,94,128⟩,⟨1,14,95,64⟩]

def thresholds37_12 : List Threshold := [⟨1,16,96,256⟩,⟨1,17,97,64⟩,⟨1,19,98,64⟩,⟨1,22,99,128⟩,⟨1,25,100,64⟩,⟨1,29,101,64⟩]

def thresholds37_18 : List Threshold := [⟨1,34,102,32⟩,⟨1,41,103,4⟩,⟨2,3,68,128⟩,⟨2,4,75,32⟩,⟨2,8,88,16⟩,⟨3,3,69,2⟩]

def thresholds37_24 : List Threshold := [⟨3,5,80,16⟩,⟨3,7,86,16⟩,⟨3,15,96,8⟩,⟨3,21,99,2⟩,⟨3,28,101,4⟩,⟨4,24,100,4⟩]

def thresholds37_30 : List Threshold := [⟨5,3,70,32⟩,⟨5,4,76,64⟩,⟨5,9,90,16⟩,⟨7,3,71,64⟩,⟨7,5,81,16⟩,⟨7,6,84,64⟩]

def thresholds37_36 : List Threshold := [⟨8,4,77,64⟩,⟨8,33,102,1⟩,⟨8,52,104,2⟩,⟨9,3,72,64⟩,⟨10,7,87,16⟩,⟨11,3,73,32⟩]

def thresholds37_42 : List Threshold := [⟨11,4,78,64⟩,⟨11,8,89,16⟩,⟨11,11,93,16⟩,⟨11,12,94,8⟩,⟨12,5,82,64⟩,⟨12,6,85,16⟩]

def thresholds37_48 : List Threshold := [⟨12,10,92,2⟩,⟨13,3,74,16⟩,⟨14,4,79,32⟩,⟨14,13,95,8⟩,⟨14,16,97,4⟩,⟨14,18,98,8⟩]

def thresholds37_54 : List Threshold := [⟨16,3,75,128⟩,⟨16,5,83,32⟩,⟨16,9,91,16⟩,⟨17,4,80,8⟩,⟨18,3,76,32⟩,⟨18,6,86,16⟩]

def thresholds37_60 : List Threshold := [⟨18,7,88,32⟩,⟨18,40,103,2⟩,⟨20,8,90,4⟩,⟨20,14,96,4⟩,⟨21,3,77,128⟩,⟨21,4,81,32⟩]

def thresholds37_66 : List Threshold := [⟨21,5,84,32⟩,⟨21,20,99,4⟩,⟨21,27,101,2⟩,⟨22,23,100,2⟩,⟨23,3,78,16⟩,⟨24,6,87,1⟩]

def thresholds37_72 : List Threshold := [⟨25,4,82,64⟩,⟨26,3,79,32⟩,⟨26,5,85,32⟩,⟨26,7,89,32⟩,⟨26,10,93,4⟩,⟨27,11,94,16⟩]

def thresholds37_78 : List Threshold := [⟨27,32,102,2⟩,⟨27,51,104,1⟩,⟨28,9,92,16⟩,⟨29,3,80,32⟩,⟨29,4,83,64⟩,⟨30,8,91,4⟩]

def thresholds37_84 : List Threshold := [⟨30,12,95,16⟩,⟨31,5,86,16⟩,⟨31,6,88,16⟩,⟨31,15,97,8⟩,⟨31,17,98,8⟩,⟨32,3,81,32⟩]

def thresholds37_90 : List Threshold := [⟨33,4,84,64⟩,⟨34,7,90,16⟩,⟨35,3,82,8⟩,⟨36,13,96,8⟩,⟨36,39,103,1⟩,⟨37,4,85,16⟩]

def thresholds37_96 : List Threshold := [⟨37,5,87,32⟩,⟨38,6,89,8⟩,⟨38,19,99,4⟩,⟨39,3,83,64⟩,⟨39,22,100,4⟩,⟨39,26,101,4⟩]

def thresholds37_102 : List Threshold := [⟨40,9,93,8⟩,⟨41,8,92,16⟩,⟨41,10,94,8⟩,⟨42,3,84,4⟩,⟨42,4,86,64⟩,⟨43,5,88,64⟩]

def thresholds37_108 : List Threshold := [⟨43,7,91,16⟩,⟨44,11,95,8⟩,⟨44,31,102,1⟩,⟨45,50,104,1⟩,⟨46,3,85,16⟩,⟨46,6,90,32⟩]

def thresholds37_114 : List Threshold := [⟨46,14,97,8⟩,⟨46,16,98,4⟩,⟨47,4,87,64⟩,⟨49,5,89,32⟩,⟨50,3,86,16⟩,⟨50,12,96,8⟩]

def thresholds37_120 : List Threshold := [⟨52,4,88,32⟩,⟨52,7,92,4⟩,⟨52,8,93,8⟩,⟨53,9,94,4⟩,⟨53,18,99,4⟩,⟨54,6,91,32⟩]

def thresholds37_126 : List Threshold := [⟨54,38,103,2⟩,⟨55,3,87,64⟩,⟨55,5,90,8⟩,⟨55,21,100,4⟩,⟨55,25,101,4⟩,⟨57,4,89,8⟩]

def thresholds37_132 : List Threshold := [⟨57,10,95,16⟩,⟨59,3,88,16⟩,⟨59,13,97,4⟩,⟨60,15,98,4⟩,⟨61,30,102,2⟩,⟨62,5,91,8⟩]

def thresholds37_138 : List Threshold := [⟨62,6,92,16⟩,⟨62,7,93,4⟩,⟨62,11,96,4⟩,⟨63,4,90,16⟩,⟨63,49,104,1⟩,⟨64,3,89,16⟩]

def thresholds37_144 : List Threshold := [⟨64,8,94,8⟩,⟨67,9,95,2⟩,⟨67,17,99,4⟩,⟨69,20,100,2⟩,⟨70,3,90,32⟩,⟨70,4,91,32⟩]

def thresholds37_150 : List Threshold := [⟨70,5,92,32⟩,⟨70,24,101,2⟩,⟨71,6,93,16⟩,⟨71,12,97,8⟩,⟨71,37,103,2⟩,⟨73,7,94,16⟩]

def thresholds37_156 : List Threshold := [⟨73,10,96,8⟩,⟨73,14,98,8⟩,⟨76,3,91,32⟩,⟨77,4,92,32⟩,⟨77,8,95,16⟩,⟨77,29,102,4⟩]

def thresholds37_162 : List Threshold := [⟨78,5,93,16⟩,⟨80,16,99,8⟩,⟨81,6,94,32⟩,⟨81,48,104,2⟩,⟨82,3,92,4⟩,⟨82,9,96,4⟩]

def thresholds37_168 : List Threshold := [⟨82,11,97,16⟩,⟨83,19,100,4⟩,⟨84,4,93,8⟩,⟨84,13,98,8⟩,⟨84,23,101,1⟩,⟨85,7,95,32⟩]

def thresholds37_174 : List Threshold := [⟨87,5,94,8⟩,⟨87,36,103,2⟩,⟨90,3,93,16⟩,⟨90,8,96,4⟩,⟨91,6,95,4⟩,⟨91,10,97,16⟩]

def thresholds37_180 : List Threshold := [⟨91,15,99,4⟩,⟨91,28,102,1⟩,⟨93,4,94,16⟩,⟨94,12,98,8⟩,⟨95,18,100,4⟩,⟨97,5,95,1⟩]

def thresholds37_186 : List Threshold := [⟨97,7,96,4⟩,⟨97,47,104,1⟩,⟨98,3,94,4⟩,⟨98,22,101,4⟩,⟨99,9,97,16⟩,⟨101,14,99,2⟩]

def thresholds37_192 : List Threshold := [⟨102,11,98,4⟩,⟨102,35,103,2⟩,⟨103,4,95,16⟩,⟨104,6,96,16⟩,⟨105,27,102,2⟩,⟨106,8,97,16⟩]

def thresholds37_198 : List Threshold := [⟨106,17,100,4⟩,⟨108,3,95,8⟩,⟨109,5,96,8⟩,⟨110,10,98,8⟩,⟨110,13,99,2⟩,⟨110,21,101,4⟩]

def thresholds37_204 : List Threshold := [⟨112,7,97,16⟩,⟨113,46,104,1⟩,⟨115,4,96,32⟩,⟨116,16,100,8⟩,⟨116,34,103,1⟩,⟨117,9,98,16⟩]

def thresholds37_210 : List Threshold := [⟨118,6,97,16⟩,⟨118,12,99,4⟩,⟨118,26,102,2⟩,⟨119,3,96,1⟩,⟨121,20,101,4⟩,⟨123,5,97,8⟩]

def thresholds37_216 : List Threshold := [⟨123,8,98,8⟩,⟨125,11,99,1⟩,⟨125,15,100,8⟩,⟨128,4,97,8⟩,⟨128,45,104,1⟩,⟨129,7,98,16⟩]

def thresholds37_222 : List Threshold := [⟨130,25,102,4⟩,⟨130,33,103,2⟩,⟨131,19,101,8⟩,⟨132,10,99,8⟩,⟨133,3,97,16⟩,⟨133,14,100,8⟩]

def thresholds37_228 : List Threshold := [⟨134,6,98,4⟩,⟨138,9,99,4⟩,⟨139,5,98,4⟩,⟨140,13,100,8⟩,⟨140,18,101,8⟩]

def band37 : List Threshold :=
  thresholds37_0 ++
  thresholds37_6 ++
  thresholds37_12 ++
  thresholds37_18 ++
  thresholds37_24 ++
  thresholds37_30 ++
  thresholds37_36 ++
  thresholds37_42 ++
  thresholds37_48 ++
  thresholds37_54 ++
  thresholds37_60 ++
  thresholds37_66 ++
  thresholds37_72 ++
  thresholds37_78 ++
  thresholds37_84 ++
  thresholds37_90 ++
  thresholds37_96 ++
  thresholds37_102 ++
  thresholds37_108 ++
  thresholds37_114 ++
  thresholds37_120 ++
  thresholds37_126 ++
  thresholds37_132 ++
  thresholds37_138 ++
  thresholds37_144 ++
  thresholds37_150 ++
  thresholds37_156 ++
  thresholds37_162 ++
  thresholds37_168 ++
  thresholds37_174 ++
  thresholds37_180 ++
  thresholds37_186 ++
  thresholds37_192 ++
  thresholds37_198 ++
  thresholds37_204 ++
  thresholds37_210 ++
  thresholds37_216 ++
  thresholds37_222 ++
  thresholds37_228

end Height2307Orders
end Pack_Z6970H2307OrderData37

section Pack_Z6970H2307OrderData38

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

namespace Height2307Orders

def thresholds38_0 : List Threshold := [⟨1,3,67,512⟩,⟨1,4,74,512⟩,⟨1,5,79,256⟩,⟨1,6,83,16⟩,⟨1,7,85,512⟩,⟨1,8,87,512⟩]

def thresholds38_6 : List Threshold := [⟨1,9,89,512⟩,⟨1,10,91,64⟩,⟨1,11,92,128⟩,⟨1,12,93,256⟩,⟨1,13,94,128⟩,⟨1,14,95,64⟩]

def thresholds38_12 : List Threshold := [⟨1,16,96,256⟩,⟨1,17,97,64⟩,⟨1,19,98,64⟩,⟨1,22,99,128⟩,⟨1,25,100,64⟩,⟨1,29,101,64⟩]

def thresholds38_18 : List Threshold := [⟨1,34,102,32⟩,⟨1,41,103,4⟩,⟨2,3,68,128⟩,⟨2,4,75,32⟩,⟨2,8,88,16⟩,⟨3,3,69,2⟩]

def thresholds38_24 : List Threshold := [⟨3,5,80,16⟩,⟨3,7,86,16⟩,⟨3,15,96,8⟩,⟨3,21,99,2⟩,⟨3,28,101,4⟩,⟨4,24,100,4⟩]

def thresholds38_30 : List Threshold := [⟨5,3,70,32⟩,⟨5,4,76,64⟩,⟨5,9,90,16⟩,⟨7,3,71,64⟩,⟨7,5,81,16⟩,⟨7,6,84,64⟩]

def thresholds38_36 : List Threshold := [⟨8,4,77,64⟩,⟨8,33,102,1⟩,⟨8,52,104,2⟩,⟨9,3,72,64⟩,⟨10,7,87,16⟩,⟨11,3,73,32⟩]

def thresholds38_42 : List Threshold := [⟨11,4,78,64⟩,⟨11,8,89,16⟩,⟨11,11,93,16⟩,⟨11,12,94,8⟩,⟨12,5,82,64⟩,⟨12,6,85,16⟩]

def thresholds38_48 : List Threshold := [⟨12,10,92,2⟩,⟨13,3,74,16⟩,⟨14,4,79,32⟩,⟨14,13,95,8⟩,⟨14,16,97,4⟩,⟨14,18,98,8⟩]

def thresholds38_54 : List Threshold := [⟨16,3,75,128⟩,⟨16,5,83,32⟩,⟨16,9,91,16⟩,⟨17,4,80,8⟩,⟨18,3,76,32⟩,⟨18,6,86,16⟩]

def thresholds38_60 : List Threshold := [⟨18,7,88,32⟩,⟨18,40,103,2⟩,⟨20,8,90,4⟩,⟨20,14,96,4⟩,⟨21,3,77,128⟩,⟨21,4,81,32⟩]

def thresholds38_66 : List Threshold := [⟨21,5,84,32⟩,⟨21,20,99,4⟩,⟨21,27,101,2⟩,⟨22,23,100,2⟩,⟨23,3,78,16⟩,⟨24,6,87,1⟩]

def thresholds38_72 : List Threshold := [⟨25,4,82,64⟩,⟨26,3,79,32⟩,⟨26,5,85,32⟩,⟨26,7,89,32⟩,⟨26,10,93,4⟩,⟨27,11,94,16⟩]

def thresholds38_78 : List Threshold := [⟨27,32,102,2⟩,⟨27,51,104,1⟩,⟨28,9,92,16⟩,⟨29,3,80,32⟩,⟨29,4,83,64⟩,⟨30,8,91,4⟩]

def thresholds38_84 : List Threshold := [⟨30,12,95,16⟩,⟨31,5,86,16⟩,⟨31,6,88,16⟩,⟨31,15,97,8⟩,⟨31,17,98,8⟩,⟨32,3,81,32⟩]

def thresholds38_90 : List Threshold := [⟨33,4,84,64⟩,⟨34,7,90,16⟩,⟨35,3,82,8⟩,⟨36,13,96,8⟩,⟨36,39,103,1⟩,⟨37,4,85,16⟩]

def thresholds38_96 : List Threshold := [⟨37,5,87,32⟩,⟨38,6,89,8⟩,⟨38,19,99,4⟩,⟨39,3,83,64⟩,⟨39,22,100,4⟩,⟨39,26,101,4⟩]

def thresholds38_102 : List Threshold := [⟨40,9,93,8⟩,⟨41,8,92,16⟩,⟨41,10,94,8⟩,⟨42,3,84,4⟩,⟨42,4,86,64⟩,⟨43,5,88,64⟩]

def thresholds38_108 : List Threshold := [⟨43,7,91,16⟩,⟨44,11,95,8⟩,⟨44,31,102,1⟩,⟨45,50,104,1⟩,⟨46,3,85,16⟩,⟨46,6,90,32⟩]

def thresholds38_114 : List Threshold := [⟨46,14,97,8⟩,⟨46,16,98,4⟩,⟨47,4,87,64⟩,⟨49,5,89,32⟩,⟨50,3,86,16⟩,⟨50,12,96,8⟩]

def thresholds38_120 : List Threshold := [⟨52,4,88,32⟩,⟨52,7,92,4⟩,⟨52,8,93,8⟩,⟨53,9,94,4⟩,⟨53,18,99,4⟩,⟨54,6,91,32⟩]

def thresholds38_126 : List Threshold := [⟨54,38,103,2⟩,⟨55,3,87,64⟩,⟨55,5,90,8⟩,⟨55,21,100,4⟩,⟨55,25,101,4⟩,⟨57,4,89,8⟩]

def thresholds38_132 : List Threshold := [⟨57,10,95,16⟩,⟨59,3,88,16⟩,⟨59,13,97,4⟩,⟨60,15,98,4⟩,⟨61,30,102,2⟩,⟨62,5,91,8⟩]

def thresholds38_138 : List Threshold := [⟨62,6,92,16⟩,⟨62,7,93,4⟩,⟨62,11,96,4⟩,⟨63,4,90,16⟩,⟨63,49,104,1⟩,⟨64,3,89,16⟩]

def thresholds38_144 : List Threshold := [⟨64,8,94,8⟩,⟨67,9,95,2⟩,⟨67,17,99,4⟩,⟨69,20,100,2⟩,⟨70,3,90,32⟩,⟨70,4,91,32⟩]

def thresholds38_150 : List Threshold := [⟨70,5,92,32⟩,⟨70,24,101,2⟩,⟨71,6,93,16⟩,⟨71,12,97,8⟩,⟨71,37,103,2⟩,⟨73,7,94,16⟩]

def thresholds38_156 : List Threshold := [⟨73,10,96,8⟩,⟨73,14,98,8⟩,⟨76,3,91,32⟩,⟨77,4,92,32⟩,⟨77,8,95,16⟩,⟨77,29,102,4⟩]

def thresholds38_162 : List Threshold := [⟨78,5,93,16⟩,⟨80,16,99,8⟩,⟨81,6,94,32⟩,⟨81,48,104,2⟩,⟨82,3,92,4⟩,⟨82,9,96,4⟩]

def thresholds38_168 : List Threshold := [⟨82,11,97,16⟩,⟨83,19,100,4⟩,⟨84,4,93,8⟩,⟨84,13,98,8⟩,⟨84,23,101,1⟩,⟨85,7,95,32⟩]

def thresholds38_174 : List Threshold := [⟨87,5,94,8⟩,⟨87,36,103,2⟩,⟨90,3,93,16⟩,⟨90,8,96,4⟩,⟨91,6,95,4⟩,⟨91,10,97,16⟩]

def thresholds38_180 : List Threshold := [⟨91,15,99,4⟩,⟨91,28,102,1⟩,⟨93,4,94,16⟩,⟨94,12,98,8⟩,⟨95,18,100,4⟩,⟨97,5,95,1⟩]

def thresholds38_186 : List Threshold := [⟨97,7,96,4⟩,⟨97,47,104,1⟩,⟨98,3,94,4⟩,⟨98,22,101,4⟩,⟨99,9,97,16⟩,⟨101,14,99,2⟩]

def thresholds38_192 : List Threshold := [⟨102,11,98,4⟩,⟨102,35,103,2⟩,⟨103,4,95,16⟩,⟨104,6,96,16⟩,⟨105,27,102,2⟩,⟨106,8,97,16⟩]

def thresholds38_198 : List Threshold := [⟨106,17,100,4⟩,⟨108,3,95,8⟩,⟨109,5,96,8⟩,⟨110,10,98,8⟩,⟨110,13,99,2⟩,⟨110,21,101,4⟩]

def thresholds38_204 : List Threshold := [⟨112,7,97,16⟩,⟨113,46,104,1⟩,⟨115,4,96,32⟩,⟨116,16,100,8⟩,⟨116,34,103,1⟩,⟨117,9,98,16⟩]

def thresholds38_210 : List Threshold := [⟨118,6,97,16⟩,⟨118,12,99,4⟩,⟨118,26,102,2⟩,⟨119,3,96,1⟩,⟨121,20,101,4⟩,⟨123,5,97,8⟩]

def thresholds38_216 : List Threshold := [⟨123,8,98,8⟩,⟨125,11,99,1⟩,⟨125,15,100,8⟩,⟨128,4,97,8⟩,⟨128,45,104,1⟩,⟨129,7,98,16⟩]

def thresholds38_222 : List Threshold := [⟨130,25,102,4⟩,⟨130,33,103,2⟩,⟨131,19,101,8⟩,⟨132,10,99,8⟩,⟨133,3,97,16⟩,⟨133,14,100,8⟩]

def thresholds38_228 : List Threshold := [⟨134,6,98,4⟩,⟨138,9,99,4⟩,⟨139,5,98,4⟩,⟨140,13,100,8⟩,⟨140,18,101,8⟩]

def band38 : List Threshold :=
  thresholds38_0 ++
  thresholds38_6 ++
  thresholds38_12 ++
  thresholds38_18 ++
  thresholds38_24 ++
  thresholds38_30 ++
  thresholds38_36 ++
  thresholds38_42 ++
  thresholds38_48 ++
  thresholds38_54 ++
  thresholds38_60 ++
  thresholds38_66 ++
  thresholds38_72 ++
  thresholds38_78 ++
  thresholds38_84 ++
  thresholds38_90 ++
  thresholds38_96 ++
  thresholds38_102 ++
  thresholds38_108 ++
  thresholds38_114 ++
  thresholds38_120 ++
  thresholds38_126 ++
  thresholds38_132 ++
  thresholds38_138 ++
  thresholds38_144 ++
  thresholds38_150 ++
  thresholds38_156 ++
  thresholds38_162 ++
  thresholds38_168 ++
  thresholds38_174 ++
  thresholds38_180 ++
  thresholds38_186 ++
  thresholds38_192 ++
  thresholds38_198 ++
  thresholds38_204 ++
  thresholds38_210 ++
  thresholds38_216 ++
  thresholds38_222 ++
  thresholds38_228

end Height2307Orders
end Pack_Z6970H2307OrderData38

section Pack_Z6970H2307OrderData39

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

namespace Height2307Orders

def thresholds39_0 : List Threshold := [⟨1,3,74,512⟩,⟨1,4,81,128⟩,⟨1,5,86,8⟩,⟨1,6,89,128⟩,⟨1,7,91,512⟩,⟨1,8,93,512⟩]

def thresholds39_6 : List Threshold := [⟨1,9,95,256⟩,⟨1,10,97,16⟩,⟨1,11,98,64⟩,⟨1,12,99,64⟩,⟨1,13,100,32⟩,⟨1,15,101,256⟩]

def thresholds39_12 : List Threshold := [⟨1,16,102,64⟩,⟨1,18,103,64⟩,⟨1,20,104,32⟩,⟨1,23,105,32⟩,⟨1,27,106,64⟩,⟨1,32,107,32⟩]

def thresholds39_18 : List Threshold := [⟨1,39,108,32⟩,⟨1,49,109,2⟩,⟨2,3,75,128⟩,⟨2,7,92,16⟩,⟨2,8,94,32⟩,⟨3,3,76,8⟩]

def thresholds39_24 : List Threshold := [⟨3,4,82,64⟩,⟨4,14,101,8⟩,⟨5,3,77,16⟩,⟨5,6,90,16⟩,⟨5,9,96,4⟩,⟨6,4,83,64⟩]

def thresholds39_30 : List Threshold := [⟨6,5,87,64⟩,⟨7,3,78,16⟩,⟨7,31,107,2⟩,⟨7,38,108,2⟩,⟨8,26,106,4⟩,⟨9,3,79,2⟩]

def thresholds39_36 : List Threshold := [⟨9,4,84,32⟩,⟨9,7,93,2⟩,⟨10,5,88,32⟩,⟨11,6,91,16⟩,⟨11,8,95,8⟩,⟨11,17,103,4⟩]

def thresholds39_42 : List Threshold := [⟨12,3,80,128⟩,⟨12,4,85,8⟩,⟨13,15,102,1⟩,⟨13,22,105,2⟩,⟨14,3,81,32⟩,⟨14,11,99,4⟩]

def thresholds39_48 : List Threshold := [⟨15,5,89,32⟩,⟨15,10,98,16⟩,⟨16,4,86,32⟩,⟨16,12,100,8⟩,⟨16,19,104,4⟩,⟨17,3,82,128⟩]

def thresholds39_54 : List Threshold := [⟨17,6,92,4⟩,⟨17,7,94,1⟩,⟨17,9,97,4⟩,⟨19,3,83,32⟩,⟨19,48,109,1⟩,⟨20,4,87,64⟩]

def thresholds39_60 : List Threshold := [⟨20,5,90,32⟩,⟨21,8,96,8⟩,⟨21,13,101,4⟩,⟨22,3,84,64⟩,⟨24,4,88,64⟩,⟨24,6,93,16⟩]

def thresholds39_66 : List Threshold := [⟨25,3,85,64⟩,⟨25,5,91,16⟩,⟨26,7,95,16⟩,⟨26,25,106,2⟩,⟨26,30,107,4⟩,⟨26,37,108,2⟩]

def thresholds39_72 : List Threshold := [⟨28,3,86,32⟩,⟨28,4,89,64⟩,⟨28,16,103,4⟩,⟨30,9,98,8⟩,⟨30,10,99,16⟩,⟨30,14,102,4⟩]

def thresholds39_78 : List Threshold := [⟨31,3,87,16⟩,⟨31,5,92,32⟩,⟨31,6,94,8⟩,⟨31,21,105,4⟩,⟨32,4,90,32⟩,⟨32,8,97,16⟩]

def thresholds39_84 : List Threshold := [⟨32,11,100,8⟩,⟨33,18,104,4⟩,⟨35,3,88,64⟩,⟨35,7,96,16⟩,⟨37,4,91,32⟩,⟨37,5,93,32⟩]

def thresholds39_90 : List Threshold := [⟨37,12,101,8⟩,⟨38,3,89,16⟩,⟨38,47,109,1⟩,⟨39,6,95,32⟩,⟨42,3,90,32⟩,⟨42,4,92,64⟩]

def thresholds39_96 : List Threshold := [⟨43,5,94,32⟩,⟨43,8,98,4⟩,⟨43,24,106,2⟩,⟨43,29,107,1⟩,⟨44,9,99,16⟩,⟨44,15,103,8⟩]

def thresholds39_102 : List Threshold := [⟨44,36,108,1⟩,⟨45,7,97,32⟩,⟨45,13,102,4⟩,⟨46,3,91,32⟩,⟨46,10,100,16⟩,⟨47,4,93,32⟩]

def thresholds39_108 : List Threshold := [⟨47,6,96,16⟩,⟨47,20,105,1⟩,⟨49,5,95,1⟩,⟨49,17,104,8⟩,⟨50,3,92,8⟩,⟨50,11,101,1⟩]

def thresholds39_114 : List Threshold := [⟨52,4,94,8⟩,⟨55,3,93,32⟩,⟨55,6,97,8⟩,⟨55,7,98,16⟩,⟨55,8,99,1⟩,⟨57,5,96,32⟩]

def thresholds39_120 : List Threshold := [⟨57,46,109,2⟩,⟨58,4,95,16⟩,⟨58,9,100,8⟩,⟨58,14,103,4⟩,⟨59,12,102,8⟩,⟨59,23,106,1⟩]

def thresholds39_126 : List Threshold := [⟨60,3,94,32⟩,⟨60,28,107,2⟩,⟨62,35,108,2⟩,⟨63,10,101,16⟩,⟨63,16,104,4⟩,⟨63,19,105,8⟩]

def thresholds39_132 : List Threshold := [⟨64,4,96,4⟩,⟨64,5,97,16⟩,⟨64,6,98,4⟩,⟨65,3,95,16⟩,⟨66,7,99,16⟩,⟨68,8,100,4⟩]

def thresholds39_138 : List Threshold := [⟨70,11,102,2⟩,⟨71,3,96,16⟩,⟨71,4,97,8⟩,⟨71,13,103,8⟩,⟨72,5,98,8⟩,⟨73,9,101,4⟩]

def thresholds39_144 : List Threshold := [⟨74,6,99,16⟩,⟨74,22,106,2⟩,⟨74,45,109,1⟩,⟨76,15,104,4⟩,⟨76,18,105,1⟩,⟨76,27,107,2⟩]

def thresholds39_150 : List Threshold := [⟨77,7,100,8⟩,⟨78,3,97,32⟩,⟨78,34,108,2⟩,⟨79,4,98,16⟩,⟨81,5,99,8⟩,⟨81,10,102,8⟩]

def thresholds39_156 : List Threshold := [⟨82,8,101,8⟩,⟨82,12,103,8⟩,⟨85,3,98,32⟩,⟨85,6,100,16⟩,⟨87,4,99,2⟩,⟨88,14,104,8⟩]

def thresholds39_162 : List Threshold := [⟨88,21,106,2⟩,⟨89,17,105,4⟩,⟨90,7,101,16⟩,⟨90,9,102,16⟩,⟨90,26,107,1⟩,⟨91,5,100,8⟩]

def thresholds39_168 : List Threshold := [⟨91,44,109,1⟩,⟨92,11,103,8⟩,⟨93,3,99,16⟩,⟨94,33,108,2⟩,⟨97,4,100,8⟩,⟨97,6,101,16⟩]

def thresholds39_174 : List Threshold := [⟨97,8,102,4⟩,⟨98,13,104,8⟩,⟨100,10,103,4⟩,⟨100,16,105,2⟩,⟨101,20,106,4⟩,⟨102,3,100,1⟩]

def thresholds39_180 : List Threshold := [⟨103,5,101,16⟩,⟨104,7,102,8⟩,⟨104,25,107,2⟩,⟨107,12,104,8⟩,⟨107,43,109,1⟩,⟨108,4,101,8⟩]

def thresholds39_186 : List Threshold := [⟨108,9,103,16⟩,⟨108,32,108,1⟩,⟨110,6,102,4⟩,⟨110,15,105,1⟩,⟨112,19,106,2⟩,⟨113,3,101,4⟩]

def thresholds39_192 : List Threshold := [⟨114,8,103,2⟩,⟨115,11,104,8⟩,⟨116,5,102,8⟩,⟨117,24,107,2⟩,⟨119,14,105,1⟩,⟨121,4,102,4⟩]

def thresholds39_198 : List Threshold := [⟨121,7,103,16⟩,⟨122,10,104,8⟩,⟨122,31,108,1⟩,⟨123,18,106,4⟩,⟨123,42,109,2⟩,⟨126,3,102,8⟩]

def thresholds39_204 : List Threshold := [⟨126,6,103,4⟩,⟨128,13,105,8⟩,⟨129,9,104,8⟩,⟨129,23,107,4⟩,⟨132,5,103,16⟩,⟨132,17,106,2⟩]

def thresholds39_210 : List Threshold := [⟨135,8,104,8⟩,⟨135,12,105,8⟩,⟨135,30,108,1⟩,⟨137,4,103,16⟩,⟨138,41,109,2⟩,⟨139,22,107,1⟩]

def band39 : List Threshold :=
  thresholds39_0 ++
  thresholds39_6 ++
  thresholds39_12 ++
  thresholds39_18 ++
  thresholds39_24 ++
  thresholds39_30 ++
  thresholds39_36 ++
  thresholds39_42 ++
  thresholds39_48 ++
  thresholds39_54 ++
  thresholds39_60 ++
  thresholds39_66 ++
  thresholds39_72 ++
  thresholds39_78 ++
  thresholds39_84 ++
  thresholds39_90 ++
  thresholds39_96 ++
  thresholds39_102 ++
  thresholds39_108 ++
  thresholds39_114 ++
  thresholds39_120 ++
  thresholds39_126 ++
  thresholds39_132 ++
  thresholds39_138 ++
  thresholds39_144 ++
  thresholds39_150 ++
  thresholds39_156 ++
  thresholds39_162 ++
  thresholds39_168 ++
  thresholds39_174 ++
  thresholds39_180 ++
  thresholds39_186 ++
  thresholds39_192 ++
  thresholds39_198 ++
  thresholds39_204 ++
  thresholds39_210

end Height2307Orders
end Pack_Z6970H2307OrderData39

section Pack_Z6970H2307OrderData40

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

namespace Height2307Orders

def thresholds40_0 : List Threshold := [⟨1,3,118,16⟩,⟨1,4,122,64⟩,⟨1,5,125,64⟩,⟨1,6,128,4⟩,⟨1,7,129,64⟩,⟨1,8,131,16⟩]

def thresholds40_6 : List Threshold := [⟨1,9,132,32⟩,⟨1,10,133,16⟩,⟨1,11,134,4⟩,⟨1,13,135,32⟩,⟨1,15,136,32⟩,⟨1,17,137,8⟩]

def thresholds40_12 : List Threshold := [⟨1,20,138,2⟩,⟨1,25,139,8⟩,⟨1,32,140,8⟩,⟨1,43,141,2⟩,⟨3,4,123,8⟩,⟨3,5,126,4⟩]

def thresholds40_18 : List Threshold := [⟨4,3,119,8⟩,⟨4,7,130,1⟩,⟨8,3,120,16⟩,⟨8,14,136,1⟩,⟨9,4,124,16⟩,⟨9,31,140,1⟩]

def thresholds40_24 : List Threshold := [⟨11,5,127,2⟩,⟨11,12,135,2⟩,⟨12,3,121,16⟩,⟨12,6,129,4⟩,⟨13,24,139,1⟩,⟨15,4,125,8⟩]

def thresholds40_30 : List Threshold := [⟨16,3,122,16⟩,⟨16,8,132,2⟩,⟨17,9,133,4⟩,⟨18,16,137,2⟩,⟨19,7,131,4⟩,⟨20,3,123,2⟩]

def thresholds40_36 : List Threshold := [⟨20,5,128,4⟩,⟨21,4,126,2⟩,⟨21,10,134,1⟩,⟨22,42,141,1⟩,⟨23,19,138,1⟩,⟨24,6,130,4⟩]

def thresholds40_42 : List Threshold := [⟨25,3,124,4⟩,⟨29,4,127,8⟩,⟨30,5,129,8⟩,⟨30,13,136,2⟩,⟨31,3,125,16⟩,⟨31,11,135,1⟩]

def thresholds40_48 : List Threshold := [⟨33,30,140,1⟩,⟨35,7,132,4⟩,⟨36,3,126,2⟩,⟨36,4,128,4⟩,⟨36,8,133,4⟩,⟨36,23,139,1⟩]

def thresholds40_54 : List Threshold := [⟨37,6,131,8⟩,⟨39,15,137,2⟩,⟨40,5,130,4⟩,⟨40,9,134,2⟩,⟨43,3,127,16⟩,⟨44,18,138,1⟩]

def thresholds40_60 : List Threshold := [⟨45,4,129,8⟩,⟨45,41,141,1⟩,⟨49,3,128,2⟩,⟨49,12,136,2⟩,⟨50,10,135,2⟩,⟨51,6,132,4⟩]

def thresholds40_66 : List Threshold := [⟨52,5,131,8⟩,⟨52,7,133,4⟩,⟨54,4,130,8⟩,⟨55,29,140,1⟩,⟨57,3,129,8⟩,⟨57,8,134,4⟩]

def thresholds40_72 : List Threshold := [⟨57,22,139,1⟩,⟨58,14,137,2⟩,⟨64,4,131,8⟩,⟨64,5,132,4⟩,⟨64,17,138,1⟩,⟨65,3,130,8⟩]

def thresholds40_78 : List Threshold := [⟨66,6,133,4⟩,⟨66,9,135,2⟩,⟨66,11,136,2⟩,⟨68,40,141,1⟩,⟨71,7,134,4⟩,⟨73,3,131,2⟩]

def thresholds40_84 : List Threshold := [⟨75,4,132,8⟩,⟨75,13,137,2⟩,⟨76,28,140,1⟩,⟨77,5,133,2⟩,⟨77,21,139,2⟩,⟨80,8,135,4⟩]

def thresholds40_90 : List Threshold := [⟨81,10,136,2⟩,⟨82,16,138,2⟩,⟨83,3,132,2⟩,⟨83,6,134,4⟩,⟨87,4,133,8⟩,⟨90,12,137,1⟩]

def thresholds40_96 : List Threshold := [⟨90,39,141,1⟩,⟨91,7,135,1⟩,⟨92,5,134,2⟩,⟨94,9,136,2⟩,⟨95,3,133,4⟩,⟨95,20,139,2⟩]

def thresholds40_102 : List Threshold := [⟨96,27,140,1⟩,⟨98,15,138,2⟩,⟨101,4,134,4⟩,⟨101,6,135,2⟩,⟨104,11,137,2⟩,⟨105,8,136,2⟩]

def thresholds40_108 : List Threshold := [⟨108,3,134,2⟩,⟨110,5,135,4⟩,⟨111,19,139,1⟩,⟨111,38,141,1⟩,⟨112,14,138,1⟩,⟨115,7,136,4⟩]

def thresholds40_114 : List Threshold := [⟨115,10,137,1⟩,⟨115,26,140,1⟩,⟨118,4,135,4⟩,⟨123,6,136,2⟩,⟨125,3,135,4⟩,⟨125,9,137,1⟩]

def thresholds40_120 : List Threshold := [⟨125,13,138,2⟩,⟨126,18,139,1⟩,⟨130,37,141,1⟩,⟨131,5,136,4⟩,⟨132,25,140,1⟩,⟨134,8,137,1⟩]

def thresholds40_126 : List Threshold := [⟨136,12,138,2⟩]

def band40 : List Threshold :=
  thresholds40_0 ++
  thresholds40_6 ++
  thresholds40_12 ++
  thresholds40_18 ++
  thresholds40_24 ++
  thresholds40_30 ++
  thresholds40_36 ++
  thresholds40_42 ++
  thresholds40_48 ++
  thresholds40_54 ++
  thresholds40_60 ++
  thresholds40_66 ++
  thresholds40_72 ++
  thresholds40_78 ++
  thresholds40_84 ++
  thresholds40_90 ++
  thresholds40_96 ++
  thresholds40_102 ++
  thresholds40_108 ++
  thresholds40_114 ++
  thresholds40_120 ++
  thresholds40_126

end Height2307Orders
end Pack_Z6970H2307OrderData40

section Pack_Z6970H2307OrderData41

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

namespace Height2307Orders

def thresholds41_0 : List Threshold := [⟨1,3,118,16⟩,⟨1,4,122,64⟩,⟨1,5,125,64⟩,⟨1,6,128,4⟩,⟨1,7,129,64⟩,⟨1,8,131,16⟩]

def thresholds41_6 : List Threshold := [⟨1,9,132,32⟩,⟨1,10,133,16⟩,⟨1,11,134,4⟩,⟨1,13,135,32⟩,⟨1,15,136,32⟩,⟨1,17,137,8⟩]

def thresholds41_12 : List Threshold := [⟨1,20,138,2⟩,⟨1,25,139,8⟩,⟨1,32,140,8⟩,⟨1,43,141,2⟩,⟨3,4,123,8⟩,⟨3,5,126,4⟩]

def thresholds41_18 : List Threshold := [⟨4,3,119,8⟩,⟨4,7,130,1⟩,⟨8,3,120,16⟩,⟨8,14,136,1⟩,⟨9,4,124,16⟩,⟨9,31,140,1⟩]

def thresholds41_24 : List Threshold := [⟨11,5,127,2⟩,⟨11,12,135,2⟩,⟨12,3,121,16⟩,⟨12,6,129,4⟩,⟨13,24,139,1⟩,⟨15,4,125,8⟩]

def thresholds41_30 : List Threshold := [⟨16,3,122,16⟩,⟨16,8,132,2⟩,⟨17,9,133,4⟩,⟨18,16,137,2⟩,⟨19,7,131,4⟩,⟨20,3,123,2⟩]

def thresholds41_36 : List Threshold := [⟨20,5,128,4⟩,⟨21,4,126,2⟩,⟨21,10,134,1⟩,⟨22,42,141,1⟩,⟨23,19,138,1⟩,⟨24,6,130,4⟩]

def thresholds41_42 : List Threshold := [⟨25,3,124,4⟩,⟨29,4,127,8⟩,⟨30,5,129,8⟩,⟨30,13,136,2⟩,⟨31,3,125,16⟩,⟨31,11,135,1⟩]

def thresholds41_48 : List Threshold := [⟨33,30,140,1⟩,⟨35,7,132,4⟩,⟨36,3,126,2⟩,⟨36,4,128,4⟩,⟨36,8,133,4⟩,⟨36,23,139,1⟩]

def thresholds41_54 : List Threshold := [⟨37,6,131,8⟩,⟨39,15,137,2⟩,⟨40,5,130,4⟩,⟨40,9,134,2⟩,⟨43,3,127,16⟩,⟨44,18,138,1⟩]

def thresholds41_60 : List Threshold := [⟨45,4,129,8⟩,⟨45,41,141,1⟩,⟨49,3,128,2⟩,⟨49,12,136,2⟩,⟨50,10,135,2⟩,⟨51,6,132,4⟩]

def thresholds41_66 : List Threshold := [⟨52,5,131,8⟩,⟨52,7,133,4⟩,⟨54,4,130,8⟩,⟨55,29,140,1⟩,⟨57,3,129,8⟩,⟨57,8,134,4⟩]

def thresholds41_72 : List Threshold := [⟨57,22,139,1⟩,⟨58,14,137,2⟩,⟨64,4,131,8⟩,⟨64,5,132,4⟩,⟨64,17,138,1⟩,⟨65,3,130,8⟩]

def thresholds41_78 : List Threshold := [⟨66,6,133,4⟩,⟨66,9,135,2⟩,⟨66,11,136,2⟩,⟨68,40,141,1⟩,⟨71,7,134,4⟩,⟨73,3,131,2⟩]

def thresholds41_84 : List Threshold := [⟨75,4,132,8⟩,⟨75,13,137,2⟩,⟨76,28,140,1⟩,⟨77,5,133,2⟩,⟨77,21,139,2⟩,⟨80,8,135,4⟩]

def thresholds41_90 : List Threshold := [⟨81,10,136,2⟩,⟨82,16,138,2⟩,⟨83,3,132,2⟩,⟨83,6,134,4⟩,⟨87,4,133,8⟩,⟨90,12,137,1⟩]

def thresholds41_96 : List Threshold := [⟨90,39,141,1⟩,⟨91,7,135,1⟩,⟨92,5,134,2⟩,⟨94,9,136,2⟩,⟨95,3,133,4⟩,⟨95,20,139,2⟩]

def thresholds41_102 : List Threshold := [⟨96,27,140,1⟩,⟨98,15,138,2⟩,⟨101,4,134,4⟩,⟨101,6,135,2⟩,⟨104,11,137,2⟩,⟨105,8,136,2⟩]

def thresholds41_108 : List Threshold := [⟨108,3,134,2⟩,⟨110,5,135,4⟩,⟨111,19,139,1⟩,⟨111,38,141,1⟩,⟨112,14,138,1⟩,⟨115,7,136,4⟩]

def thresholds41_114 : List Threshold := [⟨115,10,137,1⟩,⟨115,26,140,1⟩,⟨118,4,135,4⟩,⟨123,6,136,2⟩,⟨125,3,135,4⟩,⟨125,9,137,1⟩]

def thresholds41_120 : List Threshold := [⟨125,13,138,2⟩,⟨126,18,139,1⟩,⟨130,37,141,1⟩,⟨131,5,136,4⟩,⟨132,25,140,1⟩,⟨134,8,137,1⟩]

def thresholds41_126 : List Threshold := [⟨136,12,138,2⟩]

def band41 : List Threshold :=
  thresholds41_0 ++
  thresholds41_6 ++
  thresholds41_12 ++
  thresholds41_18 ++
  thresholds41_24 ++
  thresholds41_30 ++
  thresholds41_36 ++
  thresholds41_42 ++
  thresholds41_48 ++
  thresholds41_54 ++
  thresholds41_60 ++
  thresholds41_66 ++
  thresholds41_72 ++
  thresholds41_78 ++
  thresholds41_84 ++
  thresholds41_90 ++
  thresholds41_96 ++
  thresholds41_102 ++
  thresholds41_108 ++
  thresholds41_114 ++
  thresholds41_120 ++
  thresholds41_126

end Height2307Orders
end Pack_Z6970H2307OrderData41

end Merged_Bundle6970_be63a5e74efda8da

-- merged module Z6970H2307OrderLookup
section Merged_Z6970H2307OrderLookup

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

namespace Height2307Orders

def rawThresholds : Nat → List Threshold
  | 0 => band0
  | 1 => band1
  | 2 => band2
  | 3 => band3
  | 4 => band4
  | 5 => band5
  | 6 => band6
  | 7 => band7
  | 8 => band8
  | 9 => band9
  | 10 => band10
  | 11 => band11
  | 12 => band12
  | 13 => band13
  | 14 => band14
  | 15 => band15
  | 16 => band16
  | 17 => band17
  | 18 => band18
  | 19 => band19
  | 20 => band20
  | 21 => band21
  | 22 => band22
  | 23 => band23
  | 24 => band24
  | 25 => band25
  | 26 => band26
  | 27 => band27
  | 28 => band28
  | 29 => band29
  | 30 => band30
  | 31 => band31
  | 32 => band32
  | 33 => band33
  | 34 => band34
  | 35 => band35
  | 36 => band36
  | 37 => band37
  | 38 => band38
  | 39 => band39
  | 40 => band40
  | 41 => band41
  | _ => []

def thresholds {n : Nat} (k : Fin n) : List Threshold := rawThresholds k.val

def order {n : Nat} (k : Fin n) (b j : Nat) : Nat := lookup b j (thresholds k)

end Height2307Orders

end Merged_Z6970H2307OrderLookup

-- merged module Z6970H2307WidePrefix
section Merged_Z6970H2307WidePrefix

set_option autoImplicit false
set_option Elab.async false

namespace Height2307WidePrefix
open K1_13_2 K1_13_2_2 K1_13_8_1 Finset
open scoped BigOperators

noncomputable section

private abbrev Slot := Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ
private def slots (b j : ℕ) : Finset Slot :=
  (Finset.range (min b (j / 3) + 1)).sigma (fun z =>
    (Finset.range (min (b - z) ((j - 3 * z) / 2) + 1)).sigma (fun y =>
      (Finset.range (min (b - z - y) (j - 3 * z - 2 * y) + 1)).sigma (fun x =>
        Finset.range (b - z - y - x + 1))))
private def slotGrade (q : Slot) : ℕ := q.2.2.2 + q.2.2.1 + q.2.1 + q.1
private def slotWeight (q : Slot) : ℕ := q.2.2.1 + 2 * q.2.1 + 3 * q.1
private theorem mem_slots (q : Slot) (b j : ℕ) :
    q ∈ slots b j ↔ slotGrade q ≤ b ∧ slotWeight q ≤ j := by
  rcases q with ⟨z, y, x, a⟩
  simp only [slots, Finset.mem_sigma, Finset.mem_range, slotGrade, slotWeight]
  constructor
  · rintro ⟨hz, hy, hx, ha⟩
    exact ⟨by omega, by omega⟩
  · rintro ⟨hb, hj⟩
    exact ⟨by omega, by omega, by omega, by omega⟩
private theorem card_slots (b j : ℕ) : (slots b j).card = K1_13.symbols b j := by
  simp only [slots, K1_13.symbols, Finset.card_sigma, Finset.card_range]
private def slotOf (e : JetExp) : Slot := ⟨e 3, e 2, e 1, e 0⟩
private def exponentOf (q : Slot) : JetExp :=
  Finsupp.equivFunOnFinite.symm ![q.2.2.2, q.2.2.1, q.2.1, q.1]
private theorem grade_eq (e : JetExp) : e.weight gradeWeight = slotGrade (slotOf e) := by
  simp [Finsupp.weight_eq_sum, Fin.sum_univ_succ, gradeWeight, slotGrade, slotOf, Nat.add_assoc]
private theorem weight_eq (e : JetExp) : e.weight oldWeight = slotWeight (slotOf e) := by
  simp [Finsupp.weight_eq_sum, Fin.sum_univ_succ, oldWeight, slotWeight, slotOf]
  ring
private theorem exponentOf_slotOf (e : JetExp) : exponentOf (slotOf e) = e := by
  ext i
  fin_cases i <;> simp [exponentOf, slotOf]
private theorem slotOf_exponentOf (q : Slot) : slotOf (exponentOf q) = q := by
  rcases q with ⟨z, y, x, a⟩
  simp [slotOf, exponentOf]
private theorem card_slot_fiber (b j d : ℕ) (hd : d ≤ b) :
    ((slots b j).filter (fun q => slotGrade q = d)).card =
      (cumulativeColumns d j).card := by
  apply Finset.card_nbij' exponentOf slotOf
  · intro q hq
    obtain ⟨hmem, hgrade⟩ := Finset.mem_filter.mp hq
    have hw := (mem_slots q b j).mp hmem
    apply mem_cumulativeColumns.mpr
    change ((exponentOf q).weight gradeWeight : ℤ) = d ∧
      ((exponentOf q).weight oldWeight : ℤ) ≤ j
    rw [grade_eq, weight_eq, slotOf_exponentOf]
    exact ⟨by exact_mod_cast hgrade, by exact_mod_cast hw.2⟩
  · intro e he
    have hmem := mem_cumulativeColumns.mp he
    change (e.weight gradeWeight : ℤ) = d ∧ (e.weight oldWeight : ℤ) ≤ j at hmem
    rw [grade_eq, weight_eq] at hmem
    refine Finset.mem_filter.mpr ⟨(mem_slots _ b j).mpr ⟨?_, ?_⟩, ?_⟩
    · omega
    · omega
    · omega
  · exact fun q _ => slotOf_exponentOf q
  · exact fun e _ => exponentOf_slotOf e
private theorem symbols_eq_sum (b j : ℕ) :
    (K1_13.symbols b j : ℤ) =
      ∑ d ∈ Finset.range (b + 1), ((cumulativeColumns d j).card : ℤ) := by
  rw [← Nat.cast_sum]
  congr 1
  rw [← card_slots]
  calc
    _ = ∑ d ∈ Finset.range (b + 1), ((slots b j).filter (fun q => slotGrade q = d)).card := by
      apply Finset.card_eq_sum_card_fiberwise
      intro q hq
      have hg := ((mem_slots q b j).mp hq).1
      exact Finset.mem_range.mpr (by omega)
    _ = _ := Finset.sum_congr rfl fun d hd =>
      card_slot_fiber b j d (by simpa using Finset.mem_range.mp hd)

theorem cumulative_fast (b j : ℕ) :
    ∑ d ∈ range (b+1), cumulative (d : ℤ) (j : ℤ) = K1_13_8.fastSymbols b j := by
  rw [← symbols_eq_fast]
  rw [symbols_eq_sum]
  apply sum_congr rfl
  intro d _
  exact (K1_13_2_2_2.proof d j).symm

private theorem cumulative_of_index_le {d j : ℤ} (h0 : 0 ≤ j) (h : j ≤ d) :
    cumulative d j = denominator j := by
  have hd : ¬ d < 0 := by omega
  have hj : ¬ j < 0 := by omega
  have hmin : min j (3*d) = j := min_eq_left (by omega)
  have h1 : j-d-1 < 0 := by omega
  have h2 : j-d-2 < 0 := by omega
  have h3 : j-d-3 < 0 := by omega
  have h4 : j-2*d-3 < 0 := by omega
  have h5 : j-2*d-4 < 0 := by omega
  have h6 : j-2*d-5 < 0 := by omega
  have h7 : j-3*d-6 < 0 := by omega
  simp [cumulative,hd,hj,hmin,denominator,h1,h2,h3,h4,h5,h6,h7]

theorem capped_stable {d q j : ℕ} (hj : j ≤ d) (hd : d ≤ q) :
    cappedCount (d : ℤ) (j : ℤ) 500 = cappedCount (q : ℤ) (j : ℤ) 500 := by
  have hdj : (j : ℤ) ≤ (d : ℤ) := by exact_mod_cast hj
  have hdq : (d : ℤ) ≤ (q : ℤ) := by exact_mod_cast hd
  have h0 : 0 ≤ (j : ℤ) := by positivity
  unfold cappedCount
  rw [if_neg (by norm_num : ¬ (500 : ℤ) < 0),
    cumulative_of_index_le h0 hdj, cumulative_of_index_le h0 (hdj.trans hdq)]
  congr 1
  by_cases h : (j : ℤ) - 3*(500+1) < 0
  · have hjneg : j < 1503 := by omega
    simp [cumulative, hjneg]
  · rw [cumulative_of_index_le (by omega : 0 ≤ (j : ℤ) - 3*(500+1)) (by omega),
        cumulative_of_index_le (by omega : 0 ≤ (j : ℤ) - 3*(500+1)) (by omega)]

private theorem shift_grade (b j : ℕ) :
    (∑ q ∈ range (b+1), cumulative ((q : ℤ)-501) ((j : ℤ)-1503)) =
      if 501 ≤ b ∧ 1503 ≤ j then (K1_13_8.fastSymbols (b-501) (j-1503) : ℤ) else 0 := by
  by_cases hj : 1503 ≤ j
  · by_cases hb : 501 ≤ b
    · have hB : b+1 = 501+(b-501+1) := by omega
      rw [if_pos ⟨hb,hj⟩, hB, sum_range_add]
      have hzero : (∑ q ∈ range 501, cumulative ((q : ℤ)-501) ((j : ℤ)-1503)) = 0 := by
        apply sum_eq_zero
        intro q hq
        have he := mem_range.mp hq
        simp [cumulative, show (q : ℤ)-501 < 0 by omega]
      rw [hzero,zero_add,← cumulative_fast]
      apply sum_congr rfl
      intro q _
      have hq : (((501+q : ℕ) : ℤ)-501) = q := by omega
      rw [hq, Int.ofNat_sub hj]
      rfl
    · rw [if_neg (fun h => hb h.1)]
      apply sum_eq_zero
      intro q hq
      have he := mem_range.mp hq
      simp [cumulative, show (q : ℤ)-501 < 0 by omega]
  · rw [if_neg (fun h => hj h.2)]
    apply sum_eq_zero
    intro q _
    simp [cumulative, show (j : ℤ)-1503 < 0 by omega]

def fastPrefix (b j : ℕ) : ℤ :=
  (K1_13_8.fastSymbols b j : ℤ) -
    (if 501 ≤ b ∧ 1503 ≤ j then (K1_13_8.fastSymbols (b-501) (j-1503) : ℤ) else 0)

theorem exact_prefix (b j : ℕ) (hb : b ≤ 3513) (hj : j ≤ 1679) :
    (∑ q ∈ range (b+1), cappedCount (ExpandedColumns6970.gradeCap q) j 500) = fastPrefix b j := by
  calc
    _ = ∑ q ∈ range (b+1), cappedCount (q : ℤ) j 500 := by
      apply sum_congr rfl
      intro q hq
      have hq' := mem_range.mp hq
      rw [ExpandedColumns6970.gradeCap, ExpandedTaper6970.cap, if_pos (show q < 3514 by omega)]
      by_cases hq0 : q ≤ 1679
      · rw [min_eq_left hq0]
      · rw [min_eq_right (by omega : 1679 ≤ q)]
        exact capped_stable hj (by omega)
    _ = _ := by
      unfold fastPrefix
      rw [← cumulative_fast, ← shift_grade]
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro q _
      unfold cappedCount
      norm_num <;> congr 1 <;> ring

end
end Height2307WidePrefix

end Merged_Z6970H2307WidePrefix

-- merged module Z6970H2307OrderEval
section Merged_Z6970H2307OrderEval

set_option autoImplicit false
set_option Elab.async false

namespace Height2307WidePrefix
def upperTail (w j : ℕ) : ℕ → ℕ → ℕ → ℤ
  | 0, _, _ => 0
  | fuel+1, start, span =>
    if span=0 then 0 else
      let take := min w span
      (take : ℤ) * Low6969GateCell.cappedN (ExpandedTaper6970.cap start) j 500 +
        upperTail w j fuel (start+take) (span-take)

def countUpper (b j w : ℕ) : ℤ :=
  fastPrefix (min b 3513) j + upperTail w j 512 3514 (b-3513)

end Height2307WidePrefix

namespace Height2307Orders
open K1_13 (Shape)
open Height2307WidePrefix
open scoped BigOperators

def upperRemaining (stride b j : ℕ) : ℕ :=
  if b≤4024 ∧ j≤1679 then
    if b=0 ∧ j=0 then 427286700047
    else (countUpper (4024-b) (1679-j) stride).toNat
  else 0

def upperTerm (stride : ℕ) (r x : Shape) (L k : ℕ) : ℕ :=
  upperRemaining stride ((k+1)*r.b+(k+1-L)*x.b) ((k+1)*r.j+(k+1-L)*x.j)

def upperMass (stride : ℕ) (r x : Shape) (L : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (L+1679/(r.j+x.j)), upperTerm stride r x L k

def checked (r : Shape) (p : Threshold) : Bool :=
  decide (0 < p.m ∧ 0 < p.j ∧ 0 < p.stride ∧
    upperMass p.stride r ⟨p.b,p.j,0⟩ (p.m-1) < 21230822871131)

end Height2307Orders

end Merged_Z6970H2307OrderEval

-- merged module FadicChunk
section Merged_FadicChunk

set_option Elab.async false

-- merged module FadicDegree
section Merged_FadicDegree
set_option Elab.async false

-- merged module FadicCount
section Merged_FadicCount
set_option autoImplicit false
namespace FadicGate
open K1_13_2 (cappedCount cumulative denominator)
open K1_13_2_2 (JetExp oldWeight gradeWeight cumulativeColumns cumulativeExponents
  mem_cumulativeColumns)
open scoped BigOperators
open Finset
open K1_13_2_2_3 (cappedColumns mem_cappedColumns capped_card)
open K1_13_2_2_3 (cappedColumns mem_cappedColumns capped_card)
open TaperColumns (sumGrade sumOld)
end FadicGate

end Merged_FadicCount

-- merged module FadicSpace
section Merged_FadicSpace
set_option autoImplicit false
namespace FadicGate
open K1_13_2_2 (JetExp oldWeight gradeWeight)
open TaperColumns (jetExponents)
open MvPolynomial
open scoped BigOperators
open Finset
theorem weight_four (w : Fin 4 → ℕ) (m : JetExp) :
    Finsupp.weight w m = m 0 * w 0 + m 1 * w 1 + m 2 * w 2 + m 3 * w 3 := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp [Fin.sum_univ_four]
theorem w_grade (m : JetExp) : Finsupp.weight gradeWeight m = m 0 + m 1 + m 2 + m 3 := by
  rw [weight_four]; simp [gradeWeight]
theorem w_old (m : JetExp) : Finsupp.weight oldWeight m = m 1 + 2 * m 2 + 3 * m 3 := by
  rw [weight_four]; simp [oldWeight]; omega
section Field
variable {𝕜 : Type*} [Field 𝕜]
local notation "R" => MvPolynomial (Fin 4) 𝕜
def DepthOK (xb xj r a : ℕ) : Prop :=
  3 * a ≤ r ∧ a < r ∧ a * xb ≤ 4012 ∧ a * xj ≤ 1650 ∧ a * (26 * xb + 25 * xj) ≤ 131312
instance (xb xj r a : ℕ) : Decidable (DepthOK xb xj r a) := by unfold DepthOK; infer_instance
end Field
end FadicGate

end Merged_FadicSpace

-- merged module FadicGateDim
section Merged_FadicGateDim
set_option autoImplicit false
namespace FadicGate
open K1_13_2_2 (JetExp oldWeight gradeWeight)
open TaperColumns (jetExponents jetColumns)
open MvPolynomial
open scoped BigOperators
open Finset
def IsFull (σb σj σt r : ℕ) : Prop := 4012 ≤ r * σb ∧ 1650 ≤ r * σj ∧ 550 ≤ r * σt
instance (σb σj σt r : ℕ) : Decidable (IsFull σb σj σt r) := by unfold IsFull; infer_instance
section Field
variable {𝕜 : Type*} [Field 𝕜]
end Field
end FadicGate

end Merged_FadicGateDim

-- merged module FadicVar
section Merged_FadicVar
set_option autoImplicit false
namespace FadicGate
open K1_13_2_2 (JetExp oldWeight gradeWeight)
open TaperColumns (jetExponents jetColumns)
open MvPolynomial
open scoped BigOperators
open Finset
def BoxOK (bh jh H a B J : ℕ) : Prop := B + a * bh ≤ 4012 ∧ J + a * jh ≤ 1650 ∧ a * H ≤ 131312
instance (bh jh H a B J : ℕ) : Decidable (BoxOK bh jh H a B J) := by unfold BoxOK; infer_instance
section Field
variable {𝕜 : Type*} [Field 𝕜]
local notation "R" => MvPolynomial (Fin 4) 𝕜
end Field
end FadicGate

end Merged_FadicVar

-- merged module FadicDegree
section Merged_FadicDegree
set_option autoImplicit false
namespace FadicGate
open K1_13_2_2 (JetExp oldWeight gradeWeight)
open MvPolynomial
open scoped BigOperators
variable {R : Type*} [CommSemiring R]
end FadicGate

end Merged_FadicDegree

end Merged_FadicDegree

-- merged module FadicChunk
section Merged_FadicChunk
set_option Elab.async false
set_option autoImplicit false
namespace FadicGate
open K1_13_2 (cappedCount)
open K1_13_2_2 (JetExp oldWeight gradeWeight cumulativeColumns cumulativeExponents
  mem_cumulativeColumns)
open scoped BigOperators
open Finset
open K1_13_2_2_3 (cappedColumns mem_cappedColumns capped_card)
open K1_13_2_2_3 (cappedColumns mem_cappedColumns capped_card)
theorem cappedCount_mono {d d' : ℕ} (hd : d ≤ d') (u t : ℤ) :
    cappedCount d u t ≤ cappedCount d' u t := by
  rw [← capped_card K1_13_2_2_2.proof, ← capped_card K1_13_2_2_2.proof]
  have hcard : (cappedColumns d u t).card ≤ (cappedColumns d' u t).card := by
    let shift : JetExp → JetExp := fun e => e + Finsupp.single 0 (d' - d)
    apply Finset.card_le_card_of_injOn shift
    · intro e he
      obtain ⟨hj, ht⟩ := mem_cappedColumns.mp he
      obtain ⟨hg, hi⟩ := mem_cumulativeColumns.mp hj
      have hg' : ((Finsupp.weight gradeWeight e : ℕ) : ℤ) = (d : ℤ) := hg
      have hi' : ((Finsupp.weight oldWeight e : ℕ) : ℤ) ≤ u := hi
      apply mem_cappedColumns.mpr
      have e0 : shift e 0 = e 0 + (d' - d) := by simp [shift]
      have e1 : shift e 1 = e 1 := by simp [shift]
      have e2 : shift e 2 = e 2 := by simp [shift]
      have e3 : shift e 3 = e 3 := by simp [shift]
      refine ⟨mem_cumulativeColumns.mpr ⟨?_, ?_⟩, ?_⟩
      · change ((Finsupp.weight gradeWeight (shift e) : ℕ) : ℤ) = (d' : ℤ)
        rw [w_grade, e0, e1, e2, e3]
        rw [w_grade] at hg'
        push_cast at hg' ⊢
        omega
      · change ((Finsupp.weight oldWeight (shift e) : ℕ) : ℤ) ≤ u
        rw [w_old, e1, e2, e3, ← w_old]
        exact hi'
      · change ((shift e 3 : ℕ) : ℤ) ≤ t
        rw [e3]
        exact ht
    · intro x _ y _ hxy
      exact add_right_cancel hxy
  exact_mod_cast hcard
end FadicGate

end Merged_FadicChunk

end Merged_FadicChunk

-- merged module Z6970H2307WideUpper
section Merged_Z6970H2307WideUpper

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

namespace Height2307WidePrefix
open K1_13_2 Finset
open scoped BigOperators

def tailSum (j start span : ℕ) : ℤ :=
  ∑ q ∈ range span, cappedCount (ExpandedColumns6970.gradeCap (start+q)) j 500

private theorem tail_split (j start a b : ℕ) :
    tailSum j start (a+b) = tailSum j start a + tailSum j (start+a) b := by
  unfold tailSum
  rw [sum_range_add]
  simp only [Nat.add_assoc]

private theorem upperTail_empty (w j fuel start : ℕ) : upperTail w j fuel start 0 = 0 := by
  cases fuel <;> simp [upperTail]

theorem tail_le (w j fuel start span : ℕ) (hw : 0<w) (hspan : span≤fuel) :
    tailSum j start span ≤ upperTail w j fuel start span := by
  induction fuel generalizing start span with
  | zero =>
    have hz : span=0 := by omega
    simp [hz,upperTail,tailSum]
  | succ fuel ih =>
    by_cases hz : span=0
    · simp [hz,upperTail,tailSum]
    let take := min w span
    have ht0 : 0<take := by dsimp [take]; omega
    have ht : take≤span := min_le_right _ _
    have hleft : span-take≤fuel := by omega
    have hsplit : span=take+(span-take) := by omega
    calc
      tailSum j start span =
          tailSum j start take + tailSum j (start+take) (span-take) := by
            conv_lhs => rw [hsplit]
            exact tail_split j start take (span-take)
      _ ≤ (take : ℤ) * Low6969GateCell.cappedN (ExpandedTaper6970.cap start) j 500 +
          upperTail w j fuel (start+take) (span-take) := by
            apply add_le_add _ (ih (start+take) (span-take) hleft)
            unfold tailSum
            rw [← Low6969GateCell.capped_eq]
            calc
              _ ≤ ∑ q ∈ range take, cappedCount (ExpandedTaper6970.cap start) j 500 := by
                apply sum_le_sum
                intro q _
                apply FadicGate.cappedCount_mono
                exact (min_le_right _ _).trans
                  (ExpandedShape6970.cap_antitone (Nat.le_add_right _ _))
              _ = _ := by simp [nsmul_eq_mul]
      _ = upperTail w j (fuel+1) start span := by simp only [upperTail,if_neg hz,take]

theorem count_le_upper (b j w : ℕ) (hb : b≤4024) (hj : j≤1679) (hw : 0<w) :
    (∑ q ∈ range (b+1), cappedCount (ExpandedColumns6970.gradeCap q) j 500) ≤
      countUpper b j w := by
  by_cases h : b≤3513
  · rw [exact_prefix b j h hj]
    simp [countUpper,min_eq_left h,Nat.sub_eq_zero_of_le h,upperTail_empty]
  · have hB : b+1=3514+(b-3513) := by omega
    rw [hB,sum_range_add]
    change (∑ q ∈ range (3513+1), cappedCount (ExpandedColumns6970.gradeCap q) j 500) +
      tailSum j 3514 (b-3513) ≤ countUpper b j w
    rw [exact_prefix 3513 j le_rfl hj, countUpper, min_eq_right (by omega : 3513≤b)]
    have hspan : b-3513 ≤ 512 := by omega
    exact add_le_add_right (tail_le w j 512 3514 (b-3513) hw hspan) _

end Height2307WidePrefix

end Merged_Z6970H2307WideUpper

-- merged module Z6970H2307OrderCore
section Merged_Z6970H2307OrderCore

set_option autoImplicit false
set_option Elab.async false

namespace Height2307Orders
open K1_13 (Shape)
open Height2307WidePrefix
open Height2307Inventory (layerTerm availableMass)
open Height2307Cofactor (remaining)
open scoped BigOperators

private theorem remaining_full : remaining 0 0 = 427286700047 := by
  simp only [Height2307Cofactor.remaining, Nat.zero_le, and_true, if_true, Nat.sub_zero]
  change ExpandedGateBox6970.ambCount 4024 1679 500 = 427286700047
  unfold ExpandedGateBox6970.ambCount
  have h : (ExpandedColumns6970.jetColumns.filter (ExpandedGateBox6970.fitsBox 4024 1679 500)) =
      ExpandedColumns6970.jetColumns := by
    apply Finset.filter_true_of_mem
    intro m hm
    have h := ExpandedColumns6970.jetExponents_finite.mem_toFinset.mp hm
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  rw [h]
  exact ExpandedShape6970.jet_count

theorem remaining_le_upper {stride b j : ℕ} (hw : 0<stride) :
    remaining b j ≤ upperRemaining stride b j := by
  unfold upperRemaining
  by_cases h : b≤4024 ∧ j≤1679
  · rw [if_pos h]
    by_cases hz : b=0 ∧ j=0
    · obtain ⟨rfl,rfl⟩ := hz
      simpa using remaining_full.le
    · rw [if_neg hz]
      have hb : 4024-b ≤ 4024 := Nat.sub_le _ _
      have hj : 1679-j ≤ 1679 := Nat.sub_le _ _
      have hsum := count_le_upper (4024-b) (1679-j) stride hb hj hw
      have hmass : (remaining b j : ℤ) =
          ∑ q ∈ Finset.range ((4024-b)+1), K1_13_2.cappedCount (ExpandedColumns6970.gradeCap q) (1679-j : ℕ) 500 := by
        unfold Height2307Cofactor.remaining
        rw [if_pos h]
        change (ExpandedGateBox6970.ambCount (4024-b) (1679-j) 500 : ℤ) = _
        rw [← ExpandedExactAmbient6970.count_eq]
        unfold ExpandedExactAmbient6970.count ExpandedExactAmbient6970.bound ExpandedExactAmbient6970.index
        rw [min_eq_right (by omega : (4024-b)+1≤4025), min_eq_right hj]
        simp only [min_self]
        rw [Low6969GateCell.sumUpTo_eq]
        exact Finset.sum_congr rfl (fun _ _ => (Low6969GateCell.capped_eq _ _ _).symm)
      rw [← hmass] at hsum
      simpa using Int.toNat_le_toNat hsum
  · simp [Height2307Cofactor.remaining,h]

theorem available_le_upper {stride : ℕ} (hw : 0<stride) (r x : Shape) (L : ℕ) :
    availableMass r x L ≤ upperMass stride r x L :=
  Finset.sum_le_sum (fun _ _ => remaining_le_upper hw)

private def ValidOrder (r x : Shape) (m : ℕ) : Prop :=
  0<m ∧ (m=1 ∨ availableMass r x (m-1) < 21230822871131)

private theorem lookup_valid (r x : Shape) (rows : List Threshold)
    (hcheck : rows.all (checked r) = true) : ValidOrder r x (lookup x.b x.j rows) := by
  induction rows with
  | nil => exact ⟨Nat.zero_lt_one,Or.inl rfl⟩
  | cons p rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hcheck
    let chosen := if p.b≤x.b ∧ p.j≤x.j then p.m else 1
    change ValidOrder r x (max chosen (lookup x.b x.j rest))
    have hr := ih hcheck.2
    have hc : ValidOrder r x chosen := by
      dsimp [chosen]
      split
      · rename_i fits
        have rc := of_decide_eq_true hcheck.1
        refine ⟨rc.1,Or.inr ?_⟩
        let y : Shape := ⟨p.b,p.j,0⟩
        have hj : 0<r.j+y.j := by have := rc.2.1; dsimp [y]; omega
        have hanti := Height2307Inventory.availableMass_anti_right
          (r := r) (x := y) (x' := x) (L := p.m-1) hj fits
        exact (hanti.trans (available_le_upper rc.2.2.1 r y (p.m-1))).trans_lt rc.2.2.2
      · exact ⟨by decide,Or.inl rfl⟩
    rcases le_total chosen (lookup x.b x.j rest) with h | h
    · simpa only [max_eq_right h] using hr
    · simpa only [max_eq_left h] using hc

theorem lookup_order_valid (r x : Shape) (rows : List Threshold)
    (hcheck : rows.all (checked r) = true) :
    0 < lookup x.b x.j rows ∧
    (lookup x.b x.j rows = 1 ∨ availableMass r x (lookup x.b x.j rows-1) < 21230822871131) :=
  lookup_valid r x rows hcheck


end Height2307Orders

end Merged_Z6970H2307OrderCore

-- merged module Z6970H2307OrderExclusions
section Merged_Z6970H2307OrderExclusions

set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Height2307Orders

private theorem excludeB28J3Part0 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 (0+k)) = 4723824006005 := by
  decide +kernel

private theorem excludeB28J3Part12 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 (12+k)) = 3967401426088 := by
  decide +kernel

private theorem excludeB28J3Part24 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 (24+k)) = 3282122188425 := by
  decide +kernel

private theorem excludeB28J3Part36 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 (36+k)) = 2664367491117 := by
  decide +kernel

private theorem excludeB28J3Part48 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 (48+k)) = 2110423332153 := by
  decide +kernel

private theorem excludeB28J3Part60 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 (60+k)) = 1616565572759 := by
  decide +kernel

private theorem excludeB28J3Part72 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 (72+k)) = 1179016145975 := by
  decide +kernel

private theorem excludeB28J3Part84 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 (84+k)) = 794018339647 := by
  decide +kernel

private theorem excludeB28J3Part96 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 (96+k)) = 459055275198 := by
  decide +kernel

private theorem excludeB28J3Part108 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 (108+k)) = 188316132498 := by
  decide +kernel

private theorem excludeB28J3Part120 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 (120+k)) = 33619267392 := by
  decide +kernel

private theorem excludeB28J3Part132 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 (132+k)) = 939016463 := by
  decide +kernel

private theorem excludeB28J3Part144 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 (144+k)) = 0 := by
  decide +kernel

private theorem excludeB28J3Part156 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 (156+k)) = 0 := by
  decide +kernel

private theorem excludeB28J3Part168 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 (168+k)) = 0 := by
  decide +kernel

private theorem excludeB28J3Part180 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 (180+k)) = 0 := by
  decide +kernel

private theorem excludeB28J3Part192 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 (192+k)) = 0 := by
  decide +kernel

private theorem excludeB28J3Part204 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 (204+k)) = 0 := by
  decide +kernel

private theorem excludeB28J3Part216 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 (216+k)) = 0 := by
  decide +kernel

private theorem excludeB28J3Part228 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 (228+k)) = 0 := by
  decide +kernel

private theorem excludeB28J3Part240 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 (240+k)) = 0 := by
  decide +kernel

private theorem excludeB28J3Part252 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 (252+k)) = 0 := by
  decide +kernel

private theorem excludeB28J3Part264 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 (264+k)) = 0 := by
  decide +kernel

private theorem excludeB28J3Part276 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 (276+k)) = 0 := by
  decide +kernel

private theorem excludeB28J3Part288 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 (288+k)) = 0 := by
  decide +kernel

private theorem excludeB28J3Part300 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 (300+k)) = 0 := by
  decide +kernel

private theorem excludeB28J3Part312 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 (312+k)) = 0 := by
  decide +kernel

private theorem excludeB28J3Part324 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 (324+k)) = 0 := by
  decide +kernel

private theorem excludeB28J3Part336 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 (336+k)) = 0 := by
  decide +kernel

private theorem excludeB28J3Part348 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 (348+k)) = 0 := by
  decide +kernel

private theorem excludeB28J3Part360 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 (360+k)) = 0 := by
  decide +kernel

private theorem excludeB28J3Part372 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 (372+k)) = 0 := by
  decide +kernel

private theorem excludeB28J3Part384 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 (384+k)) = 0 := by
  decide +kernel

private theorem excludeB28J3Part396 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 (396+k)) = 0 := by
  decide +kernel

private theorem excludeB28J3Part408 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 (408+k)) = 0 := by
  decide +kernel

private theorem excludeB28J3Part420 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 (420+k)) = 0 := by
  decide +kernel

private theorem excludeB28J3Part432 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 (432+k)) = 0 := by
  decide +kernel

private theorem excludeB28J3Part444 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 (444+k)) = 0 := by
  decide +kernel

private theorem excludeB28J3Part456 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 (456+k)) = 0 := by
  decide +kernel

private theorem excludeB28J3Part468 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 (468+k)) = 0 := by
  decide +kernel

private theorem excludeB28J3Part480 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 (480+k)) = 0 := by
  decide +kernel

private theorem excludeB28J3Part492 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 (492+k)) = 0 := by
  decide +kernel

private theorem excludeB28J3Part504 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 (504+k)) = 0 := by
  decide +kernel

private theorem excludeB28J3Part516 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 (516+k)) = 0 := by
  decide +kernel

private theorem excludeB28J3Part528 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 (528+k)) = 0 := by
  decide +kernel

private theorem excludeB28J3Part540 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 (540+k)) = 0 := by
  decide +kernel

private theorem excludeB28J3Part552 :
    (∑ k ∈ Finset.range 7, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 (552+k)) = 0 := by
  decide +kernel

theorem excludeB28J3 :
    Height2307Inventory.availableMass ⟨28,3,1⟩ ⟨0,0,0⟩ 0 < 21230822871131 := by
  refine lt_of_le_of_lt (available_le_upper (stride := 512) (by decide) ⟨28,3,1⟩ ⟨0,0,0⟩ 0) ?_
  have h0 : (∑ k ∈ Finset.range 0, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 k) = 0 := rfl
  have h12 : (∑ k ∈ Finset.range 12, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 k) = 4723824006005 := by
    rw [show (12 : ℕ) = 0+12 by rfl, Finset.sum_range_add, h0, excludeB28J3Part0]
  have h24 : (∑ k ∈ Finset.range 24, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 k) = 8691225432093 := by
    rw [show (24 : ℕ) = 12+12 by rfl, Finset.sum_range_add, h12, excludeB28J3Part12]
  have h36 : (∑ k ∈ Finset.range 36, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 k) = 11973347620518 := by
    rw [show (36 : ℕ) = 24+12 by rfl, Finset.sum_range_add, h24, excludeB28J3Part24]
  have h48 : (∑ k ∈ Finset.range 48, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 k) = 14637715111635 := by
    rw [show (48 : ℕ) = 36+12 by rfl, Finset.sum_range_add, h36, excludeB28J3Part36]
  have h60 : (∑ k ∈ Finset.range 60, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 k) = 16748138443788 := by
    rw [show (60 : ℕ) = 48+12 by rfl, Finset.sum_range_add, h48, excludeB28J3Part48]
  have h72 : (∑ k ∈ Finset.range 72, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 k) = 18364704016547 := by
    rw [show (72 : ℕ) = 60+12 by rfl, Finset.sum_range_add, h60, excludeB28J3Part60]
  have h84 : (∑ k ∈ Finset.range 84, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 k) = 19543720162522 := by
    rw [show (84 : ℕ) = 72+12 by rfl, Finset.sum_range_add, h72, excludeB28J3Part72]
  have h96 : (∑ k ∈ Finset.range 96, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 k) = 20337738502169 := by
    rw [show (96 : ℕ) = 84+12 by rfl, Finset.sum_range_add, h84, excludeB28J3Part84]
  have h108 : (∑ k ∈ Finset.range 108, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 k) = 20796793777367 := by
    rw [show (108 : ℕ) = 96+12 by rfl, Finset.sum_range_add, h96, excludeB28J3Part96]
  have h120 : (∑ k ∈ Finset.range 120, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 k) = 20985109909865 := by
    rw [show (120 : ℕ) = 108+12 by rfl, Finset.sum_range_add, h108, excludeB28J3Part108]
  have h132 : (∑ k ∈ Finset.range 132, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 k) = 21018729177257 := by
    rw [show (132 : ℕ) = 120+12 by rfl, Finset.sum_range_add, h120, excludeB28J3Part120]
  have h144 : (∑ k ∈ Finset.range 144, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 k) = 21019668193720 := by
    rw [show (144 : ℕ) = 132+12 by rfl, Finset.sum_range_add, h132, excludeB28J3Part132]
  have h156 : (∑ k ∈ Finset.range 156, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 k) = 21019668193720 := by
    rw [show (156 : ℕ) = 144+12 by rfl, Finset.sum_range_add, h144, excludeB28J3Part144]
  have h168 : (∑ k ∈ Finset.range 168, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 k) = 21019668193720 := by
    rw [show (168 : ℕ) = 156+12 by rfl, Finset.sum_range_add, h156, excludeB28J3Part156]
  have h180 : (∑ k ∈ Finset.range 180, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 k) = 21019668193720 := by
    rw [show (180 : ℕ) = 168+12 by rfl, Finset.sum_range_add, h168, excludeB28J3Part168]
  have h192 : (∑ k ∈ Finset.range 192, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 k) = 21019668193720 := by
    rw [show (192 : ℕ) = 180+12 by rfl, Finset.sum_range_add, h180, excludeB28J3Part180]
  have h204 : (∑ k ∈ Finset.range 204, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 k) = 21019668193720 := by
    rw [show (204 : ℕ) = 192+12 by rfl, Finset.sum_range_add, h192, excludeB28J3Part192]
  have h216 : (∑ k ∈ Finset.range 216, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 k) = 21019668193720 := by
    rw [show (216 : ℕ) = 204+12 by rfl, Finset.sum_range_add, h204, excludeB28J3Part204]
  have h228 : (∑ k ∈ Finset.range 228, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 k) = 21019668193720 := by
    rw [show (228 : ℕ) = 216+12 by rfl, Finset.sum_range_add, h216, excludeB28J3Part216]
  have h240 : (∑ k ∈ Finset.range 240, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 k) = 21019668193720 := by
    rw [show (240 : ℕ) = 228+12 by rfl, Finset.sum_range_add, h228, excludeB28J3Part228]
  have h252 : (∑ k ∈ Finset.range 252, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 k) = 21019668193720 := by
    rw [show (252 : ℕ) = 240+12 by rfl, Finset.sum_range_add, h240, excludeB28J3Part240]
  have h264 : (∑ k ∈ Finset.range 264, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 k) = 21019668193720 := by
    rw [show (264 : ℕ) = 252+12 by rfl, Finset.sum_range_add, h252, excludeB28J3Part252]
  have h276 : (∑ k ∈ Finset.range 276, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 k) = 21019668193720 := by
    rw [show (276 : ℕ) = 264+12 by rfl, Finset.sum_range_add, h264, excludeB28J3Part264]
  have h288 : (∑ k ∈ Finset.range 288, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 k) = 21019668193720 := by
    rw [show (288 : ℕ) = 276+12 by rfl, Finset.sum_range_add, h276, excludeB28J3Part276]
  have h300 : (∑ k ∈ Finset.range 300, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 k) = 21019668193720 := by
    rw [show (300 : ℕ) = 288+12 by rfl, Finset.sum_range_add, h288, excludeB28J3Part288]
  have h312 : (∑ k ∈ Finset.range 312, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 k) = 21019668193720 := by
    rw [show (312 : ℕ) = 300+12 by rfl, Finset.sum_range_add, h300, excludeB28J3Part300]
  have h324 : (∑ k ∈ Finset.range 324, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 k) = 21019668193720 := by
    rw [show (324 : ℕ) = 312+12 by rfl, Finset.sum_range_add, h312, excludeB28J3Part312]
  have h336 : (∑ k ∈ Finset.range 336, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 k) = 21019668193720 := by
    rw [show (336 : ℕ) = 324+12 by rfl, Finset.sum_range_add, h324, excludeB28J3Part324]
  have h348 : (∑ k ∈ Finset.range 348, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 k) = 21019668193720 := by
    rw [show (348 : ℕ) = 336+12 by rfl, Finset.sum_range_add, h336, excludeB28J3Part336]
  have h360 : (∑ k ∈ Finset.range 360, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 k) = 21019668193720 := by
    rw [show (360 : ℕ) = 348+12 by rfl, Finset.sum_range_add, h348, excludeB28J3Part348]
  have h372 : (∑ k ∈ Finset.range 372, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 k) = 21019668193720 := by
    rw [show (372 : ℕ) = 360+12 by rfl, Finset.sum_range_add, h360, excludeB28J3Part360]
  have h384 : (∑ k ∈ Finset.range 384, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 k) = 21019668193720 := by
    rw [show (384 : ℕ) = 372+12 by rfl, Finset.sum_range_add, h372, excludeB28J3Part372]
  have h396 : (∑ k ∈ Finset.range 396, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 k) = 21019668193720 := by
    rw [show (396 : ℕ) = 384+12 by rfl, Finset.sum_range_add, h384, excludeB28J3Part384]
  have h408 : (∑ k ∈ Finset.range 408, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 k) = 21019668193720 := by
    rw [show (408 : ℕ) = 396+12 by rfl, Finset.sum_range_add, h396, excludeB28J3Part396]
  have h420 : (∑ k ∈ Finset.range 420, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 k) = 21019668193720 := by
    rw [show (420 : ℕ) = 408+12 by rfl, Finset.sum_range_add, h408, excludeB28J3Part408]
  have h432 : (∑ k ∈ Finset.range 432, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 k) = 21019668193720 := by
    rw [show (432 : ℕ) = 420+12 by rfl, Finset.sum_range_add, h420, excludeB28J3Part420]
  have h444 : (∑ k ∈ Finset.range 444, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 k) = 21019668193720 := by
    rw [show (444 : ℕ) = 432+12 by rfl, Finset.sum_range_add, h432, excludeB28J3Part432]
  have h456 : (∑ k ∈ Finset.range 456, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 k) = 21019668193720 := by
    rw [show (456 : ℕ) = 444+12 by rfl, Finset.sum_range_add, h444, excludeB28J3Part444]
  have h468 : (∑ k ∈ Finset.range 468, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 k) = 21019668193720 := by
    rw [show (468 : ℕ) = 456+12 by rfl, Finset.sum_range_add, h456, excludeB28J3Part456]
  have h480 : (∑ k ∈ Finset.range 480, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 k) = 21019668193720 := by
    rw [show (480 : ℕ) = 468+12 by rfl, Finset.sum_range_add, h468, excludeB28J3Part468]
  have h492 : (∑ k ∈ Finset.range 492, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 k) = 21019668193720 := by
    rw [show (492 : ℕ) = 480+12 by rfl, Finset.sum_range_add, h480, excludeB28J3Part480]
  have h504 : (∑ k ∈ Finset.range 504, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 k) = 21019668193720 := by
    rw [show (504 : ℕ) = 492+12 by rfl, Finset.sum_range_add, h492, excludeB28J3Part492]
  have h516 : (∑ k ∈ Finset.range 516, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 k) = 21019668193720 := by
    rw [show (516 : ℕ) = 504+12 by rfl, Finset.sum_range_add, h504, excludeB28J3Part504]
  have h528 : (∑ k ∈ Finset.range 528, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 k) = 21019668193720 := by
    rw [show (528 : ℕ) = 516+12 by rfl, Finset.sum_range_add, h516, excludeB28J3Part516]
  have h540 : (∑ k ∈ Finset.range 540, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 k) = 21019668193720 := by
    rw [show (540 : ℕ) = 528+12 by rfl, Finset.sum_range_add, h528, excludeB28J3Part528]
  have h552 : (∑ k ∈ Finset.range 552, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 k) = 21019668193720 := by
    rw [show (552 : ℕ) = 540+12 by rfl, Finset.sum_range_add, h540, excludeB28J3Part540]
  have h559 : (∑ k ∈ Finset.range 559, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 k) = 21019668193720 := by
    rw [show (559 : ℕ) = 552+7 by rfl, Finset.sum_range_add, h552, excludeB28J3Part552]
  unfold upperMass
  change (∑ k ∈ Finset.range 559, upperTerm 512 ⟨28,3,1⟩ ⟨0,0,0⟩ 0 k) < 21230822871131
  rw [h559]
  decide

private theorem excludeB3J9Part0 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨3,9,1⟩ ⟨0,0,0⟩ 0 (0+k)) = 4660414033019 := by
  decide +kernel

private theorem excludeB3J9Part12 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨3,9,1⟩ ⟨0,0,0⟩ 0 (12+k)) = 3809349478176 := by
  decide +kernel

private theorem excludeB3J9Part24 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨3,9,1⟩ ⟨0,0,0⟩ 0 (24+k)) = 3065051711646 := by
  decide +kernel

private theorem excludeB3J9Part36 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨3,9,1⟩ ⟨0,0,0⟩ 0 (36+k)) = 2422954724562 := by
  decide +kernel

private theorem excludeB3J9Part48 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨3,9,1⟩ ⟨0,0,0⟩ 0 (48+k)) = 1876085889678 := by
  decide +kernel

private theorem excludeB3J9Part60 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨3,9,1⟩ ⟨0,0,0⟩ 0 (60+k)) = 1417283324370 := by
  decide +kernel

private theorem excludeB3J9Part72 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨3,9,1⟩ ⟨0,0,0⟩ 0 (72+k)) = 1039249097118 := by
  decide +kernel

private theorem excludeB3J9Part84 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨3,9,1⟩ ⟨0,0,0⟩ 0 (84+k)) = 734549227506 := by
  decide +kernel

private theorem excludeB3J9Part96 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨3,9,1⟩ ⟨0,0,0⟩ 0 (96+k)) = 495613686222 := by
  decide +kernel

private theorem excludeB3J9Part108 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨3,9,1⟩ ⟨0,0,0⟩ 0 (108+k)) = 314736395058 := by
  decide +kernel

private theorem excludeB3J9Part120 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨3,9,1⟩ ⟨0,0,0⟩ 0 (120+k)) = 184075226910 := by
  decide +kernel

private theorem excludeB3J9Part132 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨3,9,1⟩ ⟨0,0,0⟩ 0 (132+k)) = 95652005778 := by
  decide +kernel

private theorem excludeB3J9Part144 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨3,9,1⟩ ⟨0,0,0⟩ 0 (144+k)) = 41352506766 := by
  decide +kernel

private theorem excludeB3J9Part156 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨3,9,1⟩ ⟨0,0,0⟩ 0 (156+k)) = 12926456082 := by
  decide +kernel

private theorem excludeB3J9Part168 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨3,9,1⟩ ⟨0,0,0⟩ 0 (168+k)) = 1987531038 := by
  decide +kernel

private theorem excludeB3J9Part180 :
    (∑ k ∈ Finset.range 6, upperTerm 512 ⟨3,9,1⟩ ⟨0,0,0⟩ 0 (180+k)) = 29779497 := by
  decide +kernel

theorem excludeB3J9 :
    Height2307Inventory.availableMass ⟨3,9,1⟩ ⟨0,0,0⟩ 0 < 21230822871131 := by
  refine lt_of_le_of_lt (available_le_upper (stride := 512) (by decide) ⟨3,9,1⟩ ⟨0,0,0⟩ 0) ?_
  have h0 : (∑ k ∈ Finset.range 0, upperTerm 512 ⟨3,9,1⟩ ⟨0,0,0⟩ 0 k) = 0 := rfl
  have h12 : (∑ k ∈ Finset.range 12, upperTerm 512 ⟨3,9,1⟩ ⟨0,0,0⟩ 0 k) = 4660414033019 := by
    rw [show (12 : ℕ) = 0+12 by rfl, Finset.sum_range_add, h0, excludeB3J9Part0]
  have h24 : (∑ k ∈ Finset.range 24, upperTerm 512 ⟨3,9,1⟩ ⟨0,0,0⟩ 0 k) = 8469763511195 := by
    rw [show (24 : ℕ) = 12+12 by rfl, Finset.sum_range_add, h12, excludeB3J9Part12]
  have h36 : (∑ k ∈ Finset.range 36, upperTerm 512 ⟨3,9,1⟩ ⟨0,0,0⟩ 0 k) = 11534815222841 := by
    rw [show (36 : ℕ) = 24+12 by rfl, Finset.sum_range_add, h24, excludeB3J9Part24]
  have h48 : (∑ k ∈ Finset.range 48, upperTerm 512 ⟨3,9,1⟩ ⟨0,0,0⟩ 0 k) = 13957769947403 := by
    rw [show (48 : ℕ) = 36+12 by rfl, Finset.sum_range_add, h36, excludeB3J9Part36]
  have h60 : (∑ k ∈ Finset.range 60, upperTerm 512 ⟨3,9,1⟩ ⟨0,0,0⟩ 0 k) = 15833855837081 := by
    rw [show (60 : ℕ) = 48+12 by rfl, Finset.sum_range_add, h48, excludeB3J9Part48]
  have h72 : (∑ k ∈ Finset.range 72, upperTerm 512 ⟨3,9,1⟩ ⟨0,0,0⟩ 0 k) = 17251139161451 := by
    rw [show (72 : ℕ) = 60+12 by rfl, Finset.sum_range_add, h60, excludeB3J9Part60]
  have h84 : (∑ k ∈ Finset.range 84, upperTerm 512 ⟨3,9,1⟩ ⟨0,0,0⟩ 0 k) = 18290388258569 := by
    rw [show (84 : ℕ) = 72+12 by rfl, Finset.sum_range_add, h72, excludeB3J9Part72]
  have h96 : (∑ k ∈ Finset.range 96, upperTerm 512 ⟨3,9,1⟩ ⟨0,0,0⟩ 0 k) = 19024937486075 := by
    rw [show (96 : ℕ) = 84+12 by rfl, Finset.sum_range_add, h84, excludeB3J9Part84]
  have h108 : (∑ k ∈ Finset.range 108, upperTerm 512 ⟨3,9,1⟩ ⟨0,0,0⟩ 0 k) = 19520551172297 := by
    rw [show (108 : ℕ) = 96+12 by rfl, Finset.sum_range_add, h96, excludeB3J9Part96]
  have h120 : (∑ k ∈ Finset.range 120, upperTerm 512 ⟨3,9,1⟩ ⟨0,0,0⟩ 0 k) = 19835287567355 := by
    rw [show (120 : ℕ) = 108+12 by rfl, Finset.sum_range_add, h108, excludeB3J9Part108]
  have h132 : (∑ k ∈ Finset.range 132, upperTerm 512 ⟨3,9,1⟩ ⟨0,0,0⟩ 0 k) = 20019362794265 := by
    rw [show (132 : ℕ) = 120+12 by rfl, Finset.sum_range_add, h120, excludeB3J9Part120]
  have h144 : (∑ k ∈ Finset.range 144, upperTerm 512 ⟨3,9,1⟩ ⟨0,0,0⟩ 0 k) = 20115014800043 := by
    rw [show (144 : ℕ) = 132+12 by rfl, Finset.sum_range_add, h132, excludeB3J9Part132]
  have h156 : (∑ k ∈ Finset.range 156, upperTerm 512 ⟨3,9,1⟩ ⟨0,0,0⟩ 0 k) = 20156367306809 := by
    rw [show (156 : ℕ) = 144+12 by rfl, Finset.sum_range_add, h144, excludeB3J9Part144]
  have h168 : (∑ k ∈ Finset.range 168, upperTerm 512 ⟨3,9,1⟩ ⟨0,0,0⟩ 0 k) = 20169293762891 := by
    rw [show (168 : ℕ) = 156+12 by rfl, Finset.sum_range_add, h156, excludeB3J9Part156]
  have h180 : (∑ k ∈ Finset.range 180, upperTerm 512 ⟨3,9,1⟩ ⟨0,0,0⟩ 0 k) = 20171281293929 := by
    rw [show (180 : ℕ) = 168+12 by rfl, Finset.sum_range_add, h168, excludeB3J9Part168]
  have h186 : (∑ k ∈ Finset.range 186, upperTerm 512 ⟨3,9,1⟩ ⟨0,0,0⟩ 0 k) = 20171311073426 := by
    rw [show (186 : ℕ) = 180+6 by rfl, Finset.sum_range_add, h180, excludeB3J9Part180]
  unfold upperMass
  change (∑ k ∈ Finset.range 186, upperTerm 512 ⟨3,9,1⟩ ⟨0,0,0⟩ 0 k) < 21230822871131
  rw [h186]
  decide

private theorem excludeB26J4Part0 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨26,4,1⟩ ⟨0,0,0⟩ 0 (0+k)) = 4694277181960 := by
  decide +kernel

private theorem excludeB26J4Part12 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨26,4,1⟩ ⟨0,0,0⟩ 0 (12+k)) = 3898248806631 := by
  decide +kernel

private theorem excludeB26J4Part24 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨26,4,1⟩ ⟨0,0,0⟩ 0 (24+k)) = 3193211376918 := by
  decide +kernel

private theorem excludeB26J4Part36 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨26,4,1⟩ ⟨0,0,0⟩ 0 (36+k)) = 2573267001159 := by
  decide +kernel

private theorem excludeB26J4Part48 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨26,4,1⟩ ⟨0,0,0⟩ 0 (48+k)) = 2032379064538 := by
  decide +kernel

private theorem excludeB26J4Part60 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨26,4,1⟩ ⟨0,0,0⟩ 0 (60+k)) = 1564308038378 := by
  decide +kernel

private theorem excludeB26J4Part72 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨26,4,1⟩ ⟨0,0,0⟩ 0 (72+k)) = 1162887808762 := by
  decide +kernel

private theorem excludeB26J4Part84 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨26,4,1⟩ ⟨0,0,0⟩ 0 (84+k)) = 822203399434 := by
  decide +kernel

private theorem excludeB26J4Part96 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨26,4,1⟩ ⟨0,0,0⟩ 0 (96+k)) = 536596429538 := by
  decide +kernel

private theorem excludeB26J4Part108 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨26,4,1⟩ ⟨0,0,0⟩ 0 (108+k)) = 301179222382 := by
  decide +kernel

private theorem excludeB26J4Part120 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨26,4,1⟩ ⟨0,0,0⟩ 0 (120+k)) = 120231235534 := by
  decide +kernel

private theorem excludeB26J4Part132 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨26,4,1⟩ ⟨0,0,0⟩ 0 (132+k)) = 20373686827 := by
  decide +kernel

private theorem excludeB26J4Part144 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨26,4,1⟩ ⟨0,0,0⟩ 0 (144+k)) = 452103702 := by
  decide +kernel

private theorem excludeB26J4Part156 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨26,4,1⟩ ⟨0,0,0⟩ 0 (156+k)) = 0 := by
  decide +kernel

private theorem excludeB26J4Part168 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨26,4,1⟩ ⟨0,0,0⟩ 0 (168+k)) = 0 := by
  decide +kernel

private theorem excludeB26J4Part180 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨26,4,1⟩ ⟨0,0,0⟩ 0 (180+k)) = 0 := by
  decide +kernel

private theorem excludeB26J4Part192 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨26,4,1⟩ ⟨0,0,0⟩ 0 (192+k)) = 0 := by
  decide +kernel

private theorem excludeB26J4Part204 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨26,4,1⟩ ⟨0,0,0⟩ 0 (204+k)) = 0 := by
  decide +kernel

private theorem excludeB26J4Part216 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨26,4,1⟩ ⟨0,0,0⟩ 0 (216+k)) = 0 := by
  decide +kernel

private theorem excludeB26J4Part228 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨26,4,1⟩ ⟨0,0,0⟩ 0 (228+k)) = 0 := by
  decide +kernel

private theorem excludeB26J4Part240 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨26,4,1⟩ ⟨0,0,0⟩ 0 (240+k)) = 0 := by
  decide +kernel

private theorem excludeB26J4Part252 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨26,4,1⟩ ⟨0,0,0⟩ 0 (252+k)) = 0 := by
  decide +kernel

private theorem excludeB26J4Part264 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨26,4,1⟩ ⟨0,0,0⟩ 0 (264+k)) = 0 := by
  decide +kernel

private theorem excludeB26J4Part276 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨26,4,1⟩ ⟨0,0,0⟩ 0 (276+k)) = 0 := by
  decide +kernel

private theorem excludeB26J4Part288 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨26,4,1⟩ ⟨0,0,0⟩ 0 (288+k)) = 0 := by
  decide +kernel

private theorem excludeB26J4Part300 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨26,4,1⟩ ⟨0,0,0⟩ 0 (300+k)) = 0 := by
  decide +kernel

private theorem excludeB26J4Part312 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨26,4,1⟩ ⟨0,0,0⟩ 0 (312+k)) = 0 := by
  decide +kernel

private theorem excludeB26J4Part324 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨26,4,1⟩ ⟨0,0,0⟩ 0 (324+k)) = 0 := by
  decide +kernel

private theorem excludeB26J4Part336 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨26,4,1⟩ ⟨0,0,0⟩ 0 (336+k)) = 0 := by
  decide +kernel

private theorem excludeB26J4Part348 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨26,4,1⟩ ⟨0,0,0⟩ 0 (348+k)) = 0 := by
  decide +kernel

private theorem excludeB26J4Part360 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨26,4,1⟩ ⟨0,0,0⟩ 0 (360+k)) = 0 := by
  decide +kernel

private theorem excludeB26J4Part372 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨26,4,1⟩ ⟨0,0,0⟩ 0 (372+k)) = 0 := by
  decide +kernel

private theorem excludeB26J4Part384 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨26,4,1⟩ ⟨0,0,0⟩ 0 (384+k)) = 0 := by
  decide +kernel

private theorem excludeB26J4Part396 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨26,4,1⟩ ⟨0,0,0⟩ 0 (396+k)) = 0 := by
  decide +kernel

private theorem excludeB26J4Part408 :
    (∑ k ∈ Finset.range 11, upperTerm 512 ⟨26,4,1⟩ ⟨0,0,0⟩ 0 (408+k)) = 0 := by
  decide +kernel

theorem excludeB26J4 :
    Height2307Inventory.availableMass ⟨26,4,1⟩ ⟨0,0,0⟩ 0 < 21230822871131 := by
  refine lt_of_le_of_lt (available_le_upper (stride := 512) (by decide) ⟨26,4,1⟩ ⟨0,0,0⟩ 0) ?_
  have h0 : (∑ k ∈ Finset.range 0, upperTerm 512 ⟨26,4,1⟩ ⟨0,0,0⟩ 0 k) = 0 := rfl
  have h12 : (∑ k ∈ Finset.range 12, upperTerm 512 ⟨26,4,1⟩ ⟨0,0,0⟩ 0 k) = 4694277181960 := by
    rw [show (12 : ℕ) = 0+12 by rfl, Finset.sum_range_add, h0, excludeB26J4Part0]
  have h24 : (∑ k ∈ Finset.range 24, upperTerm 512 ⟨26,4,1⟩ ⟨0,0,0⟩ 0 k) = 8592525988591 := by
    rw [show (24 : ℕ) = 12+12 by rfl, Finset.sum_range_add, h12, excludeB26J4Part12]
  have h36 : (∑ k ∈ Finset.range 36, upperTerm 512 ⟨26,4,1⟩ ⟨0,0,0⟩ 0 k) = 11785737365509 := by
    rw [show (36 : ℕ) = 24+12 by rfl, Finset.sum_range_add, h24, excludeB26J4Part24]
  have h48 : (∑ k ∈ Finset.range 48, upperTerm 512 ⟨26,4,1⟩ ⟨0,0,0⟩ 0 k) = 14359004366668 := by
    rw [show (48 : ℕ) = 36+12 by rfl, Finset.sum_range_add, h36, excludeB26J4Part36]
  have h60 : (∑ k ∈ Finset.range 60, upperTerm 512 ⟨26,4,1⟩ ⟨0,0,0⟩ 0 k) = 16391383431206 := by
    rw [show (60 : ℕ) = 48+12 by rfl, Finset.sum_range_add, h48, excludeB26J4Part48]
  have h72 : (∑ k ∈ Finset.range 72, upperTerm 512 ⟨26,4,1⟩ ⟨0,0,0⟩ 0 k) = 17955691469584 := by
    rw [show (72 : ℕ) = 60+12 by rfl, Finset.sum_range_add, h60, excludeB26J4Part60]
  have h84 : (∑ k ∈ Finset.range 84, upperTerm 512 ⟨26,4,1⟩ ⟨0,0,0⟩ 0 k) = 19118579278346 := by
    rw [show (84 : ℕ) = 72+12 by rfl, Finset.sum_range_add, h72, excludeB26J4Part72]
  have h96 : (∑ k ∈ Finset.range 96, upperTerm 512 ⟨26,4,1⟩ ⟨0,0,0⟩ 0 k) = 19940782677780 := by
    rw [show (96 : ℕ) = 84+12 by rfl, Finset.sum_range_add, h84, excludeB26J4Part84]
  have h108 : (∑ k ∈ Finset.range 108, upperTerm 512 ⟨26,4,1⟩ ⟨0,0,0⟩ 0 k) = 20477379107318 := by
    rw [show (108 : ℕ) = 96+12 by rfl, Finset.sum_range_add, h96, excludeB26J4Part96]
  have h120 : (∑ k ∈ Finset.range 120, upperTerm 512 ⟨26,4,1⟩ ⟨0,0,0⟩ 0 k) = 20778558329700 := by
    rw [show (120 : ℕ) = 108+12 by rfl, Finset.sum_range_add, h108, excludeB26J4Part108]
  have h132 : (∑ k ∈ Finset.range 132, upperTerm 512 ⟨26,4,1⟩ ⟨0,0,0⟩ 0 k) = 20898789565234 := by
    rw [show (132 : ℕ) = 120+12 by rfl, Finset.sum_range_add, h120, excludeB26J4Part120]
  have h144 : (∑ k ∈ Finset.range 144, upperTerm 512 ⟨26,4,1⟩ ⟨0,0,0⟩ 0 k) = 20919163252061 := by
    rw [show (144 : ℕ) = 132+12 by rfl, Finset.sum_range_add, h132, excludeB26J4Part132]
  have h156 : (∑ k ∈ Finset.range 156, upperTerm 512 ⟨26,4,1⟩ ⟨0,0,0⟩ 0 k) = 20919615355763 := by
    rw [show (156 : ℕ) = 144+12 by rfl, Finset.sum_range_add, h144, excludeB26J4Part144]
  have h168 : (∑ k ∈ Finset.range 168, upperTerm 512 ⟨26,4,1⟩ ⟨0,0,0⟩ 0 k) = 20919615355763 := by
    rw [show (168 : ℕ) = 156+12 by rfl, Finset.sum_range_add, h156, excludeB26J4Part156]
  have h180 : (∑ k ∈ Finset.range 180, upperTerm 512 ⟨26,4,1⟩ ⟨0,0,0⟩ 0 k) = 20919615355763 := by
    rw [show (180 : ℕ) = 168+12 by rfl, Finset.sum_range_add, h168, excludeB26J4Part168]
  have h192 : (∑ k ∈ Finset.range 192, upperTerm 512 ⟨26,4,1⟩ ⟨0,0,0⟩ 0 k) = 20919615355763 := by
    rw [show (192 : ℕ) = 180+12 by rfl, Finset.sum_range_add, h180, excludeB26J4Part180]
  have h204 : (∑ k ∈ Finset.range 204, upperTerm 512 ⟨26,4,1⟩ ⟨0,0,0⟩ 0 k) = 20919615355763 := by
    rw [show (204 : ℕ) = 192+12 by rfl, Finset.sum_range_add, h192, excludeB26J4Part192]
  have h216 : (∑ k ∈ Finset.range 216, upperTerm 512 ⟨26,4,1⟩ ⟨0,0,0⟩ 0 k) = 20919615355763 := by
    rw [show (216 : ℕ) = 204+12 by rfl, Finset.sum_range_add, h204, excludeB26J4Part204]
  have h228 : (∑ k ∈ Finset.range 228, upperTerm 512 ⟨26,4,1⟩ ⟨0,0,0⟩ 0 k) = 20919615355763 := by
    rw [show (228 : ℕ) = 216+12 by rfl, Finset.sum_range_add, h216, excludeB26J4Part216]
  have h240 : (∑ k ∈ Finset.range 240, upperTerm 512 ⟨26,4,1⟩ ⟨0,0,0⟩ 0 k) = 20919615355763 := by
    rw [show (240 : ℕ) = 228+12 by rfl, Finset.sum_range_add, h228, excludeB26J4Part228]
  have h252 : (∑ k ∈ Finset.range 252, upperTerm 512 ⟨26,4,1⟩ ⟨0,0,0⟩ 0 k) = 20919615355763 := by
    rw [show (252 : ℕ) = 240+12 by rfl, Finset.sum_range_add, h240, excludeB26J4Part240]
  have h264 : (∑ k ∈ Finset.range 264, upperTerm 512 ⟨26,4,1⟩ ⟨0,0,0⟩ 0 k) = 20919615355763 := by
    rw [show (264 : ℕ) = 252+12 by rfl, Finset.sum_range_add, h252, excludeB26J4Part252]
  have h276 : (∑ k ∈ Finset.range 276, upperTerm 512 ⟨26,4,1⟩ ⟨0,0,0⟩ 0 k) = 20919615355763 := by
    rw [show (276 : ℕ) = 264+12 by rfl, Finset.sum_range_add, h264, excludeB26J4Part264]
  have h288 : (∑ k ∈ Finset.range 288, upperTerm 512 ⟨26,4,1⟩ ⟨0,0,0⟩ 0 k) = 20919615355763 := by
    rw [show (288 : ℕ) = 276+12 by rfl, Finset.sum_range_add, h276, excludeB26J4Part276]
  have h300 : (∑ k ∈ Finset.range 300, upperTerm 512 ⟨26,4,1⟩ ⟨0,0,0⟩ 0 k) = 20919615355763 := by
    rw [show (300 : ℕ) = 288+12 by rfl, Finset.sum_range_add, h288, excludeB26J4Part288]
  have h312 : (∑ k ∈ Finset.range 312, upperTerm 512 ⟨26,4,1⟩ ⟨0,0,0⟩ 0 k) = 20919615355763 := by
    rw [show (312 : ℕ) = 300+12 by rfl, Finset.sum_range_add, h300, excludeB26J4Part300]
  have h324 : (∑ k ∈ Finset.range 324, upperTerm 512 ⟨26,4,1⟩ ⟨0,0,0⟩ 0 k) = 20919615355763 := by
    rw [show (324 : ℕ) = 312+12 by rfl, Finset.sum_range_add, h312, excludeB26J4Part312]
  have h336 : (∑ k ∈ Finset.range 336, upperTerm 512 ⟨26,4,1⟩ ⟨0,0,0⟩ 0 k) = 20919615355763 := by
    rw [show (336 : ℕ) = 324+12 by rfl, Finset.sum_range_add, h324, excludeB26J4Part324]
  have h348 : (∑ k ∈ Finset.range 348, upperTerm 512 ⟨26,4,1⟩ ⟨0,0,0⟩ 0 k) = 20919615355763 := by
    rw [show (348 : ℕ) = 336+12 by rfl, Finset.sum_range_add, h336, excludeB26J4Part336]
  have h360 : (∑ k ∈ Finset.range 360, upperTerm 512 ⟨26,4,1⟩ ⟨0,0,0⟩ 0 k) = 20919615355763 := by
    rw [show (360 : ℕ) = 348+12 by rfl, Finset.sum_range_add, h348, excludeB26J4Part348]
  have h372 : (∑ k ∈ Finset.range 372, upperTerm 512 ⟨26,4,1⟩ ⟨0,0,0⟩ 0 k) = 20919615355763 := by
    rw [show (372 : ℕ) = 360+12 by rfl, Finset.sum_range_add, h360, excludeB26J4Part360]
  have h384 : (∑ k ∈ Finset.range 384, upperTerm 512 ⟨26,4,1⟩ ⟨0,0,0⟩ 0 k) = 20919615355763 := by
    rw [show (384 : ℕ) = 372+12 by rfl, Finset.sum_range_add, h372, excludeB26J4Part372]
  have h396 : (∑ k ∈ Finset.range 396, upperTerm 512 ⟨26,4,1⟩ ⟨0,0,0⟩ 0 k) = 20919615355763 := by
    rw [show (396 : ℕ) = 384+12 by rfl, Finset.sum_range_add, h384, excludeB26J4Part384]
  have h408 : (∑ k ∈ Finset.range 408, upperTerm 512 ⟨26,4,1⟩ ⟨0,0,0⟩ 0 k) = 20919615355763 := by
    rw [show (408 : ℕ) = 396+12 by rfl, Finset.sum_range_add, h396, excludeB26J4Part396]
  have h419 : (∑ k ∈ Finset.range 419, upperTerm 512 ⟨26,4,1⟩ ⟨0,0,0⟩ 0 k) = 20919615355763 := by
    rw [show (419 : ℕ) = 408+11 by rfl, Finset.sum_range_add, h408, excludeB26J4Part408]
  unfold upperMass
  change (∑ k ∈ Finset.range 419, upperTerm 512 ⟨26,4,1⟩ ⟨0,0,0⟩ 0 k) < 21230822871131
  rw [h419]
  decide

private theorem excludeB23J5Part0 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨23,5,1⟩ ⟨0,0,0⟩ 0 (0+k)) = 4674069973195 := by
  decide +kernel

private theorem excludeB23J5Part12 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨23,5,1⟩ ⟨0,0,0⟩ 0 (12+k)) = 3852221864095 := by
  decide +kernel

private theorem excludeB23J5Part24 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨23,5,1⟩ ⟨0,0,0⟩ 0 (24+k)) = 3136425144207 := by
  decide +kernel

private theorem excludeB23J5Part36 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨23,5,1⟩ ⟨0,0,0⟩ 0 (36+k)) = 2518714579329 := by
  decide +kernel

private theorem excludeB23J5Part48 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨23,5,1⟩ ⟨0,0,0⟩ 0 (48+k)) = 1990593128729 := by
  decide +kernel

private theorem excludeB23J5Part60 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨23,5,1⟩ ⟨0,0,0⟩ 0 (60+k)) = 1543401101129 := by
  decide +kernel

private theorem excludeB23J5Part72 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨23,5,1⟩ ⟨0,0,0⟩ 0 (72+k)) = 1168866128529 := by
  decide +kernel

private theorem excludeB23J5Part84 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨23,5,1⟩ ⟨0,0,0⟩ 0 (84+k)) = 859145250929 := by
  decide +kernel

private theorem excludeB23J5Part96 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨23,5,1⟩ ⟨0,0,0⟩ 0 (96+k)) = 606824916329 := by
  decide +kernel

private theorem excludeB23J5Part108 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨23,5,1⟩ ⟨0,0,0⟩ 0 (108+k)) = 404920980729 := by
  decide +kernel

private theorem excludeB23J5Part120 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨23,5,1⟩ ⟨0,0,0⟩ 0 (120+k)) = 246878730673 := by
  decide +kernel

private theorem excludeB23J5Part132 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨23,5,1⟩ ⟨0,0,0⟩ 0 (132+k)) = 126831188405 := by
  decide +kernel

private theorem excludeB23J5Part144 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨23,5,1⟩ ⟨0,0,0⟩ 0 (144+k)) = 43522549965 := by
  decide +kernel

private theorem excludeB23J5Part156 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨23,5,1⟩ ⟨0,0,0⟩ 0 (156+k)) = 5046018151 := by
  decide +kernel

private theorem excludeB23J5Part168 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨23,5,1⟩ ⟨0,0,0⟩ 0 (168+k)) = 27890191 := by
  decide +kernel

private theorem excludeB23J5Part180 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨23,5,1⟩ ⟨0,0,0⟩ 0 (180+k)) = 0 := by
  decide +kernel

private theorem excludeB23J5Part192 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨23,5,1⟩ ⟨0,0,0⟩ 0 (192+k)) = 0 := by
  decide +kernel

private theorem excludeB23J5Part204 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨23,5,1⟩ ⟨0,0,0⟩ 0 (204+k)) = 0 := by
  decide +kernel

private theorem excludeB23J5Part216 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨23,5,1⟩ ⟨0,0,0⟩ 0 (216+k)) = 0 := by
  decide +kernel

private theorem excludeB23J5Part228 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨23,5,1⟩ ⟨0,0,0⟩ 0 (228+k)) = 0 := by
  decide +kernel

private theorem excludeB23J5Part240 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨23,5,1⟩ ⟨0,0,0⟩ 0 (240+k)) = 0 := by
  decide +kernel

private theorem excludeB23J5Part252 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨23,5,1⟩ ⟨0,0,0⟩ 0 (252+k)) = 0 := by
  decide +kernel

private theorem excludeB23J5Part264 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨23,5,1⟩ ⟨0,0,0⟩ 0 (264+k)) = 0 := by
  decide +kernel

private theorem excludeB23J5Part276 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨23,5,1⟩ ⟨0,0,0⟩ 0 (276+k)) = 0 := by
  decide +kernel

private theorem excludeB23J5Part288 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨23,5,1⟩ ⟨0,0,0⟩ 0 (288+k)) = 0 := by
  decide +kernel

private theorem excludeB23J5Part300 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨23,5,1⟩ ⟨0,0,0⟩ 0 (300+k)) = 0 := by
  decide +kernel

private theorem excludeB23J5Part312 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨23,5,1⟩ ⟨0,0,0⟩ 0 (312+k)) = 0 := by
  decide +kernel

private theorem excludeB23J5Part324 :
    (∑ k ∈ Finset.range 11, upperTerm 512 ⟨23,5,1⟩ ⟨0,0,0⟩ 0 (324+k)) = 0 := by
  decide +kernel

theorem excludeB23J5 :
    Height2307Inventory.availableMass ⟨23,5,1⟩ ⟨0,0,0⟩ 0 < 21230822871131 := by
  refine lt_of_le_of_lt (available_le_upper (stride := 512) (by decide) ⟨23,5,1⟩ ⟨0,0,0⟩ 0) ?_
  have h0 : (∑ k ∈ Finset.range 0, upperTerm 512 ⟨23,5,1⟩ ⟨0,0,0⟩ 0 k) = 0 := rfl
  have h12 : (∑ k ∈ Finset.range 12, upperTerm 512 ⟨23,5,1⟩ ⟨0,0,0⟩ 0 k) = 4674069973195 := by
    rw [show (12 : ℕ) = 0+12 by rfl, Finset.sum_range_add, h0, excludeB23J5Part0]
  have h24 : (∑ k ∈ Finset.range 24, upperTerm 512 ⟨23,5,1⟩ ⟨0,0,0⟩ 0 k) = 8526291837290 := by
    rw [show (24 : ℕ) = 12+12 by rfl, Finset.sum_range_add, h12, excludeB23J5Part12]
  have h36 : (∑ k ∈ Finset.range 36, upperTerm 512 ⟨23,5,1⟩ ⟨0,0,0⟩ 0 k) = 11662716981497 := by
    rw [show (36 : ℕ) = 24+12 by rfl, Finset.sum_range_add, h24, excludeB23J5Part24]
  have h48 : (∑ k ∈ Finset.range 48, upperTerm 512 ⟨23,5,1⟩ ⟨0,0,0⟩ 0 k) = 14181431560826 := by
    rw [show (48 : ℕ) = 36+12 by rfl, Finset.sum_range_add, h36, excludeB23J5Part36]
  have h60 : (∑ k ∈ Finset.range 60, upperTerm 512 ⟨23,5,1⟩ ⟨0,0,0⟩ 0 k) = 16172024689555 := by
    rw [show (60 : ℕ) = 48+12 by rfl, Finset.sum_range_add, h48, excludeB23J5Part48]
  have h72 : (∑ k ∈ Finset.range 72, upperTerm 512 ⟨23,5,1⟩ ⟨0,0,0⟩ 0 k) = 17715425790684 := by
    rw [show (72 : ℕ) = 60+12 by rfl, Finset.sum_range_add, h60, excludeB23J5Part60]
  have h84 : (∑ k ∈ Finset.range 84, upperTerm 512 ⟨23,5,1⟩ ⟨0,0,0⟩ 0 k) = 18884291919213 := by
    rw [show (84 : ℕ) = 72+12 by rfl, Finset.sum_range_add, h72, excludeB23J5Part72]
  have h96 : (∑ k ∈ Finset.range 96, upperTerm 512 ⟨23,5,1⟩ ⟨0,0,0⟩ 0 k) = 19743437170142 := by
    rw [show (96 : ℕ) = 84+12 by rfl, Finset.sum_range_add, h84, excludeB23J5Part84]
  have h108 : (∑ k ∈ Finset.range 108, upperTerm 512 ⟨23,5,1⟩ ⟨0,0,0⟩ 0 k) = 20350262086471 := by
    rw [show (108 : ℕ) = 96+12 by rfl, Finset.sum_range_add, h96, excludeB23J5Part96]
  have h120 : (∑ k ∈ Finset.range 120, upperTerm 512 ⟨23,5,1⟩ ⟨0,0,0⟩ 0 k) = 20755183067200 := by
    rw [show (120 : ℕ) = 108+12 by rfl, Finset.sum_range_add, h108, excludeB23J5Part108]
  have h132 : (∑ k ∈ Finset.range 132, upperTerm 512 ⟨23,5,1⟩ ⟨0,0,0⟩ 0 k) = 21002061797873 := by
    rw [show (132 : ℕ) = 120+12 by rfl, Finset.sum_range_add, h120, excludeB23J5Part120]
  have h144 : (∑ k ∈ Finset.range 144, upperTerm 512 ⟨23,5,1⟩ ⟨0,0,0⟩ 0 k) = 21128892986278 := by
    rw [show (144 : ℕ) = 132+12 by rfl, Finset.sum_range_add, h132, excludeB23J5Part132]
  have h156 : (∑ k ∈ Finset.range 156, upperTerm 512 ⟨23,5,1⟩ ⟨0,0,0⟩ 0 k) = 21172415536243 := by
    rw [show (156 : ℕ) = 144+12 by rfl, Finset.sum_range_add, h144, excludeB23J5Part144]
  have h168 : (∑ k ∈ Finset.range 168, upperTerm 512 ⟨23,5,1⟩ ⟨0,0,0⟩ 0 k) = 21177461554394 := by
    rw [show (168 : ℕ) = 156+12 by rfl, Finset.sum_range_add, h156, excludeB23J5Part156]
  have h180 : (∑ k ∈ Finset.range 180, upperTerm 512 ⟨23,5,1⟩ ⟨0,0,0⟩ 0 k) = 21177489444585 := by
    rw [show (180 : ℕ) = 168+12 by rfl, Finset.sum_range_add, h168, excludeB23J5Part168]
  have h192 : (∑ k ∈ Finset.range 192, upperTerm 512 ⟨23,5,1⟩ ⟨0,0,0⟩ 0 k) = 21177489444585 := by
    rw [show (192 : ℕ) = 180+12 by rfl, Finset.sum_range_add, h180, excludeB23J5Part180]
  have h204 : (∑ k ∈ Finset.range 204, upperTerm 512 ⟨23,5,1⟩ ⟨0,0,0⟩ 0 k) = 21177489444585 := by
    rw [show (204 : ℕ) = 192+12 by rfl, Finset.sum_range_add, h192, excludeB23J5Part192]
  have h216 : (∑ k ∈ Finset.range 216, upperTerm 512 ⟨23,5,1⟩ ⟨0,0,0⟩ 0 k) = 21177489444585 := by
    rw [show (216 : ℕ) = 204+12 by rfl, Finset.sum_range_add, h204, excludeB23J5Part204]
  have h228 : (∑ k ∈ Finset.range 228, upperTerm 512 ⟨23,5,1⟩ ⟨0,0,0⟩ 0 k) = 21177489444585 := by
    rw [show (228 : ℕ) = 216+12 by rfl, Finset.sum_range_add, h216, excludeB23J5Part216]
  have h240 : (∑ k ∈ Finset.range 240, upperTerm 512 ⟨23,5,1⟩ ⟨0,0,0⟩ 0 k) = 21177489444585 := by
    rw [show (240 : ℕ) = 228+12 by rfl, Finset.sum_range_add, h228, excludeB23J5Part228]
  have h252 : (∑ k ∈ Finset.range 252, upperTerm 512 ⟨23,5,1⟩ ⟨0,0,0⟩ 0 k) = 21177489444585 := by
    rw [show (252 : ℕ) = 240+12 by rfl, Finset.sum_range_add, h240, excludeB23J5Part240]
  have h264 : (∑ k ∈ Finset.range 264, upperTerm 512 ⟨23,5,1⟩ ⟨0,0,0⟩ 0 k) = 21177489444585 := by
    rw [show (264 : ℕ) = 252+12 by rfl, Finset.sum_range_add, h252, excludeB23J5Part252]
  have h276 : (∑ k ∈ Finset.range 276, upperTerm 512 ⟨23,5,1⟩ ⟨0,0,0⟩ 0 k) = 21177489444585 := by
    rw [show (276 : ℕ) = 264+12 by rfl, Finset.sum_range_add, h264, excludeB23J5Part264]
  have h288 : (∑ k ∈ Finset.range 288, upperTerm 512 ⟨23,5,1⟩ ⟨0,0,0⟩ 0 k) = 21177489444585 := by
    rw [show (288 : ℕ) = 276+12 by rfl, Finset.sum_range_add, h276, excludeB23J5Part276]
  have h300 : (∑ k ∈ Finset.range 300, upperTerm 512 ⟨23,5,1⟩ ⟨0,0,0⟩ 0 k) = 21177489444585 := by
    rw [show (300 : ℕ) = 288+12 by rfl, Finset.sum_range_add, h288, excludeB23J5Part288]
  have h312 : (∑ k ∈ Finset.range 312, upperTerm 512 ⟨23,5,1⟩ ⟨0,0,0⟩ 0 k) = 21177489444585 := by
    rw [show (312 : ℕ) = 300+12 by rfl, Finset.sum_range_add, h300, excludeB23J5Part300]
  have h324 : (∑ k ∈ Finset.range 324, upperTerm 512 ⟨23,5,1⟩ ⟨0,0,0⟩ 0 k) = 21177489444585 := by
    rw [show (324 : ℕ) = 312+12 by rfl, Finset.sum_range_add, h312, excludeB23J5Part312]
  have h335 : (∑ k ∈ Finset.range 335, upperTerm 512 ⟨23,5,1⟩ ⟨0,0,0⟩ 0 k) = 21177489444585 := by
    rw [show (335 : ℕ) = 324+11 by rfl, Finset.sum_range_add, h324, excludeB23J5Part324]
  unfold upperMass
  change (∑ k ∈ Finset.range 335, upperTerm 512 ⟨23,5,1⟩ ⟨0,0,0⟩ 0 k) < 21230822871131
  rw [h335]
  decide

private theorem excludeB20J6Part0 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨20,6,1⟩ ⟨0,0,0⟩ 0 (0+k)) = 4653360496202 := by
  decide +kernel

private theorem excludeB20J6Part12 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨20,6,1⟩ ⟨0,0,0⟩ 0 (12+k)) = 3803085390061 := by
  decide +kernel

private theorem excludeB20J6Part24 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨20,6,1⟩ ⟨0,0,0⟩ 0 (24+k)) = 3071833944586 := by
  decide +kernel

private theorem excludeB20J6Part36 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨20,6,1⟩ ⟨0,0,0⟩ 0 (36+k)) = 2449688871473 := by
  decide +kernel

private theorem excludeB20J6Part48 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨20,6,1⟩ ⟨0,0,0⟩ 0 (48+k)) = 1925688300965 := by
  decide +kernel

private theorem excludeB20J6Part60 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨20,6,1⟩ ⟨0,0,0⟩ 0 (60+k)) = 1489071231161 := by
  decide +kernel

private theorem excludeB20J6Part72 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨20,6,1⟩ ⟨0,0,0⟩ 0 (72+k)) = 1129690977389 := by
  decide +kernel

private theorem excludeB20J6Part84 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨20,6,1⟩ ⟨0,0,0⟩ 0 (84+k)) = 838018953665 := by
  decide +kernel

private theorem excludeB20J6Part96 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨20,6,1⟩ ⟨0,0,0⟩ 0 (96+k)) = 605144672693 := by
  decide +kernel

private theorem excludeB20J6Part108 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨20,6,1⟩ ⟨0,0,0⟩ 0 (108+k)) = 422775745865 := by
  decide +kernel

private theorem excludeB20J6Part120 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨20,6,1⟩ ⟨0,0,0⟩ 0 (120+k)) = 283237883261 := by
  decide +kernel

private theorem excludeB20J6Part132 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨20,6,1⟩ ⟨0,0,0⟩ 0 (132+k)) = 179474893649 := by
  decide +kernel

private theorem excludeB20J6Part144 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨20,6,1⟩ ⟨0,0,0⟩ 0 (144+k)) = 105048684485 := by
  decide +kernel

private theorem excludeB20J6Part156 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨20,6,1⟩ ⟨0,0,0⟩ 0 (156+k)) = 54139261993 := by
  decide +kernel

private theorem excludeB20J6Part168 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨20,6,1⟩ ⟨0,0,0⟩ 0 (168+k)) = 21605503345 := by
  decide +kernel

private theorem excludeB20J6Part180 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨20,6,1⟩ ⟨0,0,0⟩ 0 (180+k)) = 4194344712 := by
  decide +kernel

private theorem excludeB20J6Part192 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨20,6,1⟩ ⟨0,0,0⟩ 0 (192+k)) = 70598010 := by
  decide +kernel

private theorem excludeB20J6Part204 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨20,6,1⟩ ⟨0,0,0⟩ 0 (204+k)) = 0 := by
  decide +kernel

private theorem excludeB20J6Part216 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨20,6,1⟩ ⟨0,0,0⟩ 0 (216+k)) = 0 := by
  decide +kernel

private theorem excludeB20J6Part228 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨20,6,1⟩ ⟨0,0,0⟩ 0 (228+k)) = 0 := by
  decide +kernel

private theorem excludeB20J6Part240 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨20,6,1⟩ ⟨0,0,0⟩ 0 (240+k)) = 0 := by
  decide +kernel

private theorem excludeB20J6Part252 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨20,6,1⟩ ⟨0,0,0⟩ 0 (252+k)) = 0 := by
  decide +kernel

private theorem excludeB20J6Part264 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨20,6,1⟩ ⟨0,0,0⟩ 0 (264+k)) = 0 := by
  decide +kernel

private theorem excludeB20J6Part276 :
    (∑ k ∈ Finset.range 3, upperTerm 512 ⟨20,6,1⟩ ⟨0,0,0⟩ 0 (276+k)) = 0 := by
  decide +kernel

theorem excludeB20J6 :
    Height2307Inventory.availableMass ⟨20,6,1⟩ ⟨0,0,0⟩ 0 < 21230822871131 := by
  refine lt_of_le_of_lt (available_le_upper (stride := 512) (by decide) ⟨20,6,1⟩ ⟨0,0,0⟩ 0) ?_
  have h0 : (∑ k ∈ Finset.range 0, upperTerm 512 ⟨20,6,1⟩ ⟨0,0,0⟩ 0 k) = 0 := rfl
  have h12 : (∑ k ∈ Finset.range 12, upperTerm 512 ⟨20,6,1⟩ ⟨0,0,0⟩ 0 k) = 4653360496202 := by
    rw [show (12 : ℕ) = 0+12 by rfl, Finset.sum_range_add, h0, excludeB20J6Part0]
  have h24 : (∑ k ∈ Finset.range 24, upperTerm 512 ⟨20,6,1⟩ ⟨0,0,0⟩ 0 k) = 8456445886263 := by
    rw [show (24 : ℕ) = 12+12 by rfl, Finset.sum_range_add, h12, excludeB20J6Part12]
  have h36 : (∑ k ∈ Finset.range 36, upperTerm 512 ⟨20,6,1⟩ ⟨0,0,0⟩ 0 k) = 11528279830849 := by
    rw [show (36 : ℕ) = 24+12 by rfl, Finset.sum_range_add, h24, excludeB20J6Part24]
  have h48 : (∑ k ∈ Finset.range 48, upperTerm 512 ⟨20,6,1⟩ ⟨0,0,0⟩ 0 k) = 13977968702322 := by
    rw [show (48 : ℕ) = 36+12 by rfl, Finset.sum_range_add, h36, excludeB20J6Part36]
  have h60 : (∑ k ∈ Finset.range 60, upperTerm 512 ⟨20,6,1⟩ ⟨0,0,0⟩ 0 k) = 15903657003287 := by
    rw [show (60 : ℕ) = 48+12 by rfl, Finset.sum_range_add, h48, excludeB20J6Part48]
  have h72 : (∑ k ∈ Finset.range 72, upperTerm 512 ⟨20,6,1⟩ ⟨0,0,0⟩ 0 k) = 17392728234448 := by
    rw [show (72 : ℕ) = 60+12 by rfl, Finset.sum_range_add, h60, excludeB20J6Part60]
  have h84 : (∑ k ∈ Finset.range 84, upperTerm 512 ⟨20,6,1⟩ ⟨0,0,0⟩ 0 k) = 18522419211837 := by
    rw [show (84 : ℕ) = 72+12 by rfl, Finset.sum_range_add, h72, excludeB20J6Part72]
  have h96 : (∑ k ∈ Finset.range 96, upperTerm 512 ⟨20,6,1⟩ ⟨0,0,0⟩ 0 k) = 19360438165502 := by
    rw [show (96 : ℕ) = 84+12 by rfl, Finset.sum_range_add, h84, excludeB20J6Part84]
  have h108 : (∑ k ∈ Finset.range 108, upperTerm 512 ⟨20,6,1⟩ ⟨0,0,0⟩ 0 k) = 19965582838195 := by
    rw [show (108 : ℕ) = 96+12 by rfl, Finset.sum_range_add, h96, excludeB20J6Part96]
  have h120 : (∑ k ∈ Finset.range 120, upperTerm 512 ⟨20,6,1⟩ ⟨0,0,0⟩ 0 k) = 20388358584060 := by
    rw [show (120 : ℕ) = 108+12 by rfl, Finset.sum_range_add, h108, excludeB20J6Part108]
  have h132 : (∑ k ∈ Finset.range 132, upperTerm 512 ⟨20,6,1⟩ ⟨0,0,0⟩ 0 k) = 20671596467321 := by
    rw [show (132 : ℕ) = 120+12 by rfl, Finset.sum_range_add, h120, excludeB20J6Part120]
  have h144 : (∑ k ∈ Finset.range 144, upperTerm 512 ⟨20,6,1⟩ ⟨0,0,0⟩ 0 k) = 20851071360970 := by
    rw [show (144 : ℕ) = 132+12 by rfl, Finset.sum_range_add, h132, excludeB20J6Part132]
  have h156 : (∑ k ∈ Finset.range 156, upperTerm 512 ⟨20,6,1⟩ ⟨0,0,0⟩ 0 k) = 20956120045455 := by
    rw [show (156 : ℕ) = 144+12 by rfl, Finset.sum_range_add, h144, excludeB20J6Part144]
  have h168 : (∑ k ∈ Finset.range 168, upperTerm 512 ⟨20,6,1⟩ ⟨0,0,0⟩ 0 k) = 21010259307448 := by
    rw [show (168 : ℕ) = 156+12 by rfl, Finset.sum_range_add, h156, excludeB20J6Part156]
  have h180 : (∑ k ∈ Finset.range 180, upperTerm 512 ⟨20,6,1⟩ ⟨0,0,0⟩ 0 k) = 21031864810793 := by
    rw [show (180 : ℕ) = 168+12 by rfl, Finset.sum_range_add, h168, excludeB20J6Part168]
  have h192 : (∑ k ∈ Finset.range 192, upperTerm 512 ⟨20,6,1⟩ ⟨0,0,0⟩ 0 k) = 21036059155505 := by
    rw [show (192 : ℕ) = 180+12 by rfl, Finset.sum_range_add, h180, excludeB20J6Part180]
  have h204 : (∑ k ∈ Finset.range 204, upperTerm 512 ⟨20,6,1⟩ ⟨0,0,0⟩ 0 k) = 21036129753515 := by
    rw [show (204 : ℕ) = 192+12 by rfl, Finset.sum_range_add, h192, excludeB20J6Part192]
  have h216 : (∑ k ∈ Finset.range 216, upperTerm 512 ⟨20,6,1⟩ ⟨0,0,0⟩ 0 k) = 21036129753515 := by
    rw [show (216 : ℕ) = 204+12 by rfl, Finset.sum_range_add, h204, excludeB20J6Part204]
  have h228 : (∑ k ∈ Finset.range 228, upperTerm 512 ⟨20,6,1⟩ ⟨0,0,0⟩ 0 k) = 21036129753515 := by
    rw [show (228 : ℕ) = 216+12 by rfl, Finset.sum_range_add, h216, excludeB20J6Part216]
  have h240 : (∑ k ∈ Finset.range 240, upperTerm 512 ⟨20,6,1⟩ ⟨0,0,0⟩ 0 k) = 21036129753515 := by
    rw [show (240 : ℕ) = 228+12 by rfl, Finset.sum_range_add, h228, excludeB20J6Part228]
  have h252 : (∑ k ∈ Finset.range 252, upperTerm 512 ⟨20,6,1⟩ ⟨0,0,0⟩ 0 k) = 21036129753515 := by
    rw [show (252 : ℕ) = 240+12 by rfl, Finset.sum_range_add, h240, excludeB20J6Part240]
  have h264 : (∑ k ∈ Finset.range 264, upperTerm 512 ⟨20,6,1⟩ ⟨0,0,0⟩ 0 k) = 21036129753515 := by
    rw [show (264 : ℕ) = 252+12 by rfl, Finset.sum_range_add, h252, excludeB20J6Part252]
  have h276 : (∑ k ∈ Finset.range 276, upperTerm 512 ⟨20,6,1⟩ ⟨0,0,0⟩ 0 k) = 21036129753515 := by
    rw [show (276 : ℕ) = 264+12 by rfl, Finset.sum_range_add, h264, excludeB20J6Part264]
  have h279 : (∑ k ∈ Finset.range 279, upperTerm 512 ⟨20,6,1⟩ ⟨0,0,0⟩ 0 k) = 21036129753515 := by
    rw [show (279 : ℕ) = 276+3 by rfl, Finset.sum_range_add, h276, excludeB20J6Part276]
  unfold upperMass
  change (∑ k ∈ Finset.range 279, upperTerm 512 ⟨20,6,1⟩ ⟨0,0,0⟩ 0 k) < 21230822871131
  rw [h279]
  decide

private theorem excludeB15J7Part0 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨15,7,1⟩ ⟨0,0,0⟩ 0 (0+k)) = 4650730475279 := by
  decide +kernel

private theorem excludeB15J7Part12 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨15,7,1⟩ ⟨0,0,0⟩ 0 (12+k)) = 3796884470664 := by
  decide +kernel

private theorem excludeB15J7Part24 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨15,7,1⟩ ⟨0,0,0⟩ 0 (24+k)) = 3064443280004 := by
  decide +kernel

private theorem excludeB15J7Part36 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨15,7,1⟩ ⟨0,0,0⟩ 0 (36+k)) = 2443183222957 := by
  decide +kernel

private theorem excludeB15J7Part48 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨15,7,1⟩ ⟨0,0,0⟩ 0 (48+k)) = 1921438181485 := by
  decide +kernel

private theorem excludeB15J7Part60 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨15,7,1⟩ ⟨0,0,0⟩ 0 (60+k)) = 1487981868317 := by
  decide +kernel

private theorem excludeB15J7Part72 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨15,7,1⟩ ⟨0,0,0⟩ 0 (72+k)) = 1132258930813 := by
  decide +kernel

private theorem excludeB15J7Part84 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨15,7,1⟩ ⟨0,0,0⟩ 0 (84+k)) = 844384957261 := by
  decide +kernel

private theorem excludeB15J7Part96 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨15,7,1⟩ ⟨0,0,0⟩ 0 (96+k)) = 615146476877 := by
  decide +kernel

private theorem excludeB15J7Part108 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨15,7,1⟩ ⟨0,0,0⟩ 0 (108+k)) = 436000959805 := by
  decide +kernel

private theorem excludeB15J7Part120 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨15,7,1⟩ ⟨0,0,0⟩ 0 (120+k)) = 299076817117 := by
  decide +kernel

private theorem excludeB15J7Part132 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨15,7,1⟩ ⟨0,0,0⟩ 0 (132+k)) = 197173400813 := by
  decide +kernel

private theorem excludeB15J7Part144 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨15,7,1⟩ ⟨0,0,0⟩ 0 (144+k)) = 123761003821 := by
  decide +kernel

private theorem excludeB15J7Part156 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨15,7,1⟩ ⟨0,0,0⟩ 0 (156+k)) = 72980859997 := by
  decide +kernel

private theorem excludeB15J7Part168 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨15,7,1⟩ ⟨0,0,0⟩ 0 (168+k)) = 39645144125 := by
  decide +kernel

private theorem excludeB15J7Part180 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨15,7,1⟩ ⟨0,0,0⟩ 0 (180+k)) = 19236971917 := by
  decide +kernel

private theorem excludeB15J7Part192 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨15,7,1⟩ ⟨0,0,0⟩ 0 (192+k)) = 7910400013 := by
  decide +kernel

private theorem excludeB15J7Part204 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨15,7,1⟩ ⟨0,0,0⟩ 0 (204+k)) = 2490425981 := by
  decide +kernel

private theorem excludeB15J7Part216 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨15,7,1⟩ ⟨0,0,0⟩ 0 (216+k)) = 472988317 := by
  decide +kernel

private theorem excludeB15J7Part228 :
    (∑ k ∈ Finset.range 11, upperTerm 512 ⟨15,7,1⟩ ⟨0,0,0⟩ 0 (228+k)) = 24966445 := by
  decide +kernel

theorem excludeB15J7 :
    Height2307Inventory.availableMass ⟨15,7,1⟩ ⟨0,0,0⟩ 0 < 21230822871131 := by
  refine lt_of_le_of_lt (available_le_upper (stride := 512) (by decide) ⟨15,7,1⟩ ⟨0,0,0⟩ 0) ?_
  have h0 : (∑ k ∈ Finset.range 0, upperTerm 512 ⟨15,7,1⟩ ⟨0,0,0⟩ 0 k) = 0 := rfl
  have h12 : (∑ k ∈ Finset.range 12, upperTerm 512 ⟨15,7,1⟩ ⟨0,0,0⟩ 0 k) = 4650730475279 := by
    rw [show (12 : ℕ) = 0+12 by rfl, Finset.sum_range_add, h0, excludeB15J7Part0]
  have h24 : (∑ k ∈ Finset.range 24, upperTerm 512 ⟨15,7,1⟩ ⟨0,0,0⟩ 0 k) = 8447614945943 := by
    rw [show (24 : ℕ) = 12+12 by rfl, Finset.sum_range_add, h12, excludeB15J7Part12]
  have h36 : (∑ k ∈ Finset.range 36, upperTerm 512 ⟨15,7,1⟩ ⟨0,0,0⟩ 0 k) = 11512058225947 := by
    rw [show (36 : ℕ) = 24+12 by rfl, Finset.sum_range_add, h24, excludeB15J7Part24]
  have h48 : (∑ k ∈ Finset.range 48, upperTerm 512 ⟨15,7,1⟩ ⟨0,0,0⟩ 0 k) = 13955241448904 := by
    rw [show (48 : ℕ) = 36+12 by rfl, Finset.sum_range_add, h36, excludeB15J7Part36]
  have h60 : (∑ k ∈ Finset.range 60, upperTerm 512 ⟨15,7,1⟩ ⟨0,0,0⟩ 0 k) = 15876679630389 := by
    rw [show (60 : ℕ) = 48+12 by rfl, Finset.sum_range_add, h48, excludeB15J7Part48]
  have h72 : (∑ k ∈ Finset.range 72, upperTerm 512 ⟨15,7,1⟩ ⟨0,0,0⟩ 0 k) = 17364661498706 := by
    rw [show (72 : ℕ) = 60+12 by rfl, Finset.sum_range_add, h60, excludeB15J7Part60]
  have h84 : (∑ k ∈ Finset.range 84, upperTerm 512 ⟨15,7,1⟩ ⟨0,0,0⟩ 0 k) = 18496920429519 := by
    rw [show (84 : ℕ) = 72+12 by rfl, Finset.sum_range_add, h72, excludeB15J7Part72]
  have h96 : (∑ k ∈ Finset.range 96, upperTerm 512 ⟨15,7,1⟩ ⟨0,0,0⟩ 0 k) = 19341305386780 := by
    rw [show (96 : ℕ) = 84+12 by rfl, Finset.sum_range_add, h84, excludeB15J7Part84]
  have h108 : (∑ k ∈ Finset.range 108, upperTerm 512 ⟨15,7,1⟩ ⟨0,0,0⟩ 0 k) = 19956451863657 := by
    rw [show (108 : ℕ) = 96+12 by rfl, Finset.sum_range_add, h96, excludeB15J7Part96]
  have h120 : (∑ k ∈ Finset.range 120, upperTerm 512 ⟨15,7,1⟩ ⟨0,0,0⟩ 0 k) = 20392452823462 := by
    rw [show (120 : ℕ) = 108+12 by rfl, Finset.sum_range_add, h108, excludeB15J7Part108]
  have h132 : (∑ k ∈ Finset.range 132, upperTerm 512 ⟨15,7,1⟩ ⟨0,0,0⟩ 0 k) = 20691529640579 := by
    rw [show (132 : ℕ) = 120+12 by rfl, Finset.sum_range_add, h120, excludeB15J7Part120]
  have h144 : (∑ k ∈ Finset.range 144, upperTerm 512 ⟨15,7,1⟩ ⟨0,0,0⟩ 0 k) = 20888703041392 := by
    rw [show (144 : ℕ) = 132+12 by rfl, Finset.sum_range_add, h132, excludeB15J7Part132]
  have h156 : (∑ k ∈ Finset.range 156, upperTerm 512 ⟨15,7,1⟩ ⟨0,0,0⟩ 0 k) = 21012464045213 := by
    rw [show (156 : ℕ) = 144+12 by rfl, Finset.sum_range_add, h144, excludeB15J7Part144]
  have h168 : (∑ k ∈ Finset.range 168, upperTerm 512 ⟨15,7,1⟩ ⟨0,0,0⟩ 0 k) = 21085444905210 := by
    rw [show (168 : ℕ) = 156+12 by rfl, Finset.sum_range_add, h156, excludeB15J7Part156]
  have h180 : (∑ k ∈ Finset.range 180, upperTerm 512 ⟨15,7,1⟩ ⟨0,0,0⟩ 0 k) = 21125090049335 := by
    rw [show (180 : ℕ) = 168+12 by rfl, Finset.sum_range_add, h168, excludeB15J7Part168]
  have h192 : (∑ k ∈ Finset.range 192, upperTerm 512 ⟨15,7,1⟩ ⟨0,0,0⟩ 0 k) = 21144327021252 := by
    rw [show (192 : ℕ) = 180+12 by rfl, Finset.sum_range_add, h180, excludeB15J7Part180]
  have h204 : (∑ k ∈ Finset.range 204, upperTerm 512 ⟨15,7,1⟩ ⟨0,0,0⟩ 0 k) = 21152237421265 := by
    rw [show (204 : ℕ) = 192+12 by rfl, Finset.sum_range_add, h192, excludeB15J7Part192]
  have h216 : (∑ k ∈ Finset.range 216, upperTerm 512 ⟨15,7,1⟩ ⟨0,0,0⟩ 0 k) = 21154727847246 := by
    rw [show (216 : ℕ) = 204+12 by rfl, Finset.sum_range_add, h204, excludeB15J7Part204]
  have h228 : (∑ k ∈ Finset.range 228, upperTerm 512 ⟨15,7,1⟩ ⟨0,0,0⟩ 0 k) = 21155200835563 := by
    rw [show (228 : ℕ) = 216+12 by rfl, Finset.sum_range_add, h216, excludeB15J7Part216]
  have h239 : (∑ k ∈ Finset.range 239, upperTerm 512 ⟨15,7,1⟩ ⟨0,0,0⟩ 0 k) = 21155225802008 := by
    rw [show (239 : ℕ) = 228+11 by rfl, Finset.sum_range_add, h228, excludeB15J7Part228]
  unfold upperMass
  change (∑ k ∈ Finset.range 239, upperTerm 512 ⟨15,7,1⟩ ⟨0,0,0⟩ 0 k) < 21230822871131
  rw [h239]
  decide

private theorem excludeB8J8Part0 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨8,8,1⟩ ⟨0,0,0⟩ 0 (0+k)) = 4665355846044 := by
  decide +kernel

private theorem excludeB8J8Part12 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨8,8,1⟩ ⟨0,0,0⟩ 0 (12+k)) = 3828838720387 := by
  decide +kernel

private theorem excludeB8J8Part24 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨8,8,1⟩ ⟨0,0,0⟩ 0 (24+k)) = 3103167720744 := by
  decide +kernel

private theorem excludeB8J8Part36 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨8,8,1⟩ ⟨0,0,0⟩ 0 (36+k)) = 2480895383048 := by
  decide +kernel

private theorem excludeB8J8Part48 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨8,8,1⟩ ⟨0,0,0⟩ 0 (48+k)) = 1952659571432 := by
  decide +kernel

private theorem excludeB8J8Part60 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨8,8,1⟩ ⟨0,0,0⟩ 0 (60+k)) = 1509349716936 := by
  decide +kernel

private theorem excludeB8J8Part72 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨8,8,1⟩ ⟨0,0,0⟩ 0 (72+k)) = 1142223300776 := by
  decide +kernel

private theorem excludeB8J8Part84 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨8,8,1⟩ ⟨0,0,0⟩ 0 (84+k)) = 842905854344 := by
  decide +kernel

private theorem excludeB8J8Part96 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨8,8,1⟩ ⟨0,0,0⟩ 0 (96+k)) = 603390959208 := by
  decide +kernel

private theorem excludeB8J8Part108 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨8,8,1⟩ ⟨0,0,0⟩ 0 (108+k)) = 416040247112 := by
  decide +kernel

private theorem excludeB8J8Part120 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨8,8,1⟩ ⟨0,0,0⟩ 0 (120+k)) = 273583399976 := by
  decide +kernel

private theorem excludeB8J8Part132 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨8,8,1⟩ ⟨0,0,0⟩ 0 (132+k)) = 169118149896 := by
  decide +kernel

private theorem excludeB8J8Part144 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨8,8,1⟩ ⟨0,0,0⟩ 0 (144+k)) = 96110279144 := by
  decide +kernel

private theorem excludeB8J8Part156 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨8,8,1⟩ ⟨0,0,0⟩ 0 (156+k)) = 48393620168 := by
  decide +kernel

private theorem excludeB8J8Part168 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨8,8,1⟩ ⟨0,0,0⟩ 0 (168+k)) = 20170055592 := by
  decide +kernel

private theorem excludeB8J8Part180 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨8,8,1⟩ ⟨0,0,0⟩ 0 (180+k)) = 6009518216 := by
  decide +kernel

private theorem excludeB8J8Part192 :
    (∑ k ∈ Finset.range 12, upperTerm 512 ⟨8,8,1⟩ ⟨0,0,0⟩ 0 (192+k)) = 849991016 := by
  decide +kernel

private theorem excludeB8J8Part204 :
    (∑ k ∈ Finset.range 5, upperTerm 512 ⟨8,8,1⟩ ⟨0,0,0⟩ 0 (204+k)) = 9418056 := by
  decide +kernel

theorem excludeB8J8 :
    Height2307Inventory.availableMass ⟨8,8,1⟩ ⟨0,0,0⟩ 0 < 21230822871131 := by
  refine lt_of_le_of_lt (available_le_upper (stride := 512) (by decide) ⟨8,8,1⟩ ⟨0,0,0⟩ 0) ?_
  have h0 : (∑ k ∈ Finset.range 0, upperTerm 512 ⟨8,8,1⟩ ⟨0,0,0⟩ 0 k) = 0 := rfl
  have h12 : (∑ k ∈ Finset.range 12, upperTerm 512 ⟨8,8,1⟩ ⟨0,0,0⟩ 0 k) = 4665355846044 := by
    rw [show (12 : ℕ) = 0+12 by rfl, Finset.sum_range_add, h0, excludeB8J8Part0]
  have h24 : (∑ k ∈ Finset.range 24, upperTerm 512 ⟨8,8,1⟩ ⟨0,0,0⟩ 0 k) = 8494194566431 := by
    rw [show (24 : ℕ) = 12+12 by rfl, Finset.sum_range_add, h12, excludeB8J8Part12]
  have h36 : (∑ k ∈ Finset.range 36, upperTerm 512 ⟨8,8,1⟩ ⟨0,0,0⟩ 0 k) = 11597362287175 := by
    rw [show (36 : ℕ) = 24+12 by rfl, Finset.sum_range_add, h24, excludeB8J8Part24]
  have h48 : (∑ k ∈ Finset.range 48, upperTerm 512 ⟨8,8,1⟩ ⟨0,0,0⟩ 0 k) = 14078257670223 := by
    rw [show (48 : ℕ) = 36+12 by rfl, Finset.sum_range_add, h36, excludeB8J8Part36]
  have h60 : (∑ k ∈ Finset.range 60, upperTerm 512 ⟨8,8,1⟩ ⟨0,0,0⟩ 0 k) = 16030917241655 := by
    rw [show (60 : ℕ) = 48+12 by rfl, Finset.sum_range_add, h48, excludeB8J8Part48]
  have h72 : (∑ k ∈ Finset.range 72, upperTerm 512 ⟨8,8,1⟩ ⟨0,0,0⟩ 0 k) = 17540266958591 := by
    rw [show (72 : ℕ) = 60+12 by rfl, Finset.sum_range_add, h60, excludeB8J8Part60]
  have h84 : (∑ k ∈ Finset.range 84, upperTerm 512 ⟨8,8,1⟩ ⟨0,0,0⟩ 0 k) = 18682490259367 := by
    rw [show (84 : ℕ) = 72+12 by rfl, Finset.sum_range_add, h72, excludeB8J8Part72]
  have h96 : (∑ k ∈ Finset.range 96, upperTerm 512 ⟨8,8,1⟩ ⟨0,0,0⟩ 0 k) = 19525396113711 := by
    rw [show (96 : ℕ) = 84+12 by rfl, Finset.sum_range_add, h84, excludeB8J8Part84]
  have h108 : (∑ k ∈ Finset.range 108, upperTerm 512 ⟨8,8,1⟩ ⟨0,0,0⟩ 0 k) = 20128787072919 := by
    rw [show (108 : ℕ) = 96+12 by rfl, Finset.sum_range_add, h96, excludeB8J8Part96]
  have h120 : (∑ k ∈ Finset.range 120, upperTerm 512 ⟨8,8,1⟩ ⟨0,0,0⟩ 0 k) = 20544827320031 := by
    rw [show (120 : ℕ) = 108+12 by rfl, Finset.sum_range_add, h108, excludeB8J8Part108]
  have h132 : (∑ k ∈ Finset.range 132, upperTerm 512 ⟨8,8,1⟩ ⟨0,0,0⟩ 0 k) = 20818410720007 := by
    rw [show (132 : ℕ) = 120+12 by rfl, Finset.sum_range_add, h120, excludeB8J8Part120]
  have h144 : (∑ k ∈ Finset.range 144, upperTerm 512 ⟨8,8,1⟩ ⟨0,0,0⟩ 0 k) = 20987528869903 := by
    rw [show (144 : ℕ) = 132+12 by rfl, Finset.sum_range_add, h132, excludeB8J8Part132]
  have h156 : (∑ k ∈ Finset.range 156, upperTerm 512 ⟨8,8,1⟩ ⟨0,0,0⟩ 0 k) = 21083639149047 := by
    rw [show (156 : ℕ) = 144+12 by rfl, Finset.sum_range_add, h144, excludeB8J8Part144]
  have h168 : (∑ k ∈ Finset.range 168, upperTerm 512 ⟨8,8,1⟩ ⟨0,0,0⟩ 0 k) = 21132032769215 := by
    rw [show (168 : ℕ) = 156+12 by rfl, Finset.sum_range_add, h156, excludeB8J8Part156]
  have h180 : (∑ k ∈ Finset.range 180, upperTerm 512 ⟨8,8,1⟩ ⟨0,0,0⟩ 0 k) = 21152202824807 := by
    rw [show (180 : ℕ) = 168+12 by rfl, Finset.sum_range_add, h168, excludeB8J8Part168]
  have h192 : (∑ k ∈ Finset.range 192, upperTerm 512 ⟨8,8,1⟩ ⟨0,0,0⟩ 0 k) = 21158212343023 := by
    rw [show (192 : ℕ) = 180+12 by rfl, Finset.sum_range_add, h180, excludeB8J8Part180]
  have h204 : (∑ k ∈ Finset.range 204, upperTerm 512 ⟨8,8,1⟩ ⟨0,0,0⟩ 0 k) = 21159062334039 := by
    rw [show (204 : ℕ) = 192+12 by rfl, Finset.sum_range_add, h192, excludeB8J8Part192]
  have h209 : (∑ k ∈ Finset.range 209, upperTerm 512 ⟨8,8,1⟩ ⟨0,0,0⟩ 0 k) = 21159071752095 := by
    rw [show (209 : ℕ) = 204+5 by rfl, Finset.sum_range_add, h204, excludeB8J8Part204]
  unfold upperMass
  change (∑ k ∈ Finset.range 209, upperTerm 512 ⟨8,8,1⟩ ⟨0,0,0⟩ 0 k) < 21230822871131
  rw [h209]
  decide

end Height2307Orders

end Merged_Z6970H2307OrderExclusions
