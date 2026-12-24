-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Estuary042

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
/- MossCellsN71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 86000000
set_option maxRecDepth 48000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Rest71.Moss
open Finset Filtration Geometry Slab71 MvPolynomial
theorem deepN : rows 0 3 5 0 0 0 192 = 857714814326592 := by decide +kernel
theorem priceN0 : rows 0 3 5 99 0 27 322 = 855455760281711 := by decide +kernel
theorem priceN2 : rows 0 3 5 99 2 23 354 = 852367435586858 := by decide +kernel
theorem priceN3 : rows 0 3 5 99 3 20 385 = 854511078025228 := by decide +kernel
theorem priceN4 : rows 0 3 5 99 4 16 439 = 857967209647797 := by decide +kernel
theorem priceN5 : rows 0 3 5 99 5 11 474 = 857439285535980 := by decide +kernel
theorem priceN6 : rows 0 3 5 99 6 4 432 = 857115136884553 := by decide +kernel
theorem priceN7 : rows 0 3 5 99 7 3 399 = 829562441101005 := by decide +kernel
end Koala73.Rest71.Moss
end
end

/- MossCellsO71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 86000000
set_option maxRecDepth 48000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Rest71.Moss
open Finset Filtration Geometry Slab71 MvPolynomial
theorem deepO : rows 0 4 9 0 0 0 256 = 858470457065813 := by decide +kernel
theorem priceO0 : rows 0 4 9 138 0 15 404 = 854838754387494 := by decide +kernel
theorem priceO3 : rows 0 4 9 138 3 4 530 = 855945375955431 := by decide +kernel
theorem priceO5 : rows 0 4 9 138 5 2 443 = 816070263486293 := by decide +kernel
end Koala73.Rest71.Moss
end
end

/- MossCellsS71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 86000000
set_option maxRecDepth 48000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Rest71.Moss
open Finset Filtration Geometry Slab71 MvPolynomial
theorem deepS : rows 0 4 12 0 0 0 310 = 858106299080993 := by decide +kernel
theorem priceS0 : rows 0 4 12 138 0 6 470 = 850619802145005 := by decide +kernel
theorem priceS5 : rows 0 4 12 138 5 2 443 = 769457240153756 := by decide +kernel
end Koala73.Rest71.Moss
end
end

/- MossCellsU71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 86000000
set_option maxRecDepth 48000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Rest71.Moss
open Finset Filtration Geometry Slab71 MvPolynomial
theorem deepU : rows 0 5 7 0 0 0 319 = 858483824975775 := by decide +kernel
theorem priceU0 : rows 0 5 7 226 0 45 342 = 823185074750485 := by decide +kernel
theorem priceU3 : rows 0 5 7 226 3 1 497 = 858367985602496 := by decide +kernel
end Koala73.Rest71.Moss
end
end

/- MossCellsV71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 86000000
set_option maxRecDepth 48000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Rest71.Moss
open Finset Filtration Geometry Slab71 MvPolynomial
theorem deepV : rows 0 5 9 0 0 0 432 = 858599143089672 := by decide +kernel
theorem priceV0 : rows 0 5 9 371 0 45 450 = 854102536539624 := by decide +kernel
theorem priceV3 : rows 0 5 9 371 3 1 551 = 858630594377814 := by decide +kernel
end Koala73.Rest71.Moss
end
end

/- MossCellsZ71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 86000000
set_option maxRecDepth 48000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Rest71.Moss
open Finset Filtration Geometry Slab71 MvPolynomial
theorem priceZ0 : rows 0 3 1 22 0 19 403 = 834818305133621 := by decide +kernel
theorem priceZ2 : rows 0 3 1 22 2 12 608 = 854368982282417 := by decide +kernel
theorem priceZ4 : rows 0 3 1 22 4 2 484 = 800135908126654 := by decide +kernel
end Koala73.Rest71.Moss
end
end

/- MossLimits71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 86000000
set_option maxRecDepth 48000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Rest71.Moss
open Finset Filtration Geometry Slab71 MvPolynomial
open ProximityPrize.Benchmark Koala73.Protocol Slices Slices.Orbit Filtration.Third71
variable {S T : Points} {k z y M R : ℕ} {h v : Forms} {r : I → K}
attribute [local irreducible] layers rows
theorem ban (hr : Fits r S) (hk : k ≤ 155) (hh : Block k S v)
    (hm : M ≤ 1800) (hst : 3300 < (M+1)*z ∨ 8082 < (M+1)*y)
    (hl : layers Slab71.U Slab71.V 3 3300 8082 z y M = R)
    (hx : k*6579786808758+R ≤ 928971634321835)
    (hz : z ≤ weightedTotalDegree Fin.val v) (hy : y ≤ v.totalDegree) : False := by
  unfold Fits at hr
  have hn : Fintype.card I = 262144 := IRSProfile.card_index
  have ha := Pivot71.Tail.test hn pins_away hr hk hh hz hy hm hst
  rw [hl] at ha
  omega
theorem limitA (hr : Fits r S) (hc : Cut S T 0 3 1 h) (hh : Block 87 T v) :
    v.totalDegree+5*weightedTotalDegree Fin.val v ≤ 40 := by
  have ht : weightedTotalDegree Fin.val v ≤ 3*v.totalDegree :=
    Loom.cap_equiv.mpr (((WeightCap.of_total (p:=v) le_rfl).scale 3).decrease _
      (fun i => by rw [mul_one]; exact Nat.le_of_lt_succ i.isLt))
  have h0 : weightedTotalDegree Fin.val v < 0 ∨ v.totalDegree < 33 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceA0 (by decide) (Nat.le_of_not_lt h₁))
  have h2 : weightedTotalDegree Fin.val v < 2 ∨ v.totalDegree < 28 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceA2 (by decide) (Nat.le_of_not_lt h₁))
  have h3 : weightedTotalDegree Fin.val v < 3 ∨ v.totalDegree < 25 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceA3 (by decide) (Nat.le_of_not_lt h₁))
  have h4 : weightedTotalDegree Fin.val v < 4 ∨ v.totalDegree < 21 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceA4 (by decide) (Nat.le_of_not_lt h₁))
  have h5 : weightedTotalDegree Fin.val v < 5 ∨ v.totalDegree < 16 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceA5 (by decide) (Nat.le_of_not_lt h₁))
  have h6 : weightedTotalDegree Fin.val v < 6 ∨ v.totalDegree < 9 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceA6 (by decide) (Nat.le_of_not_lt h₁))
  have h7 : weightedTotalDegree Fin.val v < 7 ∨ v.totalDegree < 3 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceA7 (by decide) (Nat.le_of_not_lt h₁))
  omega
theorem limitB (hr : Fits r S) (hc : Cut S T 0 4 2 h) (hh : Block 107 T v) :
    v.totalDegree+5*weightedTotalDegree Fin.val v ≤ 32 := by
  have ht : weightedTotalDegree Fin.val v ≤ 3*v.totalDegree :=
    Loom.cap_equiv.mpr (((WeightCap.of_total (p:=v) le_rfl).scale 3).decrease _
      (fun i => by rw [mul_one]; exact Nat.le_of_lt_succ i.isLt))
  have h0 : weightedTotalDegree Fin.val v < 0 ∨ v.totalDegree < 29 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceB0 (by decide) (Nat.le_of_not_lt h₁))
  have h1 : weightedTotalDegree Fin.val v < 1 ∨ v.totalDegree < 26 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceB1 (by decide) (Nat.le_of_not_lt h₁))
  have h2 : weightedTotalDegree Fin.val v < 2 ∨ v.totalDegree < 23 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceB2 (by decide) (Nat.le_of_not_lt h₁))
  have h3 : weightedTotalDegree Fin.val v < 3 ∨ v.totalDegree < 18 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceB3 (by decide) (Nat.le_of_not_lt h₁))
  have h4 : weightedTotalDegree Fin.val v < 4 ∨ v.totalDegree < 12 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceB4 (by decide) (Nat.le_of_not_lt h₁))
  have h5 : weightedTotalDegree Fin.val v < 5 ∨ v.totalDegree < 3 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceB5 (by decide) (Nat.le_of_not_lt h₁))
  have h7 : weightedTotalDegree Fin.val v < 7 ∨ v.totalDegree < 3 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceB7 (by decide) (Nat.le_of_not_lt h₁))
  omega
theorem limitC (hr : Fits r S) (hc : Cut S T 0 4 6 h) (hh : Block 132 T v) :
    v.totalDegree+5*weightedTotalDegree Fin.val v ≤ 28 := by
  have ht : weightedTotalDegree Fin.val v ≤ 3*v.totalDegree :=
    Loom.cap_equiv.mpr (((WeightCap.of_total (p:=v) le_rfl).scale 3).decrease _
      (fun i => by rw [mul_one]; exact Nat.le_of_lt_succ i.isLt))
  have h0 : weightedTotalDegree Fin.val v < 0 ∨ v.totalDegree < 24 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceC0 (by decide) (Nat.le_of_not_lt h₁))
  have h2 : weightedTotalDegree Fin.val v < 2 ∨ v.totalDegree < 18 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceC2 (by decide) (Nat.le_of_not_lt h₁))
  have h3 : weightedTotalDegree Fin.val v < 3 ∨ v.totalDegree < 14 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceC3 (by decide) (Nat.le_of_not_lt h₁))
  have h4 : weightedTotalDegree Fin.val v < 4 ∨ v.totalDegree < 8 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceC4 (by decide) (Nat.le_of_not_lt h₁))
  have h5 : weightedTotalDegree Fin.val v < 5 ∨ v.totalDegree < 2 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceC5 (by decide) (Nat.le_of_not_lt h₁))
  omega
theorem limitD (hr : Fits r S) (hc : Cut S T 20 3 1 h) (hh : Block 111 T v) :
    v.totalDegree+5*weightedTotalDegree Fin.val v ≤ 72 := by
  have ht : weightedTotalDegree Fin.val v ≤ 3*v.totalDegree :=
    Loom.cap_equiv.mpr (((WeightCap.of_total (p:=v) le_rfl).scale 3).decrease _
      (fun i => by rw [mul_one]; exact Nat.le_of_lt_succ i.isLt))
  have h0 : weightedTotalDegree Fin.val v < 0 ∨ v.totalDegree < 55 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceD0 (by decide) (Nat.le_of_not_lt h₁))
  have h4 : weightedTotalDegree Fin.val v < 4 ∨ v.totalDegree < 46 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceD4 (by decide) (Nat.le_of_not_lt h₁))
  have h6 : weightedTotalDegree Fin.val v < 6 ∨ v.totalDegree < 41 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceD6 (by decide) (Nat.le_of_not_lt h₁))
  have h7 : weightedTotalDegree Fin.val v < 7 ∨ v.totalDegree < 38 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceD7 (by decide) (Nat.le_of_not_lt h₁))
  have h8 : weightedTotalDegree Fin.val v < 8 ∨ v.totalDegree < 33 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceD8 (by decide) (Nat.le_of_not_lt h₁))
  have h9 : weightedTotalDegree Fin.val v < 9 ∨ v.totalDegree < 28 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceD9 (by decide) (Nat.le_of_not_lt h₁))
  have h10 : weightedTotalDegree Fin.val v < 10 ∨ v.totalDegree < 22 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceD10 (by decide) (Nat.le_of_not_lt h₁))
  have h11 : weightedTotalDegree Fin.val v < 11 ∨ v.totalDegree < 14 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceD11 (by decide) (Nat.le_of_not_lt h₁))
  have h12 : weightedTotalDegree Fin.val v < 12 ∨ v.totalDegree < 5 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceD12 (by decide) (Nat.le_of_not_lt h₁))
  have h14 : weightedTotalDegree Fin.val v < 14 ∨ v.totalDegree < 5 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceD14 (by decide) (Nat.le_of_not_lt h₁))
  omega
theorem limitE (hr : Fits r S)  (hh : Block 110 S v) :
    v.totalDegree+5*weightedTotalDegree Fin.val v ≤ 155 := by
  have ht : weightedTotalDegree Fin.val v ≤ 3*v.totalDegree :=
    Loom.cap_equiv.mpr (((WeightCap.of_total (p:=v) le_rfl).scale 3).decrease _
      (fun i => by rw [mul_one]; exact Nat.le_of_lt_succ i.isLt))
  have h0 : weightedTotalDegree Fin.val v < 0 ∨ v.totalDegree < 105 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hh (by decide) (by decide) priceE0 (by decide) (Nat.le_of_not_lt h₁))
  have h1 : weightedTotalDegree Fin.val v < 1 ∨ v.totalDegree < 103 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hh (by decide) (by decide) priceE1 (by decide) (Nat.le_of_not_lt h₁))
  have h2 : weightedTotalDegree Fin.val v < 2 ∨ v.totalDegree < 102 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hh (by decide) (by decide) priceE2 (by decide) (Nat.le_of_not_lt h₁))
  have h3 : weightedTotalDegree Fin.val v < 3 ∨ v.totalDegree < 100 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hh (by decide) (by decide) priceE3 (by decide) (Nat.le_of_not_lt h₁))
  have h4 : weightedTotalDegree Fin.val v < 4 ∨ v.totalDegree < 98 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hh (by decide) (by decide) priceE4 (by decide) (Nat.le_of_not_lt h₁))
  have h5 : weightedTotalDegree Fin.val v < 5 ∨ v.totalDegree < 96 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hh (by decide) (by decide) priceE5 (by decide) (Nat.le_of_not_lt h₁))
  have h6 : weightedTotalDegree Fin.val v < 6 ∨ v.totalDegree < 95 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hh (by decide) (by decide) priceE6 (by decide) (Nat.le_of_not_lt h₁))
  have h7 : weightedTotalDegree Fin.val v < 7 ∨ v.totalDegree < 93 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hh (by decide) (by decide) priceE7 (by decide) (Nat.le_of_not_lt h₁))
  have h8 : weightedTotalDegree Fin.val v < 8 ∨ v.totalDegree < 91 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hh (by decide) (by decide) priceE8 (by decide) (Nat.le_of_not_lt h₁))
  have h9 : weightedTotalDegree Fin.val v < 9 ∨ v.totalDegree < 89 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hh (by decide) (by decide) priceE9 (by decide) (Nat.le_of_not_lt h₁))
  have h10 : weightedTotalDegree Fin.val v < 10 ∨ v.totalDegree < 87 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hh (by decide) (by decide) priceE10 (by decide) (Nat.le_of_not_lt h₁))
  have h11 : weightedTotalDegree Fin.val v < 11 ∨ v.totalDegree < 84 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hh (by decide) (by decide) priceE11 (by decide) (Nat.le_of_not_lt h₁))
  have h12 : weightedTotalDegree Fin.val v < 12 ∨ v.totalDegree < 82 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hh (by decide) (by decide) priceE12 (by decide) (Nat.le_of_not_lt h₁))
  have h13 : weightedTotalDegree Fin.val v < 13 ∨ v.totalDegree < 80 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hh (by decide) (by decide) priceE13 (by decide) (Nat.le_of_not_lt h₁))
  have h14 : weightedTotalDegree Fin.val v < 14 ∨ v.totalDegree < 77 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hh (by decide) (by decide) priceE14 (by decide) (Nat.le_of_not_lt h₁))
  have h15 : weightedTotalDegree Fin.val v < 15 ∨ v.totalDegree < 74 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hh (by decide) (by decide) priceE15 (by decide) (Nat.le_of_not_lt h₁))
  have h16 : weightedTotalDegree Fin.val v < 16 ∨ v.totalDegree < 71 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hh (by decide) (by decide) priceE16 (by decide) (Nat.le_of_not_lt h₁))
  have h17 : weightedTotalDegree Fin.val v < 17 ∨ v.totalDegree < 68 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hh (by decide) (by decide) priceE17 (by decide) (Nat.le_of_not_lt h₁))
  have h18 : weightedTotalDegree Fin.val v < 18 ∨ v.totalDegree < 64 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hh (by decide) (by decide) priceE18 (by decide) (Nat.le_of_not_lt h₁))
  have h19 : weightedTotalDegree Fin.val v < 19 ∨ v.totalDegree < 60 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hh (by decide) (by decide) priceE19 (by decide) (Nat.le_of_not_lt h₁))
  have h20 : weightedTotalDegree Fin.val v < 20 ∨ v.totalDegree < 56 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hh (by decide) (by decide) priceE20 (by decide) (Nat.le_of_not_lt h₁))
  have h21 : weightedTotalDegree Fin.val v < 21 ∨ v.totalDegree < 51 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hh (by decide) (by decide) priceE21 (by decide) (Nat.le_of_not_lt h₁))
  have h22 : weightedTotalDegree Fin.val v < 22 ∨ v.totalDegree < 45 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hh (by decide) (by decide) priceE22 (by decide) (Nat.le_of_not_lt h₁))
  have h23 : weightedTotalDegree Fin.val v < 23 ∨ v.totalDegree < 38 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hh (by decide) (by decide) priceE23 (by decide) (Nat.le_of_not_lt h₁))
  have h24 : weightedTotalDegree Fin.val v < 24 ∨ v.totalDegree < 30 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hh (by decide) (by decide) priceE24 (by decide) (Nat.le_of_not_lt h₁))
  have h25 : weightedTotalDegree Fin.val v < 25 ∨ v.totalDegree < 22 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hh (by decide) (by decide) priceE25 (by decide) (Nat.le_of_not_lt h₁))
  have h26 : weightedTotalDegree Fin.val v < 26 ∨ v.totalDegree < 13 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hh (by decide) (by decide) priceE26 (by decide) (Nat.le_of_not_lt h₁))
  have h27 : weightedTotalDegree Fin.val v < 27 ∨ v.totalDegree < 9 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hh (by decide) (by decide) priceE27 (by decide) (Nat.le_of_not_lt h₁))
  omega
theorem limitF (hr : Fits r S)  (hh : Block 20 S v) :
    v.totalDegree+5*weightedTotalDegree Fin.val v ≤ 40 := by
  have ht : weightedTotalDegree Fin.val v ≤ 3*v.totalDegree :=
    Loom.cap_equiv.mpr (((WeightCap.of_total (p:=v) le_rfl).scale 3).decrease _
      (fun i => by rw [mul_one]; exact Nat.le_of_lt_succ i.isLt))
  have h0 : weightedTotalDegree Fin.val v < 0 ∨ v.totalDegree < 28 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hh (by decide) (by decide) priceF0 (by decide) (Nat.le_of_not_lt h₁))
  have h3 : weightedTotalDegree Fin.val v < 3 ∨ v.totalDegree < 22 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hh (by decide) (by decide) priceF3 (by decide) (Nat.le_of_not_lt h₁))
  have h4 : weightedTotalDegree Fin.val v < 4 ∨ v.totalDegree < 19 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hh (by decide) (by decide) priceF4 (by decide) (Nat.le_of_not_lt h₁))
  have h5 : weightedTotalDegree Fin.val v < 5 ∨ v.totalDegree < 16 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hh (by decide) (by decide) priceF5 (by decide) (Nat.le_of_not_lt h₁))
  have h6 : weightedTotalDegree Fin.val v < 6 ∨ v.totalDegree < 10 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hh (by decide) (by decide) priceF6 (by decide) (Nat.le_of_not_lt h₁))
  have h7 : weightedTotalDegree Fin.val v < 7 ∨ v.totalDegree < 3 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hh (by decide) (by decide) priceF7 (by decide) (Nat.le_of_not_lt h₁))
  omega
theorem limitG (hr : Fits r S)  (hh : Block 0 S v) :
    v.totalDegree ≤ 23 ∧ (5 ≤ weightedTotalDegree Fin.val v → v.totalDegree ≤ 9) ∧ weightedTotalDegree Fin.val v ≤ 5 ∧
    (3 ≤ weightedTotalDegree Fin.val v → v.totalDegree ≤ 17) ∧
    (4 ≤ weightedTotalDegree Fin.val v → v.totalDegree ≤ 14) := by
  have ht : weightedTotalDegree Fin.val v ≤ 3*v.totalDegree :=
    Loom.cap_equiv.mpr (((WeightCap.of_total (p:=v) le_rfl).scale 3).decrease _
      (fun i => by rw [mul_one]; exact Nat.le_of_lt_succ i.isLt))
  have h0 : weightedTotalDegree Fin.val v < 0 ∨ v.totalDegree < 24 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hh (by decide) (by decide) priceG0 (by decide) (Nat.le_of_not_lt h₁))
  have h3 : weightedTotalDegree Fin.val v < 3 ∨ v.totalDegree < 18 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hh (by decide) (by decide) priceG3 (by decide) (Nat.le_of_not_lt h₁))
  have h4 : weightedTotalDegree Fin.val v < 4 ∨ v.totalDegree < 15 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hh (by decide) (by decide) priceG4 (by decide) (Nat.le_of_not_lt h₁))
  have h5 : weightedTotalDegree Fin.val v < 5 ∨ v.totalDegree < 10 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hh (by decide) (by decide) priceG5 (by decide) (Nat.le_of_not_lt h₁))
  have h6 : weightedTotalDegree Fin.val v < 6 ∨ v.totalDegree < 2 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hh (by decide) (by decide) priceG6 (by decide) (Nat.le_of_not_lt h₁))
  omega
theorem limitH (hr : Fits r S) (hc : Cut S T 0 5 2 h) (hh : Block 129 T v) :
    v.totalDegree ≤ 44 ∧ weightedTotalDegree Fin.val v ≤ 2 := by
  have ht : weightedTotalDegree Fin.val v ≤ 3*v.totalDegree :=
    Loom.cap_equiv.mpr (((WeightCap.of_total (p:=v) le_rfl).scale 3).decrease _
      (fun i => by rw [mul_one]; exact Nat.le_of_lt_succ i.isLt))
  have h0 : weightedTotalDegree Fin.val v < 0 ∨ v.totalDegree < 45 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceH0 (by decide) (Nat.le_of_not_lt h₁))
  have h3 : weightedTotalDegree Fin.val v < 3 ∨ v.totalDegree < 1 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceH3 (by decide) (Nat.le_of_not_lt h₁))
  omega
theorem limitI (hr : Fits r S)  (hh : Block 68 S v) :
    v.totalDegree+5*weightedTotalDegree Fin.val v ≤ 66 := by
  have ht : weightedTotalDegree Fin.val v ≤ 3*v.totalDegree :=
    Loom.cap_equiv.mpr (((WeightCap.of_total (p:=v) le_rfl).scale 3).decrease _
      (fun i => by rw [mul_one]; exact Nat.le_of_lt_succ i.isLt))
  have h0 : weightedTotalDegree Fin.val v < 0 ∨ v.totalDegree < 45 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hh (by decide) (by decide) priceI0 (by decide) (Nat.le_of_not_lt h₁))
  have h5 : weightedTotalDegree Fin.val v < 5 ∨ v.totalDegree < 36 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hh (by decide) (by decide) priceI5 (by decide) (Nat.le_of_not_lt h₁))
  have h7 : weightedTotalDegree Fin.val v < 7 ∨ v.totalDegree < 31 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hh (by decide) (by decide) priceI7 (by decide) (Nat.le_of_not_lt h₁))
  have h8 : weightedTotalDegree Fin.val v < 8 ∨ v.totalDegree < 27 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hh (by decide) (by decide) priceI8 (by decide) (Nat.le_of_not_lt h₁))
  have h9 : weightedTotalDegree Fin.val v < 9 ∨ v.totalDegree < 22 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hh (by decide) (by decide) priceI9 (by decide) (Nat.le_of_not_lt h₁))
  have h10 : weightedTotalDegree Fin.val v < 10 ∨ v.totalDegree < 16 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hh (by decide) (by decide) priceI10 (by decide) (Nat.le_of_not_lt h₁))
  have h11 : weightedTotalDegree Fin.val v < 11 ∨ v.totalDegree < 8 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hh (by decide) (by decide) priceI11 (by decide) (Nat.le_of_not_lt h₁))
  have h12 : weightedTotalDegree Fin.val v < 12 ∨ v.totalDegree < 4 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hh (by decide) (by decide) priceI12 (by decide) (Nat.le_of_not_lt h₁))
  omega
theorem limitJ (hr : Fits r S) (hc : Cut S T 0 5 6 h) (hh : Block 196 T v) :
    v.totalDegree ≤ 44 ∧ weightedTotalDegree Fin.val v ≤ 2 := by
  have ht : weightedTotalDegree Fin.val v ≤ 3*v.totalDegree :=
    Loom.cap_equiv.mpr (((WeightCap.of_total (p:=v) le_rfl).scale 3).decrease _
      (fun i => by rw [mul_one]; exact Nat.le_of_lt_succ i.isLt))
  have h0 : weightedTotalDegree Fin.val v < 0 ∨ v.totalDegree < 45 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceJ0 (by decide) (Nat.le_of_not_lt h₁))
  have h3 : weightedTotalDegree Fin.val v < 3 ∨ v.totalDegree < 1 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceJ3 (by decide) (Nat.le_of_not_lt h₁))
  omega
theorem limitK (hr : Fits r S) (hc : Cut S T 68 3 1 h) (hh : Block 106 T v) :
    v.totalDegree+5*weightedTotalDegree Fin.val v ≤ 101 := by
  have ht : weightedTotalDegree Fin.val v ≤ 3*v.totalDegree :=
    Loom.cap_equiv.mpr (((WeightCap.of_total (p:=v) le_rfl).scale 3).decrease _
      (fun i => by rw [mul_one]; exact Nat.le_of_lt_succ i.isLt))
  have h0 : weightedTotalDegree Fin.val v < 0 ∨ v.totalDegree < 72 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceK0 (by decide) (Nat.le_of_not_lt h₁))
  have h7 : weightedTotalDegree Fin.val v < 7 ∨ v.totalDegree < 58 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceK7 (by decide) (Nat.le_of_not_lt h₁))
  have h9 : weightedTotalDegree Fin.val v < 9 ∨ v.totalDegree < 53 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceK9 (by decide) (Nat.le_of_not_lt h₁))
  have h10 : weightedTotalDegree Fin.val v < 10 ∨ v.totalDegree < 50 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceK10 (by decide) (Nat.le_of_not_lt h₁))
  have h11 : weightedTotalDegree Fin.val v < 11 ∨ v.totalDegree < 46 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceK11 (by decide) (Nat.le_of_not_lt h₁))
  have h12 : weightedTotalDegree Fin.val v < 12 ∨ v.totalDegree < 42 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceK12 (by decide) (Nat.le_of_not_lt h₁))
  have h13 : weightedTotalDegree Fin.val v < 13 ∨ v.totalDegree < 37 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceK13 (by decide) (Nat.le_of_not_lt h₁))
  have h14 : weightedTotalDegree Fin.val v < 14 ∨ v.totalDegree < 31 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceK14 (by decide) (Nat.le_of_not_lt h₁))
  have h15 : weightedTotalDegree Fin.val v < 15 ∨ v.totalDegree < 25 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceK15 (by decide) (Nat.le_of_not_lt h₁))
  have h16 : weightedTotalDegree Fin.val v < 16 ∨ v.totalDegree < 17 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceK16 (by decide) (Nat.le_of_not_lt h₁))
  have h18 : weightedTotalDegree Fin.val v < 18 ∨ v.totalDegree < 6 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceK18 (by decide) (Nat.le_of_not_lt h₁))
  omega
theorem limitL (hr : Fits r S) (hc : Cut S T 0 3 4 h) (hh : Block 97 T v) :
    v.totalDegree+5*weightedTotalDegree Fin.val v ≤ 37 := by
  have ht : weightedTotalDegree Fin.val v ≤ 3*v.totalDegree :=
    Loom.cap_equiv.mpr (((WeightCap.of_total (p:=v) le_rfl).scale 3).decrease _
      (fun i => by rw [mul_one]; exact Nat.le_of_lt_succ i.isLt))
  have h0 : weightedTotalDegree Fin.val v < 0 ∨ v.totalDegree < 29 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceL0 (by decide) (Nat.le_of_not_lt h₁))
  have h2 : weightedTotalDegree Fin.val v < 2 ∨ v.totalDegree < 25 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceL2 (by decide) (Nat.le_of_not_lt h₁))
  have h3 : weightedTotalDegree Fin.val v < 3 ∨ v.totalDegree < 22 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceL3 (by decide) (Nat.le_of_not_lt h₁))
  have h4 : weightedTotalDegree Fin.val v < 4 ∨ v.totalDegree < 18 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceL4 (by decide) (Nat.le_of_not_lt h₁))
  have h5 : weightedTotalDegree Fin.val v < 5 ∨ v.totalDegree < 13 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceL5 (by decide) (Nat.le_of_not_lt h₁))
  have h6 : weightedTotalDegree Fin.val v < 6 ∨ v.totalDegree < 6 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceL6 (by decide) (Nat.le_of_not_lt h₁))
  have h7 : weightedTotalDegree Fin.val v < 7 ∨ v.totalDegree < 3 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceL7 (by decide) (Nat.le_of_not_lt h₁))
  omega
theorem limitM (hr : Fits r S) (hc : Cut S T 0 5 5 h) (hh : Block 174 T v) :
    v.totalDegree ≤ 44 ∧ weightedTotalDegree Fin.val v ≤ 2 := by
  have ht : weightedTotalDegree Fin.val v ≤ 3*v.totalDegree :=
    Loom.cap_equiv.mpr (((WeightCap.of_total (p:=v) le_rfl).scale 3).decrease _
      (fun i => by rw [mul_one]; exact Nat.le_of_lt_succ i.isLt))
  have h0 : weightedTotalDegree Fin.val v < 0 ∨ v.totalDegree < 45 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceM0 (by decide) (Nat.le_of_not_lt h₁))
  have h3 : weightedTotalDegree Fin.val v < 3 ∨ v.totalDegree < 1 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceM3 (by decide) (Nat.le_of_not_lt h₁))
  omega
theorem limitN (hr : Fits r S) (hc : Cut S T 0 3 5 h) (hh : Block 99 T v) :
    v.totalDegree+5*weightedTotalDegree Fin.val v ≤ 35 := by
  have ht : weightedTotalDegree Fin.val v ≤ 3*v.totalDegree :=
    Loom.cap_equiv.mpr (((WeightCap.of_total (p:=v) le_rfl).scale 3).decrease _
      (fun i => by rw [mul_one]; exact Nat.le_of_lt_succ i.isLt))
  have h0 : weightedTotalDegree Fin.val v < 0 ∨ v.totalDegree < 27 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceN0 (by decide) (Nat.le_of_not_lt h₁))
  have h2 : weightedTotalDegree Fin.val v < 2 ∨ v.totalDegree < 23 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceN2 (by decide) (Nat.le_of_not_lt h₁))
  have h3 : weightedTotalDegree Fin.val v < 3 ∨ v.totalDegree < 20 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceN3 (by decide) (Nat.le_of_not_lt h₁))
  have h4 : weightedTotalDegree Fin.val v < 4 ∨ v.totalDegree < 16 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceN4 (by decide) (Nat.le_of_not_lt h₁))
  have h5 : weightedTotalDegree Fin.val v < 5 ∨ v.totalDegree < 11 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceN5 (by decide) (Nat.le_of_not_lt h₁))
  have h6 : weightedTotalDegree Fin.val v < 6 ∨ v.totalDegree < 4 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceN6 (by decide) (Nat.le_of_not_lt h₁))
  have h7 : weightedTotalDegree Fin.val v < 7 ∨ v.totalDegree < 3 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceN7 (by decide) (Nat.le_of_not_lt h₁))
  omega
theorem limitO (hr : Fits r S) (hc : Cut S T 0 4 9 h) (hh : Block 138 T v) :
    v.totalDegree+5*weightedTotalDegree Fin.val v ≤ 27 := by
  have ht : weightedTotalDegree Fin.val v ≤ 3*v.totalDegree :=
    Loom.cap_equiv.mpr (((WeightCap.of_total (p:=v) le_rfl).scale 3).decrease _
      (fun i => by rw [mul_one]; exact Nat.le_of_lt_succ i.isLt))
  have h0 : weightedTotalDegree Fin.val v < 0 ∨ v.totalDegree < 15 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceO0 (by decide) (Nat.le_of_not_lt h₁))
  have h3 : weightedTotalDegree Fin.val v < 3 ∨ v.totalDegree < 4 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceO3 (by decide) (Nat.le_of_not_lt h₁))
  have h5 : weightedTotalDegree Fin.val v < 5 ∨ v.totalDegree < 2 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceO5 (by decide) (Nat.le_of_not_lt h₁))
  omega
theorem limitS (hr : Fits r S) (hc : Cut S T 0 4 12 h) (hh : Block 138 T v) :
    v.totalDegree+5*weightedTotalDegree Fin.val v ≤ 27 := by
  have ht : weightedTotalDegree Fin.val v ≤ 3*v.totalDegree :=
    Loom.cap_equiv.mpr (((WeightCap.of_total (p:=v) le_rfl).scale 3).decrease _
      (fun i => by rw [mul_one]; exact Nat.le_of_lt_succ i.isLt))
  have h0 : weightedTotalDegree Fin.val v < 0 ∨ v.totalDegree < 6 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceS0 (by decide) (Nat.le_of_not_lt h₁))
  have h5 : weightedTotalDegree Fin.val v < 5 ∨ v.totalDegree < 2 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceS5 (by decide) (Nat.le_of_not_lt h₁))
  omega
theorem limitU (hr : Fits r S) (hc : Cut S T 0 5 7 h) (hh : Block 226 T v) :
    v.totalDegree ≤ 44 ∧ weightedTotalDegree Fin.val v ≤ 2 := by
  have ht : weightedTotalDegree Fin.val v ≤ 3*v.totalDegree :=
    Loom.cap_equiv.mpr (((WeightCap.of_total (p:=v) le_rfl).scale 3).decrease _
      (fun i => by rw [mul_one]; exact Nat.le_of_lt_succ i.isLt))
  have h0 : weightedTotalDegree Fin.val v < 0 ∨ v.totalDegree < 45 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceU0 (by decide) (Nat.le_of_not_lt h₁))
  have h3 : weightedTotalDegree Fin.val v < 3 ∨ v.totalDegree < 1 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceU3 (by decide) (Nat.le_of_not_lt h₁))
  omega
theorem limitV (hr : Fits r S) (hc : Cut S T 0 5 9 h) (hh : Block 371 T v) :
    v.totalDegree ≤ 44 ∧ weightedTotalDegree Fin.val v ≤ 2 := by
  have ht : weightedTotalDegree Fin.val v ≤ 3*v.totalDegree :=
    Loom.cap_equiv.mpr (((WeightCap.of_total (p:=v) le_rfl).scale 3).decrease _
      (fun i => by rw [mul_one]; exact Nat.le_of_lt_succ i.isLt))
  have h0 : weightedTotalDegree Fin.val v < 0 ∨ v.totalDegree < 45 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceV0 (by decide) (Nat.le_of_not_lt h₁))
  have h3 : weightedTotalDegree Fin.val v < 3 ∨ v.totalDegree < 1 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceV3 (by decide) (Nat.le_of_not_lt h₁))
  omega
theorem limitZ (hr : Fits r S) (hc : Cut S T 0 3 1 h) (hh : Block 22 T v) :
    v.totalDegree+5*weightedTotalDegree Fin.val v ≤ 27 := by
  have ht : weightedTotalDegree Fin.val v ≤ 3*v.totalDegree :=
    Loom.cap_equiv.mpr (((WeightCap.of_total (p:=v) le_rfl).scale 3).decrease _
      (fun i => by rw [mul_one]; exact Nat.le_of_lt_succ i.isLt))
  have h0 : weightedTotalDegree Fin.val v < 0 ∨ v.totalDegree < 19 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceZ0 (by decide) (Nat.le_of_not_lt h₁))
  have h2 : weightedTotalDegree Fin.val v < 2 ∨ v.totalDegree < 12 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceZ2 (by decide) (Nat.le_of_not_lt h₁))
  have h4 : weightedTotalDegree Fin.val v < 4 ∨ v.totalDegree < 2 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceZ4 (by decide) (Nat.le_of_not_lt h₁))
  omega
end Koala73.Rest71.Moss
end
end

/- MossBranches71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 39000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Moss71
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol Filtration
open LakeCount71
open Filtration.Third71
open Power71 (missed Maximal)
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t u : Finset K} {a k w q N : ℕ}
variable {f h : Forms}
theorem fits (hg : Pond71 r g t a) (hd : a ≤ 131327)
    (hm : ∀ z ∈ t, 178469 ≤ (marks r (g z)).card) : Rest71.Moss.Fits r (pts g t) := by
    intro v hv
    obtain ⟨q,s,he,hq,hc,hh⟩ := hg.toPacket.exactSample71 hm v hv
    exact ⟨q,s,he,hq.trans hd,hc,hh⟩
theorem flat_sub {n b l : ℕ} {u₀ : Finset K} (hu₀ : u₀ ⊆ t) (hg : Pond71 r g t a) (hd : a ≤ 131500) (hn : 27≤n) (hu : n≤221)
    (hp : 16*((n+3)*(n+3)*(n+12)) ≤ (n-13)*(n-13)*b*(n+1))
    (hb : n+1≤b) (hl : 24582 < b*(l+1)) (ho : Maximal g u₀ l h)
    (hf : f ≠ 0) (hc : f.totalDegree + 5*weightedTotalDegree Fin.val f ≤ n) :
    (missed g u₀ h).card * 1056 ≤
      (235900*(n-13))*(235900*(n-13))*b*(n+1) + (missed g u₀ f).card * 1056 := by
  let u := missed g u₀ h \ missed g u₀ f
  have hs : u ⊆ u₀ := sdiff_subset.trans (filter_subset _ _)
  have hv : ∀ z ∈ u, eval (strand 3 g z) f = 0 := by
    intro z hz
    by_contra he
    exact (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨hs hz,he⟩)
  have hw : cap (weightedTotalDegree Fin.val f) f.totalDegree f :=
    ⟨WeightCap.of_total le_rfl,Loom.highest _ _⟩
  have hu' : n≤300 := by omega
  have hcnt := LakeCount71.count (h:=h) (l:=l) (b:=b) (k:=0) (e:=n+1) (n:=n) hg hd (hs.trans hu₀) hs hf hw
    (fun z hz => thick_one.mpr (by rw [aeval_eq_eval];exact hv z hz)) hf hw hv
    hc hn hu' hp (by omega) (by omega) hb hl ho
    (fun z hz => (mem_filter.mp (mem_sdiff.mp hz).1).2)
  have hi : (missed g u₀ h).card ≤ u.card + (missed g u₀ f).card := by
    exact card_le_card_sdiff_add_card
  exact (Nat.mul_le_mul_right 1056 hi).trans (by rw [add_mul];exact Nat.add_le_add_right hcnt _)
theorem branchA (hg : Pond71 r g t a) (hd : a ≤ 131327)
    (hm : ∀ z ∈ t, 178469 ≤ (marks r (g z)).card) (ho : Maximal g t 0 h)
    (hh : Slab71.Block 0 (pts g t) h) (hw : 3 ≤ weightedTotalDegree Fin.val h)
    (hq : 1 ≤ h.totalDegree) : (missed g t h).card ≤ 151000000000000000 := by
  have hr := fits hg hd hm
  have hs : missed g t h ⊆ t := filter_subset _ _
  have hc := cut hh hw hq
  obtain ⟨v,hv,hu⟩ := Moss71.block hr hs 87 (by decide)
  have hn := Rest71.Moss.limitA hr hc hv
  obtain ⟨p,hp,hpc,hpv⟩ := Rest71.Moss.deepCut hc hr (by decide) Rest71.Moss.deepA (by decide)
  obtain ⟨x,hx,hxo⟩ := Moss71.block hr hs 22 (by decide)
  have hnx := Rest71.Moss.limitZ hr hc hx
  have h0 := LakeCount71.step (l:=0) (b:=24583) (n:=27) hg (by omega) (by decide) (by decide)
    (by decide) (by decide) (by decide) ho hx.1 hnx
  have h1 := flat_sub (l:=22) (b:=1069) (n:=40) hs hg (by omega) (by decide) (by decide)
    (by decide) (by decide) (by decide) hxo hv.1 hn
  have h2 := ((Canvas71.jet131327 hg.toPacket hd hm).remove (by decide) hh hw).trimmed_last (l:=87) (b:=280) (k:=177) (e:=120) hg (by omega) (by decide) (by decide) hs hu hp hpc hpv
    (by decide) (by decide) (by decide) (by decide) (by decide)
  omega
theorem branchB (hg : Pond71 r g t a) (hd : a ≤ 131327)
    (hm : ∀ z ∈ t, 178469 ≤ (marks r (g z)).card) (ho : Maximal g t 0 h)
    (hh : Slab71.Block 0 (pts g t) h) (hw : 4 ≤ weightedTotalDegree Fin.val h)
    (hq : 2 ≤ h.totalDegree) : (missed g t h).card ≤ 103297975348906505 := by
  have hr := fits hg hd hm
  have hs : missed g t h ⊆ t := filter_subset _ _
  have hc := cut hh hw hq
  obtain ⟨v,hv,hu⟩ := Moss71.block hr hs 107 (by decide)
  have hn := Rest71.Moss.limitB hr hc hv
  obtain ⟨p,hp,hpc,hpv⟩ := Rest71.Moss.deepCut hc hr (by decide) Rest71.Moss.deepB (by decide)
  have h1 := LakeCount71.step (l:=0) (b:=24583) (n:=32) hg (by omega) (by decide) (by decide)
    (by decide) (by decide) (by decide) ho hv.1 hn
  have h2 := ((Canvas71.jet131327 hg.toPacket hd hm).remove (by decide) hh hw).trimmed_last (l:=107) (b:=228) (k:=204) (e:=96) hg (by omega) (by decide) (by decide) hs hu hp hpc hpv
    (by decide) (by decide) (by decide) (by decide) (by decide)
  omega
theorem branchC (hg : Pond71 r g t a) (hd : a ≤ 131327)
    (hm : ∀ z ∈ t, 178469 ≤ (marks r (g z)).card) (ho : Maximal g t 0 h)
    (hh : Slab71.Block 0 (pts g t) h) (hw : 4 ≤ weightedTotalDegree Fin.val h)
    (hq : 6 ≤ h.totalDegree) : (missed g t h).card ≤ 67864613069307528 := by
  have hr := fits hg hd hm
  have hs : missed g t h ⊆ t := filter_subset _ _
  have hc := cut hh hw hq
  obtain ⟨v,hv,hu⟩ := Moss71.block hr hs 132 (by decide)
  have hn := Rest71.Moss.limitC hr hc hv
  obtain ⟨p,hp,hpc,hpv⟩ := Rest71.Moss.deepCut hc hr (by decide) Rest71.Moss.deepC (by decide)
  have h1 := LakeCount71.step (l:=0) (b:=24583) (n:=28) hg (by omega) (by decide) (by decide)
    (by decide) (by decide) (by decide) ho hv.1 hn
  have h2 := ((Canvas71.jet131327 hg.toPacket hd hm).remove (by decide) hh hw).trimmed_last (l:=132) (b:=185) (k:=228) (e:=80) hg (by omega) (by decide) (by decide) hs hu hp hpc hpv
    (by decide) (by decide) (by decide) (by decide) (by decide)
  omega
theorem branchD (hg : Pond71 r g t a) (hd : a ≤ 131327)
    (hm : ∀ z ∈ t, 178469 ≤ (marks r (g z)).card) (ho : Maximal g t 20 h)
    (hh : Slab71.Block 20 (pts g t) h) (hw : 3 ≤ weightedTotalDegree Fin.val h)
    {y : Forms} (hf : Canvas71.Bounded g t 42 103 311 y) (hp : h ∣ y) (hq : 1 ≤ h.totalDegree) : (missed g t h).card ≤ 137380010829965179 := by
  have hr := fits hg hd hm
  have hs : missed g t h ⊆ t := filter_subset _ _
  have hc := cut hh hw hq
  obtain ⟨v,hv,hu⟩ := Moss71.block hr hs 111 (by decide)
  have hn := Rest71.Moss.limitD hr hc hv
  obtain ⟨p,hp0,hpc,hpv⟩ := Rest71.Moss.deepCut hc hr (by decide) Rest71.Moss.deepD (by decide)
  have h1 := LakeCount71.step (l:=20) (b:=1171) (n:=72) hg (by omega) (by decide) (by decide)
    (by decide) (by decide) (by decide) ho hv.1 hn
  have h2 := (hf.trim hp hw).trimmed_last (l:=111) (b:=220) (k:=165) (e:=132) hg (by omega) (by decide) (by decide) hs hu hp0 hpc hpv
    (by decide) (by decide) (by decide) (by decide) (by decide)
  omega
theorem branchK (hg : Pond71 r g t a) (hd : a ≤ 131327)
    (hm : ∀ z ∈ t, 178469 ≤ (marks r (g z)).card) (ho : Maximal g t 68 h)
    (hh : Slab71.Block 68 (pts g t) h) (hw : 3 ≤ weightedTotalDegree Fin.val h)
    {y : Forms} (hf : Canvas71.Bounded g t 42 103 311 y) (hp : h ∣ y) (hq : 1 ≤ h.totalDegree) : (missed g t h).card ≤ 164259931842677045 := by
  have hr := fits hg hd hm
  have hs : missed g t h ⊆ t := filter_subset _ _
  have hc := cut hh hw hq
  obtain ⟨v,hv,hu⟩ := Moss71.block hr hs 106 (by decide)
  have hn := Rest71.Moss.limitK hr hc hv
  obtain ⟨p,hp0,hpc,hpv⟩ := Rest71.Moss.deepCut hc hr (by decide) Rest71.Moss.deepK (by decide)
  have h1 := LakeCount71.step (l:=68) (b:=357) (n:=101) hg (by omega) (by decide) (by decide)
    (by decide) (by decide) (by decide) ho hv.1 hn
  have h2 := (hf.trim hp hw).trimmed_last (l:=106) (b:=230) (k:=147) (e:=155) hg (by omega) (by decide) (by decide) hs hu hp0 hpc hpv
    (by decide) (by decide) (by decide) (by decide) (by decide)
  omega
theorem branchL (hg : Pond71 r g t a) (hd : a ≤ 131327)
    (hm : ∀ z ∈ t, 178469 ≤ (marks r (g z)).card) (ho : Maximal g t 0 h)
    (hh : Slab71.Block 0 (pts g t) h) (hw : 3 ≤ weightedTotalDegree Fin.val h)
    (hq : 4 ≤ h.totalDegree) : (missed g t h).card ≤ 143009527553896022 := by
  have hr := fits hg hd hm
  have hs : missed g t h ⊆ t := filter_subset _ _
  have hc := cut hh hw hq
  obtain ⟨v,hv,hu⟩ := Moss71.block hr hs 97 (by decide)
  have hn := Rest71.Moss.limitL hr hc hv
  obtain ⟨p,hp,hpc,hpv⟩ := Rest71.Moss.deepCut hc hr (by decide) Rest71.Moss.deepL (by decide)
  have h1 := LakeCount71.step (l:=0) (b:=24583) (n:=37) hg (by omega) (by decide) (by decide)
    (by decide) (by decide) (by decide) ho hv.1 hn
  have h2 := ((Canvas71.jet131327 hg.toPacket hd hm).remove (by decide) hh hw).trimmed_last (l:=97) (b:=251) (k:=188) (e:=109) hg (by omega) (by decide) (by decide) hs hu hp hpc hpv
    (by decide) (by decide) (by decide) (by decide) (by decide)
  omega
theorem branchN (hg : Pond71 r g t a) (hd : a ≤ 131327)
    (hm : ∀ z ∈ t, 178469 ≤ (marks r (g z)).card) (ho : Maximal g t 0 h)
    (hh : Slab71.Block 0 (pts g t) h) (hw : 3 ≤ weightedTotalDegree Fin.val h)
    (hq : 5 ≤ h.totalDegree) : (missed g t h).card ≤ 131849843568182727 := by
  have hr := fits hg hd hm
  have hs : missed g t h ⊆ t := filter_subset _ _
  have hc := cut hh hw hq
  obtain ⟨v,hv,hu⟩ := Moss71.block hr hs 99 (by decide)
  have hn := Rest71.Moss.limitN hr hc hv
  obtain ⟨p,hp,hpc,hpv⟩ := Rest71.Moss.deepCut hc hr (by decide) Rest71.Moss.deepN (by decide)
  have h1 := LakeCount71.step (l:=0) (b:=24583) (n:=35) hg (by omega) (by decide) (by decide)
    (by decide) (by decide) (by decide) ho hv.1 hn
  have h2 := ((Canvas71.jet131327 hg.toPacket hd hm).remove (by decide) hh hw).trimmed_last (l:=99) (b:=246) (k:=192) (e:=106) hg (by omega) (by decide) (by decide) hs hu hp hpc hpv
    (by decide) (by decide) (by decide) (by decide) (by decide)
  omega
theorem branchO (hg : Pond71 r g t a) (hd : a ≤ 131327)
    (hm : ∀ z ∈ t, 178469 ≤ (marks r (g z)).card) (ho : Maximal g t 0 h)
    (hh : Slab71.Block 0 (pts g t) h) (hw : 4 ≤ weightedTotalDegree Fin.val h)
    (hq : 9 ≤ h.totalDegree) : (missed g t h).card ≤ 53294084567332424 := by
  have hr := fits hg hd hm
  have hs : missed g t h ⊆ t := filter_subset _ _
  have hc := cut hh hw hq
  obtain ⟨v,hv,hu⟩ := Moss71.block hr hs 138 (by decide)
  have hn := Rest71.Moss.limitO hr hc hv
  obtain ⟨p,hp,hpc,hpv⟩ := Rest71.Moss.deepCut hc hr (by decide) Rest71.Moss.deepO (by decide)
  have h1 := LakeCount71.step (l:=0) (b:=24583) (n:=27) hg (by omega) (by decide) (by decide)
    (by decide) (by decide) (by decide) ho hv.1 hn
  have h2 := ((Canvas71.jet131327 hg.toPacket hd hm).remove (by decide) hh hw).trimmed_last (l:=138) (b:=177) (k:=256) (e:=65) hg (by omega) (by decide) (by decide) hs hu hp hpc hpv
    (by decide) (by decide) (by decide) (by decide) (by decide)
  omega
theorem branchS (hg : Pond71 r g t a) (hd : a ≤ 131327)
    (hm : ∀ z ∈ t, 178469 ≤ (marks r (g z)).card) (ho : Maximal g t 0 h)
    (hh : Slab71.Block 0 (pts g t) h) (hw : 4 ≤ weightedTotalDegree Fin.val h)
    (hq : 12 ≤ h.totalDegree) : (missed g t h).card ≤ 39793984270804696 := by
  have hr := fits hg hd hm
  have hs : missed g t h ⊆ t := filter_subset _ _
  have hc := cut hh hw hq
  obtain ⟨v,hv,hu⟩ := Moss71.block hr hs 138 (by decide)
  have hn := Rest71.Moss.limitS hr hc hv
  obtain ⟨p,hp,hpc,hpv⟩ := Rest71.Moss.deepCut hc hr (by decide) Rest71.Moss.deepS (by decide)
  have h1 := LakeCount71.step (l:=0) (b:=24583) (n:=27) hg (by omega) (by decide) (by decide)
    (by decide) (by decide) (by decide) ho hv.1 hn
  have h2 := ((Canvas71.jet131327 hg.toPacket hd hm).remove (by decide) hh hw).trimmed_last (l:=138) (b:=177) (k:=310) (e:=46) hg (by omega) (by decide) (by decide) hs hu hp hpc hpv
    (by decide) (by decide) (by decide) (by decide) (by decide)
  omega
theorem branchH (hg : Pond71 r g t a) (hd : a ≤ 131327)
    (hm : ∀ z ∈ t, 178469 ≤ (marks r (g z)).card)
    (hh : Slab71.Block 0 (pts g t) h) (hw : 5 ≤ weightedTotalDegree Fin.val h)
    (hq : 2 ≤ h.totalDegree) : (missed g t h).card ≤ 59167148540300000 := by
  have hr := fits hg hd hm
  have hs : missed g t h ⊆ t := filter_subset _ _
  have hc := cut hh hw hq
  obtain ⟨p,hp,hpc,hpv⟩ := Rest71.Moss.deepCut hc hr (by decide) Rest71.Moss.deepH (by decide)
  obtain ⟨v,hv,hu⟩ := Slab71.high_maximal (by decide : 129 ≤ 1800) hp
    ⟨hpc.1.mono (by decide),hpc.2.mono (by decide)⟩
    (fun x hx => thick_anti _ (by decide : 129+1 ≤ 245+1) (hpv x hx))
  have hn := Rest71.Moss.limitH hr hc hv
  have h1 := LakeCount71.first (N:=200000000000000) g (missed g t h) hv.1
    (hn.1.trans (by decide : 44 ≤ 44)) hn.2
    (fun {u} hsub hl {p} => Edge71.narrow hg (by omega) (hsub.trans hs) hl)
  have h2 := ((Canvas71.jet131327 hg.toPacket hd hm).remove (by decide) hh hw).trimmed_tight (l:=129) (b:=190) (k:=245) (e:=72)
    hg (by omega) (by decide) (by decide) hs hu hp hpc hpv
    (by decide) (by decide) (by decide) (by decide)
  omega
theorem branchJ (hg : Pond71 r g t a) (hd : a ≤ 131327)
    (hm : ∀ z ∈ t, 178469 ≤ (marks r (g z)).card)
    (hh : Slab71.Block 0 (pts g t) h) (hw : 5 ≤ weightedTotalDegree Fin.val h)
    (hq : 6 ≤ h.totalDegree) : (missed g t h).card ≤ 27679208475468750 := by
  have hr := fits hg hd hm
  have hs : missed g t h ⊆ t := filter_subset _ _
  have hc := cut hh hw hq
  obtain ⟨p,hp,hpc,hpv⟩ := Rest71.Moss.deepCut hc hr (by decide) Rest71.Moss.deepJ (by decide)
  obtain ⟨v,hv,hu⟩ := Slab71.high_maximal (by decide : 196 ≤ 1800) hp
    ⟨hpc.1.mono (by decide),hpc.2.mono (by decide)⟩
    (fun x hx => thick_anti _ (by decide : 196+1 ≤ 296+1) (hpv x hx))
  have hn := Rest71.Moss.limitJ hr hc hv
  have h1 := LakeCount71.first (N:=200000000000000) g (missed g t h) hv.1
    (hn.1.trans (by decide : 44 ≤ 44)) hn.2
    (fun {u} hsub hl {p} => Edge71.narrow hg (by omega) (hsub.trans hs) hl)
  have h2 := ((Canvas71.jet131327 hg.toPacket hd hm).remove (by decide) hh hw).trimmed_tight (l:=196) (b:=125) (k:=296) (e:=51)
    hg (by omega) (by decide) (by decide) hs hu hp hpc hpv
    (by decide) (by decide) (by decide) (by decide)
  omega
theorem branchM (hg : Pond71 r g t a) (hd : a ≤ 131327)
    (hm : ∀ z ∈ t, 178469 ≤ (marks r (g z)).card)
    (hh : Slab71.Block 0 (pts g t) h) (hw : 5 ≤ weightedTotalDegree Fin.val h)
    (hq : 5 ≤ h.totalDegree) : (missed g t h).card ≤ 34843199767426250 := by
  have hr := fits hg hd hm
  have hs : missed g t h ⊆ t := filter_subset _ _
  have hc := cut hh hw hq
  obtain ⟨p,hp,hpc,hpv⟩ := Rest71.Moss.deepCut hc hr (by decide) Rest71.Moss.deepM (by decide)
  obtain ⟨v,hv,hu⟩ := Slab71.high_maximal (by decide : 174 ≤ 1800) hp
    ⟨hpc.1.mono (by decide),hpc.2.mono (by decide)⟩
    (fun x hx => thick_anti _ (by decide : 174+1 ≤ 279+1) (hpv x hx))
  have hn := Rest71.Moss.limitM hr hc hv
  have h1 := LakeCount71.first (N:=200000000000000) g (missed g t h) hv.1
    (hn.1.trans (by decide : 44 ≤ 44)) hn.2
    (fun {u} hsub hl {p} => Edge71.narrow hg (by omega) (hsub.trans hs) hl)
  have h2 := ((Canvas71.jet131327 hg.toPacket hd hm).remove (by decide) hh hw).trimmed_tight (l:=174) (b:=141) (k:=279) (e:=57)
    hg (by omega) (by decide) (by decide) hs hu hp hpc hpv
    (by decide) (by decide) (by decide) (by decide)
  omega
theorem branchU (hg : Pond71 r g t a) (hd : a ≤ 131327)
    (hm : ∀ z ∈ t, 178469 ≤ (marks r (g z)).card)
    (hh : Slab71.Block 0 (pts g t) h) (hw : 5 ≤ weightedTotalDegree Fin.val h)
    (hq : 7 ≤ h.totalDegree) : (missed g t h).card ≤ 20872985701701666 := by
  have hr := fits hg hd hm
  have hs : missed g t h ⊆ t := filter_subset _ _
  have hc := cut hh hw hq
  obtain ⟨p,hp,hpc,hpv⟩ := Rest71.Moss.deepCut hc hr (by decide) Rest71.Moss.deepU (by decide)
  obtain ⟨v,hv,hu⟩ := Slab71.high_maximal (by decide : 226 ≤ 1800) hp
    ⟨hpc.1.mono (by decide),hpc.2.mono (by decide)⟩
    (fun x hx => thick_anti _ (by decide : 226+1 ≤ 319+1) (hpv x hx))
  have hn := Rest71.Moss.limitU hr hc hv
  have h1 := LakeCount71.first (N:=200000000000000) g (missed g t h) hv.1
    (hn.1.trans (by decide : 44 ≤ 44)) hn.2
    (fun {u} hsub hl {p} => Edge71.narrow hg (by omega) (hsub.trans hs) hl)
  have h2 := ((Canvas71.jet131327 hg.toPacket hd hm).remove (by decide) hh hw).trimmed_tight (l:=226) (b:=109) (k:=319) (e:=44)
    hg (by omega) (by decide) (by decide) hs hu hp hpc hpv
    (by decide) (by decide) (by decide) (by decide)
  omega
theorem branchV (hg : Pond71 r g t a) (hd : a ≤ 131327)
    (hm : ∀ z ∈ t, 178469 ≤ (marks r (g z)).card)
    (hh : Slab71.Block 0 (pts g t) h) (hw : 5 ≤ weightedTotalDegree Fin.val h)
    (hq : 9 ≤ h.totalDegree) : (missed g t h).card ≤ 6553624045935833 := by
  have hr := fits hg hd hm
  have hs : missed g t h ⊆ t := filter_subset _ _
  have hc := cut hh hw hq
  obtain ⟨p,hp,hpc,hpv⟩ := Rest71.Moss.deepCut hc hr (by decide) Rest71.Moss.deepV (by decide)
  obtain ⟨v,hv,hu⟩ := Slab71.high_maximal (by decide : 371 ≤ 1800) hp
    ⟨hpc.1.mono (by decide),hpc.2.mono (by decide)⟩
    (fun x hx => thick_anti _ (by decide : 371+1 ≤ 432+1) (hpv x hx))
  have hn := Rest71.Moss.limitV hr hc hv
  have h1 := LakeCount71.first (N:=200000000000000) g (missed g t h) hv.1
    (hn.1.trans (by decide : 44 ≤ 44)) hn.2
    (fun {u} hsub hl {p} => Edge71.narrow hg (by omega) (hsub.trans hs) hl)
  have h2 := ((Canvas71.jet131327 hg.toPacket hd hm).remove (by decide) hh hw).trimmed_tight (l:=371) (b:=67) (k:=432) (e:=22)
    hg (by omega) (by decide) (by decide) hs hu hp hpc hpv
    (by decide) (by decide) (by decide) (by decide)
  omega
end Koala73.Slices.Orbit.Moss71
end
end

/- MossPrice71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 72000000
set_option maxRecDepth 46000
noncomputable section
namespace Koala73.Rest71.Moss
open Slab71 MvPolynomial Filtration.Third71 Filtration
variable {S : Points} {r : Koala73.Protocol.I → Koala73.Protocol.K} {v : Forms}
theorem seventeen : rows 0 0 0 0 3 17 449 = 845784757558502 := by decide +kernel
theorem third (hr : Fits r S) (hv : Block 0 S v) (hw : 3 ≤ weightedTotalDegree Fin.val v) :
    v.totalDegree ≤ 16 := by
  have hu : Cut S S 0 0 0 1 := by
    refine ⟨⟨one_ne_zero,?_⟩,Nat.zero_le _,Nat.zero_le _,Set.Subset.rfl,fun x _ => ?_⟩
    · intro j _ f _ _
      rw [one_pow]
      exact one_dvd _
    simp
  exact Nat.le_of_lt_succ (Nat.lt_of_not_ge (banCut hr hu hv (by decide) (by decide)
    seventeen (by decide) hw))
theorem fourteen : rows 0 0 0 0 4 14 546 = 854223599907822 := by decide +kernel
theorem fourth (hr : Fits r S) (hv : Block 0 S v) (hw : 4 ≤ weightedTotalDegree Fin.val v) :
    v.totalDegree ≤ 13 := by
  have hu : Cut S S 0 0 0 1 := by
    refine ⟨⟨one_ne_zero,?_⟩,Nat.zero_le _,Nat.zero_le _,Set.Subset.rfl,fun x _ => ?_⟩
    · intro j _ f _ _
      rw [one_pow]
      exact one_dvd _
    simp
  exact Nat.le_of_lt_succ (Nat.lt_of_not_ge (banCut hr hu hv (by decide) (by decide)
    fourteen (by decide) hw))
end Koala73.Rest71.Moss
end
end

/- MossCases71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 7200000
set_option maxRecDepth 39000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Moss71
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol Filtration
open LakeCount71
open Filtration.Third71
open Power71 (missed Maximal)
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t u : Finset K} {a k w q N : ℕ}
variable {f h : Forms}
open Rest71.Moss
def Ranges (w q : ℕ) : Prop :=
  q+5*w ≤ 52 ∨
  (0 ≤ w ∧ 37 ≤ q ∧ q+5*w ≤ 103) ∨
  (10 ≤ w ∧ 5 ≤ q ∧ q+5*w ≤ 116) ∨
  (5 ≤ w ∧ 60 ≤ q ∧ q+5*w ≤ 136) ∨
  (17 ≤ w ∧ 16 ≤ q ∧ q+5*w ≤ 145) ∨
  (2 ≤ w ∧ 1 ≤ q ∧ q+5*w ≤ 76) ∨
  (13 ≤ w ∧ 45 ≤ q ∧ q+5*w ≤ 150) ∨
  (21 ≤ w ∧ 8 ≤ q ∧ q+5*w ≤ 153) ∨
  (1 ≤ w ∧ 55 ≤ q ∧ q+5*w ≤ 119) ∨
  (16 ≤ w ∧ 38 ≤ q ∧ q+5*w ≤ 155) ∨
  (7 ≤ w ∧ 28 ≤ q ∧ q+5*w ≤ 119) ∨
  (3 ≤ w ∧ 77 ≤ q ∧ q+5*w ≤ 141) ∨
  (0 ≤ w ∧ 42 ≤ q ∧ q+5*w ≤ 104)
theorem ranges (hr : Rest71.Moss.Fits r (pts g t)) (hv : Slab71.Block 110 (pts g t) h) :
    Ranges (weightedTotalDegree Fin.val h) h.totalDegree := by
  have hn := limitE hr hv
  have ht : weightedTotalDegree Fin.val h ≤ 3*h.totalDegree :=
    Loom.cap_equiv.mpr (((WeightCap.of_total (p:=h) le_rfl).scale 3).decrease _
      (fun i => by rw [mul_one]; exact Nat.le_of_lt_succ i.isLt))
  have h0 : weightedTotalDegree Fin.val h < 0 ∨ h.totalDegree < 105 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hv (by decide) (by decide) priceE0 (by decide) (Nat.le_of_not_lt h₁))
  have h8 : weightedTotalDegree Fin.val h < 8 ∨ h.totalDegree < 91 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hv (by decide) (by decide) priceE8 (by decide) (Nat.le_of_not_lt h₁))
  have h11 : weightedTotalDegree Fin.val h < 11 ∨ h.totalDegree < 84 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hv (by decide) (by decide) priceE11 (by decide) (Nat.le_of_not_lt h₁))
  have h12 : weightedTotalDegree Fin.val h < 12 ∨ h.totalDegree < 82 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hv (by decide) (by decide) priceE12 (by decide) (Nat.le_of_not_lt h₁))
  have h14 : weightedTotalDegree Fin.val h < 14 ∨ h.totalDegree < 77 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hv (by decide) (by decide) priceE14 (by decide) (Nat.le_of_not_lt h₁))
  have h15 : weightedTotalDegree Fin.val h < 15 ∨ h.totalDegree < 74 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hv (by decide) (by decide) priceE15 (by decide) (Nat.le_of_not_lt h₁))
  have h24 : weightedTotalDegree Fin.val h < 24 ∨ h.totalDegree < 30 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hv (by decide) (by decide) priceE24 (by decide) (Nat.le_of_not_lt h₁))
  have h25 : weightedTotalDegree Fin.val h < 25 ∨ h.totalDegree < 22 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hv (by decide) (by decide) priceE25 (by decide) (Nat.le_of_not_lt h₁))
  have h27 : weightedTotalDegree Fin.val h < 27 ∨ h.totalDegree < 9 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hv (by decide) (by decide) priceE27 (by decide) (Nat.le_of_not_lt h₁))
  unfold Ranges
  omega
theorem narrowed (hg : Pond71 r g t a) (hd : a ≤ 131327)
    (hm : ∀ z ∈ t, 178469 ≤ (marks r (g z)).card)
    (ho : Maximal g t 110 h)
    {H B e : ℕ} (hp : f ≠ 0) (hpc : cap H B f) (hcost : B+5*H < e*(k+1))
    (he : 116 ≤ e) (he' : e ≤ 222)
    (hpv : ∀ x ∈ pts g (missed g t h), f ∈ thick x (k+1)) :
    (missed g t h).card * 1056 ≤ 235900*298*(235900*298)*222*e := by
  obtain ⟨v,hv,hvc,hvv⟩ := Canvas71.jet131327 hg.toPacket (by omega) hm
  have ht : missed g t h ⊆ t := filter_subset _ _
  exact Canvas71.count_wide (k:=k) (n:=311) (l:=110) (b:=222) (e:=e) hg (by omega) ht ht hp hpc
    (fun z hz => hpv _ ⟨z,hz,rfl⟩) hv hvc
    (fun z hz => by rw [← aeval_eq_eval]; exact hvv _ ⟨z,ht hz,rfl⟩)
    (by decide) (by decide) (by omega) hcost (by omega) he' (by decide) ho
    (fun z hz => (mem_filter.mp hz).2)
theorem branchE (hg : Pond71 r g t a) (hd : a ≤ 131327)
    (hm : ∀ z ∈ t, 178469 ≤ (marks r (g z)).card) (ho : Maximal g t 68 h) :
    (missed g t h).card ≤ 181490000000000000 := by
  have hr := fits hg hd hm
  have hs : t ⊆ t := Subset.refl _
  obtain ⟨v,hv,hu⟩ := Moss71.block hr hs 110 (by decide)
  have hn := ranges hr hv
  unfold Ranges at hn
  rcases hn with hlow | ⟨hw,hq,hsize⟩ | ⟨hw,hq,hsize⟩ | ⟨hw,hq,hsize⟩ | ⟨hw,hq,hsize⟩ | ⟨hw,hq,hsize⟩ | ⟨hw,hq,hsize⟩ | ⟨hw,hq,hsize⟩ | ⟨hw,hq,hsize⟩ | ⟨hw,hq,hsize⟩ | ⟨hw,hq,hsize⟩ | ⟨hw,hq,hsize⟩ | ⟨hw,hq,hsize⟩
  · obtain ⟨p,hp,hpc,hpv⟩ := Pivot71.Tail.Tuned.tight_high (k:=139) pins_away hr IRSProfile.card_index
      (by decide) (by unfold Pivot71.Tail.Tuned.Room; decide)
    have h1 := LakeCount71.flat (l:=68) (b:=357) (n:=52) hg (by omega) (by decide) (by decide)
      (by decide) (by decide) (by decide) ho hv.1 hlow
    have h2 := (Canvas71.jet131327 hg.toPacket hd hm).final_wide (l:=110) (b:=222) (k:=139) (e:=173)
      hg (by omega) (by decide) (by decide) hs hu hp hpc hpv
      (by decide) (by decide) (by decide) (by decide) (by decide)
    omega
  · have hc := cut hv hw hq
    obtain ⟨p,hp,hpc,hpv⟩ := Rest71.Moss.deepCut hc hr (by decide) Rest71.Moss.deepE0 (by decide)
    have h1 := LakeCount71.flat (l:=68) (b:=357) (n:=103) hg (by omega) (by decide) (by decide)
      (by decide) (by decide) (by decide) ho hv.1 hsize
    have h2 := narrowed (k:=143) (e:=159) hg hd hm hu hp hpc (by decide) (by decide) (by decide) hpv
    omega
  · have hc := cut hv hw hq
    obtain ⟨p,hp,hpc,hpv⟩ := Rest71.Moss.deepCut hc hr (by decide) Rest71.Moss.deepE1 (by decide)
    have h1 := LakeCount71.flat (l:=68) (b:=357) (n:=116) hg (by omega) (by decide) (by decide)
      (by decide) (by decide) (by decide) ho hv.1 hsize
    have h2 := narrowed (k:=145) (e:=152) hg hd hm hu hp hpc (by decide) (by decide) (by decide) hpv
    omega
  · have hc := cut hv hw hq
    obtain ⟨p,hp,hpc,hpv⟩ := Rest71.Moss.deepCut hc hr (by decide) Rest71.Moss.deepE2 (by decide)
    have h1 := LakeCount71.flat (l:=68) (b:=357) (n:=136) hg (by omega) (by decide) (by decide)
      (by decide) (by decide) (by decide) ho hv.1 hsize
    have h2 := narrowed (k:=150) (e:=137) hg hd hm hu hp hpc (by decide) (by decide) (by decide) hpv
    omega
  · have hc := cut hv hw hq
    obtain ⟨p,hp,hpc,hpv⟩ := Rest71.Moss.deepCut hc hr (by decide) Rest71.Moss.deepE3 (by decide)
    have h1 := LakeCount71.flat (l:=68) (b:=357) (n:=145) hg (by omega) (by decide) (by decide)
      (by decide) (by decide) (by decide) ho hv.1 hsize
    have h2 := narrowed (k:=153) (e:=128) hg hd hm hu hp hpc (by decide) (by decide) (by decide) hpv
    omega
  · have hc := cut hv hw hq
    obtain ⟨p,hp,hpc,hpv⟩ := Rest71.Moss.deepCut hc hr (by decide) Rest71.Moss.deepE4 (by decide)
    have h1 := LakeCount71.flat (l:=68) (b:=357) (n:=76) hg (by omega) (by decide) (by decide)
      (by decide) (by decide) (by decide) ho hv.1 hsize
    have h2 := narrowed (k:=140) (e:=169) hg hd hm hu hp hpc (by decide) (by decide) (by decide) hpv
    omega
  · have hc := cut hv hw hq
    obtain ⟨p,hp,hpc,hpv⟩ := Rest71.Moss.deepCut hc hr (by decide) Rest71.Moss.deepE5 (by decide)
    have h1 := LakeCount71.flat (l:=68) (b:=357) (n:=150) hg (by omega) (by decide) (by decide)
      (by decide) (by decide) (by decide) ho hv.1 hsize
    have h2 := narrowed (k:=155) (e:=123) hg hd hm hu hp hpc (by decide) (by decide) (by decide) hpv
    omega
  · have hc := cut hv hw hq
    obtain ⟨p,hp,hpc,hpv⟩ := Rest71.Moss.deepCut hc hr (by decide) Rest71.Moss.deepE6 (by decide)
    have h1 := LakeCount71.flat (l:=68) (b:=357) (n:=153) hg (by omega) (by decide) (by decide)
      (by decide) (by decide) (by decide) ho hv.1 hsize
    have h2 := narrowed (k:=157) (e:=119) hg hd hm hu hp hpc (by decide) (by decide) (by decide) hpv
    omega
  · have hc := cut hv hw hq
    obtain ⟨p,hp,hpc,hpv⟩ := Rest71.Moss.deepCut hc hr (by decide) Rest71.Moss.deepE7 (by decide)
    have h1 := LakeCount71.flat (l:=68) (b:=357) (n:=119) hg (by omega) (by decide) (by decide)
      (by decide) (by decide) (by decide) ho hv.1 hsize
    have h2 := narrowed (k:=146) (e:=150) hg hd hm hu hp hpc (by decide) (by decide) (by decide) hpv
    omega
  · have hc := cut hv hw hq
    obtain ⟨p,hp,hpc,hpv⟩ := Rest71.Moss.deepCut hc hr (by decide) Rest71.Moss.deepE8 (by decide)
    have h1 := LakeCount71.flat (l:=68) (b:=357) (n:=155) hg (by omega) (by decide) (by decide)
      (by decide) (by decide) (by decide) ho hv.1 hsize
    have h2 := narrowed (k:=157) (e:=117) hg hd hm hu hp hpc (by decide) (by decide) (by decide) hpv
    omega
  · have hc := cut hv hw hq
    obtain ⟨p,hp,hpc,hpv⟩ := Rest71.Moss.deepCut hc hr (by decide) Rest71.Moss.deepE9 (by decide)
    have h1 := LakeCount71.flat (l:=68) (b:=357) (n:=119) hg (by omega) (by decide) (by decide)
      (by decide) (by decide) (by decide) ho hv.1 hsize
    have h2 := narrowed (k:=146) (e:=149) hg hd hm hu hp hpc (by decide) (by decide) (by decide) hpv
    omega
  · have hc := cut hv hw hq
    obtain ⟨p,hp,hpc,hpv⟩ := Rest71.Moss.deepCut hc hr (by decide) Rest71.Moss.deepE10 (by decide)
    have h1 := LakeCount71.flat (l:=68) (b:=357) (n:=141) hg (by omega) (by decide) (by decide)
      (by decide) (by decide) (by decide) ho hv.1 hsize
    have h2 := narrowed (k:=152) (e:=132) hg hd hm hu hp hpc (by decide) (by decide) (by decide) hpv
    omega
  · have hc := cut hv hw hq
    obtain ⟨p,hp,hpc,hpv⟩ := Rest71.Moss.deepCut hc hr (by decide) Rest71.Moss.deepE11 (by decide)
    have h1 := LakeCount71.flat (l:=68) (b:=357) (n:=104) hg (by omega) (by decide) (by decide)
      (by decide) (by decide) (by decide) ho hv.1 hsize
    have h2 := narrowed (k:=143) (e:=158) hg hd hm hu hp hpc (by decide) (by decide) (by decide) hpv
    omega
end Koala73.Slices.Orbit.Moss71
end
end

/- MossFloor71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 39000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Moss71
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol Filtration
open LakeCount71
open Filtration.Third71
open Power71 (missed Maximal)
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t u : Finset K} {a k w q N : ℕ}
variable {f h : Forms}
theorem weight (h : Forms) : weightedTotalDegree Fin.val h ≤ 3*h.totalDegree :=
  Loom.cap_equiv.mpr (((WeightCap.of_total (p:=h) le_rfl).scale 3).decrease _
    (fun i => by rw [mul_one]; exact Nat.le_of_lt_succ i.isLt))
theorem floor (hg₀ : Packet r g t a) (hl : 181697058004638731 ≤ t.card)
    (hm : ∀ z ∈ t, 178469 ≤ (marks r (g z)).card) : 131328 ≤ a := by
  have hg : Pond71 r g t a := ⟨hg₀,hm⟩
  by_contra! he
  have hd : a ≤ 131327 := by omega
  have hr : Rest71.Moss.Fits r (pts g t) := fits hg hd hm
  obtain ⟨h,hh,ho⟩ := Moss71.block hr (Subset.refl _) 0 (by decide)
  obtain ⟨ht,h5,hw5,h3,h4⟩ := Rest71.Moss.limitG hr hh
  have hu := weight h
  have hd' : a ≤ 131500 := by omega
  by_cases hx5 : 5 ≤ weightedTotalDegree Fin.val h
  · by_cases h9 : 9 ≤ h.totalDegree
    · have h1 := LakeCount71.first (N:=174811999999999999) g t hh.1 (h5 hx5) hw5
        (fun {u} hs hl {p} => Beck71.ninth hg hd' hs hl)
      have h2 := branchV hg hd hm hh hx5 h9
      omega
    by_cases h8 : 8 ≤ h.totalDegree
    · have h1 := LakeCount71.first (N:=155648999999999999) g t hh.1 (by omega : h.totalDegree ≤ 8) hw5
        (fun {u} hs hl {p} => CoveArc71.eighth hg hd' hs hl)
      have h2 := branchU hg hd hm hh hx5 (by omega)
      omega
    by_cases h6 : 6 ≤ h.totalDegree
    · have h1 := LakeCount71.first (N:=130071999999999999) g t hh.1 (by omega : h.totalDegree ≤ 7) hw5
        (fun {u} hs hl {p} => Shoal71.seventh_strong hg hd' hs hl)
      have h2 := branchJ hg hd hm hh hx5 h6
      omega
    by_cases hq : 5 ≤ h.totalDegree
    · have h1 := LakeCount71.first (N:=129559999999999999) g t hh.1 (by omega : h.totalDegree ≤ 5) hw5
        (fun {u} hs hl {p} => Slate71.quintic hg (by omega) hs hl)
      have h2 := branchM hg hd hm hh hx5 hq
      omega
    have h1 := LakeCount71.first (N:=103689999999999999) g t hh.1 (by omega : h.totalDegree ≤ 4) hw5
      (fun {u} hs hl {p} => Tilt71.quartic hg hd' hs hl)
    have h2 := branchH hg hd hm hh hx5 (by omega)
    omega
  have hw : weightedTotalDegree Fin.val h ≤ 4 := by omega
  by_cases hx : 4 ≤ weightedTotalDegree Fin.val h
  · by_cases hy : h.totalDegree ≤ 6
    · have h1 := LakeCount71.first (N:=59272000000000000) g t hh.1 hy hw
        (fun {u} hs hl {p} => LakeCove71.firthB_limit hg hd' hs hl)
      have h2 := branchB hg hd hm ho hh hx (by omega)
      omega
    by_cases h9 : h.totalDegree ≤ 9
    · have h1 := LakeCount71.first (N:=88772000000000000) g t hh.1 h9 hw
        (fun {u} hs hl {p} => LakeCove71.crownB_limit hg hd' hs hl)
      have h2 := branchC hg hd hm ho hh hx (by omega)
      omega
    by_cases h12 : h.totalDegree ≤ 12
    · have h1 := LakeCount71.first (N:=118272000000000000) g t hh.1 h12 hw
        (fun {u} hs hl {p} => LakeCove71.firthM_limit hg hd' hs hl)
      have h2 := branchO hg hd hm ho hh hx (by omega)
      omega
    have h1 := LakeCount71.first (N:=128172000000000000) g t hh.1 (Rest71.Moss.fourth hr hh hx) hw
      (fun {u} hs hl {p} => LakeCove71.reachS_limit hg hd' hs hl)
    have h2 := branchS hg hd hm ho hh hx (by omega)
    omega
  by_cases hy : 3 ≤ weightedTotalDegree Fin.val h
  · have hw3 : weightedTotalDegree Fin.val h ≤ 3 := by omega
    by_cases hq : h.totalDegree ≤ 3
    · have h1 := LakeCount71.first (N:=7572000000000000) g t hh.1 hq hw3
        (fun {u} hs hl {p} => LakeCove71.reachA_limit hg hd' hs hl)
      have h2 := branchA hg hd hm ho hh hy (by omega)
      omega
    by_cases h11 : h.totalDegree ≤ 8
    · have h1 := LakeCount71.first (N:=19872000000000000) g t hh.1 h11 hw3
        (fun {u} hs hl {p} => LakeCove71.firthL_limit hg hd' hs hl)
      have h2 := branchL hg hd hm ho hh hy (by omega)
      omega
    have h1 := LakeCount71.first (N:=41072000000000000) g t hh.1 (Rest71.Moss.third hr hh hy) hw3
      (fun {u} hs hl {p} => LakeCove71.duneN_limit hg hd' hs hl)
    have h2 := branchN hg hd hm ho hh hy (by omega)
    omega
  obtain ⟨y,hy⟩ := Canvas71.bounded131327 hg.toPacket hd hm
  obtain ⟨v₀,hv₀,hvo₀⟩ := Moss71.block hr (Subset.refl _) 20 (by decide)
  obtain ⟨v,hv,hvo,hvd⟩ := hy.block (by decide) (by decide) hv₀ hvo₀
  have hn := Rest71.Moss.limitF hr hv
  by_cases hz : 3 ≤ weightedTotalDegree Fin.val v
  · have h1 := LakeCount71.first (N:=1000000000000000) g t hh.1 (by omega : h.totalDegree ≤ 40)
      (by omega : weightedTotalDegree Fin.val h ≤ 2) (fun {u} hs hl {p} => small hg hd' hs hl)
    have h2 := LakeCount71.flat (l:=0) (b:=24583) (n:=40) hg hd' (by decide) (by decide)
      (by decide) (by decide) (by decide) ho hv.1 hn
    have := weight v
    have h3' := branchD hg hd hm hvo hv hz hy hvd (by omega)
    omega
  obtain ⟨x₀,hx₀,hxo₀⟩ := Moss71.block hr (Subset.refl _) 68 (by decide)
  obtain ⟨x,hx,hxo,hxd⟩ := hy.block (by decide) (by decide) hx₀ hxo₀
  have hi := Rest71.Moss.limitI hr hx
  by_cases h3' : 3 ≤ weightedTotalDegree Fin.val x
  · have h1 := LakeCount71.first (N:=1000000000000000) g t hv.1 (by omega : v.totalDegree ≤ 40)
      (by omega : weightedTotalDegree Fin.val v ≤ 2) (fun {u} hs hl {p} => small hg hd' hs hl)
    have h2 := LakeCount71.flat (l:=20) (b:=1171) (n:=66) hg hd' (by decide) (by decide)
      (by decide) (by decide) (by decide) hvo hx.1 hi
    have := weight x
    have h3'' := branchK hg hd hm hxo hx h3' hy hxd (by omega)
    omega
  have hdeg : x.totalDegree ≤ 44 := by
    have h₀ : x.totalDegree < 45 := Nat.lt_of_not_ge
      (Rest71.Moss.ban hr (by decide : 68 ≤ 155) hx (by decide) (by decide) Rest71.Moss.priceI0
        (by decide) (Nat.zero_le (weightedTotalDegree Fin.val x)))
    omega
  have h1 := LakeCount71.first (N:=200000000000000) g t hx.1 hdeg
    (by omega : weightedTotalDegree Fin.val x ≤ 2) (fun {u} hs hl {p} => Edge71.narrow hg hd' hs hl)
  have h2 := branchE hg hd hm hxo
  omega
end Koala73.Slices.Orbit.Moss71
end
end
