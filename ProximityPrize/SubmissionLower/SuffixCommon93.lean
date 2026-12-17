/- Adapted for Koala6993 (A = 179506, window 2412..2669) from the 69.92
   middle-window suffix proof (Codex GPT-6 math/integration lanes) and
   gunjoh001's Apache-2.0 sources (8991a39f, d4cc60c3, e02d44a6, c11d6c77). -/
import ProximityPrize.SubmissionLower.SuffixHelper93

/- The 28 asymmetric helper-common-factor checks from math_7_common.
   Uses the helper banks and common-power proof adapted from gunjoh001's
   Apache-2.0 submission 8991a39f-a753-47cb-aeb3-6ecbe7f1583e. -/
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

namespace Koala6978.Band78A1.SuffixCommon93
noncomputable section

open Finset Polynomial
open K1 (I K p)
open K1_14 (Jet)
open K1_14_1 (CRTLift PoleData)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open Lower6960.HelperSource (cutoffCount)
open Research6966
open Research6969.PhysicalWindow (Cover covered)
open GateMath93 (Check93 cover93 request93)
open scoped Classical

private structure Probe where
  cap : ℕ
  small : ℕ
  large : ℕ
  ends : List ℕ

private def probe : Fin 4 → Fin 7 → Probe := ![
  ![⟨74,1920,22684,[2419, 2457, 2637, 2669]⟩,⟨72,1997,22411,[2421, 2469, 2669]⟩,⟨70,2116,22245,[2425, 2491, 2669]⟩,⟨67,2086,22518,[2417, 2446, 2583, 2669]⟩,⟨64,2329,22032,[2431, 2526, 2669]⟩,⟨60,2826,21535,[2434, 2544, 2669]⟩,⟨16,17226,17226,[2417, 2446, 2583, 2669]⟩],
  ![⟨76,2182,25083,[2433, 2535, 2669]⟩,⟨72,2114,25422,[2417, 2445, 2575, 2669]⟩,⟨70,2272,25047,[2419, 2456, 2627, 2669]⟩,⟨68,2414,24851,[2429, 2513, 2669]⟩,⟨64,2605,24660,[2419, 2456, 2627, 2669]⟩,⟨60,3045,24220,[2426, 2496, 2669]⟩,⟨17,19279,19279,[2418, 2450, 2598, 2669]⟩],
  ![⟨74,2790,31019,[2417, 2443, 2557, 2669]⟩,⟨72,2917,30758,[2417, 2444, 2562, 2669]⟩,⟨70,2955,30720,[2429, 2508, 2669]⟩,⟨66,2998,30743,[2417, 2443, 2557, 2669]⟩,⟨64,3277,30398,[2433, 2530, 2669]⟩,⟨59,4019,31508,[2415, 2433, 2512, 2669]⟩,⟨16,23812,23812,[2418, 2448, 2580, 2669]⟩],
  ![⟨74,4689,55410,[2442, 2568, 2669]⟩,⟨71,4807,55292,[2423, 2471, 2664, 2669]⟩,⟨68,4842,55257,[2426, 2487, 2669]⟩,⟨66,5117,54982,[2439, 2552, 2669]⟩,⟨62,5385,54714,[2430, 2507, 2669]⟩,⟨58,6338,53761,[2438, 2547, 2669]⟩,⟨16,42497,42497,[2420, 2456, 2601, 2669]⟩]]

def cap (k : Fin 4) (a : Fin 7) : ℕ := (probe k a).cap

private abbrev bank := SuffixHelper93.bank
private abbrev reserve := SuffixHelper93.reserve
private abbrev request (k : Fin 4) (a : Fin 7) :=
  request93 (bank k) (reserve k) (a.val+1) 1 (cap k a+1)

private theorem certificate (k : Fin 4) (a : Fin 7) :
    Cover (Check93 (request k a) (probe k a).small (probe k a).large) 2669 2412 (probe k a).ends := by
  fin_cases k <;> fin_cases a <;> apply cover93 <;> decide +kernel

private theorem axes (k : Fin 4) (a : Fin 7) :
    (probe k a).small ≤ (probe k a).large ∧
      (probe k a).large ≤ (bank k).shape.U ∧
      (probe k a).large ≤ Oct86.side (bank k).shape.U := by
  fin_cases k <;> fin_cases a <;> decide +kernel

theorem common_bound {ht : ℕ} {D : PoleData ht} (Crt : CRTLift D) (word : I → K1_14.L)
    (k : Fin 4) (a : Fin 7) (lo : 2412 ≤ ht) (hi : ht ≤ 2669)
    {G : Jet} (irr : Irreducible G) (uses : K1_14_2.UsesSeed G) (slope : 0 < G.natDegree)
    (div : ∀ P ∈ SuffixHelper93.rowsAt Crt word k, G ∣ P)
    (jet : jetDegree G = a.val+1) : seedDegree G ≤ cap k a := by
  have sl : G.natDegree = 1 := (SuffixHelper93.common_caps k Crt word lo hi irr uses slope div).1
  have small : (bank k).shape.U < p := by fin_cases k <;> decide
  have narrow : (bank k).shape.J < 131071 - 2669 := by fin_cases k <;> decide
  have fit := SuffixHelper93.legal_width k lo hi
  have nz : 0 < cutoffCount (bank k).shape 179506 ht (reserve k) :=
    (Nat.zero_le _).trans_lt fit
  obtain ⟨l,h,lh,hh,rh,cell⟩ := covered (certificate k a) lo hi
  have axis := axes k a
  have margin := GateMath93.positive (request k a) (probe k a).small (probe k a).large
    (by omega) lh hh (narrow.trans_le (Nat.sub_le_sub_left rh _)) (show 0 < 1 by decide) cell
  let model : HelperPhysicalModel.Model Crt G :=
    Classical.choice (HelperPhysicalModel.exists_model Crt irr slope)
  have w := HelperWeightCap.weight_lower model irr.ne_zero (131071-ht) (by omega)
  have prod := Nat.mul_le_mul_right (jetDegree G) (by omega : 128402 ≤ 131071-ht)
  rw [sl] at w
  have weight : 128401 * (a.val+1) ≤
      RawPhysicalDegree.weight (131071-ht) (131071-ht-1) model.raw := by
    rw [← jet]
    omega
  by_contra! big
  have good := SuffixHelper93.bank_ok k
  apply GateMath93.contradiction (request k a) _ _ axis.1 axis.2.1 (by omega) (by omega) Crt word
    model irr.ne_zero big jet.ge slope weight good.moment.2 nz fit.le good.nodes.le good.moment.1 margin
  intro ax W hW
  exact RectangularHelperShift.common_power (by omega) hW Crt word (bank k).shape
    (Oct86.byAxis ax (probe k a).small (probe k a).large) irr slope uses small
    (fun P mem => div P (Oct86.sub_axis Crt word ax axis.1 axis.2.2 mem))

#print axioms common_bound
end
end Koala6978.Band78A1.SuffixCommon93
