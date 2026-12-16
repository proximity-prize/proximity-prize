import ProximityPrize.SubmissionLower.MiddleOverhead6990

/- The 35 asymmetric helper-common-factor checks from math_7_common.
   Uses the helper banks and common-power proof adapted from gunjoh001's
   Apache-2.0 submission 8991a39f-a753-47cb-aeb3-6ecbe7f1583e. -/
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

namespace Koala6978.Band78A1.MiddleCommon6990
noncomputable section

open Finset Polynomial
open K1 (I K p)
open K1_14 (Jet)
open K1_14_1 (CRTLift PoleData)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open Lower6960.Far6978RescueGeometry (Model Family word)
open Lower6960.HelperSource (cutoffCount)
open Research6966
open Research6969.PhysicalWindow (Cover covered)
open Gate6990 (Check90 cover90 request90)
open WideRows6990 (Rows)
open scoped Classical

private structure Probe where
  cap : ℕ
  small : ℕ
  large : ℕ
  ends : List ℕ

private def probe : Fin 5 → Fin 7 → Probe := ![
  ![⟨72,1738,18996,[2390,2391,2392,2393,2396,2408,2450,2570,2619]⟩,⟨70,1763,18971,[2390,2391,2392,2393,2396,2408,2450,2570,2619]⟩,⟨68,1801,18933,[2390,2391,2392,2393,2396,2408,2450,2570,2619]⟩,⟨64,1880,18854,[2390,2391,2392,2393,2396,2408,2450,2570,2619]⟩,⟨61,1983,18751,[2390,2391,2392,2393,2396,2408,2450,2570,2619]⟩,⟨56,2406,18328,[2390,2391,2392,2393,2396,2408,2450,2570,2619]⟩,⟨14,14661,14661,[2390,2391,2392,2393,2396,2408,2450,2570,2619]⟩],
  ![⟨72,1849,21247,[2390,2391,2392,2393,2396,2408,2450,2570,2619]⟩,⟨70,1907,21189,[2390,2391,2392,2393,2396,2408,2450,2570,2619]⟩,⟨68,1994,21102,[2390,2391,2392,2393,2396,2408,2450,2570,2619]⟩,⟨64,2045,21051,[2390,2391,2392,2393,2396,2408,2450,2570,2619]⟩,⟨62,2207,20889,[2390,2391,2392,2393,2396,2408,2450,2570,2619]⟩,⟨56,2580,20516,[2390,2391,2392,2393,2396,2408,2450,2570,2619]⟩,⟨14,16331,16331,[2390,2391,2392,2393,2396,2408,2450,2570,2619]⟩],
  ![⟨72,2404,26256,[2390,2391,2392,2393,2396,2408,2450,2570,2619]⟩,⟨70,2483,26177,[2390,2391,2392,2393,2396,2408,2450,2570,2619]⟩,⟨66,2515,26145,[2390,2391,2392,2393,2396,2408,2450,2570,2619]⟩,⟨64,2639,26021,[2390,2391,2392,2393,2396,2408,2450,2570,2619]⟩,⟨60,2789,25871,[2390,2391,2392,2393,2396,2408,2450,2570,2619]⟩,⟨56,3421,25239,[2390,2391,2392,2393,2396,2408,2450,2570,2619]⟩,⟨13,20266,20266,[2390,2391,2392,2393,2396,2408,2450,2570,2619]⟩],
  ![⟨74,5015,59257,[2390,2391,2392,2393,2396,2408,2450,2570,2619]⟩,⟨71,5141,59131,[2390,2391,2392,2393,2396,2408,2450,2570,2619]⟩,⟨68,5179,59093,[2390,2391,2392,2393,2396,2408,2450,2570,2619]⟩,⟨66,5473,58799,[2390,2391,2392,2393,2396,2408,2450,2570,2619]⟩,⟨62,5759,58513,[2390,2391,2392,2393,2396,2408,2450,2570,2619]⟩,⟨58,6779,57493,[2390,2391,2392,2393,2396,2408,2450,2570,2619]⟩,⟨16,45447,45447,[2390,2391,2392,2393,2396,2408,2450,2570,2619]⟩],
  ![⟨70,13891,81298,[2390,2391,2392,2393,2396,2408,2450,2570,2619]⟩,⟨68,14594,77174,[2390,2391,2392,2393,2396,2408,2450,2570,2619]⟩,⟨66,15231,77174,[2390,2391,2392,2393,2396,2408,2450,2570,2619]⟩,⟨63,15434,81298,[2390,2391,2392,2393,2396,2408,2450,2570,2619]⟩,⟨60,17731,77174,[2390,2391,2392,2393,2396,2408,2450,2570,2619]⟩,⟨49,77174,77174,[2390,2391,2392,2393,2396,2408,2450,2570,2619]⟩,⟨10,81298,81298,[2390,2391,2392,2393,2396,2408,2450,2570,2619]⟩]
  ]

def cap (k : Fin 5) (a : Fin 7) : ℕ := (probe k a).cap

private abbrev bank := WideHelper6990.bank
private abbrev reserve := WideHelper6990.reserve
private abbrev request (k : Fin 5) (a : Fin 7) :=
  request90 (bank k) (reserve k) (a.val+1) 1 (cap k a+1)

private theorem certificate (k : Fin 5) (a : Fin 7) :
    Cover (Check90 (request k a) (probe k a).small (probe k a).large) 2619 2390 (probe k a).ends := by
  fin_cases k <;> fin_cases a <;> apply cover90 <;> decide +kernel

private theorem axes (k : Fin 5) (a : Fin 7) :
    (probe k a).small ≤ (probe k a).large ∧
      (probe k a).large ≤ (bank k).shape.U ∧
      (probe k a).large ≤ Oct86.side (bank k).shape.U := by
  fin_cases k <;> fin_cases a <;> decide +kernel

variable {u : P1.Words} {del : Finset I} {M : Model u del} {Γ : Finset K}
  {F : Family M Γ} {D : PoleData M.overhead.toNat} {Crt : CRTLift D}

theorem common_bound (R : Rows F Crt) (k : Fin 5) (a : Fin 7)
    (lo : 2390 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2619)
    (jet : jetDegree (R.exception k) = a.val+1) :
    seedDegree (R.exception k) ≤ cap k a := by
  let G := R.exception k
  change jetDegree G = a.val+1 at jet
  rcases (R.slot k).kind with unit | ⟨irr,slope,uses,div⟩
  · change G = 1 at unit
    have one : jetDegree G = 0 := by
      rw [unit]
      simpa only [Polynomial.C_1,Polynomial.natDegree_one] using
        K1_14_2_2_2_1.jetDegree_C (1 : K1_14.Equation)
    omega
  have sl : G.natDegree = 1 := (WideHelper6990.common_caps k Crt (word M) lo hi irr uses slope div).1
  have small : (bank k).shape.U < p := by fin_cases k <;> decide
  have narrow : (bank k).shape.J < 131071 - 2619 := by fin_cases k <;> decide
  have fit := WideHelper6990.legal_width k lo hi
  have nz : 0 < cutoffCount (bank k).shape 179526 M.overhead.toNat (reserve k) :=
    (Nat.zero_le _).trans_lt fit
  obtain ⟨l,h,lh,hh,rh,cell⟩ := covered (certificate k a) lo hi
  have axis := axes k a
  have margin := Gate6990.positive (request k a) (probe k a).small (probe k a).large
    (by omega) lh hh (narrow.trans_le (Nat.sub_le_sub_left rh _)) (show 0 < 1 by decide) cell
  let model : HelperPhysicalModel.Model Crt G :=
    Classical.choice (HelperPhysicalModel.exists_model Crt irr slope)
  have w := HelperWeightCap.weight_lower model irr.ne_zero (131071-M.overhead.toNat) (by omega)
  have prod := Nat.mul_le_mul_right (jetDegree G) (by omega : 128452 ≤ 131071-M.overhead.toNat)
  rw [sl] at w
  have weight : 128451 * (a.val+1) ≤
      RawPhysicalDegree.weight (131071-M.overhead.toNat) (131071-M.overhead.toNat-1) model.raw := by
    rw [← jet]
    omega
  by_contra! big
  have good := WideHelper6990.bank_ok k
  apply Gate6990.contradiction (request k a) _ _ axis.1 axis.2.1 (by omega) (by omega) Crt (word M)
    model irr.ne_zero big jet.ge slope weight good.moment.2 nz fit.le good.nodes.le good.moment.1 margin
  intro ax W hW
  exact RectangularHelperShift.common_power (by omega) hW Crt (word M) (bank k).shape
    (Oct86.byAxis ax (probe k a).small (probe k a).large) irr slope uses small
    (fun P mem => div P (Oct86.sub_axis Crt (word M) ax axis.1 axis.2.2 mem))

theorem nonaffine (R : Rows F Crt) (k : Fin 5) (lo : 2390 ≤ M.overhead.toNat)
    (hi : M.overhead.toNat ≤ 2619) (nonlin : 2 ≤ jetDegree (R.exception k)) :
    ∃ a : Fin 7, 0 < a.val ∧ jetDegree (R.exception k) = a.val+1 ∧
      seedDegree (R.exception k) ≤ cap k a := by
  rcases R.common_caps k lo hi with unit | ⟨_,_,_,_,small,_⟩
  · have eq : jetDegree (R.exception k) = 0 := by
      rw [unit]
      simpa only [Polynomial.C_1,Polynomial.natDegree_one] using
        K1_14_2_2_2_1.jetDegree_C (1 : K1_14.Equation)
    omega
  · let a : Fin 7 := ⟨jetDegree (R.exception k)-1,by omega⟩
    have eq : jetDegree (R.exception k) = a.val+1 := by dsimp [a]; omega
    exact ⟨a,by dsimp [a]; omega,eq,common_bound R k a lo hi eq⟩

#print axioms common_bound
#print axioms nonaffine

end
end Koala6978.Band78A1.MiddleCommon6990
