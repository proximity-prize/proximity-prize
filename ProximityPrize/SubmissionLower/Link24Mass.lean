import ProximityPrize.SubmissionLower.Link24Jets

/-! A lower bound from the actual simple curves. The Taylor test fits
the original (b,j) filtration even though the row has index j+1.
All sums are indexed by distinct contractions. -/

set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

/-- This part of the proof does not use higher contact. -/
local instance (priority := low) contactLink24Mass87 : ContactRegime87 := {tier := 0}

namespace Koala6979.Link24
noncomputable section

open Finset
open K1_13 (Row taylorLength)
open K1_13_6 (GeoJets membershipTest)
open Part23 (four Caps Upper delta)
open Part26 (NativeJets extendJets)
open Proof04 (K rowMap deg idx rowMap_wt)
open MvPolynomial (weightedTotalDegree)
open Koala6978.Jet4.AlgGeo (totalDeriv cycleWeight)
open scoped Classical BigOperators

variable {F:Row 3} {b j:ℕ} {T:Finset (Ideal NativeJets)}

/-- The first cap saves 267343 units and the second saves 401016. -/
theorem test_fits (hb:0 < b) (ub:b ≤ 358) (hj:2 ≤ j) (uj:j ≤ 155)
    (db:deg (rowMap F) ≤ b) (dj:idx (rowMap F) ≤ j) :
    test (totalDeriv F) ∈ four.box K ((266598:ℕ) • (![b,j]:Caps 2)):=by
  have h₀:weightedTotalDegree 1 (totalDeriv F) ≤ b:=by
    rw [← rowMap_wt]
    exact Proof04.flow_bound 1 b 0 (by simp) (fun _ => hb) F
      ((rowMap_wt F 1).symm.le.trans db)
  have h₁:weightedTotalDegree Fin.val (totalDeriv F) ≤ j+1:=by
    rw [← rowMap_wt]
    exact Proof04.flow_bound Fin.val j 1 (fun _ => le_rfl)
      (fun i => (Nat.le_of_lt_succ i.isLt).trans hj) F
      ((rowMap_wt F Fin.val).symm.le.trans dj)
  have d:=jet_bound 1 0 (by simp)
    (show (1:Fin 4 → ℕ) 3 ≤ b from hb) h₀ taylorLength
  have e:=jet_bound Fin.val 1 (fun _ => le_rfl)
    (show (3:Fin 4).val ≤ j+1 from Nat.succ_le_succ hj) h₁ taylorLength
  apply four.mem_box.mpr
  intro i
  fin_cases i
  · change weightedTotalDegree 1 (rowMap (membershipTest (totalDeriv F))) ≤ 266598*b
    rw [rowMap_wt]
    exact d.trans (by change 1+133672*(2*(b-1)+0) ≤ 266598*b; omega)
  · change weightedTotalDegree Fin.val (rowMap (membershipTest (totalDeriv F))) ≤ 266598*j
    rw [rowMap_wt]
    exact e.trans (by change 0+133672*(2*(j+1-3)+1) ≤ 266598*j; omega)

theorem Regular.section_upper (h:Regular F)
    (hb:0 < b) (ub:b ≤ 358) (hj:2 ≤ j) (uj:j ≤ 155)
    (db:deg (rowMap F) = b) (dj:idx (rowMap F) = j)
    (proper:test (totalDeriv F) ∉ component F) :
    let V:=plane hb (by omega:0 < j)
    Upper V (sectionOf (component F) (totalDeriv F)) 1 (266598 * term F V):=by
  subst b j
  let V:=plane hb (by omega:0 < idx (rowMap F))
  have hu:= (upper_four h hb hj).of_le h.minimal.le
  have hx:=test_fits hb ub hj uj (F:=F) le_rfl le_rfl
  have hu' :=Part23.cut_upper (F:=V) (d:=1)
    (Part23.RegularMod.of_prime h.minimal.isPrime proper)
    (by decide:0 < 266598) (by decide:0 < 1)
    (fun n x hx' => by
      rw [pow_one]
      exact four.shift_box hx 266598 le_rfl n x hx') hu.at_delta
  dsimp only
  rw [h.term_eq]
  simp only [Nat.cast_ofNat,Nat.cast_one,div_one] at hu'
  exact hu'

/-- Retain the lengths of the original three equations in the sum,
including when the membership equation has been raised to a power. -/
theorem Regular.mass (h:Regular F) (hz: (surface F).IsPrime)
    (hb:0 < b) (ub:b ≤ 358) (hj:2 ≤ j) (uj:j ≤ 155)
    (db:deg (rowMap F) = b) (dj:idx (rowMap F) = j)
    (ht: ∀ B ∈ T,∃ W:Ideal GeoJets,W.comap extendJets = B ∧
      SimpleSection (totalDeriv F) (surface F) W) (m:ℕ) (hm:0 < m) :
    let V:=plane hb (by omega:0 < j)
    let A:=Part24.cut (equations F) (test (totalDeriv F)^m)
    (∑ B ∈ T,(cycleWeight A B:ℝ) * delta V B 1) / (266598*(m:ℝ)) ≤ term F V:=by
  let V:=plane hb (by omega:0 < j)
  let A:=Part24.cut (equations F) (test (totalDeriv F)^m)
  let J:=sectionOf (component F) (totalDeriv F)
  have hs (B:Ideal NativeJets) (hB:B ∈ T) :
      J.IsMinimalPrime B ∧ cycleWeight J B = 1 ∧ cycleWeight A B = m ∧
      test (totalDeriv F) ∉ component F:=by
    obtain ⟨W,rfl,cut⟩:=ht B hB
    have s:=h.simple hz cut
    exact ⟨s.minimal,s.weight,(h.triple s m hm).2.1,s.proper⟩
  change (∑ B ∈ T,(cycleWeight A B:ℝ) * delta V B 1) / (266598*(m:ℝ)) ≤ term F V
  rcases T.eq_empty_or_nonempty with he | ⟨C,hC⟩
  · rw [he,sum_empty,zero_div,h.term_eq]
    subst b j
    exact ((upper_four h hb hj).of_le h.minimal.le).delta_nonneg
  have bound:=h.section_upper hb ub hj uj db dj (hs C hC).2.2.2
  have pay:=Part23.prime_budget V J T (fun B hB => (hs B hB).1) bound
  apply (div_le_iff₀ (by positivity: (0:ℝ) < 266598*(m:ℝ))).mpr
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left pay (Nat.cast_nonneg m)).trans_eq
    (by ring))
  rw [mul_sum]
  apply sum_le_sum
  intro B hB
  rw [(hs B hB).2.2.1,(hs B hB).2.1,Nat.cast_one,one_mul]


end
end Koala6979.Link24
