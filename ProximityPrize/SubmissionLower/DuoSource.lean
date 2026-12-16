import ProximityPrize.SubmissionLower.DuoBudget
import Mathlib.Tactic.IntervalCases
import ProximityPrize.SubmissionLower.LowGlue

section Pack
set_option maxRecDepth 22000
set_option maxHeartbeats 30000000
namespace Duo
theorem c_45_3_13 : single 45 3 2 13 714 := by unfold single budget; decide +kernel
theorem c_43_4_13 : single 43 4 2 13 747 := by unfold single budget; decide +kernel
theorem c_41_5_13 : single 41 5 2 13 784 := by unfold single budget; decide +kernel
theorem c_39_6_13 : single 39 6 2 13 824 := by unfold single budget; decide +kernel
theorem c_37_7_13 : single 37 7 2 13 869 := by unfold single budget; decide +kernel
theorem c_34_8_13 : single 34 8 2 13 945 := by unfold single budget; decide +kernel
theorem c_31_9_14 : single 31 9 2 14 1037 := by unfold single budget; decide +kernel
theorem c_28_10_14 : single 28 10 2 14 1148 := by unfold single budget; decide +kernel
theorem c_22_11_13 : single 22 11 2 13 1265 := by unfold single budget; decide +kernel
theorem c_16_12_14 : single 16 12 2 14 1160 := by unfold single budget; decide +kernel
theorem c_9_13_14 : single 9 13 2 14 1070 := by unfold single budget; decide +kernel
theorem c_5_14_14 : single 5 14 2 14 994 := by unfold single budget; decide +kernel
theorem c_8_13_14 : single 8 13 5 14 1070 := by unfold single budget; decide +kernel
theorem c_44_3_3 : single 44 3 2 3 730 := by unfold single budget; decide +kernel
theorem c_42_4_3 : single 42 4 2 3 765 := by unfold single budget; decide +kernel
theorem c_40_5_3 : single 40 5 2 3 804 := by unfold single budget; decide +kernel
theorem c_38_6_3 : single 38 6 2 3 846 := by unfold single budget; decide +kernel
theorem c_35_7_3 : single 35 7 2 3 918 := by unfold single budget; decide +kernel
theorem c_33_8_3 : single 33 8 2 3 974 := by unfold single budget; decide +kernel
theorem c_29_9_3 : single 29 9 2 3 1108 := by unfold single budget; decide +kernel
theorem c_25_10_3 : single 25 10 2 3 1286 := by unfold single budget; decide +kernel
theorem c_19_11_3 : single 19 11 2 3 1265 := by unfold single budget; decide +kernel
theorem c_13_12_3 : single 13 12 2 3 1160 := by unfold single budget; decide +kernel
theorem c_5_13_3 : single 5 13 2 3 1070 := by unfold single budget; decide +kernel
end Duo
end Pack

section Pack
/- All admissible subproducts, with a separate cutoff for companion pricing. -/
set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace Duo
open MvPolynomial
variable {F : Type*} [Field F] {U : ℕ → Rows F} {N : ℕ}
variable (facts : Formulas F) (data : Data U N) (hn : 14 ≤ N)
include facts data hn

def minimum (j:ℕ) : ℕ := if 9 ≤ j ∧ j≠11 then 15 else 14
def oldLastB:ℕ → ℕ
  | 3 => 43
  | 4 => 41
  | 5 => 39
  | 6 => 37
  | 7 => 34
  | 8 => 32
  | 9 => 28
  | 10 => 24
  | 11 => 18
  | 12 => 12
  | _ => 0

def lastB:ℕ → ℕ
  | 3 => 44
  | 4 => 42
  | 5 => 40
  | 6 => 38
  | 7 => 36
  | 8 => 33
  | 9 => 30
  | 10 => 27
  | 11 => 21
  | 12 => 15
  | 13 => 7
  | _ => 0


theorem head {g : Poly F} (hg : g ≠ 0) {b j : ℕ}
    (hb : b = g.totalDegree) (hj : j = g.weightedTotalDegree idx)
    (ht : 1 ≤ g.degreeOf 3) (h3 : 3 ≤ j) (hmax : j ≤ 3*b)
    (div : ∀ i, ∀ Q ∈ U i, g^(i-(minimum j-1)) ∣ Q) :
    j ≤ 13 ∧ b ≤ lastB j := by
  obtain ⟨hs,hr⟩ := limits ht
  have hi : j ≤ 13 := by
    by_contra bad
    rw [show minimum j = 15 by unfold minimum; split <;> omega] at div
    exact reject_single facts data hg hn c_5_14_14 (by omega) (by omega) hs hr div
  refine ⟨hi,?_⟩
  by_contra bad
  interval_cases j
  · change ¬ b ≤ 44 at bad
    exact reject_single facts data hg (by omega : 13 ≤ N) c_45_3_13 (by omega) (by omega) hs hr div
  · change ¬ b ≤ 42 at bad
    exact reject_single facts data hg (by omega : 13 ≤ N) c_43_4_13 (by omega) (by omega) hs hr div
  · change ¬ b ≤ 40 at bad
    exact reject_single facts data hg (by omega : 13 ≤ N) c_41_5_13 (by omega) (by omega) hs hr div
  · change ¬ b ≤ 38 at bad
    exact reject_single facts data hg (by omega : 13 ≤ N) c_39_6_13 (by omega) (by omega) hs hr div
  · change ¬ b ≤ 36 at bad
    exact reject_single facts data hg (by omega : 13 ≤ N) c_37_7_13 (by omega) (by omega) hs hr div
  · change ¬ b ≤ 33 at bad
    exact reject_single facts data hg (by omega : 13 ≤ N) c_34_8_13 (by omega) (by omega) hs hr div
  · change ¬ b ≤ 30 at bad
    exact reject_single facts data hg (by omega : 14 ≤ N) c_31_9_14 (by omega) (by omega) hs hr div
  · change ¬ b ≤ 27 at bad
    exact reject_single facts data hg (by omega : 14 ≤ N) c_28_10_14 (by omega) (by omega) hs hr div
  · change ¬ b ≤ 21 at bad
    exact reject_single facts data hg (by omega : 13 ≤ N) c_22_11_13 (by omega) (by omega) hs hr div
  · change ¬ b ≤ 15 at bad
    exact reject_single facts data hg (by omega : 14 ≤ N) c_16_12_14 (by omega) (by omega) hs hr div
  · change ¬ b ≤ 7 at bad
    by_cases high : 9 ≤ b
    · exact reject_single facts data hg hn c_9_13_14 (by omega) (by omega) hs hr div
    have hi' := index_bound (g:=g)
    exact reject_single facts data hg hn c_8_13_14 (by omega) (by omega) hs (by omega) div

theorem companion {g : Poly F} (hg : g ≠ 0) {b j d : ℕ}
    (hb : b ≤ g.totalDegree) (hj : j ≤ g.weightedTotalDegree idx)
    (ht : 1 ≤ g.degreeOf 3) (h3 : 3 ≤ j) (hi : j ≤ 13) (hmax : j ≤ 3*b)
    (hnew : oldLastB j < b)
    (div : ∀ i, ∀ Q ∈ U i, g^(i-d) ∣ Q) : 4 ≤ d := by
  by_contra bad
  obtain ⟨hs,hr⟩ := limits ht
  have dv : ∀ i, ∀ Q ∈ U i, g^(i-3) ∣ Q := by
    intro i Q hQ
    exact (pow_dvd_pow g (by omega : i-3 ≤ i-d)).trans (div i Q hQ)
  interval_cases j
  · change 43 < b at hnew
    exact reject_single facts data hg (by omega : 3 ≤ N) c_44_3_3 (by omega) (by omega) hs hr dv
  · change 41 < b at hnew
    exact reject_single facts data hg (by omega : 3 ≤ N) c_42_4_3 (by omega) (by omega) hs hr dv
  · change 39 < b at hnew
    exact reject_single facts data hg (by omega : 3 ≤ N) c_40_5_3 (by omega) (by omega) hs hr dv
  · change 37 < b at hnew
    exact reject_single facts data hg (by omega : 3 ≤ N) c_38_6_3 (by omega) (by omega) hs hr dv
  · change 34 < b at hnew
    exact reject_single facts data hg (by omega : 3 ≤ N) c_35_7_3 (by omega) (by omega) hs hr dv
  · change 32 < b at hnew
    exact reject_single facts data hg (by omega : 3 ≤ N) c_33_8_3 (by omega) (by omega) hs hr dv
  · change 28 < b at hnew
    exact reject_single facts data hg (by omega : 3 ≤ N) c_29_9_3 (by omega) (by omega) hs hr dv
  · change 24 < b at hnew
    exact reject_single facts data hg (by omega : 3 ≤ N) c_25_10_3 (by omega) (by omega) hs hr dv
  · change 18 < b at hnew
    exact reject_single facts data hg (by omega : 3 ≤ N) c_19_11_3 (by omega) (by omega) hs hr dv
  · change 12 < b at hnew
    exact reject_single facts data hg (by omega : 3 ≤ N) c_13_12_3 (by omega) (by omega) hs hr dv
  · change 0 < b at hnew
    exact reject_single facts data hg (by omega : 3 ≤ N) c_5_13_3 (by omega) (by omega) hs hr dv


end Duo
end Pack

section Pack
/-! Pull the two extra degree cuts out of the actual four-variable rows. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Koala6979.Solve12
noncomputable section
open Finset Join03
open K1_13_6 (GenericField)
open Koala6978.Jet4.Row4Bank24000
open Koala6978.Jet4.Subcase2bCore
open K1_13_2_2 (gradeWeight oldWeight)
open scoped Classical BigOperators

theorem duoFacts : Duo.Formulas GenericField :=
  ⟨fun w => weightedTotalDegree_mul_eq w, Part28.simplex_dim,
    Proof07.Prefix.rect_eq, Proof07.Prefix.choose_eq⟩

theorem duoData (w : Word) : Duo.Data (Part21.U w) Part21.layers := by
  refine ⟨?_,Part21.dim_le w,source_mass w⟩
  intro i Q hQ m hm
  have h := jetExponents24000_finite.mem_toFinset.mp
    (Part21.support_spanAt (w:=w) (t:=Part21.limit i) hQ hm)
  change m.weight (fun _ : Fin 4 => (1:ℕ)) ≤ 32160 ∧
    m.weight Duo.idx ≤ 13920 ∧ m 3 ≤ 3839 ∧
    m 1 + m 2 + m 3 ≤ TaperDebit.limit (m.weight (fun _ : Fin 4 => (1:ℕ))) ∧
    m 2+m 3 ≤ 6049 ∧ m 2+2*m 3 ≤ 7679 at h
  have hg : m.weight (fun _ : Fin 4 => (1:ℕ)) = m.degree := by
    rw [Finsupp.weight_apply]
    change (m.sum fun _ a => a • (1:ℕ)) = m.sum (fun _ a => a)
    simp only [smul_eq_mul,mul_one]
  rw [hg,Duo.idx_eq] at h
  exact ⟨h.1,h.2.1,h.2.2.2.2.1,h.2.2.2.2.2,h.2.2.2.1⟩

end
end Koala6979.Solve12
end Pack
