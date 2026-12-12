import ProximityPrize.SubmissionBinaryLower.PM1FamilyRows6419
import ProximityPrize.SubmissionBinaryLower.Binary6407T4Rows
import ProximityPrize.SubmissionBinaryLower.Binary6407Table4Common
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel6410.PM1Native
open B6407T4Rows B6407IntFarkas B6407Table4Common B6401Params
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
private def system (b : T4BBranch) := buildT4BRows b 5242874 1048575 28 5 0 1 1 1
private theorem member {rows : Array SparseRow} {a : SparseRow} (i : Nat)
    (h : rows[i]? = some a) : a ∈ rows.toList := by
  obtain ⟨bound, e⟩ := Array.getElem?_eq_some_iff.mp h
  rw [← e]
  exact Array.getElem_mem_toList bound

def p0 : SparseRow := ⟨[(9, 20971520), (17, -16777216), (10, 8388608), (16, 8388608), (11, -4194304), (12, -4194304)], 120, 8388608⟩
theorem pick_0_0 (r v : Bool) (q : Fin 3) : p0 ∈ (system ⟨r,v,q.val,0⟩).1.toList := by
  cases r <;> cases v <;> fin_cases q
  · exact member 53 rfl
  · exact member 53 rfl
  · exact member 53 rfl
  · exact member 53 rfl
  · exact member 53 rfl
  · exact member 53 rfl
  · exact member 53 rfl
  · exact member 53 rfl
  · exact member 53 rfl
  · exact member 53 rfl
  · exact member 53 rfl
  · exact member 53 rfl
def p1 : SparseRow := ⟨[(12, 8388608), (10, -16777216), (17, 33554432), (13, 83886080), (16, 67108864), (11, -8388608), (48, -33554432)], -83885960, 8388608⟩
theorem pick_0_1 (r v : Bool) (q : Fin 3) : p1 ∈ (system ⟨r,v,q.val,0⟩).1.toList := by
  cases r <;> cases v <;> fin_cases q
  · exact member 44 rfl
  · exact member 44 rfl
  · exact member 44 rfl
  · exact member 44 rfl
  · exact member 44 rfl
  · exact member 44 rfl
  · exact member 44 rfl
  · exact member 44 rfl
  · exact member 44 rfl
  · exact member 44 rfl
  · exact member 44 rfl
  · exact member 44 rfl
theorem pick_1_0 (r v : Bool) (q : Fin 3) : p0 ∈ (system ⟨r,v,q.val,1⟩).1.toList := by
  cases r <;> cases v <;> fin_cases q
  · exact member 53 rfl
  · exact member 53 rfl
  · exact member 53 rfl
  · exact member 53 rfl
  · exact member 53 rfl
  · exact member 53 rfl
  · exact member 53 rfl
  · exact member 53 rfl
  · exact member 53 rfl
  · exact member 53 rfl
  · exact member 53 rfl
  · exact member 53 rfl
theorem pick_1_1 (r v : Bool) (q : Fin 3) : p1 ∈ (system ⟨r,v,q.val,1⟩).1.toList := by
  cases r <;> cases v <;> fin_cases q
  · exact member 44 rfl
  · exact member 44 rfl
  · exact member 44 rfl
  · exact member 44 rfl
  · exact member 44 rfl
  · exact member 44 rfl
  · exact member 44 rfl
  · exact member 44 rfl
  · exact member 44 rfl
  · exact member 44 rfl
  · exact member 44 rfl
  · exact member 44 rfl
theorem pick_2_0 (r v : Bool) (q : Fin 3) : p0 ∈ (system ⟨r,v,q.val,2⟩).1.toList := by
  cases r <;> cases v <;> fin_cases q
  · exact member 53 rfl
  · exact member 53 rfl
  · exact member 53 rfl
  · exact member 53 rfl
  · exact member 53 rfl
  · exact member 53 rfl
  · exact member 53 rfl
  · exact member 53 rfl
  · exact member 53 rfl
  · exact member 53 rfl
  · exact member 53 rfl
  · exact member 53 rfl
theorem pick_2_1 (r v : Bool) (q : Fin 3) : p1 ∈ (system ⟨r,v,q.val,2⟩).1.toList := by
  cases r <;> cases v <;> fin_cases q
  · exact member 44 rfl
  · exact member 44 rfl
  · exact member 44 rfl
  · exact member 44 rfl
  · exact member 44 rfl
  · exact member 44 rfl
  · exact member 44 rfl
  · exact member 44 rfl
  · exact member 44 rfl
  · exact member 44 rfl
  · exact member 44 rfl
  · exact member 44 rfl
theorem pick_3_0 (r v : Bool) (q : Fin 3) : p0 ∈ (system ⟨r,v,q.val,3⟩).1.toList := by
  cases r <;> cases v <;> fin_cases q
  · exact member 53 rfl
  · exact member 53 rfl
  · exact member 53 rfl
  · exact member 53 rfl
  · exact member 53 rfl
  · exact member 53 rfl
  · exact member 53 rfl
  · exact member 53 rfl
  · exact member 53 rfl
  · exact member 53 rfl
  · exact member 53 rfl
  · exact member 53 rfl
theorem pick_3_1 (r v : Bool) (q : Fin 3) : p1 ∈ (system ⟨r,v,q.val,3⟩).1.toList := by
  cases r <;> cases v <;> fin_cases q
  · exact member 44 rfl
  · exact member 44 rfl
  · exact member 44 rfl
  · exact member 44 rfl
  · exact member 44 rfl
  · exact member 44 rfl
  · exact member 44 rfl
  · exact member 44 rfl
  · exact member 44 rfl
  · exact member 44 rfl
  · exact member 44 rfl
  · exact member 44 rfl
theorem pick_4_0 (r v : Bool) (q : Fin 3) : p0 ∈ (system ⟨r,v,q.val,4⟩).1.toList := by
  cases r <;> cases v <;> fin_cases q
  · exact member 53 rfl
  · exact member 53 rfl
  · exact member 53 rfl
  · exact member 53 rfl
  · exact member 53 rfl
  · exact member 53 rfl
  · exact member 53 rfl
  · exact member 53 rfl
  · exact member 53 rfl
  · exact member 53 rfl
  · exact member 53 rfl
  · exact member 53 rfl
theorem pick_4_1 (r v : Bool) (q : Fin 3) : p1 ∈ (system ⟨r,v,q.val,4⟩).1.toList := by
  cases r <;> cases v <;> fin_cases q
  · exact member 44 rfl
  · exact member 44 rfl
  · exact member 44 rfl
  · exact member 44 rfl
  · exact member 44 rfl
  · exact member 44 rfl
  · exact member 44 rfl
  · exact member 44 rfl
  · exact member 44 rfl
  · exact member 44 rfl
  · exact member 44 rfl
  · exact member 44 rfl
theorem pick_5_0 (r v : Bool) (q : Fin 3) : p0 ∈ (system ⟨r,v,q.val,5⟩).1.toList := by
  cases r <;> cases v <;> fin_cases q
  · exact member 53 rfl
  · exact member 53 rfl
  · exact member 53 rfl
  · exact member 53 rfl
  · exact member 53 rfl
  · exact member 53 rfl
  · exact member 53 rfl
  · exact member 53 rfl
  · exact member 53 rfl
  · exact member 53 rfl
  · exact member 53 rfl
  · exact member 53 rfl
theorem pick_5_1 (r v : Bool) (q : Fin 3) : p1 ∈ (system ⟨r,v,q.val,5⟩).1.toList := by
  cases r <;> cases v <;> fin_cases q
  · exact member 44 rfl
  · exact member 44 rfl
  · exact member 44 rfl
  · exact member 44 rfl
  · exact member 44 rfl
  · exact member 44 rfl
  · exact member 44 rfl
  · exact member 44 rfl
  · exact member 44 rfl
  · exact member 44 rfl
  · exact member 44 rfl
  · exact member 44 rfl
theorem pick_6_0 (r v : Bool) (q : Fin 3) : p0 ∈ (system ⟨r,v,q.val,6⟩).1.toList := by
  cases r <;> cases v <;> fin_cases q
  · exact member 53 rfl
  · exact member 53 rfl
  · exact member 53 rfl
  · exact member 53 rfl
  · exact member 53 rfl
  · exact member 53 rfl
  · exact member 53 rfl
  · exact member 53 rfl
  · exact member 53 rfl
  · exact member 53 rfl
  · exact member 53 rfl
  · exact member 53 rfl
theorem pick_6_1 (r v : Bool) (q : Fin 3) : p1 ∈ (system ⟨r,v,q.val,6⟩).1.toList := by
  cases r <;> cases v <;> fin_cases q
  · exact member 44 rfl
  · exact member 44 rfl
  · exact member 44 rfl
  · exact member 44 rfl
  · exact member 44 rfl
  · exact member 44 rfl
  · exact member 44 rfl
  · exact member 44 rfl
  · exact member 44 rfl
  · exact member 44 rfl
  · exact member 44 rfl
  · exact member 44 rfl
theorem extra_0 (x : ℕ → ℚ) (pt : Fin 49 → ℚ) (one : x 0 = 1)
    (coord : ∀ j : Fin 49, x (684 + j.val) = pt j) (nonneg : ∀ j, 0 ≤ pt j)
    (a0 : 2097152 * pt 0 = x 673) (a1 : 2097152 * pt 1 = x 679)
    (a3 : 2097152 * pt 3 = x 674) (r v : Bool) (q : Fin 3)
    (ub : ∀ row ∈ (system ⟨r,v,q.val,0⟩).1.toList, RowSatLe pt row)
    (eq : ∀ row ∈ (system ⟨r,v,q.val,0⟩).2.toList, RowSatEq pt row)
    : Satisfies PM1TableCases.ODE0.extra x := by
  intro i hi
  change i < 2 at hi
  interval_cases i
  · change eval x [(0, -15), (693, 2621440), (694, 1048576), (695, -524288), (696, -524288), (700, 1048576), (701, -2097152)] ≤ 0
    simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [one]
    rw [show x 693 = pt ⟨9,by decide⟩ from coord ⟨9,by decide⟩]
    rw [show x 694 = pt ⟨10,by decide⟩ from coord ⟨10,by decide⟩]
    rw [show x 695 = pt ⟨11,by decide⟩ from coord ⟨11,by decide⟩]
    rw [show x 696 = pt ⟨12,by decide⟩ from coord ⟨12,by decide⟩]
    rw [show x 700 = pt ⟨16,by decide⟩ from coord ⟨16,by decide⟩]
    rw [show x 701 = pt ⟨17,by decide⟩ from coord ⟨17,by decide⟩]
    have sat := ub _ (pick_0_0 r v q)
    norm_num [RowSatLe, evalRow, p0, BASE_DEN, N, List.sum_cons] at sat ⊢
    linarith only [sat]
  · change eval x [(0, 10485745), (694, -2097152), (695, -1048576), (696, 1048576), (697, 10485760), (700, 8388608), (701, 4194304), (732, -4194304)] ≤ 0
    simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [one]
    rw [show x 694 = pt ⟨10,by decide⟩ from coord ⟨10,by decide⟩]
    rw [show x 695 = pt ⟨11,by decide⟩ from coord ⟨11,by decide⟩]
    rw [show x 696 = pt ⟨12,by decide⟩ from coord ⟨12,by decide⟩]
    rw [show x 697 = pt ⟨13,by decide⟩ from coord ⟨13,by decide⟩]
    rw [show x 700 = pt ⟨16,by decide⟩ from coord ⟨16,by decide⟩]
    rw [show x 701 = pt ⟨17,by decide⟩ from coord ⟨17,by decide⟩]
    rw [show x 732 = pt ⟨48,by decide⟩ from coord ⟨48,by decide⟩]
    have sat := ub _ (pick_0_1 r v q)
    norm_num [RowSatLe, evalRow, p1, BASE_DEN, N, List.sum_cons] at sat ⊢
    linarith only [sat]
theorem extra_1 (x : ℕ → ℚ) (pt : Fin 49 → ℚ) (one : x 0 = 1)
    (coord : ∀ j : Fin 49, x (684 + j.val) = pt j) (nonneg : ∀ j, 0 ≤ pt j)
    (a0 : 2097152 * pt 0 = x 673) (a1 : 2097152 * pt 1 = x 679)
    (a3 : 2097152 * pt 3 = x 674) (r v : Bool) (q : Fin 3)
    (ub : ∀ row ∈ (system ⟨r,v,q.val,1⟩).1.toList, RowSatLe pt row)
    (eq : ∀ row ∈ (system ⟨r,v,q.val,1⟩).2.toList, RowSatEq pt row)
    : Satisfies PM1TableCases.ODE1.extra x := by
  intro i hi
  change i < 2 at hi
  interval_cases i
  · change eval x [(0, -15), (693, 2621440), (694, 1048576), (695, -524288), (696, -524288), (700, 1048576), (701, -2097152)] ≤ 0
    simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [one]
    rw [show x 693 = pt ⟨9,by decide⟩ from coord ⟨9,by decide⟩]
    rw [show x 694 = pt ⟨10,by decide⟩ from coord ⟨10,by decide⟩]
    rw [show x 695 = pt ⟨11,by decide⟩ from coord ⟨11,by decide⟩]
    rw [show x 696 = pt ⟨12,by decide⟩ from coord ⟨12,by decide⟩]
    rw [show x 700 = pt ⟨16,by decide⟩ from coord ⟨16,by decide⟩]
    rw [show x 701 = pt ⟨17,by decide⟩ from coord ⟨17,by decide⟩]
    have sat := ub _ (pick_1_0 r v q)
    norm_num [RowSatLe, evalRow, p0, BASE_DEN, N, List.sum_cons] at sat ⊢
    linarith only [sat]
  · change eval x [(0, 10485745), (694, -2097152), (695, -1048576), (696, 1048576), (697, 10485760), (700, 8388608), (701, 4194304), (732, -4194304)] ≤ 0
    simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [one]
    rw [show x 694 = pt ⟨10,by decide⟩ from coord ⟨10,by decide⟩]
    rw [show x 695 = pt ⟨11,by decide⟩ from coord ⟨11,by decide⟩]
    rw [show x 696 = pt ⟨12,by decide⟩ from coord ⟨12,by decide⟩]
    rw [show x 697 = pt ⟨13,by decide⟩ from coord ⟨13,by decide⟩]
    rw [show x 700 = pt ⟨16,by decide⟩ from coord ⟨16,by decide⟩]
    rw [show x 701 = pt ⟨17,by decide⟩ from coord ⟨17,by decide⟩]
    rw [show x 732 = pt ⟨48,by decide⟩ from coord ⟨48,by decide⟩]
    have sat := ub _ (pick_1_1 r v q)
    norm_num [RowSatLe, evalRow, p1, BASE_DEN, N, List.sum_cons] at sat ⊢
    linarith only [sat]
theorem extra_2 (x : ℕ → ℚ) (pt : Fin 49 → ℚ) (one : x 0 = 1)
    (coord : ∀ j : Fin 49, x (684 + j.val) = pt j) (nonneg : ∀ j, 0 ≤ pt j)
    (a0 : 2097152 * pt 0 = x 673) (a1 : 2097152 * pt 1 = x 679)
    (a3 : 2097152 * pt 3 = x 674) (r v : Bool) (q : Fin 3)
    (ub : ∀ row ∈ (system ⟨r,v,q.val,2⟩).1.toList, RowSatLe pt row)
    (eq : ∀ row ∈ (system ⟨r,v,q.val,2⟩).2.toList, RowSatEq pt row)
    : Satisfies PM1TableCases.ODE2.extra x := by
  intro i hi
  change i < 2 at hi
  interval_cases i
  · change eval x [(0, -15), (693, 2621440), (694, 1048576), (695, -524288), (696, -524288), (700, 1048576), (701, -2097152)] ≤ 0
    simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [one]
    rw [show x 693 = pt ⟨9,by decide⟩ from coord ⟨9,by decide⟩]
    rw [show x 694 = pt ⟨10,by decide⟩ from coord ⟨10,by decide⟩]
    rw [show x 695 = pt ⟨11,by decide⟩ from coord ⟨11,by decide⟩]
    rw [show x 696 = pt ⟨12,by decide⟩ from coord ⟨12,by decide⟩]
    rw [show x 700 = pt ⟨16,by decide⟩ from coord ⟨16,by decide⟩]
    rw [show x 701 = pt ⟨17,by decide⟩ from coord ⟨17,by decide⟩]
    have sat := ub _ (pick_2_0 r v q)
    norm_num [RowSatLe, evalRow, p0, BASE_DEN, N, List.sum_cons] at sat ⊢
    linarith only [sat]
  · change eval x [(0, 10485745), (694, -2097152), (695, -1048576), (696, 1048576), (697, 10485760), (700, 8388608), (701, 4194304), (732, -4194304)] ≤ 0
    simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [one]
    rw [show x 694 = pt ⟨10,by decide⟩ from coord ⟨10,by decide⟩]
    rw [show x 695 = pt ⟨11,by decide⟩ from coord ⟨11,by decide⟩]
    rw [show x 696 = pt ⟨12,by decide⟩ from coord ⟨12,by decide⟩]
    rw [show x 697 = pt ⟨13,by decide⟩ from coord ⟨13,by decide⟩]
    rw [show x 700 = pt ⟨16,by decide⟩ from coord ⟨16,by decide⟩]
    rw [show x 701 = pt ⟨17,by decide⟩ from coord ⟨17,by decide⟩]
    rw [show x 732 = pt ⟨48,by decide⟩ from coord ⟨48,by decide⟩]
    have sat := ub _ (pick_2_1 r v q)
    norm_num [RowSatLe, evalRow, p1, BASE_DEN, N, List.sum_cons] at sat ⊢
    linarith only [sat]
theorem extra_3 (x : ℕ → ℚ) (pt : Fin 49 → ℚ) (one : x 0 = 1)
    (coord : ∀ j : Fin 49, x (684 + j.val) = pt j) (nonneg : ∀ j, 0 ≤ pt j)
    (a0 : 2097152 * pt 0 = x 673) (a1 : 2097152 * pt 1 = x 679)
    (a3 : 2097152 * pt 3 = x 674) (r v : Bool) (q : Fin 3)
    (ub : ∀ row ∈ (system ⟨r,v,q.val,3⟩).1.toList, RowSatLe pt row)
    (eq : ∀ row ∈ (system ⟨r,v,q.val,3⟩).2.toList, RowSatEq pt row)
    : Satisfies PM1TableCases.ODE3.extra x := by
  intro i hi
  change i < 2 at hi
  interval_cases i
  · change eval x [(0, -15), (693, 2621440), (694, 1048576), (695, -524288), (696, -524288), (700, 1048576), (701, -2097152)] ≤ 0
    simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [one]
    rw [show x 693 = pt ⟨9,by decide⟩ from coord ⟨9,by decide⟩]
    rw [show x 694 = pt ⟨10,by decide⟩ from coord ⟨10,by decide⟩]
    rw [show x 695 = pt ⟨11,by decide⟩ from coord ⟨11,by decide⟩]
    rw [show x 696 = pt ⟨12,by decide⟩ from coord ⟨12,by decide⟩]
    rw [show x 700 = pt ⟨16,by decide⟩ from coord ⟨16,by decide⟩]
    rw [show x 701 = pt ⟨17,by decide⟩ from coord ⟨17,by decide⟩]
    have sat := ub _ (pick_3_0 r v q)
    norm_num [RowSatLe, evalRow, p0, BASE_DEN, N, List.sum_cons] at sat ⊢
    linarith only [sat]
  · change eval x [(0, 10485745), (694, -2097152), (695, -1048576), (696, 1048576), (697, 10485760), (700, 8388608), (701, 4194304), (732, -4194304)] ≤ 0
    simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [one]
    rw [show x 694 = pt ⟨10,by decide⟩ from coord ⟨10,by decide⟩]
    rw [show x 695 = pt ⟨11,by decide⟩ from coord ⟨11,by decide⟩]
    rw [show x 696 = pt ⟨12,by decide⟩ from coord ⟨12,by decide⟩]
    rw [show x 697 = pt ⟨13,by decide⟩ from coord ⟨13,by decide⟩]
    rw [show x 700 = pt ⟨16,by decide⟩ from coord ⟨16,by decide⟩]
    rw [show x 701 = pt ⟨17,by decide⟩ from coord ⟨17,by decide⟩]
    rw [show x 732 = pt ⟨48,by decide⟩ from coord ⟨48,by decide⟩]
    have sat := ub _ (pick_3_1 r v q)
    norm_num [RowSatLe, evalRow, p1, BASE_DEN, N, List.sum_cons] at sat ⊢
    linarith only [sat]
theorem extra_4 (x : ℕ → ℚ) (pt : Fin 49 → ℚ) (one : x 0 = 1)
    (coord : ∀ j : Fin 49, x (684 + j.val) = pt j) (nonneg : ∀ j, 0 ≤ pt j)
    (a0 : 2097152 * pt 0 = x 673) (a1 : 2097152 * pt 1 = x 679)
    (a3 : 2097152 * pt 3 = x 674) (r v : Bool) (q : Fin 3)
    (ub : ∀ row ∈ (system ⟨r,v,q.val,4⟩).1.toList, RowSatLe pt row)
    (eq : ∀ row ∈ (system ⟨r,v,q.val,4⟩).2.toList, RowSatEq pt row)
    : Satisfies PM1TableCases.ODE4.extra x := by
  intro i hi
  change i < 2 at hi
  interval_cases i
  · change eval x [(0, -15), (693, 2621440), (694, 1048576), (695, -524288), (696, -524288), (700, 1048576), (701, -2097152)] ≤ 0
    simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [one]
    rw [show x 693 = pt ⟨9,by decide⟩ from coord ⟨9,by decide⟩]
    rw [show x 694 = pt ⟨10,by decide⟩ from coord ⟨10,by decide⟩]
    rw [show x 695 = pt ⟨11,by decide⟩ from coord ⟨11,by decide⟩]
    rw [show x 696 = pt ⟨12,by decide⟩ from coord ⟨12,by decide⟩]
    rw [show x 700 = pt ⟨16,by decide⟩ from coord ⟨16,by decide⟩]
    rw [show x 701 = pt ⟨17,by decide⟩ from coord ⟨17,by decide⟩]
    have sat := ub _ (pick_4_0 r v q)
    norm_num [RowSatLe, evalRow, p0, BASE_DEN, N, List.sum_cons] at sat ⊢
    linarith only [sat]
  · change eval x [(0, 10485745), (694, -2097152), (695, -1048576), (696, 1048576), (697, 10485760), (700, 8388608), (701, 4194304), (732, -4194304)] ≤ 0
    simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [one]
    rw [show x 694 = pt ⟨10,by decide⟩ from coord ⟨10,by decide⟩]
    rw [show x 695 = pt ⟨11,by decide⟩ from coord ⟨11,by decide⟩]
    rw [show x 696 = pt ⟨12,by decide⟩ from coord ⟨12,by decide⟩]
    rw [show x 697 = pt ⟨13,by decide⟩ from coord ⟨13,by decide⟩]
    rw [show x 700 = pt ⟨16,by decide⟩ from coord ⟨16,by decide⟩]
    rw [show x 701 = pt ⟨17,by decide⟩ from coord ⟨17,by decide⟩]
    rw [show x 732 = pt ⟨48,by decide⟩ from coord ⟨48,by decide⟩]
    have sat := ub _ (pick_4_1 r v q)
    norm_num [RowSatLe, evalRow, p1, BASE_DEN, N, List.sum_cons] at sat ⊢
    linarith only [sat]
theorem extra_5 (x : ℕ → ℚ) (pt : Fin 49 → ℚ) (one : x 0 = 1)
    (coord : ∀ j : Fin 49, x (684 + j.val) = pt j) (nonneg : ∀ j, 0 ≤ pt j)
    (a0 : 2097152 * pt 0 = x 673) (a1 : 2097152 * pt 1 = x 679)
    (a3 : 2097152 * pt 3 = x 674) (r v : Bool) (q : Fin 3)
    (ub : ∀ row ∈ (system ⟨r,v,q.val,5⟩).1.toList, RowSatLe pt row)
    (eq : ∀ row ∈ (system ⟨r,v,q.val,5⟩).2.toList, RowSatEq pt row)
    : Satisfies PM1TableCases.ODE5.extra x := by
  intro i hi
  change i < 2 at hi
  interval_cases i
  · change eval x [(0, -15), (693, 2621440), (694, 1048576), (695, -524288), (696, -524288), (700, 1048576), (701, -2097152)] ≤ 0
    simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [one]
    rw [show x 693 = pt ⟨9,by decide⟩ from coord ⟨9,by decide⟩]
    rw [show x 694 = pt ⟨10,by decide⟩ from coord ⟨10,by decide⟩]
    rw [show x 695 = pt ⟨11,by decide⟩ from coord ⟨11,by decide⟩]
    rw [show x 696 = pt ⟨12,by decide⟩ from coord ⟨12,by decide⟩]
    rw [show x 700 = pt ⟨16,by decide⟩ from coord ⟨16,by decide⟩]
    rw [show x 701 = pt ⟨17,by decide⟩ from coord ⟨17,by decide⟩]
    have sat := ub _ (pick_5_0 r v q)
    norm_num [RowSatLe, evalRow, p0, BASE_DEN, N, List.sum_cons] at sat ⊢
    linarith only [sat]
  · change eval x [(0, 10485745), (694, -2097152), (695, -1048576), (696, 1048576), (697, 10485760), (700, 8388608), (701, 4194304), (732, -4194304)] ≤ 0
    simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [one]
    rw [show x 694 = pt ⟨10,by decide⟩ from coord ⟨10,by decide⟩]
    rw [show x 695 = pt ⟨11,by decide⟩ from coord ⟨11,by decide⟩]
    rw [show x 696 = pt ⟨12,by decide⟩ from coord ⟨12,by decide⟩]
    rw [show x 697 = pt ⟨13,by decide⟩ from coord ⟨13,by decide⟩]
    rw [show x 700 = pt ⟨16,by decide⟩ from coord ⟨16,by decide⟩]
    rw [show x 701 = pt ⟨17,by decide⟩ from coord ⟨17,by decide⟩]
    rw [show x 732 = pt ⟨48,by decide⟩ from coord ⟨48,by decide⟩]
    have sat := ub _ (pick_5_1 r v q)
    norm_num [RowSatLe, evalRow, p1, BASE_DEN, N, List.sum_cons] at sat ⊢
    linarith only [sat]
theorem extra_6 (x : ℕ → ℚ) (pt : Fin 49 → ℚ) (one : x 0 = 1)
    (coord : ∀ j : Fin 49, x (684 + j.val) = pt j) (nonneg : ∀ j, 0 ≤ pt j)
    (a0 : 2097152 * pt 0 = x 673) (a1 : 2097152 * pt 1 = x 679)
    (a3 : 2097152 * pt 3 = x 674) (r v : Bool) (q : Fin 3)
    (ub : ∀ row ∈ (system ⟨r,v,q.val,6⟩).1.toList, RowSatLe pt row)
    (eq : ∀ row ∈ (system ⟨r,v,q.val,6⟩).2.toList, RowSatEq pt row)
    : Satisfies PM1TableCases.ODE6.extra x := by
  intro i hi
  change i < 2 at hi
  interval_cases i
  · change eval x [(0, -15), (693, 2621440), (694, 1048576), (695, -524288), (696, -524288), (700, 1048576), (701, -2097152)] ≤ 0
    simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [one]
    rw [show x 693 = pt ⟨9,by decide⟩ from coord ⟨9,by decide⟩]
    rw [show x 694 = pt ⟨10,by decide⟩ from coord ⟨10,by decide⟩]
    rw [show x 695 = pt ⟨11,by decide⟩ from coord ⟨11,by decide⟩]
    rw [show x 696 = pt ⟨12,by decide⟩ from coord ⟨12,by decide⟩]
    rw [show x 700 = pt ⟨16,by decide⟩ from coord ⟨16,by decide⟩]
    rw [show x 701 = pt ⟨17,by decide⟩ from coord ⟨17,by decide⟩]
    have sat := ub _ (pick_6_0 r v q)
    norm_num [RowSatLe, evalRow, p0, BASE_DEN, N, List.sum_cons] at sat ⊢
    linarith only [sat]
  · change eval x [(0, 10485745), (694, -2097152), (695, -1048576), (696, 1048576), (697, 10485760), (700, 8388608), (701, 4194304), (732, -4194304)] ≤ 0
    simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [one]
    rw [show x 694 = pt ⟨10,by decide⟩ from coord ⟨10,by decide⟩]
    rw [show x 695 = pt ⟨11,by decide⟩ from coord ⟨11,by decide⟩]
    rw [show x 696 = pt ⟨12,by decide⟩ from coord ⟨12,by decide⟩]
    rw [show x 697 = pt ⟨13,by decide⟩ from coord ⟨13,by decide⟩]
    rw [show x 700 = pt ⟨16,by decide⟩ from coord ⟨16,by decide⟩]
    rw [show x 701 = pt ⟨17,by decide⟩ from coord ⟨17,by decide⟩]
    rw [show x 732 = pt ⟨48,by decide⟩ from coord ⟨48,by decide⟩]
    have sat := ub _ (pick_6_1 r v q)
    norm_num [RowSatLe, evalRow, p1, BASE_DEN, N, List.sum_cons] at sat ⊢
    linarith only [sat]
end ProximityPrize.SubmissionBinaryLower.BetaKernel6410.PM1Native
