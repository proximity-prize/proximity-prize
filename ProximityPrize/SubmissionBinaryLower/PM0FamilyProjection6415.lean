import ProximityPrize.SubmissionBinaryLower.PM0FamilyRows6415
import ProximityPrize.SubmissionBinaryLower.Binary6407T4Rows
import ProximityPrize.SubmissionBinaryLower.Binary6407Table4Common
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel6410.PM0Native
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

def p0 : SparseRow := ⟨[(0, 8388608), (1, 8388608), (2, 8388608), (3, 8388608)], 8388608, 8388608⟩
theorem pick_0_0 (r v : Bool) (q : Fin 3) : p0 ∈ (system ⟨r,v,q.val,0⟩).2.toList := by
  cases r <;> cases v <;> fin_cases q
  · exact member 0 rfl
  · exact member 0 rfl
  · exact member 0 rfl
  · exact member 0 rfl
  · exact member 0 rfl
  · exact member 0 rfl
  · exact member 0 rfl
  · exact member 0 rfl
  · exact member 0 rfl
  · exact member 0 rfl
  · exact member 0 rfl
  · exact member 0 rfl
def p1 : SparseRow := ⟨[(0, 8388608), (1, 8388608), (2, 8388608), (19, -8388608), (3, 8388608), (20, -8388608), (26, 8388608), (37, -8388608)], 0, 8388608⟩
theorem pick_0_1 (r v : Bool) (q : Fin 3) : p1 ∈ (system ⟨r,v,q.val,0⟩).2.toList := by
  cases r <;> cases v <;> fin_cases q
  · exact member 6 rfl
  · exact member 6 rfl
  · exact member 6 rfl
  · exact member 6 rfl
  · exact member 6 rfl
  · exact member 6 rfl
  · exact member 6 rfl
  · exact member 6 rfl
  · exact member 6 rfl
  · exact member 6 rfl
  · exact member 6 rfl
  · exact member 6 rfl
def p2 : SparseRow := ⟨[(10, 16777216), (19, 8388608), (20, 8388608), (26, -8388608), (30, 8388608), (12, -8388608)], 0, 8388608⟩
theorem pick_0_2 (r v : Bool) (q : Fin 3) : p2 ∈ (system ⟨r,v,q.val,0⟩).2.toList := by
  cases r <;> cases v <;> fin_cases q
  · exact member 8 rfl
  · exact member 8 rfl
  · exact member 8 rfl
  · exact member 8 rfl
  · exact member 8 rfl
  · exact member 8 rfl
  · exact member 8 rfl
  · exact member 8 rfl
  · exact member 8 rfl
  · exact member 8 rfl
  · exact member 8 rfl
  · exact member 8 rfl
def p3 : SparseRow := ⟨[(37, 8388608), (16, 16777216), (9, 41943040), (17, -33554432), (11, -8388608), (30, -8388608)], 0, 8388608⟩
theorem pick_0_3 (r v : Bool) (q : Fin 3) : p3 ∈ (system ⟨r,v,q.val,0⟩).2.toList := by
  cases r <;> cases v <;> fin_cases q
  · exact member 12 rfl
  · exact member 12 rfl
  · exact member 12 rfl
  · exact member 13 rfl
  · exact member 13 rfl
  · exact member 13 rfl
  · exact member 13 rfl
  · exact member 13 rfl
  · exact member 13 rfl
  · exact member 14 rfl
  · exact member 14 rfl
  · exact member 14 rfl
def p4 : SparseRow := ⟨[(18, 8388608), (1, -8388608)], 0, 8388608⟩
theorem pick_1_9 (r v : Bool) (q : Fin 3) : p4 ∈ (system ⟨r,v,q.val,1⟩).1.toList := by
  cases r <;> cases v <;> fin_cases q
  · exact member 11 rfl
  · exact member 11 rfl
  · exact member 11 rfl
  · exact member 11 rfl
  · exact member 11 rfl
  · exact member 11 rfl
  · exact member 11 rfl
  · exact member 11 rfl
  · exact member 11 rfl
  · exact member 11 rfl
  · exact member 11 rfl
  · exact member 11 rfl
def p5 : SparseRow := ⟨[(19, 8388608), (2, -8388608)], 0, 8388608⟩
theorem pick_1_10 (r v : Bool) (q : Fin 3) : p5 ∈ (system ⟨r,v,q.val,1⟩).1.toList := by
  cases r <;> cases v <;> fin_cases q
  · exact member 12 rfl
  · exact member 12 rfl
  · exact member 12 rfl
  · exact member 12 rfl
  · exact member 12 rfl
  · exact member 12 rfl
  · exact member 12 rfl
  · exact member 12 rfl
  · exact member 12 rfl
  · exact member 12 rfl
  · exact member 12 rfl
  · exact member 12 rfl
def p6 : SparseRow := ⟨[(19, 8388608), (20, 8388608), (26, 8388608), (27, -8388608), (29, 8388608), (13, -8388608)], 0, 8388608⟩
theorem pick_1_11 (r v : Bool) (q : Fin 3) : p6 ∈ (system ⟨r,v,q.val,1⟩).2.toList := by
  cases r <;> cases v <;> fin_cases q
  · exact member 7 rfl
  · exact member 7 rfl
  · exact member 7 rfl
  · exact member 7 rfl
  · exact member 7 rfl
  · exact member 7 rfl
  · exact member 7 rfl
  · exact member 7 rfl
  · exact member 7 rfl
  · exact member 7 rfl
  · exact member 7 rfl
  · exact member 7 rfl
def p7 : SparseRow := ⟨[(31, 8388608), (32, 8388608), (33, 8388608), (34, 8388608), (17, -8388608)], 0, 8388608⟩
theorem pick_1_12 (r v : Bool) (q : Fin 3) : p7 ∈ (system ⟨r,v,q.val,1⟩).1.toList := by
  cases r <;> cases v <;> fin_cases q
  · exact member 29 rfl
  · exact member 29 rfl
  · exact member 29 rfl
  · exact member 29 rfl
  · exact member 29 rfl
  · exact member 29 rfl
  · exact member 29 rfl
  · exact member 29 rfl
  · exact member 29 rfl
  · exact member 29 rfl
  · exact member 29 rfl
  · exact member 29 rfl
def p8 : SparseRow := ⟨[(1, 8388608), (18, -8388608), (2, 16777216), (19, -8388608), (3, 33554432), (20, -8388608), (4, 16777216), (16, -8388608), (13, -8388608)], 120, 8388608⟩
theorem pick_1_13 (r v : Bool) (q : Fin 3) : p8 ∈ (system ⟨r,v,q.val,1⟩).1.toList := by
  cases r <;> cases v <;> fin_cases q
  · exact member 48 rfl
  · exact member 48 rfl
  · exact member 48 rfl
  · exact member 48 rfl
  · exact member 48 rfl
  · exact member 48 rfl
  · exact member 48 rfl
  · exact member 48 rfl
  · exact member 48 rfl
  · exact member 48 rfl
  · exact member 48 rfl
  · exact member 48 rfl
def p9 : SparseRow := ⟨[(1, 8388608), (32, -8388608), (2, 16777216), (19, -8388608), (3, 33554432), (20, -8388608), (4, 16777216), (16, -8388608), (13, -8388608)], 120, 8388608⟩
theorem pick_1_14 (r v : Bool) (q : Fin 3) : p9 ∈ (system ⟨r,v,q.val,1⟩).1.toList := by
  cases r <;> cases v <;> fin_cases q
  · exact member 62 rfl
  · exact member 62 rfl
  · exact member 62 rfl
  · exact member 60 rfl
  · exact member 60 rfl
  · exact member 60 rfl
  · exact member 61 rfl
  · exact member 61 rfl
  · exact member 61 rfl
  · exact member 59 rfl
  · exact member 59 rfl
  · exact member 59 rfl
def p10 : SparseRow := ⟨[(1, 8388608), (27, 8388608), (32, -8388608), (16, -8388608), (29, -8388608)], 120, 8388608⟩
theorem pick_1_15 (r v : Bool) (q : Fin 3) : p10 ∈ (system ⟨r,v,q.val,1⟩).1.toList := by
  cases r <;> cases v <;> fin_cases q
  · exact member 63 rfl
  · exact member 63 rfl
  · exact member 63 rfl
  · exact member 61 rfl
  · exact member 61 rfl
  · exact member 61 rfl
  · exact member 62 rfl
  · exact member 62 rfl
  · exact member 62 rfl
  · exact member 60 rfl
  · exact member 60 rfl
  · exact member 60 rfl
def p11 : SparseRow := ⟨[(33, 8388608), (18, 8388608), (39, -8388608), (27, 16777216), (34, -16777216), (30, -8388608)], 120, 8388608⟩
theorem pick_1_16 (r v : Bool) (q : Fin 3) : p11 ∈ (system ⟨r,v,q.val,1⟩).1.toList := by
  cases r <;> cases v <;> fin_cases q
  · exact member 38 rfl
  · exact member 38 rfl
  · exact member 38 rfl
  · exact member 38 rfl
  · exact member 38 rfl
  · exact member 38 rfl
  · exact member 38 rfl
  · exact member 38 rfl
  · exact member 38 rfl
  · exact member 38 rfl
  · exact member 38 rfl
  · exact member 38 rfl
def p12 : SparseRow := ⟨[(0, -8388608), (1, -8388608), (18, 8388608), (26, -16777216), (2, 46137344), (19, -46137344), (3, 46137344), (20, -29360128), (27, 41943040), (34, -20971520), (39, 46137344), (29, -46137344), (16, -25165824), (31, -20971520), (17, -4194304), (4, 16777216), (11, 8388608), (30, -8388608)], 120, 8388608⟩
theorem pick_1_17 (r v : Bool) (q : Fin 3) : p12 ∈ (system ⟨r,v,q.val,1⟩).1.toList := by
  cases r <;> cases v <;> fin_cases q
  · exact member 64 rfl
  · exact member 64 rfl
  · exact member 64 rfl
  · exact member 62 rfl
  · exact member 62 rfl
  · exact member 62 rfl
  · exact member 63 rfl
  · exact member 63 rfl
  · exact member 63 rfl
  · exact member 61 rfl
  · exact member 61 rfl
  · exact member 61 rfl
theorem pick_1_18 (r v : Bool) (q : Fin 3) : p0 ∈ (system ⟨r,v,q.val,1⟩).2.toList := by
  cases r <;> cases v <;> fin_cases q
  · exact member 0 rfl
  · exact member 0 rfl
  · exact member 0 rfl
  · exact member 0 rfl
  · exact member 0 rfl
  · exact member 0 rfl
  · exact member 0 rfl
  · exact member 0 rfl
  · exact member 0 rfl
  · exact member 0 rfl
  · exact member 0 rfl
  · exact member 0 rfl
theorem pick_1_19 (r v : Bool) (q : Fin 3) : p2 ∈ (system ⟨r,v,q.val,1⟩).2.toList := by
  cases r <;> cases v <;> fin_cases q
  · exact member 8 rfl
  · exact member 8 rfl
  · exact member 8 rfl
  · exact member 8 rfl
  · exact member 8 rfl
  · exact member 8 rfl
  · exact member 8 rfl
  · exact member 8 rfl
  · exact member 8 rfl
  · exact member 8 rfl
  · exact member 8 rfl
  · exact member 8 rfl
theorem pick_2_8 (r v : Bool) (q : Fin 3) : p6 ∈ (system ⟨r,v,q.val,2⟩).2.toList := by
  cases r <;> cases v <;> fin_cases q
  · exact member 7 rfl
  · exact member 7 rfl
  · exact member 7 rfl
  · exact member 7 rfl
  · exact member 7 rfl
  · exact member 7 rfl
  · exact member 7 rfl
  · exact member 7 rfl
  · exact member 7 rfl
  · exact member 7 rfl
  · exact member 7 rfl
  · exact member 7 rfl
def p13 : SparseRow := ⟨[(17, 8388608), (9, -4194304)], 120, 8388608⟩
theorem pick_2_9 (r v : Bool) (q : Fin 3) : p13 ∈ (system ⟨r,v,q.val,2⟩).1.toList := by
  cases r <;> cases v <;> fin_cases q
  · exact member 28 rfl
  · exact member 28 rfl
  · exact member 28 rfl
  · exact member 28 rfl
  · exact member 28 rfl
  · exact member 28 rfl
  · exact member 28 rfl
  · exact member 28 rfl
  · exact member 28 rfl
  · exact member 28 rfl
  · exact member 28 rfl
  · exact member 28 rfl
theorem pick_2_10 (r v : Bool) (q : Fin 3) : p0 ∈ (system ⟨r,v,q.val,2⟩).2.toList := by
  cases r <;> cases v <;> fin_cases q
  · exact member 0 rfl
  · exact member 0 rfl
  · exact member 0 rfl
  · exact member 0 rfl
  · exact member 0 rfl
  · exact member 0 rfl
  · exact member 0 rfl
  · exact member 0 rfl
  · exact member 0 rfl
  · exact member 0 rfl
  · exact member 0 rfl
  · exact member 0 rfl
def p14 : SparseRow := ⟨[(0, -33554432), (1, -33554432), (18, 33554432), (26, -33554432), (2, 33554432), (19, -33554432), (3, 33554432), (27, 33554432), (39, 33554432), (29, -33554432), (16, -33554432), (17, -33554432), (4, 33554432), (11, 8388608), (12, -8388608), (10, 16777216), (13, -16777216)], -33554312, 8388608⟩
theorem pick_2_11 (r v : Bool) (q : Fin 3) : p14 ∈ (system ⟨r,v,q.val,2⟩).1.toList := by
  cases r <;> cases v <;> fin_cases q
  · exact member 67 rfl
  · exact member 67 rfl
  · exact member 67 rfl
  · exact member 65 rfl
  · exact member 65 rfl
  · exact member 65 rfl
  · exact member 66 rfl
  · exact member 66 rfl
  · exact member 66 rfl
  · exact member 64 rfl
  · exact member 64 rfl
  · exact member 64 rfl
theorem pick_3_4 (r v : Bool) (q : Fin 3) : p1 ∈ (system ⟨r,v,q.val,3⟩).2.toList := by
  cases r <;> cases v <;> fin_cases q
  · exact member 6 rfl
  · exact member 6 rfl
  · exact member 6 rfl
  · exact member 6 rfl
  · exact member 6 rfl
  · exact member 6 rfl
  · exact member 6 rfl
  · exact member 6 rfl
  · exact member 6 rfl
  · exact member 6 rfl
  · exact member 6 rfl
  · exact member 6 rfl
def p15 : SparseRow := ⟨[(26, 8388608), (25, -8388608)], 0, 8388608⟩
theorem pick_3_5 (r v : Bool) (q : Fin 3) : p15 ∈ (system ⟨r,v,q.val,3⟩).1.toList := by
  cases r <;> cases v <;> fin_cases q
  · exact member 25 rfl
  · exact member 25 rfl
  · exact member 25 rfl
  · exact member 25 rfl
  · exact member 25 rfl
  · exact member 25 rfl
  · exact member 25 rfl
  · exact member 25 rfl
  · exact member 25 rfl
  · exact member 25 rfl
  · exact member 25 rfl
  · exact member 25 rfl
theorem pick_3_6 (r v : Bool) (q : Fin 3) : p0 ∈ (system ⟨r,v,q.val,3⟩).2.toList := by
  cases r <;> cases v <;> fin_cases q
  · exact member 0 rfl
  · exact member 0 rfl
  · exact member 0 rfl
  · exact member 0 rfl
  · exact member 0 rfl
  · exact member 0 rfl
  · exact member 0 rfl
  · exact member 0 rfl
  · exact member 0 rfl
  · exact member 0 rfl
  · exact member 0 rfl
  · exact member 0 rfl
def p16 : SparseRow := ⟨[(2, 8388608), (19, -8388608), (3, 16777216), (20, -8388608), (4, 8388608), (25, 8388608), (10, -8388608)], 0, 8388608⟩
theorem pick_3_7 (r v : Bool) (q : Fin 3) : p16 ∈ (system ⟨r,v,q.val,3⟩).2.toList := by
  cases r <;> cases v <;> fin_cases q
  · exact member 3 rfl
  · exact member 3 rfl
  · exact member 3 rfl
  · exact member 3 rfl
  · exact member 3 rfl
  · exact member 3 rfl
  · exact member 3 rfl
  · exact member 3 rfl
  · exact member 3 rfl
  · exact member 3 rfl
  · exact member 3 rfl
  · exact member 3 rfl
def p17 : SparseRow := ⟨[(37, -8388608), (11, -8388608), (30, -8388608)], -8388488, 8388608⟩
theorem pick_3_8 (r v : Bool) (q : Fin 3) : p17 ∈ (system ⟨r,v,q.val,3⟩).1.toList := by
  cases r <;> cases v <;> fin_cases q
  · exact member 65 rfl
  · exact member 65 rfl
  · exact member 65 rfl
  · exact member 63 rfl
  · exact member 63 rfl
  · exact member 63 rfl
  · exact member 64 rfl
  · exact member 64 rfl
  · exact member 64 rfl
  · exact member 62 rfl
  · exact member 62 rfl
  · exact member 62 rfl
theorem pick_3_9 (r v : Bool) (q : Fin 3) : p2 ∈ (system ⟨r,v,q.val,3⟩).2.toList := by
  cases r <;> cases v <;> fin_cases q
  · exact member 8 rfl
  · exact member 8 rfl
  · exact member 8 rfl
  · exact member 8 rfl
  · exact member 8 rfl
  · exact member 8 rfl
  · exact member 8 rfl
  · exact member 8 rfl
  · exact member 8 rfl
  · exact member 8 rfl
  · exact member 8 rfl
  · exact member 8 rfl
theorem pick_4_0 (r v : Bool) (q : Fin 3) : p0 ∈ (system ⟨r,v,q.val,4⟩).2.toList := by
  cases r <;> cases v <;> fin_cases q
  · exact member 0 rfl
  · exact member 0 rfl
  · exact member 0 rfl
  · exact member 0 rfl
  · exact member 0 rfl
  · exact member 0 rfl
  · exact member 0 rfl
  · exact member 0 rfl
  · exact member 0 rfl
  · exact member 0 rfl
  · exact member 0 rfl
  · exact member 0 rfl
theorem pick_4_1 (r v : Bool) (q : Fin 3) : p1 ∈ (system ⟨r,v,q.val,4⟩).2.toList := by
  cases r <;> cases v <;> fin_cases q
  · exact member 6 rfl
  · exact member 6 rfl
  · exact member 6 rfl
  · exact member 6 rfl
  · exact member 6 rfl
  · exact member 6 rfl
  · exact member 6 rfl
  · exact member 6 rfl
  · exact member 6 rfl
  · exact member 6 rfl
  · exact member 6 rfl
  · exact member 6 rfl
theorem pick_4_2 (r v : Bool) (q : Fin 3) : p2 ∈ (system ⟨r,v,q.val,4⟩).2.toList := by
  cases r <;> cases v <;> fin_cases q
  · exact member 8 rfl
  · exact member 8 rfl
  · exact member 8 rfl
  · exact member 8 rfl
  · exact member 8 rfl
  · exact member 8 rfl
  · exact member 8 rfl
  · exact member 8 rfl
  · exact member 8 rfl
  · exact member 8 rfl
  · exact member 8 rfl
  · exact member 8 rfl
theorem pick_4_3 (r v : Bool) (q : Fin 3) : p3 ∈ (system ⟨r,v,q.val,4⟩).2.toList := by
  cases r <;> cases v <;> fin_cases q
  · exact member 12 rfl
  · exact member 12 rfl
  · exact member 12 rfl
  · exact member 13 rfl
  · exact member 13 rfl
  · exact member 13 rfl
  · exact member 13 rfl
  · exact member 13 rfl
  · exact member 13 rfl
  · exact member 14 rfl
  · exact member 14 rfl
  · exact member 14 rfl
theorem pick_5_7 (r v : Bool) (q : Fin 3) : p4 ∈ (system ⟨r,v,q.val,5⟩).1.toList := by
  cases r <;> cases v <;> fin_cases q
  · exact member 11 rfl
  · exact member 11 rfl
  · exact member 11 rfl
  · exact member 11 rfl
  · exact member 11 rfl
  · exact member 11 rfl
  · exact member 11 rfl
  · exact member 11 rfl
  · exact member 11 rfl
  · exact member 11 rfl
  · exact member 11 rfl
  · exact member 11 rfl
theorem pick_5_8 (r v : Bool) (q : Fin 3) : p5 ∈ (system ⟨r,v,q.val,5⟩).1.toList := by
  cases r <;> cases v <;> fin_cases q
  · exact member 12 rfl
  · exact member 12 rfl
  · exact member 12 rfl
  · exact member 12 rfl
  · exact member 12 rfl
  · exact member 12 rfl
  · exact member 12 rfl
  · exact member 12 rfl
  · exact member 12 rfl
  · exact member 12 rfl
  · exact member 12 rfl
  · exact member 12 rfl
def p18 : SparseRow := ⟨[(20, 8388608), (3, -8388608)], 0, 8388608⟩
theorem pick_5_9 (r v : Bool) (q : Fin 3) : p18 ∈ (system ⟨r,v,q.val,5⟩).1.toList := by
  cases r <;> cases v <;> fin_cases q
  · exact member 13 rfl
  · exact member 13 rfl
  · exact member 13 rfl
  · exact member 13 rfl
  · exact member 13 rfl
  · exact member 13 rfl
  · exact member 13 rfl
  · exact member 13 rfl
  · exact member 13 rfl
  · exact member 13 rfl
  · exact member 13 rfl
  · exact member 13 rfl
def p19 : SparseRow := ⟨[(18, 8388608), (34, 8388608), (35, -8388608)], 0, 8388608⟩
theorem pick_5_10 (r v : Bool) (q : Fin 3) : p19 ∈ (system ⟨r,v,q.val,5⟩).2.toList := by
  cases r <;> cases v <;> fin_cases q
  · exact member 4 rfl
  · exact member 4 rfl
  · exact member 4 rfl
  · exact member 4 rfl
  · exact member 4 rfl
  · exact member 4 rfl
  · exact member 4 rfl
  · exact member 4 rfl
  · exact member 4 rfl
  · exact member 4 rfl
  · exact member 4 rfl
  · exact member 4 rfl
theorem pick_5_11 (r v : Bool) (q : Fin 3) : p8 ∈ (system ⟨r,v,q.val,5⟩).1.toList := by
  cases r <;> cases v <;> fin_cases q
  · exact member 48 rfl
  · exact member 48 rfl
  · exact member 48 rfl
  · exact member 48 rfl
  · exact member 48 rfl
  · exact member 48 rfl
  · exact member 48 rfl
  · exact member 48 rfl
  · exact member 48 rfl
  · exact member 48 rfl
  · exact member 48 rfl
  · exact member 48 rfl
def p20 : SparseRow := ⟨[(9, 16777216), (17, -33554432), (44, 33554432), (32, 33554432), (34, 33554432), (33, 41943040), (0, -16777216), (1, -16777216), (18, 16777216), (3, 16777216), (4, 50331648), (36, -8388608), (35, -16777216), (11, -16777216)], 120, 8388608⟩
theorem pick_5_12 (r v : Bool) (q : Fin 3) : p20 ∈ (system ⟨r,v,q.val,5⟩).1.toList := by
  cases r <;> cases v <;> fin_cases q
  · exact member 62 rfl
  · exact member 62 rfl
  · exact member 62 rfl
  · exact member 60 rfl
  · exact member 60 rfl
  · exact member 60 rfl
  · exact member 61 rfl
  · exact member 61 rfl
  · exact member 61 rfl
  · exact member 59 rfl
  · exact member 59 rfl
  · exact member 59 rfl
theorem pick_5_13 (r v : Bool) (q : Fin 3) : p0 ∈ (system ⟨r,v,q.val,5⟩).2.toList := by
  cases r <;> cases v <;> fin_cases q
  · exact member 0 rfl
  · exact member 0 rfl
  · exact member 0 rfl
  · exact member 0 rfl
  · exact member 0 rfl
  · exact member 0 rfl
  · exact member 0 rfl
  · exact member 0 rfl
  · exact member 0 rfl
  · exact member 0 rfl
  · exact member 0 rfl
  · exact member 0 rfl
def p21 : SparseRow := ⟨[(12, 8388608), (10, -16777216), (13, 16777216), (19, -25165824), (20, -25165824), (34, 25165824), (35, -8388608), (36, -8388608)], 0, 8388608⟩
theorem pick_5_14 (r v : Bool) (q : Fin 3) : p21 ∈ (system ⟨r,v,q.val,5⟩).2.toList := by
  cases r <;> cases v <;> fin_cases q
  · exact member 9 rfl
  · exact member 9 rfl
  · exact member 9 rfl
  · exact member 9 rfl
  · exact member 9 rfl
  · exact member 9 rfl
  · exact member 9 rfl
  · exact member 9 rfl
  · exact member 9 rfl
  · exact member 9 rfl
  · exact member 9 rfl
  · exact member 9 rfl
theorem pick_6_4 (r v : Bool) (q : Fin 3) : p1 ∈ (system ⟨r,v,q.val,6⟩).2.toList := by
  cases r <;> cases v <;> fin_cases q
  · exact member 6 rfl
  · exact member 6 rfl
  · exact member 6 rfl
  · exact member 6 rfl
  · exact member 6 rfl
  · exact member 6 rfl
  · exact member 6 rfl
  · exact member 6 rfl
  · exact member 6 rfl
  · exact member 6 rfl
  · exact member 6 rfl
  · exact member 6 rfl
theorem pick_6_5 (r v : Bool) (q : Fin 3) : p15 ∈ (system ⟨r,v,q.val,6⟩).1.toList := by
  cases r <;> cases v <;> fin_cases q
  · exact member 25 rfl
  · exact member 25 rfl
  · exact member 25 rfl
  · exact member 25 rfl
  · exact member 25 rfl
  · exact member 25 rfl
  · exact member 25 rfl
  · exact member 25 rfl
  · exact member 25 rfl
  · exact member 25 rfl
  · exact member 25 rfl
  · exact member 25 rfl
theorem pick_6_6 (r v : Bool) (q : Fin 3) : p0 ∈ (system ⟨r,v,q.val,6⟩).2.toList := by
  cases r <;> cases v <;> fin_cases q
  · exact member 0 rfl
  · exact member 0 rfl
  · exact member 0 rfl
  · exact member 0 rfl
  · exact member 0 rfl
  · exact member 0 rfl
  · exact member 0 rfl
  · exact member 0 rfl
  · exact member 0 rfl
  · exact member 0 rfl
  · exact member 0 rfl
  · exact member 0 rfl
theorem pick_6_7 (r v : Bool) (q : Fin 3) : p16 ∈ (system ⟨r,v,q.val,6⟩).2.toList := by
  cases r <;> cases v <;> fin_cases q
  · exact member 3 rfl
  · exact member 3 rfl
  · exact member 3 rfl
  · exact member 3 rfl
  · exact member 3 rfl
  · exact member 3 rfl
  · exact member 3 rfl
  · exact member 3 rfl
  · exact member 3 rfl
  · exact member 3 rfl
  · exact member 3 rfl
  · exact member 3 rfl
theorem pick_6_8 (r v : Bool) (q : Fin 3) : p17 ∈ (system ⟨r,v,q.val,6⟩).1.toList := by
  cases r <;> cases v <;> fin_cases q
  · exact member 63 rfl
  · exact member 63 rfl
  · exact member 63 rfl
  · exact member 61 rfl
  · exact member 61 rfl
  · exact member 61 rfl
  · exact member 62 rfl
  · exact member 62 rfl
  · exact member 62 rfl
  · exact member 60 rfl
  · exact member 60 rfl
  · exact member 60 rfl
theorem pick_6_9 (r v : Bool) (q : Fin 3) : p2 ∈ (system ⟨r,v,q.val,6⟩).2.toList := by
  cases r <;> cases v <;> fin_cases q
  · exact member 8 rfl
  · exact member 8 rfl
  · exact member 8 rfl
  · exact member 8 rfl
  · exact member 8 rfl
  · exact member 8 rfl
  · exact member 8 rfl
  · exact member 8 rfl
  · exact member 8 rfl
  · exact member 8 rfl
  · exact member 8 rfl
  · exact member 8 rfl
theorem extra_0 (x : ℕ → ℚ) (pt : Fin 49 → ℚ) (one : x 0 = 1)
    (coord : ∀ j : Fin 49, x (676 + j.val) = pt j) (nonneg : ∀ j, 0 ≤ pt j)
    (a0 : 2097152 * pt 0 = x 665) (a1 : 2097152 * pt 1 = x 671)
    (a3 : 2097152 * pt 3 = x 666) (r v : Bool) (q : Fin 3)
    (ub : ∀ row ∈ (system ⟨r,v,q.val,0⟩).1.toList, RowSatLe pt row)
    (eq : ∀ row ∈ (system ⟨r,v,q.val,0⟩).2.toList, RowSatEq pt row)
    : Satisfies PM0TableCases.ODE0.extra x := by
  intro i hi
  change i < 4 at hi
  interval_cases i
  · change eval x [(0, 1), (676, -1), (677, -1), (678, -1), (679, -1)] ≤ 0
    simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [one]
    rw [show x 676 = pt ⟨0,by decide⟩ from coord ⟨0,by decide⟩]
    rw [show x 677 = pt ⟨1,by decide⟩ from coord ⟨1,by decide⟩]
    rw [show x 678 = pt ⟨2,by decide⟩ from coord ⟨2,by decide⟩]
    rw [show x 679 = pt ⟨3,by decide⟩ from coord ⟨3,by decide⟩]
    have sat := eq _ (pick_0_0 r v q)
    norm_num [RowSatEq, evalRow, p0, BASE_DEN, N, List.sum_cons] at sat ⊢
    linarith only [sat]
  · change eval x [(676, 1), (677, 1), (678, 1), (679, 1), (695, -1), (696, -1), (702, 1), (713, -1)] ≤ 0
    simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [show x 676 = pt ⟨0,by decide⟩ from coord ⟨0,by decide⟩]
    rw [show x 677 = pt ⟨1,by decide⟩ from coord ⟨1,by decide⟩]
    rw [show x 678 = pt ⟨2,by decide⟩ from coord ⟨2,by decide⟩]
    rw [show x 679 = pt ⟨3,by decide⟩ from coord ⟨3,by decide⟩]
    rw [show x 695 = pt ⟨19,by decide⟩ from coord ⟨19,by decide⟩]
    rw [show x 696 = pt ⟨20,by decide⟩ from coord ⟨20,by decide⟩]
    rw [show x 702 = pt ⟨26,by decide⟩ from coord ⟨26,by decide⟩]
    rw [show x 713 = pt ⟨37,by decide⟩ from coord ⟨37,by decide⟩]
    have sat := eq _ (pick_0_1 r v q)
    norm_num [RowSatEq, evalRow, p1, BASE_DEN, N, List.sum_cons] at sat ⊢
    linarith only [sat]
  · change eval x [(686, 2), (688, -1), (695, 1), (696, 1), (702, -1), (706, 1)] ≤ 0
    simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [show x 686 = pt ⟨10,by decide⟩ from coord ⟨10,by decide⟩]
    rw [show x 688 = pt ⟨12,by decide⟩ from coord ⟨12,by decide⟩]
    rw [show x 695 = pt ⟨19,by decide⟩ from coord ⟨19,by decide⟩]
    rw [show x 696 = pt ⟨20,by decide⟩ from coord ⟨20,by decide⟩]
    rw [show x 702 = pt ⟨26,by decide⟩ from coord ⟨26,by decide⟩]
    rw [show x 706 = pt ⟨30,by decide⟩ from coord ⟨30,by decide⟩]
    have sat := eq _ (pick_0_2 r v q)
    norm_num [RowSatEq, evalRow, p2, BASE_DEN, N, List.sum_cons] at sat ⊢
    linarith only [sat]
  · change eval x [(685, 5), (687, -1), (692, 2), (693, -4), (706, -1), (713, 1)] ≤ 0
    simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [show x 685 = pt ⟨9,by decide⟩ from coord ⟨9,by decide⟩]
    rw [show x 687 = pt ⟨11,by decide⟩ from coord ⟨11,by decide⟩]
    rw [show x 692 = pt ⟨16,by decide⟩ from coord ⟨16,by decide⟩]
    rw [show x 693 = pt ⟨17,by decide⟩ from coord ⟨17,by decide⟩]
    rw [show x 706 = pt ⟨30,by decide⟩ from coord ⟨30,by decide⟩]
    rw [show x 713 = pt ⟨37,by decide⟩ from coord ⟨37,by decide⟩]
    have sat := eq _ (pick_0_3 r v q)
    norm_num [RowSatEq, evalRow, p3, BASE_DEN, N, List.sum_cons] at sat ⊢
    linarith only [sat]
theorem extra_1 (x : ℕ → ℚ) (pt : Fin 49 → ℚ) (one : x 0 = 1)
    (coord : ∀ j : Fin 49, x (676 + j.val) = pt j) (nonneg : ∀ j, 0 ≤ pt j)
    (a0 : 2097152 * pt 0 = x 665) (a1 : 2097152 * pt 1 = x 671)
    (a3 : 2097152 * pt 3 = x 666) (r v : Bool) (q : Fin 3)
    (ub : ∀ row ∈ (system ⟨r,v,q.val,1⟩).1.toList, RowSatLe pt row)
    (eq : ∀ row ∈ (system ⟨r,v,q.val,1⟩).2.toList, RowSatEq pt row)
    : Satisfies PM0TableCases.ODE1.extra x := by
  intro i hi
  change i < 20 at hi
  interval_cases i
  · change eval x [(680, -1)] ≤ 0
    simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [show x 680 = pt ⟨4,by decide⟩ from coord ⟨4,by decide⟩]
    have sat := nonneg (⟨4, by decide⟩ : Fin 49)
    norm_num at * <;> linarith only [sat]
  · change eval x [(702, -1)] ≤ 0
    simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [show x 702 = pt ⟨26,by decide⟩ from coord ⟨26,by decide⟩]
    have sat := nonneg (⟨26, by decide⟩ : Fin 49)
    norm_num at * <;> linarith only [sat]
  · change eval x [(707, -1)] ≤ 0
    simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [show x 707 = pt ⟨31,by decide⟩ from coord ⟨31,by decide⟩]
    have sat := nonneg (⟨31, by decide⟩ : Fin 49)
    norm_num at * <;> linarith only [sat]
  · change eval x [(709, -1)] ≤ 0
    simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [show x 709 = pt ⟨33,by decide⟩ from coord ⟨33,by decide⟩]
    have sat := nonneg (⟨33, by decide⟩ : Fin 49)
    norm_num at * <;> linarith only [sat]
  · change eval x [(710, -1)] ≤ 0
    simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [show x 710 = pt ⟨34,by decide⟩ from coord ⟨34,by decide⟩]
    have sat := nonneg (⟨34, by decide⟩ : Fin 49)
    norm_num at * <;> linarith only [sat]
  · change eval x [(715, -1)] ≤ 0
    simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [show x 715 = pt ⟨39,by decide⟩ from coord ⟨39,by decide⟩]
    have sat := nonneg (⟨39, by decide⟩ : Fin 49)
    norm_num at * <;> linarith only [sat]
  · change eval x [(665, -1), (676, 2097152)] ≤ 0
    simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [show x 676 = pt ⟨0,by decide⟩ from coord ⟨0,by decide⟩]
    change 2097152 * pt ⟨0,by decide⟩ = x 665 at a0
    norm_num at a0 ⊢ <;> linarith only [a0]
  · change eval x [(671, -1), (677, 2097152)] ≤ 0
    simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [show x 677 = pt ⟨1,by decide⟩ from coord ⟨1,by decide⟩]
    change 2097152 * pt ⟨1,by decide⟩ = x 671 at a1
    norm_num at a1 ⊢ <;> linarith only [a1]
  · change eval x [(666, 1), (679, -2097152)] ≤ 0
    simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [show x 679 = pt ⟨3,by decide⟩ from coord ⟨3,by decide⟩]
    change 2097152 * pt ⟨3,by decide⟩ = x 666 at a3
    norm_num at a3 ⊢ <;> linarith only [a3]
  · change eval x [(677, -1), (694, 1)] ≤ 0
    simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [show x 677 = pt ⟨1,by decide⟩ from coord ⟨1,by decide⟩]
    rw [show x 694 = pt ⟨18,by decide⟩ from coord ⟨18,by decide⟩]
    have sat := ub _ (pick_1_9 r v q)
    norm_num [RowSatLe, evalRow, p4, BASE_DEN, N, List.sum_cons] at sat ⊢
    linarith only [sat]
  · change eval x [(678, -1), (695, 1)] ≤ 0
    simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [show x 678 = pt ⟨2,by decide⟩ from coord ⟨2,by decide⟩]
    rw [show x 695 = pt ⟨19,by decide⟩ from coord ⟨19,by decide⟩]
    have sat := ub _ (pick_1_10 r v q)
    norm_num [RowSatLe, evalRow, p5, BASE_DEN, N, List.sum_cons] at sat ⊢
    linarith only [sat]
  · change eval x [(689, -1), (695, 1), (696, 1), (702, 1), (703, -1), (705, 1)] ≤ 0
    simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [show x 689 = pt ⟨13,by decide⟩ from coord ⟨13,by decide⟩]
    rw [show x 695 = pt ⟨19,by decide⟩ from coord ⟨19,by decide⟩]
    rw [show x 696 = pt ⟨20,by decide⟩ from coord ⟨20,by decide⟩]
    rw [show x 702 = pt ⟨26,by decide⟩ from coord ⟨26,by decide⟩]
    rw [show x 703 = pt ⟨27,by decide⟩ from coord ⟨27,by decide⟩]
    rw [show x 705 = pt ⟨29,by decide⟩ from coord ⟨29,by decide⟩]
    have sat := eq _ (pick_1_11 r v q)
    norm_num [RowSatEq, evalRow, p6, BASE_DEN, N, List.sum_cons] at sat ⊢
    linarith only [sat]
  · change eval x [(693, -1), (707, 1), (708, 1), (709, 1), (710, 1)] ≤ 0
    simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [show x 693 = pt ⟨17,by decide⟩ from coord ⟨17,by decide⟩]
    rw [show x 707 = pt ⟨31,by decide⟩ from coord ⟨31,by decide⟩]
    rw [show x 708 = pt ⟨32,by decide⟩ from coord ⟨32,by decide⟩]
    rw [show x 709 = pt ⟨33,by decide⟩ from coord ⟨33,by decide⟩]
    rw [show x 710 = pt ⟨34,by decide⟩ from coord ⟨34,by decide⟩]
    have sat := ub _ (pick_1_12 r v q)
    norm_num [RowSatLe, evalRow, p7, BASE_DEN, N, List.sum_cons] at sat ⊢
    linarith only [sat]
  · change eval x [(0, -15), (677, 1048576), (678, 2097152), (679, 4194304), (680, 2097152), (689, -1048576), (692, -1048576), (694, -1048576), (695, -1048576), (696, -1048576)] ≤ 0
    simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [one]
    rw [show x 677 = pt ⟨1,by decide⟩ from coord ⟨1,by decide⟩]
    rw [show x 678 = pt ⟨2,by decide⟩ from coord ⟨2,by decide⟩]
    rw [show x 679 = pt ⟨3,by decide⟩ from coord ⟨3,by decide⟩]
    rw [show x 680 = pt ⟨4,by decide⟩ from coord ⟨4,by decide⟩]
    rw [show x 689 = pt ⟨13,by decide⟩ from coord ⟨13,by decide⟩]
    rw [show x 692 = pt ⟨16,by decide⟩ from coord ⟨16,by decide⟩]
    rw [show x 694 = pt ⟨18,by decide⟩ from coord ⟨18,by decide⟩]
    rw [show x 695 = pt ⟨19,by decide⟩ from coord ⟨19,by decide⟩]
    rw [show x 696 = pt ⟨20,by decide⟩ from coord ⟨20,by decide⟩]
    have sat := ub _ (pick_1_13 r v q)
    norm_num [RowSatLe, evalRow, p8, BASE_DEN, N, List.sum_cons] at sat ⊢
    linarith only [sat]
  · change eval x [(0, -15), (677, 1048576), (678, 2097152), (679, 4194304), (680, 2097152), (689, -1048576), (692, -1048576), (695, -1048576), (696, -1048576), (708, -1048576)] ≤ 0
    simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [one]
    rw [show x 677 = pt ⟨1,by decide⟩ from coord ⟨1,by decide⟩]
    rw [show x 678 = pt ⟨2,by decide⟩ from coord ⟨2,by decide⟩]
    rw [show x 679 = pt ⟨3,by decide⟩ from coord ⟨3,by decide⟩]
    rw [show x 680 = pt ⟨4,by decide⟩ from coord ⟨4,by decide⟩]
    rw [show x 689 = pt ⟨13,by decide⟩ from coord ⟨13,by decide⟩]
    rw [show x 692 = pt ⟨16,by decide⟩ from coord ⟨16,by decide⟩]
    rw [show x 695 = pt ⟨19,by decide⟩ from coord ⟨19,by decide⟩]
    rw [show x 696 = pt ⟨20,by decide⟩ from coord ⟨20,by decide⟩]
    rw [show x 708 = pt ⟨32,by decide⟩ from coord ⟨32,by decide⟩]
    have sat := ub _ (pick_1_14 r v q)
    norm_num [RowSatLe, evalRow, p9, BASE_DEN, N, List.sum_cons] at sat ⊢
    linarith only [sat]
  · change eval x [(0, -15), (677, 1048576), (692, -1048576), (703, 1048576), (705, -1048576), (708, -1048576)] ≤ 0
    simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [one]
    rw [show x 677 = pt ⟨1,by decide⟩ from coord ⟨1,by decide⟩]
    rw [show x 692 = pt ⟨16,by decide⟩ from coord ⟨16,by decide⟩]
    rw [show x 703 = pt ⟨27,by decide⟩ from coord ⟨27,by decide⟩]
    rw [show x 705 = pt ⟨29,by decide⟩ from coord ⟨29,by decide⟩]
    rw [show x 708 = pt ⟨32,by decide⟩ from coord ⟨32,by decide⟩]
    have sat := ub _ (pick_1_15 r v q)
    norm_num [RowSatLe, evalRow, p10, BASE_DEN, N, List.sum_cons] at sat ⊢
    linarith only [sat]
  · change eval x [(0, -15), (694, 1048576), (703, 2097152), (706, -1048576), (709, 1048576), (710, -2097152), (715, -1048576)] ≤ 0
    simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [one]
    rw [show x 694 = pt ⟨18,by decide⟩ from coord ⟨18,by decide⟩]
    rw [show x 703 = pt ⟨27,by decide⟩ from coord ⟨27,by decide⟩]
    rw [show x 706 = pt ⟨30,by decide⟩ from coord ⟨30,by decide⟩]
    rw [show x 709 = pt ⟨33,by decide⟩ from coord ⟨33,by decide⟩]
    rw [show x 710 = pt ⟨34,by decide⟩ from coord ⟨34,by decide⟩]
    rw [show x 715 = pt ⟨39,by decide⟩ from coord ⟨39,by decide⟩]
    have sat := ub _ (pick_1_16 r v q)
    norm_num [RowSatLe, evalRow, p11, BASE_DEN, N, List.sum_cons] at sat ⊢
    linarith only [sat]
  · change eval x [(0, -15), (676, -1048576), (677, -1048576), (678, 5767168), (679, 5767168), (680, 2097152), (687, 1048576), (692, -3145728), (693, -524288), (694, 1048576), (695, -5767168), (696, -3670016), (702, -2097152), (703, 5242880), (705, -5767168), (706, -1048576), (707, -2621440), (710, -2621440), (715, 5767168)] ≤ 0
    simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [one]
    rw [show x 676 = pt ⟨0,by decide⟩ from coord ⟨0,by decide⟩]
    rw [show x 677 = pt ⟨1,by decide⟩ from coord ⟨1,by decide⟩]
    rw [show x 678 = pt ⟨2,by decide⟩ from coord ⟨2,by decide⟩]
    rw [show x 679 = pt ⟨3,by decide⟩ from coord ⟨3,by decide⟩]
    rw [show x 680 = pt ⟨4,by decide⟩ from coord ⟨4,by decide⟩]
    rw [show x 687 = pt ⟨11,by decide⟩ from coord ⟨11,by decide⟩]
    rw [show x 692 = pt ⟨16,by decide⟩ from coord ⟨16,by decide⟩]
    rw [show x 693 = pt ⟨17,by decide⟩ from coord ⟨17,by decide⟩]
    rw [show x 694 = pt ⟨18,by decide⟩ from coord ⟨18,by decide⟩]
    rw [show x 695 = pt ⟨19,by decide⟩ from coord ⟨19,by decide⟩]
    rw [show x 696 = pt ⟨20,by decide⟩ from coord ⟨20,by decide⟩]
    rw [show x 702 = pt ⟨26,by decide⟩ from coord ⟨26,by decide⟩]
    rw [show x 703 = pt ⟨27,by decide⟩ from coord ⟨27,by decide⟩]
    rw [show x 705 = pt ⟨29,by decide⟩ from coord ⟨29,by decide⟩]
    rw [show x 706 = pt ⟨30,by decide⟩ from coord ⟨30,by decide⟩]
    rw [show x 707 = pt ⟨31,by decide⟩ from coord ⟨31,by decide⟩]
    rw [show x 710 = pt ⟨34,by decide⟩ from coord ⟨34,by decide⟩]
    rw [show x 715 = pt ⟨39,by decide⟩ from coord ⟨39,by decide⟩]
    have sat := ub _ (pick_1_17 r v q)
    norm_num [RowSatLe, evalRow, p12, BASE_DEN, N, List.sum_cons] at sat ⊢
    linarith only [sat]
  · change eval x [(0, 1), (676, -1), (677, -1), (678, -1), (679, -1)] ≤ 0
    simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [one]
    rw [show x 676 = pt ⟨0,by decide⟩ from coord ⟨0,by decide⟩]
    rw [show x 677 = pt ⟨1,by decide⟩ from coord ⟨1,by decide⟩]
    rw [show x 678 = pt ⟨2,by decide⟩ from coord ⟨2,by decide⟩]
    rw [show x 679 = pt ⟨3,by decide⟩ from coord ⟨3,by decide⟩]
    have sat := eq _ (pick_1_18 r v q)
    norm_num [RowSatEq, evalRow, p0, BASE_DEN, N, List.sum_cons] at sat ⊢
    linarith only [sat]
  · change eval x [(686, 2), (688, -1), (695, 1), (696, 1), (702, -1), (706, 1)] ≤ 0
    simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [show x 686 = pt ⟨10,by decide⟩ from coord ⟨10,by decide⟩]
    rw [show x 688 = pt ⟨12,by decide⟩ from coord ⟨12,by decide⟩]
    rw [show x 695 = pt ⟨19,by decide⟩ from coord ⟨19,by decide⟩]
    rw [show x 696 = pt ⟨20,by decide⟩ from coord ⟨20,by decide⟩]
    rw [show x 702 = pt ⟨26,by decide⟩ from coord ⟨26,by decide⟩]
    rw [show x 706 = pt ⟨30,by decide⟩ from coord ⟨30,by decide⟩]
    have sat := eq _ (pick_1_19 r v q)
    norm_num [RowSatEq, evalRow, p2, BASE_DEN, N, List.sum_cons] at sat ⊢
    linarith only [sat]
theorem extra_2 (x : ℕ → ℚ) (pt : Fin 49 → ℚ) (one : x 0 = 1)
    (coord : ∀ j : Fin 49, x (676 + j.val) = pt j) (nonneg : ∀ j, 0 ≤ pt j)
    (a0 : 2097152 * pt 0 = x 665) (a1 : 2097152 * pt 1 = x 671)
    (a3 : 2097152 * pt 3 = x 666) (r v : Bool) (q : Fin 3)
    (ub : ∀ row ∈ (system ⟨r,v,q.val,2⟩).1.toList, RowSatLe pt row)
    (eq : ∀ row ∈ (system ⟨r,v,q.val,2⟩).2.toList, RowSatEq pt row)
    : Satisfies PM0TableCases.ODE2.extra x := by
  intro i hi
  change i < 12 at hi
  interval_cases i
  · change eval x [(680, -1)] ≤ 0
    simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [show x 680 = pt ⟨4,by decide⟩ from coord ⟨4,by decide⟩]
    have sat := nonneg (⟨4, by decide⟩ : Fin 49)
    norm_num at * <;> linarith only [sat]
  · change eval x [(686, -1)] ≤ 0
    simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [show x 686 = pt ⟨10,by decide⟩ from coord ⟨10,by decide⟩]
    have sat := nonneg (⟨10, by decide⟩ : Fin 49)
    norm_num at * <;> linarith only [sat]
  · change eval x [(692, -1)] ≤ 0
    simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [show x 692 = pt ⟨16,by decide⟩ from coord ⟨16,by decide⟩]
    have sat := nonneg (⟨16, by decide⟩ : Fin 49)
    norm_num at * <;> linarith only [sat]
  · change eval x [(694, -1)] ≤ 0
    simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [show x 694 = pt ⟨18,by decide⟩ from coord ⟨18,by decide⟩]
    have sat := nonneg (⟨18, by decide⟩ : Fin 49)
    norm_num at * <;> linarith only [sat]
  · change eval x [(696, -1)] ≤ 0
    simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [show x 696 = pt ⟨20,by decide⟩ from coord ⟨20,by decide⟩]
    have sat := nonneg (⟨20, by decide⟩ : Fin 49)
    norm_num at * <;> linarith only [sat]
  · change eval x [(715, -1)] ≤ 0
    simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [show x 715 = pt ⟨39,by decide⟩ from coord ⟨39,by decide⟩]
    have sat := nonneg (⟨39, by decide⟩ : Fin 49)
    norm_num at * <;> linarith only [sat]
  · change eval x [(665, -1), (676, 2097152)] ≤ 0
    simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [show x 676 = pt ⟨0,by decide⟩ from coord ⟨0,by decide⟩]
    change 2097152 * pt ⟨0,by decide⟩ = x 665 at a0
    norm_num at a0 ⊢ <;> linarith only [a0]
  · change eval x [(671, -1), (677, 2097152)] ≤ 0
    simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [show x 677 = pt ⟨1,by decide⟩ from coord ⟨1,by decide⟩]
    change 2097152 * pt ⟨1,by decide⟩ = x 671 at a1
    norm_num at a1 ⊢ <;> linarith only [a1]
  · change eval x [(689, -1), (695, 1), (696, 1), (702, 1), (703, -1), (705, 1)] ≤ 0
    simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [show x 689 = pt ⟨13,by decide⟩ from coord ⟨13,by decide⟩]
    rw [show x 695 = pt ⟨19,by decide⟩ from coord ⟨19,by decide⟩]
    rw [show x 696 = pt ⟨20,by decide⟩ from coord ⟨20,by decide⟩]
    rw [show x 702 = pt ⟨26,by decide⟩ from coord ⟨26,by decide⟩]
    rw [show x 703 = pt ⟨27,by decide⟩ from coord ⟨27,by decide⟩]
    rw [show x 705 = pt ⟨29,by decide⟩ from coord ⟨29,by decide⟩]
    have sat := eq _ (pick_2_8 r v q)
    norm_num [RowSatEq, evalRow, p6, BASE_DEN, N, List.sum_cons] at sat ⊢
    linarith only [sat]
  · change eval x [(0, -15), (685, -524288), (693, 1048576)] ≤ 0
    simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [one]
    rw [show x 685 = pt ⟨9,by decide⟩ from coord ⟨9,by decide⟩]
    rw [show x 693 = pt ⟨17,by decide⟩ from coord ⟨17,by decide⟩]
    have sat := ub _ (pick_2_9 r v q)
    norm_num [RowSatLe, evalRow, p13, BASE_DEN, N, List.sum_cons] at sat ⊢
    linarith only [sat]
  · change eval x [(0, 1), (676, -1), (677, -1), (678, -1), (679, -1)] ≤ 0
    simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [one]
    rw [show x 676 = pt ⟨0,by decide⟩ from coord ⟨0,by decide⟩]
    rw [show x 677 = pt ⟨1,by decide⟩ from coord ⟨1,by decide⟩]
    rw [show x 678 = pt ⟨2,by decide⟩ from coord ⟨2,by decide⟩]
    rw [show x 679 = pt ⟨3,by decide⟩ from coord ⟨3,by decide⟩]
    have sat := eq _ (pick_2_10 r v q)
    norm_num [RowSatEq, evalRow, p0, BASE_DEN, N, List.sum_cons] at sat ⊢
    linarith only [sat]
  · change eval x [(0, 4194289), (676, -4194304), (677, -4194304), (678, 4194304), (679, 4194304), (680, 4194304), (686, 2097152), (687, 1048576), (688, -1048576), (689, -2097152), (692, -4194304), (693, -4194304), (694, 4194304), (695, -4194304), (702, -4194304), (703, 4194304), (705, -4194304), (715, 4194304)] ≤ 0
    simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [one]
    rw [show x 676 = pt ⟨0,by decide⟩ from coord ⟨0,by decide⟩]
    rw [show x 677 = pt ⟨1,by decide⟩ from coord ⟨1,by decide⟩]
    rw [show x 678 = pt ⟨2,by decide⟩ from coord ⟨2,by decide⟩]
    rw [show x 679 = pt ⟨3,by decide⟩ from coord ⟨3,by decide⟩]
    rw [show x 680 = pt ⟨4,by decide⟩ from coord ⟨4,by decide⟩]
    rw [show x 686 = pt ⟨10,by decide⟩ from coord ⟨10,by decide⟩]
    rw [show x 687 = pt ⟨11,by decide⟩ from coord ⟨11,by decide⟩]
    rw [show x 688 = pt ⟨12,by decide⟩ from coord ⟨12,by decide⟩]
    rw [show x 689 = pt ⟨13,by decide⟩ from coord ⟨13,by decide⟩]
    rw [show x 692 = pt ⟨16,by decide⟩ from coord ⟨16,by decide⟩]
    rw [show x 693 = pt ⟨17,by decide⟩ from coord ⟨17,by decide⟩]
    rw [show x 694 = pt ⟨18,by decide⟩ from coord ⟨18,by decide⟩]
    rw [show x 695 = pt ⟨19,by decide⟩ from coord ⟨19,by decide⟩]
    rw [show x 702 = pt ⟨26,by decide⟩ from coord ⟨26,by decide⟩]
    rw [show x 703 = pt ⟨27,by decide⟩ from coord ⟨27,by decide⟩]
    rw [show x 705 = pt ⟨29,by decide⟩ from coord ⟨29,by decide⟩]
    rw [show x 715 = pt ⟨39,by decide⟩ from coord ⟨39,by decide⟩]
    have sat := ub _ (pick_2_11 r v q)
    norm_num [RowSatLe, evalRow, p14, BASE_DEN, N, List.sum_cons] at sat ⊢
    linarith only [sat]
theorem extra_3 (x : ℕ → ℚ) (pt : Fin 49 → ℚ) (one : x 0 = 1)
    (coord : ∀ j : Fin 49, x (676 + j.val) = pt j) (nonneg : ∀ j, 0 ≤ pt j)
    (a0 : 2097152 * pt 0 = x 665) (a1 : 2097152 * pt 1 = x 671)
    (a3 : 2097152 * pt 3 = x 666) (r v : Bool) (q : Fin 3)
    (ub : ∀ row ∈ (system ⟨r,v,q.val,3⟩).1.toList, RowSatLe pt row)
    (eq : ∀ row ∈ (system ⟨r,v,q.val,3⟩).2.toList, RowSatEq pt row)
    : Satisfies PM0TableCases.ODE3.extra x := by
  intro i hi
  change i < 10 at hi
  interval_cases i
  · change eval x [(679, -1)] ≤ 0
    simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [show x 679 = pt ⟨3,by decide⟩ from coord ⟨3,by decide⟩]
    have sat := nonneg (⟨3, by decide⟩ : Fin 49)
    norm_num at * <;> linarith only [sat]
  · change eval x [(680, -1)] ≤ 0
    simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [show x 680 = pt ⟨4,by decide⟩ from coord ⟨4,by decide⟩]
    have sat := nonneg (⟨4, by decide⟩ : Fin 49)
    norm_num at * <;> linarith only [sat]
  · change eval x [(665, -1), (676, 2097152)] ≤ 0
    simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [show x 676 = pt ⟨0,by decide⟩ from coord ⟨0,by decide⟩]
    change 2097152 * pt ⟨0,by decide⟩ = x 665 at a0
    norm_num at a0 ⊢ <;> linarith only [a0]
  · change eval x [(671, -1), (677, 2097152)] ≤ 0
    simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [show x 677 = pt ⟨1,by decide⟩ from coord ⟨1,by decide⟩]
    change 2097152 * pt ⟨1,by decide⟩ = x 671 at a1
    norm_num at a1 ⊢ <;> linarith only [a1]
  · change eval x [(676, -1), (677, -1), (678, -1), (679, -1), (695, 1), (696, 1), (702, -1), (713, 1)] ≤ 0
    simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [show x 676 = pt ⟨0,by decide⟩ from coord ⟨0,by decide⟩]
    rw [show x 677 = pt ⟨1,by decide⟩ from coord ⟨1,by decide⟩]
    rw [show x 678 = pt ⟨2,by decide⟩ from coord ⟨2,by decide⟩]
    rw [show x 679 = pt ⟨3,by decide⟩ from coord ⟨3,by decide⟩]
    rw [show x 695 = pt ⟨19,by decide⟩ from coord ⟨19,by decide⟩]
    rw [show x 696 = pt ⟨20,by decide⟩ from coord ⟨20,by decide⟩]
    rw [show x 702 = pt ⟨26,by decide⟩ from coord ⟨26,by decide⟩]
    rw [show x 713 = pt ⟨37,by decide⟩ from coord ⟨37,by decide⟩]
    have sat := eq _ (pick_3_4 r v q)
    norm_num [RowSatEq, evalRow, p1, BASE_DEN, N, List.sum_cons] at sat ⊢
    linarith only [sat]
  · change eval x [(701, -1), (702, 1)] ≤ 0
    simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [show x 701 = pt ⟨25,by decide⟩ from coord ⟨25,by decide⟩]
    rw [show x 702 = pt ⟨26,by decide⟩ from coord ⟨26,by decide⟩]
    have sat := ub _ (pick_3_5 r v q)
    norm_num [RowSatLe, evalRow, p15, BASE_DEN, N, List.sum_cons] at sat ⊢
    linarith only [sat]
  · change eval x [(0, 1), (676, -1), (677, -1), (678, -1), (679, -1)] ≤ 0
    simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [one]
    rw [show x 676 = pt ⟨0,by decide⟩ from coord ⟨0,by decide⟩]
    rw [show x 677 = pt ⟨1,by decide⟩ from coord ⟨1,by decide⟩]
    rw [show x 678 = pt ⟨2,by decide⟩ from coord ⟨2,by decide⟩]
    rw [show x 679 = pt ⟨3,by decide⟩ from coord ⟨3,by decide⟩]
    have sat := eq _ (pick_3_6 r v q)
    norm_num [RowSatEq, evalRow, p0, BASE_DEN, N, List.sum_cons] at sat ⊢
    linarith only [sat]
  · change eval x [(678, 1), (679, 2), (680, 1), (686, -1), (695, -1), (696, -1), (701, 1)] ≤ 0
    simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [show x 678 = pt ⟨2,by decide⟩ from coord ⟨2,by decide⟩]
    rw [show x 679 = pt ⟨3,by decide⟩ from coord ⟨3,by decide⟩]
    rw [show x 680 = pt ⟨4,by decide⟩ from coord ⟨4,by decide⟩]
    rw [show x 686 = pt ⟨10,by decide⟩ from coord ⟨10,by decide⟩]
    rw [show x 695 = pt ⟨19,by decide⟩ from coord ⟨19,by decide⟩]
    rw [show x 696 = pt ⟨20,by decide⟩ from coord ⟨20,by decide⟩]
    rw [show x 701 = pt ⟨25,by decide⟩ from coord ⟨25,by decide⟩]
    have sat := eq _ (pick_3_7 r v q)
    norm_num [RowSatEq, evalRow, p16, BASE_DEN, N, List.sum_cons] at sat ⊢
    linarith only [sat]
  · change eval x [(0, 1048561), (687, -1048576), (706, -1048576), (713, -1048576)] ≤ 0
    simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [one]
    rw [show x 687 = pt ⟨11,by decide⟩ from coord ⟨11,by decide⟩]
    rw [show x 706 = pt ⟨30,by decide⟩ from coord ⟨30,by decide⟩]
    rw [show x 713 = pt ⟨37,by decide⟩ from coord ⟨37,by decide⟩]
    have sat := ub _ (pick_3_8 r v q)
    norm_num [RowSatLe, evalRow, p17, BASE_DEN, N, List.sum_cons] at sat ⊢
    linarith only [sat]
  · change eval x [(686, 2), (688, -1), (695, 1), (696, 1), (702, -1), (706, 1)] ≤ 0
    simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [show x 686 = pt ⟨10,by decide⟩ from coord ⟨10,by decide⟩]
    rw [show x 688 = pt ⟨12,by decide⟩ from coord ⟨12,by decide⟩]
    rw [show x 695 = pt ⟨19,by decide⟩ from coord ⟨19,by decide⟩]
    rw [show x 696 = pt ⟨20,by decide⟩ from coord ⟨20,by decide⟩]
    rw [show x 702 = pt ⟨26,by decide⟩ from coord ⟨26,by decide⟩]
    rw [show x 706 = pt ⟨30,by decide⟩ from coord ⟨30,by decide⟩]
    have sat := eq _ (pick_3_9 r v q)
    norm_num [RowSatEq, evalRow, p2, BASE_DEN, N, List.sum_cons] at sat ⊢
    linarith only [sat]
theorem extra_4 (x : ℕ → ℚ) (pt : Fin 49 → ℚ) (one : x 0 = 1)
    (coord : ∀ j : Fin 49, x (676 + j.val) = pt j) (nonneg : ∀ j, 0 ≤ pt j)
    (a0 : 2097152 * pt 0 = x 665) (a1 : 2097152 * pt 1 = x 671)
    (a3 : 2097152 * pt 3 = x 666) (r v : Bool) (q : Fin 3)
    (ub : ∀ row ∈ (system ⟨r,v,q.val,4⟩).1.toList, RowSatLe pt row)
    (eq : ∀ row ∈ (system ⟨r,v,q.val,4⟩).2.toList, RowSatEq pt row)
    : Satisfies PM0TableCases.ODE4.extra x := by
  intro i hi
  change i < 4 at hi
  interval_cases i
  · change eval x [(0, 1), (676, -1), (677, -1), (678, -1), (679, -1)] ≤ 0
    simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [one]
    rw [show x 676 = pt ⟨0,by decide⟩ from coord ⟨0,by decide⟩]
    rw [show x 677 = pt ⟨1,by decide⟩ from coord ⟨1,by decide⟩]
    rw [show x 678 = pt ⟨2,by decide⟩ from coord ⟨2,by decide⟩]
    rw [show x 679 = pt ⟨3,by decide⟩ from coord ⟨3,by decide⟩]
    have sat := eq _ (pick_4_0 r v q)
    norm_num [RowSatEq, evalRow, p0, BASE_DEN, N, List.sum_cons] at sat ⊢
    linarith only [sat]
  · change eval x [(676, 1), (677, 1), (678, 1), (679, 1), (695, -1), (696, -1), (702, 1), (713, -1)] ≤ 0
    simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [show x 676 = pt ⟨0,by decide⟩ from coord ⟨0,by decide⟩]
    rw [show x 677 = pt ⟨1,by decide⟩ from coord ⟨1,by decide⟩]
    rw [show x 678 = pt ⟨2,by decide⟩ from coord ⟨2,by decide⟩]
    rw [show x 679 = pt ⟨3,by decide⟩ from coord ⟨3,by decide⟩]
    rw [show x 695 = pt ⟨19,by decide⟩ from coord ⟨19,by decide⟩]
    rw [show x 696 = pt ⟨20,by decide⟩ from coord ⟨20,by decide⟩]
    rw [show x 702 = pt ⟨26,by decide⟩ from coord ⟨26,by decide⟩]
    rw [show x 713 = pt ⟨37,by decide⟩ from coord ⟨37,by decide⟩]
    have sat := eq _ (pick_4_1 r v q)
    norm_num [RowSatEq, evalRow, p1, BASE_DEN, N, List.sum_cons] at sat ⊢
    linarith only [sat]
  · change eval x [(686, 2), (688, -1), (695, 1), (696, 1), (702, -1), (706, 1)] ≤ 0
    simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [show x 686 = pt ⟨10,by decide⟩ from coord ⟨10,by decide⟩]
    rw [show x 688 = pt ⟨12,by decide⟩ from coord ⟨12,by decide⟩]
    rw [show x 695 = pt ⟨19,by decide⟩ from coord ⟨19,by decide⟩]
    rw [show x 696 = pt ⟨20,by decide⟩ from coord ⟨20,by decide⟩]
    rw [show x 702 = pt ⟨26,by decide⟩ from coord ⟨26,by decide⟩]
    rw [show x 706 = pt ⟨30,by decide⟩ from coord ⟨30,by decide⟩]
    have sat := eq _ (pick_4_2 r v q)
    norm_num [RowSatEq, evalRow, p2, BASE_DEN, N, List.sum_cons] at sat ⊢
    linarith only [sat]
  · change eval x [(685, 5), (687, -1), (692, 2), (693, -4), (706, -1), (713, 1)] ≤ 0
    simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [show x 685 = pt ⟨9,by decide⟩ from coord ⟨9,by decide⟩]
    rw [show x 687 = pt ⟨11,by decide⟩ from coord ⟨11,by decide⟩]
    rw [show x 692 = pt ⟨16,by decide⟩ from coord ⟨16,by decide⟩]
    rw [show x 693 = pt ⟨17,by decide⟩ from coord ⟨17,by decide⟩]
    rw [show x 706 = pt ⟨30,by decide⟩ from coord ⟨30,by decide⟩]
    rw [show x 713 = pt ⟨37,by decide⟩ from coord ⟨37,by decide⟩]
    have sat := eq _ (pick_4_3 r v q)
    norm_num [RowSatEq, evalRow, p3, BASE_DEN, N, List.sum_cons] at sat ⊢
    linarith only [sat]
theorem extra_5 (x : ℕ → ℚ) (pt : Fin 49 → ℚ) (one : x 0 = 1)
    (coord : ∀ j : Fin 49, x (676 + j.val) = pt j) (nonneg : ∀ j, 0 ≤ pt j)
    (a0 : 2097152 * pt 0 = x 665) (a1 : 2097152 * pt 1 = x 671)
    (a3 : 2097152 * pt 3 = x 666) (r v : Bool) (q : Fin 3)
    (ub : ∀ row ∈ (system ⟨r,v,q.val,5⟩).1.toList, RowSatLe pt row)
    (eq : ∀ row ∈ (system ⟨r,v,q.val,5⟩).2.toList, RowSatEq pt row)
    : Satisfies PM0TableCases.ODE5.extra x := by
  intro i hi
  change i < 15 at hi
  interval_cases i
  · change eval x [(680, -1)] ≤ 0
    simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [show x 680 = pt ⟨4,by decide⟩ from coord ⟨4,by decide⟩]
    have sat := nonneg (⟨4, by decide⟩ : Fin 49)
    norm_num at * <;> linarith only [sat]
  · change eval x [(708, -1)] ≤ 0
    simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [show x 708 = pt ⟨32,by decide⟩ from coord ⟨32,by decide⟩]
    have sat := nonneg (⟨32, by decide⟩ : Fin 49)
    norm_num at * <;> linarith only [sat]
  · change eval x [(709, -1)] ≤ 0
    simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [show x 709 = pt ⟨33,by decide⟩ from coord ⟨33,by decide⟩]
    have sat := nonneg (⟨33, by decide⟩ : Fin 49)
    norm_num at * <;> linarith only [sat]
  · change eval x [(720, -1)] ≤ 0
    simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [show x 720 = pt ⟨44,by decide⟩ from coord ⟨44,by decide⟩]
    have sat := nonneg (⟨44, by decide⟩ : Fin 49)
    norm_num at * <;> linarith only [sat]
  · change eval x [(665, -1), (676, 2097152)] ≤ 0
    simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [show x 676 = pt ⟨0,by decide⟩ from coord ⟨0,by decide⟩]
    change 2097152 * pt ⟨0,by decide⟩ = x 665 at a0
    norm_num at a0 ⊢ <;> linarith only [a0]
  · change eval x [(671, -1), (677, 2097152)] ≤ 0
    simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [show x 677 = pt ⟨1,by decide⟩ from coord ⟨1,by decide⟩]
    change 2097152 * pt ⟨1,by decide⟩ = x 671 at a1
    norm_num at a1 ⊢ <;> linarith only [a1]
  · change eval x [(666, 1), (679, -2097152)] ≤ 0
    simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [show x 679 = pt ⟨3,by decide⟩ from coord ⟨3,by decide⟩]
    change 2097152 * pt ⟨3,by decide⟩ = x 666 at a3
    norm_num at a3 ⊢ <;> linarith only [a3]
  · change eval x [(677, -1), (694, 1)] ≤ 0
    simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [show x 677 = pt ⟨1,by decide⟩ from coord ⟨1,by decide⟩]
    rw [show x 694 = pt ⟨18,by decide⟩ from coord ⟨18,by decide⟩]
    have sat := ub _ (pick_5_7 r v q)
    norm_num [RowSatLe, evalRow, p4, BASE_DEN, N, List.sum_cons] at sat ⊢
    linarith only [sat]
  · change eval x [(678, -1), (695, 1)] ≤ 0
    simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [show x 678 = pt ⟨2,by decide⟩ from coord ⟨2,by decide⟩]
    rw [show x 695 = pt ⟨19,by decide⟩ from coord ⟨19,by decide⟩]
    have sat := ub _ (pick_5_8 r v q)
    norm_num [RowSatLe, evalRow, p5, BASE_DEN, N, List.sum_cons] at sat ⊢
    linarith only [sat]
  · change eval x [(679, -1), (696, 1)] ≤ 0
    simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [show x 679 = pt ⟨3,by decide⟩ from coord ⟨3,by decide⟩]
    rw [show x 696 = pt ⟨20,by decide⟩ from coord ⟨20,by decide⟩]
    have sat := ub _ (pick_5_9 r v q)
    norm_num [RowSatLe, evalRow, p18, BASE_DEN, N, List.sum_cons] at sat ⊢
    linarith only [sat]
  · change eval x [(694, -1), (710, -1), (711, 1)] ≤ 0
    simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [show x 694 = pt ⟨18,by decide⟩ from coord ⟨18,by decide⟩]
    rw [show x 710 = pt ⟨34,by decide⟩ from coord ⟨34,by decide⟩]
    rw [show x 711 = pt ⟨35,by decide⟩ from coord ⟨35,by decide⟩]
    have sat := eq _ (pick_5_10 r v q)
    norm_num [RowSatEq, evalRow, p19, BASE_DEN, N, List.sum_cons] at sat ⊢
    linarith only [sat]
  · change eval x [(0, -15), (677, 1048576), (678, 2097152), (679, 4194304), (680, 2097152), (689, -1048576), (692, -1048576), (694, -1048576), (695, -1048576), (696, -1048576)] ≤ 0
    simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [one]
    rw [show x 677 = pt ⟨1,by decide⟩ from coord ⟨1,by decide⟩]
    rw [show x 678 = pt ⟨2,by decide⟩ from coord ⟨2,by decide⟩]
    rw [show x 679 = pt ⟨3,by decide⟩ from coord ⟨3,by decide⟩]
    rw [show x 680 = pt ⟨4,by decide⟩ from coord ⟨4,by decide⟩]
    rw [show x 689 = pt ⟨13,by decide⟩ from coord ⟨13,by decide⟩]
    rw [show x 692 = pt ⟨16,by decide⟩ from coord ⟨16,by decide⟩]
    rw [show x 694 = pt ⟨18,by decide⟩ from coord ⟨18,by decide⟩]
    rw [show x 695 = pt ⟨19,by decide⟩ from coord ⟨19,by decide⟩]
    rw [show x 696 = pt ⟨20,by decide⟩ from coord ⟨20,by decide⟩]
    have sat := ub _ (pick_5_11 r v q)
    norm_num [RowSatLe, evalRow, p8, BASE_DEN, N, List.sum_cons] at sat ⊢
    linarith only [sat]
  · change eval x [(0, -15), (676, -2097152), (677, -2097152), (679, 2097152), (680, 6291456), (685, 2097152), (687, -2097152), (693, -4194304), (694, 2097152), (708, 4194304), (709, 5242880), (710, 4194304), (711, -2097152), (712, -1048576), (720, 4194304)] ≤ 0
    simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [one]
    rw [show x 676 = pt ⟨0,by decide⟩ from coord ⟨0,by decide⟩]
    rw [show x 677 = pt ⟨1,by decide⟩ from coord ⟨1,by decide⟩]
    rw [show x 679 = pt ⟨3,by decide⟩ from coord ⟨3,by decide⟩]
    rw [show x 680 = pt ⟨4,by decide⟩ from coord ⟨4,by decide⟩]
    rw [show x 685 = pt ⟨9,by decide⟩ from coord ⟨9,by decide⟩]
    rw [show x 687 = pt ⟨11,by decide⟩ from coord ⟨11,by decide⟩]
    rw [show x 693 = pt ⟨17,by decide⟩ from coord ⟨17,by decide⟩]
    rw [show x 694 = pt ⟨18,by decide⟩ from coord ⟨18,by decide⟩]
    rw [show x 708 = pt ⟨32,by decide⟩ from coord ⟨32,by decide⟩]
    rw [show x 709 = pt ⟨33,by decide⟩ from coord ⟨33,by decide⟩]
    rw [show x 710 = pt ⟨34,by decide⟩ from coord ⟨34,by decide⟩]
    rw [show x 711 = pt ⟨35,by decide⟩ from coord ⟨35,by decide⟩]
    rw [show x 712 = pt ⟨36,by decide⟩ from coord ⟨36,by decide⟩]
    rw [show x 720 = pt ⟨44,by decide⟩ from coord ⟨44,by decide⟩]
    have sat := ub _ (pick_5_12 r v q)
    norm_num [RowSatLe, evalRow, p20, BASE_DEN, N, List.sum_cons] at sat ⊢
    linarith only [sat]
  · change eval x [(0, 1), (676, -1), (677, -1), (678, -1), (679, -1)] ≤ 0
    simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [one]
    rw [show x 676 = pt ⟨0,by decide⟩ from coord ⟨0,by decide⟩]
    rw [show x 677 = pt ⟨1,by decide⟩ from coord ⟨1,by decide⟩]
    rw [show x 678 = pt ⟨2,by decide⟩ from coord ⟨2,by decide⟩]
    rw [show x 679 = pt ⟨3,by decide⟩ from coord ⟨3,by decide⟩]
    have sat := eq _ (pick_5_13 r v q)
    norm_num [RowSatEq, evalRow, p0, BASE_DEN, N, List.sum_cons] at sat ⊢
    linarith only [sat]
  · change eval x [(686, 2), (688, -1), (689, -2), (695, 3), (696, 3), (710, -3), (711, 1), (712, 1)] ≤ 0
    simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [show x 686 = pt ⟨10,by decide⟩ from coord ⟨10,by decide⟩]
    rw [show x 688 = pt ⟨12,by decide⟩ from coord ⟨12,by decide⟩]
    rw [show x 689 = pt ⟨13,by decide⟩ from coord ⟨13,by decide⟩]
    rw [show x 695 = pt ⟨19,by decide⟩ from coord ⟨19,by decide⟩]
    rw [show x 696 = pt ⟨20,by decide⟩ from coord ⟨20,by decide⟩]
    rw [show x 710 = pt ⟨34,by decide⟩ from coord ⟨34,by decide⟩]
    rw [show x 711 = pt ⟨35,by decide⟩ from coord ⟨35,by decide⟩]
    rw [show x 712 = pt ⟨36,by decide⟩ from coord ⟨36,by decide⟩]
    have sat := eq _ (pick_5_14 r v q)
    norm_num [RowSatEq, evalRow, p21, BASE_DEN, N, List.sum_cons] at sat ⊢
    linarith only [sat]
theorem extra_6 (x : ℕ → ℚ) (pt : Fin 49 → ℚ) (one : x 0 = 1)
    (coord : ∀ j : Fin 49, x (676 + j.val) = pt j) (nonneg : ∀ j, 0 ≤ pt j)
    (a0 : 2097152 * pt 0 = x 665) (a1 : 2097152 * pt 1 = x 671)
    (a3 : 2097152 * pt 3 = x 666) (r v : Bool) (q : Fin 3)
    (ub : ∀ row ∈ (system ⟨r,v,q.val,6⟩).1.toList, RowSatLe pt row)
    (eq : ∀ row ∈ (system ⟨r,v,q.val,6⟩).2.toList, RowSatEq pt row)
    : Satisfies PM0TableCases.ODE6.extra x := by
  intro i hi
  change i < 10 at hi
  interval_cases i
  · change eval x [(679, -1)] ≤ 0
    simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [show x 679 = pt ⟨3,by decide⟩ from coord ⟨3,by decide⟩]
    have sat := nonneg (⟨3, by decide⟩ : Fin 49)
    norm_num at * <;> linarith only [sat]
  · change eval x [(680, -1)] ≤ 0
    simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [show x 680 = pt ⟨4,by decide⟩ from coord ⟨4,by decide⟩]
    have sat := nonneg (⟨4, by decide⟩ : Fin 49)
    norm_num at * <;> linarith only [sat]
  · change eval x [(665, -1), (676, 2097152)] ≤ 0
    simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [show x 676 = pt ⟨0,by decide⟩ from coord ⟨0,by decide⟩]
    change 2097152 * pt ⟨0,by decide⟩ = x 665 at a0
    norm_num at a0 ⊢ <;> linarith only [a0]
  · change eval x [(671, -1), (677, 2097152)] ≤ 0
    simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [show x 677 = pt ⟨1,by decide⟩ from coord ⟨1,by decide⟩]
    change 2097152 * pt ⟨1,by decide⟩ = x 671 at a1
    norm_num at a1 ⊢ <;> linarith only [a1]
  · change eval x [(676, -1), (677, -1), (678, -1), (679, -1), (695, 1), (696, 1), (702, -1), (713, 1)] ≤ 0
    simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [show x 676 = pt ⟨0,by decide⟩ from coord ⟨0,by decide⟩]
    rw [show x 677 = pt ⟨1,by decide⟩ from coord ⟨1,by decide⟩]
    rw [show x 678 = pt ⟨2,by decide⟩ from coord ⟨2,by decide⟩]
    rw [show x 679 = pt ⟨3,by decide⟩ from coord ⟨3,by decide⟩]
    rw [show x 695 = pt ⟨19,by decide⟩ from coord ⟨19,by decide⟩]
    rw [show x 696 = pt ⟨20,by decide⟩ from coord ⟨20,by decide⟩]
    rw [show x 702 = pt ⟨26,by decide⟩ from coord ⟨26,by decide⟩]
    rw [show x 713 = pt ⟨37,by decide⟩ from coord ⟨37,by decide⟩]
    have sat := eq _ (pick_6_4 r v q)
    norm_num [RowSatEq, evalRow, p1, BASE_DEN, N, List.sum_cons] at sat ⊢
    linarith only [sat]
  · change eval x [(701, -1), (702, 1)] ≤ 0
    simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [show x 701 = pt ⟨25,by decide⟩ from coord ⟨25,by decide⟩]
    rw [show x 702 = pt ⟨26,by decide⟩ from coord ⟨26,by decide⟩]
    have sat := ub _ (pick_6_5 r v q)
    norm_num [RowSatLe, evalRow, p15, BASE_DEN, N, List.sum_cons] at sat ⊢
    linarith only [sat]
  · change eval x [(0, 1), (676, -1), (677, -1), (678, -1), (679, -1)] ≤ 0
    simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [one]
    rw [show x 676 = pt ⟨0,by decide⟩ from coord ⟨0,by decide⟩]
    rw [show x 677 = pt ⟨1,by decide⟩ from coord ⟨1,by decide⟩]
    rw [show x 678 = pt ⟨2,by decide⟩ from coord ⟨2,by decide⟩]
    rw [show x 679 = pt ⟨3,by decide⟩ from coord ⟨3,by decide⟩]
    have sat := eq _ (pick_6_6 r v q)
    norm_num [RowSatEq, evalRow, p0, BASE_DEN, N, List.sum_cons] at sat ⊢
    linarith only [sat]
  · change eval x [(678, 1), (679, 2), (680, 1), (686, -1), (695, -1), (696, -1), (701, 1)] ≤ 0
    simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [show x 678 = pt ⟨2,by decide⟩ from coord ⟨2,by decide⟩]
    rw [show x 679 = pt ⟨3,by decide⟩ from coord ⟨3,by decide⟩]
    rw [show x 680 = pt ⟨4,by decide⟩ from coord ⟨4,by decide⟩]
    rw [show x 686 = pt ⟨10,by decide⟩ from coord ⟨10,by decide⟩]
    rw [show x 695 = pt ⟨19,by decide⟩ from coord ⟨19,by decide⟩]
    rw [show x 696 = pt ⟨20,by decide⟩ from coord ⟨20,by decide⟩]
    rw [show x 701 = pt ⟨25,by decide⟩ from coord ⟨25,by decide⟩]
    have sat := eq _ (pick_6_7 r v q)
    norm_num [RowSatEq, evalRow, p16, BASE_DEN, N, List.sum_cons] at sat ⊢
    linarith only [sat]
  · change eval x [(0, 1048561), (687, -1048576), (706, -1048576), (713, -1048576)] ≤ 0
    simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [one]
    rw [show x 687 = pt ⟨11,by decide⟩ from coord ⟨11,by decide⟩]
    rw [show x 706 = pt ⟨30,by decide⟩ from coord ⟨30,by decide⟩]
    rw [show x 713 = pt ⟨37,by decide⟩ from coord ⟨37,by decide⟩]
    have sat := ub _ (pick_6_8 r v q)
    norm_num [RowSatLe, evalRow, p17, BASE_DEN, N, List.sum_cons] at sat ⊢
    linarith only [sat]
  · change eval x [(686, 2), (688, -1), (695, 1), (696, 1), (702, -1), (706, 1)] ≤ 0
    simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [show x 686 = pt ⟨10,by decide⟩ from coord ⟨10,by decide⟩]
    rw [show x 688 = pt ⟨12,by decide⟩ from coord ⟨12,by decide⟩]
    rw [show x 695 = pt ⟨19,by decide⟩ from coord ⟨19,by decide⟩]
    rw [show x 696 = pt ⟨20,by decide⟩ from coord ⟨20,by decide⟩]
    rw [show x 702 = pt ⟨26,by decide⟩ from coord ⟨26,by decide⟩]
    rw [show x 706 = pt ⟨30,by decide⟩ from coord ⟨30,by decide⟩]
    have sat := eq _ (pick_6_9 r v q)
    norm_num [RowSatEq, evalRow, p2, BASE_DEN, N, List.sum_cons] at sat ⊢
    linarith only [sat]
end ProximityPrize.SubmissionBinaryLower.BetaKernel6410.PM0Native
