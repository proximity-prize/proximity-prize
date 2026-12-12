import ProximityPrize.SubmissionBinaryLower.Binary6407UniformBank
set_option Elab.async false

-- merged module BetaKernelTableTransport
section Merged_BetaKernelTableTransport
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table

open B6407IntFarkas B6407Table4Common

/-- The row position and orientation in a native Table 4 system. Mode zero
uses an upper bound, one uses an equality and two negates an equality. -/
abbrev Pick := ℕ × ℕ

def signed (s : ℤ) (r : SparseRow) : SparseRow :=
  ⟨r.entries.map (fun e => (e.1, s * e.2)), s * r.rhsNum, r.rhsDen⟩

theorem eval_signed {n : ℕ} (x : Fin n → ℚ) (s : ℤ) (r : SparseRow) :
    evalRow x (signed s r) = (s : ℚ) * evalRow x r := by
  unfold signed evalRow
  simp only [List.map_map]
  induction r.entries with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons, List.sum_cons, Function.comp_apply] at *
    rw [ih, mul_add]
    split <;> push_cast <;> ring

def compareRow (target src : SparseRow) : Bool :=
  decide (target.entries = src.entries) &&
  decide (0 < target.rhsDen ∧ 0 < src.rhsDen) &&
  decide (src.rhsNum * target.rhsDen ≤ target.rhsNum * src.rhsDen)

theorem compareRow_sound {n : ℕ} (x : Fin n → ℚ) (target src : SparseRow)
    (checked : compareRow target src = true) (sat : RowSatLe x src) :
    RowSatLe x target := by
  simp only [compareRow, Bool.and_eq_true, decide_eq_true_eq] at checked
  obtain ⟨⟨entries, htd, hsd⟩, bound⟩ := checked
  unfold RowSatLe at *
  have e : evalRow x target = evalRow x src := by unfold evalRow; rw [entries]
  rw [e]
  apply sat.trans
  have htdq : (0 : ℚ) < (target.rhsDen : ℚ) := by exact_mod_cast htd
  have hsdq : (0 : ℚ) < (src.rhsDen : ℚ) := by exact_mod_cast hsd
  have bound' : (src.rhsNum : ℚ) * target.rhsDen ≤ (target.rhsNum : ℚ) * src.rhsDen := by
    exact_mod_cast bound
  have w : (0 : ℚ) ≤ (BASE_DEN : ℚ) := by norm_num [BASE_DEN, B6401Params.N]
  have h := mul_le_mul_of_nonneg_left bound' w
  apply (div_le_div_iff₀ hsdq htdq).2
  simpa only [mul_assoc] using h

def checkPick (rows : Array SparseRow × Array SparseRow) (target : SparseRow) (p : Pick) : Bool :=
  if p.1 = 0 then
    (rows.1[p.2]?).any (compareRow target)
  else
    (rows.2[p.2]?).any (fun r => compareRow target (signed (if p.1 = 1 then 1 else -1) r))

theorem checkPick_sound {n : ℕ} (x : Fin n → ℚ) (rows : Array SparseRow × Array SparseRow)
    (ub : ∀ r ∈ rows.1.toList, RowSatLe x r) (eq : ∀ r ∈ rows.2.toList, RowSatEq x r)
    (target : SparseRow) (p : Pick) (h : checkPick rows target p = true) :
    RowSatLe x target := by
  unfold checkPick at h
  split at h
  · by_cases hi : p.2 < rows.1.size
    · simp only [Array.getElem?_eq_getElem hi, Option.any_some] at h
      exact compareRow_sound x target _ h (ub _ (by simp))
    · simp [Array.getElem?_eq_none (by omega : rows.1.size ≤ p.2)] at h
  · by_cases hi : p.2 < rows.2.size
    · simp only [Array.getElem?_eq_getElem hi, Option.any_some] at h
      refine compareRow_sound x target _ h (le_of_eq ?_)
      rw [eval_signed, eq _ (by simp)]
      change _ = (BASE_DEN : ℚ) * (((if p.1 = 1 then 1 else -1 : ℤ) * _ : ℤ) : ℚ) / _
      simp only [signed]
      push_cast
      ring
    · simp [Array.getElem?_eq_none (by omega : rows.2.size ≤ p.2)] at h

def checkPicks (rows : Array SparseRow × Array SparseRow) :
    List SparseRow → List Pick → Bool
  | [], [] => true
  | r :: rs, p :: ps => checkPick rows r p && checkPicks rows rs ps
  | _, _ => false

theorem checkPicks_sound {n : ℕ} (x : Fin n → ℚ) (rows : Array SparseRow × Array SparseRow)
    (ub : ∀ r ∈ rows.1.toList, RowSatLe x r) (eq : ∀ r ∈ rows.2.toList, RowSatEq x r)
    (targets : List SparseRow) (picks : List Pick) (h : checkPicks rows targets picks = true) :
    ∀ target ∈ targets, RowSatLe x target := by
  induction targets generalizing picks with
  | nil => simp
  | cons r rs ih =>
    cases picks with
    | nil => simp [checkPicks] at h
    | cons p ps =>
      simp only [checkPicks, Bool.and_eq_true] at h
      intro target ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact checkPick_sound x rows ub eq target p h.1
      · exact ih ps h.2 target ht


end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table

end Merged_BetaKernelTableTransport

-- merged module BetaKernelTableRowsA
section Merged_BetaKernelTableRowsA
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table
open B6407IntFarkas B6407T4Rows B6407Table4Common B6407UniformExclusion
set_option maxHeartbeats 10000000
set_option maxRecDepth 8500

def aRow0 : SparseRow := ⟨[(0,-8388608), (1,-8388608), (2,-8388608), (3,-8388608)], -1, 1⟩
def aRow1 : SparseRow := ⟨[(0,-8388608), (5,8388608)], 0, 1⟩
def aRow2 : SparseRow := ⟨[(15,8388608), (1,-8388608)], 0, 1⟩
def aRow3 : SparseRow := ⟨[(1,-8388608), (6,8388608)], 0, 1⟩
def aRow4 : SparseRow := ⟨[(6,8388608), (19,-8388608), (1,-8388608), (15,8388608)], 0, 1⟩
def aRow5 : SparseRow := ⟨[(16,8388608), (2,-8388608)], 0, 1⟩
def aRow6 : SparseRow := ⟨[(2,-8388608), (7,8388608)], 0, 1⟩
def aRow7 : SparseRow := ⟨[(7,8388608), (20,-8388608), (2,-8388608), (16,8388608)], 0, 1⟩
def aRow8 : SparseRow := ⟨[(17,8388608), (3,-8388608)], 0, 1⟩
def aRow9 : SparseRow := ⟨[(3,-8388608), (8,8388608)], 0, 1⟩
def aRow10 : SparseRow := ⟨[(8,8388608), (21,-8388608), (3,-8388608), (17,8388608)], 0, 1⟩
def aRow11 : SparseRow := ⟨[(18,8388608), (4,-8388608)], 0, 1⟩
def aRow12 : SparseRow := ⟨[(5,-8388608), (6,-8388608), (7,-8388608), (8,-8388608)], -(B6407HybridP64.A : ℤ), 2097152⟩
def aRow13 : SparseRow := ⟨[(19,8388608), (6,-8388608)], 0, 1⟩
def aRow14 : SparseRow := ⟨[(20,8388608), (7,-8388608)], 0, 1⟩
def aRow15 : SparseRow := ⟨[(21,8388608), (8,-8388608)], 0, 1⟩
def aRow16 : SparseRow := ⟨[(19,8388608), (15,-8388608)], 0, 1⟩
def aRow17 : SparseRow := ⟨[(20,8388608), (16,-8388608)], 0, 1⟩
def aRow18 : SparseRow := ⟨[(21,8388608), (17,-8388608)], 0, 1⟩
def aRow19 : SparseRow := ⟨[(22,-8388608)], -5242874, 1048575⟩
def aRow20 : SparseRow := ⟨[(22,8388608)], 28, 5⟩
def aRow21 : SparseRow := ⟨[(10,8388608), (12,16777216), (22,-8388608)], -3670001, 1048576⟩
def aRow22 : SparseRow := ⟨[(9,4194304), (14,8388608), (22,-4194304)], -1048561, 1048576⟩
def aRow23 : SparseRow := ⟨[(9,4194304), (13,8388608), (22,-4194304)], -1572849, 1048576⟩
def aRow24 : SparseRow := ⟨[(9,4194304), (12,8388608), (22,-4194304)], -2097137, 1048576⟩
def aRow25 : SparseRow := ⟨[(6,8388608), (7,25165824), (8,41943040), (22,-4194300)], -524287, 1048576⟩
def aRow26 : SparseRow := ⟨[(6,16777216), (19,-8388608), (7,33554432), (20,-8388608), (8,50331648), (21,-8388608), (22,-4194300)], -524287, 1048576⟩
def aRow27 : SparseRow := ⟨[(3,8388608), (4,16777216), (22,-4194300)], -2621437, 1048576⟩
def aRow28 : SparseRow := ⟨[(1,8388608), (15,-8388608), (2,33554432), (16,-16777216), (3,67108864), (17,-16777216), (4,33554432), (9,8388608), (22,-8388608)], -3145713, 1048576⟩
def aRow29 : SparseRow := ⟨[(1,33554432), (15,-25165824), (2,134217728), (16,-41943040), (3,285212672), (17,-41943040), (4,150994944), (22,-37748736)], -13107185, 1048576⟩
def aRow30 : SparseRow := ⟨[(0,8388608), (1,8388608), (2,8388608), (3,8388608)], 1, 1⟩
def aRows : List SparseRow := [aRow0,aRow1,aRow2,aRow3,aRow4,aRow5,aRow6,aRow7,aRow8,aRow9,aRow10,aRow11,aRow12,aRow13,aRow14,aRow15,aRow16,aRow17,aRow18,aRow19,aRow20,aRow21,aRow22,aRow23,aRow24,aRow25,aRow26,aRow27,aRow28,aRow29,aRow30]

private def aPick0 : List Pick := [(2,0), (0,0), (0,11), (0,1), (0,21), (0,12), (0,2), (0,22), (0,13), (0,3), (0,23), (0,14), (0,4), (0,18), (0,19), (0,20), (0,15), (0,16), (0,17), (0,5), (0,6), (0,28), (0,10), (0,9), (0,27), (0,7), (0,25), (0,8), (0,26), (0,24), (1,0)]
private theorem aCheck0 : checkPicks (nativeRows (.inl (.p0 true false false false))) aRows aPick0 = true := by decide +kernel
private def aPick1 : List Pick := [(2,0), (0,0), (0,11), (0,1), (0,21), (0,12), (0,2), (0,22), (0,13), (0,3), (0,23), (0,14), (0,4), (0,18), (0,19), (0,20), (0,15), (0,16), (0,17), (0,5), (0,6), (0,28), (0,10), (0,9), (0,27), (0,7), (0,25), (0,8), (0,26), (0,24), (1,0)]
private theorem aCheck1 : checkPicks (nativeRows (.inl (.p0 true false false true))) aRows aPick1 = true := by decide +kernel
private def aPick2 : List Pick := [(2,0), (0,0), (0,11), (0,1), (0,21), (0,12), (0,2), (0,22), (0,13), (0,3), (0,23), (0,14), (0,4), (0,18), (0,19), (0,20), (0,15), (0,16), (0,17), (0,5), (0,6), (0,28), (0,10), (0,9), (0,27), (0,7), (0,25), (0,8), (0,26), (0,24), (1,0)]
private theorem aCheck2 : checkPicks (nativeRows (.inl (.p0 true false true false))) aRows aPick2 = true := by decide +kernel
private def aPick3 : List Pick := [(2,0), (0,0), (0,11), (0,1), (0,21), (0,12), (0,2), (0,22), (0,13), (0,3), (0,23), (0,14), (0,4), (0,18), (0,19), (0,20), (0,15), (0,16), (0,17), (0,5), (0,6), (0,28), (0,10), (0,9), (0,27), (0,7), (0,25), (0,8), (0,26), (0,24), (1,0)]
private theorem aCheck3 : checkPicks (nativeRows (.inl (.p0 true false true true))) aRows aPick3 = true := by decide +kernel
private def aPick4 : List Pick := [(2,0), (0,0), (0,11), (0,1), (0,21), (0,12), (0,2), (0,22), (0,13), (0,3), (0,23), (0,14), (0,4), (0,18), (0,19), (0,20), (0,15), (0,16), (0,17), (0,5), (0,6), (0,28), (0,10), (0,9), (0,27), (0,7), (0,25), (0,8), (0,26), (0,24), (1,0)]
private theorem aCheck4 : checkPicks (nativeRows (.inl (.p0 true true false false))) aRows aPick4 = true := by decide +kernel
private def aPick5 : List Pick := [(2,0), (0,0), (0,11), (0,1), (0,21), (0,12), (0,2), (0,22), (0,13), (0,3), (0,23), (0,14), (0,4), (0,18), (0,19), (0,20), (0,15), (0,16), (0,17), (0,5), (0,6), (0,28), (0,10), (0,9), (0,27), (0,7), (0,25), (0,8), (0,26), (0,24), (1,0)]
private theorem aCheck5 : checkPicks (nativeRows (.inl (.p0 true true false true))) aRows aPick5 = true := by decide +kernel
private def aPick6 : List Pick := [(2,0), (0,0), (0,11), (0,1), (0,21), (0,12), (0,2), (0,22), (0,13), (0,3), (0,23), (0,14), (0,4), (0,18), (0,19), (0,20), (0,15), (0,16), (0,17), (0,5), (0,6), (0,28), (0,10), (0,9), (0,27), (0,7), (0,25), (0,8), (0,26), (0,24), (1,0)]
private theorem aCheck6 : checkPicks (nativeRows (.inl (.p0 true true true false))) aRows aPick6 = true := by decide +kernel
private def aPick7 : List Pick := [(2,0), (0,0), (0,11), (0,1), (0,21), (0,12), (0,2), (0,22), (0,13), (0,3), (0,23), (0,14), (0,4), (0,18), (0,19), (0,20), (0,15), (0,16), (0,17), (0,5), (0,6), (0,28), (0,10), (0,9), (0,27), (0,7), (0,25), (0,8), (0,26), (0,24), (1,0)]
private theorem aCheck7 : checkPicks (nativeRows (.inl (.p0 true true true true))) aRows aPick7 = true := by decide +kernel
theorem projectA (r v u : Bool) (x : Fin 23 → ℚ)
    (ub : ∀ t ∈ (nativeRows (.inl (.p0 true r v u))).1.toList, RowSatLe x t)
    (eq : ∀ t ∈ (nativeRows (.inl (.p0 true r v u))).2.toList, RowSatEq x t) :
    ∀ t ∈ aRows, RowSatLe x t := by
  cases r <;> cases v <;> cases u
  · exact checkPicks_sound x _ ub eq aRows aPick0 aCheck0
  · exact checkPicks_sound x _ ub eq aRows aPick1 aCheck1
  · exact checkPicks_sound x _ ub eq aRows aPick2 aCheck2
  · exact checkPicks_sound x _ ub eq aRows aPick3 aCheck3
  · exact checkPicks_sound x _ ub eq aRows aPick4 aCheck4
  · exact checkPicks_sound x _ ub eq aRows aPick5 aCheck5
  · exact checkPicks_sound x _ ub eq aRows aPick6 aCheck6
  · exact checkPicks_sound x _ ub eq aRows aPick7 aCheck7

end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table

end Merged_BetaKernelTableRowsA
