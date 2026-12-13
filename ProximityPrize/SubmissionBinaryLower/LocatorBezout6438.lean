import ProximityPrize.SubmissionBinaryLower.LocatorBridge6438
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.LocatorData6438
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

theorem rows31 (i : ℕ) (hi : i < 31) :
    dot weights (row i) = if i = 0 then 1 else 0 := by
  interval_cases i
  · exact check0
  · exact check1
  · exact check2
  · exact check3
  · exact check4
  · exact check5
  · exact check6
  · exact check7
  · exact check8
  · exact check9
  · exact check10
  · exact check11
  · exact check12
  · exact check13
  · exact check14
  · exact check15
  · exact check16
  · exact check17
  · exact check18
  · exact check19
  · exact check20
  · exact check21
  · exact check22
  · exact check23
  · exact check24
  · exact check25
  · exact check26
  · exact check27
  · exact check28
  · exact check29
  · exact check30

variable {L : Type*} [Field L] [CharP L 2] (ι : BF64 →+* L)
noncomputable def linVal (a : List BF64) (n : ℕ) (x : L) : L :=
  ∑ i ∈ Finset.range n, ι (entry a i) * x^(2^i)

theorem truncate (a : List BF64) (n : ℕ) (h : a.length ≤ n) (x : L) :
    linVal ι a n x = linVal ι a a.length x := by
  unfold linVal
  symm
  apply Finset.sum_subset (Finset.range_mono h)
  intro i _ hi
  have he : a.length ≤ i := Nat.le_of_not_lt (fun h => hi (Finset.mem_range.mpr h))
  simp [entry,List.getElem?_eq_none he]

theorem shift (a : List BF64) (k : ℕ) (h : k + a.length ≤ 31) (x : L) :
    linVal ι (List.replicate k 0 ++ a.map (sqn k)) 31 x =
      (linVal ι a a.length x)^(2^k) := by
  rw [truncate _ _ _ (by simp; omega)]
  simp only [List.length_append,List.length_replicate,List.length_map,linVal,Finset.sum_range_add]
  have hz : ∑ i ∈ Finset.range k, ι (entry (List.replicate k 0 ++ a.map (sqn k)) i) * x^(2^i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hl : i < (List.replicate k (0 : BF64)).length := by simpa
    simp [entry,List.getElem?_append_left hl,List.getElem?_replicate,hi']
  rw [hz,zero_add,sum_pow_char_pow]
  apply Finset.sum_congr rfl
  intro i hi
  have ha := Finset.mem_range.mp hi
  have he : entry (List.replicate k 0 ++ a.map (sqn k)) (k+i) = sqn k (entry a i) := by
    unfold entry
    rw [List.getElem?_append_right (by simp)]
    simp [List.getElem?_eq_getElem ha]
  rw [he,sqn_eq,map_pow,mul_pow,← pow_mul,← pow_add,Nat.add_comm i]

theorem common_zero (x : L) (low : linVal ι coeffs 11 x = 0)
    (full : linVal ι coeffs 22 x = 0) : x = 0 := by
  have col (k : ℕ) (hk : k < 31) : linVal ι (column k) 31 x = 0 := by
    unfold column
    split
    · rw [shift _ _ _ (by rw [show (coeffs.take 11).length = 11 by rfl]; omega)]
      have e : linVal ι (coeffs.take 11) (coeffs.take 11).length x = linVal ι coeffs 11 x := by
        rw [show (coeffs.take 11).length = 11 by rfl]
        unfold linVal
        apply Finset.sum_congr rfl
        intro i hi
        simp [entry,List.getElem?_take,Finset.mem_range.mp hi]
      rw [e,low,zero_pow (by positivity)]
    · rw [shift _ _ _ (by rw [show coeffs.length=22 by rfl]; omega),show coeffs.length=22 by rfl,full,zero_pow (by positivity)]
  have hrow (i : ℕ) (hi : i < 31) :
      (∑ k ∈ Finset.range 31, ι (entry weights k) * ι (entry (column k) i)) = if i=0 then 1 else 0 := by
    have h := rows31 i hi
    unfold row at h
    rw [dot_range _ _ _ (by rfl)] at h
    have hh := congrArg (fun v => ι v) h
    simpa only [entry,map_sum,map_mul,apply_ite ι,map_one,map_zero] using hh
  have z : ∑ k ∈ Finset.range 31, ι (entry weights k) * linVal ι (column k) 31 x = 0 :=
    Finset.sum_eq_zero fun k hk => by rw [col k (Finset.mem_range.mp hk),mul_zero]
  simp only [linVal,Finset.mul_sum,← mul_assoc] at z
  rw [Finset.sum_comm] at z
  have eq : (∑ i ∈ Finset.range 31, ∑ k ∈ Finset.range 31,
      ι (entry weights k) * ι (entry (column k) i) * x^(2^i)) =
      ∑ i ∈ Finset.range 31, (if i=0 then (1:L) else 0) * x^(2^i) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [← Finset.sum_mul,hrow i (Finset.mem_range.mp hi)]
  rw [eq] at z
  simpa using z

end ProximityPrize.SubmissionBinaryLower.LocatorData6438
