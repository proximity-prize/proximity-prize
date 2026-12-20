import ProximityPrize.SubmissionLower.Solve09Euler

/-! Count the complement of the triangular kernel directly. On the slice
of degree s with first exponent a, the jet indices are s-a through
2(s-a), each attained at most once. The four alternatives for a surviving
monomial each impose an upper endpoint on this interval. -/
set_option maxHeartbeats 1400000
set_option maxRecDepth 20000

namespace Koala6979.Solve09

open Koala6979.Solve09.Euler
open Finset
open scoped BigOperators

private def strips (s lo start n : ℕ) (upper : ℕ → ℕ) : ℕ :=
  sumRangeFast (fun i =>
    let a := start + i
    let d := s - a
    min (2 * d + 1) (upper a) - max d lo) n

private theorem coords (e : Fin 3 →₀ ℕ) :
    grade e = e 0 + e 1 + e 2 ∧ jetIdx e = e 1 + 2 * e 2 := by
  simp [grade, jetIdx, Fin.sum_univ_three]

private theorem strips_bound (S : Finset (Fin 3 →₀ ℕ)) (s lo start n : ℕ)
    (upper : ℕ → ℕ)
    (bounds : ∀ e ∈ S, grade e = s ∧ start ≤ e 0 ∧ e 0 < start + n ∧
      lo ≤ jetIdx e ∧ jetIdx e < upper (e 0)) :
    S.card ≤ strips s lo start n upper := by
  classical
  let T : Finset (Σ _ : ℕ, ℕ) := (range n).sigma fun i =>
    Ico (max (s - (start + i)) lo) (min (2 * (s - (start + i)) + 1) (upper (start + i)))
  have hc : T.card = strips s lo start n upper := by
    simp only [T, card_sigma, Nat.card_Ico, strips, sumRangeFast_eq]
  rw [← hc]
  refine card_le_card_of_injOn (fun e : Fin 3 →₀ ℕ => (⟨e 0 - start, jetIdx e⟩ : Σ _ : ℕ, ℕ)) ?_ ?_
  · intro e he
    obtain ⟨hg, hstart, hstop, hl, hu⟩ := bounds e he
    obtain ⟨h0, h1⟩ := coords e
    have hs : start + (e 0 - start) = e 0 := by omega
    simp only [T, Finset.mem_coe, mem_sigma, mem_range, mem_Ico, hs]
    omega
  · intro e he f hf h
    obtain ⟨hg, hs, _⟩ := bounds e he
    obtain ⟨hg', hs', _⟩ := bounds f hf
    obtain ⟨h0, h1⟩ := coords e
    obtain ⟨h2, h3⟩ := coords f
    have ha : e 0 - start = f 0 - start := congrArg (fun p : Σ _ : ℕ, ℕ => p.1) h
    have hj : jetIdx e = jetIdx f := congrArg (fun p : Σ _ : ℕ, ℕ => p.2) h
    ext i
    fin_cases i
    · change e 0 = f 0
      omega
    · change e 1 = f 1
      omega
    · change e 2 = f 2
      omega

private def topIndex (s J k h a : ℕ) : ℕ :=
  min (J + 1) (max (h - 3 * a)
    (max (2 * h - (J + 4 * a)) (max (h + s - (J + 2 * a)) (h - (a + k)))))

private theorem survivors (m J s k : ℕ) :
    (nonLeadSetD2 m J s k).card ≤
      strips s (J - k) (s - J) (min s J + 1) (topIndex s J k (m + J - k)) := by
  apply strips_bound
  intro e he
  unfold nonLeadSetD2 at he
  obtain ⟨hd, hv⟩ := mem_filter.mp he
  obtain ⟨hg, hl, hu⟩ := mem_blockDomExp.mp hd
  obtain ⟨h0, h1⟩ := coords e
  refine ⟨hg, by omega, by omega, hl, ?_⟩
  unfold topIndex
  refine lt_min (by omega) ?_
  dsimp only [valD2] at hv
  simp only [min_lt_iff] at hv
  simp only [lt_max_iff]
  rcases hv with h | h | h | h <;> omega

private def blockCap (m J s k : ℕ) : ℕ :=
  let h := m + J - k
  if k ≤ J then
    strips s (J - k) (s - J) (min s J + 1) (topIndex s J k h)
  else
    min (strips s (J - k) (s - J) (min s J + 1) (fun _ => J + 1))
      (strips s (J - k) 0 (min s (h / 3) + 1) (fun a => h - 3 * a))

private theorem block_bound (m J s k : ℕ) (K : Type*) [Field K] :
    (blockMat 1 m J s k K).rank ≤ blockCap m J s k := by
  classical
  rw [blockMat_rank_eq_phiBlockMat]
  simp only [blockCap]
  split_ifs with hk
  · exact (regionIII_D2_rank_le_nonLead m J s k K hk).trans (survivors m J s k)
  · have h1 : (phiBlockMat 1 m J s k K).rank ≤ (blockDomExp 2 J s k).card := by
      have h := LinearMap.finrank_range_add_finrank_ker (phiBlockMat 1 m J s k K).mulVecLin
      rw [Module.finrank_fintype_fun_eq_card] at h
      have hc : Fintype.card (blockDomExp (1 + 1) J s k) = (blockDomExp 2 J s k).card :=
        Fintype.card_coe (blockDomExp 2 J s k)
      change Module.finrank K (LinearMap.range (phiBlockMat 1 m J s k K).mulVecLin) ≤ _
      omega
    have h2 : (phiBlockMat 1 m J s k K).rank ≤ (blockTargExp 2 m J s k).card := by
      have h := Submodule.finrank_le (LinearMap.range (phiBlockMat 1 m J s k K).mulVecLin)
      rw [Module.finrank_fintype_fun_eq_card] at h
      have hc : Fintype.card (blockTargExp (1 + 1) m J s k) = (blockTargExp 2 m J s k).card :=
        Fintype.card_coe (blockTargExp 2 m J s k)
      exact h.trans_eq hc
    refine le_min (h1.trans ?_) (h2.trans ?_)
    · apply strips_bound
      intro e he
      obtain ⟨hg, hl, hu⟩ := mem_blockDomExp.mp he
      obtain ⟨h0, h1⟩ := coords e
      exact ⟨hg, by omega, by omega, hl, by omega⟩
    · apply strips_bound
      intro e he
      obtain ⟨hg, hl, hu⟩ := mem_blockTargExp.mp he
      obtain ⟨h0, h1⟩ := coords e
      exact ⟨hg, Nat.zero_le _, by omega, hl, by omega⟩

def rankCap (m B J : ℕ) : ℕ :=
  sumRangeFast (fun s => sumRangeFast (blockCap m J s) (m + J - s)) (B + 1)

theorem contact_rank_le (m B J : ℕ) {K : Type*} [Field K] (x r : K) :
    Module.finrank K (LinearMap.range
      ((localContact 2 m x r).domRestrict (BoxSpace 2 B J K))) ≤ rankCap m B J := by
  refine (localContact_finrank_le_sum_blockMat_rank 1 m B J x r).trans ?_
  unfold rankCap
  rw [sumRangeFast_eq]
  refine sum_le_sum fun s _ => ?_
  rw [sumRangeFast_eq]
  exact sum_le_sum fun k _ => block_bound m J s k K

set_option maxHeartbeats 8000000 in
theorem rankCap_60_82_23 : rankCap 60 82 23 = 199368 := by
  decide +kernel

#print axioms contact_rank_le
#print axioms rankCap_60_82_23

end Koala6979.Solve09
