import ProximityPrize.SubmissionBinaryLower.TerminalCycle6437
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cycle

open Polynomial B6401Params B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
attribute [local irreducible] Ndom

private theorem coeff_2048 (P : K[X]) (i : ℕ) :
    (P^2048).coeff (i*2048) = (P.coeff i)^2048 := by
  have eq : P = ∑ n ∈ P.support, monomial n (P.coeff n) := P.sum_monomial_eq.symm
  conv_lhs => rw [eq,show (2048:ℕ)=2^11 from rfl,sum_pow_char_pow,finsetSum_coeff]
  rw [Finset.sum_eq_single i]
  · rw [monomial_pow, coeff_monomial, Finsupp.single_eq_same]
    rfl
  · intro n _ ni
    have ne : i * 2^11 ≠ n * 2^11 := fun z =>
      ni (Nat.eq_of_mul_eq_mul_right (by positivity) z.symm)
    rw [monomial_pow, coeff_monomial, Finsupp.single_eq_of_ne ne]
  · intro out
    rw [notMem_support_iff.mp out, monomial_zero_right, zero_pow (by positivity), coeff_zero]

private theorem coeff_below (P : K[X]) (i : ℕ) (hi : 0 < i) (lo : i < 2048) :
    (P^2048).coeff i = 0 := by
  have eq : P = ∑ n ∈ P.support, monomial n (P.coeff n) := P.sum_monomial_eq.symm
  rw [eq,show (2048:ℕ)=2^11 from rfl,sum_pow_char_pow,finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro n _
  rw [monomial_pow,coeff_monomial,Finsupp.single_eq_of_ne]
  norm_num
  omega

theorem fixed_values (W : K[X]) (hc : ∀ i, 0 < i → (W.coeff i)^(2^64) = W.coeff i)
    (hd : ∀ i, (BinaryIRSProfile.domain i)^(2^64) = BinaryIRSProfile.domain i) :
    ∃ δ : K, ∀ i, (W.eval (BinaryIRSProfile.domain i))^(2^64) =
      W.eval (BinaryIRSProfile.domain i) + δ := by
  let δ := (W.coeff 0)^(2^64) - W.coeff 0
  refine ⟨δ, fun i => ?_⟩
  let z := BinaryIRSProfile.domain i
  let f (n : ℕ) := W.coeff n * z^n
  have expr : W.eval z = ∑ n ∈ insert 0 W.support, f n := by
    have eq : W = ∑ n ∈ W.support, monomial n (W.coeff n) := W.sum_monomial_eq.symm
    conv_lhs => rw [eq,eval_finsetSum]
    by_cases h : 0 ∈ W.support
    · rw [Finset.insert_eq_of_mem h]
      simp only [f,eval_monomial]
    rw [Finset.sum_insert h]
    simp only [f,eval_monomial, notMem_support_iff.mp h,zero_mul,zero_add]
  change (W.eval z)^(2^64) = W.eval z + δ
  rw [expr,← Finset.sum_erase_add _ f (Finset.mem_insert_self _ _),add_pow_char_pow,sum_pow_char_pow]
  have hfix : ∀ n ∈ (insert 0 W.support).erase 0, (f n)^(2^64) = f n := by
    intro n hn
    have hp : 0 < n := Nat.pos_of_ne_zero (Finset.mem_erase.mp hn).1
    unfold f
    rw [mul_pow,hc _ hp,pow_right_comm,show z=BinaryIRSProfile.domain i from rfl,hd]
  rw [Finset.sum_congr rfl hfix,add_assoc]
  congr 1
  simp only [f,pow_zero,mul_one,δ]
  abel

theorem native_coeffs (M L H : K[X]) (src : M = L + H^2048) (ld : L.natDegree = 1024)
    (c : K) (dw : (H - C c * L).natDegree ≤ 512)
    (hf : ∀ i, (M.coeff i)^(2^64) = M.coeff i) :
    ∀ i, 0 < i → ((H-C c*L).coeff i)^(2^64) = (H-C c*L).coeff i := by
  have hi (i : ℕ) (h : 0 < i) : (H.coeff i)^2048 = M.coeff (i*2048) := by
    rw [src,coeff_add,coeff_2048,coeff_eq_zero_of_natDegree_lt (show L.natDegree < i*2048 by omega),zero_add]
  have lo (i : ℕ) (h : 0 < i) (h' : i < 2048) : L.coeff i = M.coeff i := by
    rw [src,coeff_add,coeff_below H _ h h',add_zero]
  have Hf (i : ℕ) (h : 0 < i) : (H.coeff i)^(2^64) = H.coeff i := by
    have hn : ((H.coeff i)^(2^64)-H.coeff i)^2048 = 0 := by
      rw [show (2048:ℕ)=2^11 from rfl,sub_pow_char_pow,pow_right_comm,
        show (2:ℕ)^11=2048 from rfl,hi i h,hf,sub_self]
    exact sub_eq_zero.mp (by by_contra hn'; exact pow_ne_zero 2048 hn' hn)
  have ln : L.coeff 1024 ≠ 0 := by
    rw [← ld]
    exact leadingCoeff_ne_zero.mpr (fun z => by rw [z,natDegree_zero] at ld; contradiction)
  have cf : c^(2^64) = c := by
    have h := coeff_eq_zero_of_natDegree_lt (show (H-C c*L).natDegree < 1024 by omega)
    rw [coeff_sub,coeff_C_mul] at h
    have eq := Hf 1024 (by decide)
    rw [sub_eq_zero.mp h,mul_pow,lo _ (by decide) (by decide),hf] at eq
    rw [lo _ (by decide) (by decide)] at ln
    exact mul_right_cancel₀ ln eq
  intro i h
  by_cases i1 : i ≤ 512
  · rw [coeff_sub,sub_pow_char_pow,Hf i h,coeff_C_mul,mul_pow,cf,lo _ h (by omega),hf]
  rw [coeff_eq_zero_of_natDegree_lt (show (H-C c*L).natDegree < i by omega),zero_pow (by positivity)]

theorem gaps (M L H : K[X]) (src : M = L + H^2048) (ld : L.natDegree = 1024)
    (lin : IsLinearized M) (c : K) (dw : (H - C c * L).natDegree ≤ 512) :
    let W := H - C c * L
    ∀ i, (256 < i ∧ i < 512) ∨ (512 < i ∧ i < 1024) →
      L.coeff i = 0 ∧ (W^2).coeff i = 0 ∧ W.coeff i = 0 := by
  intro W
  have gap (i j : ℕ) (lo : 2^j < i) (hi : i < 2^(j+1)) : M.coeff i = 0 := by
    by_contra nz
    obtain ⟨n,hn⟩ := lin i nz
    rw [hn] at lo hi
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp lo
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp hi
    omega
  have pair (i : ℕ) (p : 128 < i) (q : i < 1024) (a : i ≠ 256) (b : i ≠ 512) :
      L.coeff i = 0 ∧ W.coeff i = 0 := by
    obtain ⟨j,hj,hj'⟩ : ∃ j, 2^j < i ∧ i < 2^(j+1) := by
      rcases lt_or_gt_of_ne a with h|h
      · exact ⟨7, by omega, by omega⟩
      rcases lt_or_gt_of_ne b with h'|h'
      · exact ⟨8, by omega, by omega⟩
      · exact ⟨9, by omega, by omega⟩
    have l0 := gap i j hj hj'
    rw [src,coeff_add,coeff_below H i (by omega) (by omega),add_zero] at l0
    have h0 := gap (i*2048) (j+11)
      (by rw [pow_add]; exact Nat.mul_lt_mul_of_pos_right hj (by positivity))
      (by rw [show j+11+1=j+1+11 by omega,pow_add _ _ 11]; exact Nat.mul_lt_mul_of_pos_right hj' (by positivity))
    rw [src,coeff_add,coeff_2048,coeff_eq_zero_of_natDegree_lt (show L.natDegree < i*2048 by omega),zero_add] at h0
    have hn : H.coeff i = 0 := by by_contra n; exact pow_ne_zero _ n h0
    exact ⟨l0, by rw [show W=H-C c*L from rfl,coeff_sub,hn,coeff_C_mul,l0,mul_zero,sub_zero]⟩
  intro i h
  obtain ⟨l0,w0⟩ := pair i (by omega) (by omega) (by omega) (by omega)
  refine ⟨l0,?_,w0⟩
  have eq : W = ∑ n ∈ W.support, monomial n (W.coeff n) := W.sum_monomial_eq.symm
  rw [eq,show (2:ℕ)=2^1 from rfl,sum_pow_char_pow,finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro n hn
  have ne : i ≠ n*2 := fun h' =>
    mem_support_iff.mp hn (pair n (by omega) (by omega) (by omega) (by omega)).2
  rw [monomial_pow,coeff_monomial,pow_one,Finsupp.single_eq_of_ne ne]

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cycle
