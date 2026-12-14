import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaTerminalTransportBonuses6407
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1Hasse2

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5500

local notation (priority := high) "X" => Polynomial.X

/-! ## Section 1: Characteristic-2 Hasse derivative algebra -/

section CharTwoHasse

variable {F : Type*} [Field F] [CharP F 2]

theorem order43_cap (M J E source : F[X]) (i : ℕ)
    (hlin : ∀ n : ℕ, M.coeff n ≠ 0 → ∃ r : ℕ, n = 2 ^ r)
    (hloc : J = M * E + source) (b : ℕ)
    (e : E.natDegree ≤ b) (s : source.natDegree ≤ b) :
    (hasseD i J E).natDegree ≤ E.natDegree + b := by
  let ℓ := 2 ^ (0 : ℕ)
  have hid := hasseD_pow_locator_identity M J E source 0 i (by simpa using hloc)
  change (hasseD i J E) ^ ℓ = _ at hid
  have hdeg_lhs : ((hasseD i J E) ^ ℓ).natDegree = ℓ * (hasseD i J E).natDegree :=
    natDegree_pow _ _
  have hdeg1 : (E ^ ℓ * hasseDeriv (i * ℓ) source).natDegree ≤ ℓ * E.natDegree + source.natDegree := by
    calc (E ^ ℓ * hasseDeriv (i * ℓ) source).natDegree
        ≤ (E ^ ℓ).natDegree + (hasseDeriv (i * ℓ) source).natDegree := natDegree_mul_le
      _ ≤ ℓ * E.natDegree + source.natDegree := by
          rw [natDegree_pow]; exact Nat.add_le_add_left (natDegree_hasseDeriv_le _ _) _
  have hdeg2 : ((hasseDeriv i E) ^ ℓ * source).natDegree ≤ ℓ * E.natDegree + source.natDegree := by
    calc ((hasseDeriv i E) ^ ℓ * source).natDegree
        ≤ ((hasseDeriv i E) ^ ℓ).natDegree + source.natDegree := natDegree_mul_le
      _ = ℓ * (hasseDeriv i E).natDegree + source.natDegree := by rw [natDegree_pow]
      _ ≤ ℓ * E.natDegree + source.natDegree :=
          Nat.add_le_add_right (Nat.mul_le_mul_left ℓ (natDegree_hasseDeriv_le i E)) _
  have hdeg_sum :
      (∑ k ∈ Finset.Icc 1 i, hasseDeriv (k * ℓ) M * (hasseDeriv (i - k) E) ^ ℓ).natDegree ≤
        ℓ * E.natDegree := by
    apply natDegree_sum_le_of_forall_le
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hpos : 0 < k * ℓ := Nat.mul_pos (by omega) (by positivity)
    have hM0 := hasseDeriv_linearized_natDegree_le_zero M hlin (k * ℓ) hpos
    calc (hasseDeriv (k * ℓ) M * (hasseDeriv (i - k) E) ^ ℓ).natDegree
        ≤ (hasseDeriv (k * ℓ) M).natDegree + ((hasseDeriv (i - k) E) ^ ℓ).natDegree := natDegree_mul_le
      _ ≤ 0 + ℓ * (hasseDeriv (i - k) E).natDegree := by
          rw [natDegree_pow]; exact Nat.add_le_add_right hM0 _
      _ ≤ ℓ * E.natDegree := by
          rw [zero_add]; exact Nat.mul_le_mul_left ℓ (natDegree_hasseDeriv_le _ E)
  have hdeg3 :
      (E ^ ℓ * ∑ k ∈ Finset.Icc 1 i, hasseDeriv (k * ℓ) M * (hasseDeriv (i - k) E) ^ ℓ).natDegree ≤
        2 * (ℓ * E.natDegree) := by
    calc _ ≤ (E ^ ℓ).natDegree +
            (∑ k ∈ Finset.Icc 1 i, hasseDeriv (k * ℓ) M * (hasseDeriv (i - k) E) ^ ℓ).natDegree :=
          natDegree_mul_le
      _ ≤ ℓ * E.natDegree + ℓ * E.natDegree := by
          rw [natDegree_pow]; exact Nat.add_le_add_left hdeg_sum _
      _ = 2 * (ℓ * E.natDegree) := by ring
  have htot : ((hasseD i J E) ^ ℓ).natDegree ≤ E.natDegree + b := by
    rw [hid]
    refine (natDegree_add_le _ _).trans ?_
    have ha := (natDegree_add_le (E ^ ℓ * hasseDeriv (i * ℓ) source)
      ((hasseDeriv i E) ^ ℓ * source)).trans (max_le hdeg1 hdeg2)
    have hden : ℓ * E.natDegree ≤ b := by simpa [ℓ] using e
    exact max_le (ha.trans (by omega)) (hdeg3.trans (by omega))
  simpa [ℓ] using htot

/-- Multiplication by a Frobenius power is scalar through the first q-1 orders,
then yields exactly the derivative of its base at order q. -/
theorem order43_frob (P U : F[X]) (k i : ℕ) (hi : i ≤ 2 ^ k) :
    hasseDeriv i (P ^ (2 ^ k) * U) =
      P ^ (2 ^ k) * hasseDeriv i U +
        if i = 2 ^ k then P.derivative ^ (2 ^ k) * U else 0 := by
  have hp : 0 < 2 ^ k := by positivity
  rw [hasseDeriv_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [Finset.sum_range_succ']
  simp only [hasseDeriv_zero, LinearMap.id_apply, Nat.sub_zero]
  rw [add_comm]
  congr 1
  split_ifs with h
  · rw [Finset.sum_eq_single_of_mem (i - 1) (Finset.mem_range.mpr (by omega))]
    · have h1 : i - 1 + 1 = 1 * 2 ^ k := by omega
      rw [h1, hasseDeriv_pow_two_pow_mul, hasseDeriv_one, one_mul, h, Nat.sub_self,
        hasseDeriv_zero, LinearMap.id_apply]
    · intro a ha han
      have hh := Finset.mem_range.mp ha
      rw [hasseDeriv_pow_two_pow_of_not_dvd k (a+1)
        (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)), zero_mul]
  · apply Finset.sum_eq_zero
    intro a ha
    have hh := Finset.mem_range.mp ha
    rw [hasseDeriv_pow_two_pow_of_not_dvd k (a+1)
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)), zero_mul]

theorem order43_step (x : F) (J E : F[X]) (hn : J ≠ 0) (hu : E.eval x ≠ 0)
    (k : ℕ) (hd : 2 ^ k ∣ J.rootMultiplicity x) (hz : hasseD (2 ^ k) J E = 0) :
    2 ^ (k+1) ∣ J.rootMultiplicity x := by
  obtain ⟨U, hU⟩ := pow_rootMultiplicity_dvd J x
  have hu' : U.eval x ≠ 0 := by
    intro h
    apply (rootMultiplicity_le_iff hn x _).mp le_rfl
    rw [pow_succ]
    obtain ⟨v,hv⟩ := (dvd_iff_isRoot.mpr (show IsRoot U x from h))
    exact ⟨v, hU.trans (by rw [hv,mul_assoc])⟩
  obtain ⟨d,hd⟩ := hd
  by_contra hb
  have ho : d % 2 = 1 := by
    by_contra hc
    apply hb
    refine ⟨d / 2, ?_⟩
    rw [hd,pow_succ,mul_assoc]
    exact congrArg (fun a : ℕ => 2 ^ k * a) (show d = 2 * (d / 2) by omega)
  let T := X - C x
  let A := T ^ (d/2)
  have heq : J = A ^ (2 ^ (k+1)) * (T ^ (2 ^ k) * U) := by
    change J = (T ^ (d/2)) ^ (2 ^ (k+1)) * (T ^ (2 ^ k) * U)
    rw [← mul_assoc, ← pow_mul, ← pow_add]
    have hh : d / 2 * 2 ^ (k+1) + 2 ^ k = J.rootMultiplicity x := by
      rw [hd,pow_succ]
      calc _ = 2 ^ k * (2 * (d/2) + 1) := by ring
           _ = _ := congrArg (fun a : ℕ => 2 ^ k * a) (by omega)
    rw [hh]
    exact hU
  have hnA : A ^ (2 ^ (k+1)) ≠ 0 := by
    intro hc
    rw [heq,hc,zero_mul] at hn
    contradiction
  have hlt : 2 ^ k < 2 ^ (k+1) := by
    have hp : 0 < 2 ^ k := by positivity
    rw [pow_succ]; omega
  unfold hasseD at hz
  rw [heq,order43_frob _ _ (k+1) _ hlt.le,ite_eq_right hlt.ne,add_zero,
    order43_frob _ _ k _ le_rfl, ite_eq_left rfl] at hz
  have ht : T.derivative = 1 := by simp [T]
  rw [ht,one_pow,one_mul,mul_left_comm E, mul_assoc (A ^ _), ← mul_add] at hz
  have hcancel := (mul_eq_zero.mp hz).resolve_left hnA
  have hp : 2 ^ k ≠ 0 := by positivity
  have hx := congrArg (eval x) hcancel
  simp [T,eval_mul,eval_pow,eval_add,eval_sub,zero_pow hp, hu,hu'] at hx

theorem order43_div (x : F) (J E : F[X]) (hn : J ≠ 0) (hu : E.eval x ≠ 0)
    (k : ℕ) (hz : ∀ i : ℕ, i < k → hasseD (2 ^ i) J E = 0) :
    2 ^ k ∣ J.rootMultiplicity x := by
  induction k with
  | zero => simp
  | succ k ih => exact order43_step x J E hn hu k (ih fun i hi => hz i (by omega)) (hz k (by omega))

theorem order43_loss (x : F) (U : F[X]) (n i : ℕ) :
    (X-C x) ^ (n-i) ∣ hasseDeriv i ((X-C x)^n * U) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    cases i with
    | zero => simp only [Nat.sub_zero,hasseDeriv_zero,LinearMap.id_apply,← mul_assoc,← pow_succ']; exact dvd_mul_right _ _
    | succ i =>
      rw [hasseDeriv_mul]
      apply Finset.dvd_sum
      rintro ⟨a,b⟩ hab
      have h : a + b = i+1 := Finset.mem_antidiagonal.mp hab
      change (X-C x) ^ (n+1-(i+1)) ∣ hasseDeriv a (X-C x) * hasseDeriv b ((X-C x)^n * U)
      rcases a with _|(_|a)
      · have hb : b = i+1 := by omega
        rw [hasseDeriv_zero,LinearMap.id_apply,hb]
        apply dvd_trans (pow_dvd_pow _ (show n+1-(i+1) ≤ n-(i+1)+1 by omega))
        rw [pow_succ']
        exact mul_dvd_mul dvd_rfl (ih _)
      · have hb : b = i := by omega
        rw [hb, Nat.succ_sub_succ_eq_sub]
        exact dvd_mul_of_dvd_right (ih _) _
      · rw [map_sub, hasseDeriv_X _ (by omega), hasseDeriv_C _ _ (by omega)]
        simp

theorem order43_R (x : F) (J E : F[X]) (i : ℕ) (hn : hasseD i J E ≠ 0) :
    J.rootMultiplicity x ≤ (hasseD i J E).rootMultiplicity x + i := by
  apply Nat.sub_le_iff_le_add.mp
  apply (le_rootMultiplicity_iff hn).mpr
  obtain ⟨U,hu⟩ := pow_rootMultiplicity_dvd J x
  apply dvd_add
  · apply dvd_mul_of_dvd_right
    have hh := order43_loss x U (J.rootMultiplicity x) i
    rwa [← hu] at hh
  · exact dvd_mul_of_dvd_left ((pow_dvd_pow _ (Nat.sub_le _ _)).trans (pow_rootMultiplicity_dvd J x)) _
end CharTwoHasse
end ProximityPrize.SubmissionBinaryLower.B6430Wall1Hasse2


