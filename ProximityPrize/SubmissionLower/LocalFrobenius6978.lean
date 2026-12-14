import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.PortFoundation
set_option Elab.async false
set_option autoImplicit true
section
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace Koala6978LocalFrobenius
noncomputable section
open Polynomial K1 FrobeniusLocator ProximityPrize.Benchmark
open scoped BigOperators
theorem eval_unit_of_dvd {P Q : (Polynomial K)} (h : P ∣ Q) {a : K}
    (hu : Q.eval a ≠ 0) : P.eval a ≠ 0 := by
  obtain ⟨L, rfl⟩ := h
  rw [eval_mul] at hu
  exact left_ne_zero_of_mul hu
private def conjugate : ℕ → (Polynomial K) → (Polynomial K)
  | 0, P => P
  | n+1, P => (conjugate n P).map twist
private theorem conjugate_six (P : (Polynomial K)) : conjugate 6 P = P := by
  have iter (n : ℕ) : conjugate n P = P.map (iterateFrobenius K p n) := by
    induction n with
    | zero => simp [conjugate]
    | succ n ih =>
      rw [conjugate, ih, map_map, add_comm n 1,
        iterateFrobenius_add K p 1 n, iterateFrobenius_one, twist]
  have card : Fintype.card K = p^6 := KoalaBear.card_ext6
  have hs : iterateFrobenius K p 6 = RingHom.id K := by
    apply RingHom.ext
    intro x
    change x ^ p ^ 6 = x
    rw [← card]
    exact FiniteField.pow_card x
  rw [iter, hs, map_id]
theorem twist_node (i : I) : twist (node i) = node i := Native.native_domain_fixed i
theorem eval_twist (P : (Polynomial K)) (i : I) : (P.map twist).eval (node i) = twist (P.eval (node i)) :=
  Strata.eval_coefficient_map twist P (node i) (twist_node i)
private theorem conjugate_nodes {W : (Polynomial K)} (hu : ∀ i, W.eval (node i) ≠ 0)
    (n : ℕ) (i : I) : (conjugate n W).eval (node i) ≠ 0 := by
  induction n with
  | zero => exact hu i
  | succ n ih => rw [conjugate, eval_twist]; exact (map_ne_zero twist).mpr ih
private theorem conjugate_dvd {W T : (Polynomial K)} (h : W ∣ T) (ht : T.map twist = T)
    (n : ℕ) : conjugate n W ∣ T := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [conjugate, ← ht]
    exact Polynomial.map_dvd twist ih
theorem invariant_multiple (W : (Polynomial K)) (hu : ∀ i, W.eval (node i) ≠ 0) :
    ∃ L C₀ : (Polynomial K), L = W * C₀ ∧ L.map twist = L ∧ (∀ i, L.eval (node i) ≠ 0) ∧
      ∀ N : (Polynomial K), (W*N).map twist = W*N → ∃ S : (Polynomial K), S.map twist = S ∧ N = C₀*S := by
  classical
  let f := fun j : Fin 6 => conjugate j.val W
  let rawL := Finset.univ.lcm f
  let L := normalize rawL
  have hdiv (j : Fin 6) : f j ∣ L :=
    dvd_normalize_iff.mpr (Finset.dvd_lcm (Finset.mem_univ j))
  have hnode (i : I) : L.eval (node i) ≠ 0 := by
    apply eval_unit_of_dvd (normalize_dvd_iff.mpr (show Finset.univ.lcm f ∣ ∏ j, f j from Finset.lcm_dvd (fun j hj => Finset.dvd_prod_of_mem f hj)))
    rw [eval_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun j _ => conjugate_nodes hu j.val i)
  have hne : L ≠ 0 := fun h => hnode 0 (by rw [h, eval_zero])
  have hm : L.Monic := monic_normalize (by simpa [L] using hne)
  have hcross : L ∣ L.map twist := by
    apply normalize_dvd_iff.mpr
    apply Finset.lcm_dvd
    intro j _
    have step (i : Fin 6) : conjugate (i.val+1) W ∣ L.map twist :=
      Polynomial.map_dvd twist (hdiv i)
    by_cases hz : j.val = 0
    · change conjugate j.val W ∣ _
      rw [hz]
      change W ∣ _
      simpa only [show (5 : Fin 6).val+1 = 6 by decide, conjugate_six] using step 5
    · let i : Fin 6 := ⟨j.val-1, by omega⟩
      have hi : i.val+1 = j.val := by dsimp [i]; omega
      simpa only [hi, f] using step i
  have hfix : L.map twist = L := (eq_of_dvd_of_natDegree_le_of_leadingCoeff hcross
    natDegree_map_le (hm.trans (hm.map twist).symm)).symm
  obtain ⟨C₀, hc⟩ := hdiv 0
  change L = W * C₀ at hc
  refine ⟨L, C₀, hc, hfix, hnode, ?_⟩
  intro N ht
  have hL : L ∣ W*N := normalize_dvd_iff.mpr (Finset.lcm_dvd (fun j _ =>
    conjugate_dvd (dvd_mul_right W N) ht j.val))
  obtain ⟨S, hs⟩ := hL
  refine ⟨S, ?_, ?_⟩
  · apply mul_left_cancel₀ hne
    rw [hs, Polynomial.map_mul, hfix] at ht
    exact ht
  · have hW : W ≠ 0 := fun h => hu 0 (by rw [h, eval_zero])
    apply mul_left_cancel₀ hW
    simpa only [hc, mul_assoc] using hs
end
end Koala6978LocalFrobenius
end
section
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
namespace Koala6978LocalFrobenius
noncomputable section
open Polynomial K1 FrobeniusLocator ProximityPrize.Benchmark
theorem eq_on_puncture {deleted : Finset I} {P Q : (Polynomial K)} {d : ℕ}
    (hroom : d + deleted.card ≤ 262144) (hP : P.natDegree < d) (hQ : Q.natDegree < d)
    (hn : ∀ i ∉ deleted, P.eval (node i) = Q.eval (node i)) : P = Q := by
  classical
  apply sub_eq_zero.mp
  by_contra hne
  have hcount := Strata.root_nodes_card_le node IRSProfile.domain.injective (P-Q) hne
    (Finset.univ \ deleted) (by
      intro i hi
      rw [eval_sub, hn i (Finset.mem_sdiff.mp hi).2, sub_self])
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    IRSProfile.card_index] at hcount
  have h := natDegree_sub_le P Q
  omega
theorem natDegree_lt_of_degree_lt_pos {P : (Polynomial K)} {n : ℕ} (hn : 0 < n) (hd : P.degree < n) :
    P.natDegree < n := by
  by_cases h : P = 0
  · simpa [h] using hn
  exact (natDegree_lt_iff_degree_lt h).mpr hd
private theorem top_amplitude {A : Fin 2 → (Polynomial K)} (hp : IsCoprime (A 0) (A 1)) :
    ∃ j, A j ≠ 0 ∧ (A j).natDegree = max (A 0).natDegree (A 1).natDegree := by
  by_cases h0 : A 0 = 0
  · exact ⟨1,hp.ne_zero_or_ne_zero.resolve_left (not_not.mpr h0),by simp [h0]⟩
  by_cases h1 : A 1 = 0
  · exact ⟨0,h0,by simp [h1]⟩
  rcases le_total (A 0).natDegree (A 1).natDegree with h|h
  · exact ⟨1,h1,(max_eq_right h).symm⟩
  · exact ⟨0,h0,(max_eq_left h).symm⟩
theorem cancel_pair (deleted : Finset I) (w : I → K) (A P : Fin 2 → (Polynomial K)) (d s : ℕ)
    (hs : max (A 0).natDegree (A 1).natDegree = s) (hcop : IsCoprime (A 0) (A 1))
    (hpos : 0 < d) (hroom : d+2*s+deleted.card ≤ 262144)
    (hP : ∀ j, (P j).natDegree < d+s)
    (hn : ∀ i ∉ deleted, ∀ j, (P j).eval (node i) = (A j).eval (node i) * w i) :
    ∃ leftLift : (Polynomial K), leftLift.natDegree < d ∧ ∀ i ∉ deleted, leftLift.eval (node i) = w i := by
  have hA0 : (A 0).natDegree ≤ s := hs ▸ le_max_left _ _
  have hA1 : (A 1).natDegree ≤ s := hs ▸ le_max_right _ _
  have cross : A 1 * P 0 = A 0 * P 1 := by
    apply eq_on_puncture hroom
    · exact natDegree_mul_le.trans_lt (by have := hP 0; omega)
    · exact natDegree_mul_le.trans_lt (by have := hP 1; omega)
    · intro i hi
      simp only [eval_mul, hn i hi]
      ring
  obtain ⟨j,hj,hjs⟩ := top_amplitude hcop
  obtain ⟨x,y,hxy⟩ := hcop
  let leftLift := x * P 0 + y * P 1
  have eqj : leftLift * A j = P j := by
    unfold leftLift
    fin_cases j
    · change (x*P 0 + y*P 1) * A 0 = P 0
      linear_combination P 0 * hxy - y * cross
    · change (x*P 0 + y*P 1) * A 1 = P 1
      linear_combination P 1 * hxy + x * cross
  refine ⟨leftLift, ?_, ?_⟩
  · by_cases hY : leftLift = 0
    · simpa [hY] using hpos
    have hd := natDegree_mul hY hj
    rw [eqj,hjs,hs] at hd
    have := hP j
    omega
  · intro i hi
    have h := congrArg (eval (node i)) hxy
    simp only [eval_add, eval_mul, eval_one] at h
    simp only [leftLift, eval_add, eval_mul, hn i hi]
    linear_combination w i * h
end
end Koala6978LocalFrobenius
end
section
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace Koala6978LocalFrobenius
noncomputable section
open Polynomial K1 FrobeniusLocator
theorem coprime_factor_of_label {E Q P c a S : (Polynomial K)} {z : K} (hz : z ≠ 0)
    (reduced : IsCoprime Q E) (hid : E * P - C z * Q = c * a * S) :
    IsCoprime E c := by
  obtain ⟨x,y,hxy⟩ := reduced
  have inv : C z⁻¹ * C z = (1 : (Polynomial K)) := by rw [← C_mul, inv_mul_cancel₀ hz, C_1]
  have eqQ : Q = C z⁻¹ * (E * P - c * a * S) := by
    have he : C z * Q = E * P - c * a * S := by linear_combination -hid
    rw [← he, ← mul_assoc, inv, one_mul]
  rw [eqQ] at hxy
  exact ⟨x * C z⁻¹ * P + y, -(x * C z⁻¹ * a * S), by linear_combination hxy⟩
end
end Koala6978LocalFrobenius
end
