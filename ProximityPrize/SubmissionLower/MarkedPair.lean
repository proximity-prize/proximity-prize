import ProximityPrize.SubmissionLower.MarkedBridge
import ProximityPrize.SubmissionLower.DD2406

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala6980.Marked
open Finset Polynomial
open K1 (K)
open K1_14 (Shape Jet jetAt)
open K1_14_1 (PoleData CRTLift evaluated MarkResidues nodeL)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open _root_.Lower6960 _root_.Research6969 Research6966
open Far6969RescueGeometry (Model Family word)
open Koala6978.Band78.RescueCore
open Koala6978.Band78.RescueSpecsCore
open Koala6978.Band78A1.PairBanks
open Koala6980.Filtration
open scoped Classical
noncomputable section

open K1_14_2 (UsesSeed)
private theorem mkBitmask (m : ℕ) (P : ∀ i, i < m → Prop) :
    ∃ mask : ℕ, mask < 2 ^ m ∧ ∀ i (hi : i < m), (((mask >>> i) &&& 1) == 1) = true ↔ P i hi := by
  induction m with
  | zero => exact ⟨0, by decide, fun i hi => by omega⟩
  | succ n ih =>
    obtain ⟨m0, hm0, hiff⟩ := ih (fun i hi => P i (Nat.lt_succ_of_lt hi))
    let bit : ℕ := if P n (Nat.lt_succ_self n) then 1 else 0
    refine ⟨m0 + bit * 2 ^ n, ?_, ?_⟩
    · have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
      dsimp [bit]; split_ifs <;> omega
    · intro i hi
      by_cases hin : i = n
      · subst hin
        have hdiv : (m0 + bit * 2 ^ i) / 2 ^ i = bit := by
          rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hm0, Nat.zero_add]
        change (((m0 + bit * 2 ^ i) >>> i) &&& 1 == 1) = true ↔ _
        rw [Nat.shiftRight_eq_div_pow, hdiv]
        dsimp [bit]; split_ifs with hp <;> simp [hp]
      · have hlt : i < n := by omega
        have hpow : 2 ^ n = 2 ^ i * 2 ^ (n - i) := by rw [← Nat.pow_add, Nat.add_sub_cancel' hlt.le]
        have hdiv : (m0 + bit * 2 ^ n) / 2 ^ i = m0 / 2 ^ i + bit * 2 ^ (n - i) := by
          rw [hpow, show bit * (2 ^ i * 2 ^ (n - i)) = bit * 2 ^ (n - i) * 2 ^ i by ring, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide))]
        have heven : (bit * 2 ^ (n - i)) % 2 = 0 := by
          obtain ⟨k, hk⟩ : ∃ k, n - i = k + 1 := ⟨n - i - 1, by omega⟩
          rw [hk, Nat.pow_succ, ← Nat.mul_assoc]; exact Nat.mul_mod_left _ 2
        have hand : ((m0 + bit * 2 ^ n) >>> i) &&& 1 = (m0 >>> i) &&& 1 := by
          rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hdiv, Nat.and_one_is_mod, Nat.and_one_is_mod]; omega
        rw [hand]; exact hiff i hlt

private theorem testBit_eq_bit {mask i : ℕ} : mask.testBit i = (((mask >>> i) &&& 1) == 1) := by
  rw [Nat.testBit, Nat.one_and_eq_mod_two, Nat.and_one_is_mod]
  cases h : (mask >>> i) % 2 with
  | zero => rfl
  | succ k =>
    have hlt : (mask >>> i) % 2 < 2 := Nat.mod_lt _ (by decide)
    have hk : k = 0 := by omega
    subst hk; rfl

private theorem isRelPrime_of_not_associated {G₁ G₂ : Jet}
    (p1 : Prime G₁) (p2 : Prime G₂) (hna : ¬ Associated G₁ G₂) : IsRelPrime G₁ G₂ := by
  intro d hd1 hd2
  by_contra hnu
  have ha1 : Associated d G₁ := (p1.irreducible.isUnit_or_isUnit (exists_eq_mul_right_of_dvd hd1).choose_spec).resolve_left hnu |> fun hu => ⟨hu.unit, (exists_eq_mul_right_of_dvd hd1).choose_spec.symm⟩
  have ha2 : Associated d G₂ := (p2.irreducible.isUnit_or_isUnit (exists_eq_mul_right_of_dvd hd2).choose_spec).resolve_left hnu |> fun hu => ⟨hu.unit, (exists_eq_mul_right_of_dvd hd2).choose_spec.symm⟩
  exact hna (ha1.symm.trans ha2)

private theorem usesSeed_of_sd1 {G : Jet} (h : 1 ≤ seedDegree G) : UsesSeed G := by
  by_contra hno
  have h0 : seedDegree G = 0 :=
    Nat.le_zero.mp ((K1_14_2_2_2_1.seedDegree_le G 0).2 fun j' i' => by by_contra hpos; exact hno ⟨j', i', by omega⟩)
  omega


/-- The slots without an available DD row form an independent set. -/
theorem markedPair {u del} {M : Model u del} {Γ : Finset K} (_F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2407 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2599)
    (m : ℕ) (clsG : ∀ i : ℕ, i < m → Jet)
    (clsPhys : ∀ i (h : i < m), HelperPhysicalModel.Model Crt (clsG i h))
    {smax : ∀ i : ℕ, i < m → ℕ}
    (clsSpec : ∀ i (h : i < m),
        Prime (clsG i h) ∧ (clsG i h).natDegree = 1 ∧
        2 ≤ jetDegree (clsG i h) ∧ jetDegree (clsG i h) ≤ 7 ∧
        1 ≤ seedDegree (clsG i h) ∧ seedDegree (clsG i h) ≤ smax i h ∧
        jetDegree (clsG i h) * 128452 - 1 ≤ RawPhysicalDegree.weight
          (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) (clsPhys i h).raw)
    (clsNotAssoc : ∀ i (hi : i < m) j (hj : j < m),
      i ≠ j → ¬ Associated (clsG i hi) (clsG j hj))
    (t : Fin 7) :
    ∃ bad : ℕ, bad < 2^m ∧
      (∀ i (hi : i < m), bad.testBit i = false →
        HasRows (M := M) Crt (clsG i hi) (some t)) ∧
      ∀ i j (hi : i < m) (hj : j < m), i ≠ j →
        bad.testBit i = true → bad.testBit j = true →
        ¬ PairEdgeDD t (jetDegree (clsG i hi)) (seedDegree (clsG i hi))
          (jetDegree (clsG j hj)) (seedDegree (clsG j hj)) := by
  obtain ⟨bad,hlt,hmask⟩ := mkBitmask m
    (fun i h => ¬ HasRows (M := M) Crt (clsG i h) (some t))
  have hb (i : ℕ) (h : i < m) : bad.testBit i = true ↔
      ¬ HasRows (M := M) Crt (clsG i h) (some t) := by
    rw [testBit_eq_bit]
    exact hmask i h
  refine ⟨bad,hlt,?_,?_⟩
  · intro i him hfalse
    by_contra hm
    have := (hb i him).mpr hm
    simp [hfalse] at this
  intro i j him hjm hne hbi hbj hedge
  have si := clsSpec i him
  have sj := clsSpec j hjm
  rcases avoiding_DD t (by omega) hi Crt (word M) (clsPhys i him) (clsPhys j hjm)
    si.1.irreducible sj.1.irreducible (isRelPrime_of_not_associated si.1 sj.1 (clsNotAssoc i him j hjm hne))
    (by omega) (by omega) (usesSeed_of_sd1 si.2.2.2.2.1) (usesSeed_of_sd1 sj.2.2.2.2.1)
    si.2.2.2.2.2.2 sj.2.2.2.2.2.2 si.2.2.1 sj.2.2.1 hedge with h1 | h2
  · apply (hb i him).mp hbi
    simpa only [HasRows, more, List.mem_singleton, forall_eq] using h1
  · apply (hb j hjm).mp hbj
    simpa only [HasRows, more, List.mem_singleton, forall_eq] using h2

#print axioms markedPair
end
end Koala6980.Marked
