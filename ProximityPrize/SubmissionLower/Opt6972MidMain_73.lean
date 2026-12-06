import ProximityPrize.SubmissionLower.R6970Height2313Main_73

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2000000

/-!
Pure-`Nat` single-pass verifier for `Research6970.Height2313.Lower6960.Prefix6969Main.Pricing.heightBound`
at `Band.near`, replacing per-stage `ℚ` `height_from_critical` checks with 3 pure-`Nat` `Nat.ble` tests.
-/

namespace Opt6972MidMain

open K1 (p)
open Research6970.Height2313.Lower6960.Prefix6969Main (Band Plan Pricing)
open Research6970.Height2313.Lower6960.Prefix6969Main.Pricing
  (heightBound height_from_critical linear quadratic)

abbrev D_near : ℕ := 8311710353
abbrev S_near : ℕ := 6472216029250850
abbrev C_near : ℕ := 3236084887825529
abbrev P1 : ℕ := 2130706434

private theorem P1_eq : (P1 : ℚ) = ((p + 1 : ℕ) : ℚ) := by
  unfold P1 K1.p; norm_num

private theorem linear_near_eq (a : ℕ) :
    linear Band.near a =
      (((P1 : ℚ) * S_near + (a : ℚ) * C_near) / ((P1 : ℚ) * D_near)) := by
  have h0 : linear Band.near a =
      2 * (1 + 2 * Band.lambda .near) - (a : ℚ) / ((p + 1 : ℕ) : ℚ) * (Band.mu .near - (1 + 2 * Band.lambda .near)) := rfl
  rw [h0]
  unfold Band.lambda Band.mu Band.last K1.p
  dsimp only [D_near, S_near, C_near, P1]
  norm_num; ring

private theorem quadratic_near_eq (a : ℕ) :
    quadratic Band.near a =
      ((a : ℚ) * S_near / ((P1 : ℚ) * D_near)) := by
  have h0 : quadratic Band.near a =
      (a : ℚ) / ((p + 1 : ℕ) : ℚ) * (2 * (1 + 2 * Band.lambda .near)) := rfl
  rw [h0]
  unfold Band.lambda Band.last K1.p
  dsimp only [D_near, S_near, P1]
  norm_num; ring

private theorem curveUnit_near_eq (k : ℕ) :
    Band.near.curveUnit k = ((S_near : ℚ) * (k : ℚ) - (C_near : ℚ)) / (D_near : ℚ) := by
  have h0 : Band.near.curveUnit k =
      (2 * (k : ℚ) - 1) * (1 + 2 * (((262144 : ℕ) : ℚ) / ((179701 : ℕ) : ℚ)) * ((133448 : ℕ) : ℚ)) +
      ((262144 - 133448 : ℕ) : ℚ) / ((179701 - 133448 : ℕ) : ℚ) := rfl
  rw [h0]
  dsimp only [D_near, S_near, C_near]
  norm_num; ring

/-- Pure-`Nat` verification of all 3 conditions of `Pricing.height_from_critical Band.near a k h`. -/
def heightCritOk (a k h : ℕ) : Bool :=
  let lhs := Nat.add (Nat.mul P1 S_near) (Nat.mul a C_near)
  let aS := Nat.mul a S_near
  Nat.blt 0 k && Nat.ble k 80 &&
  (Nat.beq k 1 || Nat.ble (Nat.mul aS (Nat.sub (Nat.mul 2 k) 1)) lhs) &&
  (Nat.beq k 80 || Nat.ble lhs (Nat.mul aS (Nat.add (Nat.mul 2 k) 1))) &&
  (Nat.ble P1 (Nat.mul a k) ||
    Nat.ble (Nat.mul (Nat.sub P1 (Nat.mul a k)) (Nat.sub (Nat.mul S_near k) C_near))
      (Nat.mul (Nat.mul h P1) D_near))

theorem height_of_crit_fast (a k h : ℕ) (hok : heightCritOk a k h = true) :
    heightBound Band.near a ≤ (h : ℚ) := by
  unfold heightCritOk at hok
  dsimp only at hok
  simp only [Bool.and_eq_true, Bool.or_eq_true, and_assoc] at hok
  obtain ⟨hk0, hk80, hleft, hright, htop⟩ := hok
  replace hk0 : 0 < k := Nat.blt_eq.mp hk0
  replace hk80 : k ≤ 80 := Nat.le_of_ble_eq_true hk80
  have hPD : (0 : ℚ) < (P1 : ℚ) * (D_near : ℚ) := by unfold P1 D_near; norm_num
  have hD : (0 : ℚ) < (D_near : ℚ) := by unfold D_near; norm_num
  have hP : (0 : ℚ) < (P1 : ℚ) := by unfold P1; norm_num
  apply height_from_critical Band.near a k h hk0 hk80
  · rcases hleft with h1 | hle
    · exact Or.inl (Nat.eq_of_beq_eq_true h1)
    · right
      rw [linear_near_eq, quadratic_near_eq]
      have h1 : 1 ≤ 2 * k := by omega
      have hle' : ((a * S_near * (2 * k - 1) : ℕ) : ℚ) ≤ ((P1 * S_near + a * C_near : ℕ) : ℚ) := by
        exact_mod_cast Nat.le_of_ble_eq_true hle
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h1] at hle'
      push_cast at hle'
      have hsub : ((P1 : ℚ) * S_near + (a : ℚ) * C_near) / ((P1 : ℚ) * D_near) -
          ((a : ℚ) * S_near / ((P1 : ℚ) * D_near)) * (2 * (k : ℚ) - 1) =
          (((P1 : ℚ) * S_near + (a : ℚ) * C_near) - (a : ℚ) * S_near * (2 * (k : ℚ) - 1)) / ((P1 : ℚ) * D_near) := by
        ring
      rw [hsub]
      exact div_nonneg (by dsimp only [P1, S_near, C_near] at hle' ⊢; norm_num at hle' ⊢; linarith) hPD.le
  · rcases hright with h80 | hle
    · exact Or.inl (Nat.eq_of_beq_eq_true h80)
    · right
      rw [linear_near_eq, quadratic_near_eq]
      have hle' : ((P1 * S_near + a * C_near : ℕ) : ℚ) ≤ ((a * S_near * (2 * k + 1) : ℕ) : ℚ) := by
        exact_mod_cast Nat.le_of_ble_eq_true hle
      push_cast at hle'
      have hsub : ((P1 : ℚ) * S_near + (a : ℚ) * C_near) / ((P1 : ℚ) * D_near) -
          ((a : ℚ) * S_near / ((P1 : ℚ) * D_near)) * (2 * (k : ℚ) + 1) =
          (((P1 : ℚ) * S_near + (a : ℚ) * C_near) - (a : ℚ) * S_near * (2 * (k : ℚ) + 1)) / ((P1 : ℚ) * D_near) := by
        ring
      rw [hsub]
      exact div_nonpos_of_nonpos_of_nonneg (by dsimp only [P1, S_near, C_near] at hle' ⊢; norm_num at hle' ⊢; linarith) hPD.le
  · rw [← P1_eq, curveUnit_near_eq]
    have hCk : C_near ≤ S_near * k := by
      have : C_near ≤ S_near := by decide
      have : S_near ≤ S_near * k := Nat.le_mul_of_pos_right S_near hk0
      omega
    have hunit_nn : (0 : ℚ) ≤ ((S_near : ℚ) * k - C_near) / D_near := by
      apply div_nonneg _ hD.le
      have : (C_near : ℚ) ≤ (S_near : ℚ) * k := by exact_mod_cast hCk
      linarith
    rcases htop with hge | hle
    · have hge' : (P1 : ℚ) ≤ (a : ℚ) * k := by exact_mod_cast Nat.le_of_ble_eq_true hge
      have hneg : 1 - (a : ℚ) * k / P1 ≤ 0 := by
        rw [sub_nonpos, one_le_div hP]; exact hge'
      rw [max_eq_left hneg, zero_mul]
      exact Nat.cast_nonneg h
    · by_cases hge : P1 ≤ a * k
      · have hge' : (P1 : ℚ) ≤ (a : ℚ) * k := by exact_mod_cast hge
        have hneg : 1 - (a : ℚ) * k / P1 ≤ 0 := by
          rw [sub_nonpos, one_le_div hP]; exact hge'
        rw [max_eq_left hneg, zero_mul]
        exact Nat.cast_nonneg h
      · have hlt : a * k ≤ P1 := by omega
        have hpos : 0 ≤ 1 - (a : ℚ) * k / P1 := by
          rw [sub_nonneg, div_le_one hP]; exact_mod_cast hlt
        rw [max_eq_right hpos]
        have hle' : (((P1 - a * k) * (S_near * k - C_near) : ℕ) : ℚ) ≤ ((h * P1 * D_near : ℕ) : ℚ) := by
          exact_mod_cast Nat.le_of_ble_eq_true hle
        rw [Nat.cast_mul, Nat.cast_sub hlt, Nat.cast_sub hCk] at hle'
        push_cast at hle'
        have heq : (1 - (a : ℚ) * k / P1) * (((S_near : ℚ) * k - C_near) / D_near) =
            ((P1 - (a : ℚ) * k) * ((S_near : ℚ) * k - C_near)) / ((P1 : ℚ) * D_near) := by
          field_simp [hP.ne', hD.ne']
        rw [heq, div_le_iff₀ hPD]
        dsimp only [P1, S_near, C_near, D_near] at hle' ⊢; norm_num at hle' ⊢; linarith

def heightTableLoop (as hs ks : List ℕ) : Bool :=
  match as, hs, ks with
  | [], [], [] => true
  | a :: as', h :: hs', k :: ks' => heightCritOk a k h && heightTableLoop as' hs' ks'
  | _, _, _ => false

private theorem heightTableLoop_sound : ∀ (as hs ks : List ℕ),
    heightTableLoop as hs ks = true →
      as.length = ks.length ∧ hs.length = ks.length ∧
      ∀ i < ks.length, heightCritOk (as.getD i 0) (ks.getD i 0) (hs.getD i 0) = true := by
  intro as
  induction as with
  | nil =>
    intro hs ks h
    cases hs <;> cases ks <;> simp [heightTableLoop] at h ⊢
  | cons a as' ih =>
    intro hs ks h
    cases hs with
    | nil => simp [heightTableLoop] at h
    | cons hv hs' =>
      cases ks with
      | nil => simp [heightTableLoop] at h
      | cons k ks' =>
        simp only [heightTableLoop, Bool.and_eq_true] at h
        obtain ⟨hla, hlh, hall⟩ := ih hs' ks' h.2
        refine ⟨by simp [hla], by simp [hlh], ?_⟩
        intro i hi
        cases i with
        | zero => exact h.1
        | succ j => exact hall j (by simp at hi; omega)

theorem height_of_table_fast (x : Pricing) (s : Plan) (ks : List ℕ)
    (hlen : ks.length = s.count)
    (hok : heightTableLoop x.degreeRates x.heightRates ks = true)
    (i : Fin s.count) :
    heightBound Band.near (x.degreeRate i.val) ≤ (x.heightRate i.val : ℚ) := by
  obtain ⟨_, _, hall⟩ := heightTableLoop_sound x.degreeRates x.heightRates ks hok
  exact height_of_crit_fast _ _ _ (hall i.val (hlen.symm ▸ i.isLt))

end Opt6972MidMain
