import ProximityPrize.SubmissionLower.Jet4_Subcase2bAncLeadDefs
import ProximityPrize.SubmissionLower.Jet4_Subcase2b77AncSupply

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 50000

namespace Koala6978.Jet4.Subcase2b77AncLeadDefs

open K1_13 (Shape)
open Koala6978.Jet4.Row4Bank24000 (layerNeed24000 primaryBox24000)
open Koala6978.Jet4.Subcase2bCore (linWeight B_A ambientMixZ ambientMix_eq_toNat
  bentGraph77 bentLift77)
open Koala6978.Jet4.Subcase2bCertBase (CAP_UNIT capW8000 chShape g0Box g0Box_chamber chShape_chamber)
open Koala6978.Jet4.Subcase2bPers24Base (S4_24000 ambCount24000_ub_shift)
open Koala6978.Jet4.Subcase2bPers24BDefs (maxPersistentB24B)
open Koala6978.Jet4.Case2C (maxPersistentB)

open Koala6978.Jet4.Subcase2bAncLeadDefs (baFastN B_A_eq_baFastN pow24K needL24K boxKillBlock24K)
open Koala6978.Jet4.Subcase2b77AncSupply (shiftOneSupply77)

def needL77 (b j t : ℕ) : ℕ :=
  if t = 2 ∧ 8 ≤ j ∧ 4 ≤ b then 67
  else if b = 3 ∧ j = 8 ∧ t = 2 then 159
  else if t = 1 ∧ 5 ≤ j then 182
  else 289

theorem pow24K_eq (b j t : ℕ) : pow24K b j t = 365 - needL77 b j t := by
  unfold pow24K needL24K needL77
  split_ifs <;> decide

private def checkPersBA24K_t (t : ℕ) : Bool :=
  (List.range 11).all fun j =>
    if 3 * t ≤ j then
      (List.range (maxPersistentB j)).all fun b0 =>
        let b := b0 + 1
        if j - t ≤ 2 * b then
          let L := needL77 b j t + 1
          let g0 := g0Box b j t
          let lhs := 2 * baFastN g0 (chShape ⟨b, j, t⟩) primaryBox24000 +
            L * baFastN g0 (chShape ⟨b, j, t⟩) (chShape ⟨b - 1, j - 3, t - 1⟩)
          let rhs := 1920 * (2 * L) * capW8000 (linWeight 1 5 9 ⟨b, j, t⟩) * CAP_UNIT
          decide (lhs ≤ rhs)
        else true
    else true

private theorem checkPersBA24K_t1 : checkPersBA24K_t 1 = true := by decide +kernel
private theorem checkPersBA24K_t2 : checkPersBA24K_t 2 = true := by decide +kernel
private theorem checkPersBA24K_t3 : checkPersBA24K_t 3 = true := by decide +kernel

theorem pers_ba_24k_le77 {s : Shape}
    (ht1 : 1 ≤ s.t) (ht3 : s.t ≤ 3) (h3t : 3 * s.t ≤ s.j) (hj10 : s.j ≤ 10)
    (hb1 : 1 ≤ s.b) (hbM : s.b ≤ maxPersistentB s.j) (hjt : s.j - s.t ≤ 2 * s.b) :
    2 * B_A (g0Box s.b s.j s.t) (chShape s) primaryBox24000 +
      (needL77 s.b s.j s.t + 1) * B_A (g0Box s.b s.j s.t) (chShape s)
        (chShape ⟨s.b - 1, s.j - 3, s.t - 1⟩) ≤
      1920 * (2 * (needL77 s.b s.j s.t + 1)) * capW8000 (linWeight 1 5 9 s) * CAP_UNIT := by
  have hg := g0Box_chamber (b_hi := s.b) (j_hi := s.j) ht1
  have hp1 : primaryBox24000.j ≤ primaryBox24000.b ∧ 3 * primaryBox24000.t ≤ primaryBox24000.j := by
    decide
  have hp2 := chShape_chamber (p := ⟨s.b - 1, s.j - 3, s.t - 1⟩) (by dsimp only; omega)
  rw [B_A_eq_baFastN hg.1 hg.2.1 hg.2.2 hp1.1 hp1.2,
    B_A_eq_baFastN hg.1 hg.2.1 hg.2.2 hp2.1 hp2.2]
  rcases s with ⟨b, j, t⟩
  dsimp only at ht1 ht3 h3t hj10 hb1 hbM hjt ⊢
  have hchk : checkPersBA24K_t t = true := by
    have : t = 1 ∨ t = 2 ∨ t = 3 := by omega
    rcases this with rfl | rfl | rfl
    · exact checkPersBA24K_t1
    · exact checkPersBA24K_t2
    · exact checkPersBA24K_t3
  unfold checkPersBA24K_t at hchk
  have h2 := List.all_eq_true.mp hchk j (List.mem_range.mpr (by omega))
  rw [ite_eq_left h3t] at h2
  have h3 := List.all_eq_true.mp h2 (b - 1) (List.mem_range.mpr (by omega))
  simp only [Nat.sub_add_cancel hb1, ite_eq_left hjt] at h3
  exact of_decide_eq_true h3

theorem boxKillBlock_68_chk77 : boxKillBlock24K 68 8 16 4 870 < shiftOneSupply77 := by decide +kernel
theorem boxKillBlock_160_chk77 : boxKillBlock24K 160 9 24 6 580 < shiftOneSupply77 := by decide +kernel

end Koala6978.Jet4.Subcase2b77AncLeadDefs
