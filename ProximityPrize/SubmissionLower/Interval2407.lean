import ProximityPrize.SubmissionLower.DD2406
import ProximityPrize.SubmissionLower.Cells2407
import ProximityPrize.SubmissionLower.Band78A1_HelperForbid

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000
namespace Koala6980.Quick

open Koala6978.Band78A1.HelperForbid (forbidCutoff IsHeavy IsDeep)

def smaxMask (sm a : ℕ) : ℕ :=
  let c0 := if (sm &&& 1) != 0 then forbidCutoff 0 a - 1 else 100
  let c1 := if (sm &&& 2) != 0 then forbidCutoff 1 a - 1 else 100
  let c2 := if (sm &&& 4) != 0 then forbidCutoff 2 a - 1 else 100
  let c3 := if (sm &&& 8) != 0 then forbidCutoff 3 a - 1 else 100
  let c4 := if (sm &&& 16) != 0 then forbidCutoff 4 a - 1 else 100
  min c0 (min c1 (min c2 (min c3 c4)))

private instance heavyDec (a s : ℕ) : Decidable (IsHeavy a s) := by
  unfold IsHeavy
  infer_instance

private instance deepDec (a s : ℕ) : Decidable (IsDeep a s) := by
  unfold IsDeep
  infer_instance

private def coversMask (sm : ℕ) : Bool :=
  (List.range 6).all fun k =>
    let a := k+2
    (List.range (smaxMask sm a)).all fun n =>
      let s := n+1
      let d := if IsHeavy a s then if IsDeep a s then 2 else 1 else 0
      (band sm d).any fun c => decide (a = c.a ∧ c.l ≤ s ∧ s ≤ c.s)

private theorem covered (sm : ℕ) (h : 1 ≤ sm) (h' : sm ≤ 31) :
    coversMask sm = true := by
  interval_cases sm <;> decide +kernel

theorem band_cover (sm a s : ℕ) (heavy deep : Bool)
    (hs1 : 1 ≤ sm) (hs31 : sm ≤ 31) (ha2 : 2 ≤ a) (ha7 : a ≤ 7)
    (hl : 1 ≤ s) (hu : s ≤ smaxMask sm a)
    (hh : IsHeavy a s ↔ heavy = true) (hd : IsDeep a s ↔ deep = true) :
    ∃ c ∈ band sm (if heavy then if deep then 2 else 1 else 0),
      a = c.a ∧ c.l ≤ s ∧ s ≤ c.s := by
  have first := List.all_eq_true.mp (covered sm hs1 hs31) (a-2)
    (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel ha2] at first
  have second := List.all_eq_true.mp first (s-1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hl] at second
  change (band sm (if IsHeavy a s then if IsDeep a s then 2 else 1 else 0)).any
    (fun c => decide (a = c.a ∧ c.l ≤ s ∧ s ≤ c.s)) = true at second
  rw [if_congr hh (if_congr hd rfl rfl) rfl] at second
  obtain ⟨c,hc,hfit⟩ := List.any_eq_true.mp second
  exact ⟨c,hc,of_decide_eq_true hfit⟩

#print axioms band_cover
open Koala6978.Band78A1.PairBanks (seedDD seedTierDD tierDD)

theorem seed_eq (t : Fin 9) (a : ℕ) : seed t a = seedDD t a := by
  by_cases ha : a < 9
  · interval_cases a <;> fin_cases t <;> decide
  obtain ⟨k,rfl⟩ : ∃ k, a = k + 9 := ⟨a-9,by omega⟩
  have clip : min 5 (k+9-4) = 5 := by omega
  have ix : tierDD (k+9-4) = 5 := Fin.ext clip
  unfold seedDD
  rw [ix]
  fin_cases t <;> simp only [seed,clip] <;> rfl

#print axioms seed_eq
end Koala6980.Quick
