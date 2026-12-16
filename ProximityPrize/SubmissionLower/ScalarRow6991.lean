import ProximityPrize.SubmissionLower.Rank87Core

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

/-!
After setting the first translated variable equal to C, the source has
C-degree at most 14. The first row extracts its C^15 coefficient. The
second takes 16 times the C^16 coefficient and subtracts the C^15
coefficient of the first-variable derivative. The combination cancels
the row with first-variable degree 16, which is outside the cutoff.
The packed checks verify both restrictions and their unit pivots.
-/
namespace Koala6978.ScalarCore.Row6991

open CJ0 (blockMatrix)
open CJ1 (Block)
open CJ6 (belowZero belowSucc)
open CJ6.Packed (Band checkBand covers pack shift)
open VFast (inputs outputs vector)

private def relation (q u order : ℕ) : List (List ℕ) :=
  (List.range (q + 1)).map fun h =>
    (List.range (rowLen q u h)).map fun i =>
      let r := rowAt q u h i
      if r.b = q - (15 + order) then
        if order = 0 then 1 else 16 - r.a
      else 0

private def one (q : ℕ) : Block :=
  let u := 78 - q
  ⟨.leftLow, rows q u - 1, [(15, 0)], [relation q u 0]⟩

private def two (q : ℕ) : Block :=
  let u := 77 - q
  ⟨.leftLow, rows q u - 2, [(15, 1), (15, 0)], [relation q u 0, relation q u 1]⟩

private def bands (q u : ℕ) (z : Block) : List Band :=
  let js := outputs q u z
  (List.range (q + 1)).map fun a =>
    (a, (js.filter fun j => j.a == a).map fun j => shift true q j.b)

private theorem checkedVector {q u : ℕ} {z : Block} {j : ℕ}
    (hInput : (inputs q u z j).all (fun v => v.1.q == q) = true)
    (hCover : (outputs q u z).all (covers z.bank.onRows q (bands q u z)) = true)
    (hCheck : (bands q u z).all
      (checkBand z.bank.onRows (pack z.bank.onRows q (inputs q u z j))) = true) :
    VectorDots q u z j :=
  vector (bands q u z) _ hInput hCover rfl hCheck

private theorem upperOne {q : ℕ}
    (guard : Guard q (78 - q) (one q))
    (v : VectorDots q (78 - q) (one q) 0)
    (nominal : rows q (78 - q) = nominalCut q (78 - q)) :
    (blockMatrix source q (((78 - q : ℕ) : ℤ) - 32)).rank ≤
      nominalCut q (78 - q) - 1 := by
  have dots : Dots q (78 - q) (one q) := belowSucc belowZero v
  rw [← nominal]
  exact (rank_le_full q (78 - q)).trans
    ((block_rank_le_full q (78 - q)).trans (rank_of_dots guard dots))

private theorem upperTwo {q : ℕ}
    (guard : Guard q (77 - q) (two q))
    (v₀ : VectorDots q (77 - q) (two q) 0)
    (v₁ : VectorDots q (77 - q) (two q) 1)
    (nominal : rows q (77 - q) = nominalCut q (77 - q)) :
    (blockMatrix source q (((77 - q : ℕ) : ℤ) - 32)).rank ≤
      nominalCut q (77 - q) - 2 := by
  have dots : Dots q (77 - q) (two q) := belowSucc (belowSucc belowZero v₀) v₁
  rw [← nominal]
  exact (rank_le_full q (77 - q)).trans
    ((block_rank_le_full q (77 - q)).trans (rank_of_dots guard dots))

theorem one_19 : (blockMatrix source 19 (59 - 32)).rank ≤ nominalCut 19 59 - 1 :=
  upperOne (q := 19) (by decide +kernel)
    (checkedVector (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

theorem two_19 : (blockMatrix source 19 (58 - 32)).rank ≤ nominalCut 19 58 - 2 :=
  upperTwo (q := 19) (by decide +kernel)
    (checkedVector (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (checkedVector (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

theorem one_20 : (blockMatrix source 20 (58 - 32)).rank ≤ nominalCut 20 58 - 1 :=
  upperOne (q := 20) (by decide +kernel)
    (checkedVector (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

theorem two_20 : (blockMatrix source 20 (57 - 32)).rank ≤ nominalCut 20 57 - 2 :=
  upperTwo (q := 20) (by decide +kernel)
    (checkedVector (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (checkedVector (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

theorem one_21 : (blockMatrix source 21 (57 - 32)).rank ≤ nominalCut 21 57 - 1 :=
  upperOne (q := 21) (by decide +kernel)
    (checkedVector (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

theorem two_21 : (blockMatrix source 21 (56 - 32)).rank ≤ nominalCut 21 56 - 2 :=
  upperTwo (q := 21) (by decide +kernel)
    (checkedVector (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (checkedVector (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

theorem one_22 : (blockMatrix source 22 (56 - 32)).rank ≤ nominalCut 22 56 - 1 :=
  upperOne (q := 22) (by decide +kernel)
    (checkedVector (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

theorem two_22 : (blockMatrix source 22 (55 - 32)).rank ≤ nominalCut 22 55 - 2 :=
  upperTwo (q := 22) (by decide +kernel)
    (checkedVector (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (checkedVector (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

theorem one_23 : (blockMatrix source 23 (55 - 32)).rank ≤ nominalCut 23 55 - 1 :=
  upperOne (q := 23) (by decide +kernel)
    (checkedVector (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

theorem two_23 : (blockMatrix source 23 (54 - 32)).rank ≤ nominalCut 23 54 - 2 :=
  upperTwo (q := 23) (by decide +kernel)
    (checkedVector (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (checkedVector (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

theorem one_24 : (blockMatrix source 24 (54 - 32)).rank ≤ nominalCut 24 54 - 1 :=
  upperOne (q := 24) (by decide +kernel)
    (checkedVector (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

theorem two_24 : (blockMatrix source 24 (53 - 32)).rank ≤ nominalCut 24 53 - 2 :=
  upperTwo (q := 24) (by decide +kernel)
    (checkedVector (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (checkedVector (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

theorem one_25 : (blockMatrix source 25 (53 - 32)).rank ≤ nominalCut 25 53 - 1 :=
  upperOne (q := 25) (by decide +kernel)
    (checkedVector (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

theorem two_25 : (blockMatrix source 25 (52 - 32)).rank ≤ nominalCut 25 52 - 2 :=
  upperTwo (q := 25) (by decide +kernel)
    (checkedVector (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (checkedVector (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

theorem one_26 : (blockMatrix source 26 (52 - 32)).rank ≤ nominalCut 26 52 - 1 :=
  upperOne (q := 26) (by decide +kernel)
    (checkedVector (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

theorem two_26 : (blockMatrix source 26 (51 - 32)).rank ≤ nominalCut 26 51 - 2 :=
  upperTwo (q := 26) (by decide +kernel)
    (checkedVector (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (checkedVector (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

theorem one_27 : (blockMatrix source 27 (51 - 32)).rank ≤ nominalCut 27 51 - 1 :=
  upperOne (q := 27) (by decide +kernel)
    (checkedVector (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

theorem two_27 : (blockMatrix source 27 (50 - 32)).rank ≤ nominalCut 27 50 - 2 :=
  upperTwo (q := 27) (by decide +kernel)
    (checkedVector (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (checkedVector (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

theorem one_28 : (blockMatrix source 28 (50 - 32)).rank ≤ nominalCut 28 50 - 1 :=
  upperOne (q := 28) (by decide +kernel)
    (checkedVector (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

theorem two_28 : (blockMatrix source 28 (49 - 32)).rank ≤ nominalCut 28 49 - 2 :=
  upperTwo (q := 28) (by decide +kernel)
    (checkedVector (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (checkedVector (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

theorem one_29 : (blockMatrix source 29 (49 - 32)).rank ≤ nominalCut 29 49 - 1 :=
  upperOne (q := 29) (by decide +kernel)
    (checkedVector (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

theorem two_29 : (blockMatrix source 29 (48 - 32)).rank ≤ nominalCut 29 48 - 2 :=
  upperTwo (q := 29) (by decide +kernel)
    (checkedVector (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (checkedVector (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

theorem one_30 : (blockMatrix source 30 (48 - 32)).rank ≤ nominalCut 30 48 - 1 :=
  upperOne (q := 30) (by decide +kernel)
    (checkedVector (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

theorem two_30 : (blockMatrix source 30 (47 - 32)).rank ≤ nominalCut 30 47 - 2 :=
  upperTwo (q := 30) (by decide +kernel)
    (checkedVector (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (checkedVector (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

theorem one_31 : (blockMatrix source 31 (47 - 32)).rank ≤ nominalCut 31 47 - 1 :=
  upperOne (q := 31) (by decide +kernel)
    (checkedVector (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

theorem two_31 : (blockMatrix source 31 (46 - 32)).rank ≤ nominalCut 31 46 - 2 :=
  upperTwo (q := 31) (by decide +kernel)
    (checkedVector (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (checkedVector (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

theorem one_32 : (blockMatrix source 32 (46 - 32)).rank ≤ nominalCut 32 46 - 1 :=
  upperOne (q := 32) (by decide +kernel)
    (checkedVector (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

theorem two_32 : (blockMatrix source 32 (45 - 32)).rank ≤ nominalCut 32 45 - 2 :=
  upperTwo (q := 32) (by decide +kernel)
    (checkedVector (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (checkedVector (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

theorem one_33 : (blockMatrix source 33 (45 - 32)).rank ≤ nominalCut 33 45 - 1 :=
  upperOne (q := 33) (by decide +kernel)
    (checkedVector (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

theorem two_33 : (blockMatrix source 33 (44 - 32)).rank ≤ nominalCut 33 44 - 2 :=
  upperTwo (q := 33) (by decide +kernel)
    (checkedVector (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (checkedVector (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

theorem one_34 : (blockMatrix source 34 (44 - 32)).rank ≤ nominalCut 34 44 - 1 :=
  upperOne (q := 34) (by decide +kernel)
    (checkedVector (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

theorem two_34 : (blockMatrix source 34 (43 - 32)).rank ≤ nominalCut 34 43 - 2 :=
  upperTwo (q := 34) (by decide +kernel)
    (checkedVector (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (checkedVector (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

theorem one_35 : (blockMatrix source 35 (43 - 32)).rank ≤ nominalCut 35 43 - 1 :=
  upperOne (q := 35) (by decide +kernel)
    (checkedVector (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

theorem two_35 : (blockMatrix source 35 (42 - 32)).rank ≤ nominalCut 35 42 - 2 :=
  upperTwo (q := 35) (by decide +kernel)
    (checkedVector (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (checkedVector (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

theorem one_36 : (blockMatrix source 36 (42 - 32)).rank ≤ nominalCut 36 42 - 1 :=
  upperOne (q := 36) (by decide +kernel)
    (checkedVector (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

theorem two_36 : (blockMatrix source 36 (41 - 32)).rank ≤ nominalCut 36 41 - 2 :=
  upperTwo (q := 36) (by decide +kernel)
    (checkedVector (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (checkedVector (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

theorem one_37 : (blockMatrix source 37 (41 - 32)).rank ≤ nominalCut 37 41 - 1 :=
  upperOne (q := 37) (by decide +kernel)
    (checkedVector (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

theorem two_37 : (blockMatrix source 37 (40 - 32)).rank ≤ nominalCut 37 40 - 2 :=
  upperTwo (q := 37) (by decide +kernel)
    (checkedVector (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (checkedVector (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

theorem one_38 : (blockMatrix source 38 (40 - 32)).rank ≤ nominalCut 38 40 - 1 :=
  upperOne (q := 38) (by decide +kernel)
    (checkedVector (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

theorem two_38 : (blockMatrix source 38 (39 - 32)).rank ≤ nominalCut 38 39 - 2 :=
  upperTwo (q := 38) (by decide +kernel)
    (checkedVector (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (checkedVector (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

theorem one_39 : (blockMatrix source 39 (39 - 32)).rank ≤ nominalCut 39 39 - 1 :=
  upperOne (q := 39) (by decide +kernel)
    (checkedVector (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

theorem two_39 : (blockMatrix source 39 (38 - 32)).rank ≤ nominalCut 39 38 - 2 :=
  upperTwo (q := 39) (by decide +kernel)
    (checkedVector (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (checkedVector (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

theorem one_40 : (blockMatrix source 40 (38 - 32)).rank ≤ nominalCut 40 38 - 1 :=
  upperOne (q := 40) (by decide +kernel)
    (checkedVector (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

theorem two_40 : (blockMatrix source 40 (37 - 32)).rank ≤ nominalCut 40 37 - 2 :=
  upperTwo (q := 40) (by decide +kernel)
    (checkedVector (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (checkedVector (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

theorem one_41 : (blockMatrix source 41 (37 - 32)).rank ≤ nominalCut 41 37 - 1 :=
  upperOne (q := 41) (by decide +kernel)
    (checkedVector (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

theorem two_41 : (blockMatrix source 41 (36 - 32)).rank ≤ nominalCut 41 36 - 2 :=
  upperTwo (q := 41) (by decide +kernel)
    (checkedVector (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (checkedVector (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

theorem one_42 : (blockMatrix source 42 (36 - 32)).rank ≤ nominalCut 42 36 - 1 :=
  upperOne (q := 42) (by decide +kernel)
    (checkedVector (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

theorem two_42 : (blockMatrix source 42 (35 - 32)).rank ≤ nominalCut 42 35 - 2 :=
  upperTwo (q := 42) (by decide +kernel)
    (checkedVector (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (checkedVector (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

theorem one_43 : (blockMatrix source 43 (35 - 32)).rank ≤ nominalCut 43 35 - 1 :=
  upperOne (q := 43) (by decide +kernel)
    (checkedVector (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

theorem two_43 : (blockMatrix source 43 (34 - 32)).rank ≤ nominalCut 43 34 - 2 :=
  upperTwo (q := 43) (by decide +kernel)
    (checkedVector (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (checkedVector (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

theorem one_44 : (blockMatrix source 44 (34 - 32)).rank ≤ nominalCut 44 34 - 1 :=
  upperOne (q := 44) (by decide +kernel)
    (checkedVector (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

theorem two_44 : (blockMatrix source 44 (33 - 32)).rank ≤ nominalCut 44 33 - 2 :=
  upperTwo (q := 44) (by decide +kernel)
    (checkedVector (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (checkedVector (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

theorem one_45 : (blockMatrix source 45 (33 - 32)).rank ≤ nominalCut 45 33 - 1 :=
  upperOne (q := 45) (by decide +kernel)
    (checkedVector (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

theorem two_45 : (blockMatrix source 45 (32 - 32)).rank ≤ nominalCut 45 32 - 2 :=
  upperTwo (q := 45) (by decide +kernel)
    (checkedVector (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (checkedVector (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

end Koala6978.ScalarCore.Row6991
