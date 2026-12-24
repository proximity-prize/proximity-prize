import ProximityPrize.SubmissionLower.DeepTable7101
set_option linter.unusedSectionVars false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 99000000
set_option maxRecDepth 75000
noncomputable section
namespace Koala73.Pivot7101.Tail
open Finset
open scoped Classical
def massRow (i : ℕ) := fastCard U 3 i 3300 * (1-0*i)
theorem massAt510 : sumNat massRow 510 = 2852115840 := by decide +kernel
theorem massAt1020 : sumNat massRow 1020 = 45367119105 :=
  combine massRow 510 510 1020 2852115840 42515003265 45367119105 rfl massAt510 (by decide +kernel) rfl
theorem massAt1530 : sumNat massRow 1530 = 222791895890 :=
  combine massRow 1020 510 1530 45367119105 177424776785 222791895890 rfl massAt1020 (by decide +kernel) rfl
theorem massAt2040 : sumNat massRow 2040 = 580993621810 :=
  combine massRow 1530 510 2040 222791895890 358201725920 580993621810 rfl massAt1530 (by decide +kernel) rfl
theorem massAt2550 : sumNat massRow 2550 = 1045540968650 :=
  combine massRow 2040 510 2550 580993621810 464547346840 1045540968650 rfl massAt2040 (by decide +kernel) rfl
theorem massAt3060 : sumNat massRow 3060 = 1549679003490 :=
  combine massRow 2550 510 3060 1045540968650 504138034840 1549679003490 rfl massAt2550 (by decide +kernel) rfl
theorem massAt3570 : sumNat massRow 3570 = 2060336486170 :=
  combine massRow 3060 510 3570 1549679003490 510657482680 2060336486170 rfl massAt3060 (by decide +kernel) rfl
theorem massAt4080 : sumNat massRow 4080 = 2571065416930 :=
  combine massRow 3570 510 4080 2060336486170 510728930760 2571065416930 rfl massAt3570 (by decide +kernel) rfl
theorem massAt4590 : sumNat massRow 4590 = 3081794347690 :=
  combine massRow 4080 510 4590 2571065416930 510728930760 3081794347690 rfl massAt4080 (by decide +kernel) rfl
theorem massAt5100 : sumNat massRow 5100 = 3592523278450 :=
  combine massRow 4590 510 5100 3081794347690 510728930760 3592523278450 rfl massAt4590 (by decide +kernel) rfl
theorem massAt5610 : sumNat massRow 5610 = 4103252209210 :=
  combine massRow 5100 510 5610 3592523278450 510728930760 4103252209210 rfl massAt5100 (by decide +kernel) rfl
theorem massAt6120 : sumNat massRow 6120 = 4613981139970 :=
  combine massRow 5610 510 6120 4103252209210 510728930760 4613981139970 rfl massAt5610 (by decide +kernel) rfl
theorem massAt6630 : sumNat massRow 6630 = 5124710070730 :=
  combine massRow 6120 510 6630 4613981139970 510728930760 5124710070730 rfl massAt6120 (by decide +kernel) rfl
theorem massAt7140 : sumNat massRow 7140 = 5635439001490 :=
  combine massRow 6630 510 7140 5124710070730 510728930760 5635439001490 rfl massAt6630 (by decide +kernel) rfl
theorem massAt7650 : sumNat massRow 7650 = 6146167932250 :=
  combine massRow 7140 510 7650 5635439001490 510728930760 6146167932250 rfl massAt7140 (by decide +kernel) rfl
theorem massAt8083 : sumNat massRow 8083 = 6579786808758 :=
  combine massRow 7650 433 8083 6146167932250 433618876508 6579786808758 rfl massAt7650 (by decide +kernel) rfl
theorem mass : srcCost 3 3300 8082 1 0 = 6579786808758 := by
  rw [← fastSource_eq valid (by decide)]
  unfold fastSource
  exact massAt8083
end Koala73.Pivot7101.Tail
end
