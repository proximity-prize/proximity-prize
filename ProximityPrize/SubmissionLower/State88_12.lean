import ProximityPrize.SubmissionLower.Proof08Tables
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Koala6979.Proof08
noncomputable section
def book12_6:Plan:=pref 6 12 107 21 6 43807491453880775
private theorem ubook12_61:Covers book12_6 1 3 27 7:=
  checked 155 2390644825615987 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_62:Covers book12_6 1 8 27 12:=
  checked 239 5486529842435077 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_63:Covers book12_6 1 3 27 12:=
  byIndex 7 ubook12_61 ubook12_62
private theorem ubook12_64:Covers book12_6 28 3 54 7:=
  checked 242 2768959073373393 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_65:Covers book12_6 28 8 54 12:=
  checked 261 9364549024464845 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_66:Covers book12_6 28 3 54 12:=
  byIndex 7 ubook12_64 ubook12_65
private theorem ubook12_67:Covers book12_6 1 3 54 12:=
  byTotal 27 ubook12_63 ubook12_66
private theorem ubook12_68:Covers book12_6 1 13 54 21:=
  checked 260 24397629007075755 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_69:Covers book12_6 1 3 54 21:=
  byIndex 12 ubook12_67 ubook12_68
private theorem ubook12_610:Covers book12_6 55 3 81 7:=
  checked 262 3731443603946373 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_611:Covers book12_6 55 8 81 12:=
  checked 270 13211020936625296 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_612:Covers book12_6 55 3 81 12:=
  byIndex 7 ubook12_610 ubook12_611
private theorem ubook12_613:Covers book12_6 82 3 107 7:=
  checked 270 4725348056945626 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_614:Covers book12_6 82 8 94 12:=
  checked 275 14895803570595294 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_615:Covers book12_6 95 8 107 10:=
  checked 277 10023860110199255 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_616:Covers book12_6 95 11 107 12:=
  checked 278 16652002186126700 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_617:Covers book12_6 95 8 107 12:=
  byIndex 10 ubook12_615 ubook12_616
private theorem ubook12_618:Covers book12_6 82 8 107 12:=
  byTotal 94 ubook12_614 ubook12_617
private theorem ubook12_619:Covers book12_6 82 3 107 12:=
  byIndex 7 ubook12_613 ubook12_618
private theorem ubook12_620:Covers book12_6 55 3 107 12:=
  byTotal 81 ubook12_612 ubook12_619
private theorem ubook12_621:Covers book12_6 55 13 68 17:=
  checked 275 18859557039008403 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_622:Covers book12_6 55 18 68 21:=
  checked 278 27744171771472474 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_623:Covers book12_6 55 13 68 21:=
  byIndex 17 ubook12_621 ubook12_622
private theorem ubook12_624:Covers book12_6 69 13 81 17:=
  checked 277 22042146856851421 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_625:Covers book12_6 69 18 81 21:=
  checked 279 32501314815212621 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_626:Covers book12_6 69 13 81 21:=
  byIndex 17 ubook12_624 ubook12_625
private theorem ubook12_627:Covers book12_6 55 13 81 21:=
  byTotal 68 ubook12_623 ubook12_626
private theorem ubook12_628:Covers book12_6 82 13 94 17:=
  checked 278 25279986785849121 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_629:Covers book12_6 82 18 94 21:=
  checked 280 37213239410361024 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_630:Covers book12_6 82 13 94 21:=
  byIndex 17 ubook12_628 ubook12_629
private theorem ubook12_631:Covers book12_6 95 13 107 15:=
  checked 279 26128304191043283 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_632:Covers book12_6 95 16 107 17:=
  checked 281 28225712488920391 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_633:Covers book12_6 95 13 107 17:=
  byIndex 15 ubook12_631 ubook12_632
private theorem ubook12_634:Covers book12_6 95 18 101 19:=
  checked 281 36953020635257870 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_635:Covers book12_6 95 20 101 21:=
  checked 282 39468055929485783 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_636:Covers book12_6 95 18 101 21:=
  byIndex 19 ubook12_634 ubook12_635
private theorem ubook12_637:Covers book12_6 102 18 104 18:=
  checked 282 36443119326563553 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_638:Covers book12_6 102 19 104 19:=
  checked 282 37821711643585321 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_639:Covers book12_6 102 18 104 19:=
  byIndex 18 ubook12_637 ubook12_638
private theorem ubook12_640:Covers book12_6 105 18 107 18:=
  checked 282 37442909939435915 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_641:Covers book12_6 105 19 107 19:=
  checked 282 38858518834881254 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_642:Covers book12_6 105 18 107 19:=
  byIndex 18 ubook12_640 ubook12_641
private theorem ubook12_643:Covers book12_6 102 18 107 19:=
  byTotal 104 ubook12_639 ubook12_642
private theorem ubook12_644:Covers book12_6 102 20 107 21:=
  checked 282 41689736625771932 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_645:Covers book12_6 102 18 107 21:=
  byIndex 19 ubook12_643 ubook12_644
private theorem ubook12_646:Covers book12_6 95 18 107 21:=
  byTotal 101 ubook12_636 ubook12_645
private theorem ubook12_647:Covers book12_6 95 13 107 21:=
  byIndex 17 ubook12_633 ubook12_646
private theorem ubook12_648:Covers book12_6 82 13 107 21:=
  byTotal 94 ubook12_630 ubook12_647
private theorem ubook12_649:Covers book12_6 55 13 107 21:=
  byTotal 81 ubook12_627 ubook12_648
private theorem ubook12_650:Covers book12_6 55 3 107 21:=
  byIndex 12 ubook12_620 ubook12_649
private theorem ubook12_651:Covers book12_6 1 3 107 21:=
  byTotal 54 ubook12_69 ubook12_650
private theorem lbook12_61:LowCovers book12_6 1 2 54 21:=
  checkedLow 2068614195999177 rfl (by unfold Allows; decide)
private theorem lbook12_62:LowCovers book12_6 55 2 107 11:=
  checkedLow 1163911907768821 rfl (by unfold Allows; decide)
private theorem lbook12_63:LowCovers book12_6 55 12 107 21:=
  checkedLow 4557507785220006 rfl (by unfold Allows; decide)
private theorem lbook12_64:LowCovers book12_6 55 2 107 21:=
  lowIndex 11 lbook12_62 lbook12_63
private theorem lbook12_65:LowCovers book12_6 1 2 107 21:=
  lowTotal 54 lbook12_61 lbook12_64
theorem book12_6_cert:Certified book12_6 ∧ LowCertified book12_6:=
  ⟨ubook12_651,lbook12_65⟩


end
end Koala6979.Proof08
