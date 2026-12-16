import ProximityPrize.SubmissionLower.Proof08Tables
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Koala6979.Proof08
noncomputable section
def book12_6:Plan:=pref 6 12 75 24 7 43852245816322104
private theorem ubook12_61:Covers book12_6 1 3 19 8:=
  checked 75 4166430110020197 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_62:Covers book12_6 1 9 5 10:=
  checked 212 1525169395968587 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_63:Covers book12_6 1 11 5 11:=
  checked 225 1547405466011120 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_64:Covers book12_6 1 9 5 11:=
  byIndex 10 ubook12_62 ubook12_63
private theorem ubook12_65:Covers book12_6 6 9 10 10:=
  checked 219 1663892818282650 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_66:Covers book12_6 6 11 10 11:=
  checked 230 1691277909669096 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_67:Covers book12_6 6 9 10 11:=
  byIndex 10 ubook12_65 ubook12_66
private theorem ubook12_68:Covers book12_6 1 9 10 11:=
  byTotal 5 ubook12_64 ubook12_67
private theorem ubook12_69:Covers book12_6 1 12 10 13:=
  checked 230 3351030289892590 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_610:Covers book12_6 1 9 10 13:=
  byIndex 11 ubook12_68 ubook12_69
private theorem ubook12_611:Covers book12_6 11 9 15 10:=
  checked 225 2023297710985487 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_612:Covers book12_6 11 11 15 11:=
  checked 234 2069548907842578 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_613:Covers book12_6 11 9 15 11:=
  byIndex 10 ubook12_611 ubook12_612
private theorem ubook12_614:Covers book12_6 16 9 19 10:=
  checked 230 2438562991946106 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_615:Covers book12_6 16 11 19 11:=
  checked 238 2506370778735514 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_616:Covers book12_6 16 9 19 11:=
  byIndex 10 ubook12_614 ubook12_615
private theorem ubook12_617:Covers book12_6 11 9 19 11:=
  byTotal 15 ubook12_613 ubook12_616
private theorem ubook12_618:Covers book12_6 11 12 19 13:=
  checked 238 4271562129383219 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_619:Covers book12_6 11 9 19 13:=
  byIndex 11 ubook12_617 ubook12_618
private theorem ubook12_620:Covers book12_6 1 9 19 13:=
  byTotal 10 ubook12_610 ubook12_619
private theorem ubook12_621:Covers book12_6 1 3 19 13:=
  byIndex 8 ubook12_61 ubook12_620
private theorem ubook12_622:Covers book12_6 20 3 38 8:=
  checked 189 2911783636965384 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_623:Covers book12_6 20 9 24 10:=
  checked 233 2974734905823642 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_624:Covers book12_6 20 11 24 11:=
  checked 240 3071778191305023 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_625:Covers book12_6 20 9 24 11:=
  byIndex 10 ubook12_623 ubook12_624
private theorem ubook12_626:Covers book12_6 25 9 29 10:=
  checked 237 3475684431617747 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_627:Covers book12_6 25 11 29 11:=
  checked 243 3607129958767631 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_628:Covers book12_6 25 9 29 11:=
  byIndex 10 ubook12_626 ubook12_627
private theorem ubook12_629:Covers book12_6 20 9 29 11:=
  byTotal 24 ubook12_625 ubook12_628
private theorem ubook12_630:Covers book12_6 20 12 29 13:=
  checked 243 6067331785818135 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_631:Covers book12_6 20 9 29 13:=
  byIndex 11 ubook12_629 ubook12_630
private theorem ubook12_632:Covers book12_6 30 9 34 10:=
  checked 240 3975208192874633 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_633:Covers book12_6 30 11 34 11:=
  checked 245 4146189792897299 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_634:Covers book12_6 30 9 34 11:=
  byIndex 10 ubook12_632 ubook12_633
private theorem ubook12_635:Covers book12_6 35 9 38 10:=
  checked 243 4350062852331272 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_636:Covers book12_6 35 11 38 11:=
  checked 248 4537554743054451 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_637:Covers book12_6 35 9 38 11:=
  byIndex 10 ubook12_635 ubook12_636
private theorem ubook12_638:Covers book12_6 30 9 38 11:=
  byTotal 34 ubook12_634 ubook12_637
private theorem ubook12_639:Covers book12_6 30 12 38 13:=
  checked 248 7584936005370356 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_640:Covers book12_6 30 9 38 13:=
  byIndex 11 ubook12_638 ubook12_639
private theorem ubook12_641:Covers book12_6 20 9 38 13:=
  byTotal 29 ubook12_631 ubook12_640
private theorem ubook12_642:Covers book12_6 20 3 38 13:=
  byIndex 8 ubook12_622 ubook12_641
private theorem ubook12_643:Covers book12_6 1 3 38 13:=
  byTotal 19 ubook12_621 ubook12_642
private theorem ubook12_644:Covers book12_6 1 14 38 24:=
  byTotal 19 (checked 238 17648202209423255 rfl (by decide) (by unfold Allows; decide)) (byIndex 19 (checked 248 17531172800799846 rfl (by decide) (by unfold Allows; decide)) (checked 257 24770301658981997 rfl (by decide) (by unfold Allows; decide)))
private theorem ubook12_645:Covers book12_6 1 3 38 24:=
  byIndex 13 ubook12_643 ubook12_644
private theorem ubook12_646:Covers book12_6 39 3 57 8:=
  checked 223 3551947697476431 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_647:Covers book12_6 39 9 43 10:=
  checked 245 4844207424700666 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_648:Covers book12_6 39 11 43 11:=
  checked 249 5078109145748619 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_649:Covers book12_6 39 9 43 11:=
  byIndex 10 ubook12_647 ubook12_648
private theorem ubook12_650:Covers book12_6 44 9 48 10:=
  checked 247 5327954867315030 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_651:Covers book12_6 44 11 48 11:=
  checked 251 5585261033776493 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_652:Covers book12_6 44 9 48 11:=
  byIndex 10 ubook12_650 ubook12_651
private theorem ubook12_653:Covers book12_6 39 9 48 11:=
  byTotal 43 ubook12_649 ubook12_652
private theorem ubook12_654:Covers book12_6 39 12 48 13:=
  checked 251 9295137414569003 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_655:Covers book12_6 39 9 48 13:=
  byIndex 11 ubook12_653 ubook12_654
private theorem ubook12_656:Covers book12_6 49 9 53 10:=
  checked 249 5801558768704975 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_657:Covers book12_6 49 11 53 11:=
  checked 253 6081902831934536 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_658:Covers book12_6 49 9 53 11:=
  byIndex 10 ubook12_656 ubook12_657
private theorem ubook12_659:Covers book12_6 54 9 57 10:=
  checked 251 6160995056238455 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_660:Covers book12_6 54 11 57 11:=
  checked 254 6491002907780162 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_661:Covers book12_6 54 9 57 11:=
  byIndex 10 ubook12_659 ubook12_660
private theorem ubook12_662:Covers book12_6 49 9 57 11:=
  byTotal 53 ubook12_658 ubook12_661
private theorem ubook12_663:Covers book12_6 49 12 57 13:=
  checked 254 10773451640968633 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_664:Covers book12_6 49 9 57 13:=
  byIndex 11 ubook12_662 ubook12_663
private theorem ubook12_665:Covers book12_6 39 9 57 13:=
  byTotal 48 ubook12_655 ubook12_664
private theorem ubook12_666:Covers book12_6 39 3 57 13:=
  byIndex 8 ubook12_646 ubook12_665
private theorem ubook12_667:Covers book12_6 58 3 75 8:=
  checked 239 4271661301331799 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_668:Covers book12_6 58 9 62 10:=
  checked 252 6649087476037905 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_669:Covers book12_6 58 11 62 11:=
  checked 255 7005112405222386 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_670:Covers book12_6 58 9 62 11:=
  byIndex 10 ubook12_668 ubook12_669
private theorem ubook12_671:Covers book12_6 63 9 66 10:=
  checked 254 6994125961446322 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_672:Covers book12_6 63 11 66 11:=
  checked 257 7368982886053683 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_673:Covers book12_6 63 9 66 11:=
  byIndex 10 ubook12_671 ubook12_672
private theorem ubook12_674:Covers book12_6 58 9 66 11:=
  byTotal 62 ubook12_670 ubook12_673
private theorem ubook12_675:Covers book12_6 58 12 66 13:=
  checked 257 12206444554214208 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_676:Covers book12_6 58 9 66 13:=
  byIndex 11 ubook12_674 ubook12_675
private theorem ubook12_677:Covers book12_6 67 9 71 10:=
  checked 255 7470433485176304 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_678:Covers book12_6 67 11 71 11:=
  checked 257 7909538966144981 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_679:Covers book12_6 67 9 71 11:=
  byIndex 10 ubook12_677 ubook12_678
private theorem ubook12_680:Covers book12_6 72 9 75 10:=
  checked 256 7840213235585174 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_681:Covers book12_6 72 11 75 11:=
  checked 259 8260459511533080 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_682:Covers book12_6 72 9 75 11:=
  byIndex 10 ubook12_680 ubook12_681
private theorem ubook12_683:Covers book12_6 67 9 75 11:=
  byTotal 71 ubook12_679 ubook12_682
private theorem ubook12_684:Covers book12_6 67 12 75 13:=
  checked 259 13661943395374860 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_685:Covers book12_6 67 9 75 13:=
  byIndex 11 ubook12_683 ubook12_684
private theorem ubook12_686:Covers book12_6 58 9 75 13:=
  byTotal 66 ubook12_676 ubook12_685
private theorem ubook12_687:Covers book12_6 58 3 75 13:=
  byIndex 8 ubook12_667 ubook12_686
private theorem ubook12_688:Covers book12_6 39 3 75 13:=
  byTotal 57 ubook12_666 ubook12_687
private theorem ubook12_689:Covers book12_6 39 14 57 19:=
  checked 254 24565084073793774 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_690:Covers book12_6 39 20 57 24:=
  checked 261 34766996651201531 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_691:Covers book12_6 39 14 57 24:=
  byIndex 19 ubook12_689 ubook12_690
private theorem ubook12_692:Covers book12_6 58 14 66 16:=
  checked 259 18947355129612544 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_693:Covers book12_6 58 17 66 19:=
  checked 261 27200420439108107 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_694:Covers book12_6 58 14 66 19:=
  byIndex 16 ubook12_692 ubook12_693
private theorem ubook12_695:Covers book12_6 67 14 75 16:=
  checked 260 21276710675785488 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_696:Covers book12_6 67 17 75 19:=
  checked 263 30352557029884045 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_697:Covers book12_6 67 14 75 19:=
  byIndex 16 ubook12_695 ubook12_696
private theorem ubook12_698:Covers book12_6 58 14 75 19:=
  byTotal 66 ubook12_694 ubook12_697
private theorem ubook12_699:Covers book12_6 58 20 66 22:=
  dualCheck 279 34367041678843484 Duo.p8 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_6100:Covers book12_6 58 23 66 24:=
  checked 266 38796679243525197 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_6101:Covers book12_6 58 20 66 24:=
  byIndex 22 ubook12_699 ubook12_6100
private theorem ubook12_6102:Covers book12_6 67 20 71 21:=
  dualCheck 279 35568985967659274 Duo.p8 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_6103:Covers book12_6 67 22 71 22:=
  checked 266 38995668354274099 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_6104:Covers book12_6 67 20 71 22:=
  byIndex 21 ubook12_6102 ubook12_6103
private theorem ubook12_6105:Covers book12_6 72 20 75 20:=
  checked 265 31168821963858897 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_6106:Covers book12_6 72 21 75 21:=
  dualCheck 279 37409143957903093 Duo.p8 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_6107:Covers book12_6 72 20 75 21:=
  byIndex 20 ubook12_6105 ubook12_6106
private theorem ubook12_6108:Covers book12_6 72 22 75 22:=
  dualCheck 279 38638803877264814 Duo.p8 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_6109:Covers book12_6 72 20 75 22:=
  byIndex 21 ubook12_6107 ubook12_6108
private theorem ubook12_6110:Covers book12_6 67 20 75 22:=
  byTotal 71 ubook12_6104 ubook12_6109
private theorem ubook12_6111:Covers book12_6 67 23 75 24:=
  dualCheck 279 41098123715988256 Duo.p8 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_6112:Covers book12_6 67 20 75 24:=
  byIndex 22 ubook12_6110 ubook12_6111
private theorem ubook12_6113:Covers book12_6 58 20 75 24:=
  byTotal 66 ubook12_6101 ubook12_6112
private theorem ubook12_6114:Covers book12_6 58 14 75 24:=
  byIndex 19 ubook12_698 ubook12_6113
private theorem ubook12_6115:Covers book12_6 39 14 75 24:=
  byTotal 57 ubook12_691 ubook12_6114
private theorem ubook12_6116:Covers book12_6 39 3 75 24:=
  byIndex 13 ubook12_688 ubook12_6115
private theorem ubook12_6117:Covers book12_6 1 3 75 24:=
  byTotal 38 ubook12_645 ubook12_6116
private theorem lbook12_61:LowCovers book12_6 1 2 38 24:=
  checkedLow 1654798299502110 rfl (by unfold Allows; decide)
private theorem lbook12_62:LowCovers book12_6 39 2 75 13:=
  checkedLow 1145369671945030 rfl (by unfold Allows; decide)
private theorem lbook12_63:LowCovers book12_6 39 14 75 24:=
  checkedLow 3961036744893615 rfl (by unfold Allows; decide)
private theorem lbook12_64:LowCovers book12_6 39 2 75 24:=
  lowIndex 13 lbook12_62 lbook12_63
private theorem lbook12_65:LowCovers book12_6 1 2 75 24:=
  lowTotal 38 lbook12_61 lbook12_64
theorem book12_6_cert:Certified book12_6 ∧ LowCertified book12_6:=
  ⟨ubook12_6117,lbook12_65⟩


end
end Koala6979.Proof08
