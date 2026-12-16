import ProximityPrize.SubmissionLower.Proof08Tables
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Koala6979.Proof08
noncomputable section
def book12_6:Plan:=pref 6 12 75 24 7 43852245816322104
private theorem ubook12_61:Covers book12_6 1 3 19 8:=
  checked 137 2144110929919880 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_62:Covers book12_6 1 9 5 10:=
  checked 237 1347050038192597 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_63:Covers book12_6 1 11 5 11:=
  checked 246 1400560441900756 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_64:Covers book12_6 1 9 5 11:=
  byIndex 10 ubook12_62 ubook12_63
private theorem ubook12_65:Covers book12_6 6 9 10 10:=
  checked 242 1485905817769152 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_66:Covers book12_6 6 11 10 11:=
  checked 250 1538510651983601 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_67:Covers book12_6 6 9 10 11:=
  byIndex 10 ubook12_65 ubook12_66
private theorem ubook12_68:Covers book12_6 1 9 10 11:=
  byTotal 5 ubook12_64 ubook12_67
private theorem ubook12_69:Covers book12_6 1 12 10 13:=
  checked 250 3050593299116110 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_610:Covers book12_6 1 9 10 13:=
  byIndex 11 ubook12_68 ubook12_69
private theorem ubook12_611:Covers book12_6 11 9 15 10:=
  checked 246 1824126866204625 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_612:Covers book12_6 11 11 15 11:=
  checked 253 1889737990475034 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_613:Covers book12_6 11 9 15 11:=
  byIndex 10 ubook12_611 ubook12_612
private theorem ubook12_614:Covers book12_6 16 9 19 10:=
  checked 250 2209249570164456 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_615:Covers book12_6 16 11 19 11:=
  checked 255 2309215439002460 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_616:Covers book12_6 16 9 19 11:=
  byIndex 10 ubook12_614 ubook12_615
private theorem ubook12_617:Covers book12_6 11 9 19 11:=
  byTotal 15 ubook12_613 ubook12_616
private theorem ubook12_618:Covers book12_6 11 12 19 13:=
  checked 255 3941427667665404 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_619:Covers book12_6 11 9 19 13:=
  byIndex 11 ubook12_617 ubook12_618
private theorem ubook12_620:Covers book12_6 1 9 19 13:=
  byTotal 10 ubook12_610 ubook12_619
private theorem ubook12_621:Covers book12_6 1 3 19 13:=
  byIndex 8 ubook12_61 ubook12_620
private theorem ubook12_622:Covers book12_6 20 3 38 8:=
  checked 220 2426473696997254 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_623:Covers book12_6 20 9 24 10:=
  checked 252 2707035358450960 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_624:Covers book12_6 20 11 24 11:=
  checked 257 2828311813286779 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_625:Covers book12_6 20 9 24 11:=
  byIndex 10 ubook12_623 ubook12_624
private theorem ubook12_626:Covers book12_6 25 9 29 10:=
  checked 255 3179305654185617 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_627:Covers book12_6 25 11 29 11:=
  checked 259 3336957795334833 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_628:Covers book12_6 25 9 29 11:=
  byIndex 10 ubook12_626 ubook12_627
private theorem ubook12_629:Covers book12_6 20 9 29 11:=
  byTotal 24 ubook12_625 ubook12_628
private theorem ubook12_630:Covers book12_6 20 12 29 13:=
  checked 259 5618660755675995 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_631:Covers book12_6 20 9 29 13:=
  byIndex 11 ubook12_629 ubook12_630
private theorem ubook12_632:Covers book12_6 30 9 34 10:=
  checked 257 3654690796040383 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_633:Covers book12_6 30 11 34 11:=
  checked 261 3835396417524210 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_634:Covers book12_6 30 9 34 11:=
  byIndex 10 ubook12_632 ubook12_633
private theorem ubook12_635:Covers book12_6 35 9 38 10:=
  checked 259 4020323732231231 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_636:Covers book12_6 35 11 38 11:=
  checked 262 4239030899210261 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_637:Covers book12_6 35 9 38 11:=
  byIndex 10 ubook12_635 ubook12_636
private theorem ubook12_638:Covers book12_6 30 9 38 11:=
  byTotal 34 ubook12_634 ubook12_637
private theorem ubook12_639:Covers book12_6 30 12 38 13:=
  checked 262 7091064182003770 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_640:Covers book12_6 30 9 38 13:=
  byIndex 11 ubook12_638 ubook12_639
private theorem ubook12_641:Covers book12_6 20 9 38 13:=
  byTotal 29 ubook12_631 ubook12_640
private theorem ubook12_642:Covers book12_6 20 3 38 13:=
  byIndex 8 ubook12_622 ubook12_641
private theorem ubook12_643:Covers book12_6 1 3 38 13:=
  byTotal 19 ubook12_621 ubook12_642
private theorem ubook12_644:Covers book12_6 1 14 38 24:=
  checked 255 25000732011618196 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_645:Covers book12_6 1 3 38 24:=
  byIndex 13 ubook12_643 ubook12_644
private theorem ubook12_646:Covers book12_6 39 3 57 8:=
  checked 244 3176659282269409 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_647:Covers book12_6 39 9 43 10:=
  checked 261 4477692644132762 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_648:Covers book12_6 39 11 43 11:=
  checked 264 4721041660538946 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_649:Covers book12_6 39 9 43 11:=
  byIndex 10 ubook12_647 ubook12_648
private theorem ubook12_650:Covers book12_6 44 9 48 10:=
  checked 262 4949544908514303 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_651:Covers book12_6 44 11 48 11:=
  checked 265 5218169552733824 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_652:Covers book12_6 44 9 48 11:=
  byIndex 10 ubook12_650 ubook12_651
private theorem ubook12_653:Covers book12_6 39 9 48 11:=
  byTotal 43 ubook12_649 ubook12_652
private theorem ubook12_654:Covers book12_6 39 12 48 13:=
  checked 265 8689394869153274 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_655:Covers book12_6 39 9 48 13:=
  byIndex 11 ubook12_653 ubook12_654
private theorem ubook12_656:Covers book12_6 49 9 53 10:=
  checked 264 5390779293645403 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_657:Covers book12_6 49 11 53 11:=
  checked 266 5710378383171808 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_658:Covers book12_6 49 9 53 11:=
  byIndex 10 ubook12_656 ubook12_657
private theorem ubook12_659:Covers book12_6 54 9 57 10:=
  checked 265 5753869529566397 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_660:Covers book12_6 54 11 57 11:=
  checked 267 6094842264634361 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_661:Covers book12_6 54 9 57 11:=
  byIndex 10 ubook12_659 ubook12_660
private theorem ubook12_662:Covers book12_6 49 9 57 11:=
  byTotal 53 ubook12_658 ubook12_661
private theorem ubook12_663:Covers book12_6 49 12 57 13:=
  checked 267 10120760969855650 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_664:Covers book12_6 49 9 57 13:=
  byIndex 11 ubook12_662 ubook12_663
private theorem ubook12_665:Covers book12_6 39 9 57 13:=
  byTotal 48 ubook12_655 ubook12_664
private theorem ubook12_666:Covers book12_6 39 3 57 13:=
  byIndex 8 ubook12_646 ubook12_665
private theorem ubook12_667:Covers book12_6 58 3 75 8:=
  checked 256 3916747267479601 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_668:Covers book12_6 58 9 62 10:=
  checked 266 6210071100893816 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_669:Covers book12_6 58 11 62 11:=
  checked 268 6577881059063456 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_670:Covers book12_6 58 9 62 11:=
  byIndex 10 ubook12_668 ubook12_669
private theorem ubook12_671:Covers book12_6 63 9 66 10:=
  checked 267 6565503210132129 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_672:Covers book12_6 63 11 66 11:=
  checked 269 6954279120537808 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_673:Covers book12_6 63 9 66 11:=
  byIndex 10 ubook12_671 ubook12_672
private theorem ubook12_674:Covers book12_6 58 9 66 11:=
  byTotal 62 ubook12_670 ubook12_673
private theorem ubook12_675:Covers book12_6 58 12 66 13:=
  checked 269 11523981895653399 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_676:Covers book12_6 58 9 66 13:=
  byIndex 11 ubook12_674 ubook12_675
private theorem ubook12_677:Covers book12_6 67 9 71 10:=
  checked 268 7013190282873010 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_678:Covers book12_6 67 11 71 11:=
  checked 270 7428349811542406 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_679:Covers book12_6 67 9 71 11:=
  byIndex 10 ubook12_677 ubook12_678
private theorem ubook12_680:Covers book12_6 72 9 75 10:=
  checked 269 7361140224571500 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_681:Covers book12_6 72 11 75 11:=
  checked 270 7833907177439974 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_682:Covers book12_6 72 9 75 11:=
  byIndex 10 ubook12_680 ubook12_681
private theorem ubook12_683:Covers book12_6 67 9 75 11:=
  byTotal 71 ubook12_679 ubook12_682
private theorem ubook12_684:Covers book12_6 67 12 75 13:=
  checked 270 12960592082640079 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_685:Covers book12_6 67 9 75 13:=
  byIndex 11 ubook12_683 ubook12_684
private theorem ubook12_686:Covers book12_6 58 9 75 13:=
  byTotal 66 ubook12_676 ubook12_685
private theorem ubook12_687:Covers book12_6 58 3 75 13:=
  byIndex 8 ubook12_667 ubook12_686
private theorem ubook12_688:Covers book12_6 39 3 75 13:=
  byTotal 57 ubook12_666 ubook12_687
private theorem ubook12_689:Covers book12_6 39 14 57 19:=
  checked 267 23099620486757133 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_690:Covers book12_6 39 20 57 24:=
  checked 272 33050218148035823 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_691:Covers book12_6 39 14 57 24:=
  byIndex 19 ubook12_689 ubook12_690
private theorem ubook12_692:Covers book12_6 58 14 66 16:=
  checked 271 17901274239112749 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_693:Covers book12_6 58 17 66 19:=
  checked 273 25717380506852692 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_694:Covers book12_6 58 14 66 19:=
  byIndex 16 ubook12_692 ubook12_693
private theorem ubook12_695:Covers book12_6 67 14 75 16:=
  checked 272 20100248456108175 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_696:Covers book12_6 67 17 75 19:=
  checked 274 28830684154621426 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_697:Covers book12_6 67 14 75 19:=
  byIndex 16 ubook12_695 ubook12_696
private theorem ubook12_698:Covers book12_6 58 14 75 19:=
  byTotal 66 ubook12_694 ubook12_697
private theorem ubook12_699:Covers book12_6 58 20 66 22:=
  checked 274 35151616275337650 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_6100:Covers book12_6 58 23 66 24:=
  checked 276 37060009189960152 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_6101:Covers book12_6 58 20 66 24:=
  byIndex 22 ubook12_699 ubook12_6100
private theorem ubook12_6102:Covers book12_6 67 20 71 21:=
  checked 275 36219081058530648 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_6103:Covers book12_6 67 22 71 22:=
  checked 276 37241660393362351 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_6104:Covers book12_6 67 20 71 22:=
  byIndex 21 ubook12_6102 ubook12_6103
private theorem ubook12_6105:Covers book12_6 72 20 75 20:=
  checked 275 29751609096556225 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_6106:Covers book12_6 72 21 75 21:=
  checked 276 37921386725869295 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_6107:Covers book12_6 72 20 75 21:=
  byIndex 20 ubook12_6105 ubook12_6106
private theorem ubook12_6108:Covers book12_6 72 22 75 22:=
  checked 276 39167518502296269 rfl (by decide) (by unfold Allows; decide)
private theorem ubook12_6109:Covers book12_6 72 20 75 22:=
  byIndex 21 ubook12_6107 ubook12_6108
private theorem ubook12_6110:Covers book12_6 67 20 75 22:=
  byTotal 71 ubook12_6104 ubook12_6109
private theorem ubook12_6111:Covers book12_6 67 23 75 24:=
  checked 276 41659782055150218 rfl (by decide) (by unfold Allows; decide)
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
