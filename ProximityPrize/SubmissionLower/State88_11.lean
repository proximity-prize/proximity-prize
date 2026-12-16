import ProximityPrize.SubmissionLower.Proof08Tables
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Koala6979.Proof08
noncomputable section
def book11_6:Plan:=pref 6 11 92 34 10 113711436686899441
private theorem ubook11_61:Covers book11_6 1 3 12 10:=
  checked 51 8547027281605779 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_62:Covers book11_6 13 3 23 10:=
  checked 153 4690797222742705 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_63:Covers book11_6 1 3 23 10:=
  byTotal 12 ubook11_61 ubook11_62
private theorem ubook11_64:Covers book11_6 24 3 46 10:=
  checked 192 7025045487766922 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_65:Covers book11_6 1 3 46 10:=
  byTotal 23 ubook11_63 ubook11_64
private theorem ubook11_66:Covers book11_6 1 11 46 18:=
  checked 221 23270309749383786 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_67:Covers book11_6 1 3 46 18:=
  byIndex 10 ubook11_65 ubook11_66
private theorem ubook11_68:Covers book11_6 47 3 69 10:=
  checked 228 8492089980397899 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_69:Covers book11_6 70 3 81 10:=
  checked 245 9097098872433658 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_610:Covers book11_6 82 3 92 6:=
  checked 250 4126391817756295 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_611:Covers book11_6 82 7 92 10:=
  checked 257 9712040280892099 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_612:Covers book11_6 82 3 92 10:=
  byIndex 6 ubook11_610 ubook11_611
private theorem ubook11_613:Covers book11_6 70 3 92 10:=
  byTotal 81 ubook11_69 ubook11_612
private theorem ubook11_614:Covers book11_6 47 3 92 10:=
  byTotal 69 ubook11_68 ubook11_613
private theorem ubook11_615:Covers book11_6 47 11 69 18:=
  checked 252 28995592763542112 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_616:Covers book11_6 70 11 81 18:=
  checked 259 32615290119292275 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_617:Covers book11_6 82 11 92 18:=
  checked 262 36286289000805666 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_618:Covers book11_6 70 11 92 18:=
  byTotal 81 ubook11_616 ubook11_617
private theorem ubook11_619:Covers book11_6 47 11 92 18:=
  byTotal 69 ubook11_615 ubook11_618
private theorem ubook11_620:Covers book11_6 47 3 92 18:=
  byIndex 10 ubook11_614 ubook11_619
private theorem ubook11_621:Covers book11_6 1 3 92 18:=
  byTotal 46 ubook11_67 ubook11_620
private theorem ubook11_622:Covers book11_6 1 19 46 26:=
  checked 250 39177179746512450 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_623:Covers book11_6 1 27 46 34:=
  checked 262 64968343910181705 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_624:Covers book11_6 1 19 46 34:=
  byIndex 26 ubook11_622 ubook11_623
private theorem ubook11_625:Covers book11_6 47 19 69 26:=
  checked 263 53028180803634675 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_626:Covers book11_6 70 19 81 26:=
  checked 266 60595510918493585 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_627:Covers book11_6 82 19 92 22:=
  checked 268 50056952179656573 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_628:Covers book11_6 82 23 92 26:=
  checked 270 66956510301081771 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_629:Covers book11_6 82 19 92 26:=
  byIndex 22 ubook11_627 ubook11_628
private theorem ubook11_630:Covers book11_6 70 19 92 26:=
  byTotal 81 ubook11_626 ubook11_629
private theorem ubook11_631:Covers book11_6 47 19 92 26:=
  byTotal 69 ubook11_625 ubook11_630
private theorem ubook11_632:Covers book11_6 47 27 69 34:=
  checked 269 89361854947006431 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_633:Covers book11_6 70 27 81 30:=
  checked 271 89361107994167202 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_634:Covers book11_6 70 31 81 34:=
  checked 273 101286528784695528 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_635:Covers book11_6 70 27 81 34:=
  byIndex 30 ubook11_633 ubook11_634
private theorem ubook11_636:Covers book11_6 82 27 87 28:=
  checked 272 78095613591519858 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_637:Covers book11_6 82 29 87 30:=
  checked 273 94501836657875582 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_638:Covers book11_6 82 27 87 30:=
  byIndex 28 ubook11_636 ubook11_637
private theorem ubook11_639:Covers book11_6 88 27 92 28:=
  checked 273 81850751371161779 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_640:Covers book11_6 88 29 90 29:=
  checked 273 82210807497657586 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_641:Covers book11_6 88 30 90 30:=
  checked 274 97034917474235253 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_642:Covers book11_6 88 29 90 30:=
  byIndex 29 ubook11_640 ubook11_641
private theorem ubook11_643:Covers book11_6 91 29 92 29:=
  checked 273 83892432757127969 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_644:Covers book11_6 91 30 92 30:=
  checked 274 99003998766827600 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_645:Covers book11_6 91 29 92 30:=
  byIndex 29 ubook11_643 ubook11_644
private theorem ubook11_646:Covers book11_6 88 29 92 30:=
  byTotal 90 ubook11_642 ubook11_645
private theorem ubook11_647:Covers book11_6 88 27 92 30:=
  byIndex 28 ubook11_639 ubook11_646
private theorem ubook11_648:Covers book11_6 82 27 92 30:=
  byTotal 87 ubook11_638 ubook11_647
private theorem ubook11_649:Covers book11_6 82 31 87 32:=
  checked 274 98441738390146720 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_650:Covers book11_6 82 33 87 34:=
  checked 274 107553163634660258 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_651:Covers book11_6 82 31 87 34:=
  byIndex 32 ubook11_649 ubook11_650
private theorem ubook11_652:Covers book11_6 88 31 92 32:=
  checked 274 103583198818998487 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_653:Covers book11_6 88 33 90 33:=
  checked 275 103312034171883631 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_654:Covers book11_6 88 34 90 34:=
  checked 275 110419101065629258 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_655:Covers book11_6 88 33 90 34:=
  byIndex 33 ubook11_653 ubook11_654
private theorem ubook11_656:Covers book11_6 91 33 92 33:=
  checked 275 105402568843039725 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_657:Covers book11_6 91 34 92 34:=
  checked 275 112646811158297400 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_658:Covers book11_6 91 33 92 34:=
  byIndex 33 ubook11_656 ubook11_657
private theorem ubook11_659:Covers book11_6 88 33 92 34:=
  byTotal 90 ubook11_655 ubook11_658
private theorem ubook11_660:Covers book11_6 88 31 92 34:=
  byIndex 32 ubook11_652 ubook11_659
private theorem ubook11_661:Covers book11_6 82 31 92 34:=
  byTotal 87 ubook11_651 ubook11_660
private theorem ubook11_662:Covers book11_6 82 27 92 34:=
  byIndex 30 ubook11_648 ubook11_661
private theorem ubook11_663:Covers book11_6 70 27 92 34:=
  byTotal 81 ubook11_635 ubook11_662
private theorem ubook11_664:Covers book11_6 47 27 92 34:=
  byTotal 69 ubook11_632 ubook11_663
private theorem ubook11_665:Covers book11_6 47 19 92 34:=
  byIndex 26 ubook11_631 ubook11_664
private theorem ubook11_666:Covers book11_6 1 19 92 34:=
  byTotal 46 ubook11_624 ubook11_665
private theorem ubook11_667:Covers book11_6 1 3 92 34:=
  byIndex 18 ubook11_621 ubook11_666
private theorem lbook11_61:LowCovers book11_6 1 2 92 18:=
  checkedLow 2820787087803849 rfl (by unfold Allows; decide)
private theorem lbook11_62:LowCovers book11_6 1 19 92 34:=
  checkedLow 9763809229958265 rfl (by unfold Allows; decide)
private theorem lbook11_63:LowCovers book11_6 1 2 92 34:=
  lowIndex 18 lbook11_61 lbook11_62
theorem book11_6_cert:Certified book11_6 ∧ LowCertified book11_6:=
  ⟨ubook11_667,lbook11_63⟩

def book11_8:Plan:=pref 8 11 89 29 8 75884730812450611
private theorem ubook11_81:Covers book11_8 1 3 12 9:=
  checked 85 4574794756565780 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_82:Covers book11_8 13 3 23 9:=
  checked 173 3788583809851071 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_83:Covers book11_8 1 3 23 9:=
  byTotal 12 ubook11_81 ubook11_82
private theorem ubook11_84:Covers book11_8 1 10 3 11:=
  empty_tile (by decide)
private theorem ubook11_85:Covers book11_8 4 10 6 10:=
  checked 229 1430978265511122 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_86:Covers book11_8 4 11 6 11:=
  checked 234 1510574827651905 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_87:Covers book11_8 4 10 6 11:=
  byIndex 10 ubook11_85 ubook11_86
private theorem ubook11_88:Covers book11_8 1 10 6 11:=
  byTotal 3 ubook11_84 ubook11_87
private theorem ubook11_89:Covers book11_8 1 12 6 13:=
  checked 236 2990102456590894 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_810:Covers book11_8 1 10 6 13:=
  byIndex 11 ubook11_88 ubook11_89
private theorem ubook11_811:Covers book11_8 7 10 9 10:=
  checked 232 1519860387748063 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_812:Covers book11_8 7 11 9 11:=
  checked 237 1595888528161252 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_813:Covers book11_8 7 10 9 11:=
  byIndex 10 ubook11_811 ubook11_812
private theorem ubook11_814:Covers book11_8 10 10 12 10:=
  checked 235 1605823712048085 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_815:Covers book11_8 10 11 12 11:=
  checked 239 1686461590084592 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_816:Covers book11_8 10 10 12 11:=
  byIndex 10 ubook11_814 ubook11_815
private theorem ubook11_817:Covers book11_8 7 10 12 11:=
  byTotal 9 ubook11_813 ubook11_816
private theorem ubook11_818:Covers book11_8 7 12 12 13:=
  checked 241 3291996224714365 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_819:Covers book11_8 7 10 12 13:=
  byIndex 11 ubook11_817 ubook11_818
private theorem ubook11_820:Covers book11_8 1 10 12 13:=
  byTotal 6 ubook11_810 ubook11_819
private theorem ubook11_821:Covers book11_8 1 14 12 16:=
  checked 244 5873398174907107 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_822:Covers book11_8 1 10 12 16:=
  byIndex 13 ubook11_820 ubook11_821
private theorem ubook11_823:Covers book11_8 13 10 15 10:=
  checked 238 1900926332837049 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_824:Covers book11_8 13 11 15 11:=
  checked 242 1995039012547258 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_825:Covers book11_8 13 10 15 11:=
  byIndex 10 ubook11_823 ubook11_824
private theorem ubook11_826:Covers book11_8 16 10 18 10:=
  checked 240 2220464946361355 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_827:Covers book11_8 16 11 18 11:=
  checked 244 2329870846782458 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_828:Covers book11_8 16 10 18 11:=
  byIndex 10 ubook11_826 ubook11_827
private theorem ubook11_829:Covers book11_8 13 10 18 11:=
  byTotal 15 ubook11_825 ubook11_828
private theorem ubook11_830:Covers book11_8 13 12 18 13:=
  checked 245 3947899669412007 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_831:Covers book11_8 13 10 18 13:=
  byIndex 11 ubook11_829 ubook11_830
private theorem ubook11_832:Covers book11_8 19 10 21 10:=
  checked 242 2533368059778923 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_833:Covers book11_8 19 11 21 11:=
  checked 245 2670728196177014 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_834:Covers book11_8 19 10 21 11:=
  byIndex 10 ubook11_832 ubook11_833
private theorem ubook11_835:Covers book11_8 22 10 23 10:=
  checked 244 2729443026684107 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_836:Covers book11_8 22 11 23 11:=
  checked 247 2877385505071938 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_837:Covers book11_8 22 10 23 11:=
  byIndex 10 ubook11_835 ubook11_836
private theorem ubook11_838:Covers book11_8 19 10 23 11:=
  byTotal 21 ubook11_834 ubook11_837
private theorem ubook11_839:Covers book11_8 19 12 23 13:=
  checked 248 4836584910896259 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_840:Covers book11_8 19 10 23 13:=
  byIndex 11 ubook11_838 ubook11_839
private theorem ubook11_841:Covers book11_8 13 10 23 13:=
  byTotal 18 ubook11_831 ubook11_840
private theorem ubook11_842:Covers book11_8 13 14 23 16:=
  checked 250 7651161776190675 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_843:Covers book11_8 13 10 23 16:=
  byIndex 13 ubook11_841 ubook11_842
private theorem ubook11_844:Covers book11_8 1 10 23 16:=
  byTotal 12 ubook11_822 ubook11_843
private theorem ubook11_845:Covers book11_8 1 3 23 16:=
  byIndex 9 ubook11_83 ubook11_844
private theorem ubook11_846:Covers book11_8 24 3 45 9:=
  checked 206 5881115023381786 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_847:Covers book11_8 24 10 26 10:=
  checked 245 3045520036140784 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_848:Covers book11_8 24 11 26 11:=
  checked 248 3210270247826741 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_849:Covers book11_8 24 10 26 11:=
  byIndex 10 ubook11_847 ubook11_848
private theorem ubook11_850:Covers book11_8 27 10 29 10:=
  checked 247 3341966108133505 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_851:Covers book11_8 27 11 29 11:=
  checked 250 3522673385091561 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_852:Covers book11_8 27 10 29 11:=
  byIndex 10 ubook11_850 ubook11_851
private theorem ubook11_853:Covers book11_8 24 10 29 11:=
  byTotal 26 ubook11_849 ubook11_852
private theorem ubook11_854:Covers book11_8 24 12 29 13:=
  checked 251 5884313439492572 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_855:Covers book11_8 24 10 29 13:=
  byIndex 11 ubook11_853 ubook11_854
private theorem ubook11_856:Covers book11_8 30 10 32 10:=
  checked 249 3632360975308578 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_857:Covers book11_8 30 11 32 11:=
  checked 251 3847274361991174 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_858:Covers book11_8 30 10 32 11:=
  byIndex 10 ubook11_856 ubook11_857
private theorem ubook11_859:Covers book11_8 33 10 34 10:=
  checked 250 3828831902675472 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_860:Covers book11_8 33 11 34 11:=
  checked 252 4055302999760316 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_861:Covers book11_8 33 10 34 11:=
  byIndex 10 ubook11_859 ubook11_860
private theorem ubook11_862:Covers book11_8 30 10 34 11:=
  byTotal 32 ubook11_858 ubook11_861
private theorem ubook11_863:Covers book11_8 30 12 34 13:=
  checked 253 6749346527324979 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_864:Covers book11_8 30 10 34 13:=
  byIndex 11 ubook11_862 ubook11_863
private theorem ubook11_865:Covers book11_8 24 10 34 13:=
  byTotal 29 ubook11_855 ubook11_864
private theorem ubook11_866:Covers book11_8 24 14 34 16:=
  checked 255 10576173355754484 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_867:Covers book11_8 24 10 34 16:=
  byIndex 13 ubook11_865 ubook11_866
private theorem ubook11_868:Covers book11_8 35 10 37 10:=
  checked 251 4129832405738914 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_869:Covers book11_8 35 11 37 11:=
  checked 253 4373931364948015 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_870:Covers book11_8 35 10 37 11:=
  byIndex 10 ubook11_868 ubook11_869
private theorem ubook11_871:Covers book11_8 38 10 40 10:=
  checked 252 4427767684827168 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_872:Covers book11_8 38 11 40 11:=
  checked 254 4689409024949488 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_873:Covers book11_8 38 10 40 11:=
  byIndex 10 ubook11_871 ubook11_872
private theorem ubook11_874:Covers book11_8 35 10 40 11:=
  byTotal 37 ubook11_870 ubook11_873
private theorem ubook11_875:Covers book11_8 35 12 40 13:=
  checked 255 7779418559162776 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_876:Covers book11_8 35 10 40 13:=
  byIndex 11 ubook11_874 ubook11_875
private theorem ubook11_877:Covers book11_8 41 10 43 10:=
  checked 254 4699944436910633 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_878:Covers book11_8 41 11 43 11:=
  checked 256 4977707443852580 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_879:Covers book11_8 41 10 43 11:=
  byIndex 10 ubook11_877 ubook11_878
private theorem ubook11_880:Covers book11_8 44 10 45 10:=
  checked 255 4886137914112717 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_881:Covers book11_8 44 11 45 11:=
  checked 257 5174967422345633 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_882:Covers book11_8 44 10 45 11:=
  byIndex 10 ubook11_880 ubook11_881
private theorem ubook11_883:Covers book11_8 41 10 45 11:=
  byTotal 43 ubook11_879 ubook11_882
private theorem ubook11_884:Covers book11_8 41 12 45 13:=
  checked 257 8608519092279891 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_885:Covers book11_8 41 10 45 13:=
  byIndex 11 ubook11_883 ubook11_884
private theorem ubook11_886:Covers book11_8 35 10 45 13:=
  byTotal 40 ubook11_876 ubook11_885
private theorem ubook11_887:Covers book11_8 35 14 45 16:=
  checked 258 13483422455269991 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_888:Covers book11_8 35 10 45 16:=
  byIndex 13 ubook11_886 ubook11_887
private theorem ubook11_889:Covers book11_8 24 10 45 16:=
  byTotal 34 ubook11_867 ubook11_888
private theorem ubook11_890:Covers book11_8 24 3 45 16:=
  byIndex 9 ubook11_846 ubook11_889
private theorem ubook11_891:Covers book11_8 1 3 45 16:=
  byTotal 23 ubook11_845 ubook11_890
private theorem ubook11_892:Covers book11_8 1 17 23 29:=
  checked 252 30156141686986724 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_893:Covers book11_8 24 17 45 29:=
  checked 260 44123679684911518 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_894:Covers book11_8 1 17 45 29:=
  byTotal 23 ubook11_892 ubook11_893
private theorem ubook11_895:Covers book11_8 1 3 45 29:=
  byIndex 16 ubook11_891 ubook11_894
private theorem ubook11_896:Covers book11_8 46 3 67 9:=
  checked 236 7353924775127891 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_897:Covers book11_8 46 10 48 10:=
  checked 256 5174340017446704 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_898:Covers book11_8 46 11 48 11:=
  checked 257 5506463291090826 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_899:Covers book11_8 46 10 48 11:=
  byIndex 10 ubook11_897 ubook11_898
private theorem ubook11_8100:Covers book11_8 49 10 51 10:=
  checked 257 5459705751644316 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_8101:Covers book11_8 49 11 51 11:=
  checked 258 5810026668601246 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_8102:Covers book11_8 49 10 51 11:=
  byIndex 10 ubook11_8100 ubook11_8101
private theorem ubook11_8103:Covers book11_8 46 10 51 11:=
  byTotal 48 ubook11_899 ubook11_8102
private theorem ubook11_8104:Covers book11_8 46 12 51 13:=
  checked 259 9599880069054857 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_8105:Covers book11_8 46 10 51 13:=
  byIndex 11 ubook11_8103 ubook11_8104
private theorem ubook11_8106:Covers book11_8 52 10 54 10:=
  checked 258 5742188748549435 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_8107:Covers book11_8 52 11 54 11:=
  checked 259 6110572509209361 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_8108:Covers book11_8 52 10 54 11:=
  byIndex 10 ubook11_8106 ubook11_8107
private theorem ubook11_8109:Covers book11_8 55 10 56 10:=
  checked 258 5947932312420106 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_8110:Covers book11_8 55 11 56 11:=
  checked 260 6299315462249244 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_8111:Covers book11_8 55 10 56 11:=
  byIndex 10 ubook11_8109 ubook11_8110
private theorem ubook11_8112:Covers book11_8 52 10 56 11:=
  byTotal 54 ubook11_8108 ubook11_8111
private theorem ubook11_8113:Covers book11_8 52 12 56 13:=
  checked 260 10444014981550191 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_8114:Covers book11_8 52 10 56 13:=
  byIndex 11 ubook11_8112 ubook11_8113
private theorem ubook11_8115:Covers book11_8 46 10 56 13:=
  byTotal 51 ubook11_8105 ubook11_8114
private theorem ubook11_8116:Covers book11_8 46 14 56 16:=
  checked 261 16305329747236718 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_8117:Covers book11_8 46 10 56 16:=
  byIndex 13 ubook11_8115 ubook11_8116
private theorem ubook11_8118:Covers book11_8 57 10 59 10:=
  checked 259 6226599855014203 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_8119:Covers book11_8 57 11 59 11:=
  checked 260 6625980436018498 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_8120:Covers book11_8 57 10 59 11:=
  byIndex 10 ubook11_8118 ubook11_8119
private theorem ubook11_8121:Covers book11_8 60 10 62 10:=
  checked 260 6502547896108637 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_8122:Covers book11_8 60 11 62 11:=
  checked 261 6919542167733120 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_8123:Covers book11_8 60 10 62 11:=
  byIndex 10 ubook11_8121 ubook11_8122
private theorem ubook11_8124:Covers book11_8 57 10 62 11:=
  byTotal 59 ubook11_8120 ubook11_8123
private theorem ubook11_8125:Covers book11_8 57 12 62 13:=
  checked 262 11402787237882300 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_8126:Covers book11_8 57 10 62 13:=
  byIndex 11 ubook11_8124 ubook11_8125
private theorem ubook11_8127:Covers book11_8 63 10 65 10:=
  checked 261 6775710203183205 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_8128:Covers book11_8 63 11 65 11:=
  checked 262 7210198547496398 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_8129:Covers book11_8 63 10 65 11:=
  byIndex 10 ubook11_8127 ubook11_8128
private theorem ubook11_8130:Covers book11_8 66 10 67 10:=
  checked 261 6978464158260976 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_8131:Covers book11_8 66 11 67 11:=
  checked 263 7390748864236143 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_8132:Covers book11_8 66 10 67 11:=
  byIndex 10 ubook11_8130 ubook11_8131
private theorem ubook11_8133:Covers book11_8 63 10 67 11:=
  byTotal 65 ubook11_8129 ubook11_8132
private theorem ubook11_8134:Covers book11_8 63 12 67 13:=
  checked 263 12225769758058462 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_8135:Covers book11_8 63 10 67 13:=
  byIndex 11 ubook11_8133 ubook11_8134
private theorem ubook11_8136:Covers book11_8 57 10 67 13:=
  byTotal 62 ubook11_8126 ubook11_8135
private theorem ubook11_8137:Covers book11_8 57 14 67 16:=
  checked 264 19044838052604622 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_8138:Covers book11_8 57 10 67 16:=
  byIndex 13 ubook11_8136 ubook11_8137
private theorem ubook11_8139:Covers book11_8 46 10 67 16:=
  byTotal 56 ubook11_8117 ubook11_8138
private theorem ubook11_8140:Covers book11_8 46 3 67 16:=
  byIndex 9 ubook11_896 ubook11_8139
private theorem ubook11_8141:Covers book11_8 68 3 78 6:=
  checked 250 3501484304515523 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_8142:Covers book11_8 68 7 78 9:=
  checked 258 7643351562030397 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_8143:Covers book11_8 68 3 78 9:=
  byIndex 6 ubook11_8141 ubook11_8142
private theorem ubook11_8144:Covers book11_8 79 3 89 6:=
  checked 255 3892248818463841 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_8145:Covers book11_8 79 7 89 9:=
  checked 261 8572267919358614 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_8146:Covers book11_8 79 3 89 9:=
  byIndex 6 ubook11_8144 ubook11_8145
private theorem ubook11_8147:Covers book11_8 68 3 89 9:=
  byTotal 78 ubook11_8143 ubook11_8146
private theorem ubook11_8148:Covers book11_8 68 10 70 10:=
  checked 262 7247938722805940 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_8149:Covers book11_8 68 11 70 11:=
  checked 263 7712694425221212 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_8150:Covers book11_8 68 10 70 11:=
  byIndex 10 ubook11_8148 ubook11_8149
private theorem ubook11_8151:Covers book11_8 71 10 73 10:=
  checked 263 7514805328983329 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_8152:Covers book11_8 71 11 73 11:=
  checked 264 7996610116620878 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_8153:Covers book11_8 71 10 73 11:=
  byIndex 10 ubook11_8151 ubook11_8152
private theorem ubook11_8154:Covers book11_8 68 10 73 11:=
  byTotal 70 ubook11_8150 ubook11_8153
private theorem ubook11_8155:Covers book11_8 68 12 73 13:=
  checked 264 13215147821664505 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_8156:Covers book11_8 68 10 73 13:=
  byIndex 11 ubook11_8154 ubook11_8155
private theorem ubook11_8157:Covers book11_8 74 10 76 10:=
  checked 263 7816005004288679 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_8158:Covers book11_8 74 11 76 11:=
  checked 264 8317005382943229 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_8159:Covers book11_8 74 10 76 11:=
  byIndex 10 ubook11_8157 ubook11_8158
private theorem ubook11_8160:Covers book11_8 77 10 78 10:=
  checked 264 7978811470685897 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_8161:Covers book11_8 77 11 78 11:=
  checked 265 8490298561333512 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_8162:Covers book11_8 77 10 78 11:=
  byIndex 10 ubook11_8160 ubook11_8161
private theorem ubook11_8163:Covers book11_8 74 10 78 11:=
  byTotal 76 ubook11_8159 ubook11_8162
private theorem ubook11_8164:Covers book11_8 74 12 78 13:=
  checked 265 14021281673492903 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_8165:Covers book11_8 74 10 78 13:=
  byIndex 11 ubook11_8163 ubook11_8164
private theorem ubook11_8166:Covers book11_8 68 10 78 13:=
  byTotal 73 ubook11_8156 ubook11_8165
private theorem ubook11_8167:Covers book11_8 68 14 78 16:=
  checked 266 21806161360846464 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_8168:Covers book11_8 68 10 78 16:=
  byIndex 13 ubook11_8166 ubook11_8167
private theorem ubook11_8169:Covers book11_8 79 10 81 10:=
  checked 264 8278561080071580 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_8170:Covers book11_8 79 11 81 11:=
  checked 265 8809155367303547 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_8171:Covers book11_8 79 10 81 11:=
  byIndex 10 ubook11_8169 ubook11_8170
private theorem ubook11_8172:Covers book11_8 82 10 84 10:=
  checked 265 8537729404210911 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_8173:Covers book11_8 82 11 84 11:=
  checked 266 9085061615562321 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_8174:Covers book11_8 82 10 84 11:=
  byIndex 10 ubook11_8172 ubook11_8173
private theorem ubook11_8175:Covers book11_8 79 10 84 11:=
  byTotal 81 ubook11_8171 ubook11_8174
private theorem ubook11_8176:Covers book11_8 79 12 84 13:=
  checked 266 14992447769879023 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_8177:Covers book11_8 79 10 84 13:=
  byIndex 11 ubook11_8175 ubook11_8176
private theorem ubook11_8178:Covers book11_8 85 10 87 10:=
  checked 265 8836040016882420 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_8179:Covers book11_8 85 11 87 11:=
  checked 266 9402395430975012 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_8180:Covers book11_8 85 10 87 11:=
  byIndex 10 ubook11_8178 ubook11_8179
private theorem ubook11_8181:Covers book11_8 88 10 89 10:=
  checked 266 8992333186241402 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_8182:Covers book11_8 88 11 89 11:=
  checked 267 9568701025863454 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_8183:Covers book11_8 88 10 89 11:=
  byIndex 10 ubook11_8181 ubook11_8182
private theorem ubook11_8184:Covers book11_8 85 10 89 11:=
  byTotal 87 ubook11_8180 ubook11_8183
private theorem ubook11_8185:Covers book11_8 85 12 89 13:=
  checked 267 15782173509924760 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_8186:Covers book11_8 85 10 89 13:=
  byIndex 11 ubook11_8184 ubook11_8185
private theorem ubook11_8187:Covers book11_8 79 10 89 13:=
  byTotal 84 ubook11_8177 ubook11_8186
private theorem ubook11_8188:Covers book11_8 79 14 89 16:=
  checked 268 24514231870265905 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_8189:Covers book11_8 79 10 89 16:=
  byIndex 13 ubook11_8187 ubook11_8188
private theorem ubook11_8190:Covers book11_8 68 10 89 16:=
  byTotal 78 ubook11_8168 ubook11_8189
private theorem ubook11_8191:Covers book11_8 68 3 89 16:=
  byIndex 9 ubook11_8147 ubook11_8190
private theorem ubook11_8192:Covers book11_8 46 3 89 16:=
  byTotal 67 ubook11_8140 ubook11_8191
private theorem ubook11_8193:Covers book11_8 46 17 67 23:=
  checked 265 38796378564415440 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_8194:Covers book11_8 46 24 67 29:=
  checked 270 60049860359863413 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_8195:Covers book11_8 46 17 67 29:=
  byIndex 23 ubook11_8193 ubook11_8194
private theorem ubook11_8196:Covers book11_8 68 17 78 23:=
  checked 268 44072501823488212 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_8197:Covers book11_8 79 17 89 20:=
  checked 270 36329883123007096 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_8198:Covers book11_8 79 21 89 23:=
  checked 272 48972381215306089 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_8199:Covers book11_8 79 17 89 23:=
  byIndex 20 ubook11_8197 ubook11_8198
private theorem ubook11_8200:Covers book11_8 68 17 89 23:=
  byTotal 78 ubook11_8196 ubook11_8199
private theorem ubook11_8201:Covers book11_8 68 24 78 26:=
  checked 272 56694604092772373 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_8202:Covers book11_8 68 27 78 29:=
  checked 274 67745638324677504 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_8203:Covers book11_8 68 24 78 29:=
  byIndex 26 ubook11_8201 ubook11_8202
private theorem ubook11_8204:Covers book11_8 79 24 84 26:=
  checked 273 60449040433444103 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_8205:Covers book11_8 85 24 89 25:=
  checked 274 61783057564530252 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_8206:Covers book11_8 85 26 89 26:=
  checked 274 63502674557435370 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_8207:Covers book11_8 85 24 89 26:=
  byIndex 25 ubook11_8205 ubook11_8206
private theorem ubook11_8208:Covers book11_8 79 24 89 26:=
  byTotal 84 ubook11_8204 ubook11_8207
private theorem ubook11_8209:Covers book11_8 79 27 84 28:=
  checked 274 67059026840106878 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_8210:Covers book11_8 79 29 84 29:=
  checked 275 72199894806331152 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_8211:Covers book11_8 79 27 84 29:=
  byIndex 28 ubook11_8209 ubook11_8210
private theorem ubook11_8212:Covers book11_8 85 27 89 28:=
  checked 275 70433723221010267 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_8213:Covers book11_8 85 29 87 29:=
  checked 275 74577965896046966 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_8214:Covers book11_8 88 29 89 29:=
  checked 276 75822689933103041 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_8215:Covers book11_8 85 29 89 29:=
  byTotal 87 ubook11_8213 ubook11_8214
private theorem ubook11_8216:Covers book11_8 85 27 89 29:=
  byIndex 28 ubook11_8212 ubook11_8215
private theorem ubook11_8217:Covers book11_8 79 27 89 29:=
  byTotal 84 ubook11_8211 ubook11_8216
private theorem ubook11_8218:Covers book11_8 79 24 89 29:=
  byIndex 26 ubook11_8208 ubook11_8217
private theorem ubook11_8219:Covers book11_8 68 24 89 29:=
  byTotal 78 ubook11_8203 ubook11_8218
private theorem ubook11_8220:Covers book11_8 68 17 89 29:=
  byIndex 23 ubook11_8200 ubook11_8219
private theorem ubook11_8221:Covers book11_8 46 17 89 29:=
  byTotal 67 ubook11_8195 ubook11_8220
private theorem ubook11_8222:Covers book11_8 46 3 89 29:=
  byIndex 16 ubook11_8192 ubook11_8221
private theorem ubook11_8223:Covers book11_8 1 3 89 29:=
  byTotal 45 ubook11_895 ubook11_8222
private theorem lbook11_81:LowCovers book11_8 1 2 45 29:=
  checkedLow 2880276152487528 rfl (by unfold Allows; decide)
private theorem lbook11_82:LowCovers book11_8 46 2 89 15:=
  checkedLow 1865282514804039 rfl (by unfold Allows; decide)
private theorem lbook11_83:LowCovers book11_8 46 16 89 29:=
  checkedLow 6962266677530068 rfl (by unfold Allows; decide)
private theorem lbook11_84:LowCovers book11_8 46 2 89 29:=
  lowIndex 15 lbook11_82 lbook11_83
private theorem lbook11_85:LowCovers book11_8 1 2 89 29:=
  lowTotal 45 lbook11_81 lbook11_84
theorem book11_8_cert:Certified book11_8 ∧ LowCertified book11_8:=
  ⟨ubook11_8223,lbook11_85⟩

def book11_12:Plan:=pref 12 11 56 27 8 43587544944486752
private theorem ubook11_121:Covers book11_12 1 3 14 9:=
  checked 154 2693836591549733 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_122:Covers book11_12 15 3 28 9:=
  checked 217 3485493712022811 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_123:Covers book11_12 1 3 28 9:=
  byTotal 14 ubook11_121 ubook11_122
private theorem ubook11_124:Covers book11_12 1 10 4 10:=
  checked 247 1218641815732434 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_125:Covers book11_12 1 11 4 11:=
  checked 251 1299039016322573 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_126:Covers book11_12 1 10 4 11:=
  byIndex 10 ubook11_124 ubook11_125
private theorem ubook11_127:Covers book11_12 5 10 7 10:=
  checked 250 1301721321376922 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_128:Covers book11_12 5 11 7 11:=
  checked 253 1385630008897189 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_129:Covers book11_12 5 10 7 11:=
  byIndex 10 ubook11_127 ubook11_128
private theorem ubook11_1210:Covers book11_12 1 10 7 11:=
  byTotal 4 ubook11_126 ubook11_129
private theorem ubook11_1211:Covers book11_12 1 12 7 12:=
  checked 254 2570622936553887 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1212:Covers book11_12 1 10 7 12:=
  byIndex 11 ubook11_1210 ubook11_1211
private theorem ubook11_1213:Covers book11_12 8 10 11 10:=
  checked 252 1421636993932720 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1214:Covers book11_12 8 11 11 11:=
  checked 255 1502966011937214 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1215:Covers book11_12 8 10 11 11:=
  byIndex 10 ubook11_1213 ubook11_1214
private theorem ubook11_1216:Covers book11_12 12 10 14 10:=
  checked 255 1622022880208598 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1217:Covers book11_12 12 11 14 11:=
  checked 257 1719220206742467 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1218:Covers book11_12 12 10 14 11:=
  byIndex 10 ubook11_1216 ubook11_1217
private theorem ubook11_1219:Covers book11_12 8 10 14 11:=
  byTotal 11 ubook11_1215 ubook11_1218
private theorem ubook11_1220:Covers book11_12 8 12 14 12:=
  checked 258 2922156600407894 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1221:Covers book11_12 8 10 14 12:=
  byIndex 11 ubook11_1219 ubook11_1220
private theorem ubook11_1222:Covers book11_12 1 10 14 12:=
  byTotal 7 ubook11_1212 ubook11_1221
private theorem ubook11_1223:Covers book11_12 1 13 14 15:=
  checked 257 5325111051524030 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1224:Covers book11_12 1 10 14 15:=
  byIndex 12 ubook11_1222 ubook11_1223
private theorem ubook11_1225:Covers book11_12 15 10 18 10:=
  checked 256 2030055929954469 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1226:Covers book11_12 15 11 18 11:=
  checked 259 2141150580818237 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1227:Covers book11_12 15 10 18 11:=
  byIndex 10 ubook11_1225 ubook11_1226
private theorem ubook11_1228:Covers book11_12 19 10 21 10:=
  checked 258 2319757548937948 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1229:Covers book11_12 19 11 21 11:=
  checked 260 2457918190753392 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1230:Covers book11_12 19 10 21 11:=
  byIndex 10 ubook11_1228 ubook11_1229
private theorem ubook11_1231:Covers book11_12 15 10 21 11:=
  byTotal 18 ubook11_1227 ubook11_1230
private theorem ubook11_1232:Covers book11_12 15 12 21 12:=
  checked 261 3910809668315033 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1233:Covers book11_12 15 10 21 12:=
  byIndex 11 ubook11_1231 ubook11_1232
private theorem ubook11_1234:Covers book11_12 22 10 25 10:=
  checked 260 2705624457808306 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1235:Covers book11_12 22 11 25 11:=
  checked 261 2879931229491645 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1236:Covers book11_12 22 10 25 11:=
  byIndex 10 ubook11_1234 ubook11_1235
private theorem ubook11_1237:Covers book11_12 26 10 28 10:=
  checked 261 2997085137624394 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1238:Covers book11_12 26 11 28 11:=
  checked 263 3175135024317750 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1239:Covers book11_12 26 10 28 11:=
  byIndex 10 ubook11_1237 ubook11_1238
private theorem ubook11_1240:Covers book11_12 22 10 28 11:=
  byTotal 25 ubook11_1236 ubook11_1239
private theorem ubook11_1241:Covers book11_12 22 12 28 12:=
  checked 263 5037758076585196 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1242:Covers book11_12 22 10 28 12:=
  byIndex 11 ubook11_1240 ubook11_1241
private theorem ubook11_1243:Covers book11_12 15 10 28 12:=
  byTotal 21 ubook11_1233 ubook11_1242
private theorem ubook11_1244:Covers book11_12 15 13 28 15:=
  checked 263 8070271645194317 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1245:Covers book11_12 15 10 28 15:=
  byIndex 12 ubook11_1243 ubook11_1244
private theorem ubook11_1246:Covers book11_12 1 10 28 15:=
  byTotal 14 ubook11_1224 ubook11_1245
private theorem ubook11_1247:Covers book11_12 1 3 28 15:=
  byIndex 9 ubook11_123 ubook11_1246
private theorem ubook11_1248:Covers book11_12 29 3 42 9:=
  checked 240 4557534557829908 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1249:Covers book11_12 43 3 56 6:=
  checked 252 2493081654409737 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1250:Covers book11_12 43 7 56 9:=
  checked 262 5406332674826833 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1251:Covers book11_12 43 3 56 9:=
  byIndex 6 ubook11_1249 ubook11_1250
private theorem ubook11_1252:Covers book11_12 29 3 56 9:=
  byTotal 42 ubook11_1248 ubook11_1251
private theorem ubook11_1253:Covers book11_12 29 10 32 10:=
  checked 262 3386584612586051 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1254:Covers book11_12 29 11 32 11:=
  checked 264 3587548130895657 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1255:Covers book11_12 29 10 32 11:=
  byIndex 10 ubook11_1253 ubook11_1254
private theorem ubook11_1256:Covers book11_12 33 10 35 10:=
  checked 264 3654709338683210 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1257:Covers book11_12 33 11 35 11:=
  checked 265 3889685903413141 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1258:Covers book11_12 33 10 35 11:=
  byIndex 10 ubook11_1256 ubook11_1257
private theorem ubook11_1259:Covers book11_12 29 10 35 11:=
  byTotal 32 ubook11_1255 ubook11_1258
private theorem ubook11_1260:Covers book11_12 29 12 35 12:=
  checked 265 6142949040839382 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1261:Covers book11_12 29 10 35 12:=
  byIndex 11 ubook11_1259 ubook11_1260
private theorem ubook11_1262:Covers book11_12 36 10 39 10:=
  checked 264 4054375484530787 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1263:Covers book11_12 36 11 39 11:=
  checked 266 4294717557722241 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1264:Covers book11_12 36 10 39 11:=
  byIndex 10 ubook11_1262 ubook11_1263
private theorem ubook11_1265:Covers book11_12 40 10 42 10:=
  checked 266 4313432854550232 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1266:Covers book11_12 40 11 42 11:=
  checked 267 4590534348538635 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1267:Covers book11_12 40 10 42 11:=
  byIndex 10 ubook11_1265 ubook11_1266
private theorem ubook11_1268:Covers book11_12 36 10 42 11:=
  byTotal 39 ubook11_1264 ubook11_1267
private theorem ubook11_1269:Covers book11_12 36 12 42 12:=
  checked 267 7226901243728044 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1270:Covers book11_12 36 10 42 12:=
  byIndex 11 ubook11_1268 ubook11_1269
private theorem ubook11_1271:Covers book11_12 29 10 42 12:=
  byTotal 35 ubook11_1261 ubook11_1270
private theorem ubook11_1272:Covers book11_12 29 13 42 15:=
  checked 267 11487561664398194 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1273:Covers book11_12 29 10 42 15:=
  byIndex 12 ubook11_1271 ubook11_1272
private theorem ubook11_1274:Covers book11_12 43 10 46 10:=
  checked 266 4709279663239493 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1275:Covers book11_12 43 11 46 11:=
  checked 268 4988266160664165 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1276:Covers book11_12 43 10 46 11:=
  byIndex 10 ubook11_1274 ubook11_1275
private theorem ubook11_1277:Covers book11_12 47 10 49 10:=
  checked 267 4982726869103724 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1278:Covers book11_12 47 11 49 11:=
  checked 268 5302580993726688 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1279:Covers book11_12 47 10 49 11:=
  byIndex 10 ubook11_1277 ubook11_1278
private theorem ubook11_1280:Covers book11_12 43 10 49 11:=
  byTotal 46 ubook11_1276 ubook11_1279
private theorem ubook11_1281:Covers book11_12 43 12 49 12:=
  checked 269 8290083276496270 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1282:Covers book11_12 43 10 49 12:=
  byIndex 11 ubook11_1280 ubook11_1281
private theorem ubook11_1283:Covers book11_12 50 10 53 10:=
  checked 268 5351547608981728 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1284:Covers book11_12 50 11 53 11:=
  checked 269 5695061475456082 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1285:Covers book11_12 50 10 53 11:=
  byIndex 10 ubook11_1283 ubook11_1284
private theorem ubook11_1286:Covers book11_12 54 10 56 10:=
  checked 269 5619309212936590 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1287:Covers book11_12 54 11 56 11:=
  checked 270 5979939341276130 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1288:Covers book11_12 54 10 56 11:=
  byIndex 10 ubook11_1286 ubook11_1287
private theorem ubook11_1289:Covers book11_12 50 10 56 11:=
  byTotal 53 ubook11_1285 ubook11_1288
private theorem ubook11_1290:Covers book11_12 50 12 56 12:=
  checked 270 9376213880366187 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1291:Covers book11_12 50 10 56 12:=
  byIndex 11 ubook11_1289 ubook11_1290
private theorem ubook11_1292:Covers book11_12 43 10 56 12:=
  byTotal 49 ubook11_1282 ubook11_1291
private theorem ubook11_1293:Covers book11_12 43 13 56 15:=
  checked 270 14843251564444770 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1294:Covers book11_12 43 10 56 15:=
  byIndex 12 ubook11_1292 ubook11_1293
private theorem ubook11_1295:Covers book11_12 29 10 56 15:=
  byTotal 42 ubook11_1273 ubook11_1294
private theorem ubook11_1296:Covers book11_12 29 3 56 15:=
  byIndex 9 ubook11_1252 ubook11_1295
private theorem ubook11_1297:Covers book11_12 1 3 56 15:=
  byTotal 28 ubook11_1247 ubook11_1296
private theorem ubook11_1298:Covers book11_12 1 16 28 27:=
  checked 263 24186220661457783 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1299:Covers book11_12 29 16 42 21:=
  checked 270 22974965024065409 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_12100:Covers book11_12 43 16 56 18:=
  checked 272 21457764000462351 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_12101:Covers book11_12 43 19 56 21:=
  checked 274 29321517283875717 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_12102:Covers book11_12 43 16 56 21:=
  byIndex 18 ubook11_12100 ubook11_12101
private theorem ubook11_12103:Covers book11_12 29 16 56 21:=
  byTotal 42 ubook11_1299 ubook11_12102
private theorem ubook11_12104:Covers book11_12 29 22 42 27:=
  checked 274 32604627440088329 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_12105:Covers book11_12 43 22 49 24:=
  checked 275 34230432050915659 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_12106:Covers book11_12 50 22 56 23:=
  checked 276 30969183605016852 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_12107:Covers book11_12 50 24 56 24:=
  checked 277 38277881140508551 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_12108:Covers book11_12 50 22 56 24:=
  byIndex 23 ubook11_12106 ubook11_12107
private theorem ubook11_12109:Covers book11_12 43 22 56 24:=
  byTotal 49 ubook11_12105 ubook11_12108
private theorem ubook11_12110:Covers book11_12 43 25 49 27:=
  checked 277 36889236814030767 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_12111:Covers book11_12 50 25 53 26:=
  checked 277 38525827552747789 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_12112:Covers book11_12 54 25 56 26:=
  checked 278 40314321958214085 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_12113:Covers book11_12 50 25 56 26:=
  byTotal 53 ubook11_12111 ubook11_12112
private theorem ubook11_12114:Covers book11_12 50 27 56 27:=
  checked 278 41417350013502916 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_12115:Covers book11_12 50 25 56 27:=
  byIndex 26 ubook11_12113 ubook11_12114
private theorem ubook11_12116:Covers book11_12 43 25 56 27:=
  byTotal 49 ubook11_12110 ubook11_12115
private theorem ubook11_12117:Covers book11_12 43 22 56 27:=
  byIndex 24 ubook11_12109 ubook11_12116
private theorem ubook11_12118:Covers book11_12 29 22 56 27:=
  byTotal 42 ubook11_12104 ubook11_12117
private theorem ubook11_12119:Covers book11_12 29 16 56 27:=
  byIndex 21 ubook11_12103 ubook11_12118
private theorem ubook11_12120:Covers book11_12 1 16 56 27:=
  byTotal 28 ubook11_1298 ubook11_12119
private theorem ubook11_12121:Covers book11_12 1 3 56 27:=
  byIndex 15 ubook11_1297 ubook11_12120
private theorem lbook11_121:LowCovers book11_12 1 2 56 14:=
  checkedLow 968249007027925 rfl (by unfold Allows; decide)
private theorem lbook11_122:LowCovers book11_12 1 15 56 27:=
  checkedLow 3438287135844036 rfl (by unfold Allows; decide)
private theorem lbook11_123:LowCovers book11_12 1 2 56 27:=
  lowIndex 14 lbook11_121 lbook11_122
theorem book11_12_cert:Certified book11_12 ∧ LowCertified book11_12:=
  ⟨ubook11_12121,lbook11_123⟩

def book11_15:Plan:=pref 15 11 66 22 6 29654059087434732
private theorem ubook11_151:Covers book11_15 1 3 17 7:=
  checked 206 1092697835925759 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_152:Covers book11_15 1 8 17 12:=
  checked 257 3255441980983807 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_153:Covers book11_15 1 3 17 12:=
  byIndex 7 ubook11_151 ubook11_152
private theorem ubook11_154:Covers book11_15 18 3 33 7:=
  checked 249 1662906503190467 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_155:Covers book11_15 18 8 33 12:=
  checked 266 5742643175553346 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_156:Covers book11_15 18 3 33 12:=
  byIndex 7 ubook11_154 ubook11_155
private theorem ubook11_157:Covers book11_15 1 3 33 12:=
  byTotal 17 ubook11_153 ubook11_156
private theorem ubook11_158:Covers book11_15 1 13 33 22:=
  checked 269 16479373911727735 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_159:Covers book11_15 1 3 33 22:=
  byIndex 12 ubook11_157 ubook11_158
private theorem ubook11_1510:Covers book11_15 34 3 50 7:=
  checked 262 2350651629703611 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1511:Covers book11_15 34 8 50 12:=
  checked 271 8329211961751997 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1512:Covers book11_15 34 3 50 12:=
  byIndex 7 ubook11_1510 ubook11_1511
private theorem ubook11_1513:Covers book11_15 51 3 66 7:=
  checked 269 2992562316427417 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1514:Covers book11_15 51 8 66 12:=
  checked 275 10687447357426812 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1515:Covers book11_15 51 3 66 12:=
  byIndex 7 ubook11_1513 ubook11_1514
private theorem ubook11_1516:Covers book11_15 34 3 66 12:=
  byTotal 50 ubook11_1512 ubook11_1515
private theorem ubook11_1517:Covers book11_15 34 13 50 17:=
  checked 276 14060600018687001 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1518:Covers book11_15 34 18 50 22:=
  checked 279 23009098692910738 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1519:Covers book11_15 34 13 50 22:=
  byIndex 17 ubook11_1517 ubook11_1518
private theorem ubook11_1520:Covers book11_15 51 13 58 17:=
  checked 278 16039013319674835 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1521:Covers book11_15 59 13 66 15:=
  checked 279 16566424738129321 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1522:Covers book11_15 59 16 66 17:=
  checked 280 17980444714931679 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1523:Covers book11_15 59 13 66 17:=
  byIndex 15 ubook11_1521 ubook11_1522
private theorem ubook11_1524:Covers book11_15 51 13 66 17:=
  byTotal 58 ubook11_1520 ubook11_1523
private theorem ubook11_1525:Covers book11_15 51 18 58 20:=
  checked 280 22848920351254899 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1526:Covers book11_15 51 21 58 22:=
  checked 281 26185383716659588 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1527:Covers book11_15 51 18 58 22:=
  byIndex 20 ubook11_1525 ubook11_1526
private theorem ubook11_1528:Covers book11_15 59 18 62 20:=
  checked 281 24221104308938153 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1529:Covers book11_15 63 18 66 18:=
  checked 281 23887579329768446 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1530:Covers book11_15 63 19 66 19:=
  checked 281 24791526063690874 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1531:Covers book11_15 63 18 66 19:=
  byIndex 18 ubook11_1529 ubook11_1530
private theorem ubook11_1532:Covers book11_15 63 20 66 20:=
  checked 281 25695472797613301 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1533:Covers book11_15 63 18 66 20:=
  byIndex 19 ubook11_1531 ubook11_1532
private theorem ubook11_1534:Covers book11_15 59 18 66 20:=
  byTotal 62 ubook11_1528 ubook11_1533
private theorem ubook11_1535:Covers book11_15 59 21 62 22:=
  checked 281 27875754388957614 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1536:Covers book11_15 63 21 66 21:=
  checked 282 26480378406091921 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1537:Covers book11_15 63 22 66 22:=
  checked 282 29433929427078382 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1538:Covers book11_15 63 21 66 22:=
  byIndex 21 ubook11_1536 ubook11_1537
private theorem ubook11_1539:Covers book11_15 59 21 66 22:=
  byTotal 62 ubook11_1535 ubook11_1538
private theorem ubook11_1540:Covers book11_15 59 18 66 22:=
  byIndex 20 ubook11_1534 ubook11_1539
private theorem ubook11_1541:Covers book11_15 51 18 66 22:=
  byTotal 58 ubook11_1527 ubook11_1540
private theorem ubook11_1542:Covers book11_15 51 13 66 22:=
  byIndex 17 ubook11_1524 ubook11_1541
private theorem ubook11_1543:Covers book11_15 34 13 66 22:=
  byTotal 50 ubook11_1519 ubook11_1542
private theorem ubook11_1544:Covers book11_15 34 3 66 22:=
  byIndex 12 ubook11_1516 ubook11_1543
private theorem ubook11_1545:Covers book11_15 1 3 66 22:=
  byTotal 33 ubook11_159 ubook11_1544
private theorem lbook11_151:LowCovers book11_15 1 2 33 22:=
  checkedLow 1169034679943152 rfl (by unfold Allows; decide)
private theorem lbook11_152:LowCovers book11_15 34 2 66 12:=
  checkedLow 840219540503478 rfl (by unfold Allows; decide)
private theorem lbook11_153:LowCovers book11_15 34 13 66 22:=
  checkedLow 2879838810394843 rfl (by unfold Allows; decide)
private theorem lbook11_154:LowCovers book11_15 34 2 66 22:=
  lowIndex 12 lbook11_152 lbook11_153
private theorem lbook11_155:LowCovers book11_15 1 2 66 22:=
  lowTotal 33 lbook11_151 lbook11_154
theorem book11_15_cert:Certified book11_15 ∧ LowCertified book11_15:=
  ⟨ubook11_1545,lbook11_155⟩

def book11_16:Plan:=pref 16 11 55 18 4 15666342827704559
private theorem ubook11_161:Covers book11_16 1 3 14 10:=
  checked 223 1871102897089725 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_162:Covers book11_16 15 3 28 6:=
  checked 254 1243386858885061 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_163:Covers book11_16 15 7 28 10:=
  checked 268 2873327211828673 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_164:Covers book11_16 15 3 28 10:=
  byIndex 6 ubook11_162 ubook11_163
private theorem ubook11_165:Covers book11_16 1 3 28 10:=
  byTotal 14 ubook11_161 ubook11_164
private theorem ubook11_166:Covers book11_16 1 11 28 18:=
  checked 271 8610254288770389 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_167:Covers book11_16 1 3 28 18:=
  byIndex 10 ubook11_165 ubook11_166
private theorem ubook11_168:Covers book11_16 29 3 42 6:=
  checked 265 1756436785465663 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_169:Covers book11_16 29 7 42 10:=
  checked 273 4147978592357839 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1610:Covers book11_16 29 3 42 10:=
  byIndex 6 ubook11_168 ubook11_169
private theorem ubook11_1611:Covers book11_16 43 3 55 6:=
  checked 271 2228242253194769 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1612:Covers book11_16 43 7 55 10:=
  checked 276 5318252905028293 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1613:Covers book11_16 43 3 55 10:=
  byIndex 6 ubook11_1611 ubook11_1612
private theorem ubook11_1614:Covers book11_16 29 3 55 10:=
  byTotal 42 ubook11_1610 ubook11_1613
private theorem ubook11_1615:Covers book11_16 29 11 42 14:=
  checked 277 7615038478083680 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1616:Covers book11_16 29 15 42 18:=
  checked 279 12123038501011300 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1617:Covers book11_16 29 11 42 18:=
  byIndex 14 ubook11_1615 ubook11_1616
private theorem ubook11_1618:Covers book11_16 43 11 49 14:=
  checked 279 8744046673190133 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1619:Covers book11_16 50 11 55 12:=
  checked 279 8784653245415141 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1620:Covers book11_16 50 13 55 14:=
  checked 280 9726403967340912 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1621:Covers book11_16 50 11 55 14:=
  byIndex 12 ubook11_1619 ubook11_1620
private theorem ubook11_1622:Covers book11_16 43 11 55 14:=
  byTotal 49 ubook11_1618 ubook11_1621
private theorem ubook11_1623:Covers book11_16 43 15 49 16:=
  checked 281 10597552207207939 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1624:Covers book11_16 43 17 49 18:=
  checked 281 13905688993527234 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1625:Covers book11_16 43 15 49 18:=
  byIndex 16 ubook11_1623 ubook11_1624
private theorem ubook11_1626:Covers book11_16 50 15 55 16:=
  checked 281 11837095113917712 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1627:Covers book11_16 50 17 52 18:=
  checked 282 14649987448290652 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1628:Covers book11_16 53 17 55 17:=
  checked 282 13561983731832259 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1629:Covers book11_16 53 18 55 18:=
  checked 282 15456627650002096 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1630:Covers book11_16 53 17 55 18:=
  byIndex 17 ubook11_1628 ubook11_1629
private theorem ubook11_1631:Covers book11_16 50 17 55 18:=
  byTotal 52 ubook11_1627 ubook11_1630
private theorem ubook11_1632:Covers book11_16 50 15 55 18:=
  byIndex 16 ubook11_1626 ubook11_1631
private theorem ubook11_1633:Covers book11_16 43 15 55 18:=
  byTotal 49 ubook11_1625 ubook11_1632
private theorem ubook11_1634:Covers book11_16 43 11 55 18:=
  byIndex 14 ubook11_1622 ubook11_1633
private theorem ubook11_1635:Covers book11_16 29 11 55 18:=
  byTotal 42 ubook11_1617 ubook11_1634
private theorem ubook11_1636:Covers book11_16 29 3 55 18:=
  byIndex 10 ubook11_1614 ubook11_1635
private theorem ubook11_1637:Covers book11_16 1 3 55 18:=
  byTotal 28 ubook11_167 ubook11_1636
private theorem lbook11_161:LowCovers book11_16 1 2 55 18:=
  checkedLow 1571643255244302 rfl (by unfold Allows; decide)
theorem book11_16_cert:Certified book11_16 ∧ LowCertified book11_16:=
  ⟨ubook11_1637,lbook11_161⟩


end
end Koala6979.Proof08
