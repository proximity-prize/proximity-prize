import ProximityPrize.SubmissionLower.Proof08Tables
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Koala6979.Proof08
noncomputable section
def book9_7:Plan:=pref 7 9 114 37 10 175509003682259485
private theorem ubook9_71:Covers book9_7 1 3 8 7:=
  checked 14 12226577738148392 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_72:Covers book9_7 9 3 15 7:=
  byIndex 5 (checked 14 5174004219903469 rfl (by decide) (by unfold Allows; decide)) (checked 102 2179273471040668 rfl (by decide) (by unfold Allows; decide))
private theorem ubook9_73:Covers book9_7 1 3 15 7:=
  byTotal 8 ubook9_71 ubook9_72
private theorem ubook9_74:Covers book9_7 1 8 15 11:=
  checked 111 4808743465059795 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_75:Covers book9_7 1 3 15 11:=
  byIndex 7 ubook9_73 ubook9_74
private theorem ubook9_76:Covers book9_7 16 3 29 11:=
  byIndex 7 (checked 55 8156293024750370 rfl (by decide) (by unfold Allows; decide)) (checked 157 6167087447641446 rfl (by decide) (by unfold Allows; decide))
private theorem ubook9_77:Covers book9_7 1 3 29 11:=
  byTotal 15 ubook9_75 ubook9_76
private theorem ubook9_78:Covers book9_7 1 12 29 20:=
  checked 168 22815591946567738 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_79:Covers book9_7 1 3 29 20:=
  byIndex 11 ubook9_77 ubook9_78
private theorem ubook9_710:Covers book9_7 30 3 57 11:=
  byTotal 43 (checked 126 11521430377136274 rfl (by decide) (by unfold Allows; decide)) (checked 164 11329650487015397 rfl (by decide) (by unfold Allows; decide))
private theorem ubook9_711:Covers book9_7 30 12 57 20:=
  checked 206 33894463177394647 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_712:Covers book9_7 30 3 57 20:=
  byIndex 11 ubook9_710 ubook9_711
private theorem ubook9_713:Covers book9_7 1 3 57 20:=
  byTotal 29 ubook9_79 ubook9_712
private theorem ubook9_714:Covers book9_7 1 21 29 37:=
  checked 218 77482989544722958 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_715:Covers book9_7 30 21 57 29:=
  checked 232 67360693094511292 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_716:Covers book9_7 30 30 57 37:=
  checked 245 103920531422031963 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_717:Covers book9_7 30 21 57 37:=
  byIndex 29 ubook9_715 ubook9_716
private theorem ubook9_718:Covers book9_7 1 21 57 37:=
  byTotal 29 ubook9_714 ubook9_717
private theorem ubook9_719:Covers book9_7 1 3 57 37:=
  byIndex 20 ubook9_713 ubook9_718
private theorem ubook9_720:Covers book9_7 58 3 86 11:=
  byTotal 72 (checked 187 12282242297018375 rfl (by decide) (by unfold Allows; decide)) (checked 204 13236971954893758 rfl (by decide) (by unfold Allows; decide))
private theorem ubook9_721:Covers book9_7 58 12 86 20:=
  checked 224 45522283400648692 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_722:Covers book9_7 58 3 86 20:=
  byIndex 11 ubook9_720 ubook9_721
private theorem ubook9_723:Covers book9_7 87 3 100 11:=
  byIndex 7 (checked 215 6178055973513303 rfl (by decide) (by unfold Allows; decide)) (checked 229 13422259164057972 rfl (by decide) (by unfold Allows; decide))
private theorem ubook9_724:Covers book9_7 101 3 114 7:=
  checked 223 6742888107777450 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_725:Covers book9_7 101 8 114 11:=
  checked 234 14890992301097543 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_726:Covers book9_7 101 3 114 11:=
  byIndex 7 ubook9_724 ubook9_725
private theorem ubook9_727:Covers book9_7 87 3 114 11:=
  byTotal 100 ubook9_723 ubook9_726
private theorem ubook9_728:Covers book9_7 87 12 114 20:=
  checked 236 56204331288844144 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_729:Covers book9_7 87 3 114 20:=
  byIndex 11 ubook9_727 ubook9_728
private theorem ubook9_730:Covers book9_7 58 3 114 20:=
  byTotal 86 ubook9_722 ubook9_729
private theorem ubook9_731:Covers book9_7 58 21 86 29:=
  checked 241 94165008998671497 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_732:Covers book9_7 58 30 86 37:=
  dualCheck 279 129285941114614235 Duo.p8 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_733:Covers book9_7 58 21 86 37:=
  byIndex 29 ubook9_731 ubook9_732
private theorem ubook9_734:Covers book9_7 87 21 100 25:=
  checked 248 80571136415234880 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_735:Covers book9_7 87 26 100 29:=
  checked 252 102969037452600168 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_736:Covers book9_7 87 21 100 29:=
  byIndex 25 ubook9_734 ubook9_735
private theorem ubook9_737:Covers book9_7 101 21 114 25:=
  checked 250 90424042353693170 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_738:Covers book9_7 101 26 114 29:=
  checked 254 115467476121663950 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_739:Covers book9_7 101 21 114 29:=
  byIndex 25 ubook9_737 ubook9_738
private theorem ubook9_740:Covers book9_7 87 21 114 29:=
  byTotal 100 ubook9_736 ubook9_739
private theorem ubook9_741:Covers book9_7 87 30 100 33:=
  checked 255 128421493786971706 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_742:Covers book9_7 87 34 100 37:=
  dualCheck 271 153679853594358240 Duo.p3 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_743:Covers book9_7 87 30 100 37:=
  byIndex 33 ubook9_741 ubook9_742
private theorem ubook9_744:Covers book9_7 101 30 114 33:=
  dualCheck 271 135135807525859689 Duo.p3 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_745:Covers book9_7 101 34 107 35:=
  checked 259 152869819211121259 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_746:Covers book9_7 101 36 107 37:=
  dualCheck 271 163626023093977187 Duo.p3 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_747:Covers book9_7 101 34 107 37:=
  byIndex 35 ubook9_745 ubook9_746
private theorem ubook9_748:Covers book9_7 108 34 114 35:=
  dualCheck 271 153754352348865751 Duo.p3 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_749:Covers book9_7 108 36 111 36:=
  checked 260 167490775855634992 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_750:Covers book9_7 108 37 111 37:=
  dualCheck 271 169309548522330871 Duo.p3 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_751:Covers book9_7 108 36 111 37:=
  byIndex 36 ubook9_749 ubook9_750
private theorem ubook9_752:Covers book9_7 112 36 114 36:=
  dualCheck 271 163515101660786618 Duo.p3 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_753:Covers book9_7 112 37 113 37:=
  dualCheck 271 172151311236507713 Duo.p3 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_754:Covers book9_7 114 37 114 37:=
  dualCheck 271 173572192593596134 Duo.p3 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_755:Covers book9_7 112 37 114 37:=
  byTotal 113 ubook9_753 ubook9_754
private theorem ubook9_756:Covers book9_7 112 36 114 37:=
  byIndex 36 ubook9_752 ubook9_755
private theorem ubook9_757:Covers book9_7 108 36 114 37:=
  byTotal 111 ubook9_751 ubook9_756
private theorem ubook9_758:Covers book9_7 108 34 114 37:=
  byIndex 35 ubook9_748 ubook9_757
private theorem ubook9_759:Covers book9_7 101 34 114 37:=
  byTotal 107 ubook9_747 ubook9_758
private theorem ubook9_760:Covers book9_7 101 30 114 37:=
  byIndex 33 ubook9_744 ubook9_759
private theorem ubook9_761:Covers book9_7 87 30 114 37:=
  byTotal 100 ubook9_743 ubook9_760
private theorem ubook9_762:Covers book9_7 87 21 114 37:=
  byIndex 29 ubook9_740 ubook9_761
private theorem ubook9_763:Covers book9_7 58 21 114 37:=
  byTotal 86 ubook9_733 ubook9_762
private theorem ubook9_764:Covers book9_7 58 3 114 37:=
  byIndex 20 ubook9_730 ubook9_763
private theorem ubook9_765:Covers book9_7 1 3 114 37:=
  byTotal 57 ubook9_719 ubook9_764
private theorem lbook9_71:LowCovers book9_7 1 2 57 37:=
  checkedLow 6013734289509988 rfl (by unfold Allows; decide)
private theorem lbook9_72:LowCovers book9_7 58 2 114 19:=
  checkedLow 3983487801613618 rfl (by unfold Allows; decide)
private theorem lbook9_73:LowCovers book9_7 58 20 114 37:=
  checkedLow 14793004215705397 rfl (by unfold Allows; decide)
private theorem lbook9_74:LowCovers book9_7 58 2 114 37:=
  lowIndex 19 lbook9_72 lbook9_73
private theorem lbook9_75:LowCovers book9_7 1 2 114 37:=
  lowTotal 57 lbook9_71 lbook9_74
theorem book9_7_cert:Certified book9_7 ∧ LowCertified book9_7:=
  ⟨ubook9_765,lbook9_75⟩

def book9_8:Plan:=pref 8 9 106 37 11 164879376981003390
private theorem ubook9_81:Covers book9_8 1 3 7 7:=
  checked 14 11819200087224610 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_82:Covers book9_8 8 3 14 7:=
  byIndex 5 (checked 14 4820812823586589 rfl (by decide) (by unfold Allows; decide)) (checked 104 1992717930519736 rfl (by decide) (by unfold Allows; decide))
private theorem ubook9_83:Covers book9_8 1 3 14 7:=
  byTotal 7 ubook9_81 ubook9_82
private theorem ubook9_84:Covers book9_8 1 8 14 11:=
  checked 117 4252042417648437 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_85:Covers book9_8 1 3 14 11:=
  byIndex 7 ubook9_83 ubook9_84
private theorem ubook9_86:Covers book9_8 15 3 27 11:=
  byIndex 7 (checked 56 7448747280816582 rfl (by decide) (by unfold Allows; decide)) (checked 160 5630941119482268 rfl (by decide) (by unfold Allows; decide))
private theorem ubook9_87:Covers book9_8 1 3 27 11:=
  byTotal 14 ubook9_85 ubook9_86
private theorem ubook9_88:Covers book9_8 1 12 27 20:=
  checked 172 20798909263417141 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_89:Covers book9_8 1 3 27 20:=
  byIndex 11 ubook9_87 ubook9_88
private theorem ubook9_810:Covers book9_8 28 3 53 11:=
  byTotal 40 (checked 125 10823505295342804 rfl (by decide) (by unfold Allows; decide)) (checked 162 10689199625189095 rfl (by decide) (by unfold Allows; decide))
private theorem ubook9_811:Covers book9_8 28 12 53 20:=
  checked 207 31424419747729292 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_812:Covers book9_8 28 3 53 20:=
  byIndex 11 ubook9_810 ubook9_811
private theorem ubook9_813:Covers book9_8 1 3 53 20:=
  byTotal 27 ubook9_89 ubook9_812
private theorem ubook9_814:Covers book9_8 1 21 27 37:=
  checked 220 75437303531232689 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_815:Covers book9_8 28 21 53 29:=
  checked 233 62589405563588480 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_816:Covers book9_8 28 30 53 37:=
  checked 246 96897351359401667 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_817:Covers book9_8 28 21 53 37:=
  byIndex 29 ubook9_815 ubook9_816
private theorem ubook9_818:Covers book9_8 1 21 53 37:=
  byTotal 27 ubook9_814 ubook9_817
private theorem ubook9_819:Covers book9_8 1 3 53 37:=
  byIndex 20 ubook9_813 ubook9_818
private theorem ubook9_820:Covers book9_8 54 3 80 11:=
  byTotal 67 (checked 185 11577697640396748 rfl (by decide) (by unfold Allows; decide)) (checked 202 12460946625001038 rfl (by decide) (by unfold Allows; decide))
private theorem ubook9_821:Covers book9_8 54 12 80 20:=
  checked 225 42201321479775219 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_822:Covers book9_8 54 3 80 20:=
  byIndex 11 ubook9_820 ubook9_821
private theorem ubook9_823:Covers book9_8 81 3 93 11:=
  byIndex 7 (checked 213 5809079000617174 rfl (by decide) (by unfold Allows; decide)) (checked 228 12552766275918949 rfl (by decide) (by unfold Allows; decide))
private theorem ubook9_824:Covers book9_8 94 3 106 7:=
  checked 222 6303329804136046 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_825:Covers book9_8 94 8 106 11:=
  checked 234 13851557261121544 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_826:Covers book9_8 94 3 106 11:=
  byIndex 7 ubook9_824 ubook9_825
private theorem ubook9_827:Covers book9_8 81 3 106 11:=
  byTotal 93 ubook9_823 ubook9_826
private theorem ubook9_828:Covers book9_8 81 12 106 20:=
  checked 236 52330161233732419 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_829:Covers book9_8 81 3 106 20:=
  byIndex 11 ubook9_827 ubook9_828
private theorem ubook9_830:Covers book9_8 54 3 106 20:=
  byTotal 80 ubook9_822 ubook9_829
private theorem ubook9_831:Covers book9_8 54 21 80 29:=
  checked 242 87423026882205748 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_832:Covers book9_8 54 30 80 37:=
  dualCheck 279 120878298804600123 Duo.p8 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_833:Covers book9_8 54 21 80 37:=
  byIndex 29 ubook9_831 ubook9_832
private theorem ubook9_834:Covers book9_8 81 21 93 25:=
  checked 248 75091697298351493 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_835:Covers book9_8 81 26 93 29:=
  checked 252 95998867771904164 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_836:Covers book9_8 81 21 93 29:=
  byIndex 25 ubook9_834 ubook9_835
private theorem ubook9_837:Covers book9_8 94 21 106 25:=
  checked 250 84238157606433015 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_838:Covers book9_8 94 26 106 29:=
  checked 254 107600885371141164 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_839:Covers book9_8 94 21 106 29:=
  byIndex 25 ubook9_837 ubook9_838
private theorem ubook9_840:Covers book9_8 81 21 106 29:=
  byTotal 93 ubook9_836 ubook9_839
private theorem ubook9_841:Covers book9_8 81 30 93 33:=
  dualCheck 271 127160182755367081 Duo.p3 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_842:Covers book9_8 81 34 93 37:=
  dualCheck 271 143559102985248488 Duo.p3 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_843:Covers book9_8 81 30 93 37:=
  byIndex 33 ubook9_841 ubook9_842
private theorem ubook9_844:Covers book9_8 94 30 100 31:=
  checked 257 121557819520011112 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_845:Covers book9_8 94 32 100 33:=
  dualCheck 271 136009448036418867 Duo.p3 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_846:Covers book9_8 94 30 100 33:=
  byIndex 31 ubook9_844 ubook9_845
private theorem ubook9_847:Covers book9_8 101 30 106 31:=
  checked 258 127805746694381526 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_848:Covers book9_8 101 32 103 33:=
  dualCheck 271 139801990299726776 Duo.p3 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_849:Covers book9_8 104 32 106 32:=
  checked 259 130065128852979402 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_850:Covers book9_8 104 33 106 33:=
  dualCheck 271 143594532563034685 Duo.p3 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_851:Covers book9_8 104 32 106 33:=
  byIndex 32 ubook9_849 ubook9_850
private theorem ubook9_852:Covers book9_8 101 32 106 33:=
  byTotal 103 ubook9_848 ubook9_851
private theorem ubook9_853:Covers book9_8 101 30 106 33:=
  byIndex 31 ubook9_847 ubook9_852
private theorem ubook9_854:Covers book9_8 94 30 106 33:=
  byTotal 100 ubook9_846 ubook9_853
private theorem ubook9_855:Covers book9_8 94 34 100 35:=
  checked 259 149467469021636881 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_856:Covers book9_8 94 36 100 37:=
  dualCheck 271 153505272484867435 Duo.p3 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_857:Covers book9_8 94 34 100 37:=
  byIndex 35 ubook9_855 ubook9_856
private theorem ubook9_858:Covers book9_8 101 34 103 35:=
  dualCheck 271 145636203981000178 Duo.p3 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_859:Covers book9_8 104 34 106 34:=
  dualCheck 271 146588248592550696 Duo.p3 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_860:Covers book9_8 104 35 106 35:=
  dualCheck 271 149581964622066707 Duo.p3 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_861:Covers book9_8 104 34 106 35:=
  byIndex 34 ubook9_859 ubook9_860
private theorem ubook9_862:Covers book9_8 101 34 106 35:=
  byTotal 103 ubook9_858 ubook9_861
private theorem ubook9_863:Covers book9_8 101 36 103 37:=
  dualCheck 271 157767916556132698 Duo.p3 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_864:Covers book9_8 104 36 106 36:=
  checked 261 159510115415072368 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_865:Covers book9_8 104 37 106 37:=
  dualCheck 271 162030560627397961 Duo.p3 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_866:Covers book9_8 104 36 106 37:=
  byIndex 36 ubook9_864 ubook9_865
private theorem ubook9_867:Covers book9_8 101 36 106 37:=
  byTotal 103 ubook9_863 ubook9_866
private theorem ubook9_868:Covers book9_8 101 34 106 37:=
  byIndex 35 ubook9_862 ubook9_867
private theorem ubook9_869:Covers book9_8 94 34 106 37:=
  byTotal 100 ubook9_857 ubook9_868
private theorem ubook9_870:Covers book9_8 94 30 106 37:=
  byIndex 33 ubook9_854 ubook9_869
private theorem ubook9_871:Covers book9_8 81 30 106 37:=
  byTotal 93 ubook9_843 ubook9_870
private theorem ubook9_872:Covers book9_8 81 21 106 37:=
  byIndex 29 ubook9_840 ubook9_871
private theorem ubook9_873:Covers book9_8 54 21 106 37:=
  byTotal 80 ubook9_833 ubook9_872
private theorem ubook9_874:Covers book9_8 54 3 106 37:=
  byIndex 20 ubook9_830 ubook9_873
private theorem ubook9_875:Covers book9_8 1 3 106 37:=
  byTotal 53 ubook9_819 ubook9_874
private theorem lbook9_81:LowCovers book9_8 1 2 106 19:=
  checkedLow 3680133371548058 rfl (by unfold Allows; decide)
private theorem lbook9_82:LowCovers book9_8 1 20 106 37:=
  checkedLow 13560825980449901 rfl (by unfold Allows; decide)
private theorem lbook9_83:LowCovers book9_8 1 2 106 37:=
  lowIndex 19 lbook9_81 lbook9_82
theorem book9_8_cert:Certified book9_8 ∧ LowCertified book9_8:=
  ⟨ubook9_875,lbook9_83⟩

def book9_9:Plan:=pref 9 9 101 38 11 165264124422672795
private theorem ubook9_91:Covers book9_9 1 3 13 5:=
  checked 14 4467621427269709 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_92:Covers book9_9 1 6 13 7:=
  checked 72 2754753556352044 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_93:Covers book9_9 1 3 13 7:=
  byIndex 5 ubook9_91 ubook9_92
private theorem ubook9_94:Covers book9_9 1 8 13 11:=
  checked 124 3719675368953684 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_95:Covers book9_9 1 3 13 11:=
  byIndex 7 ubook9_93 ubook9_94
private theorem ubook9_96:Covers book9_9 14 3 26 11:=
  byIndex 7 (checked 57 7036452548347665 rfl (by decide) (by unfold Allows; decide)) (checked 163 5312384297735128 rfl (by decide) (by unfold Allows; decide))
private theorem ubook9_97:Covers book9_9 1 3 26 11:=
  byTotal 13 ubook9_95 ubook9_96
private theorem ubook9_98:Covers book9_9 27 3 51 11:=
  byIndex 7 (checked 128 5685149689479548 rfl (by decide) (by unfold Allows; decide)) (checked 186 8799872390264101 rfl (by decide) (by unfold Allows; decide))
private theorem ubook9_99:Covers book9_9 1 3 51 11:=
  byTotal 26 ubook9_97 ubook9_98
private theorem ubook9_910:Covers book9_9 1 12 51 20:=
  checked 177 36123422038248482 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_911:Covers book9_9 1 3 51 20:=
  byIndex 11 ubook9_99 ubook9_910
private theorem ubook9_912:Covers book9_9 52 3 76 11:=
  checked 186 13017640680716711 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_913:Covers book9_9 77 3 101 7:=
  checked 213 6303684325551903 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_914:Covers book9_9 77 8 101 11:=
  checked 229 13539536820540538 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_915:Covers book9_9 77 3 101 11:=
  byIndex 7 ubook9_913 ubook9_914
private theorem ubook9_916:Covers book9_9 52 3 101 11:=
  byTotal 76 ubook9_912 ubook9_915
private theorem ubook9_917:Covers book9_9 52 12 101 20:=
  byTotal 76 (checked 226 39919245794773941 rfl (by decide) (by unfold Allows; decide)) (checked 237 49640835720660921 rfl (by decide) (by unfold Allows; decide))
private theorem ubook9_918:Covers book9_9 52 3 101 20:=
  byIndex 11 ubook9_916 ubook9_917
private theorem ubook9_919:Covers book9_9 1 3 101 20:=
  byTotal 51 ubook9_911 ubook9_918
private theorem ubook9_920:Covers book9_9 1 21 51 29:=
  checked 223 63375584849613530 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_921:Covers book9_9 1 30 51 38:=
  checked 241 101457584149522182 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_922:Covers book9_9 1 21 51 38:=
  byIndex 29 ubook9_920 ubook9_921
private theorem ubook9_923:Covers book9_9 52 21 76 29:=
  checked 243 82771365560281944 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_924:Covers book9_9 77 21 101 25:=
  checked 249 80706657024075579 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_925:Covers book9_9 77 26 101 29:=
  checked 253 103095308833147678 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_926:Covers book9_9 77 21 101 29:=
  byIndex 25 ubook9_924 ubook9_925
private theorem ubook9_927:Covers book9_9 52 21 101 29:=
  byTotal 76 ubook9_923 ubook9_926
private theorem ubook9_928:Covers book9_9 52 30 76 34:=
  checked 252 117137154622432714 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_929:Covers book9_9 52 35 76 38:=
  checked 256 134971340062400354 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_930:Covers book9_9 52 30 76 38:=
  byIndex 34 ubook9_928 ubook9_929
private theorem ubook9_931:Covers book9_9 77 30 89 34:=
  dualCheck 276 121680842730762608 Duo.p5 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_932:Covers book9_9 90 30 101 32:=
  checked 257 125194343324091835 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_933:Covers book9_9 90 33 101 34:=
  dualCheck 271 139822400969091304 Duo.p3 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_934:Covers book9_9 90 30 101 34:=
  byIndex 32 ubook9_932 ubook9_933
private theorem ubook9_935:Covers book9_9 77 30 101 34:=
  byTotal 89 ubook9_931 ubook9_934
private theorem ubook9_936:Covers book9_9 77 35 89 38:=
  dualCheck 276 142701676284531612 Duo.p5 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_937:Covers book9_9 90 35 95 36:=
  checked 260 144386865306975903 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_938:Covers book9_9 90 37 95 38:=
  dualCheck 271 154839556379616528 Duo.p3 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_939:Covers book9_9 90 35 95 38:=
  byIndex 36 ubook9_937 ubook9_938
private theorem ubook9_940:Covers book9_9 96 35 101 36:=
  checked 261 152157030745267387 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_941:Covers book9_9 96 37 98 38:=
  dualCheck 271 159349439161286080 Duo.p3 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_942:Covers book9_9 99 37 101 37:=
  checked 262 160859149534464991 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_943:Covers book9_9 99 38 101 38:=
  dualCheck 271 163859321942955633 Duo.p3 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_944:Covers book9_9 99 37 101 38:=
  byIndex 37 ubook9_942 ubook9_943
private theorem ubook9_945:Covers book9_9 96 37 101 38:=
  byTotal 98 ubook9_941 ubook9_944
private theorem ubook9_946:Covers book9_9 96 35 101 38:=
  byIndex 36 ubook9_940 ubook9_945
private theorem ubook9_947:Covers book9_9 90 35 101 38:=
  byTotal 95 ubook9_939 ubook9_946
private theorem ubook9_948:Covers book9_9 77 35 101 38:=
  byTotal 89 ubook9_936 ubook9_947
private theorem ubook9_949:Covers book9_9 77 30 101 38:=
  byIndex 34 ubook9_935 ubook9_948
private theorem ubook9_950:Covers book9_9 52 30 101 38:=
  byTotal 76 ubook9_930 ubook9_949
private theorem ubook9_951:Covers book9_9 52 21 101 38:=
  byIndex 29 ubook9_927 ubook9_950
private theorem ubook9_952:Covers book9_9 1 21 101 38:=
  byTotal 51 ubook9_922 ubook9_951
private theorem ubook9_953:Covers book9_9 1 3 101 38:=
  byIndex 20 ubook9_919 ubook9_952
private theorem lbook9_91:LowCovers book9_9 1 2 101 20:=
  checkedLow 3874361912287369 rfl (by unfold Allows; decide)
private theorem lbook9_92:LowCovers book9_9 1 21 101 38:=
  checkedLow 13435248639966748 rfl (by unfold Allows; decide)
private theorem lbook9_93:LowCovers book9_9 1 2 101 38:=
  lowIndex 20 lbook9_91 lbook9_92
theorem book9_9_cert:Certified book9_9 ∧ LowCertified book9_9:=
  ⟨ubook9_953,lbook9_93⟩

def book9_11:Plan:=pref 11 9 95 37 11 145814446371467883
private theorem ubook9_111:Covers book9_11 1 3 12 5:=
  checked 14 4114430030952829 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_112:Covers book9_11 1 6 12 7:=
  checked 90 1997889158859066 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_113:Covers book9_11 1 3 12 7:=
  byIndex 5 ubook9_111 ubook9_112
private theorem ubook9_114:Covers book9_11 13 3 24 7:=
  checked 69 5278163268353033 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_115:Covers book9_11 1 3 24 7:=
  byTotal 12 ubook9_113 ubook9_114
private theorem ubook9_116:Covers book9_11 1 8 24 11:=
  checked 137 5946943917244730 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_117:Covers book9_11 1 3 24 11:=
  byIndex 7 ubook9_115 ubook9_116
private theorem ubook9_118:Covers book9_11 25 3 48 11:=
  byIndex 7 (checked 133 5126877274182590 rfl (by decide) (by unfold Allows; decide)) (checked 192 7983821363488552 rfl (by decide) (by unfold Allows; decide))
private theorem ubook9_119:Covers book9_11 1 3 48 11:=
  byTotal 24 ubook9_117 ubook9_118
private theorem ubook9_1110:Covers book9_11 1 12 48 20:=
  checked 186 32159928333647553 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1111:Covers book9_11 1 3 48 20:=
  byIndex 11 ubook9_119 ubook9_1110
private theorem ubook9_1112:Covers book9_11 49 3 72 11:=
  byIndex 7 (checked 190 5135303287142169 rfl (by decide) (by unfold Allows; decide)) (checked 217 10316998506115315 rfl (by decide) (by unfold Allows; decide))
private theorem ubook9_1113:Covers book9_11 73 3 95 7:=
  checked 216 5830778171450157 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1114:Covers book9_11 73 8 95 11:=
  checked 231 12600618037163468 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1115:Covers book9_11 73 3 95 11:=
  byIndex 7 ubook9_1113 ubook9_1114
private theorem ubook9_1116:Covers book9_11 49 3 95 11:=
  byTotal 72 ubook9_1112 ubook9_1115
private theorem ubook9_1117:Covers book9_11 49 12 95 20:=
  byTotal 72 (checked 229 37222132003177438 rfl (by decide) (by unfold Allows; decide)) (checked 239 46220731755874561 rfl (by decide) (by unfold Allows; decide))
private theorem ubook9_1118:Covers book9_11 49 3 95 20:=
  byIndex 11 ubook9_1116 ubook9_1117
private theorem ubook9_1119:Covers book9_11 1 3 95 20:=
  byTotal 48 ubook9_1111 ubook9_1118
private theorem ubook9_1120:Covers book9_11 1 21 48 29:=
  checked 228 58154277543871756 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1121:Covers book9_11 1 30 48 37:=
  checked 245 88228118501534813 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1122:Covers book9_11 1 21 48 37:=
  byIndex 29 ubook9_1120 ubook9_1121
private theorem ubook9_1123:Covers book9_11 49 21 72 29:=
  checked 246 77241182100654536 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1124:Covers book9_11 73 21 95 25:=
  checked 251 75176803958919775 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1125:Covers book9_11 73 26 95 29:=
  checked 255 96043086375130018 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1126:Covers book9_11 73 21 95 29:=
  byIndex 25 ubook9_1124 ubook9_1125
private theorem ubook9_1127:Covers book9_11 49 21 95 29:=
  byTotal 72 ubook9_1123 ubook9_1126
private theorem ubook9_1128:Covers book9_11 49 30 72 37:=
  dualCheck 279 108809191252397986 Duo.p8 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1129:Covers book9_11 73 30 84 33:=
  dualCheck 276 112386949659522966 Duo.p5 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1130:Covers book9_11 73 34 84 37:=
  dualCheck 276 126886191260714225 Duo.p5 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1131:Covers book9_11 73 30 84 37:=
  byIndex 33 ubook9_1129 ubook9_1130
private theorem ubook9_1132:Covers book9_11 85 30 90 31:=
  checked 259 108452093370036500 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1133:Covers book9_11 85 32 90 33:=
  dualCheck 271 122443740482074222 Duo.p3 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1134:Covers book9_11 85 30 90 33:=
  byIndex 31 ubook9_1132 ubook9_1133
private theorem ubook9_1135:Covers book9_11 91 30 95 31:=
  checked 260 113574529394037004 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1136:Covers book9_11 91 32 93 32:=
  checked 261 113299793399470438 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1137:Covers book9_11 91 33 93 33:=
  dualCheck 271 126236282745382131 Duo.p3 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1138:Covers book9_11 91 32 93 33:=
  byIndex 32 ubook9_1136 ubook9_1137
private theorem ubook9_1139:Covers book9_11 94 32 95 32:=
  checked 261 115584422899223167 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1140:Covers book9_11 94 33 95 33:=
  dualCheck 271 128764644254254070 Duo.p3 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1141:Covers book9_11 94 32 95 33:=
  byIndex 32 ubook9_1139 ubook9_1140
private theorem ubook9_1142:Covers book9_11 91 32 95 33:=
  byTotal 93 ubook9_1138 ubook9_1141
private theorem ubook9_1143:Covers book9_11 91 30 95 33:=
  byIndex 31 ubook9_1135 ubook9_1142
private theorem ubook9_1144:Covers book9_11 85 30 95 33:=
  byTotal 90 ubook9_1134 ubook9_1143
private theorem ubook9_1145:Covers book9_11 85 34 90 35:=
  checked 261 133374752405498283 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1146:Covers book9_11 85 36 90 37:=
  dualCheck 271 138197817739632782 Duo.p3 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1147:Covers book9_11 85 34 90 37:=
  byIndex 35 ubook9_1145 ubook9_1146
private theorem ubook9_1148:Covers book9_11 91 34 93 35:=
  dualCheck 271 131503997301879202 Duo.p3 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1149:Covers book9_11 94 34 95 34:=
  dualCheck 271 131449574325088812 Duo.p3 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1150:Covers book9_11 94 35 95 35:=
  dualCheck 271 134134504395923554 Duo.p3 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1151:Covers book9_11 94 34 95 35:=
  byIndex 34 ubook9_1149 ubook9_1150
private theorem ubook9_1152:Covers book9_11 91 34 95 35:=
  byTotal 93 ubook9_1148 ubook9_1151
private theorem ubook9_1153:Covers book9_11 91 36 93 36:=
  checked 263 138996290409981627 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1154:Covers book9_11 91 37 93 37:=
  dualCheck 271 142460461810898045 Duo.p3 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1155:Covers book9_11 91 36 93 37:=
  byIndex 36 ubook9_1153 ubook9_1154
private theorem ubook9_1156:Covers book9_11 94 36 95 36:=
  checked 263 141777526521120403 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1157:Covers book9_11 94 37 95 37:=
  dualCheck 271 145302224525074887 Duo.p3 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1158:Covers book9_11 94 36 95 37:=
  byIndex 36 ubook9_1156 ubook9_1157
private theorem ubook9_1159:Covers book9_11 91 36 95 37:=
  byTotal 93 ubook9_1155 ubook9_1158
private theorem ubook9_1160:Covers book9_11 91 34 95 37:=
  byIndex 35 ubook9_1152 ubook9_1159
private theorem ubook9_1161:Covers book9_11 85 34 95 37:=
  byTotal 90 ubook9_1147 ubook9_1160
private theorem ubook9_1162:Covers book9_11 85 30 95 37:=
  byIndex 33 ubook9_1144 ubook9_1161
private theorem ubook9_1163:Covers book9_11 73 30 95 37:=
  byTotal 84 ubook9_1131 ubook9_1162
private theorem ubook9_1164:Covers book9_11 49 30 95 37:=
  byTotal 72 ubook9_1128 ubook9_1163
private theorem ubook9_1165:Covers book9_11 49 21 95 37:=
  byIndex 29 ubook9_1127 ubook9_1164
private theorem ubook9_1166:Covers book9_11 1 21 95 37:=
  byTotal 48 ubook9_1122 ubook9_1165
private theorem ubook9_1167:Covers book9_11 1 3 95 37:=
  byIndex 20 ubook9_1119 ubook9_1166
private theorem lbook9_111:LowCovers book9_11 1 2 95 19:=
  checkedLow 3263021030207913 rfl (by unfold Allows; decide)
private theorem lbook9_112:LowCovers book9_11 1 20 95 37:=
  checkedLow 11866580906973594 rfl (by unfold Allows; decide)
private theorem lbook9_113:LowCovers book9_11 1 2 95 37:=
  lowIndex 19 lbook9_111 lbook9_112
theorem book9_11_cert:Certified book9_11 ∧ LowCertified book9_11:=
  ⟨ubook9_1167,lbook9_113⟩

def book9_14:Plan:=pref 14 9 79 36 10 113575042382184319
private theorem ubook9_141:Covers book9_14 1 3 10 5:=
  checked 14 3408047238319069 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_142:Covers book9_14 1 6 10 7:=
  checked 116 1264192824140919 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_143:Covers book9_14 1 3 10 7:=
  byIndex 5 ubook9_141 ubook9_142
private theorem ubook9_144:Covers book9_14 11 3 20 7:=
  checked 83 3600529296244255 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_145:Covers book9_14 1 3 20 7:=
  byTotal 10 ubook9_143 ubook9_144
private theorem ubook9_146:Covers book9_14 1 8 20 11:=
  checked 157 4273902470585056 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_147:Covers book9_14 1 3 20 11:=
  byIndex 7 ubook9_145 ubook9_146
private theorem ubook9_148:Covers book9_14 21 3 40 11:=
  byIndex 7 (checked 139 4067651515306770 rfl (by decide) (by unfold Allows; decide)) (checked 199 6391776844806332 rfl (by decide) (by unfold Allows; decide))
private theorem ubook9_149:Covers book9_14 1 3 40 11:=
  byTotal 20 ubook9_147 ubook9_148
private theorem ubook9_1410:Covers book9_14 1 12 40 19:=
  checked 199 24073692644532878 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1411:Covers book9_14 1 3 40 19:=
  byIndex 11 ubook9_149 ubook9_1410
private theorem ubook9_1412:Covers book9_14 41 3 60 11:=
  byIndex 7 (checked 191 4252224602401682 rfl (by decide) (by unfold Allows; decide)) (checked 220 8465248502974482 rfl (by decide) (by unfold Allows; decide))
private theorem ubook9_1413:Covers book9_14 61 3 79 7:=
  checked 216 4847152862514848 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1414:Covers book9_14 61 8 79 11:=
  checked 233 10376104342088631 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1415:Covers book9_14 61 3 79 11:=
  byIndex 7 ubook9_1413 ubook9_1414
private theorem ubook9_1416:Covers book9_14 41 3 79 11:=
  byTotal 60 ubook9_1412 ubook9_1415
private theorem ubook9_1417:Covers book9_14 41 12 79 19:=
  byTotal 60 (checked 233 29425319723897809 rfl (by decide) (by unfold Allows; decide)) (checked 242 36640695283234240 rfl (by decide) (by unfold Allows; decide))
private theorem ubook9_1418:Covers book9_14 41 3 79 19:=
  byIndex 11 ubook9_1416 ubook9_1417
private theorem ubook9_1419:Covers book9_14 1 3 79 19:=
  byTotal 40 ubook9_1411 ubook9_1418
private theorem ubook9_1420:Covers book9_14 1 20 40 28:=
  checked 233 46488533188339157 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1421:Covers book9_14 1 29 40 36:=
  checked 249 68391724632011178 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1422:Covers book9_14 1 20 40 36:=
  byIndex 28 ubook9_1420 ubook9_1421
private theorem ubook9_1423:Covers book9_14 41 20 60 28:=
  checked 248 62548294452348934 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1424:Covers book9_14 61 20 79 24:=
  checked 252 60720119476318275 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1425:Covers book9_14 61 25 79 28:=
  checked 257 77543906225224255 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1426:Covers book9_14 61 20 79 28:=
  byIndex 24 ubook9_1424 ubook9_1425
private theorem ubook9_1427:Covers book9_14 41 20 79 28:=
  byTotal 60 ubook9_1423 ubook9_1426
private theorem ubook9_1428:Covers book9_14 41 29 60 36:=
  dualCheck 281 85015369748928647 Duo.p7 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1429:Covers book9_14 61 29 70 32:=
  checked 259 87079233607182974 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1430:Covers book9_14 71 29 79 30:=
  dualCheck 276 86366694573417219 Duo.p5 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1431:Covers book9_14 71 31 79 32:=
  checked 262 96129539222241229 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1432:Covers book9_14 71 29 79 32:=
  byIndex 30 ubook9_1430 ubook9_1431
private theorem ubook9_1433:Covers book9_14 61 29 79 32:=
  byTotal 70 ubook9_1429 ubook9_1432
private theorem ubook9_1434:Covers book9_14 61 33 70 36:=
  dualCheck 281 97840746287024410 Duo.p7 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1435:Covers book9_14 71 33 79 34:=
  dualCheck 276 98584928134853735 Duo.p5 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1436:Covers book9_14 71 35 75 36:=
  dualCheck 276 106525166057780509 Duo.p5 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1437:Covers book9_14 76 35 79 35:=
  dualCheck 276 105075368066824483 Duo.p5 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1438:Covers book9_14 76 36 79 36:=
  dualCheck 276 111769687468531843 Duo.p5 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1439:Covers book9_14 76 35 79 36:=
  byIndex 35 ubook9_1437 ubook9_1438
private theorem ubook9_1440:Covers book9_14 71 35 79 36:=
  byTotal 75 ubook9_1436 ubook9_1439
private theorem ubook9_1441:Covers book9_14 71 33 79 36:=
  byIndex 34 ubook9_1435 ubook9_1440
private theorem ubook9_1442:Covers book9_14 61 33 79 36:=
  byTotal 70 ubook9_1434 ubook9_1441
private theorem ubook9_1443:Covers book9_14 61 29 79 36:=
  byIndex 32 ubook9_1433 ubook9_1442
private theorem ubook9_1444:Covers book9_14 41 29 79 36:=
  byTotal 60 ubook9_1428 ubook9_1443
private theorem ubook9_1445:Covers book9_14 41 20 79 36:=
  byIndex 28 ubook9_1427 ubook9_1444
private theorem ubook9_1446:Covers book9_14 1 20 79 36:=
  byTotal 40 ubook9_1422 ubook9_1445
private theorem ubook9_1447:Covers book9_14 1 3 79 36:=
  byIndex 19 ubook9_1419 ubook9_1446
private theorem lbook9_141:LowCovers book9_14 1 2 79 19:=
  checkedLow 2656312170076793 rfl (by unfold Allows; decide)
private theorem lbook9_142:LowCovers book9_14 1 20 79 36:=
  checkedLow 8956108888355619 rfl (by unfold Allows; decide)
private theorem lbook9_143:LowCovers book9_14 1 2 79 36:=
  lowIndex 19 lbook9_141 lbook9_142
theorem book9_14_cert:Certified book9_14 ∧ LowCertified book9_14:=
  ⟨ubook9_1447,lbook9_143⟩

def book9_19:Plan:=pref 19 9 63 34 10 78289135262990435
private theorem ubook9_191:Covers book9_19 1 3 16 10:=
  byIndex 6 (checked 42 5481012856002868 rfl (by decide) (by unfold Allows; decide)) (checked 177 2793893998870969 rfl (by decide) (by unfold Allows; decide))
private theorem ubook9_192:Covers book9_19 17 3 32 10:=
  checked 163 6003758355515244 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_193:Covers book9_19 1 3 32 10:=
  byTotal 16 ubook9_191 ubook9_192
private theorem ubook9_194:Covers book9_19 1 11 32 18:=
  checked 215 17003696389546893 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_195:Covers book9_19 1 3 32 18:=
  byIndex 10 ubook9_193 ubook9_194
private theorem ubook9_196:Covers book9_19 33 3 48 10:=
  byIndex 6 (checked 204 2836132857939107 rfl (by decide) (by unfold Allows; decide)) (checked 228 6066773056607455 rfl (by decide) (by unfold Allows; decide))
private theorem ubook9_197:Covers book9_19 49 3 63 6:=
  checked 224 3332041700680177 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_198:Covers book9_19 49 7 63 10:=
  checked 239 7502060257088352 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_199:Covers book9_19 49 3 63 10:=
  byIndex 6 ubook9_197 ubook9_198
private theorem ubook9_1910:Covers book9_19 33 3 63 10:=
  byTotal 48 ubook9_196 ubook9_199
private theorem ubook9_1911:Covers book9_19 33 11 48 18:=
  checked 241 21801035133654034 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1912:Covers book9_19 49 11 63 14:=
  checked 248 13305783487166713 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1913:Covers book9_19 49 15 63 18:=
  checked 254 26578726810068553 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1914:Covers book9_19 49 11 63 18:=
  byIndex 14 ubook9_1912 ubook9_1913
private theorem ubook9_1915:Covers book9_19 33 11 63 18:=
  byTotal 48 ubook9_1911 ubook9_1914
private theorem ubook9_1916:Covers book9_19 33 3 63 18:=
  byIndex 10 ubook9_1910 ubook9_1915
private theorem ubook9_1917:Covers book9_19 1 3 63 18:=
  byTotal 32 ubook9_195 ubook9_1916
private theorem ubook9_1918:Covers book9_19 1 19 32 26:=
  checked 244 28365712240122268 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1919:Covers book9_19 1 27 32 34:=
  checked 256 48668030424324033 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1920:Covers book9_19 1 19 32 34:=
  byIndex 26 ubook9_1918 ubook9_1919
private theorem ubook9_1921:Covers book9_19 33 19 48 26:=
  checked 255 39073066691880021 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1922:Covers book9_19 49 19 63 22:=
  checked 258 36934943719763805 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1923:Covers book9_19 49 23 63 26:=
  checked 261 49079221065090767 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1924:Covers book9_19 49 19 63 26:=
  byIndex 22 ubook9_1922 ubook9_1923
private theorem ubook9_1925:Covers book9_19 33 19 63 26:=
  byTotal 48 ubook9_1921 ubook9_1924
private theorem ubook9_1926:Covers book9_19 33 27 48 30:=
  checked 262 57017159644060594 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1927:Covers book9_19 33 31 48 34:=
  checked 264 64566970095405245 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1928:Covers book9_19 33 27 48 34:=
  byIndex 30 ubook9_1926 ubook9_1927
private theorem ubook9_1929:Covers book9_19 49 27 56 28:=
  checked 264 53633005408462825 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1930:Covers book9_19 49 29 56 30:=
  checked 265 64829576733193513 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1931:Covers book9_19 49 27 56 30:=
  byIndex 28 ubook9_1929 ubook9_1930
private theorem ubook9_1932:Covers book9_19 57 27 63 28:=
  checked 265 59626931722967590 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1933:Covers book9_19 57 29 60 30:=
  dualCheck 281 64371238385503674 Duo.p7 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1934:Covers book9_19 61 29 63 29:=
  checked 266 60822863263034192 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1935:Covers book9_19 61 30 62 30:=
  dualCheck 281 66370052957844390 Duo.p7 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1936:Covers book9_19 63 30 63 30:=
  dualCheck 276 68861806871554049 Duo.p5 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1937:Covers book9_19 61 30 63 30:=
  byTotal 62 ubook9_1935 ubook9_1936
private theorem ubook9_1938:Covers book9_19 61 29 63 30:=
  byIndex 29 ubook9_1934 ubook9_1937
private theorem ubook9_1939:Covers book9_19 57 29 63 30:=
  byTotal 60 ubook9_1933 ubook9_1938
private theorem ubook9_1940:Covers book9_19 57 27 63 30:=
  byIndex 28 ubook9_1932 ubook9_1939
private theorem ubook9_1941:Covers book9_19 49 27 63 30:=
  byTotal 56 ubook9_1931 ubook9_1940
private theorem ubook9_1942:Covers book9_19 49 31 56 34:=
  dualCheck 281 68949843108157479 Duo.p7 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1943:Covers book9_19 57 31 60 32:=
  dualCheck 281 67323307131962095 Duo.p7 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1944:Covers book9_19 61 31 63 31:=
  dualCheck 281 68912113535420308 Duo.p7 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1945:Covers book9_19 61 32 63 32:=
  dualCheck 281 70454766826825868 Duo.p7 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1946:Covers book9_19 61 31 63 32:=
  byIndex 31 ubook9_1944 ubook9_1945
private theorem ubook9_1947:Covers book9_19 57 31 63 32:=
  byTotal 60 ubook9_1943 ubook9_1946
private theorem ubook9_1948:Covers book9_19 57 33 60 34:=
  dualCheck 281 73493747339429716 Duo.p7 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1949:Covers book9_19 61 33 63 33:=
  dualCheck 281 71997420118231428 Duo.p7 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1950:Covers book9_19 61 34 63 34:=
  dualCheck 281 76901675512883894 Duo.p7 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1951:Covers book9_19 61 33 63 34:=
  byIndex 33 ubook9_1949 ubook9_1950
private theorem ubook9_1952:Covers book9_19 57 33 63 34:=
  byTotal 60 ubook9_1948 ubook9_1951
private theorem ubook9_1953:Covers book9_19 57 31 63 34:=
  byIndex 32 ubook9_1947 ubook9_1952
private theorem ubook9_1954:Covers book9_19 49 31 63 34:=
  byTotal 56 ubook9_1942 ubook9_1953
private theorem ubook9_1955:Covers book9_19 49 27 63 34:=
  byIndex 30 ubook9_1941 ubook9_1954
private theorem ubook9_1956:Covers book9_19 33 27 63 34:=
  byTotal 48 ubook9_1928 ubook9_1955
private theorem ubook9_1957:Covers book9_19 33 19 63 34:=
  byIndex 26 ubook9_1925 ubook9_1956
private theorem ubook9_1958:Covers book9_19 1 19 63 34:=
  byTotal 32 ubook9_1920 ubook9_1957
private theorem ubook9_1959:Covers book9_19 1 3 63 34:=
  byIndex 18 ubook9_1917 ubook9_1958
private theorem lbook9_191:LowCovers book9_19 1 2 63 18:=
  checkedLow 1841728408230150 rfl (by unfold Allows; decide)
private theorem lbook9_192:LowCovers book9_19 1 19 63 34:=
  checkedLow 6015717767928070 rfl (by unfold Allows; decide)
private theorem lbook9_193:LowCovers book9_19 1 2 63 34:=
  lowIndex 18 lbook9_191 lbook9_192
theorem book9_19_cert:Certified book9_19 ∧ LowCertified book9_19:=
  ⟨ubook9_1959,lbook9_193⟩

def book9_24:Plan:=pref 24 9 41 30 9 40419964621799935
private theorem ubook9_241:Covers book9_24 1 3 21 9:=
  byTotal 11 (checked 126 2837567064396035 rfl (by decide) (by unfold Allows; decide)) (checked 191 3067390581962065 rfl (by decide) (by unfold Allows; decide))
private theorem ubook9_242:Covers book9_24 1 10 3 11:=
  empty_tile (by decide)
private theorem ubook9_243:Covers book9_24 4 10 6 10:=
  checked 238 1277028243059149 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_244:Covers book9_24 4 11 6 11:=
  checked 242 1351582370101246 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_245:Covers book9_24 4 10 6 11:=
  byIndex 10 ubook9_243 ubook9_244
private theorem ubook9_246:Covers book9_24 1 10 6 11:=
  byTotal 3 ubook9_242 ubook9_245
private theorem ubook9_247:Covers book9_24 1 12 6 13:=
  checked 243 2669749679422969 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_248:Covers book9_24 1 10 6 13:=
  byIndex 11 ubook9_246 ubook9_247
private theorem ubook9_249:Covers book9_24 7 10 9 10:=
  checked 240 1373430539737020 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2410:Covers book9_24 7 11 9 11:=
  checked 244 1445268155546940 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2411:Covers book9_24 7 10 9 11:=
  byIndex 10 ubook9_249 ubook9_2410
private theorem ubook9_2412:Covers book9_24 10 10 11 10:=
  checked 243 1424649540505301 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2413:Covers book9_24 10 11 11 11:=
  checked 246 1501709320006595 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2414:Covers book9_24 10 10 11 11:=
  byIndex 10 ubook9_2412 ubook9_2413
private theorem ubook9_2415:Covers book9_24 7 10 11 11:=
  byTotal 9 ubook9_2411 ubook9_2414
private theorem ubook9_2416:Covers book9_24 7 12 11 13:=
  checked 247 2929375895971875 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2417:Covers book9_24 7 10 11 13:=
  byIndex 11 ubook9_2415 ubook9_2416
private theorem ubook9_2418:Covers book9_24 1 10 11 13:=
  byTotal 6 ubook9_248 ubook9_2417
private theorem ubook9_2419:Covers book9_24 1 14 11 16:=
  checked 249 5225667104301610 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2420:Covers book9_24 1 10 11 16:=
  byIndex 13 ubook9_2418 ubook9_2419
private theorem ubook9_2421:Covers book9_24 12 10 14 10:=
  checked 244 1659440370610728 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2422:Covers book9_24 12 11 14 11:=
  checked 247 1745943191094954 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2423:Covers book9_24 12 10 14 11:=
  byIndex 10 ubook9_2421 ubook9_2422
private theorem ubook9_2424:Covers book9_24 15 10 16 10:=
  checked 246 1870415156356575 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2425:Covers book9_24 15 11 16 11:=
  checked 249 1968374148175268 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2426:Covers book9_24 15 10 16 11:=
  byIndex 10 ubook9_2424 ubook9_2425
private theorem ubook9_2427:Covers book9_24 12 10 16 11:=
  byTotal 14 ubook9_2423 ubook9_2426
private theorem ubook9_2428:Covers book9_24 17 10 19 10:=
  checked 247 2200599945624073 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2429:Covers book9_24 17 11 19 11:=
  checked 250 2316319634063465 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2430:Covers book9_24 17 10 19 11:=
  byIndex 10 ubook9_2428 ubook9_2429
private theorem ubook9_2431:Covers book9_24 20 10 21 10:=
  checked 249 2403235559297912 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2432:Covers book9_24 20 11 21 11:=
  checked 251 2542310057017448 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2433:Covers book9_24 20 10 21 11:=
  byIndex 10 ubook9_2431 ubook9_2432
private theorem ubook9_2434:Covers book9_24 17 10 21 11:=
  byTotal 19 ubook9_2430 ubook9_2433
private theorem ubook9_2435:Covers book9_24 12 10 21 11:=
  byTotal 16 ubook9_2427 ubook9_2434
private theorem ubook9_2436:Covers book9_24 12 12 21 13:=
  checked 250 4260224556977187 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2437:Covers book9_24 12 10 21 13:=
  byIndex 11 ubook9_2435 ubook9_2436
private theorem ubook9_2438:Covers book9_24 12 14 21 16:=
  checked 254 6583023430973877 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2439:Covers book9_24 12 10 21 16:=
  byIndex 13 ubook9_2437 ubook9_2438
private theorem ubook9_2440:Covers book9_24 1 10 21 16:=
  byTotal 11 ubook9_2420 ubook9_2439
private theorem ubook9_2441:Covers book9_24 1 3 21 16:=
  byIndex 9 ubook9_241 ubook9_2440
private theorem ubook9_2442:Covers book9_24 22 3 31 9:=
  checked 216 3890295408881945 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2443:Covers book9_24 32 3 41 6:=
  checked 231 2086134780977448 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2444:Covers book9_24 32 7 41 9:=
  checked 247 4368024506310287 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2445:Covers book9_24 32 3 41 9:=
  byIndex 6 ubook9_2443 ubook9_2444
private theorem ubook9_2446:Covers book9_24 22 3 41 9:=
  byTotal 31 ubook9_2442 ubook9_2445
private theorem ubook9_2447:Covers book9_24 22 10 24 10:=
  checked 250 2726061872895825 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2448:Covers book9_24 22 11 24 11:=
  checked 252 2884163658234163 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2449:Covers book9_24 22 10 24 11:=
  byIndex 10 ubook9_2447 ubook9_2448
private theorem ubook9_2450:Covers book9_24 25 10 26 10:=
  checked 251 2934813556426988 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2451:Covers book9_24 25 11 26 11:=
  checked 253 3105266246572113 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2452:Covers book9_24 25 10 26 11:=
  byIndex 10 ubook9_2450 ubook9_2451
private theorem ubook9_2453:Covers book9_24 22 10 26 11:=
  byTotal 24 ubook9_2449 ubook9_2452
private theorem ubook9_2454:Covers book9_24 27 10 29 10:=
  checked 252 3251983792957596 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2455:Covers book9_24 27 11 29 11:=
  checked 254 3441168788846324 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2456:Covers book9_24 27 10 29 11:=
  byIndex 10 ubook9_2454 ubook9_2455
private theorem ubook9_2457:Covers book9_24 30 10 31 10:=
  checked 253 3456205341489750 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2458:Covers book9_24 30 11 31 11:=
  checked 255 3657504138727062 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2459:Covers book9_24 30 10 31 11:=
  byIndex 10 ubook9_2457 ubook9_2458
private theorem ubook9_2460:Covers book9_24 27 10 31 11:=
  byTotal 29 ubook9_2456 ubook9_2459
private theorem ubook9_2461:Covers book9_24 22 10 31 11:=
  byTotal 26 ubook9_2453 ubook9_2460
private theorem ubook9_2462:Covers book9_24 22 12 31 13:=
  checked 254 6088588184398152 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2463:Covers book9_24 22 10 31 13:=
  byIndex 11 ubook9_2461 ubook9_2462
private theorem ubook9_2464:Covers book9_24 22 14 31 16:=
  checked 257 9399614238015527 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2465:Covers book9_24 22 10 31 16:=
  byIndex 13 ubook9_2463 ubook9_2464
private theorem ubook9_2466:Covers book9_24 32 10 34 10:=
  checked 254 3767850220157576 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2467:Covers book9_24 32 11 34 11:=
  checked 256 3987592074759045 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2468:Covers book9_24 32 10 34 11:=
  byIndex 10 ubook9_2466 ubook9_2467
private theorem ubook9_2469:Covers book9_24 35 10 36 10:=
  checked 255 3967653443344920 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2470:Covers book9_24 35 11 36 11:=
  checked 257 4199276921609847 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2471:Covers book9_24 35 10 36 11:=
  byIndex 10 ubook9_2469 ubook9_2470
private theorem ubook9_2472:Covers book9_24 32 10 36 11:=
  byTotal 34 ubook9_2468 ubook9_2471
private theorem ubook9_2473:Covers book9_24 37 10 39 10:=
  checked 256 4273899624682212 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2474:Covers book9_24 37 11 39 11:=
  checked 257 4545097231735866 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2475:Covers book9_24 37 10 39 11:=
  byIndex 10 ubook9_2473 ubook9_2474
private theorem ubook9_2476:Covers book9_24 40 10 41 10:=
  checked 257 4469392752147007 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2477:Covers book9_24 40 11 41 11:=
  checked 258 4753149117139193 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2478:Covers book9_24 40 10 41 11:=
  byIndex 10 ubook9_2476 ubook9_2477
private theorem ubook9_2479:Covers book9_24 37 10 41 11:=
  byTotal 39 ubook9_2475 ubook9_2478
private theorem ubook9_2480:Covers book9_24 32 10 41 11:=
  byTotal 36 ubook9_2472 ubook9_2479
private theorem ubook9_2481:Covers book9_24 32 12 41 13:=
  checked 257 7885277585562959 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2482:Covers book9_24 32 10 41 13:=
  byIndex 11 ubook9_2480 ubook9_2481
private theorem ubook9_2483:Covers book9_24 32 14 41 16:=
  checked 260 12137208126272196 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2484:Covers book9_24 32 10 41 16:=
  byIndex 13 ubook9_2482 ubook9_2483
private theorem ubook9_2485:Covers book9_24 22 10 41 16:=
  byTotal 31 ubook9_2465 ubook9_2484
private theorem ubook9_2486:Covers book9_24 22 3 41 16:=
  byIndex 9 ubook9_2446 ubook9_2485
private theorem ubook9_2487:Covers book9_24 1 3 41 16:=
  byTotal 21 ubook9_2441 ubook9_2486
private theorem ubook9_2488:Covers book9_24 1 17 21 23:=
  checked 255 14909407810542389 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2489:Covers book9_24 1 24 21 30:=
  checked 264 28542627579678007 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2490:Covers book9_24 1 17 21 30:=
  byIndex 23 ubook9_2488 ubook9_2489
private theorem ubook9_2491:Covers book9_24 22 17 31 23:=
  checked 261 18889870530685419 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2492:Covers book9_24 32 17 41 20:=
  checked 263 17902477635944820 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2493:Covers book9_24 32 21 41 23:=
  checked 266 24023103520928086 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2494:Covers book9_24 32 17 41 23:=
  byIndex 20 ubook9_2492 ubook9_2493
private theorem ubook9_2495:Covers book9_24 22 17 41 23:=
  byTotal 31 ubook9_2491 ubook9_2494
private theorem ubook9_2496:Covers book9_24 22 24 31 30:=
  checked 267 31451439580552916 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2497:Covers book9_24 32 24 41 25:=
  checked 268 30311828440538853 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2498:Covers book9_24 32 26 36 27:=
  checked 269 33206399519127605 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2499:Covers book9_24 37 26 39 27:=
  dualCheck 279 34181077906443032 Duo.p8 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_24100:Covers book9_24 40 26 41 26:=
  checked 270 30865465512071765 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_24101:Covers book9_24 40 27 41 27:=
  dualCheck 281 35496404976546738 Duo.p7 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_24102:Covers book9_24 40 26 41 27:=
  byIndex 26 ubook9_24100 ubook9_24101
private theorem ubook9_24103:Covers book9_24 37 26 41 27:=
  byTotal 39 ubook9_2499 ubook9_24102
private theorem ubook9_24104:Covers book9_24 32 26 41 27:=
  byTotal 36 ubook9_2498 ubook9_24103
private theorem ubook9_24105:Covers book9_24 32 24 41 27:=
  byIndex 25 ubook9_2497 ubook9_24104
private theorem ubook9_24106:Covers book9_24 32 28 36 30:=
  checked 270 35583044262068873 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_24107:Covers book9_24 37 28 41 29:=
  dualCheck 279 37634190191718896 Duo.p8 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_24108:Covers book9_24 37 30 41 30:=
  checked 271 39964967538542700 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_24109:Covers book9_24 37 28 41 30:=
  byIndex 29 ubook9_24107 ubook9_24108
private theorem ubook9_24110:Covers book9_24 32 28 41 30:=
  byTotal 36 ubook9_24106 ubook9_24109
private theorem ubook9_24111:Covers book9_24 32 24 41 30:=
  byIndex 27 ubook9_24105 ubook9_24110
private theorem ubook9_24112:Covers book9_24 22 24 41 30:=
  byTotal 31 ubook9_2496 ubook9_24111
private theorem ubook9_24113:Covers book9_24 22 17 41 30:=
  byIndex 23 ubook9_2495 ubook9_24112
private theorem ubook9_24114:Covers book9_24 1 17 41 30:=
  byTotal 21 ubook9_2490 ubook9_24113
private theorem ubook9_24115:Covers book9_24 1 3 41 30:=
  byIndex 16 ubook9_2487 ubook9_24114
private theorem lbook9_241:LowCovers book9_24 1 2 41 30:=
  checkedLow 2643603243413304 rfl (by unfold Allows; decide)
theorem book9_24_cert:Certified book9_24 ∧ LowCertified book9_24:=
  ⟨ubook9_24115,lbook9_241⟩


end
end Koala6979.Proof08
