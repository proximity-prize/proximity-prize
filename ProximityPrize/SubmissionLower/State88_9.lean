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
  checked 27 9333688061189836 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_73:Covers book9_7 1 3 15 7:=
  byTotal 8 ubook9_71 ubook9_72
private theorem ubook9_74:Covers book9_7 1 8 15 11:=
  checked 136 3860667863576576 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_75:Covers book9_7 1 3 15 11:=
  byIndex 7 ubook9_73 ubook9_74
private theorem ubook9_76:Covers book9_7 16 3 29 11:=
  checked 87 11756488488931230 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_77:Covers book9_7 1 3 29 11:=
  byTotal 15 ubook9_75 ubook9_76
private theorem ubook9_78:Covers book9_7 1 12 29 20:=
  checked 186 20393214172869068 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_79:Covers book9_7 1 3 29 20:=
  byIndex 11 ubook9_77 ubook9_78
private theorem ubook9_710:Covers book9_7 30 3 57 11:=
  checked 150 12518240432069912 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_711:Covers book9_7 30 12 57 20:=
  checked 220 31438834058945032 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_712:Covers book9_7 30 3 57 20:=
  byIndex 11 ubook9_710 ubook9_711
private theorem ubook9_713:Covers book9_7 1 3 57 20:=
  byTotal 29 ubook9_79 ubook9_712
private theorem ubook9_714:Covers book9_7 1 21 29 37:=
  checked 230 73050214125903301 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_715:Covers book9_7 30 21 57 29:=
  checked 243 63880206186332930 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_716:Covers book9_7 30 30 57 37:=
  checked 255 99282652275353817 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_717:Covers book9_7 30 21 57 37:=
  byIndex 29 ubook9_715 ubook9_716
private theorem ubook9_718:Covers book9_7 1 21 57 37:=
  byTotal 29 ubook9_714 ubook9_717
private theorem ubook9_719:Covers book9_7 1 3 57 37:=
  byIndex 20 ubook9_713 ubook9_718
private theorem ubook9_720:Covers book9_7 58 3 86 11:=
  checked 203 13312340251077863 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_721:Covers book9_7 58 12 86 20:=
  checked 236 42837727066171868 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_722:Covers book9_7 58 3 86 20:=
  byIndex 11 ubook9_720 ubook9_721
private theorem ubook9_723:Covers book9_7 87 3 100 11:=
  checked 228 13491474171953715 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_724:Covers book9_7 101 3 114 7:=
  checked 235 6338599761410789 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_725:Covers book9_7 101 8 114 11:=
  checked 245 14102058653636699 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_726:Covers book9_7 101 3 114 11:=
  byIndex 7 ubook9_724 ubook9_725
private theorem ubook9_727:Covers book9_7 87 3 114 11:=
  byTotal 100 ubook9_723 ubook9_726
private theorem ubook9_728:Covers book9_7 87 12 114 20:=
  checked 247 53266867864437965 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_729:Covers book9_7 87 3 114 20:=
  byIndex 11 ubook9_727 ubook9_728
private theorem ubook9_730:Covers book9_7 58 3 114 20:=
  byTotal 86 ubook9_722 ubook9_729
private theorem ubook9_731:Covers book9_7 58 21 86 29:=
  checked 251 89806371040371192 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_732:Covers book9_7 58 30 86 37:=
  checked 259 141067402958126321 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_733:Covers book9_7 58 21 86 37:=
  byIndex 29 ubook9_731 ubook9_732
private theorem ubook9_734:Covers book9_7 87 21 100 25:=
  checked 257 77257511330135871 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_735:Covers book9_7 87 26 100 29:=
  checked 261 98801061460532387 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_736:Covers book9_7 87 21 100 29:=
  byIndex 25 ubook9_734 ubook9_735
private theorem ubook9_737:Covers book9_7 101 21 114 25:=
  checked 259 86719618134472080 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_738:Covers book9_7 101 26 114 29:=
  checked 262 111311054632000927 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_739:Covers book9_7 101 21 114 29:=
  byIndex 25 ubook9_737 ubook9_738
private theorem ubook9_740:Covers book9_7 87 21 114 29:=
  byTotal 100 ubook9_736 ubook9_739
private theorem ubook9_741:Covers book9_7 87 30 100 33:=
  checked 263 123840801079511537 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_742:Covers book9_7 87 34 100 37:=
  checked 265 157786655828054549 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_743:Covers book9_7 87 30 100 37:=
  byIndex 33 ubook9_741 ubook9_742
private theorem ubook9_744:Covers book9_7 101 30 114 33:=
  checked 265 138773114174479498 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_745:Covers book9_7 101 34 107 35:=
  checked 266 148140226458835825 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_746:Covers book9_7 101 36 107 37:=
  checked 267 166525165575316245 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_747:Covers book9_7 101 34 107 37:=
  byIndex 35 ubook9_745 ubook9_746
private theorem ubook9_748:Covers book9_7 108 34 114 35:=
  checked 267 156487978532772454 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_749:Covers book9_7 108 36 111 36:=
  checked 268 161608166459697157 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_750:Covers book9_7 108 37 111 37:=
  checked 268 171553412648422301 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_751:Covers book9_7 108 36 111 37:=
  byIndex 36 ubook9_749 ubook9_750
private theorem ubook9_752:Covers book9_7 112 36 114 36:=
  checked 268 165685535243734794 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_753:Covers book9_7 112 37 113 37:=
  checked 268 174434031555257814 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_754:Covers book9_7 114 37 114 37:=
  checked 269 175101188408122576 rfl (by decide) (by unfold Allows; decide)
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
  checked 28 8364138531350500 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_83:Covers book9_8 1 3 14 7:=
  byTotal 7 ubook9_81 ubook9_82
private theorem ubook9_84:Covers book9_8 1 8 14 11:=
  checked 143 3421309323974648 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_85:Covers book9_8 1 3 14 11:=
  byIndex 7 ubook9_83 ubook9_84
private theorem ubook9_86:Covers book9_8 15 3 27 11:=
  checked 89 10696257584646864 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_87:Covers book9_8 1 3 27 11:=
  byTotal 14 ubook9_85 ubook9_86
private theorem ubook9_88:Covers book9_8 1 12 27 20:=
  checked 191 18524551756250427 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_89:Covers book9_8 1 3 27 20:=
  byIndex 11 ubook9_87 ubook9_88
private theorem ubook9_810:Covers book9_8 28 3 53 11:=
  checked 150 11649237661780223 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_811:Covers book9_8 28 12 53 20:=
  checked 221 29156534735779313 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_812:Covers book9_8 28 3 53 20:=
  byIndex 11 ubook9_810 ubook9_811
private theorem ubook9_813:Covers book9_8 1 3 53 20:=
  byTotal 27 ubook9_89 ubook9_812
private theorem ubook9_814:Covers book9_8 1 21 27 37:=
  checked 233 70801879630633540 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_815:Covers book9_8 28 21 53 29:=
  checked 244 59366210371515129 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_816:Covers book9_8 28 30 53 37:=
  checked 256 92586681458593880 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_817:Covers book9_8 28 21 53 37:=
  byIndex 29 ubook9_815 ubook9_816
private theorem ubook9_818:Covers book9_8 1 21 53 37:=
  byTotal 27 ubook9_814 ubook9_817
private theorem ubook9_819:Covers book9_8 1 3 53 37:=
  byIndex 20 ubook9_813 ubook9_818
private theorem ubook9_820:Covers book9_8 54 3 80 11:=
  checked 202 12460946625001038 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_821:Covers book9_8 54 12 80 20:=
  checked 237 39721411751814534 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_822:Covers book9_8 54 3 80 20:=
  byIndex 11 ubook9_820 ubook9_821
private theorem ubook9_823:Covers book9_8 81 3 93 11:=
  checked 227 12617742097286927 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_824:Covers book9_8 94 3 106 7:=
  checked 234 5924030329907859 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_825:Covers book9_8 94 8 106 11:=
  checked 245 13117677897809677 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_826:Covers book9_8 94 3 106 11:=
  byIndex 7 ubook9_824 ubook9_825
private theorem ubook9_827:Covers book9_8 81 3 106 11:=
  byTotal 93 ubook9_823 ubook9_826
private theorem ubook9_828:Covers book9_8 81 12 106 20:=
  checked 247 49595027453382003 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_829:Covers book9_8 81 3 106 20:=
  byIndex 11 ubook9_827 ubook9_828
private theorem ubook9_830:Covers book9_8 54 3 106 20:=
  byTotal 80 ubook9_822 ubook9_829
private theorem ubook9_831:Covers book9_8 54 21 80 29:=
  checked 252 83389540818179749 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_832:Covers book9_8 54 30 80 37:=
  checked 260 131303392469014693 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_833:Covers book9_8 54 21 80 37:=
  byIndex 29 ubook9_831 ubook9_832
private theorem ubook9_834:Covers book9_8 81 21 93 25:=
  checked 257 72003090567560319 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_835:Covers book9_8 81 26 93 29:=
  checked 261 92112513569839188 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_836:Covers book9_8 81 21 93 29:=
  byIndex 25 ubook9_834 ubook9_835
private theorem ubook9_837:Covers book9_8 94 21 106 25:=
  checked 259 80786850879512557 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_838:Covers book9_8 94 26 106 29:=
  checked 263 103259769479975210 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_839:Covers book9_8 94 21 106 29:=
  byIndex 25 ubook9_837 ubook9_838
private theorem ubook9_840:Covers book9_8 81 21 106 29:=
  byTotal 93 ubook9_836 ubook9_839
private theorem ubook9_841:Covers book9_8 81 30 93 33:=
  checked 264 131147167690267130 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_842:Covers book9_8 81 34 93 37:=
  checked 266 146744129338792185 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_843:Covers book9_8 81 30 93 37:=
  byIndex 33 ubook9_841 ubook9_842
private theorem ubook9_844:Covers book9_8 94 30 100 31:=
  checked 265 117238500643397893 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_845:Covers book9_8 94 32 100 33:=
  checked 266 139038835367446306 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_846:Covers book9_8 94 30 100 33:=
  byIndex 31 ubook9_844 ubook9_845
private theorem ubook9_847:Covers book9_8 101 30 106 31:=
  checked 266 123272293998524680 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_848:Covers book9_8 101 32 103 33:=
  checked 267 142285724050133793 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_849:Covers book9_8 104 32 106 32:=
  checked 267 125467134497562769 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_850:Covers book9_8 104 33 106 33:=
  checked 267 146147670160635941 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_851:Covers book9_8 104 32 106 33:=
  byIndex 32 ubook9_849 ubook9_850
private theorem ubook9_852:Covers book9_8 101 32 106 33:=
  byTotal 103 ubook9_848 ubook9_851
private theorem ubook9_853:Covers book9_8 101 30 106 33:=
  byIndex 31 ubook9_847 ubook9_852
private theorem ubook9_854:Covers book9_8 94 30 106 33:=
  byTotal 100 ubook9_846 ubook9_853
private theorem ubook9_855:Covers book9_8 94 34 100 35:=
  checked 267 144204229418868028 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_856:Covers book9_8 94 36 100 37:=
  checked 268 155537862210452765 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_857:Covers book9_8 94 34 100 37:=
  byIndex 35 ubook9_855 ubook9_856
private theorem ubook9_858:Covers book9_8 101 34 103 35:=
  checked 267 148222197816522289 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_859:Covers book9_8 104 34 106 34:=
  checked 268 148535126252103144 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_860:Covers book9_8 104 35 106 35:=
  checked 268 151568092604095948 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_861:Covers book9_8 104 34 106 35:=
  byIndex 34 ubook9_859 ubook9_860
private theorem ubook9_862:Covers book9_8 101 34 106 35:=
  byTotal 103 ubook9_858 ubook9_861
private theorem ubook9_863:Covers book9_8 101 36 103 37:=
  checked 268 159858790570706034 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_864:Covers book9_8 104 36 106 36:=
  checked 268 154601058956088751 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_865:Covers book9_8 104 37 106 37:=
  checked 269 163457946468109128 rfl (by decide) (by unfold Allows; decide)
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
  checked 104 1851497294332423 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_93:Covers book9_9 1 3 13 7:=
  byIndex 5 ubook9_91 ubook9_92
private theorem ubook9_94:Covers book9_9 1 8 13 11:=
  checked 149 3047256157954384 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_95:Covers book9_9 1 3 13 11:=
  byIndex 7 ubook9_93 ubook9_94
private theorem ubook9_96:Covers book9_9 14 3 26 11:=
  checked 92 9941754992118603 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_97:Covers book9_9 1 3 26 11:=
  byTotal 13 ubook9_95 ubook9_96
private theorem ubook9_98:Covers book9_9 27 3 51 11:=
  checked 153 10966141595441535 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_99:Covers book9_9 1 3 51 11:=
  byTotal 26 ubook9_97 ubook9_98
private theorem ubook9_910:Covers book9_9 1 12 51 20:=
  checked 195 32382501840910268 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_911:Covers book9_9 1 3 51 20:=
  byIndex 11 ubook9_99 ubook9_910
private theorem ubook9_912:Covers book9_9 52 3 76 11:=
  checked 204 11706097510926216 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_913:Covers book9_9 77 3 101 7:=
  checked 227 5850201399063486 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_914:Covers book9_9 77 8 101 11:=
  checked 241 12746480806979779 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_915:Covers book9_9 77 3 101 11:=
  byIndex 7 ubook9_913 ubook9_914
private theorem ubook9_916:Covers book9_9 52 3 101 11:=
  byTotal 76 ubook9_912 ubook9_915
private theorem ubook9_917:Covers book9_9 52 12 101 20:=
  checked 238 49395648705557960 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_918:Covers book9_9 52 3 101 20:=
  byIndex 11 ubook9_916 ubook9_917
private theorem ubook9_919:Covers book9_9 1 3 101 20:=
  byTotal 51 ubook9_911 ubook9_918
private theorem ubook9_920:Covers book9_9 1 21 51 29:=
  checked 235 59691624796746092 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_921:Covers book9_9 1 30 51 38:=
  checked 252 96420736627301450 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_922:Covers book9_9 1 21 51 38:=
  byIndex 29 ubook9_920 ubook9_921
private theorem ubook9_923:Covers book9_9 52 21 76 29:=
  checked 253 78962053180054377 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_924:Covers book9_9 77 21 101 25:=
  checked 258 77387119307875809 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_925:Covers book9_9 77 26 101 29:=
  checked 262 98919498080393828 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_926:Covers book9_9 77 21 101 29:=
  byIndex 25 ubook9_924 ubook9_925
private theorem ubook9_927:Covers book9_9 52 21 101 29:=
  byTotal 76 ubook9_923 ubook9_926
private theorem ubook9_928:Covers book9_9 52 30 76 34:=
  checked 261 112434353724672092 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_929:Covers book9_9 52 35 76 38:=
  checked 264 130209976278513043 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_930:Covers book9_9 52 30 76 38:=
  byIndex 34 ubook9_928 ubook9_929
private theorem ubook9_931:Covers book9_9 77 30 89 34:=
  checked 264 128248265729635182 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_932:Covers book9_9 90 30 101 32:=
  checked 266 120198606973813692 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_933:Covers book9_9 90 33 101 34:=
  checked 267 142310266641125829 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_934:Covers book9_9 90 30 101 34:=
  byIndex 32 ubook9_932 ubook9_933
private theorem ubook9_935:Covers book9_9 77 30 101 34:=
  byTotal 89 ubook9_931 ubook9_934
private theorem ubook9_936:Covers book9_9 77 35 89 38:=
  checked 267 148399321928903501 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_937:Covers book9_9 90 35 95 36:=
  checked 268 139315017214346101 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_938:Covers book9_9 90 37 95 38:=
  checked 269 156201535154826075 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_939:Covers book9_9 90 35 95 38:=
  byIndex 36 ubook9_937 ubook9_938
private theorem ubook9_940:Covers book9_9 96 35 101 36:=
  checked 268 147469754782421376 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_941:Covers book9_9 96 37 98 38:=
  checked 269 160752373288636788 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_942:Covers book9_9 99 37 101 37:=
  checked 269 155922926950153818 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_943:Covers book9_9 99 38 101 38:=
  checked 270 164578562769818623 rfl (by decide) (by unfold Allows; decide)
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
  checked 122 1436066901057083 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_113:Covers book9_11 1 3 12 7:=
  byIndex 5 ubook9_111 ubook9_112
private theorem ubook9_114:Covers book9_11 13 3 24 7:=
  checked 104 3379051882282179 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_115:Covers book9_11 1 3 24 7:=
  byTotal 12 ubook9_113 ubook9_114
private theorem ubook9_116:Covers book9_11 1 8 24 11:=
  checked 163 4905350169736000 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_117:Covers book9_11 1 3 24 11:=
  byIndex 7 ubook9_115 ubook9_116
private theorem ubook9_118:Covers book9_11 25 3 48 11:=
  checked 160 9815379836937719 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_119:Covers book9_11 1 3 48 11:=
  byTotal 24 ubook9_117 ubook9_118
private theorem ubook9_1110:Covers book9_11 1 12 48 20:=
  checked 204 28953645037453345 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1111:Covers book9_11 1 3 48 20:=
  byIndex 11 ubook9_119 ubook9_1110
private theorem ubook9_1112:Covers book9_11 49 3 72 11:=
  checked 208 10838160694389747 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1113:Covers book9_11 73 3 95 7:=
  checked 231 5388065255519894 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1114:Covers book9_11 73 8 95 11:=
  checked 244 11809230891806667 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1115:Covers book9_11 73 3 95 11:=
  byIndex 7 ubook9_1113 ubook9_1114
private theorem ubook9_1116:Covers book9_11 49 3 95 11:=
  byTotal 72 ubook9_1112 ubook9_1115
private theorem ubook9_1117:Covers book9_11 49 12 95 20:=
  checked 242 45545282594880492 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1118:Covers book9_11 49 3 95 20:=
  byIndex 11 ubook9_1116 ubook9_1117
private theorem ubook9_1119:Covers book9_11 1 3 95 20:=
  byTotal 48 ubook9_1111 ubook9_1118
private theorem ubook9_1120:Covers book9_11 1 21 48 29:=
  checked 241 54558738839993062 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1121:Covers book9_11 1 30 48 37:=
  checked 255 84257481811093709 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1122:Covers book9_11 1 21 48 37:=
  byIndex 29 ubook9_1120 ubook9_1121
private theorem ubook9_1123:Covers book9_11 49 21 72 29:=
  checked 256 73709871037816867 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1124:Covers book9_11 73 21 95 25:=
  checked 260 72097748460666457 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1125:Covers book9_11 73 26 95 29:=
  checked 264 92167611506784543 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1126:Covers book9_11 73 21 95 29:=
  byIndex 25 ubook9_1124 ubook9_1125
private theorem ubook9_1127:Covers book9_11 49 21 95 29:=
  byTotal 72 ubook9_1123 ubook9_1126
private theorem ubook9_1128:Covers book9_11 49 30 72 37:=
  checked 264 116149853838492686 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1129:Covers book9_11 73 30 84 33:=
  checked 266 117424343479376180 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1130:Covers book9_11 73 34 84 37:=
  checked 268 131394802123518706 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1131:Covers book9_11 73 30 84 37:=
  byIndex 33 ubook9_1129 ubook9_1130
private theorem ubook9_1132:Covers book9_11 85 30 90 31:=
  checked 268 104142944910995875 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1133:Covers book9_11 85 32 90 33:=
  checked 268 124075247707595520 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1134:Covers book9_11 85 30 90 33:=
  byIndex 31 ubook9_1132 ubook9_1133
private theorem ubook9_1135:Covers book9_11 91 30 95 31:=
  checked 268 109556035328433402 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1136:Covers book9_11 91 32 93 32:=
  checked 269 109306034770163802 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1137:Covers book9_11 91 33 93 33:=
  checked 269 127354306245401187 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1138:Covers book9_11 91 32 93 33:=
  byIndex 32 ubook9_1136 ubook9_1137
private theorem ubook9_1139:Covers book9_11 94 32 95 32:=
  checked 269 111508313687235068 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1140:Covers book9_11 94 33 95 33:=
  checked 270 129332999665411676 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1141:Covers book9_11 94 32 95 33:=
  byIndex 32 ubook9_1139 ubook9_1140
private theorem ubook9_1142:Covers book9_11 91 32 95 33:=
  byTotal 93 ubook9_1138 ubook9_1141
private theorem ubook9_1143:Covers book9_11 91 30 95 33:=
  byIndex 31 ubook9_1135 ubook9_1142
private theorem ubook9_1144:Covers book9_11 85 30 95 33:=
  byTotal 90 ubook9_1134 ubook9_1143
private theorem ubook9_1145:Covers book9_11 85 34 90 35:=
  checked 269 128686553248879506 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1146:Covers book9_11 85 36 90 37:=
  checked 270 138806173410873734 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1147:Covers book9_11 85 34 90 37:=
  byIndex 35 ubook9_1145 ubook9_1146
private theorem ubook9_1148:Covers book9_11 91 34 93 35:=
  checked 270 132083891751870510 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1149:Covers book9_11 94 34 95 34:=
  checked 270 132029648958453269 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1150:Covers book9_11 94 35 95 35:=
  checked 270 134726298251494862 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1151:Covers book9_11 94 34 95 35:=
  byIndex 34 ubook9_1149 ubook9_1150
private theorem ubook9_1152:Covers book9_11 91 34 95 35:=
  byTotal 93 ubook9_1148 ubook9_1151
private theorem ubook9_1153:Covers book9_11 91 36 93 36:=
  checked 270 134729237218593099 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1154:Covers book9_11 91 37 93 37:=
  checked 271 142460461810898045 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1155:Covers book9_11 91 36 93 37:=
  byIndex 36 ubook9_1153 ubook9_1154
private theorem ubook9_1156:Covers book9_11 94 36 95 36:=
  checked 271 136819434466758296 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1157:Covers book9_11 94 37 95 37:=
  checked 271 145302224525074887 rfl (by decide) (by unfold Allows; decide)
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
  checked 16 2880706826808939 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_142:Covers book9_14 1 6 10 7:=
  checked 149 960451909711277 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_143:Covers book9_14 1 3 10 7:=
  byIndex 5 ubook9_141 ubook9_142
private theorem ubook9_144:Covers book9_14 11 3 20 7:=
  checked 122 2364181742382556 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_145:Covers book9_14 1 3 20 7:=
  byTotal 10 ubook9_143 ubook9_144
private theorem ubook9_146:Covers book9_14 1 8 20 11:=
  checked 183 3598349331318864 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_147:Covers book9_14 1 3 20 11:=
  byIndex 7 ubook9_145 ubook9_146
private theorem ubook9_148:Covers book9_14 21 3 40 11:=
  checked 168 7753179971594198 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_149:Covers book9_14 1 3 40 11:=
  byTotal 20 ubook9_147 ubook9_148
private theorem ubook9_1410:Covers book9_14 1 12 40 19:=
  checked 218 21677536131884516 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1411:Covers book9_14 1 3 40 19:=
  byIndex 11 ubook9_149 ubook9_1410
private theorem ubook9_1412:Covers book9_14 41 3 60 11:=
  checked 212 8839349960794807 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1413:Covers book9_14 61 3 79 7:=
  checked 232 4456060594751028 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1414:Covers book9_14 61 8 79 11:=
  checked 246 9728191655158140 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1415:Covers book9_14 61 3 79 11:=
  byIndex 7 ubook9_1413 ubook9_1414
private theorem ubook9_1416:Covers book9_14 41 3 79 11:=
  byTotal 60 ubook9_1412 ubook9_1415
private theorem ubook9_1417:Covers book9_14 41 12 79 19:=
  checked 246 35935456428973911 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1418:Covers book9_14 41 3 79 19:=
  byIndex 11 ubook9_1416 ubook9_1417
private theorem ubook9_1419:Covers book9_14 1 3 79 19:=
  byTotal 40 ubook9_1411 ubook9_1418
private theorem ubook9_1420:Covers book9_14 1 20 40 28:=
  checked 246 43647867713240515 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1421:Covers book9_14 1 29 40 36:=
  checked 260 65035098155909516 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1422:Covers book9_14 1 20 40 36:=
  byIndex 28 ubook9_1420 ubook9_1421
private theorem ubook9_1423:Covers book9_14 41 20 60 28:=
  checked 259 59421778208135641 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1424:Covers book9_14 61 20 79 24:=
  checked 262 57967947857952954 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1425:Covers book9_14 61 25 79 28:=
  checked 266 74423603937459555 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1426:Covers book9_14 61 20 79 28:=
  byIndex 24 ubook9_1424 ubook9_1425
private theorem ubook9_1427:Covers book9_14 41 20 79 28:=
  byTotal 60 ubook9_1423 ubook9_1426
private theorem ubook9_1428:Covers book9_14 41 29 60 36:=
  checked 266 90754102806645915 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1429:Covers book9_14 61 29 70 32:=
  checked 268 83610726191394258 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1430:Covers book9_14 71 29 79 30:=
  checked 269 89070555385282387 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1431:Covers book9_14 71 31 79 32:=
  checked 270 92737196069905073 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1432:Covers book9_14 71 29 79 32:=
  byIndex 30 ubook9_1430 ubook9_1431
private theorem ubook9_1433:Covers book9_14 61 29 79 32:=
  byTotal 70 ubook9_1429 ubook9_1432
private theorem ubook9_1434:Covers book9_14 61 33 70 36:=
  checked 270 102629278366404745 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1435:Covers book9_14 71 33 79 34:=
  checked 271 100770552423523458 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1436:Covers book9_14 71 35 75 36:=
  checked 272 108403355968486486 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1437:Covers book9_14 76 35 79 35:=
  checked 272 106930997148396698 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1438:Covers book9_14 76 36 79 36:=
  checked 273 113243768443259635 rfl (by decide) (by unfold Allows; decide)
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
  checked 102 5161767971329148 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_192:Covers book9_19 17 3 32 10:=
  checked 196 4862841803679404 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_193:Covers book9_19 1 3 32 10:=
  byTotal 16 ubook9_191 ubook9_192
private theorem ubook9_194:Covers book9_19 1 11 32 18:=
  checked 236 15239424450714372 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_195:Covers book9_19 1 3 32 18:=
  byIndex 10 ubook9_193 ubook9_194
private theorem ubook9_196:Covers book9_19 33 3 48 10:=
  checked 227 6098362399039745 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_197:Covers book9_19 49 3 63 6:=
  checked 243 3024961362328319 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_198:Covers book9_19 49 7 63 10:=
  checked 254 6974581332206243 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_199:Covers book9_19 49 3 63 10:=
  byIndex 6 ubook9_197 ubook9_198
private theorem ubook9_1910:Covers book9_19 33 3 63 10:=
  byTotal 48 ubook9_196 ubook9_199
private theorem ubook9_1911:Covers book9_19 33 11 48 18:=
  checked 256 20281872184378184 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1912:Covers book9_19 49 11 63 14:=
  checked 261 12512116426603323 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1913:Covers book9_19 49 15 63 18:=
  checked 265 25253118188529725 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1914:Covers book9_19 49 11 63 18:=
  byIndex 14 ubook9_1912 ubook9_1913
private theorem ubook9_1915:Covers book9_19 33 11 63 18:=
  byTotal 48 ubook9_1911 ubook9_1914
private theorem ubook9_1916:Covers book9_19 33 3 63 18:=
  byIndex 10 ubook9_1910 ubook9_1915
private theorem ubook9_1917:Covers book9_19 1 3 63 18:=
  byTotal 32 ubook9_195 ubook9_1916
private theorem ubook9_1918:Covers book9_19 1 19 32 26:=
  checked 258 26538799695422047 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1919:Covers book9_19 1 27 32 34:=
  checked 268 46064904304169821 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1920:Covers book9_19 1 19 32 34:=
  byIndex 26 ubook9_1918 ubook9_1919
private theorem ubook9_1921:Covers book9_19 33 19 48 26:=
  checked 266 37135302667438994 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1922:Covers book9_19 49 19 63 22:=
  checked 269 35116202911699694 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1923:Covers book9_19 49 23 63 26:=
  checked 271 46895020948311885 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1924:Covers book9_19 49 19 63 26:=
  byIndex 22 ubook9_1922 ubook9_1923
private theorem ubook9_1925:Covers book9_19 33 19 63 26:=
  byTotal 48 ubook9_1921 ubook9_1924
private theorem ubook9_1926:Covers book9_19 33 27 48 30:=
  checked 272 54493996238576076 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1927:Covers book9_19 33 31 48 34:=
  checked 274 61727872949665625 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1928:Covers book9_19 33 27 48 34:=
  byIndex 30 ubook9_1926 ubook9_1927
private theorem ubook9_1929:Covers book9_19 49 27 56 28:=
  checked 273 51498391236493071 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1930:Covers book9_19 49 29 56 30:=
  checked 274 62258351948619501 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1931:Covers book9_19 49 27 56 30:=
  byIndex 28 ubook9_1929 ubook9_1930
private theorem ubook9_1932:Covers book9_19 57 27 63 28:=
  checked 274 57259240171102532 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1933:Covers book9_19 57 29 60 30:=
  checked 275 66088133048898597 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1934:Covers book9_19 61 29 63 29:=
  checked 275 58414903643064966 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1935:Covers book9_19 61 30 62 30:=
  checked 275 68140617735794352 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1936:Covers book9_19 63 30 63 30:=
  checked 276 68861806871554049 rfl (by decide) (by unfold Allows; decide)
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
  checked 275 70787269833074255 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1943:Covers book9_19 57 31 60 32:=
  checked 276 68813989379217727 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1944:Covers book9_19 61 31 63 31:=
  checked 276 70438534115276315 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1945:Covers book9_19 61 32 63 32:=
  checked 276 72015261358998581 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1946:Covers book9_19 61 31 63 32:=
  byIndex 31 ubook9_1944 ubook9_1945
private theorem ubook9_1947:Covers book9_19 57 31 63 32:=
  byTotal 60 ubook9_1943 ubook9_1946
private theorem ubook9_1948:Covers book9_19 57 33 60 34:=
  checked 276 75120628634200138 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1949:Covers book9_19 61 33 63 33:=
  checked 276 73591988602720847 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1950:Covers book9_19 61 34 63 34:=
  checked 277 78258989367893288 rfl (by decide) (by unfold Allows; decide)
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
  checked 188 3124343573229235 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_242:Covers book9_24 1 10 3 11:=
  empty_tile (by decide)
private theorem ubook9_243:Covers book9_24 4 10 6 10:=
  checked 260 1145967974275036 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_244:Covers book9_24 4 11 6 11:=
  checked 262 1225997782623084 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_245:Covers book9_24 4 10 6 11:=
  byIndex 10 ubook9_243 ubook9_244
private theorem ubook9_246:Covers book9_24 1 10 6 11:=
  byTotal 3 ubook9_242 ubook9_245
private theorem ubook9_247:Covers book9_24 1 12 6 13:=
  checked 263 2422136539768623 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_248:Covers book9_24 1 10 6 13:=
  byIndex 11 ubook9_246 ubook9_247
private theorem ubook9_249:Covers book9_24 7 10 9 10:=
  checked 261 1239368904759308 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2410:Covers book9_24 7 11 9 11:=
  checked 264 1311963587744206 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2411:Covers book9_24 7 10 9 11:=
  byIndex 10 ubook9_249 ubook9_2410
private theorem ubook9_2412:Covers book9_24 10 10 11 10:=
  checked 263 1293007933648478 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2413:Covers book9_24 10 11 11 11:=
  checked 265 1370511802242345 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2414:Covers book9_24 10 10 11 11:=
  byIndex 10 ubook9_2412 ubook9_2413
private theorem ubook9_2415:Covers book9_24 7 10 11 11:=
  byTotal 9 ubook9_2411 ubook9_2414
private theorem ubook9_2416:Covers book9_24 7 12 11 13:=
  checked 265 2686401906550288 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2417:Covers book9_24 7 10 11 13:=
  byIndex 11 ubook9_2415 ubook9_2416
private theorem ubook9_2418:Covers book9_24 1 10 11 13:=
  byTotal 6 ubook9_248 ubook9_2417
private theorem ubook9_2419:Covers book9_24 1 14 11 16:=
  checked 267 4794254915814052 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2420:Covers book9_24 1 10 11 16:=
  byIndex 13 ubook9_2418 ubook9_2419
private theorem ubook9_2421:Covers book9_24 12 10 14 10:=
  checked 264 1506918752998857 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2422:Covers book9_24 12 11 14 11:=
  checked 265 1601660159800642 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2423:Covers book9_24 12 10 14 11:=
  byIndex 10 ubook9_2421 ubook9_2422
private theorem ubook9_2424:Covers book9_24 15 10 16 10:=
  checked 265 1707725408381946 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2425:Covers book9_24 15 11 16 11:=
  checked 267 1806955789984839 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2426:Covers book9_24 15 10 16 11:=
  byIndex 10 ubook9_2424 ubook9_2425
private theorem ubook9_2427:Covers book9_24 12 10 16 11:=
  byTotal 14 ubook9_2423 ubook9_2426
private theorem ubook9_2428:Covers book9_24 17 10 19 10:=
  checked 265 2019457636641063 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2429:Covers book9_24 17 11 19 11:=
  checked 267 2137124651697885 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2430:Covers book9_24 17 10 19 11:=
  byIndex 10 ubook9_2428 ubook9_2429
private theorem ubook9_2431:Covers book9_24 20 10 21 10:=
  checked 267 2206784196229011 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2432:Covers book9_24 20 11 21 11:=
  checked 268 2346412211538966 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2433:Covers book9_24 20 10 21 11:=
  byIndex 10 ubook9_2431 ubook9_2432
private theorem ubook9_2434:Covers book9_24 17 10 21 11:=
  byTotal 19 ubook9_2430 ubook9_2433
private theorem ubook9_2435:Covers book9_24 12 10 21 11:=
  byTotal 16 ubook9_2427 ubook9_2434
private theorem ubook9_2436:Covers book9_24 12 12 21 13:=
  checked 267 3930117497842506 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2437:Covers book9_24 12 10 21 13:=
  byIndex 11 ubook9_2435 ubook9_2436
private theorem ubook9_2438:Covers book9_24 12 14 21 16:=
  checked 270 6105439366878719 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2439:Covers book9_24 12 10 21 16:=
  byIndex 13 ubook9_2437 ubook9_2438
private theorem ubook9_2440:Covers book9_24 1 10 21 16:=
  byTotal 11 ubook9_2420 ubook9_2439
private theorem ubook9_2441:Covers book9_24 1 3 21 16:=
  byIndex 9 ubook9_241 ubook9_2440
private theorem ubook9_2442:Covers book9_24 22 3 31 9:=
  checked 246 3330955422478327 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2443:Covers book9_24 32 3 41 6:=
  checked 255 1852695504178015 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2444:Covers book9_24 32 7 41 9:=
  checked 265 4010495664333614 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2445:Covers book9_24 32 3 41 9:=
  byIndex 6 ubook9_2443 ubook9_2444
private theorem ubook9_2446:Covers book9_24 22 3 41 9:=
  byTotal 31 ubook9_2442 ubook9_2445
private theorem ubook9_2447:Covers book9_24 22 10 24 10:=
  checked 267 2515677270075488 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2448:Covers book9_24 22 11 24 11:=
  checked 269 2662848376098516 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2449:Covers book9_24 22 10 24 11:=
  byIndex 10 ubook9_2447 ubook9_2448
private theorem ubook9_2450:Covers book9_24 25 10 26 10:=
  checked 268 2709135354493763 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2451:Covers book9_24 25 11 26 11:=
  checked 269 2880968234836088 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2452:Covers book9_24 25 10 26 11:=
  byIndex 10 ubook9_2450 ubook9_2451
private theorem ubook9_2453:Covers book9_24 22 10 26 11:=
  byTotal 24 ubook9_2449 ubook9_2452
private theorem ubook9_2454:Covers book9_24 27 10 29 10:=
  checked 269 3002855100646003 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2455:Covers book9_24 27 11 29 11:=
  checked 270 3193544224629869 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2456:Covers book9_24 27 10 29 11:=
  byIndex 10 ubook9_2454 ubook9_2455
private theorem ubook9_2457:Covers book9_24 30 10 31 10:=
  checked 269 3206919509636107 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2458:Covers book9_24 30 11 31 11:=
  checked 271 3395206294912505 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2459:Covers book9_24 30 10 31 11:=
  byIndex 10 ubook9_2457 ubook9_2458
private theorem ubook9_2460:Covers book9_24 27 10 31 11:=
  byTotal 29 ubook9_2456 ubook9_2459
private theorem ubook9_2461:Covers book9_24 22 10 31 11:=
  byTotal 26 ubook9_2453 ubook9_2460
private theorem ubook9_2462:Covers book9_24 22 12 31 13:=
  checked 270 5649838295726651 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2463:Covers book9_24 22 10 31 13:=
  byIndex 11 ubook9_2461 ubook9_2462
private theorem ubook9_2464:Covers book9_24 22 14 31 16:=
  checked 272 8766525831460993 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2465:Covers book9_24 22 10 31 16:=
  byIndex 13 ubook9_2463 ubook9_2464
private theorem ubook9_2466:Covers book9_24 32 10 34 10:=
  checked 270 3497045247127226 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2467:Covers book9_24 32 11 34 11:=
  checked 271 3719441622451080 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2468:Covers book9_24 32 10 34 11:=
  byIndex 10 ubook9_2466 ubook9_2467
private theorem ubook9_2469:Covers book9_24 35 10 36 10:=
  checked 271 3683421484333724 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2470:Covers book9_24 35 11 36 11:=
  checked 272 3917814567702555 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2471:Covers book9_24 35 10 36 11:=
  byIndex 10 ubook9_2469 ubook9_2470
private theorem ubook9_2472:Covers book9_24 32 10 36 11:=
  byTotal 34 ubook9_2468 ubook9_2471
private theorem ubook9_2473:Covers book9_24 37 10 39 10:=
  checked 271 3986763375671905 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2474:Covers book9_24 37 11 39 11:=
  checked 272 4240594083882339 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2475:Covers book9_24 37 10 39 11:=
  byIndex 10 ubook9_2473 ubook9_2474
private theorem ubook9_2476:Covers book9_24 40 10 41 10:=
  checked 272 4170079468917165 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2477:Covers book9_24 40 11 41 11:=
  checked 273 4435719841830254 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2478:Covers book9_24 40 10 41 11:=
  byIndex 10 ubook9_2476 ubook9_2477
private theorem ubook9_2479:Covers book9_24 37 10 41 11:=
  byTotal 39 ubook9_2475 ubook9_2478
private theorem ubook9_2480:Covers book9_24 32 10 41 11:=
  byTotal 36 ubook9_2472 ubook9_2479
private theorem ubook9_2481:Covers book9_24 32 12 41 13:=
  checked 272 7356361143532293 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2482:Covers book9_24 32 10 41 13:=
  byIndex 11 ubook9_2480 ubook9_2481
private theorem ubook9_2483:Covers book9_24 32 14 41 16:=
  checked 274 11379963631657084 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2484:Covers book9_24 32 10 41 16:=
  byIndex 13 ubook9_2482 ubook9_2483
private theorem ubook9_2485:Covers book9_24 22 10 41 16:=
  byTotal 31 ubook9_2465 ubook9_2484
private theorem ubook9_2486:Covers book9_24 22 3 41 16:=
  byIndex 9 ubook9_2446 ubook9_2485
private theorem ubook9_2487:Covers book9_24 1 3 41 16:=
  byTotal 21 ubook9_2441 ubook9_2486
private theorem ubook9_2488:Covers book9_24 1 17 21 23:=
  checked 271 13826948690875145 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2489:Covers book9_24 1 24 21 30:=
  checked 276 27002623056025890 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2490:Covers book9_24 1 17 21 30:=
  byIndex 23 ubook9_2488 ubook9_2489
private theorem ubook9_2491:Covers book9_24 22 17 31 23:=
  checked 275 17706791872460998 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2492:Covers book9_24 32 17 41 20:=
  checked 276 16868638876572789 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2493:Covers book9_24 32 21 41 23:=
  checked 278 22746726714098534 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2494:Covers book9_24 32 17 41 23:=
  byIndex 20 ubook9_2492 ubook9_2493
private theorem ubook9_2495:Covers book9_24 22 17 41 23:=
  byTotal 31 ubook9_2491 ubook9_2494
private theorem ubook9_2496:Covers book9_24 22 24 31 30:=
  checked 278 29906688961516671 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2497:Covers book9_24 32 24 41 25:=
  checked 279 28836410253105698 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2498:Covers book9_24 32 26 36 27:=
  checked 280 31589347236126632 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2499:Covers book9_24 37 26 39 27:=
  checked 280 34028649745856218 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_24100:Covers book9_24 40 26 41 26:=
  checked 280 29502116976995275 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_24101:Covers book9_24 40 27 41 27:=
  checked 280 35654851419009275 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_24102:Covers book9_24 40 26 41 27:=
  byIndex 26 ubook9_24100 ubook9_24101
private theorem ubook9_24103:Covers book9_24 37 26 41 27:=
  byTotal 39 ubook9_2499 ubook9_24102
private theorem ubook9_24104:Covers book9_24 32 26 41 27:=
  byTotal 36 ubook9_2498 ubook9_24103
private theorem ubook9_24105:Covers book9_24 32 24 41 27:=
  byIndex 25 ubook9_2497 ubook9_24104
private theorem ubook9_24106:Covers book9_24 32 28 36 30:=
  checked 280 34005613243027083 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_24107:Covers book9_24 37 28 41 29:=
  checked 280 37466430434520844 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_24108:Covers book9_24 37 30 41 30:=
  checked 281 38201613884802884 rfl (by decide) (by unfold Allows; decide)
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
