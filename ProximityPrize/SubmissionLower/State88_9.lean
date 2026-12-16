import ProximityPrize.SubmissionLower.Proof08Tables
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Koala6979.Proof08
noncomputable section
def book9_7:Plan:=pref 7 9 112 37 10 169797869389672934
private theorem ubook9_71:Covers book9_7 1 3 7 7:=
  checked 14 11819200087224610 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_72:Covers book9_7 8 3 14 7:=
  checked 27 8718151749439933 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_73:Covers book9_7 1 3 14 7:=
  byTotal 7 ubook9_71 ubook9_72
private theorem ubook9_74:Covers book9_7 1 8 14 11:=
  checked 144 3402774140473147 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_75:Covers book9_7 1 3 14 11:=
  byIndex 7 ubook9_73 ubook9_74
private theorem ubook9_76:Covers book9_7 15 3 28 11:=
  checked 89 11086839781940264 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_77:Covers book9_7 1 3 28 11:=
  byTotal 14 ubook9_75 ubook9_76
private theorem ubook9_78:Covers book9_7 1 12 28 20:=
  checked 193 18970534187867020 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_79:Covers book9_7 1 3 28 20:=
  byIndex 11 ubook9_77 ubook9_78
private theorem ubook9_710:Covers book9_7 29 3 56 11:=
  checked 154 11947017402586052 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_711:Covers book9_7 29 12 56 20:=
  checked 225 30131689922413237 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_712:Covers book9_7 29 3 56 20:=
  byIndex 11 ubook9_710 ubook9_711
private theorem ubook9_713:Covers book9_7 1 3 56 20:=
  byTotal 28 ubook9_79 ubook9_712
private theorem ubook9_714:Covers book9_7 1 21 28 37:=
  checked 236 70476474175379057 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_715:Covers book9_7 29 21 56 29:=
  checked 248 61412686336930986 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_716:Covers book9_7 29 30 56 37:=
  checked 259 96027628404564068 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_717:Covers book9_7 29 21 56 37:=
  byIndex 29 ubook9_715 ubook9_716
private theorem ubook9_718:Covers book9_7 1 21 56 37:=
  byTotal 28 ubook9_714 ubook9_717
private theorem ubook9_719:Covers book9_7 1 3 56 37:=
  byIndex 20 ubook9_713 ubook9_718
private theorem ubook9_720:Covers book9_7 57 3 84 11:=
  checked 208 12646461929970889 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_721:Covers book9_7 57 12 84 20:=
  checked 241 40867887977332576 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_722:Covers book9_7 57 3 84 20:=
  byIndex 11 ubook9_720 ubook9_721
private theorem ubook9_723:Covers book9_7 85 3 98 11:=
  checked 232 12957621602294186 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_724:Covers book9_7 99 3 112 7:=
  checked 240 6074400618264194 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_725:Covers book9_7 99 8 112 11:=
  checked 249 13593161575653264 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_726:Covers book9_7 99 3 112 11:=
  byIndex 7 ubook9_724 ubook9_725
private theorem ubook9_727:Covers book9_7 85 3 112 11:=
  byTotal 98 ubook9_723 ubook9_726
private theorem ubook9_728:Covers book9_7 85 12 112 20:=
  checked 251 51376453680599291 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_729:Covers book9_7 85 3 112 20:=
  byIndex 11 ubook9_727 ubook9_728
private theorem ubook9_730:Covers book9_7 57 3 112 20:=
  byTotal 84 ubook9_722 ubook9_729
private theorem ubook9_731:Covers book9_7 57 21 84 29:=
  checked 255 86247366125628910 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_732:Covers book9_7 57 30 84 37:=
  checked 264 135018946962993111 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_733:Covers book9_7 57 21 84 37:=
  byIndex 29 ubook9_731 ubook9_732
private theorem ubook9_734:Covers book9_7 85 21 98 25:=
  checked 261 74420065341299295 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_735:Covers book9_7 85 26 98 29:=
  checked 265 95215214614010630 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_736:Covers book9_7 85 21 98 29:=
  byIndex 25 ubook9_734 ubook9_735
private theorem ubook9_737:Covers book9_7 99 21 112 25:=
  checked 263 83729863215742844 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_738:Covers book9_7 99 26 112 29:=
  checked 266 107510683313126117 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_739:Covers book9_7 99 21 112 29:=
  byIndex 25 ubook9_737 ubook9_738
private theorem ubook9_740:Covers book9_7 85 21 112 29:=
  byTotal 98 ubook9_736 ubook9_739
private theorem ubook9_741:Covers book9_7 85 30 98 33:=
  checked 267 119384883233778480 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_742:Covers book9_7 85 34 98 37:=
  checked 269 152160632738726933 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_743:Covers book9_7 85 30 98 37:=
  byIndex 33 ubook9_741 ubook9_742
private theorem ubook9_744:Covers book9_7 99 30 112 33:=
  checked 269 134080880591078916 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_745:Covers book9_7 99 34 105 35:=
  checked 270 143011479231447288 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_746:Covers book9_7 99 36 105 37:=
  checked 271 160784260379800345 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_747:Covers book9_7 99 34 105 37:=
  byIndex 35 ubook9_745 ubook9_746
private theorem ubook9_748:Covers book9_7 106 34 112 35:=
  checked 271 151228312310391566 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_749:Covers book9_7 106 36 109 36:=
  checked 272 156128532743767361 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_750:Covers book9_7 106 37 109 37:=
  checked 272 165743712571029269 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_751:Covers book9_7 106 36 109 37:=
  byIndex 36 ubook9_749 ubook9_750
private theorem ubook9_752:Covers book9_7 110 36 112 36:=
  checked 272 160132842198453810 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_753:Covers book9_7 110 37 111 37:=
  checked 272 168572715816737031 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_754:Covers book9_7 112 37 112 37:=
  checked 273 169249510277094593 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_755:Covers book9_7 110 37 112 37:=
  byTotal 111 ubook9_753 ubook9_754
private theorem ubook9_756:Covers book9_7 110 36 112 37:=
  byIndex 36 ubook9_752 ubook9_755
private theorem ubook9_757:Covers book9_7 106 36 112 37:=
  byTotal 109 ubook9_751 ubook9_756
private theorem ubook9_758:Covers book9_7 106 34 112 37:=
  byIndex 35 ubook9_748 ubook9_757
private theorem ubook9_759:Covers book9_7 99 34 112 37:=
  byTotal 105 ubook9_747 ubook9_758
private theorem ubook9_760:Covers book9_7 99 30 112 37:=
  byIndex 33 ubook9_744 ubook9_759
private theorem ubook9_761:Covers book9_7 85 30 112 37:=
  byTotal 98 ubook9_743 ubook9_760
private theorem ubook9_762:Covers book9_7 85 21 112 37:=
  byIndex 29 ubook9_740 ubook9_761
private theorem ubook9_763:Covers book9_7 57 21 112 37:=
  byTotal 84 ubook9_733 ubook9_762
private theorem ubook9_764:Covers book9_7 57 3 112 37:=
  byIndex 20 ubook9_730 ubook9_763
private theorem ubook9_765:Covers book9_7 1 3 112 37:=
  byTotal 56 ubook9_719 ubook9_764
private theorem lbook9_71:LowCovers book9_7 1 2 56 37:=
  checkedLow 5859712010103051 rfl (by unfold Allows; decide)
private theorem lbook9_72:LowCovers book9_7 57 2 112 19:=
  checkedLow 3907649194097228 rfl (by unfold Allows; decide)
private theorem lbook9_73:LowCovers book9_7 57 20 112 37:=
  checkedLow 14484959656891523 rfl (by unfold Allows; decide)
private theorem lbook9_74:LowCovers book9_7 57 2 112 37:=
  lowIndex 19 lbook9_72 lbook9_73
private theorem lbook9_75:LowCovers book9_7 1 2 112 37:=
  lowTotal 56 lbook9_71 lbook9_74
theorem book9_7_cert:Certified book9_7 ∧ LowCertified book9_7:=
  ⟨ubook9_765,lbook9_75⟩

def book9_8:Plan:=pref 8 9 104 37 10 158865999217801071
private theorem ubook9_81:Covers book9_8 1 3 13 5:=
  checked 14 4467621427269709 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_82:Covers book9_8 1 6 13 7:=
  checked 105 1834395292763803 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_83:Covers book9_8 1 3 13 7:=
  byIndex 5 ubook9_81 ubook9_82
private theorem ubook9_84:Covers book9_8 1 8 13 11:=
  checked 151 3010603273562246 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_85:Covers book9_8 1 3 13 11:=
  byIndex 7 ubook9_83 ubook9_84
private theorem ubook9_86:Covers book9_8 14 3 26 11:=
  checked 92 9948691964451094 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_87:Covers book9_8 1 3 26 11:=
  byTotal 13 ubook9_85 ubook9_86
private theorem ubook9_88:Covers book9_8 27 3 52 11:=
  checked 154 11103134642449858 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_89:Covers book9_8 1 3 52 11:=
  byTotal 26 ubook9_87 ubook9_88
private theorem ubook9_810:Covers book9_8 1 12 52 20:=
  checked 198 32467537027381991 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_811:Covers book9_8 1 3 52 20:=
  byIndex 11 ubook9_89 ubook9_810
private theorem ubook9_812:Covers book9_8 1 21 26 37:=
  checked 238 68414514079274512 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_813:Covers book9_8 27 21 52 29:=
  checked 249 57012384472523401 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_814:Covers book9_8 27 30 52 37:=
  checked 260 89263696247359482 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_815:Covers book9_8 27 21 52 37:=
  byIndex 29 ubook9_813 ubook9_814
private theorem ubook9_816:Covers book9_8 1 21 52 37:=
  byTotal 26 ubook9_812 ubook9_815
private theorem ubook9_817:Covers book9_8 1 3 52 37:=
  byIndex 20 ubook9_811 ubook9_816
private theorem ubook9_818:Covers book9_8 53 3 78 11:=
  checked 207 11815560334060136 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_819:Covers book9_8 79 3 91 11:=
  checked 231 12099298986918015 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_820:Covers book9_8 92 3 104 7:=
  checked 239 5669005502500393 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_821:Covers book9_8 92 8 104 11:=
  checked 249 12627579843681991 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_822:Covers book9_8 92 3 104 11:=
  byIndex 7 ubook9_820 ubook9_821
private theorem ubook9_823:Covers book9_8 79 3 104 11:=
  byTotal 91 ubook9_819 ubook9_822
private theorem ubook9_824:Covers book9_8 53 3 104 11:=
  byTotal 78 ubook9_818 ubook9_823
private theorem ubook9_825:Covers book9_8 53 12 104 20:=
  checked 242 49880486283053359 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_826:Covers book9_8 53 3 104 20:=
  byIndex 11 ubook9_824 ubook9_825
private theorem ubook9_827:Covers book9_8 53 21 78 29:=
  checked 256 79962034618506818 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_828:Covers book9_8 53 30 78 37:=
  checked 264 125853560557949848 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_829:Covers book9_8 53 21 78 37:=
  byIndex 29 ubook9_827 ubook9_828
private theorem ubook9_830:Covers book9_8 79 21 91 25:=
  checked 261 69260613565468653 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_831:Covers book9_8 79 26 91 29:=
  checked 265 88645621474310983 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_832:Covers book9_8 79 21 91 29:=
  byIndex 25 ubook9_830 ubook9_831
private theorem ubook9_833:Covers book9_8 92 21 104 25:=
  checked 264 77553198951773101 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_834:Covers book9_8 92 26 104 29:=
  checked 267 99616688984547428 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_835:Covers book9_8 92 21 104 29:=
  byIndex 25 ubook9_833 ubook9_834
private theorem ubook9_836:Covers book9_8 79 21 104 29:=
  byTotal 91 ubook9_832 ubook9_835
private theorem ubook9_837:Covers book9_8 79 30 91 33:=
  checked 268 110696869573003135 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_838:Covers book9_8 79 34 91 37:=
  checked 270 141141426701422792 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_839:Covers book9_8 79 30 91 37:=
  byIndex 33 ubook9_837 ubook9_838
private theorem ubook9_840:Covers book9_8 92 30 104 33:=
  checked 269 124830018071476168 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_841:Covers book9_8 92 34 98 35:=
  checked 271 133239590288159439 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_842:Covers book9_8 92 36 98 37:=
  checked 272 149819782057085359 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_843:Covers book9_8 92 34 98 37:=
  byIndex 35 ubook9_841 ubook9_842
private theorem ubook9_844:Covers book9_8 99 34 104 35:=
  checked 272 140203667216354408 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_845:Covers book9_8 99 36 101 37:=
  checked 272 154063286925647002 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_846:Covers book9_8 102 36 104 36:=
  checked 273 148472230985861410 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_847:Covers book9_8 102 37 104 37:=
  checked 273 157619686902915546 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_848:Covers book9_8 102 36 104 37:=
  byIndex 36 ubook9_846 ubook9_847
private theorem ubook9_849:Covers book9_8 99 36 104 37:=
  byTotal 101 ubook9_845 ubook9_848
private theorem ubook9_850:Covers book9_8 99 34 104 37:=
  byIndex 35 ubook9_844 ubook9_849
private theorem ubook9_851:Covers book9_8 92 34 104 37:=
  byTotal 98 ubook9_843 ubook9_850
private theorem ubook9_852:Covers book9_8 92 30 104 37:=
  byIndex 33 ubook9_840 ubook9_851
private theorem ubook9_853:Covers book9_8 79 30 104 37:=
  byTotal 91 ubook9_839 ubook9_852
private theorem ubook9_854:Covers book9_8 79 21 104 37:=
  byIndex 29 ubook9_836 ubook9_853
private theorem ubook9_855:Covers book9_8 53 21 104 37:=
  byTotal 78 ubook9_829 ubook9_854
private theorem ubook9_856:Covers book9_8 53 3 104 37:=
  byIndex 20 ubook9_826 ubook9_855
private theorem ubook9_857:Covers book9_8 1 3 104 37:=
  byTotal 52 ubook9_817 ubook9_856
private theorem lbook9_81:LowCovers book9_8 1 2 104 19:=
  checkedLow 3604294764031668 rfl (by unfold Allows; decide)
private theorem lbook9_82:LowCovers book9_8 1 20 104 37:=
  checkedLow 13252781421636027 rfl (by unfold Allows; decide)
private theorem lbook9_83:LowCovers book9_8 1 2 104 37:=
  lowIndex 19 lbook9_81 lbook9_82
theorem book9_8_cert:Certified book9_8 ∧ LowCertified book9_8:=
  ⟨ubook9_857,lbook9_83⟩

def book9_11:Plan:=pref 11 9 91 36 10 130194298639056985
private theorem ubook9_111:Covers book9_11 1 3 12 5:=
  checked 14 4114430030952829 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_112:Covers book9_11 1 6 12 7:=
  checked 132 1317659593816839 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_113:Covers book9_11 1 3 12 7:=
  byIndex 5 ubook9_111 ubook9_112
private theorem ubook9_114:Covers book9_11 13 3 23 7:=
  checked 115 2902679042974538 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_115:Covers book9_11 1 3 23 7:=
  byTotal 12 ubook9_113 ubook9_114
private theorem ubook9_116:Covers book9_11 1 8 23 11:=
  checked 171 4463953254908655 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_117:Covers book9_11 1 3 23 11:=
  byIndex 7 ubook9_115 ubook9_116
private theorem ubook9_118:Covers book9_11 24 3 46 11:=
  checked 165 9095092655382244 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_119:Covers book9_11 1 3 46 11:=
  byTotal 23 ubook9_117 ubook9_118
private theorem ubook9_1110:Covers book9_11 1 12 46 19:=
  checked 211 25822111332678020 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1111:Covers book9_11 1 3 46 19:=
  byIndex 11 ubook9_119 ubook9_1110
private theorem ubook9_1112:Covers book9_11 47 3 69 11:=
  checked 213 10110716022495350 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1113:Covers book9_11 70 3 91 7:=
  checked 234 5084157728526897 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1114:Covers book9_11 70 8 91 11:=
  checked 248 11101291304560861 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1115:Covers book9_11 70 3 91 11:=
  byIndex 7 ubook9_1113 ubook9_1114
private theorem ubook9_1116:Covers book9_11 47 3 91 11:=
  byTotal 69 ubook9_1112 ubook9_1115
private theorem ubook9_1117:Covers book9_11 47 12 91 19:=
  checked 246 41356445918232063 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1118:Covers book9_11 47 3 91 19:=
  byIndex 11 ubook9_1116 ubook9_1117
private theorem ubook9_1119:Covers book9_11 1 3 91 19:=
  byTotal 46 ubook9_1111 ubook9_1118
private theorem ubook9_1120:Covers book9_11 1 20 46 28:=
  checked 244 50494475156737595 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1121:Covers book9_11 1 29 46 36:=
  checked 259 74830495986821715 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1122:Covers book9_11 1 20 46 36:=
  byIndex 28 ubook9_1120 ubook9_1121
private theorem ubook9_1123:Covers book9_11 47 20 69 28:=
  checked 259 68192194984390306 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1124:Covers book9_11 70 20 91 24:=
  checked 264 66082474589686487 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1125:Covers book9_11 70 25 91 28:=
  checked 268 84832230930635367 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1126:Covers book9_11 70 20 91 28:=
  byIndex 24 ubook9_1124 ubook9_1125
private theorem ubook9_1127:Covers book9_11 47 20 91 28:=
  byTotal 69 ubook9_1123 ubook9_1126
private theorem ubook9_1128:Covers book9_11 47 29 69 36:=
  checked 267 103642504060177954 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1129:Covers book9_11 70 29 80 32:=
  checked 270 94573484075490695 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1130:Covers book9_11 81 29 86 32:=
  checked 271 100706242188959379 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1131:Covers book9_11 87 29 91 30:=
  checked 272 101070126999384544 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1132:Covers book9_11 87 31 91 32:=
  checked 273 105234972008593842 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1133:Covers book9_11 87 29 91 32:=
  byIndex 30 ubook9_1131 ubook9_1132
private theorem ubook9_1134:Covers book9_11 81 29 91 32:=
  byTotal 86 ubook9_1130 ubook9_1133
private theorem ubook9_1135:Covers book9_11 70 29 91 32:=
  byTotal 80 ubook9_1129 ubook9_1134
private theorem ubook9_1136:Covers book9_11 70 33 80 36:=
  checked 272 116081349183416762 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1137:Covers book9_11 81 33 86 34:=
  checked 273 108964568664638392 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1138:Covers book9_11 81 35 86 36:=
  checked 274 123013281909658938 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1139:Covers book9_11 81 33 86 36:=
  byIndex 34 ubook9_1137 ubook9_1138
private theorem ubook9_1140:Covers book9_11 87 33 91 34:=
  checked 273 114849302305515277 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1141:Covers book9_11 87 35 89 35:=
  checked 274 119377423688614565 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1142:Covers book9_11 87 36 89 36:=
  checked 274 126981870474533459 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1143:Covers book9_11 87 35 89 36:=
  byIndex 35 ubook9_1141 ubook9_1142
private theorem ubook9_1144:Covers book9_11 90 35 91 35:=
  checked 274 121869689202459380 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1145:Covers book9_11 90 36 91 36:=
  checked 275 129065751609337346 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1146:Covers book9_11 90 35 91 36:=
  byIndex 35 ubook9_1144 ubook9_1145
private theorem ubook9_1147:Covers book9_11 87 35 91 36:=
  byTotal 89 ubook9_1143 ubook9_1146
private theorem ubook9_1148:Covers book9_11 87 33 91 36:=
  byIndex 34 ubook9_1140 ubook9_1147
private theorem ubook9_1149:Covers book9_11 81 33 91 36:=
  byTotal 86 ubook9_1139 ubook9_1148
private theorem ubook9_1150:Covers book9_11 70 33 91 36:=
  byTotal 80 ubook9_1136 ubook9_1149
private theorem ubook9_1151:Covers book9_11 70 29 91 36:=
  byIndex 32 ubook9_1135 ubook9_1150
private theorem ubook9_1152:Covers book9_11 47 29 91 36:=
  byTotal 69 ubook9_1128 ubook9_1151
private theorem ubook9_1153:Covers book9_11 47 20 91 36:=
  byIndex 28 ubook9_1127 ubook9_1152
private theorem ubook9_1154:Covers book9_11 1 20 91 36:=
  byTotal 46 ubook9_1122 ubook9_1153
private theorem ubook9_1155:Covers book9_11 1 3 91 36:=
  byIndex 19 ubook9_1119 ubook9_1154
private theorem lbook9_111:LowCovers book9_11 1 2 91 19:=
  checkedLow 3111343815175133 rfl (by unfold Allows; decide)
private theorem lbook9_112:LowCovers book9_11 1 20 91 36:=
  checkedLow 10702370722815855 rfl (by unfold Allows; decide)
private theorem lbook9_113:LowCovers book9_11 1 2 91 36:=
  lowIndex 19 lbook9_111 lbook9_112
theorem book9_11_cert:Certified book9_11 ∧ LowCertified book9_11:=
  ⟨ubook9_1155,lbook9_113⟩

def book9_15:Plan:=pref 15 9 76 34 10 94559543404887154
private theorem ubook9_151:Covers book9_15 1 3 19 6:=
  checked 51 5254233304169739 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_152:Covers book9_15 1 7 19 10:=
  checked 185 3159906480507275 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_153:Covers book9_15 1 3 19 10:=
  byIndex 6 ubook9_151 ubook9_152
private theorem ubook9_154:Covers book9_15 20 3 38 10:=
  checked 182 6293964268152916 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_155:Covers book9_15 1 3 38 10:=
  byTotal 19 ubook9_153 ubook9_154
private theorem ubook9_156:Covers book9_15 1 11 38 18:=
  checked 224 19241832500066249 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_157:Covers book9_15 1 3 38 18:=
  byIndex 10 ubook9_155 ubook9_156
private theorem ubook9_158:Covers book9_15 39 3 57 10:=
  checked 221 7483555869408199 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_159:Covers book9_15 58 3 76 6:=
  checked 240 3708595862559699 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1510:Covers book9_15 58 7 76 10:=
  checked 251 8545116546097327 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1511:Covers book9_15 58 3 76 10:=
  byIndex 6 ubook9_159 ubook9_1510
private theorem ubook9_1512:Covers book9_15 39 3 76 10:=
  byTotal 57 ubook9_158 ubook9_1511
private theorem ubook9_1513:Covers book9_15 39 11 57 18:=
  checked 252 24566435736876158 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1514:Covers book9_15 58 11 76 14:=
  checked 259 15250596386729893 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1515:Covers book9_15 58 15 76 18:=
  checked 264 30618003467202525 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1516:Covers book9_15 58 11 76 18:=
  byIndex 14 ubook9_1514 ubook9_1515
private theorem ubook9_1517:Covers book9_15 39 11 76 18:=
  byTotal 57 ubook9_1513 ubook9_1516
private theorem ubook9_1518:Covers book9_15 39 3 76 18:=
  byIndex 10 ubook9_1512 ubook9_1517
private theorem ubook9_1519:Covers book9_15 1 3 76 18:=
  byTotal 38 ubook9_157 ubook9_1518
private theorem ubook9_1520:Covers book9_15 1 19 38 26:=
  checked 253 32282869229830741 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1521:Covers book9_15 1 27 38 34:=
  checked 265 53186799182815860 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1522:Covers book9_15 1 19 38 34:=
  byIndex 26 ubook9_1520 ubook9_1521
private theorem ubook9_1523:Covers book9_15 39 19 57 26:=
  checked 264 44546630828376870 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1524:Covers book9_15 58 19 76 22:=
  checked 268 42569102764823141 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1525:Covers book9_15 58 23 76 26:=
  checked 271 56584429196777803 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1526:Covers book9_15 58 19 76 26:=
  byIndex 22 ubook9_1524 ubook9_1525
private theorem ubook9_1527:Covers book9_15 39 19 76 26:=
  byTotal 57 ubook9_1523 ubook9_1526
private theorem ubook9_1528:Covers book9_15 39 27 57 34:=
  checked 271 74364281985457475 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1529:Covers book9_15 58 27 67 30:=
  checked 273 74851427724884395 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1530:Covers book9_15 68 27 76 28:=
  checked 274 69082163573173522 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1531:Covers book9_15 68 29 72 30:=
  checked 275 79329202977865216 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1532:Covers book9_15 73 29 76 29:=
  checked 275 70480079764639823 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1533:Covers book9_15 73 30 76 30:=
  checked 276 83070054617006059 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1534:Covers book9_15 73 29 76 30:=
  byIndex 29 ubook9_1532 ubook9_1533
private theorem ubook9_1535:Covers book9_15 68 29 76 30:=
  byTotal 72 ubook9_1531 ubook9_1534
private theorem ubook9_1536:Covers book9_15 68 27 76 30:=
  byIndex 28 ubook9_1530 ubook9_1535
private theorem ubook9_1537:Covers book9_15 58 27 76 30:=
  byTotal 67 ubook9_1529 ubook9_1536
private theorem ubook9_1538:Covers book9_15 58 31 67 34:=
  checked 275 84738015631819632 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1539:Covers book9_15 68 31 72 32:=
  checked 276 82606838517902316 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1540:Covers book9_15 73 31 76 31:=
  checked 276 84972627887308090 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1541:Covers book9_15 73 32 76 32:=
  checked 277 86497310166330582 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1542:Covers book9_15 73 31 76 32:=
  byIndex 31 ubook9_1540 ubook9_1541
private theorem ubook9_1543:Covers book9_15 68 31 76 32:=
  byTotal 72 ubook9_1539 ubook9_1542
private theorem ubook9_1544:Covers book9_15 68 33 72 34:=
  checked 277 89784281276382722 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1545:Covers book9_15 73 33 76 33:=
  checked 277 88391667911476386 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1546:Covers book9_15 73 34 76 34:=
  checked 277 94408930624417556 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_1547:Covers book9_15 73 33 76 34:=
  byIndex 33 ubook9_1545 ubook9_1546
private theorem ubook9_1548:Covers book9_15 68 33 76 34:=
  byTotal 72 ubook9_1544 ubook9_1547
private theorem ubook9_1549:Covers book9_15 68 31 76 34:=
  byIndex 32 ubook9_1543 ubook9_1548
private theorem ubook9_1550:Covers book9_15 58 31 76 34:=
  byTotal 67 ubook9_1538 ubook9_1549
private theorem ubook9_1551:Covers book9_15 58 27 76 34:=
  byIndex 30 ubook9_1537 ubook9_1550
private theorem ubook9_1552:Covers book9_15 39 27 76 34:=
  byTotal 57 ubook9_1528 ubook9_1551
private theorem ubook9_1553:Covers book9_15 39 19 76 34:=
  byIndex 26 ubook9_1527 ubook9_1552
private theorem ubook9_1554:Covers book9_15 1 19 76 34:=
  byTotal 38 ubook9_1522 ubook9_1553
private theorem ubook9_1555:Covers book9_15 1 3 76 34:=
  byIndex 18 ubook9_1519 ubook9_1554
private theorem lbook9_151:LowCovers book9_15 1 2 76 18:=
  checkedLow 2280616781832153 rfl (by unfold Allows; decide)
private theorem lbook9_152:LowCovers book9_15 1 19 76 34:=
  checkedLow 7695896699182985 rfl (by unfold Allows; decide)
private theorem lbook9_153:LowCovers book9_15 1 2 76 34:=
  lowIndex 18 lbook9_151 lbook9_152
theorem book9_15_cert:Certified book9_15 ∧ LowCertified book9_15:=
  ⟨ubook9_1555,lbook9_153⟩

def book9_20:Plan:=pref 20 9 49 34 10 61168156181650094
private theorem ubook9_201:Covers book9_20 1 3 13 10:=
  checked 138 3026327305252897 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_202:Covers book9_20 14 3 25 10:=
  checked 207 3581504293989550 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_203:Covers book9_20 1 3 25 10:=
  byTotal 13 ubook9_201 ubook9_202
private theorem ubook9_204:Covers book9_20 1 11 25 18:=
  checked 249 11330453724145387 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_205:Covers book9_20 1 3 25 18:=
  byIndex 10 ubook9_203 ubook9_204
private theorem ubook9_206:Covers book9_20 26 3 37 10:=
  checked 232 4595254487784629 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_207:Covers book9_20 38 3 49 6:=
  checked 246 2319264091679035 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_208:Covers book9_20 38 7 49 10:=
  checked 259 5309833947089401 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_209:Covers book9_20 38 3 49 10:=
  byIndex 6 ubook9_207 ubook9_208
private theorem ubook9_2010:Covers book9_20 26 3 49 10:=
  byTotal 37 ubook9_206 ubook9_209
private theorem ubook9_2011:Covers book9_20 26 11 37 18:=
  checked 262 15361534608701589 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2012:Covers book9_20 38 11 49 18:=
  checked 266 19700244031661288 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2013:Covers book9_20 26 11 49 18:=
  byTotal 37 ubook9_2011 ubook9_2012
private theorem ubook9_2014:Covers book9_20 26 3 49 18:=
  byIndex 10 ubook9_2010 ubook9_2013
private theorem ubook9_2015:Covers book9_20 1 3 49 18:=
  byTotal 25 ubook9_205 ubook9_2014
private theorem ubook9_2016:Covers book9_20 1 19 25 26:=
  checked 267 21447487625789441 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2017:Covers book9_20 1 27 25 34:=
  checked 275 41815177846796951 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2018:Covers book9_20 1 19 25 34:=
  byIndex 26 ubook9_2016 ubook9_2017
private theorem ubook9_2019:Covers book9_20 26 19 37 26:=
  checked 273 28161029081292001 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2020:Covers book9_20 38 19 49 22:=
  checked 274 26958258293245679 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2021:Covers book9_20 38 23 49 26:=
  checked 277 35911899261507785 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2022:Covers book9_20 38 19 49 26:=
  byIndex 22 ubook9_2020 ubook9_2021
private theorem ubook9_2023:Covers book9_20 26 19 49 26:=
  byTotal 37 ubook9_2019 ubook9_2022
private theorem ubook9_2024:Covers book9_20 26 27 37 34:=
  checked 278 47708380284327365 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2025:Covers book9_20 38 27 43 30:=
  checked 279 47563775207204697 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2026:Covers book9_20 44 27 49 28:=
  checked 279 44119604509428632 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2027:Covers book9_20 44 29 46 30:=
  checked 280 50367318850226130 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2028:Covers book9_20 47 29 49 29:=
  checked 280 45017915220508244 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2029:Covers book9_20 47 30 49 30:=
  checked 281 53146007172569484 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2030:Covers book9_20 47 29 49 30:=
  byIndex 29 ubook9_2028 ubook9_2029
private theorem ubook9_2031:Covers book9_20 44 29 49 30:=
  byTotal 46 ubook9_2027 ubook9_2030
private theorem ubook9_2032:Covers book9_20 44 27 49 30:=
  byIndex 28 ubook9_2026 ubook9_2031
private theorem ubook9_2033:Covers book9_20 38 27 49 30:=
  byTotal 43 ubook9_2025 ubook9_2032
private theorem ubook9_2034:Covers book9_20 38 31 43 34:=
  checked 280 54137884972696460 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2035:Covers book9_20 44 31 49 32:=
  checked 281 55594161476071461 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2036:Covers book9_20 44 33 46 34:=
  checked 281 57309956332588826 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2037:Covers book9_20 47 33 49 33:=
  checked 281 56818238627822450 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2038:Covers book9_20 47 34 49 34:=
  checked 282 60453981645455267 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2039:Covers book9_20 47 33 49 34:=
  byIndex 33 ubook9_2037 ubook9_2038
private theorem ubook9_2040:Covers book9_20 44 33 49 34:=
  byTotal 46 ubook9_2036 ubook9_2039
private theorem ubook9_2041:Covers book9_20 44 31 49 34:=
  byIndex 32 ubook9_2035 ubook9_2040
private theorem ubook9_2042:Covers book9_20 38 31 49 34:=
  byTotal 43 ubook9_2034 ubook9_2041
private theorem ubook9_2043:Covers book9_20 38 27 49 34:=
  byIndex 30 ubook9_2033 ubook9_2042
private theorem ubook9_2044:Covers book9_20 26 27 49 34:=
  byTotal 37 ubook9_2024 ubook9_2043
private theorem ubook9_2045:Covers book9_20 26 19 49 34:=
  byIndex 26 ubook9_2023 ubook9_2044
private theorem ubook9_2046:Covers book9_20 1 19 49 34:=
  byTotal 25 ubook9_2018 ubook9_2045
private theorem ubook9_2047:Covers book9_20 1 3 49 34:=
  byIndex 18 ubook9_2015 ubook9_2046
private theorem lbook9_201:LowCovers book9_20 1 2 49 18:=
  checkedLow 1369079390504916 rfl (by unfold Allows; decide)
private theorem lbook9_202:LowCovers book9_20 1 19 49 34:=
  checkedLow 4206294303499700 rfl (by unfold Allows; decide)
private theorem lbook9_203:LowCovers book9_20 1 2 49 34:=
  lowIndex 18 lbook9_201 lbook9_202
theorem book9_20_cert:Certified book9_20 ∧ LowCertified book9_20:=
  ⟨ubook9_2047,lbook9_203⟩

def book9_25:Plan:=pref 25 9 67 24 7 37891751109895761
private theorem ubook9_251:Covers book9_25 1 3 17 13:=
  checked 225 3938623009701523 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_252:Covers book9_25 18 3 34 8:=
  checked 260 1824588041926015 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_253:Covers book9_25 18 9 22 10:=
  checked 276 2210214210991946 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_254:Covers book9_25 18 11 22 11:=
  checked 278 2339649081654642 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_255:Covers book9_25 18 9 22 11:=
  byIndex 10 ubook9_253 ubook9_254
private theorem ubook9_256:Covers book9_25 23 9 26 10:=
  checked 277 2594058646060025 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_257:Covers book9_25 23 11 26 11:=
  checked 279 2746388129369040 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_258:Covers book9_25 23 9 26 11:=
  byIndex 10 ubook9_256 ubook9_257
private theorem ubook9_259:Covers book9_25 18 9 26 11:=
  byTotal 22 ubook9_255 ubook9_258
private theorem ubook9_2510:Covers book9_25 18 12 26 13:=
  checked 279 4557432978928220 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2511:Covers book9_25 18 9 26 13:=
  byIndex 11 ubook9_259 ubook9_2510
private theorem ubook9_2512:Covers book9_25 27 9 30 10:=
  checked 278 2974500225559519 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2513:Covers book9_25 27 11 30 11:=
  checked 280 3149541788743971 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2514:Covers book9_25 27 9 30 11:=
  byIndex 10 ubook9_2512 ubook9_2513
private theorem ubook9_2515:Covers book9_25 31 9 34 10:=
  checked 279 3351575937050954 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2516:Covers book9_25 31 11 34 11:=
  checked 280 3564890363610637 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2517:Covers book9_25 31 9 34 11:=
  byIndex 10 ubook9_2515 ubook9_2516
private theorem ubook9_2518:Covers book9_25 27 9 34 11:=
  byTotal 30 ubook9_2514 ubook9_2517
private theorem ubook9_2519:Covers book9_25 27 12 34 13:=
  checked 281 5868106010125725 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2520:Covers book9_25 27 9 34 13:=
  byIndex 11 ubook9_2518 ubook9_2519
private theorem ubook9_2521:Covers book9_25 18 9 34 13:=
  byTotal 26 ubook9_2511 ubook9_2520
private theorem ubook9_2522:Covers book9_25 18 3 34 13:=
  byIndex 8 ubook9_252 ubook9_2521
private theorem ubook9_2523:Covers book9_25 1 3 34 13:=
  byTotal 17 ubook9_251 ubook9_2522
private theorem ubook9_2524:Covers book9_25 1 14 34 24:=
  checked 278 19542421952644803 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2525:Covers book9_25 1 3 34 24:=
  byIndex 13 ubook9_2523 ubook9_2524
private theorem ubook9_2526:Covers book9_25 35 3 51 8:=
  checked 271 2604815476926437 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2527:Covers book9_25 35 9 39 10:=
  checked 279 3839446333457705 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2528:Covers book9_25 35 11 39 11:=
  checked 281 4066062950664231 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2529:Covers book9_25 35 9 39 11:=
  byIndex 10 ubook9_2527 ubook9_2528
private theorem ubook9_2530:Covers book9_25 40 9 43 10:=
  checked 280 4211052086510043 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2531:Covers book9_25 40 11 43 11:=
  checked 282 4459906116720594 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2532:Covers book9_25 40 9 43 11:=
  byIndex 10 ubook9_2530 ubook9_2531
private theorem ubook9_2533:Covers book9_25 35 9 43 11:=
  byTotal 39 ubook9_2529 ubook9_2532
private theorem ubook9_2534:Covers book9_25 35 12 43 13:=
  checked 282 7355590844258208 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2535:Covers book9_25 35 9 43 13:=
  byIndex 11 ubook9_2533 ubook9_2534
private theorem ubook9_2536:Covers book9_25 44 9 47 10:=
  checked 281 4579379753528822 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2537:Covers book9_25 44 11 47 11:=
  checked 282 4871633287915800 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2538:Covers book9_25 44 9 47 11:=
  byIndex 10 ubook9_2536 ubook9_2537
private theorem ubook9_2539:Covers book9_25 48 9 51 10:=
  checked 281 4966263520130929 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2540:Covers book9_25 48 11 51 11:=
  checked 283 5260230292489256 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2541:Covers book9_25 48 9 51 11:=
  byIndex 10 ubook9_2539 ubook9_2540
private theorem ubook9_2542:Covers book9_25 44 9 51 11:=
  byTotal 47 ubook9_2538 ubook9_2541
private theorem ubook9_2543:Covers book9_25 44 12 51 13:=
  checked 283 8662669082910777 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2544:Covers book9_25 44 9 51 13:=
  byIndex 11 ubook9_2542 ubook9_2543
private theorem ubook9_2545:Covers book9_25 35 9 51 13:=
  byTotal 43 ubook9_2535 ubook9_2544
private theorem ubook9_2546:Covers book9_25 35 3 51 13:=
  byIndex 8 ubook9_2526 ubook9_2545
private theorem ubook9_2547:Covers book9_25 52 3 67 8:=
  checked 277 3333207156133061 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2548:Covers book9_25 52 9 55 10:=
  checked 282 5329660421137245 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2549:Covers book9_25 52 11 55 11:=
  checked 283 5670166162225544 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2550:Covers book9_25 52 9 55 11:=
  byIndex 10 ubook9_2548 ubook9_2549
private theorem ubook9_2551:Covers book9_25 56 9 59 10:=
  checked 282 5714856259523529 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2552:Covers book9_25 56 11 59 11:=
  checked 283 6080102031961831 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2553:Covers book9_25 56 9 59 11:=
  byIndex 10 ubook9_2551 ubook9_2552
private theorem ubook9_2554:Covers book9_25 52 9 59 11:=
  byTotal 55 ubook9_2550 ubook9_2553
private theorem ubook9_2555:Covers book9_25 52 12 59 13:=
  checked 283 10002053226351573 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2556:Covers book9_25 52 9 59 13:=
  byIndex 11 ubook9_2554 ubook9_2555
private theorem ubook9_2557:Covers book9_25 60 9 63 10:=
  checked 283 6073381252468287 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2558:Covers book9_25 60 11 63 11:=
  checked 284 6461736706649780 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2559:Covers book9_25 60 9 63 11:=
  byIndex 10 ubook9_2557 ubook9_2558
private theorem ubook9_2560:Covers book9_25 64 9 67 10:=
  checked 283 6456901219268862 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2561:Covers book9_25 64 11 67 11:=
  checked 284 6869894024403725 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2562:Covers book9_25 64 9 67 11:=
  byIndex 10 ubook9_2560 ubook9_2561
private theorem ubook9_2563:Covers book9_25 60 9 67 11:=
  byTotal 63 ubook9_2559 ubook9_2562
private theorem ubook9_2564:Covers book9_25 60 12 67 13:=
  checked 284 11291928202791841 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2565:Covers book9_25 60 9 67 13:=
  byIndex 11 ubook9_2563 ubook9_2564
private theorem ubook9_2566:Covers book9_25 52 9 67 13:=
  byTotal 59 ubook9_2556 ubook9_2565
private theorem ubook9_2567:Covers book9_25 52 3 67 13:=
  byIndex 8 ubook9_2547 ubook9_2566
private theorem ubook9_2568:Covers book9_25 35 3 67 13:=
  byTotal 51 ubook9_2546 ubook9_2567
private theorem ubook9_2569:Covers book9_25 35 14 51 19:=
  checked 283 19427387694767576 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2570:Covers book9_25 35 20 51 24:=
  checked 285 27902876517903867 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2571:Covers book9_25 35 14 51 24:=
  byIndex 19 ubook9_2569 ubook9_2570
private theorem ubook9_2572:Covers book9_25 52 14 67 16:=
  checked 284 17553396115070201 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2573:Covers book9_25 52 17 67 19:=
  checked 285 25125359746705394 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2574:Covers book9_25 52 14 67 19:=
  byIndex 16 ubook9_2572 ubook9_2573
private theorem ubook9_2575:Covers book9_25 52 20 59 22:=
  checked 286 30105733001721763 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2576:Covers book9_25 52 23 59 24:=
  checked 287 31840435707104748 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2577:Covers book9_25 52 20 59 24:=
  byIndex 22 ubook9_2575 ubook9_2576
private theorem ubook9_2578:Covers book9_25 60 20 63 21:=
  checked 286 31085687830042336 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2579:Covers book9_25 60 22 63 22:=
  checked 287 31943921492750824 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2580:Covers book9_25 60 20 63 22:=
  byIndex 21 ubook9_2578 ubook9_2579
private theorem ubook9_2581:Covers book9_25 64 20 67 20:=
  checked 287 25803059275574863 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2582:Covers book9_25 64 21 67 21:=
  checked 287 32859151179860830 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2583:Covers book9_25 64 20 67 21:=
  byIndex 20 ubook9_2581 ubook9_2582
private theorem ubook9_2584:Covers book9_25 64 22 67 22:=
  checked 287 33913209804361293 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2585:Covers book9_25 64 20 67 22:=
  byIndex 21 ubook9_2583 ubook9_2584
private theorem ubook9_2586:Covers book9_25 60 20 67 22:=
  byTotal 63 ubook9_2580 ubook9_2585
private theorem ubook9_2587:Covers book9_25 60 23 67 24:=
  checked 287 36021327053362219 rfl (by decide) (by unfold Allows; decide)
private theorem ubook9_2588:Covers book9_25 60 20 67 24:=
  byIndex 22 ubook9_2586 ubook9_2587
private theorem ubook9_2589:Covers book9_25 52 20 67 24:=
  byTotal 59 ubook9_2577 ubook9_2588
private theorem ubook9_2590:Covers book9_25 52 14 67 24:=
  byIndex 19 ubook9_2574 ubook9_2589
private theorem ubook9_2591:Covers book9_25 35 14 67 24:=
  byTotal 51 ubook9_2571 ubook9_2590
private theorem ubook9_2592:Covers book9_25 35 3 67 24:=
  byIndex 13 ubook9_2568 ubook9_2591
private theorem ubook9_2593:Covers book9_25 1 3 67 24:=
  byTotal 34 ubook9_2525 ubook9_2592
private theorem lbook9_251:LowCovers book9_25 1 2 67 13:=
  checkedLow 1012685569466942 rfl (by unfold Allows; decide)
private theorem lbook9_252:LowCovers book9_25 1 14 67 24:=
  checkedLow 3462390594538695 rfl (by unfold Allows; decide)
private theorem lbook9_253:LowCovers book9_25 1 2 67 24:=
  lowIndex 13 lbook9_251 lbook9_252
theorem book9_25_cert:Certified book9_25 ∧ LowCertified book9_25:=
  ⟨ubook9_2593,lbook9_253⟩


end
end Koala6979.Proof08
