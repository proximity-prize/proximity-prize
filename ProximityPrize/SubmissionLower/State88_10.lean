import ProximityPrize.SubmissionLower.Proof08Tables
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Koala6979.Proof08
noncomputable section
def book10_6:Plan:=pref 6 10 102 36 10 145672776810032887
private theorem ubook10_61:Covers book10_6 1 3 13 5:=
  checked 14 4467621427269709 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_62:Covers book10_6 1 6 13 7:=
  checked 122 1555533214602543 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_63:Covers book10_6 1 3 13 7:=
  byIndex 5 ubook10_61 ubook10_62
private theorem ubook10_64:Covers book10_6 1 8 13 11:=
  checked 163 2770320947342126 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_65:Covers book10_6 1 3 13 11:=
  byIndex 7 ubook10_63 ubook10_64
private theorem ubook10_66:Covers book10_6 14 3 26 11:=
  checked 110 8166984696989091 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_67:Covers book10_6 1 3 26 11:=
  byTotal 13 ubook10_65 ubook10_66
private theorem ubook10_68:Covers book10_6 1 12 26 19:=
  checked 204 16035005765361827 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_69:Covers book10_6 1 3 26 19:=
  byIndex 11 ubook10_67 ubook10_68
private theorem ubook10_610:Covers book10_6 27 3 51 11:=
  checked 166 9929458921475822 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_611:Covers book10_6 27 12 51 19:=
  checked 230 25683018372757674 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_612:Covers book10_6 27 3 51 19:=
  byIndex 11 ubook10_610 ubook10_611
private theorem ubook10_613:Covers book10_6 1 3 51 19:=
  byTotal 26 ubook10_69 ubook10_612
private theorem ubook10_614:Covers book10_6 1 20 26 36:=
  checked 238 63528130793977317 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_615:Covers book10_6 27 20 51 28:=
  checked 249 54357562423556492 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_616:Covers book10_6 27 29 51 36:=
  checked 259 82710771424549724 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_617:Covers book10_6 27 20 51 36:=
  byIndex 28 ubook10_615 ubook10_616
private theorem ubook10_618:Covers book10_6 1 20 51 36:=
  byTotal 26 ubook10_614 ubook10_617
private theorem ubook10_619:Covers book10_6 1 3 51 36:=
  byIndex 19 ubook10_613 ubook10_618
private theorem ubook10_620:Covers book10_6 52 3 77 11:=
  checked 212 11196903176133449 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_621:Covers book10_6 52 12 77 19:=
  checked 243 35433105396903731 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_622:Covers book10_6 52 3 77 19:=
  byIndex 11 ubook10_620 ubook10_621
private theorem ubook10_623:Covers book10_6 78 3 102 7:=
  checked 234 5606314299971071 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_624:Covers book10_6 78 8 102 11:=
  checked 246 12356167615595733 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_625:Covers book10_6 78 3 102 11:=
  byIndex 7 ubook10_623 ubook10_624
private theorem ubook10_626:Covers book10_6 78 12 102 19:=
  checked 252 44365924846793511 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_627:Covers book10_6 78 3 102 19:=
  byIndex 11 ubook10_625 ubook10_626
private theorem ubook10_628:Covers book10_6 52 3 102 19:=
  byTotal 77 ubook10_622 ubook10_627
private theorem ubook10_629:Covers book10_6 52 20 77 28:=
  checked 255 76656045265289201 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_630:Covers book10_6 52 29 77 36:=
  checked 263 116651058232984858 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_631:Covers book10_6 52 20 77 36:=
  byIndex 28 ubook10_629 ubook10_630
private theorem ubook10_632:Covers book10_6 78 20 102 24:=
  checked 260 74343970479445784 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_633:Covers book10_6 78 25 102 28:=
  checked 264 95467042066628781 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_634:Covers book10_6 78 20 102 28:=
  byIndex 24 ubook10_632 ubook10_633
private theorem ubook10_635:Covers book10_6 78 29 90 32:=
  checked 266 106957586308622885 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_636:Covers book10_6 78 33 90 36:=
  checked 268 131369218025788238 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_637:Covers book10_6 78 29 90 36:=
  byIndex 32 ubook10_635 ubook10_636
private theorem ubook10_638:Covers book10_6 91 29 96 32:=
  checked 268 112496653286020251 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_639:Covers book10_6 97 29 102 30:=
  checked 268 113761202194278820 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_640:Covers book10_6 97 31 102 32:=
  checked 269 118457435390233618 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_641:Covers book10_6 97 29 102 32:=
  byIndex 30 ubook10_639 ubook10_640
private theorem ubook10_642:Covers book10_6 91 29 102 32:=
  byTotal 96 ubook10_638 ubook10_641
private theorem ubook10_643:Covers book10_6 91 33 96 34:=
  checked 269 122287354643671033 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_644:Covers book10_6 91 35 96 36:=
  checked 270 138113500778388597 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_645:Covers book10_6 91 33 96 36:=
  byIndex 34 ubook10_643 ubook10_644
private theorem ubook10_646:Covers book10_6 97 33 102 34:=
  checked 270 128744790395201154 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_647:Covers book10_6 97 35 99 36:=
  checked 271 141437852043135538 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_648:Covers book10_6 100 35 102 35:=
  checked 271 136637147347987068 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_649:Covers book10_6 100 36 102 36:=
  checked 271 145371150786978200 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_650:Covers book10_6 100 35 102 36:=
  byIndex 35 ubook10_648 ubook10_649
private theorem ubook10_651:Covers book10_6 97 35 102 36:=
  byTotal 99 ubook10_647 ubook10_650
private theorem ubook10_652:Covers book10_6 97 33 102 36:=
  byIndex 34 ubook10_646 ubook10_651
private theorem ubook10_653:Covers book10_6 91 33 102 36:=
  byTotal 96 ubook10_645 ubook10_652
private theorem ubook10_654:Covers book10_6 91 29 102 36:=
  byIndex 32 ubook10_642 ubook10_653
private theorem ubook10_655:Covers book10_6 78 29 102 36:=
  byTotal 90 ubook10_637 ubook10_654
private theorem ubook10_656:Covers book10_6 78 20 102 36:=
  byIndex 28 ubook10_634 ubook10_655
private theorem ubook10_657:Covers book10_6 52 20 102 36:=
  byTotal 77 ubook10_631 ubook10_656
private theorem ubook10_658:Covers book10_6 52 3 102 36:=
  byIndex 19 ubook10_628 ubook10_657
private theorem ubook10_659:Covers book10_6 1 3 102 36:=
  byTotal 51 ubook10_619 ubook10_658
private theorem lbook10_61:LowCovers book10_6 1 2 102 19:=
  checkedLow 3528456156515278 rfl (by unfold Allows; decide)
private theorem lbook10_62:LowCovers book10_6 1 20 102 36:=
  checkedLow 12303110737737738 rfl (by unfold Allows; decide)
private theorem lbook10_63:LowCovers book10_6 1 2 102 36:=
  lowIndex 19 lbook10_61 lbook10_62
theorem book10_6_cert:Certified book10_6 ∧ LowCertified book10_6:=
  ⟨ubook10_659,lbook10_63⟩

def book10_8:Plan:=pref 8 10 95 34 10 119593709851063758
private theorem ubook10_81:Covers book10_8 1 3 6 6:=
  checked 14 10228869173986865 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_82:Covers book10_8 7 3 12 6:=
  checked 78 2110497406718031 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_83:Covers book10_8 1 3 12 6:=
  byTotal 6 ubook10_81 ubook10_82
private theorem ubook10_84:Covers book10_8 1 7 12 10:=
  checked 161 2465950138462697 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_85:Covers book10_8 1 3 12 10:=
  byIndex 6 ubook10_83 ubook10_84
private theorem ubook10_86:Covers book10_8 13 3 24 10:=
  checked 124 6193867778088462 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_87:Covers book10_8 1 3 24 10:=
  byTotal 12 ubook10_85 ubook10_86
private theorem ubook10_88:Covers book10_8 1 11 24 18:=
  checked 207 14063608642179905 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_89:Covers book10_8 1 3 24 18:=
  byIndex 10 ubook10_87 ubook10_88
private theorem ubook10_810:Covers book10_8 25 3 48 10:=
  checked 174 8285004079927685 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_811:Covers book10_8 25 11 48 18:=
  checked 232 23054728950310245 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_812:Covers book10_8 25 3 48 18:=
  byIndex 10 ubook10_810 ubook10_811
private theorem ubook10_813:Covers book10_8 1 3 48 18:=
  byTotal 24 ubook10_89 ubook10_812
private theorem ubook10_814:Covers book10_8 1 19 24 34:=
  checked 241 51640800630972712 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_815:Covers book10_8 25 19 48 26:=
  checked 251 40726090013216644 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_816:Covers book10_8 25 27 48 34:=
  checked 261 67806452083717547 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_817:Covers book10_8 25 19 48 34:=
  byIndex 26 ubook10_815 ubook10_816
private theorem ubook10_818:Covers book10_8 1 19 48 34:=
  byTotal 24 ubook10_814 ubook10_817
private theorem ubook10_819:Covers book10_8 1 3 48 34:=
  byIndex 18 ubook10_813 ubook10_818
private theorem ubook10_820:Covers book10_8 49 3 72 10:=
  checked 217 9527171493486769 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_821:Covers book10_8 49 11 72 18:=
  checked 245 31626558570864526 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_822:Covers book10_8 49 3 72 18:=
  byIndex 10 ubook10_820 ubook10_821
private theorem ubook10_823:Covers book10_8 73 3 84 10:=
  checked 237 9976824322500956 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_824:Covers book10_8 85 3 95 6:=
  checked 243 4492080589051217 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_825:Covers book10_8 85 7 95 10:=
  checked 251 10504312592400140 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_826:Covers book10_8 85 3 95 10:=
  byIndex 6 ubook10_824 ubook10_825
private theorem ubook10_827:Covers book10_8 73 3 95 10:=
  byTotal 84 ubook10_823 ubook10_826
private theorem ubook10_828:Covers book10_8 73 11 84 18:=
  checked 253 35241234778649167 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_829:Covers book10_8 85 11 95 14:=
  checked 256 19014870757582789 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_830:Covers book10_8 85 15 95 18:=
  checked 261 38181591356475494 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_831:Covers book10_8 85 11 95 18:=
  byIndex 14 ubook10_829 ubook10_830
private theorem ubook10_832:Covers book10_8 73 11 95 18:=
  byTotal 84 ubook10_828 ubook10_831
private theorem ubook10_833:Covers book10_8 73 3 95 18:=
  byIndex 10 ubook10_827 ubook10_832
private theorem ubook10_834:Covers book10_8 49 3 95 18:=
  byTotal 72 ubook10_822 ubook10_833
private theorem ubook10_835:Covers book10_8 49 19 72 26:=
  checked 257 57309276133431641 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_836:Covers book10_8 49 27 60 34:=
  checked 264 81310293382516493 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_837:Covers book10_8 61 27 72 34:=
  checked 266 94854394066188314 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_838:Covers book10_8 49 27 72 34:=
  byTotal 60 ubook10_836 ubook10_837
private theorem ubook10_839:Covers book10_8 49 19 72 34:=
  byIndex 26 ubook10_835 ubook10_838
private theorem ubook10_840:Covers book10_8 73 19 84 26:=
  checked 262 64644153546247755 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_841:Covers book10_8 85 19 95 22:=
  checked 264 53341161962643022 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_842:Covers book10_8 85 23 95 26:=
  checked 266 71246802945655513 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_843:Covers book10_8 85 19 95 26:=
  byIndex 22 ubook10_841 ubook10_842
private theorem ubook10_844:Covers book10_8 73 19 95 26:=
  byTotal 84 ubook10_840 ubook10_843
private theorem ubook10_845:Covers book10_8 73 27 78 30:=
  checked 267 88831616420476800 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_846:Covers book10_8 79 27 84 30:=
  checked 268 94651301855079644 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_847:Covers book10_8 73 27 84 30:=
  byTotal 78 ubook10_845 ubook10_846
private theorem ubook10_848:Covers book10_8 73 31 84 34:=
  checked 269 107663307237286997 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_849:Covers book10_8 73 27 84 34:=
  byIndex 30 ubook10_847 ubook10_848
private theorem ubook10_850:Covers book10_8 85 27 90 28:=
  checked 269 82713609116267405 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_851:Covers book10_8 85 29 90 30:=
  checked 269 100416349029813391 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_852:Covers book10_8 85 27 90 30:=
  byIndex 28 ubook10_850 ubook10_851
private theorem ubook10_853:Covers book10_8 91 27 95 28:=
  checked 269 86993038566945285 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_854:Covers book10_8 91 29 93 29:=
  checked 270 87007389327727603 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_855:Covers book10_8 91 30 93 30:=
  checked 270 103048146897807318 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_856:Covers book10_8 91 29 93 30:=
  byIndex 29 ubook10_854 ubook10_855
private theorem ubook10_857:Covers book10_8 94 29 95 29:=
  checked 270 88752299223199427 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_858:Covers book10_8 94 30 95 30:=
  checked 271 104633273125828879 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_859:Covers book10_8 94 29 95 30:=
  byIndex 29 ubook10_857 ubook10_858
private theorem ubook10_860:Covers book10_8 91 29 95 30:=
  byTotal 93 ubook10_856 ubook10_859
private theorem ubook10_861:Covers book10_8 91 27 95 30:=
  byIndex 28 ubook10_853 ubook10_860
private theorem ubook10_862:Covers book10_8 85 27 95 30:=
  byTotal 90 ubook10_852 ubook10_861
private theorem ubook10_863:Covers book10_8 85 31 90 32:=
  checked 270 104572582923739993 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_864:Covers book10_8 85 33 90 34:=
  checked 271 113679701928251889 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_865:Covers book10_8 85 31 90 34:=
  byIndex 32 ubook10_863 ubook10_864
private theorem ubook10_866:Covers book10_8 91 31 93 32:=
  checked 271 107309680415878982 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_867:Covers book10_8 94 31 95 31:=
  checked 271 107038544290803400 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_868:Covers book10_8 94 32 95 32:=
  checked 271 109443815455777921 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_869:Covers book10_8 94 31 95 32:=
  byIndex 31 ubook10_867 ubook10_868
private theorem ubook10_870:Covers book10_8 91 31 95 32:=
  byTotal 93 ubook10_866 ubook10_869
private theorem ubook10_871:Covers book10_8 91 33 93 33:=
  checked 271 109669550074480961 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_872:Covers book10_8 91 34 93 34:=
  checked 272 116645305997053253 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_873:Covers book10_8 91 33 93 34:=
  byIndex 33 ubook10_871 ubook10_872
private theorem ubook10_874:Covers book10_8 94 33 95 33:=
  checked 272 111353426337002549 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_875:Covers book10_8 94 34 95 34:=
  checked 272 118957186473589854 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_876:Covers book10_8 94 33 95 34:=
  byIndex 33 ubook10_874 ubook10_875
private theorem ubook10_877:Covers book10_8 91 33 95 34:=
  byTotal 93 ubook10_873 ubook10_876
private theorem ubook10_878:Covers book10_8 91 31 95 34:=
  byIndex 32 ubook10_870 ubook10_877
private theorem ubook10_879:Covers book10_8 85 31 95 34:=
  byTotal 90 ubook10_865 ubook10_878
private theorem ubook10_880:Covers book10_8 85 27 95 34:=
  byIndex 30 ubook10_862 ubook10_879
private theorem ubook10_881:Covers book10_8 73 27 95 34:=
  byTotal 84 ubook10_849 ubook10_880
private theorem ubook10_882:Covers book10_8 73 19 95 34:=
  byIndex 26 ubook10_844 ubook10_881
private theorem ubook10_883:Covers book10_8 49 19 95 34:=
  byTotal 72 ubook10_839 ubook10_882
private theorem ubook10_884:Covers book10_8 49 3 95 34:=
  byIndex 18 ubook10_834 ubook10_883
private theorem ubook10_885:Covers book10_8 1 3 95 34:=
  byTotal 48 ubook10_819 ubook10_884
private theorem lbook10_81:LowCovers book10_8 1 2 95 18:=
  checkedLow 2922069020173542 rfl (by unfold Allows; decide)
private theorem lbook10_82:LowCovers book10_8 1 19 95 34:=
  checkedLow 10151542829478630 rfl (by unfold Allows; decide)
private theorem lbook10_83:LowCovers book10_8 1 2 95 34:=
  lowIndex 18 lbook10_81 lbook10_82
theorem book10_8_cert:Certified book10_8 ∧ LowCertified book10_8:=
  ⟨ubook10_885,lbook10_83⟩

def book10_12:Plan:=pref 12 10 75 34 10 94395876515052322
private theorem ubook10_121:Covers book10_12 1 3 19 6:=
  checked 68 3834042272801762 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_122:Covers book10_12 1 7 19 10:=
  checked 191 3040164614809899 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_123:Covers book10_12 1 3 19 10:=
  byIndex 6 ubook10_121 ubook10_122
private theorem ubook10_124:Covers book10_12 20 3 38 10:=
  checked 188 6016087829566293 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_125:Covers book10_12 1 3 38 10:=
  byTotal 19 ubook10_123 ubook10_124
private theorem ubook10_126:Covers book10_12 1 11 38 18:=
  checked 226 18976120052071013 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_127:Covers book10_12 1 3 38 18:=
  byIndex 10 ubook10_125 ubook10_126
private theorem ubook10_128:Covers book10_12 39 3 57 10:=
  checked 224 7274673223529067 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_129:Covers book10_12 58 3 75 6:=
  checked 241 3582425798734201 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1210:Covers book10_12 58 7 75 10:=
  checked 252 8261896365093474 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1211:Covers book10_12 58 3 75 10:=
  byIndex 6 ubook10_129 ubook10_1210
private theorem ubook10_1212:Covers book10_12 39 3 75 10:=
  byTotal 57 ubook10_128 ubook10_1211
private theorem ubook10_1213:Covers book10_12 39 11 57 18:=
  checked 252 24340562738364040 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1214:Covers book10_12 58 11 75 14:=
  checked 258 14902966036157976 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1215:Covers book10_12 58 15 75 18:=
  checked 263 29991849655643303 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1216:Covers book10_12 58 11 75 18:=
  byIndex 14 ubook10_1214 ubook10_1215
private theorem ubook10_1217:Covers book10_12 39 11 75 18:=
  byTotal 57 ubook10_1213 ubook10_1216
private theorem ubook10_1218:Covers book10_12 39 3 75 18:=
  byIndex 10 ubook10_1212 ubook10_1217
private theorem ubook10_1219:Covers book10_12 1 3 75 18:=
  byTotal 38 ubook10_127 ubook10_1218
private theorem ubook10_1220:Covers book10_12 1 19 38 26:=
  checked 253 32321531481492971 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1221:Covers book10_12 1 27 38 34:=
  checked 264 53797771544588987 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1222:Covers book10_12 1 19 38 34:=
  byIndex 26 ubook10_1220 ubook10_1221
private theorem ubook10_1223:Covers book10_12 39 19 57 26:=
  checked 263 44491077216341914 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1224:Covers book10_12 58 19 75 22:=
  checked 266 41948482835880774 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1225:Covers book10_12 58 23 75 26:=
  checked 269 55839717456106550 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1226:Covers book10_12 58 19 75 26:=
  byIndex 22 ubook10_1224 ubook10_1225
private theorem ubook10_1227:Covers book10_12 39 19 75 26:=
  byTotal 57 ubook10_1223 ubook10_1226
private theorem ubook10_1228:Covers book10_12 39 27 57 34:=
  checked 269 74899003353278578 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1229:Covers book10_12 58 27 66 30:=
  checked 271 74079379516138732 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1230:Covers book10_12 67 27 75 28:=
  checked 272 68251582823719448 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1231:Covers book10_12 67 29 71 30:=
  checked 273 78486961117198821 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1232:Covers book10_12 72 29 75 29:=
  checked 273 69638848918533349 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1233:Covers book10_12 72 30 75 30:=
  checked 274 82171220686883099 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1234:Covers book10_12 72 29 75 30:=
  byIndex 29 ubook10_1232 ubook10_1233
private theorem ubook10_1235:Covers book10_12 67 29 75 30:=
  byTotal 71 ubook10_1231 ubook10_1234
private theorem ubook10_1236:Covers book10_12 67 27 75 30:=
  byIndex 28 ubook10_1230 ubook10_1235
private theorem ubook10_1237:Covers book10_12 58 27 75 30:=
  byTotal 66 ubook10_1229 ubook10_1236
private theorem ubook10_1238:Covers book10_12 58 31 66 34:=
  checked 273 83944204882734981 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1239:Covers book10_12 67 31 75 32:=
  checked 274 85962176159897005 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1240:Covers book10_12 67 33 71 34:=
  checked 274 89302294916763166 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1241:Covers book10_12 72 33 75 33:=
  checked 275 87470672443691870 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1242:Covers book10_12 72 34 75 34:=
  checked 275 93470750546726841 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1243:Covers book10_12 72 33 75 34:=
  byIndex 33 ubook10_1241 ubook10_1242
private theorem ubook10_1244:Covers book10_12 67 33 75 34:=
  byTotal 71 ubook10_1240 ubook10_1243
private theorem ubook10_1245:Covers book10_12 67 31 75 34:=
  byIndex 32 ubook10_1239 ubook10_1244
private theorem ubook10_1246:Covers book10_12 58 31 75 34:=
  byTotal 66 ubook10_1238 ubook10_1245
private theorem ubook10_1247:Covers book10_12 58 27 75 34:=
  byIndex 30 ubook10_1237 ubook10_1246
private theorem ubook10_1248:Covers book10_12 39 27 75 34:=
  byTotal 57 ubook10_1228 ubook10_1247
private theorem ubook10_1249:Covers book10_12 39 19 75 34:=
  byIndex 26 ubook10_1227 ubook10_1248
private theorem ubook10_1250:Covers book10_12 1 19 75 34:=
  byTotal 38 ubook10_1222 ubook10_1249
private theorem ubook10_1251:Covers book10_12 1 3 75 34:=
  byIndex 18 ubook10_1219 ubook10_1250
private theorem lbook10_121:LowCovers book10_12 1 2 75 18:=
  checkedLow 2246856137708922 rfl (by unfold Allows; decide)
private theorem lbook10_122:LowCovers book10_12 1 19 75 34:=
  checkedLow 7566652166009530 rfl (by unfold Allows; decide)
private theorem lbook10_123:LowCovers book10_12 1 2 75 34:=
  lowIndex 18 lbook10_121 lbook10_122
theorem book10_12_cert:Certified book10_12 ∧ LowCertified book10_12:=
  ⟨ubook10_1251,lbook10_123⟩

def book10_15:Plan:=pref 15 10 64 30 9 62382854462484885
private theorem ubook10_151:Covers book10_15 1 3 16 9:=
  checked 120 4027384891145703 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_152:Covers book10_15 17 3 32 9:=
  checked 205 4271119636349231 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_153:Covers book10_15 1 3 32 9:=
  byTotal 16 ubook10_151 ubook10_152
private theorem ubook10_154:Covers book10_15 1 10 4 10:=
  checked 236 1270646758996861 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_155:Covers book10_15 1 11 4 11:=
  checked 241 1346240124330107 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_156:Covers book10_15 1 10 4 11:=
  byIndex 10 ubook10_154 ubook10_155
private theorem ubook10_157:Covers book10_15 5 10 8 10:=
  checked 240 1389094212134015 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_158:Covers book10_15 5 11 8 11:=
  checked 244 1467147604747638 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_159:Covers book10_15 5 10 8 11:=
  byIndex 10 ubook10_157 ubook10_158
private theorem ubook10_1510:Covers book10_15 1 10 8 11:=
  byTotal 4 ubook10_156 ubook10_159
private theorem ubook10_1511:Covers book10_15 1 12 8 13:=
  checked 245 2894860515763760 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1512:Covers book10_15 1 10 8 13:=
  byIndex 11 ubook10_1510 ubook10_1511
private theorem ubook10_1513:Covers book10_15 9 10 12 10:=
  checked 244 1502650019381596 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1514:Covers book10_15 9 11 12 11:=
  checked 247 1584367253987770 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1515:Covers book10_15 9 10 12 11:=
  byIndex 10 ubook10_1513 ubook10_1514
private theorem ubook10_1516:Covers book10_15 13 10 16 10:=
  checked 246 1911342772015402 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1517:Covers book10_15 13 11 16 11:=
  checked 250 2004647192931819 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1518:Covers book10_15 13 10 16 11:=
  byIndex 10 ubook10_1516 ubook10_1517
private theorem ubook10_1519:Covers book10_15 9 10 16 11:=
  byTotal 12 ubook10_1515 ubook10_1518
private theorem ubook10_1520:Covers book10_15 9 12 16 13:=
  checked 250 3400701301624637 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1521:Covers book10_15 9 10 16 13:=
  byIndex 11 ubook10_1519 ubook10_1520
private theorem ubook10_1522:Covers book10_15 1 10 16 13:=
  byTotal 8 ubook10_1512 ubook10_1521
private theorem ubook10_1523:Covers book10_15 1 14 16 16:=
  checked 251 5885095958181153 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1524:Covers book10_15 1 10 16 16:=
  byIndex 13 ubook10_1522 ubook10_1523
private theorem ubook10_1525:Covers book10_15 17 10 20 10:=
  checked 249 2323227604661735 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1526:Covers book10_15 17 11 20 11:=
  checked 252 2448332539243308 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1527:Covers book10_15 17 10 20 11:=
  byIndex 10 ubook10_1525 ubook10_1526
private theorem ubook10_1528:Covers book10_15 21 10 24 10:=
  checked 251 2736013049004460 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1529:Covers book10_15 21 11 24 11:=
  checked 254 2883378858660256 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1530:Covers book10_15 21 10 24 11:=
  byIndex 10 ubook10_1528 ubook10_1529
private theorem ubook10_1531:Covers book10_15 17 10 24 11:=
  byTotal 20 ubook10_1527 ubook10_1530
private theorem ubook10_1532:Covers book10_15 17 12 24 13:=
  checked 254 4834393475085126 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1533:Covers book10_15 17 10 24 13:=
  byIndex 11 ubook10_1531 ubook10_1532
private theorem ubook10_1534:Covers book10_15 25 10 28 10:=
  checked 253 3140683041902061 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1535:Covers book10_15 25 11 28 11:=
  checked 256 3309944842663455 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1536:Covers book10_15 25 10 28 11:=
  byIndex 10 ubook10_1534 ubook10_1535
private theorem ubook10_1537:Covers book10_15 29 10 32 10:=
  checked 255 3537445006510948 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1538:Covers book10_15 29 11 32 11:=
  checked 257 3745906725921521 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1539:Covers book10_15 29 10 32 11:=
  byIndex 10 ubook10_1537 ubook10_1538
private theorem ubook10_1540:Covers book10_15 25 10 32 11:=
  byTotal 28 ubook10_1536 ubook10_1539
private theorem ubook10_1541:Covers book10_15 25 12 32 13:=
  checked 258 6212856255724464 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1542:Covers book10_15 25 10 32 13:=
  byIndex 11 ubook10_1540 ubook10_1541
private theorem ubook10_1543:Covers book10_15 17 10 32 13:=
  byTotal 24 ubook10_1533 ubook10_1542
private theorem ubook10_1544:Covers book10_15 17 14 32 16:=
  checked 258 9790162717060634 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1545:Covers book10_15 17 10 32 16:=
  byIndex 13 ubook10_1543 ubook10_1544
private theorem ubook10_1546:Covers book10_15 1 10 32 16:=
  byTotal 16 ubook10_1524 ubook10_1545
private theorem ubook10_1547:Covers book10_15 1 3 32 16:=
  byIndex 9 ubook10_153 ubook10_1546
private theorem ubook10_1548:Covers book10_15 33 3 48 9:=
  checked 233 5445059697900029 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1549:Covers book10_15 49 3 64 6:=
  checked 247 2965709678708495 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1550:Covers book10_15 49 7 64 9:=
  checked 257 6409026371479902 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1551:Covers book10_15 49 3 64 9:=
  byIndex 6 ubook10_1549 ubook10_1550
private theorem ubook10_1552:Covers book10_15 33 3 64 9:=
  byTotal 48 ubook10_1548 ubook10_1551
private theorem ubook10_1553:Covers book10_15 33 10 36 10:=
  checked 257 3926513901714867 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1554:Covers book10_15 33 11 36 11:=
  checked 259 4158002517705574 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1555:Covers book10_15 33 10 36 11:=
  byIndex 10 ubook10_1553 ubook10_1554
private theorem ubook10_1556:Covers book10_15 37 10 40 10:=
  checked 258 4328393231438970 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1557:Covers book10_15 37 11 40 11:=
  checked 260 4583636939352979 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1558:Covers book10_15 37 10 40 11:=
  byIndex 10 ubook10_1556 ubook10_1557
private theorem ubook10_1559:Covers book10_15 33 10 40 11:=
  byTotal 36 ubook10_1555 ubook10_1558
private theorem ubook10_1560:Covers book10_15 33 12 40 13:=
  checked 260 7609364054508262 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1561:Covers book10_15 33 10 40 13:=
  byIndex 11 ubook10_1559 ubook10_1560
private theorem ubook10_1562:Covers book10_15 41 10 44 10:=
  checked 260 4704226250191485 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1563:Covers book10_15 41 11 44 11:=
  checked 261 5005150662179281 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1564:Covers book10_15 41 10 44 11:=
  byIndex 10 ubook10_1562 ubook10_1563
private theorem ubook10_1565:Covers book10_15 45 10 48 10:=
  checked 261 5096603735083785 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1566:Covers book10_15 45 11 48 11:=
  checked 262 5422687582393607 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1567:Covers book10_15 45 10 48 11:=
  byIndex 10 ubook10_1565 ubook10_1566
private theorem ubook10_1568:Covers book10_15 41 10 48 11:=
  byTotal 44 ubook10_1564 ubook10_1567
private theorem ubook10_1569:Covers book10_15 41 12 48 13:=
  checked 263 8937531570589933 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1570:Covers book10_15 41 10 48 13:=
  byIndex 11 ubook10_1568 ubook10_1569
private theorem ubook10_1571:Covers book10_15 33 10 48 13:=
  byTotal 40 ubook10_1561 ubook10_1570
private theorem ubook10_1572:Covers book10_15 33 14 48 16:=
  checked 263 13998350964909034 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1573:Covers book10_15 33 10 48 16:=
  byIndex 13 ubook10_1571 ubook10_1572
private theorem ubook10_1574:Covers book10_15 49 10 52 10:=
  checked 262 5485266953309550 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1575:Covers book10_15 49 11 52 11:=
  checked 263 5836248230716091 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1576:Covers book10_15 49 10 52 11:=
  byIndex 10 ubook10_1574 ubook10_1575
private theorem ubook10_1577:Covers book10_15 53 10 56 10:=
  checked 263 5870224384419794 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1578:Covers book10_15 53 11 56 11:=
  checked 264 6245812866430580 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1579:Covers book10_15 53 10 56 11:=
  byIndex 10 ubook10_1577 ubook10_1578
private theorem ubook10_1580:Covers book10_15 49 10 56 11:=
  byTotal 52 ubook10_1576 ubook10_1579
private theorem ubook10_1581:Covers book10_15 49 12 56 13:=
  checked 265 10275356298493933 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1582:Covers book10_15 49 10 56 13:=
  byIndex 11 ubook10_1580 ubook10_1581
private theorem ubook10_1583:Covers book10_15 57 10 60 10:=
  checked 264 6251470686593121 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1584:Covers book10_15 57 11 60 11:=
  checked 265 6651552589317641 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1585:Covers book10_15 57 10 60 11:=
  byIndex 10 ubook10_1583 ubook10_1584
private theorem ubook10_1586:Covers book10_15 61 10 64 10:=
  checked 265 6629140452101567 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1587:Covers book10_15 61 11 64 11:=
  checked 266 7053451109553659 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1588:Covers book10_15 61 10 64 11:=
  byIndex 10 ubook10_1586 ubook10_1587
private theorem ubook10_1589:Covers book10_15 57 10 64 11:=
  byTotal 60 ubook10_1585 ubook10_1588
private theorem ubook10_1590:Covers book10_15 57 12 64 13:=
  checked 266 11641641826162152 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1591:Covers book10_15 57 10 64 13:=
  byIndex 11 ubook10_1589 ubook10_1590
private theorem ubook10_1592:Covers book10_15 49 10 64 13:=
  byTotal 56 ubook10_1582 ubook10_1591
private theorem ubook10_1593:Covers book10_15 49 14 64 16:=
  checked 267 18092543459778685 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1594:Covers book10_15 49 10 64 16:=
  byIndex 13 ubook10_1592 ubook10_1593
private theorem ubook10_1595:Covers book10_15 33 10 64 16:=
  byTotal 48 ubook10_1573 ubook10_1594
private theorem ubook10_1596:Covers book10_15 33 3 64 16:=
  byIndex 9 ubook10_1552 ubook10_1595
private theorem ubook10_1597:Covers book10_15 1 3 64 16:=
  byTotal 32 ubook10_1547 ubook10_1596
private theorem ubook10_1598:Covers book10_15 1 17 32 30:=
  checked 258 35178097166290110 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1599:Covers book10_15 33 17 48 23:=
  checked 267 28165736226004891 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_15100:Covers book10_15 49 17 64 20:=
  checked 269 26826657240965619 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_15101:Covers book10_15 49 21 64 23:=
  checked 272 36017821122333053 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_15102:Covers book10_15 49 17 64 23:=
  byIndex 20 ubook10_15100 ubook10_15101
private theorem ubook10_15103:Covers book10_15 33 17 64 23:=
  byTotal 48 ubook10_1599 ubook10_15102
private theorem ubook10_15104:Covers book10_15 33 24 48 30:=
  checked 272 47197018229159911 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_15105:Covers book10_15 49 24 56 25:=
  checked 274 40160617344090486 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_15106:Covers book10_15 49 26 56 27:=
  checked 274 49948201687477245 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_15107:Covers book10_15 49 24 56 27:=
  byIndex 25 ubook10_15105 ubook10_15106
private theorem ubook10_15108:Covers book10_15 57 24 64 25:=
  checked 274 45463622277118625 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_15109:Covers book10_15 57 26 60 27:=
  checked 275 52977177451396194 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_15110:Covers book10_15 61 26 64 26:=
  checked 275 46520222148474046 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_15111:Covers book10_15 61 27 64 27:=
  checked 276 55978214369229258 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_15112:Covers book10_15 61 26 64 27:=
  byIndex 26 ubook10_15110 ubook10_15111
private theorem ubook10_15113:Covers book10_15 57 26 64 27:=
  byTotal 60 ubook10_15109 ubook10_15112
private theorem ubook10_15114:Covers book10_15 57 24 64 27:=
  byIndex 25 ubook10_15108 ubook10_15113
private theorem ubook10_15115:Covers book10_15 49 24 64 27:=
  byTotal 56 ubook10_15107 ubook10_15114
private theorem ubook10_15116:Covers book10_15 49 28 56 30:=
  checked 275 53556075970686422 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_15117:Covers book10_15 57 28 60 30:=
  checked 276 56794773994091137 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_15118:Covers book10_15 61 28 64 28:=
  checked 276 57408722697194328 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_15119:Covers book10_15 61 29 64 29:=
  checked 276 58839231025159399 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_15120:Covers book10_15 61 28 64 29:=
  byIndex 28 ubook10_15118 ubook10_15119
private theorem ubook10_15121:Covers book10_15 61 30 64 30:=
  checked 277 60003780896104621 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_15122:Covers book10_15 61 28 64 30:=
  byIndex 29 ubook10_15120 ubook10_15121
private theorem ubook10_15123:Covers book10_15 57 28 64 30:=
  byTotal 60 ubook10_15117 ubook10_15122
private theorem ubook10_15124:Covers book10_15 49 28 64 30:=
  byTotal 56 ubook10_15116 ubook10_15123
private theorem ubook10_15125:Covers book10_15 49 24 64 30:=
  byIndex 27 ubook10_15115 ubook10_15124
private theorem ubook10_15126:Covers book10_15 33 24 64 30:=
  byTotal 48 ubook10_15104 ubook10_15125
private theorem ubook10_15127:Covers book10_15 33 17 64 30:=
  byIndex 23 ubook10_15103 ubook10_15126
private theorem ubook10_15128:Covers book10_15 1 17 64 30:=
  byTotal 32 ubook10_1598 ubook10_15127
private theorem ubook10_15129:Covers book10_15 1 3 64 30:=
  byIndex 16 ubook10_1597 ubook10_15128
private theorem lbook10_151:LowCovers book10_15 1 2 64 16:=
  checkedLow 1479858036681344 rfl (by unfold Allows; decide)
private theorem lbook10_152:LowCovers book10_15 1 17 64 30:=
  checkedLow 4934046603866301 rfl (by unfold Allows; decide)
private theorem lbook10_153:LowCovers book10_15 1 2 64 30:=
  lowIndex 16 lbook10_151 lbook10_152
theorem book10_15_cert:Certified book10_15 ∧ LowCertified book10_15:=
  ⟨ubook10_15129,lbook10_153⟩

def book10_19:Plan:=pref 19 10 46 27 8 35574428249333223
private theorem ubook10_191:Covers book10_19 1 3 23 9:=
  checked 188 3411269481421061 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_192:Covers book10_19 1 10 3 11:=
  empty_tile (by decide)
private theorem ubook10_193:Covers book10_19 4 10 6 10:=
  checked 260 1171992539363693 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_194:Covers book10_19 4 11 6 11:=
  checked 262 1254871749532256 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_195:Covers book10_19 4 10 6 11:=
  byIndex 10 ubook10_193 ubook10_194
private theorem ubook10_196:Covers book10_19 1 10 6 11:=
  byTotal 3 ubook10_192 ubook10_195
private theorem ubook10_197:Covers book10_19 1 12 6 12:=
  checked 263 2324626223856257 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_198:Covers book10_19 1 10 6 12:=
  byIndex 11 ubook10_196 ubook10_197
private theorem ubook10_199:Covers book10_19 7 10 9 10:=
  checked 261 1263307274025397 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1910:Covers book10_19 7 11 9 11:=
  checked 264 1338756102478864 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1911:Covers book10_19 7 10 9 11:=
  byIndex 10 ubook10_199 ubook10_1910
private theorem ubook10_1912:Covers book10_19 10 10 12 10:=
  checked 263 1347509397902761 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1913:Covers book10_19 10 11 12 11:=
  checked 265 1427562570589823 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1914:Covers book10_19 10 10 12 11:=
  byIndex 10 ubook10_1912 ubook10_1913
private theorem ubook10_1915:Covers book10_19 7 10 12 11:=
  byTotal 9 ubook10_1911 ubook10_1914
private theorem ubook10_1916:Covers book10_19 7 12 12 12:=
  checked 265 2640358754582250 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1917:Covers book10_19 7 10 12 12:=
  byIndex 11 ubook10_1915 ubook10_1916
private theorem ubook10_1918:Covers book10_19 1 10 12 12:=
  byTotal 6 ubook10_198 ubook10_1917
private theorem ubook10_1919:Covers book10_19 1 13 12 15:=
  checked 265 4799586756770395 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1920:Covers book10_19 1 10 12 15:=
  byIndex 12 ubook10_1918 ubook10_1919
private theorem ubook10_1921:Covers book10_19 13 10 15 10:=
  checked 264 1626915887279125 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1922:Covers book10_19 13 11 15 11:=
  checked 266 1722831144238438 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1923:Covers book10_19 13 10 15 11:=
  byIndex 10 ubook10_1921 ubook10_1922
private theorem ubook10_1924:Covers book10_19 16 10 18 10:=
  checked 265 1924449623751149 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1925:Covers book10_19 16 11 18 11:=
  checked 267 2037932908546134 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1926:Covers book10_19 16 10 18 11:=
  byIndex 10 ubook10_1924 ubook10_1925
private theorem ubook10_1927:Covers book10_19 13 10 18 11:=
  byTotal 15 ubook10_1923 ubook10_1926
private theorem ubook10_1928:Covers book10_19 13 12 18 12:=
  checked 267 3249230554321287 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1929:Covers book10_19 13 10 18 12:=
  byIndex 11 ubook10_1927 ubook10_1928
private theorem ubook10_1930:Covers book10_19 19 10 21 10:=
  checked 266 2219189819793012 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1931:Covers book10_19 19 11 21 11:=
  checked 268 2350107343137942 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1932:Covers book10_19 19 10 21 11:=
  byIndex 10 ubook10_1930 ubook10_1931
private theorem ubook10_1933:Covers book10_19 22 10 23 10:=
  checked 267 2410424883877779 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1934:Covers book10_19 22 11 23 11:=
  checked 269 2552706549826318 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1935:Covers book10_19 22 10 23 11:=
  byIndex 10 ubook10_1933 ubook10_1934
private theorem ubook10_1936:Covers book10_19 19 10 23 11:=
  byTotal 21 ubook10_1932 ubook10_1935
private theorem ubook10_1937:Covers book10_19 19 12 23 12:=
  checked 269 4045189915102214 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1938:Covers book10_19 19 10 23 12:=
  byIndex 11 ubook10_1936 ubook10_1937
private theorem ubook10_1939:Covers book10_19 13 10 23 12:=
  byTotal 18 ubook10_1929 ubook10_1938
private theorem ubook10_1940:Covers book10_19 13 13 23 15:=
  checked 269 6465364328041949 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1941:Covers book10_19 13 10 23 15:=
  byIndex 12 ubook10_1939 ubook10_1940
private theorem ubook10_1942:Covers book10_19 1 10 23 15:=
  byTotal 12 ubook10_1920 ubook10_1941
private theorem ubook10_1943:Covers book10_19 1 3 23 15:=
  byIndex 9 ubook10_191 ubook10_1942
private theorem ubook10_1944:Covers book10_19 24 3 35 9:=
  checked 248 3689458831557779 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1945:Covers book10_19 36 3 46 6:=
  checked 258 2019929218626172 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1946:Covers book10_19 36 7 46 9:=
  checked 267 4401740584569160 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1947:Covers book10_19 36 3 46 9:=
  byIndex 6 ubook10_1945 ubook10_1946
private theorem ubook10_1948:Covers book10_19 24 3 46 9:=
  byTotal 35 ubook10_1944 ubook10_1947
private theorem ubook10_1949:Covers book10_19 24 10 26 10:=
  checked 268 2700138209279501 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1950:Covers book10_19 24 11 26 11:=
  checked 269 2872709490967762 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1951:Covers book10_19 24 10 26 11:=
  byIndex 10 ubook10_1949 ubook10_1950
private theorem ubook10_1952:Covers book10_19 27 10 29 10:=
  checked 269 2987148300429375 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1953:Covers book10_19 27 11 29 11:=
  checked 270 3178085774376508 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1954:Covers book10_19 27 10 29 11:=
  byIndex 10 ubook10_1952 ubook10_1953
private theorem ubook10_1955:Covers book10_19 24 10 29 11:=
  byTotal 26 ubook10_1951 ubook10_1954
private theorem ubook10_1956:Covers book10_19 24 12 29 12:=
  checked 270 5012758544013428 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1957:Covers book10_19 24 10 29 12:=
  byIndex 11 ubook10_1955 ubook10_1956
private theorem ubook10_1958:Covers book10_19 30 10 32 10:=
  checked 269 3286530536586469 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1959:Covers book10_19 30 11 32 11:=
  checked 271 3480653642051879 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1960:Covers book10_19 30 10 32 11:=
  byIndex 10 ubook10_1958 ubook10_1959
private theorem ubook10_1961:Covers book10_19 33 10 35 10:=
  checked 270 3569459051128746 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1962:Covers book10_19 33 11 35 11:=
  checked 271 3797708578878980 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1963:Covers book10_19 33 10 35 11:=
  byIndex 10 ubook10_1961 ubook10_1962
private theorem ubook10_1964:Covers book10_19 30 10 35 11:=
  byTotal 32 ubook10_1960 ubook10_1963
private theorem ubook10_1965:Covers book10_19 30 12 35 12:=
  checked 272 5944240972867937 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1966:Covers book10_19 30 10 35 12:=
  byIndex 11 ubook10_1964 ubook10_1965
private theorem ubook10_1967:Covers book10_19 24 10 35 12:=
  byTotal 29 ubook10_1957 ubook10_1966
private theorem ubook10_1968:Covers book10_19 24 13 35 15:=
  checked 271 9473090547003887 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1969:Covers book10_19 24 10 35 15:=
  byIndex 12 ubook10_1967 ubook10_1968
private theorem ubook10_1970:Covers book10_19 36 10 38 10:=
  checked 271 3849778488553366 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1971:Covers book10_19 36 11 38 11:=
  checked 272 4096016996256731 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1972:Covers book10_19 36 10 38 11:=
  byIndex 10 ubook10_1970 ubook10_1971
private theorem ubook10_1973:Covers book10_19 39 10 41 10:=
  checked 271 4146403007709522 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1974:Covers book10_19 39 11 41 11:=
  checked 272 4411616212800854 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1975:Covers book10_19 39 10 41 11:=
  byIndex 10 ubook10_1973 ubook10_1974
private theorem ubook10_1976:Covers book10_19 36 10 41 11:=
  byTotal 38 ubook10_1972 ubook10_1975
private theorem ubook10_1977:Covers book10_19 36 12 41 12:=
  checked 273 6889730395118893 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1978:Covers book10_19 36 10 41 12:=
  byIndex 11 ubook10_1976 ubook10_1977
private theorem ubook10_1979:Covers book10_19 42 10 44 10:=
  checked 272 4422756966010396 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1980:Covers book10_19 42 11 44 11:=
  checked 273 4705669326066454 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1981:Covers book10_19 42 10 44 11:=
  byIndex 10 ubook10_1979 ubook10_1980
private theorem ubook10_1982:Covers book10_19 45 10 46 10:=
  checked 273 4598541891469618 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1983:Covers book10_19 45 11 46 11:=
  checked 273 4915103063833620 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1984:Covers book10_19 45 10 46 11:=
  byIndex 10 ubook10_1982 ubook10_1983
private theorem ubook10_1985:Covers book10_19 42 10 46 11:=
  byTotal 44 ubook10_1981 ubook10_1984
private theorem ubook10_1986:Covers book10_19 42 12 46 12:=
  checked 274 7665212587459034 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1987:Covers book10_19 42 10 46 12:=
  byIndex 11 ubook10_1985 ubook10_1986
private theorem ubook10_1988:Covers book10_19 36 10 46 12:=
  byTotal 41 ubook10_1978 ubook10_1987
private theorem ubook10_1989:Covers book10_19 36 13 46 15:=
  checked 274 12117304601683012 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1990:Covers book10_19 36 10 46 15:=
  byIndex 12 ubook10_1988 ubook10_1989
private theorem ubook10_1991:Covers book10_19 24 10 46 15:=
  byTotal 35 ubook10_1969 ubook10_1990
private theorem ubook10_1992:Covers book10_19 24 3 46 15:=
  byIndex 9 ubook10_1948 ubook10_1991
private theorem ubook10_1993:Covers book10_19 1 3 46 15:=
  byTotal 23 ubook10_1943 ubook10_1992
private theorem ubook10_1994:Covers book10_19 1 16 23 21:=
  checked 270 13625681680318730 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1995:Covers book10_19 1 22 23 27:=
  checked 275 20809430339796146 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1996:Covers book10_19 1 16 23 27:=
  byIndex 21 ubook10_1994 ubook10_1995
private theorem ubook10_1997:Covers book10_19 24 16 35 21:=
  checked 274 18875770071904538 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1998:Covers book10_19 36 16 46 18:=
  checked 276 17494985799590016 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1999:Covers book10_19 36 19 46 21:=
  checked 277 23982607977061093 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_19100:Covers book10_19 36 16 46 21:=
  byIndex 18 ubook10_1998 ubook10_1999
private theorem ubook10_19101:Covers book10_19 24 16 46 21:=
  byTotal 35 ubook10_1997 ubook10_19100
private theorem ubook10_19102:Covers book10_19 24 22 35 27:=
  checked 278 26717377703999776 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_19103:Covers book10_19 36 22 41 24:=
  checked 279 28253254761710682 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_19104:Covers book10_19 42 22 46 23:=
  checked 279 25321567679830854 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_19105:Covers book10_19 42 24 46 24:=
  checked 280 31266787779476556 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_19106:Covers book10_19 42 22 46 24:=
  byIndex 23 ubook10_19104 ubook10_19105
private theorem ubook10_19107:Covers book10_19 36 22 46 24:=
  byTotal 41 ubook10_19103 ubook10_19106
private theorem ubook10_19108:Covers book10_19 36 25 41 27:=
  checked 280 30562162221287374 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_19109:Covers book10_19 42 25 44 26:=
  checked 280 31738489559670038 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_19110:Covers book10_19 45 25 46 25:=
  checked 280 32165149793463308 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_19111:Covers book10_19 45 26 46 26:=
  checked 280 33063511807450060 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_19112:Covers book10_19 45 25 46 26:=
  byIndex 25 ubook10_19110 ubook10_19111
private theorem ubook10_19113:Covers book10_19 42 25 46 26:=
  byTotal 44 ubook10_19109 ubook10_19112
private theorem ubook10_19114:Covers book10_19 42 27 46 27:=
  checked 280 33961873821436812 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_19115:Covers book10_19 42 25 46 27:=
  byIndex 26 ubook10_19113 ubook10_19114
private theorem ubook10_19116:Covers book10_19 36 25 46 27:=
  byTotal 41 ubook10_19108 ubook10_19115
private theorem ubook10_19117:Covers book10_19 36 22 46 27:=
  byIndex 24 ubook10_19107 ubook10_19116
private theorem ubook10_19118:Covers book10_19 24 22 46 27:=
  byTotal 35 ubook10_19102 ubook10_19117
private theorem ubook10_19119:Covers book10_19 24 16 46 27:=
  byIndex 21 ubook10_19101 ubook10_19118
private theorem ubook10_19120:Covers book10_19 1 16 46 27:=
  byTotal 23 ubook10_1996 ubook10_19119
private theorem ubook10_19121:Covers book10_19 1 3 46 27:=
  byIndex 15 ubook10_1993 ubook10_19120
private theorem lbook10_191:LowCovers book10_19 1 2 46 14:=
  checkedLow 772867838785175 rfl (by unfold Allows; decide)
private theorem lbook10_192:LowCovers book10_19 1 15 46 27:=
  checkedLow 2639565322792566 rfl (by unfold Allows; decide)
private theorem lbook10_193:LowCovers book10_19 1 2 46 27:=
  lowIndex 14 lbook10_191 lbook10_192
theorem book10_19_cert:Certified book10_19 ∧ LowCertified book10_19:=
  ⟨ubook10_19121,lbook10_193⟩

def book10_22:Plan:=pref 22 10 33 22 5 15398157554976678
private theorem ubook10_221:Covers book10_22 1 3 17 7:=
  checked 240 907943683156973 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_222:Covers book10_22 1 8 17 12:=
  checked 270 2996295509004116 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_223:Covers book10_22 1 3 17 12:=
  byIndex 7 ubook10_221 ubook10_222
private theorem ubook10_224:Covers book10_22 18 3 33 7:=
  checked 266 1545806196177254 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_225:Covers book10_22 18 8 33 12:=
  checked 276 5473331482612679 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_226:Covers book10_22 18 3 33 12:=
  byIndex 7 ubook10_224 ubook10_225
private theorem ubook10_227:Covers book10_22 1 3 33 12:=
  byTotal 17 ubook10_223 ubook10_226
private theorem ubook10_228:Covers book10_22 1 13 17 17:=
  checked 278 5307269227287467 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_229:Covers book10_22 1 18 17 22:=
  checked 281 9874682664219679 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_2210:Covers book10_22 1 13 17 22:=
  byIndex 17 ubook10_228 ubook10_229
private theorem ubook10_2211:Covers book10_22 18 13 25 17:=
  checked 280 7153414480717174 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_2212:Covers book10_22 26 13 33 15:=
  checked 281 8482038034373118 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_2213:Covers book10_22 26 16 33 17:=
  checked 282 9207066563683032 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_2214:Covers book10_22 26 13 33 17:=
  byIndex 15 ubook10_2212 ubook10_2213
private theorem ubook10_2215:Covers book10_22 18 13 33 17:=
  byTotal 25 ubook10_2211 ubook10_2214
private theorem ubook10_2216:Covers book10_22 18 18 25 22:=
  checked 282 11678766011664804 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_2217:Covers book10_22 26 18 33 20:=
  checked 283 12162360555410718 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_2218:Covers book10_22 26 21 29 22:=
  checked 284 13284215723244801 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_2219:Covers book10_22 30 21 33 21:=
  checked 284 13517317558674201 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_2220:Covers book10_22 30 22 33 22:=
  checked 284 14992626484944494 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_2221:Covers book10_22 30 21 33 22:=
  byIndex 21 ubook10_2219 ubook10_2220
private theorem ubook10_2222:Covers book10_22 26 21 33 22:=
  byTotal 29 ubook10_2218 ubook10_2221
private theorem ubook10_2223:Covers book10_22 26 18 33 22:=
  byIndex 20 ubook10_2217 ubook10_2222
private theorem ubook10_2224:Covers book10_22 18 18 33 22:=
  byTotal 25 ubook10_2216 ubook10_2223
private theorem ubook10_2225:Covers book10_22 18 13 33 22:=
  byIndex 17 ubook10_2215 ubook10_2224
private theorem ubook10_2226:Covers book10_22 1 13 33 22:=
  byTotal 17 ubook10_2210 ubook10_2225
private theorem ubook10_2227:Covers book10_22 1 3 33 22:=
  byIndex 12 ubook10_227 ubook10_2226
private theorem lbook10_221:LowCovers book10_22 1 2 33 22:=
  checkedLow 1169034679943152 rfl (by unfold Allows; decide)
theorem book10_22_cert:Certified book10_22 ∧ LowCertified book10_22:=
  ⟨ubook10_2227,lbook10_221⟩


end
end Koala6979.Proof08
