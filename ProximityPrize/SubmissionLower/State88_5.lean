import ProximityPrize.SubmissionLower.Proof08Tables
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Koala6979.Proof08
noncomputable section
def book5_28:Plan:=pref 28 5 77 49 14 220552813727703066
private theorem ubook5_281:Covers book5_28 1 3 10 5:=
  checked 14 3408047238319069 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_282:Covers book5_28 1 6 10 8:=
  checked 95 1706344413855847 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_283:Covers book5_28 1 3 10 8:=
  byIndex 5 ubook5_281 ubook5_282
private theorem ubook5_284:Covers book5_28 11 3 20 8:=
  checked 58 5848538223128604 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_285:Covers book5_28 1 3 20 8:=
  byTotal 10 ubook5_283 ubook5_284
private theorem ubook5_286:Covers book5_28 1 9 5 10:=
  checked 159 1995842406688843 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_287:Covers book5_28 1 11 5 11:=
  checked 182 1847181576759843 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_288:Covers book5_28 1 9 5 11:=
  byIndex 10 ubook5_286 ubook5_287
private theorem ubook5_289:Covers book5_28 6 9 10 10:=
  checked 172 2105160804475293 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_2810:Covers book5_28 6 11 10 11:=
  checked 191 1997392806355034 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_2811:Covers book5_28 6 9 10 11:=
  byIndex 10 ubook5_289 ubook5_2810
private theorem ubook5_2812:Covers book5_28 1 9 10 11:=
  byTotal 5 ubook5_288 ubook5_2811
private theorem ubook5_2813:Covers book5_28 1 12 10 14:=
  checked 191 4141869679706235 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_2814:Covers book5_28 1 9 10 14:=
  byIndex 11 ubook5_2812 ubook5_2813
private theorem ubook5_2815:Covers book5_28 11 9 15 10:=
  checked 182 2555165346780038 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_2816:Covers book5_28 11 11 15 11:=
  checked 198 2475450110020299 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_2817:Covers book5_28 11 9 15 11:=
  byIndex 10 ubook5_2815 ubook5_2816
private theorem ubook5_2818:Covers book5_28 16 9 20 10:=
  checked 191 3226660401509110 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_2819:Covers book5_28 16 11 20 11:=
  checked 205 3177737127072301 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_2820:Covers book5_28 16 9 20 11:=
  byIndex 10 ubook5_2818 ubook5_2819
private theorem ubook5_2821:Covers book5_28 11 9 20 11:=
  byTotal 15 ubook5_2817 ubook5_2820
private theorem ubook5_2822:Covers book5_28 11 12 20 14:=
  checked 205 5542302416744689 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_2823:Covers book5_28 11 9 20 14:=
  byIndex 11 ubook5_2821 ubook5_2822
private theorem ubook5_2824:Covers book5_28 1 9 20 14:=
  byTotal 10 ubook5_2814 ubook5_2823
private theorem ubook5_2825:Covers book5_28 1 3 20 14:=
  byIndex 8 ubook5_285 ubook5_2824
private theorem ubook5_2826:Covers book5_28 21 3 39 8:=
  checked 122 5131490955827813 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_2827:Covers book5_28 21 9 25 10:=
  checked 198 3875091332605048 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_2828:Covers book5_28 21 11 25 11:=
  checked 210 3870174572794799 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_2829:Covers book5_28 21 9 25 11:=
  byIndex 10 ubook5_2827 ubook5_2828
private theorem ubook5_2830:Covers book5_28 26 9 30 10:=
  checked 205 4474587878671105 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_2831:Covers book5_28 26 11 30 11:=
  checked 215 4527059065734752 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_2832:Covers book5_28 26 9 30 11:=
  byIndex 10 ubook5_2830 ubook5_2831
private theorem ubook5_2833:Covers book5_28 21 9 30 11:=
  byTotal 25 ubook5_2829 ubook5_2832
private theorem ubook5_2834:Covers book5_28 21 12 30 14:=
  checked 215 7856929793995160 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_2835:Covers book5_28 21 9 30 14:=
  byIndex 11 ubook5_2833 ubook5_2834
private theorem ubook5_2836:Covers book5_28 31 9 35 10:=
  checked 210 5083791148784033 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_2837:Covers book5_28 31 11 35 11:=
  checked 220 5150848183273442 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_2838:Covers book5_28 31 9 35 11:=
  byIndex 10 ubook5_2836 ubook5_2837
private theorem ubook5_2839:Covers book5_28 36 9 39 10:=
  checked 215 5519508530319766 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_2840:Covers book5_28 36 11 39 11:=
  checked 223 5655945357177836 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_2841:Covers book5_28 36 9 39 11:=
  byIndex 10 ubook5_2839 ubook5_2840
private theorem ubook5_2842:Covers book5_28 31 9 39 11:=
  byTotal 35 ubook5_2838 ubook5_2841
private theorem ubook5_2843:Covers book5_28 31 12 39 14:=
  checked 223 9794087614639334 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_2844:Covers book5_28 31 9 39 14:=
  byIndex 11 ubook5_2842 ubook5_2843
private theorem ubook5_2845:Covers book5_28 21 9 39 14:=
  byTotal 30 ubook5_2835 ubook5_2844
private theorem ubook5_2846:Covers book5_28 21 3 39 14:=
  byIndex 8 ubook5_2826 ubook5_2845
private theorem ubook5_2847:Covers book5_28 1 3 39 14:=
  byTotal 20 ubook5_2825 ubook5_2846
private theorem ubook5_2848:Covers book5_28 1 15 39 26:=
  checked 210 40810565925502661 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_2849:Covers book5_28 1 3 39 26:=
  byIndex 14 ubook5_2847 ubook5_2848
private theorem ubook5_2850:Covers book5_28 40 3 58 8:=
  checked 180 5017069243377407 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_2851:Covers book5_28 40 9 44 10:=
  checked 219 6102560713968357 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_2852:Covers book5_28 40 11 44 11:=
  checked 226 6289778174008950 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_2853:Covers book5_28 40 9 44 11:=
  byIndex 10 ubook5_2851 ubook5_2852
private theorem ubook5_2854:Covers book5_28 45 9 49 10:=
  checked 223 6662315642261695 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_2855:Covers book5_28 45 11 49 11:=
  checked 229 6905156531456916 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_2856:Covers book5_28 45 9 49 11:=
  byIndex 10 ubook5_2854 ubook5_2855
private theorem ubook5_2857:Covers book5_28 40 9 49 11:=
  byTotal 44 ubook5_2853 ubook5_2856
private theorem ubook5_2858:Covers book5_28 40 12 49 14:=
  checked 229 11939888334679387 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_2859:Covers book5_28 40 9 49 14:=
  byIndex 11 ubook5_2857 ubook5_2858
private theorem ubook5_2860:Covers book5_28 50 9 54 10:=
  checked 226 7235668826290115 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_2861:Covers book5_28 50 11 54 11:=
  checked 232 7502805713951639 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_2862:Covers book5_28 50 9 54 11:=
  byIndex 10 ubook5_2860 ubook5_2861
private theorem ubook5_2863:Covers book5_28 55 9 58 10:=
  checked 229 7659750935633646 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_2864:Covers book5_28 55 11 58 11:=
  checked 235 7945816565021965 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_2865:Covers book5_28 55 9 58 11:=
  byIndex 10 ubook5_2863 ubook5_2864
private theorem ubook5_2866:Covers book5_28 50 9 58 11:=
  byTotal 54 ubook5_2862 ubook5_2865
private theorem ubook5_2867:Covers book5_28 50 12 58 14:=
  checked 235 13726931029525951 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_2868:Covers book5_28 50 9 58 14:=
  byIndex 11 ubook5_2866 ubook5_2867
private theorem ubook5_2869:Covers book5_28 40 9 58 14:=
  byTotal 49 ubook5_2859 ubook5_2868
private theorem ubook5_2870:Covers book5_28 40 3 58 14:=
  byIndex 8 ubook5_2850 ubook5_2869
private theorem ubook5_2871:Covers book5_28 59 3 77 8:=
  checked 208 5694030198041109 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_2872:Covers book5_28 59 9 63 10:=
  checked 232 8202146391956543 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_2873:Covers book5_28 59 11 63 11:=
  checked 237 8552218984204488 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_2874:Covers book5_28 59 9 63 11:=
  byIndex 10 ubook5_2872 ubook5_2873
private theorem ubook5_2875:Covers book5_28 64 9 68 10:=
  checked 234 8770754559190424 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_2876:Covers book5_28 64 11 68 11:=
  checked 239 9147304664870910 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_2877:Covers book5_28 64 9 68 11:=
  byIndex 10 ubook5_2875 ubook5_2876
private theorem ubook5_2878:Covers book5_28 59 9 68 11:=
  byTotal 63 ubook5_2874 ubook5_2877
private theorem ubook5_2879:Covers book5_28 59 12 68 14:=
  checked 239 15792057746510727 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_2880:Covers book5_28 59 9 68 14:=
  byIndex 11 ubook5_2878 ubook5_2879
private theorem ubook5_2881:Covers book5_28 69 9 73 10:=
  checked 237 9284607990397446 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_2882:Covers book5_28 69 11 73 11:=
  checked 241 9731358902950208 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_2883:Covers book5_28 69 9 73 11:=
  byIndex 10 ubook5_2881 ubook5_2882
private theorem ubook5_2884:Covers book5_28 74 9 77 10:=
  checked 239 9703382555316555 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_2885:Covers book5_28 74 11 77 11:=
  checked 243 10172055690212646 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_2886:Covers book5_28 74 9 77 11:=
  byIndex 10 ubook5_2884 ubook5_2885
private theorem ubook5_2887:Covers book5_28 69 9 77 11:=
  byTotal 73 ubook5_2883 ubook5_2886
private theorem ubook5_2888:Covers book5_28 69 12 77 14:=
  checked 243 17553084594757297 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_2889:Covers book5_28 69 9 77 14:=
  byIndex 11 ubook5_2887 ubook5_2888
private theorem ubook5_2890:Covers book5_28 59 9 77 14:=
  byTotal 68 ubook5_2880 ubook5_2889
private theorem ubook5_2891:Covers book5_28 59 3 77 14:=
  byIndex 8 ubook5_2871 ubook5_2890
private theorem ubook5_2892:Covers book5_28 40 3 77 14:=
  byTotal 58 ubook5_2870 ubook5_2891
private theorem ubook5_2893:Covers book5_28 40 15 58 26:=
  checked 237 52393350797172813 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_2894:Covers book5_28 59 15 77 26:=
  checked 245 66754062193003389 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_2895:Covers book5_28 40 15 77 26:=
  byTotal 58 ubook5_2893 ubook5_2894
private theorem ubook5_2896:Covers book5_28 40 3 77 26:=
  byIndex 14 ubook5_2892 ubook5_2895
private theorem ubook5_2897:Covers book5_28 1 3 77 26:=
  byTotal 39 ubook5_2849 ubook5_2896
private theorem ubook5_2898:Covers book5_28 1 27 39 38:=
  checked 245 77171023983666844 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_2899:Covers book5_28 1 39 39 49:=
  checked 259 139833863448097361 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_28100:Covers book5_28 1 27 39 49:=
  byIndex 38 ubook5_2898 ubook5_2899
private theorem ubook5_28101:Covers book5_28 40 27 58 38:=
  checked 255 107636579075044364 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_28102:Covers book5_28 59 27 77 32:=
  checked 259 97233504543056014 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_28103:Covers book5_28 59 33 77 38:=
  checked 263 137116102445579972 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_28104:Covers book5_28 59 27 77 38:=
  byIndex 32 ubook5_28102 ubook5_28103
private theorem ubook5_28105:Covers book5_28 40 27 77 38:=
  byTotal 58 ubook5_28101 ubook5_28104
private theorem ubook5_28106:Covers book5_28 40 39 58 49:=
  checked 264 170940347498452357 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_28107:Covers book5_28 59 39 68 44:=
  checked 266 162798769035497390 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_28108:Covers book5_28 69 39 77 41:=
  checked 267 157960333000434252 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_28109:Covers book5_28 69 42 77 44:=
  checked 268 182303585152110767 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_28110:Covers book5_28 69 39 77 44:=
  byIndex 41 ubook5_28108 ubook5_28109
private theorem ubook5_28111:Covers book5_28 59 39 77 44:=
  byTotal 68 ubook5_28107 ubook5_28110
private theorem ubook5_28112:Covers book5_28 59 45 68 49:=
  checked 268 196075056580001664 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_28113:Covers book5_28 69 45 77 47:=
  checked 269 202028705209686629 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_28114:Covers book5_28 69 48 73 49:=
  checked 270 208326993221913364 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_28115:Covers book5_28 74 48 77 48:=
  checked 270 210240383774235967 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_28116:Covers book5_28 74 49 77 49:=
  checked 271 218558568955646277 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_28117:Covers book5_28 74 48 77 49:=
  byIndex 48 ubook5_28115 ubook5_28116
private theorem ubook5_28118:Covers book5_28 69 48 77 49:=
  byTotal 73 ubook5_28114 ubook5_28117
private theorem ubook5_28119:Covers book5_28 69 45 77 49:=
  byIndex 47 ubook5_28113 ubook5_28118
private theorem ubook5_28120:Covers book5_28 59 45 77 49:=
  byTotal 68 ubook5_28112 ubook5_28119
private theorem ubook5_28121:Covers book5_28 59 39 77 49:=
  byIndex 44 ubook5_28111 ubook5_28120
private theorem ubook5_28122:Covers book5_28 40 39 77 49:=
  byTotal 58 ubook5_28106 ubook5_28121
private theorem ubook5_28123:Covers book5_28 40 27 77 49:=
  byIndex 38 ubook5_28105 ubook5_28122
private theorem ubook5_28124:Covers book5_28 1 27 77 49:=
  byTotal 39 ubook5_28100 ubook5_28123
private theorem ubook5_28125:Covers book5_28 1 3 77 49:=
  byIndex 26 ubook5_2897 ubook5_28124
private theorem lbook5_281:LowCovers book5_28 1 2 77 25:=
  checkedLow 4419159317043156 rfl (by unfold Allows; decide)
private theorem lbook5_282:LowCovers book5_28 1 26 77 49:=
  checkedLow 14578383145739988 rfl (by unfold Allows; decide)
private theorem lbook5_283:LowCovers book5_28 1 2 77 49:=
  lowIndex 25 lbook5_281 lbook5_282
theorem book5_28_cert:Certified book5_28 ∧ LowCertified book5_28:=
  ⟨ubook5_28125,lbook5_283⟩

def book5_36:Plan:=pref 36 5 93 45 14 215942244247706566
private theorem ubook5_361:Covers book5_36 1 3 24 8:=
  checked 51 8053746240929945 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_362:Covers book5_36 1 9 6 10:=
  checked 207 1460435973827316 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_363:Covers book5_36 1 11 6 11:=
  checked 221 1452234960099657 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_364:Covers book5_36 1 9 6 11:=
  byIndex 10 ubook5_362 ubook5_363
private theorem ubook5_365:Covers book5_36 7 9 12 10:=
  checked 216 1649508351210638 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_366:Covers book5_36 7 11 12 11:=
  checked 228 1645198831412410 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_367:Covers book5_36 7 9 12 11:=
  byIndex 10 ubook5_365 ubook5_366
private theorem ubook5_368:Covers book5_36 1 9 12 11:=
  byTotal 6 ubook5_364 ubook5_367
private theorem ubook5_369:Covers book5_36 1 12 12 13:=
  checked 227 3213788262937917 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3610:Covers book5_36 1 9 12 13:=
  byIndex 11 ubook5_368 ubook5_369
private theorem ubook5_3611:Covers book5_36 13 9 18 10:=
  checked 224 2364967116339658 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3612:Covers book5_36 13 11 18 11:=
  checked 233 2406008387589421 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3613:Covers book5_36 13 9 18 11:=
  byIndex 10 ubook5_3611 ubook5_3612
private theorem ubook5_3614:Covers book5_36 19 9 24 10:=
  checked 230 3083397639545465 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3615:Covers book5_36 19 11 24 11:=
  checked 238 3159918541754723 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3616:Covers book5_36 19 9 24 11:=
  byIndex 10 ubook5_3614 ubook5_3615
private theorem ubook5_3617:Covers book5_36 13 9 24 11:=
  byTotal 18 ubook5_3613 ubook5_3616
private theorem ubook5_3618:Covers book5_36 13 12 24 13:=
  checked 237 5216779297265115 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3619:Covers book5_36 13 9 24 13:=
  byIndex 11 ubook5_3617 ubook5_3618
private theorem ubook5_3620:Covers book5_36 1 9 24 13:=
  byTotal 12 ubook5_3610 ubook5_3619
private theorem ubook5_3621:Covers book5_36 1 3 24 13:=
  byIndex 8 ubook5_361 ubook5_3620
private theorem ubook5_3622:Covers book5_36 25 3 47 13:=
  checked 194 12984392683256148 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3623:Covers book5_36 1 3 47 13:=
  byTotal 24 ubook5_3621 ubook5_3622
private theorem ubook5_3624:Covers book5_36 1 14 47 24:=
  checked 236 39596587827452078 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3625:Covers book5_36 1 3 47 24:=
  byIndex 13 ubook5_3623 ubook5_3624
private theorem ubook5_3626:Covers book5_36 48 3 70 8:=
  checked 229 4632545766203505 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3627:Covers book5_36 48 9 53 10:=
  checked 249 6313059060434066 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3628:Covers book5_36 48 11 53 11:=
  checked 253 6617942297371404 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3629:Covers book5_36 48 9 53 11:=
  byIndex 10 ubook5_3627 ubook5_3628
private theorem ubook5_3630:Covers book5_36 54 9 59 10:=
  checked 251 6974179239712706 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3631:Covers book5_36 54 11 59 11:=
  checked 255 7312879020473429 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3632:Covers book5_36 54 9 59 11:=
  byIndex 10 ubook5_3630 ubook5_3631
private theorem ubook5_3633:Covers book5_36 48 9 59 11:=
  byTotal 53 ubook5_3629 ubook5_3632
private theorem ubook5_3634:Covers book5_36 48 12 59 13:=
  checked 254 12027190457575794 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3635:Covers book5_36 48 9 59 13:=
  byIndex 11 ubook5_3633 ubook5_3634
private theorem ubook5_3636:Covers book5_36 60 9 65 10:=
  checked 253 7623615147221366 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3637:Covers book5_36 60 11 65 11:=
  checked 256 8031266549360241 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3638:Covers book5_36 60 9 65 11:=
  byIndex 10 ubook5_3636 ubook5_3637
private theorem ubook5_3639:Covers book5_36 66 9 70 10:=
  checked 255 8143987148232110 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3640:Covers book5_36 66 11 70 11:=
  checked 258 8580843158220747 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3641:Covers book5_36 66 9 70 11:=
  byIndex 10 ubook5_3639 ubook5_3640
private theorem ubook5_3642:Covers book5_36 60 9 70 11:=
  byTotal 65 ubook5_3638 ubook5_3641
private theorem ubook5_3643:Covers book5_36 60 12 70 13:=
  checked 258 14044908954517485 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3644:Covers book5_36 60 9 70 13:=
  byIndex 11 ubook5_3642 ubook5_3643
private theorem ubook5_3645:Covers book5_36 48 9 70 13:=
  byTotal 59 ubook5_3635 ubook5_3644
private theorem ubook5_3646:Covers book5_36 48 3 70 13:=
  byIndex 8 ubook5_3626 ubook5_3645
private theorem ubook5_3647:Covers book5_36 71 3 93 8:=
  checked 245 5724840951369335 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3648:Covers book5_36 71 9 76 10:=
  checked 257 8771897524392795 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3649:Covers book5_36 71 11 76 11:=
  checked 259 9284470606586626 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3650:Covers book5_36 71 9 76 11:=
  byIndex 10 ubook5_3648 ubook5_3649
private theorem ubook5_3651:Covers book5_36 77 9 82 10:=
  checked 258 9430166495857074 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3652:Covers book5_36 77 11 82 11:=
  checked 261 9938679603058307 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3653:Covers book5_36 77 9 82 11:=
  byIndex 10 ubook5_3651 ubook5_3652
private theorem ubook5_3654:Covers book5_36 71 9 82 11:=
  byTotal 76 ubook5_3650 ubook5_3653
private theorem ubook5_3655:Covers book5_36 71 12 82 13:=
  checked 260 16335179140657786 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3656:Covers book5_36 71 9 82 13:=
  byIndex 11 ubook5_3654 ubook5_3655
private theorem ubook5_3657:Covers book5_36 83 9 88 10:=
  checked 260 10038854625059986 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3658:Covers book5_36 83 11 88 11:=
  checked 262 10627494581503182 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3659:Covers book5_36 83 9 88 11:=
  byIndex 10 ubook5_3657 ubook5_3658
private theorem ubook5_3660:Covers book5_36 89 9 93 10:=
  checked 261 10568564973181241 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3661:Covers book5_36 89 11 93 11:=
  checked 263 11188986466323745 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3662:Covers book5_36 89 9 93 11:=
  byIndex 10 ubook5_3660 ubook5_3661
private theorem ubook5_3663:Covers book5_36 83 9 93 11:=
  byTotal 88 ubook5_3659 ubook5_3662
private theorem ubook5_3664:Covers book5_36 83 12 93 13:=
  checked 263 18307252709266987 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3665:Covers book5_36 83 9 93 13:=
  byIndex 11 ubook5_3663 ubook5_3664
private theorem ubook5_3666:Covers book5_36 71 9 93 13:=
  byTotal 82 ubook5_3656 ubook5_3665
private theorem ubook5_3667:Covers book5_36 71 3 93 13:=
  byIndex 8 ubook5_3647 ubook5_3666
private theorem ubook5_3668:Covers book5_36 48 3 93 13:=
  byTotal 70 ubook5_3646 ubook5_3667
private theorem ubook5_3669:Covers book5_36 48 14 70 24:=
  checked 257 53515703854643966 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3670:Covers book5_36 71 14 93 19:=
  checked 263 40470095777382932 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3671:Covers book5_36 71 20 93 24:=
  checked 267 68182534476127073 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3672:Covers book5_36 71 14 93 24:=
  byIndex 19 ubook5_3670 ubook5_3671
private theorem ubook5_3673:Covers book5_36 48 14 93 24:=
  byTotal 70 ubook5_3669 ubook5_3672
private theorem ubook5_3674:Covers book5_36 48 3 93 24:=
  byIndex 13 ubook5_3668 ubook5_3673
private theorem ubook5_3675:Covers book5_36 1 3 93 24:=
  byTotal 47 ubook5_3625 ubook5_3674
private theorem ubook5_3676:Covers book5_36 1 25 47 45:=
  checked 259 113655331720831280 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3677:Covers book5_36 48 25 70 35:=
  checked 268 100085432497037945 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3678:Covers book5_36 71 25 93 30:=
  checked 270 105109520974396339 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3679:Covers book5_36 71 31 93 35:=
  checked 273 130524544469657448 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3680:Covers book5_36 71 25 93 35:=
  byIndex 30 ubook5_3678 ubook5_3679
private theorem ubook5_3681:Covers book5_36 48 25 93 35:=
  byTotal 70 ubook5_3677 ubook5_3680
private theorem ubook5_3682:Covers book5_36 48 36 70 45:=
  checked 273 159446162083773521 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3683:Covers book5_36 71 36 82 40:=
  checked 274 156134508591631688 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3684:Covers book5_36 83 36 93 38:=
  checked 275 153447456689459979 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3685:Covers book5_36 83 39 93 40:=
  checked 276 175826979843805468 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3686:Covers book5_36 83 36 93 40:=
  byIndex 38 ubook5_3684 ubook5_3685
private theorem ubook5_3687:Covers book5_36 71 36 93 40:=
  byTotal 82 ubook5_3683 ubook5_3686
private theorem ubook5_3688:Covers book5_36 71 41 82 45:=
  checked 276 184748436802112978 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3689:Covers book5_36 83 41 88 43:=
  checked 276 192513074730725767 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3690:Covers book5_36 89 41 91 42:=
  checked 277 195225657392138619 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3691:Covers book5_36 92 41 93 41:=
  checked 277 177978454790915131 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3692:Covers book5_36 92 42 93 42:=
  checked 277 199575642018357259 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3693:Covers book5_36 92 41 93 42:=
  byIndex 41 ubook5_3691 ubook5_3692
private theorem ubook5_3694:Covers book5_36 89 41 93 42:=
  byTotal 91 ubook5_3690 ubook5_3693
private theorem ubook5_3695:Covers book5_36 89 43 93 43:=
  checked 277 202714990676370197 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3696:Covers book5_36 89 41 93 43:=
  byIndex 42 ubook5_3694 ubook5_3695
private theorem ubook5_3697:Covers book5_36 83 41 93 43:=
  byTotal 88 ubook5_3689 ubook5_3696
private theorem ubook5_3698:Covers book5_36 83 44 93 45:=
  checked 277 208993687992396072 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3699:Covers book5_36 83 41 93 45:=
  byIndex 43 ubook5_3697 ubook5_3698
private theorem ubook5_36100:Covers book5_36 71 41 93 45:=
  byTotal 82 ubook5_3688 ubook5_3699
private theorem ubook5_36101:Covers book5_36 71 36 93 45:=
  byIndex 40 ubook5_3687 ubook5_36100
private theorem ubook5_36102:Covers book5_36 48 36 93 45:=
  byTotal 70 ubook5_3682 ubook5_36101
private theorem ubook5_36103:Covers book5_36 48 25 93 45:=
  byIndex 35 ubook5_3681 ubook5_36102
private theorem ubook5_36104:Covers book5_36 1 25 93 45:=
  byTotal 47 ubook5_3676 ubook5_36103
private theorem ubook5_36105:Covers book5_36 1 3 93 45:=
  byIndex 24 ubook5_3675 ubook5_36104
private theorem lbook5_361:LowCovers book5_36 1 2 93 23:=
  checkedLow 4674017045822043 rfl (by unfold Allows; decide)
private theorem lbook5_362:LowCovers book5_36 1 24 93 45:=
  checkedLow 16390352921008920 rfl (by unfold Allows; decide)
private theorem lbook5_363:LowCovers book5_36 1 2 93 45:=
  lowIndex 23 lbook5_361 lbook5_362
theorem book5_36_cert:Certified book5_36 ∧ LowCertified book5_36:=
  ⟨ubook5_36105,lbook5_363⟩


end
end Koala6979.Proof08
