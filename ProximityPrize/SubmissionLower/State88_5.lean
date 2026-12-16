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
  checked 63 2669463418914969 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_283:Covers book5_28 1 3 10 8:=
  byIndex 5 ubook5_281 ubook5_282
private theorem ubook5_284:Covers book5_28 11 3 20 8:=
  byIndex 5 (checked 21 4228878054102873 rfl (by decide) (by unfold Allows; decide)) (checked 117 2740713406096842 rfl (by decide) (by unfold Allows; decide))
private theorem ubook5_285:Covers book5_28 1 3 20 8:=
  byTotal 10 ubook5_283 ubook5_284
private theorem ubook5_286:Covers book5_28 1 9 5 10:=
  checked 136 2382976080960932 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_287:Covers book5_28 1 11 5 11:=
  checked 162 2112725501086416 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_288:Covers book5_28 1 9 5 11:=
  byIndex 10 ubook5_286 ubook5_287
private theorem ubook5_289:Covers book5_28 6 9 10 10:=
  checked 150 2459216985076575 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_2810:Covers book5_28 6 11 10 11:=
  checked 172 2253618880758688 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_2811:Covers book5_28 6 9 10 11:=
  byIndex 10 ubook5_289 ubook5_2810
private theorem ubook5_2812:Covers book5_28 1 9 10 11:=
  byTotal 5 ubook5_288 ubook5_2811
private theorem ubook5_2813:Covers book5_28 1 12 10 14:=
  checked 172 4676421122867747 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_2814:Covers book5_28 1 9 10 14:=
  byIndex 11 ubook5_2812 ubook5_2813
private theorem ubook5_2815:Covers book5_28 11 9 15 10:=
  checked 162 2914293610832766 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_2816:Covers book5_28 11 11 15 11:=
  checked 181 2742715917452279 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_2817:Covers book5_28 11 9 15 11:=
  byIndex 10 ubook5_2815 ubook5_2816
private theorem ubook5_2818:Covers book5_28 16 9 20 10:=
  checked 172 3629616346827537 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_2819:Covers book5_28 16 11 20 11:=
  checked 188 3505056265549724 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_2820:Covers book5_28 16 9 20 11:=
  byIndex 10 ubook5_2818 ubook5_2819
private theorem ubook5_2821:Covers book5_28 11 9 20 11:=
  byTotal 15 ubook5_2817 ubook5_2820
private theorem ubook5_2822:Covers book5_28 11 12 20 14:=
  checked 188 6120175089826516 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_2823:Covers book5_28 11 9 20 14:=
  byIndex 11 ubook5_2821 ubook5_2822
private theorem ubook5_2824:Covers book5_28 1 9 20 14:=
  byTotal 10 ubook5_2814 ubook5_2823
private theorem ubook5_2825:Covers book5_28 1 3 20 14:=
  byIndex 8 ubook5_285 ubook5_2824
private theorem ubook5_2826:Covers book5_28 21 3 39 8:=
  checked 94 6791806960232578 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_2827:Covers book5_28 21 9 25 10:=
  checked 181 4284833389677306 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_2828:Covers book5_28 21 11 25 11:=
  checked 195 4207340587505977 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_2829:Covers book5_28 21 9 25 11:=
  byIndex 10 ubook5_2827 ubook5_2828
private theorem ubook5_2830:Covers book5_28 26 9 30 10:=
  checked 188 4929210079744296 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_2831:Covers book5_28 26 11 30 11:=
  checked 200 4910350535367531 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_2832:Covers book5_28 26 9 30 11:=
  byIndex 10 ubook5_2830 ubook5_2831
private theorem ubook5_2833:Covers book5_28 21 9 30 11:=
  byTotal 25 ubook5_2829 ubook5_2832
private theorem ubook5_2834:Covers book5_28 21 12 30 14:=
  checked 200 8528168037886338 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_2835:Covers book5_28 21 9 30 14:=
  byIndex 11 ubook5_2833 ubook5_2834
private theorem ubook5_2836:Covers book5_28 31 9 35 10:=
  checked 195 5522399340636127 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_2837:Covers book5_28 31 11 35 11:=
  checked 205 5575524092084083 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_2838:Covers book5_28 31 9 35 11:=
  byIndex 10 ubook5_2836 ubook5_2837
private theorem ubook5_2839:Covers book5_28 36 9 39 10:=
  checked 200 5983670975101942 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_2840:Covers book5_28 36 11 39 11:=
  checked 209 6082272147593807 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_2841:Covers book5_28 36 9 39 11:=
  byIndex 10 ubook5_2839 ubook5_2840
private theorem ubook5_2842:Covers book5_28 31 9 39 11:=
  byTotal 35 ubook5_2838 ubook5_2841
private theorem ubook5_2843:Covers book5_28 31 12 39 14:=
  checked 209 10537845897870692 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_2844:Covers book5_28 31 9 39 14:=
  byIndex 11 ubook5_2842 ubook5_2843
private theorem ubook5_2845:Covers book5_28 21 9 39 14:=
  byTotal 30 ubook5_2835 ubook5_2844
private theorem ubook5_2846:Covers book5_28 21 3 39 14:=
  byIndex 8 ubook5_2826 ubook5_2845
private theorem ubook5_2847:Covers book5_28 1 3 39 14:=
  byTotal 20 ubook5_2825 ubook5_2846
private theorem ubook5_2848:Covers book5_28 1 15 39 26:=
  checked 195 44438398058995799 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_2849:Covers book5_28 1 3 39 26:=
  byIndex 14 ubook5_2847 ubook5_2848
private theorem ubook5_2850:Covers book5_28 40 3 58 8:=
  checked 160 5703659044270808 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_2851:Covers book5_28 40 9 44 10:=
  checked 204 6605297626685428 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_2852:Covers book5_28 40 11 44 11:=
  checked 213 6721143689414361 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_2853:Covers book5_28 40 9 44 11:=
  byIndex 10 ubook5_2851 ubook5_2852
private theorem ubook5_2854:Covers book5_28 45 9 49 10:=
  checked 209 7162105577031219 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_2855:Covers book5_28 45 11 49 11:=
  checked 216 7371745188144413 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_2856:Covers book5_28 45 9 49 11:=
  byIndex 10 ubook5_2854 ubook5_2855
private theorem ubook5_2857:Covers book5_28 40 9 49 11:=
  byTotal 44 ubook5_2853 ubook5_2856
private theorem ubook5_2858:Covers book5_28 40 12 49 14:=
  checked 216 12751749103573553 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_2859:Covers book5_28 40 9 49 14:=
  byIndex 11 ubook5_2857 ubook5_2858
private theorem ubook5_2860:Covers book5_28 50 9 54 10:=
  checked 213 7729980047526496 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_2861:Covers book5_28 50 11 54 11:=
  checked 220 7962002581329216 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_2862:Covers book5_28 50 9 54 11:=
  byIndex 10 ubook5_2860 ubook5_2861
private theorem ubook5_2863:Covers book5_28 55 9 58 10:=
  checked 216 8175796457712348 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_2864:Covers book5_28 55 11 58 11:=
  checked 222 8467944587383796 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_2865:Covers book5_28 55 9 58 11:=
  byIndex 10 ubook5_2863 ubook5_2864
private theorem ubook5_2866:Covers book5_28 50 9 58 11:=
  byTotal 54 ubook5_2862 ubook5_2865
private theorem ubook5_2867:Covers book5_28 50 12 58 14:=
  checked 222 14633974128898378 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_2868:Covers book5_28 50 9 58 14:=
  byIndex 11 ubook5_2866 ubook5_2867
private theorem ubook5_2869:Covers book5_28 40 9 58 14:=
  byTotal 49 ubook5_2859 ubook5_2868
private theorem ubook5_2870:Covers book5_28 40 3 58 14:=
  byIndex 8 ubook5_2850 ubook5_2869
private theorem ubook5_2871:Covers book5_28 59 3 77 8:=
  checked 192 6216765904015715 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_2872:Covers book5_28 59 9 63 10:=
  checked 219 8747136797220584 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_2873:Covers book5_28 59 11 63 11:=
  checked 225 9063761501206945 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_2874:Covers book5_28 59 9 63 11:=
  byIndex 10 ubook5_2872 ubook5_2873
private theorem ubook5_2875:Covers book5_28 64 9 68 10:=
  checked 222 9301245282533501 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_2876:Covers book5_28 64 11 68 11:=
  checked 227 9689442561218017 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_2877:Covers book5_28 64 9 68 11:=
  byIndex 10 ubook5_2875 ubook5_2876
private theorem ubook5_2878:Covers book5_28 59 9 68 11:=
  byTotal 63 ubook5_2874 ubook5_2877
private theorem ubook5_2879:Covers book5_28 59 12 68 14:=
  checked 227 16732647112033283 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_2880:Covers book5_28 59 9 68 14:=
  byIndex 11 ubook5_2878 ubook5_2879
private theorem ubook5_2881:Covers book5_28 69 9 73 10:=
  checked 225 9838820502334694 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_2882:Covers book5_28 69 11 73 11:=
  checked 230 10253022844307419 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_2883:Covers book5_28 69 9 73 11:=
  byIndex 10 ubook5_2881 ubook5_2882
private theorem ubook5_2884:Covers book5_28 74 9 77 10:=
  checked 227 10277550621744497 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_2885:Covers book5_28 74 11 77 11:=
  checked 232 10712687518582634 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_2886:Covers book5_28 74 9 77 11:=
  byIndex 10 ubook5_2884 ubook5_2885
private theorem ubook5_2887:Covers book5_28 69 9 77 11:=
  byTotal 73 ubook5_2883 ubook5_2886
private theorem ubook5_2888:Covers book5_28 69 12 77 14:=
  checked 232 18490237206505216 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_2889:Covers book5_28 69 9 77 14:=
  byIndex 11 ubook5_2887 ubook5_2888
private theorem ubook5_2890:Covers book5_28 59 9 77 14:=
  byTotal 68 ubook5_2880 ubook5_2889
private theorem ubook5_2891:Covers book5_28 59 3 77 14:=
  byIndex 8 ubook5_2871 ubook5_2890
private theorem ubook5_2892:Covers book5_28 40 3 77 14:=
  byTotal 58 ubook5_2870 ubook5_2891
private theorem ubook5_2893:Covers book5_28 40 15 58 26:=
  checked 225 55612981124733972 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_2894:Covers book5_28 59 15 77 26:=
  byIndex 20 (checked 234 40054410718652646 rfl (by decide) (by unfold Allows; decide)) (checked 243 67382962170796815 rfl (by decide) (by unfold Allows; decide))
private theorem ubook5_2895:Covers book5_28 40 15 77 26:=
  byTotal 58 ubook5_2893 ubook5_2894
private theorem ubook5_2896:Covers book5_28 40 3 77 26:=
  byIndex 14 ubook5_2892 ubook5_2895
private theorem ubook5_2897:Covers book5_28 1 3 77 26:=
  byTotal 39 ubook5_2849 ubook5_2896
private theorem ubook5_2898:Covers book5_28 1 27 39 38:=
  checked 234 81569741286416146 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_2899:Covers book5_28 1 39 39 49:=
  checked 250 146048032326413340 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_28100:Covers book5_28 1 27 39 49:=
  byIndex 38 ubook5_2898 ubook5_2899
private theorem ubook5_28101:Covers book5_28 40 27 58 38:=
  checked 246 112311286993377833 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_28102:Covers book5_28 59 27 77 32:=
  checked 250 101302262760992240 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_28103:Covers book5_28 59 33 77 38:=
  checked 254 142821410089406076 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_28104:Covers book5_28 59 27 77 38:=
  byIndex 32 ubook5_28102 ubook5_28103
private theorem ubook5_28105:Covers book5_28 40 27 77 38:=
  byTotal 58 ubook5_28101 ubook5_28104
private theorem ubook5_28106:Covers book5_28 40 39 58 49:=
  byIndex 44 (checked 256 145893112588122737 rfl (by decide) (by unfold Allows; decide)) (checked 259 174947541062783068 rfl (by decide) (by unfold Allows; decide))
private theorem ubook5_28107:Covers book5_28 59 39 68 44:=
  checked 258 168829810715176932 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_28108:Covers book5_28 69 39 77 41:=
  checked 259 163726096230406145 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_28109:Covers book5_28 69 42 77 44:=
  checked 260 188963115924665752 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_28110:Covers book5_28 69 39 77 44:=
  byIndex 41 ubook5_28108 ubook5_28109
private theorem ubook5_28111:Covers book5_28 59 39 77 44:=
  byTotal 68 ubook5_28107 ubook5_28110
private theorem ubook5_28112:Covers book5_28 59 45 68 49:=
  checked 261 202403287294915411 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_28113:Covers book5_28 69 45 77 47:=
  dualCheck 275 196780231972572468 Duo.p6 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_28114:Covers book5_28 69 48 73 49:=
  checked 263 214975948124419195 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_28115:Covers book5_28 74 48 77 48:=
  dualCheck 275 205680286765842713 Duo.p6 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_28116:Covers book5_28 74 49 77 49:=
  dualCheck 275 214759043199856453 Duo.p6 rfl (by decide) (by unfold Allows; decide)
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
  byTotal 12 (byIndex 5 (checked 14 4114430030952829 rfl (by decide) (by unfold Allows; decide)) (checked 133 1401164631417543 rfl (by decide) (by unfold Allows; decide))) (checked 117 3275650059520414 rfl (by decide) (by unfold Allows; decide))
private theorem ubook5_362:Covers book5_36 1 9 6 10:=
  checked 183 1695717397223831 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_363:Covers book5_36 1 11 6 11:=
  checked 201 1632336505891443 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_364:Covers book5_36 1 9 6 11:=
  byIndex 10 ubook5_362 ubook5_363
private theorem ubook5_365:Covers book5_36 7 9 12 10:=
  checked 194 1876997190828477 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_366:Covers book5_36 7 11 12 11:=
  checked 209 1829416086020339 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_367:Covers book5_36 7 9 12 11:=
  byIndex 10 ubook5_365 ubook5_366
private theorem ubook5_368:Covers book5_36 1 9 12 11:=
  byTotal 6 ubook5_364 ubook5_367
private theorem ubook5_369:Covers book5_36 1 12 12 13:=
  checked 208 3578531285825119 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3610:Covers book5_36 1 9 12 13:=
  byIndex 11 ubook5_368 ubook5_369
private theorem ubook5_3611:Covers book5_36 13 9 18 10:=
  checked 204 2639321724685752 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3612:Covers book5_36 13 11 18 11:=
  checked 216 2631803640237448 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3613:Covers book5_36 13 9 18 11:=
  byIndex 10 ubook5_3611 ubook5_3612
private theorem ubook5_3614:Covers book5_36 19 9 24 10:=
  checked 211 3407205243993318 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3615:Covers book5_36 19 11 24 11:=
  checked 221 3445061103963420 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3616:Covers book5_36 19 9 24 11:=
  byIndex 10 ubook5_3614 ubook5_3615
private theorem ubook5_3617:Covers book5_36 13 9 24 11:=
  byTotal 18 ubook5_3613 ubook5_3616
private theorem ubook5_3618:Covers book5_36 13 12 24 13:=
  checked 220 5697429947428746 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3619:Covers book5_36 13 9 24 13:=
  byIndex 11 ubook5_3617 ubook5_3618
private theorem ubook5_3620:Covers book5_36 1 9 24 13:=
  byTotal 12 ubook5_3610 ubook5_3619
private theorem ubook5_3621:Covers book5_36 1 3 24 13:=
  byIndex 8 ubook5_361 ubook5_3620
private theorem ubook5_3622:Covers book5_36 25 3 47 13:=
  byIndex 8 (checked 167 4387199617494319 rfl (by decide) (by unfold Allows; decide)) (checked 218 11380480695987908 rfl (by decide) (by unfold Allows; decide))
private theorem ubook5_3623:Covers book5_36 1 3 47 13:=
  byTotal 24 ubook5_3621 ubook5_3622
private theorem ubook5_3624:Covers book5_36 1 14 47 24:=
  checked 219 43254566003779256 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3625:Covers book5_36 1 3 47 24:=
  byIndex 13 ubook5_3623 ubook5_3624
private theorem ubook5_3626:Covers book5_36 48 3 70 8:=
  checked 210 5100078874528479 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3627:Covers book5_36 48 9 53 10:=
  checked 234 6774663744091142 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3628:Covers book5_36 48 11 53 11:=
  checked 239 7061078583330555 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3629:Covers book5_36 48 9 53 11:=
  byIndex 10 ubook5_3627 ubook5_3628
private theorem ubook5_3630:Covers book5_36 54 9 59 10:=
  checked 237 7443177990119534 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3631:Covers book5_36 54 11 59 11:=
  checked 242 7760997755201718 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3632:Covers book5_36 54 9 59 11:=
  byIndex 10 ubook5_3630 ubook5_3631
private theorem ubook5_3633:Covers book5_36 48 9 59 11:=
  byTotal 53 ubook5_3629 ubook5_3632
private theorem ubook5_3634:Covers book5_36 48 12 59 13:=
  checked 241 12772996837510829 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3635:Covers book5_36 48 9 59 13:=
  byIndex 11 ubook5_3633 ubook5_3634
private theorem ubook5_3636:Covers book5_36 60 9 65 10:=
  checked 240 8093017272796699 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3637:Covers book5_36 60 11 65 11:=
  checked 244 8480914033049595 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3638:Covers book5_36 60 9 65 11:=
  byIndex 10 ubook5_3636 ubook5_3637
private theorem ubook5_3639:Covers book5_36 66 9 70 10:=
  checked 243 8600764956603515 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3640:Covers book5_36 66 11 70 11:=
  checked 246 9056955852519800 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3641:Covers book5_36 66 9 70 11:=
  byIndex 10 ubook5_3639 ubook5_3640
private theorem ubook5_3642:Covers book5_36 60 9 70 11:=
  byTotal 65 ubook5_3638 ubook5_3641
private theorem ubook5_3643:Covers book5_36 60 12 70 13:=
  checked 246 14829812418336043 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3644:Covers book5_36 60 9 70 13:=
  byIndex 11 ubook5_3642 ubook5_3643
private theorem ubook5_3645:Covers book5_36 48 9 70 13:=
  byTotal 59 ubook5_3635 ubook5_3644
private theorem ubook5_3646:Covers book5_36 48 3 70 13:=
  byIndex 8 ubook5_3626 ubook5_3645
private theorem ubook5_3647:Covers book5_36 71 3 93 8:=
  checked 230 6142252829006110 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3648:Covers book5_36 71 9 76 10:=
  checked 244 9302287456131966 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3649:Covers book5_36 71 11 76 11:=
  checked 248 9752237825404051 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3650:Covers book5_36 71 9 76 11:=
  byIndex 10 ubook5_3648 ubook5_3649
private theorem ubook5_3651:Covers book5_36 77 9 82 10:=
  checked 246 9951649415745629 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3652:Covers book5_36 77 11 82 11:=
  checked 249 10482396816338076 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3653:Covers book5_36 77 9 82 11:=
  byIndex 10 ubook5_3651 ubook5_3652
private theorem ubook5_3654:Covers book5_36 71 9 82 11:=
  byTotal 76 ubook5_3650 ubook5_3653
private theorem ubook5_3655:Covers book5_36 71 12 82 13:=
  checked 249 17159167814064952 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3656:Covers book5_36 71 9 82 13:=
  byIndex 11 ubook5_3654 ubook5_3655
private theorem ubook5_3657:Covers book5_36 83 9 88 10:=
  checked 248 10589280619996700 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3658:Covers book5_36 83 11 88 11:=
  checked 251 11155696841102424 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3659:Covers book5_36 83 9 88 11:=
  byIndex 10 ubook5_3657 ubook5_3658
private theorem ubook5_3660:Covers book5_36 89 9 93 10:=
  checked 250 11095193168526857 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3661:Covers book5_36 89 11 93 11:=
  checked 252 11742579670338124 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3662:Covers book5_36 89 9 93 11:=
  byIndex 10 ubook5_3660 ubook5_3661
private theorem ubook5_3663:Covers book5_36 83 9 93 11:=
  byTotal 88 ubook5_3659 ubook5_3662
private theorem ubook5_3664:Covers book5_36 83 12 93 13:=
  checked 252 19218266504598231 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3665:Covers book5_36 83 9 93 13:=
  byIndex 11 ubook5_3663 ubook5_3664
private theorem ubook5_3666:Covers book5_36 71 9 93 13:=
  byTotal 82 ubook5_3656 ubook5_3665
private theorem ubook5_3667:Covers book5_36 71 3 93 13:=
  byIndex 8 ubook5_3647 ubook5_3666
private theorem ubook5_3668:Covers book5_36 48 3 93 13:=
  byTotal 70 ubook5_3646 ubook5_3667
private theorem ubook5_3669:Covers book5_36 48 14 70 24:=
  checked 245 56598554428709274 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3670:Covers book5_36 71 14 93 19:=
  checked 252 42506038281742460 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3671:Covers book5_36 71 20 93 24:=
  checked 257 71277475974429666 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3672:Covers book5_36 71 14 93 24:=
  byIndex 19 ubook5_3670 ubook5_3671
private theorem ubook5_3673:Covers book5_36 48 14 93 24:=
  byTotal 70 ubook5_3669 ubook5_3672
private theorem ubook5_3674:Covers book5_36 48 3 93 24:=
  byIndex 13 ubook5_3668 ubook5_3673
private theorem ubook5_3675:Covers book5_36 1 3 93 24:=
  byTotal 47 ubook5_3625 ubook5_3674
private theorem ubook5_3676:Covers book5_36 1 25 47 45:=
  byIndex 35 (checked 248 73514139694217982 rfl (by decide) (by unfold Allows; decide)) (checked 259 113655331720831280 rfl (by decide) (by unfold Allows; decide))
private theorem ubook5_3677:Covers book5_36 48 25 70 35:=
  checked 258 104780272798869094 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3678:Covers book5_36 71 25 93 30:=
  checked 261 109389815223841661 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3679:Covers book5_36 71 31 93 35:=
  checked 264 135822642967956599 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3680:Covers book5_36 71 25 93 35:=
  byIndex 30 ubook5_3678 ubook5_3679
private theorem ubook5_3681:Covers book5_36 48 25 93 35:=
  byTotal 70 ubook5_3677 ubook5_3680
private theorem ubook5_3682:Covers book5_36 48 36 70 45:=
  checked 264 166190915605179905 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3683:Covers book5_36 71 36 82 40:=
  checked 266 161839408164132106 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3684:Covers book5_36 83 36 93 38:=
  checked 267 158957893690814828 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3685:Covers book5_36 83 39 93 40:=
  checked 268 182152110039411263 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3686:Covers book5_36 83 36 93 40:=
  byIndex 38 ubook5_3684 ubook5_3685
private theorem ubook5_3687:Covers book5_36 71 36 93 40:=
  byTotal 82 ubook5_3683 ubook5_3686
private theorem ubook5_3688:Covers book5_36 71 41 82 45:=
  checked 268 191506731247709509 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3689:Covers book5_36 83 41 88 43:=
  dualCheck 275 193364665749535676 Duo.p6 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3690:Covers book5_36 89 41 91 42:=
  byIndex 41 (checked 269 180356801334671135 rfl (by decide) (by unfold Allows; decide)) (dualCheck 275 196948539903350689 Duo.p6 rfl (by decide) (by unfold Allows; decide))
private theorem ubook5_3691:Covers book5_36 92 41 93 41:=
  checked 269 184364895890670665 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3692:Covers book5_36 92 42 93 42:=
  dualCheck 275 201333985044351818 Duo.p6 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3693:Covers book5_36 92 41 93 42:=
  byIndex 41 ubook5_3691 ubook5_3692
private theorem ubook5_3694:Covers book5_36 89 41 93 42:=
  byTotal 91 ubook5_3690 ubook5_3693
private theorem ubook5_3695:Covers book5_36 89 43 93 43:=
  dualCheck 275 204502010455095304 Duo.p6 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3696:Covers book5_36 89 41 93 43:=
  byIndex 42 ubook5_3694 ubook5_3695
private theorem ubook5_3697:Covers book5_36 83 41 93 43:=
  byTotal 88 ubook5_3689 ubook5_3696
private theorem ubook5_3698:Covers book5_36 83 44 93 45:=
  dualCheck 275 210838061276582275 Duo.p6 rfl (by decide) (by unfold Allows; decide)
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
