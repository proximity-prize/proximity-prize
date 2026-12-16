import ProximityPrize.SubmissionLower.Proof08Tables
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Koala6979.Proof08
noncomputable section
def book7_20:Plan:=pref 20 7 79 41 12 152296436659407479
private theorem ubook7_201:Covers book7_20 1 3 10 5:=
  checked 14 3408047238319069 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_202:Covers book7_20 1 6 10 7:=
  checked 123 1183076532643554 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_203:Covers book7_20 1 3 10 7:=
  byIndex 5 ubook7_201 ubook7_202
private theorem ubook7_204:Covers book7_20 11 3 20 7:=
  checked 90 3311858326495547 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_205:Covers book7_20 1 3 20 7:=
  byTotal 10 ubook7_203 ubook7_204
private theorem ubook7_206:Covers book7_20 1 8 20 12:=
  checked 165 6424626173818254 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_207:Covers book7_20 1 3 20 12:=
  byIndex 7 ubook7_205 ubook7_206
private theorem ubook7_208:Covers book7_20 21 3 40 7:=
  checked 147 3874542184072526 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_209:Covers book7_20 21 8 40 12:=
  checked 207 9731253200689156 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2010:Covers book7_20 21 3 40 12:=
  byIndex 7 ubook7_208 ubook7_209
private theorem ubook7_2011:Covers book7_20 1 3 40 12:=
  byTotal 20 ubook7_207 ubook7_2010
private theorem ubook7_2012:Covers book7_20 1 13 40 22:=
  checked 213 30677096093155614 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2013:Covers book7_20 1 3 40 22:=
  byIndex 12 ubook7_2011 ubook7_2012
private theorem ubook7_2014:Covers book7_20 41 3 60 7:=
  checked 199 4150398361442490 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2015:Covers book7_20 41 8 60 12:=
  checked 228 12978542722222481 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2016:Covers book7_20 41 3 60 12:=
  byIndex 7 ubook7_2014 ubook7_2015
private theorem ubook7_2017:Covers book7_20 61 3 79 7:=
  checked 224 4780564987432261 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2018:Covers book7_20 61 8 79 12:=
  checked 241 15978537205445259 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2019:Covers book7_20 61 3 79 12:=
  byIndex 7 ubook7_2017 ubook7_2018
private theorem ubook7_2020:Covers book7_20 41 3 79 12:=
  byTotal 60 ubook7_2016 ubook7_2019
private theorem ubook7_2021:Covers book7_20 41 13 60 22:=
  checked 243 38866949370263139 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2022:Covers book7_20 61 13 79 17:=
  checked 251 26069037557940182 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2023:Covers book7_20 61 18 79 22:=
  checked 258 47346009976897482 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2024:Covers book7_20 61 13 79 22:=
  byIndex 17 ubook7_2022 ubook7_2023
private theorem ubook7_2025:Covers book7_20 41 13 79 22:=
  byTotal 60 ubook7_2021 ubook7_2024
private theorem ubook7_2026:Covers book7_20 41 3 79 22:=
  byIndex 12 ubook7_2020 ubook7_2025
private theorem ubook7_2027:Covers book7_20 1 3 79 22:=
  byTotal 40 ubook7_2013 ubook7_2026
private theorem ubook7_2028:Covers book7_20 1 23 40 32:=
  checked 248 54726577325196686 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2029:Covers book7_20 1 33 40 41:=
  checked 261 87130593610869844 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2030:Covers book7_20 1 23 40 41:=
  byIndex 32 ubook7_2028 ubook7_2029
private theorem ubook7_2031:Covers book7_20 41 23 60 32:=
  checked 259 76023745404766809 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2032:Covers book7_20 61 23 79 27:=
  checked 263 74873859348082178 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2033:Covers book7_20 61 28 79 32:=
  checked 267 95378013251035022 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2034:Covers book7_20 61 23 79 32:=
  byIndex 27 ubook7_2032 ubook7_2033
private theorem ubook7_2035:Covers book7_20 41 23 79 32:=
  byTotal 60 ubook7_2031 ubook7_2034
private theorem ubook7_2036:Covers book7_20 41 33 60 41:=
  checked 268 120071384303936812 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2037:Covers book7_20 61 33 70 37:=
  checked 270 118943617579910452 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2038:Covers book7_20 71 33 79 35:=
  checked 271 113508923020884612 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2039:Covers book7_20 71 36 79 37:=
  checked 272 132248732972757607 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2040:Covers book7_20 71 33 79 37:=
  byIndex 35 ubook7_2038 ubook7_2039
private theorem ubook7_2041:Covers book7_20 61 33 79 37:=
  byTotal 70 ubook7_2037 ubook7_2040
private theorem ubook7_2042:Covers book7_20 61 38 70 41:=
  checked 272 136325663612987233 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2043:Covers book7_20 71 38 79 39:=
  checked 273 136569385646926206 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2044:Covers book7_20 71 40 75 41:=
  checked 274 144241141812888695 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2045:Covers book7_20 76 40 79 40:=
  checked 274 143644399216097414 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2046:Covers book7_20 76 41 79 41:=
  checked 274 151517309919300505 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2047:Covers book7_20 76 40 79 41:=
  byIndex 40 ubook7_2045 ubook7_2046
private theorem ubook7_2048:Covers book7_20 71 40 79 41:=
  byTotal 75 ubook7_2044 ubook7_2047
private theorem ubook7_2049:Covers book7_20 71 38 79 41:=
  byIndex 39 ubook7_2043 ubook7_2048
private theorem ubook7_2050:Covers book7_20 61 38 79 41:=
  byTotal 70 ubook7_2042 ubook7_2049
private theorem ubook7_2051:Covers book7_20 61 33 79 41:=
  byIndex 37 ubook7_2041 ubook7_2050
private theorem ubook7_2052:Covers book7_20 41 33 79 41:=
  byTotal 60 ubook7_2036 ubook7_2051
private theorem ubook7_2053:Covers book7_20 41 23 79 41:=
  byIndex 32 ubook7_2035 ubook7_2052
private theorem ubook7_2054:Covers book7_20 1 23 79 41:=
  byTotal 40 ubook7_2030 ubook7_2053
private theorem ubook7_2055:Covers book7_20 1 3 79 41:=
  byIndex 22 ubook7_2027 ubook7_2054
private theorem lbook7_201:LowCovers book7_20 1 2 79 21:=
  checkedLow 3242620606009002 rfl (by unfold Allows; decide)
private theorem lbook7_202:LowCovers book7_20 1 22 79 41:=
  checkedLow 11244085928086382 rfl (by unfold Allows; decide)
private theorem lbook7_203:LowCovers book7_20 1 2 79 41:=
  lowIndex 21 lbook7_201 lbook7_202
theorem book7_20_cert:Certified book7_20 ∧ LowCertified book7_20:=
  ⟨ubook7_2055,lbook7_203⟩

def book7_28:Plan:=pref 28 7 73 40 12 126429329365757316
private theorem ubook7_281:Covers book7_28 1 3 19 7:=
  checked 103 2702780869541311 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_282:Covers book7_28 1 8 19 12:=
  checked 219 4320734885264735 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_283:Covers book7_28 1 3 19 12:=
  byIndex 7 ubook7_281 ubook7_282
private theorem ubook7_284:Covers book7_28 20 3 37 12:=
  checked 206 8950142098324475 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_285:Covers book7_28 1 3 37 12:=
  byTotal 19 ubook7_283 ubook7_284
private theorem ubook7_286:Covers book7_28 1 13 37 21:=
  checked 247 22621607550629996 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_287:Covers book7_28 1 3 37 21:=
  byIndex 12 ubook7_285 ubook7_286
private theorem ubook7_288:Covers book7_28 38 3 55 7:=
  checked 236 3118633671425362 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_289:Covers book7_28 38 8 55 12:=
  checked 254 10397612829893672 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2810:Covers book7_28 38 3 55 12:=
  byIndex 7 ubook7_288 ubook7_289
private theorem ubook7_2811:Covers book7_28 56 3 73 7:=
  checked 250 3878747796579834 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2812:Covers book7_28 56 8 73 12:=
  checked 261 13354392883231581 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2813:Covers book7_28 56 3 73 12:=
  byIndex 7 ubook7_2811 ubook7_2812
private theorem ubook7_2814:Covers book7_28 38 3 73 12:=
  byTotal 55 ubook7_2810 ubook7_2813
private theorem ubook7_2815:Covers book7_28 38 13 73 21:=
  checked 264 40716298388790077 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2816:Covers book7_28 38 3 73 21:=
  byIndex 12 ubook7_2814 ubook7_2815
private theorem ubook7_2817:Covers book7_28 1 3 73 21:=
  byTotal 37 ubook7_287 ubook7_2816
private theorem ubook7_2818:Covers book7_28 1 22 37 31:=
  checked 266 43944969903398658 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2819:Covers book7_28 1 32 37 40:=
  checked 274 71286424448291376 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2820:Covers book7_28 1 22 37 40:=
  byIndex 31 ubook7_2818 ubook7_2819
private theorem ubook7_2821:Covers book7_28 38 22 55 31:=
  checked 273 62449407854058635 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2822:Covers book7_28 56 22 73 26:=
  checked 275 53631503885986498 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2823:Covers book7_28 56 27 73 31:=
  checked 277 80913869275552768 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2824:Covers book7_28 56 22 73 31:=
  byIndex 26 ubook7_2822 ubook7_2823
private theorem ubook7_2825:Covers book7_28 38 22 73 31:=
  byTotal 55 ubook7_2821 ubook7_2824
private theorem ubook7_2826:Covers book7_28 38 32 55 40:=
  checked 278 96692453692085807 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2827:Covers book7_28 56 32 64 36:=
  checked 279 99961423984575221 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2828:Covers book7_28 65 32 73 34:=
  checked 280 96721225020525318 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2829:Covers book7_28 65 35 69 36:=
  checked 280 107082889537416478 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2830:Covers book7_28 70 35 73 35:=
  checked 281 98224958256705017 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2831:Covers book7_28 70 36 73 36:=
  checked 281 112638558792395950 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2832:Covers book7_28 70 35 73 36:=
  byIndex 35 ubook7_2830 ubook7_2831
private theorem ubook7_2833:Covers book7_28 65 35 73 36:=
  byTotal 69 ubook7_2829 ubook7_2832
private theorem ubook7_2834:Covers book7_28 65 32 73 36:=
  byIndex 34 ubook7_2828 ubook7_2833
private theorem ubook7_2835:Covers book7_28 56 32 73 36:=
  byTotal 64 ubook7_2827 ubook7_2834
private theorem ubook7_2836:Covers book7_28 56 37 64 40:=
  checked 281 110500067808135222 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2837:Covers book7_28 65 37 73 38:=
  checked 281 116854509102481472 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2838:Covers book7_28 65 39 69 40:=
  checked 281 118883074907360608 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2839:Covers book7_28 70 39 73 39:=
  checked 282 118445068763903107 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2840:Covers book7_28 70 40 73 40:=
  checked 282 125042579284134802 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2841:Covers book7_28 70 39 73 40:=
  byIndex 39 ubook7_2839 ubook7_2840
private theorem ubook7_2842:Covers book7_28 65 39 73 40:=
  byTotal 69 ubook7_2838 ubook7_2841
private theorem ubook7_2843:Covers book7_28 65 37 73 40:=
  byIndex 38 ubook7_2837 ubook7_2842
private theorem ubook7_2844:Covers book7_28 56 37 73 40:=
  byTotal 64 ubook7_2836 ubook7_2843
private theorem ubook7_2845:Covers book7_28 56 32 73 40:=
  byIndex 36 ubook7_2835 ubook7_2844
private theorem ubook7_2846:Covers book7_28 38 32 73 40:=
  byTotal 55 ubook7_2826 ubook7_2845
private theorem ubook7_2847:Covers book7_28 38 22 73 40:=
  byIndex 31 ubook7_2825 ubook7_2846
private theorem ubook7_2848:Covers book7_28 1 22 73 40:=
  byTotal 37 ubook7_2820 ubook7_2847
private theorem ubook7_2849:Covers book7_28 1 3 73 40:=
  byIndex 21 ubook7_2817 ubook7_2848
private theorem lbook7_281:LowCovers book7_28 1 2 73 21:=
  checkedLow 2960859067606644 rfl (by unfold Allows; decide)
private theorem lbook7_282:LowCovers book7_28 1 22 73 40:=
  checkedLow 9689908739129957 rfl (by unfold Allows; decide)
private theorem lbook7_283:LowCovers book7_28 1 2 73 40:=
  lowIndex 21 lbook7_281 lbook7_282
theorem book7_28_cert:Certified book7_28 ∧ LowCertified book7_28:=
  ⟨ubook7_2849,lbook7_283⟩


end
end Koala6979.Proof08
