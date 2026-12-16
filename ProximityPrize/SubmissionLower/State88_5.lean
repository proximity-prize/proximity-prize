import ProximityPrize.SubmissionLower.Proof08Tables
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Koala6979.Proof08
noncomputable section
def book5_30:Plan:=pref 30 5 76 49 15 211661265264679318
private theorem ubook5_301:Covers book5_30 1 3 10 5:=
  checked 14 3408047238319069 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_302:Covers book5_30 1 6 10 8:=
  checked 123 1280403103305261 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_303:Covers book5_30 1 3 10 8:=
  byIndex 5 ubook5_301 ubook5_302
private theorem ubook5_304:Covers book5_30 11 3 19 8:=
  checked 90 3452450327079660 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_305:Covers book5_30 1 3 19 8:=
  byTotal 10 ubook5_303 ubook5_304
private theorem ubook5_306:Covers book5_30 1 9 5 10:=
  checked 178 1739243634732911 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_307:Covers book5_30 1 11 5 11:=
  checked 199 1649136123725935 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_308:Covers book5_30 1 9 5 11:=
  byIndex 10 ubook5_306 ubook5_307
private theorem ubook5_309:Covers book5_30 6 9 10 10:=
  checked 190 1863838152638583 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3010:Covers book5_30 6 11 10 11:=
  checked 207 1803665807839113 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3011:Covers book5_30 6 9 10 11:=
  byIndex 10 ubook5_309 ubook5_3010
private theorem ubook5_3012:Covers book5_30 1 9 10 11:=
  byTotal 5 ubook5_308 ubook5_3011
private theorem ubook5_3013:Covers book5_30 1 12 10 14:=
  checked 207 3734941705712140 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3014:Covers book5_30 1 9 10 14:=
  byIndex 11 ubook5_3012 ubook5_3013
private theorem ubook5_3015:Covers book5_30 11 9 15 10:=
  checked 199 2293888250092054 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3016:Covers book5_30 11 11 15 11:=
  checked 213 2260560928690379 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3017:Covers book5_30 11 9 15 11:=
  byIndex 10 ubook5_3015 ubook5_3016
private theorem ubook5_3018:Covers book5_30 16 9 19 10:=
  checked 207 2783818708068425 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3019:Covers book5_30 16 11 19 11:=
  checked 219 2783145040170751 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3020:Covers book5_30 16 9 19 11:=
  byIndex 10 ubook5_3018 ubook5_3019
private theorem ubook5_3021:Covers book5_30 11 9 19 11:=
  byTotal 15 ubook5_3017 ubook5_3020
private theorem ubook5_3022:Covers book5_30 11 12 19 14:=
  checked 219 4844691485778927 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3023:Covers book5_30 11 9 19 14:=
  byIndex 11 ubook5_3021 ubook5_3022
private theorem ubook5_3024:Covers book5_30 1 9 19 14:=
  byTotal 10 ubook5_3014 ubook5_3023
private theorem ubook5_3025:Covers book5_30 1 3 19 14:=
  byIndex 8 ubook5_305 ubook5_3024
private theorem ubook5_3026:Covers book5_30 20 3 38 8:=
  checked 142 4238052921989289 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3027:Covers book5_30 20 9 24 10:=
  checked 212 3429776842693158 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3028:Covers book5_30 20 11 24 11:=
  checked 223 3454344681194359 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3029:Covers book5_30 20 9 24 11:=
  byIndex 10 ubook5_3027 ubook5_3028
private theorem ubook5_3030:Covers book5_30 25 9 29 10:=
  checked 218 4021840831523315 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3031:Covers book5_30 25 11 29 11:=
  checked 227 4099384150993287 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3032:Covers book5_30 25 9 29 11:=
  byIndex 10 ubook5_3030 ubook5_3031
private theorem ubook5_3033:Covers book5_30 20 9 29 11:=
  byTotal 24 ubook5_3029 ubook5_3032
private theorem ubook5_3034:Covers book5_30 20 12 29 14:=
  checked 227 7104482394437110 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3035:Covers book5_30 20 9 29 14:=
  byIndex 11 ubook5_3033 ubook5_3034
private theorem ubook5_3036:Covers book5_30 30 9 34 10:=
  checked 223 4601863878833568 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3037:Covers book5_30 30 11 34 11:=
  checked 231 4719640300684621 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3038:Covers book5_30 30 9 34 11:=
  byIndex 10 ubook5_3036 ubook5_3037
private theorem ubook5_3039:Covers book5_30 35 9 38 10:=
  checked 227 5045386572133984 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3040:Covers book5_30 35 11 38 11:=
  checked 235 5178798099946828 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3041:Covers book5_30 35 9 38 11:=
  byIndex 10 ubook5_3039 ubook5_3040
private theorem ubook5_3042:Covers book5_30 30 9 38 11:=
  byTotal 34 ubook5_3038 ubook5_3041
private theorem ubook5_3043:Covers book5_30 30 12 38 14:=
  checked 235 8956996048301308 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3044:Covers book5_30 30 9 38 14:=
  byIndex 11 ubook5_3042 ubook5_3043
private theorem ubook5_3045:Covers book5_30 20 9 38 14:=
  byTotal 29 ubook5_3035 ubook5_3044
private theorem ubook5_3046:Covers book5_30 20 3 38 14:=
  byIndex 8 ubook5_3026 ubook5_3045
private theorem ubook5_3047:Covers book5_30 1 3 38 14:=
  byTotal 19 ubook5_3025 ubook5_3046
private theorem ubook5_3048:Covers book5_30 1 15 38 26:=
  checked 224 36665788978355241 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3049:Covers book5_30 1 3 38 26:=
  byIndex 14 ubook5_3047 ubook5_3048
private theorem ubook5_3050:Covers book5_30 39 3 57 8:=
  checked 195 4511450850307561 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3051:Covers book5_30 39 9 43 10:=
  checked 230 5630474682806626 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3052:Covers book5_30 39 11 43 11:=
  checked 237 5810810164869010 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3053:Covers book5_30 39 9 43 11:=
  byIndex 10 ubook5_3051 ubook5_3052
private theorem ubook5_3054:Covers book5_30 44 9 48 10:=
  checked 234 6168954602950873 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3055:Covers book5_30 44 11 48 11:=
  checked 240 6400799851100503 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3056:Covers book5_30 44 9 48 11:=
  byIndex 10 ubook5_3054 ubook5_3055
private theorem ubook5_3057:Covers book5_30 39 9 48 11:=
  byTotal 43 ubook5_3053 ubook5_3056
private theorem ubook5_3058:Covers book5_30 39 12 48 14:=
  checked 240 11056872972717663 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3059:Covers book5_30 39 9 48 14:=
  byIndex 11 ubook5_3057 ubook5_3058
private theorem ubook5_3060:Covers book5_30 49 9 53 10:=
  checked 237 6718934118455862 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3061:Covers book5_30 49 11 53 11:=
  checked 242 7007056141100821 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3062:Covers book5_30 49 9 53 11:=
  byIndex 10 ubook5_3060 ubook5_3061
private theorem ubook5_3063:Covers book5_30 54 9 57 10:=
  checked 240 7127697381966429 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3064:Covers book5_30 54 11 57 11:=
  checked 245 7435836159501127 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3065:Covers book5_30 54 9 57 11:=
  byIndex 10 ubook5_3063 ubook5_3064
private theorem ubook5_3066:Covers book5_30 49 9 57 11:=
  byTotal 53 ubook5_3062 ubook5_3065
private theorem ubook5_3067:Covers book5_30 49 12 57 14:=
  checked 245 12835080637127307 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3068:Covers book5_30 49 9 57 14:=
  byIndex 11 ubook5_3066 ubook5_3067
private theorem ubook5_3069:Covers book5_30 39 9 57 14:=
  byTotal 48 ubook5_3059 ubook5_3068
private theorem ubook5_3070:Covers book5_30 39 3 57 14:=
  byIndex 8 ubook5_3050 ubook5_3069
private theorem ubook5_3071:Covers book5_30 58 3 76 8:=
  checked 221 5251422728605689 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3072:Covers book5_30 58 9 62 10:=
  checked 242 7684792737965451 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3073:Covers book5_30 58 11 62 11:=
  checked 246 8055790297817869 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3074:Covers book5_30 58 9 62 11:=
  byIndex 10 ubook5_3072 ubook5_3073
private theorem ubook5_3075:Covers book5_30 63 9 67 10:=
  checked 244 8231685310651279 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3076:Covers book5_30 63 11 67 11:=
  checked 248 8630787704506599 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3077:Covers book5_30 63 9 67 11:=
  byIndex 10 ubook5_3075 ubook5_3076
private theorem ubook5_3078:Covers book5_30 58 9 67 11:=
  byTotal 62 ubook5_3074 ubook5_3077
private theorem ubook5_3079:Covers book5_30 58 12 67 14:=
  checked 248 14889653363444145 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3080:Covers book5_30 58 9 67 14:=
  byIndex 11 ubook5_3078 ubook5_3079
private theorem ubook5_3081:Covers book5_30 68 9 72 10:=
  checked 246 8768627020599548 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3082:Covers book5_30 68 11 72 11:=
  checked 250 9195480940183892 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3083:Covers book5_30 68 9 72 11:=
  byIndex 10 ubook5_3081 ubook5_3082
private theorem ubook5_3084:Covers book5_30 73 9 76 10:=
  checked 248 9174512807893098 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3085:Covers book5_30 73 11 76 11:=
  checked 252 9622752364975415 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3086:Covers book5_30 73 9 76 11:=
  byIndex 10 ubook5_3084 ubook5_3085
private theorem ubook5_3087:Covers book5_30 68 9 76 11:=
  byTotal 72 ubook5_3083 ubook5_3086
private theorem ubook5_3088:Covers book5_30 68 12 76 14:=
  checked 252 16594380832184487 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3089:Covers book5_30 68 9 76 14:=
  byIndex 11 ubook5_3087 ubook5_3088
private theorem ubook5_3090:Covers book5_30 58 9 76 14:=
  byTotal 67 ubook5_3080 ubook5_3089
private theorem ubook5_3091:Covers book5_30 58 3 76 14:=
  byIndex 8 ubook5_3071 ubook5_3090
private theorem ubook5_3092:Covers book5_30 39 3 76 14:=
  byTotal 57 ubook5_3070 ubook5_3091
private theorem ubook5_3093:Covers book5_30 39 15 57 26:=
  checked 247 48844969748877180 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3094:Covers book5_30 58 15 76 26:=
  checked 254 62966454520222332 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3095:Covers book5_30 39 15 76 26:=
  byTotal 57 ubook5_3093 ubook5_3094
private theorem ubook5_3096:Covers book5_30 39 3 76 26:=
  byIndex 14 ubook5_3092 ubook5_3095
private theorem ubook5_3097:Covers book5_30 1 3 76 26:=
  byTotal 38 ubook5_3049 ubook5_3096
private theorem ubook5_3098:Covers book5_30 1 27 38 38:=
  checked 254 72430583271265570 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3099:Covers book5_30 1 39 38 49:=
  checked 266 132802235949243315 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_30100:Covers book5_30 1 27 38 49:=
  byIndex 38 ubook5_3098 ubook5_3099
private theorem ubook5_30101:Covers book5_30 39 27 57 38:=
  checked 263 101154248763385111 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_30102:Covers book5_30 58 27 76 32:=
  checked 266 92555681025383325 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_30103:Covers book5_30 58 33 76 38:=
  checked 270 130395606002833593 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_30104:Covers book5_30 58 27 76 38:=
  byIndex 32 ubook5_30102 ubook5_30103
private theorem ubook5_30105:Covers book5_30 39 27 76 38:=
  byTotal 57 ubook5_30101 ubook5_30104
private theorem ubook5_30106:Covers book5_30 39 39 57 49:=
  checked 271 161218000803916826 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_30107:Covers book5_30 58 39 67 44:=
  checked 272 154890550631425550 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_30108:Covers book5_30 68 39 76 41:=
  checked 273 150820078547743184 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_30109:Covers book5_30 68 42 76 44:=
  checked 274 173964895043540398 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_30110:Covers book5_30 68 39 76 44:=
  byIndex 41 ubook5_30108 ubook5_30109
private theorem ubook5_30111:Covers book5_30 58 39 76 44:=
  byTotal 67 ubook5_30107 ubook5_30110
private theorem ubook5_30112:Covers book5_30 58 45 67 49:=
  checked 275 185761187613316502 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_30113:Covers book5_30 68 45 72 47:=
  checked 275 188307920465657959 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_30114:Covers book5_30 73 45 76 45:=
  checked 275 192945833090048418 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_30115:Covers book5_30 73 46 76 46:=
  checked 276 194953487033158266 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_30116:Covers book5_30 73 45 76 46:=
  byIndex 45 ubook5_30114 ubook5_30115
private theorem ubook5_30117:Covers book5_30 73 47 76 47:=
  checked 276 197804794530434470 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_30118:Covers book5_30 73 45 76 47:=
  byIndex 46 ubook5_30116 ubook5_30117
private theorem ubook5_30119:Covers book5_30 68 45 76 47:=
  byTotal 72 ubook5_30113 ubook5_30118
private theorem ubook5_30120:Covers book5_30 68 48 72 49:=
  checked 276 198603741569570226 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_30121:Covers book5_30 73 48 76 48:=
  checked 276 200656102027710674 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_30122:Covers book5_30 73 49 76 49:=
  checked 277 208619766936942497 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_30123:Covers book5_30 73 48 76 49:=
  byIndex 48 ubook5_30121 ubook5_30122
private theorem ubook5_30124:Covers book5_30 68 48 76 49:=
  byTotal 72 ubook5_30120 ubook5_30123
private theorem ubook5_30125:Covers book5_30 68 45 76 49:=
  byIndex 47 ubook5_30119 ubook5_30124
private theorem ubook5_30126:Covers book5_30 58 45 76 49:=
  byTotal 67 ubook5_30112 ubook5_30125
private theorem ubook5_30127:Covers book5_30 58 39 76 49:=
  byIndex 44 ubook5_30111 ubook5_30126
private theorem ubook5_30128:Covers book5_30 39 39 76 49:=
  byTotal 57 ubook5_30106 ubook5_30127
private theorem ubook5_30129:Covers book5_30 39 27 76 49:=
  byIndex 38 ubook5_30105 ubook5_30128
private theorem ubook5_30130:Covers book5_30 1 27 76 49:=
  byTotal 38 ubook5_30100 ubook5_30129
private theorem ubook5_30131:Covers book5_30 1 3 76 49:=
  byIndex 26 ubook5_3097 ubook5_30130
private theorem lbook5_301:LowCovers book5_30 1 2 76 25:=
  checkedLow 4351222621869287 rfl (by unfold Allows; decide)
private theorem lbook5_302:LowCovers book5_30 1 26 76 49:=
  checkedLow 14303540880231023 rfl (by unfold Allows; decide)
private theorem lbook5_303:LowCovers book5_30 1 2 76 49:=
  lowIndex 25 lbook5_301 lbook5_302
theorem book5_30_cert:Certified book5_30 ∧ LowCertified book5_30:=
  ⟨ubook5_30131,lbook5_303⟩

def book5_38:Plan:=pref 38 5 144 37 11 210525428391569106
private theorem ubook5_381:Covers book5_38 1 3 36 11:=
  checked 103 12107000108323518 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_382:Covers book5_38 1 12 36 20:=
  checked 243 17474852906788606 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_383:Covers book5_38 1 3 36 20:=
  byIndex 11 ubook5_381 ubook5_382
private theorem ubook5_384:Covers book5_38 37 3 72 11:=
  checked 235 9796773825211574 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_385:Covers book5_38 37 12 72 20:=
  checked 262 32386868283153955 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_386:Covers book5_38 37 3 72 20:=
  byIndex 11 ubook5_384 ubook5_385
private theorem ubook5_387:Covers book5_38 1 3 72 20:=
  byTotal 36 ubook5_383 ubook5_386
private theorem ubook5_388:Covers book5_38 1 21 72 37:=
  checked 264 112507928978340688 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_389:Covers book5_38 1 3 72 37:=
  byIndex 20 ubook5_387 ubook5_388
private theorem ubook5_3810:Covers book5_38 73 3 108 11:=
  checked 259 13222860065447198 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3811:Covers book5_38 73 12 108 20:=
  checked 270 47161160340577317 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3812:Covers book5_38 73 3 108 20:=
  byIndex 11 ubook5_3810 ubook5_3811
private theorem ubook5_3813:Covers book5_38 109 3 144 11:=
  checked 269 16931724559544450 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3814:Covers book5_38 109 12 144 20:=
  checked 275 61742910125740985 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3815:Covers book5_38 109 3 144 20:=
  byIndex 11 ubook5_3813 ubook5_3814
private theorem ubook5_3816:Covers book5_38 73 3 144 20:=
  byTotal 108 ubook5_3812 ubook5_3815
private theorem ubook5_3817:Covers book5_38 73 21 108 29:=
  checked 276 100885513498100090 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3818:Covers book5_38 73 30 108 37:=
  checked 280 158365293376819783 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3819:Covers book5_38 73 21 108 37:=
  byIndex 29 ubook5_3817 ubook5_3818
private theorem ubook5_3820:Covers book5_38 109 21 126 29:=
  checked 279 116451131781496672 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3821:Covers book5_38 127 21 144 25:=
  checked 280 102798672094671417 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3822:Covers book5_38 127 26 144 29:=
  checked 281 132188232649793376 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3823:Covers book5_38 127 21 144 29:=
  byIndex 25 ubook5_3821 ubook5_3822
private theorem ubook5_3824:Covers book5_38 109 21 144 29:=
  byTotal 126 ubook5_3820 ubook5_3823
private theorem ubook5_3825:Covers book5_38 109 30 126 33:=
  checked 281 164238419849579886 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3826:Covers book5_38 109 34 126 37:=
  checked 282 183644305381351457 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3827:Covers book5_38 109 30 126 37:=
  byIndex 33 ubook5_3825 ubook5_3826
private theorem ubook5_3828:Covers book5_38 127 30 135 31:=
  checked 282 148245110837488577 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3829:Covers book5_38 127 32 135 33:=
  checked 283 174666363406960176 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3830:Covers book5_38 127 30 135 33:=
  byIndex 31 ubook5_3828 ubook5_3829
private theorem ubook5_3831:Covers book5_38 136 30 144 31:=
  checked 283 157597408377717790 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3832:Covers book5_38 136 32 140 33:=
  checked 283 181220637830248589 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3833:Covers book5_38 141 32 144 32:=
  checked 283 160994223589743188 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3834:Covers book5_38 141 33 144 33:=
  checked 283 186464057368879319 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3835:Covers book5_38 141 32 144 33:=
  byIndex 32 ubook5_3833 ubook5_3834
private theorem ubook5_3836:Covers book5_38 136 32 144 33:=
  byTotal 140 ubook5_3832 ubook5_3835
private theorem ubook5_3837:Covers book5_38 136 30 144 33:=
  byIndex 31 ubook5_3831 ubook5_3836
private theorem ubook5_3838:Covers book5_38 127 30 144 33:=
  byTotal 135 ubook5_3830 ubook5_3837
private theorem ubook5_3839:Covers book5_38 127 34 135 35:=
  checked 283 181658649921496879 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3840:Covers book5_38 127 36 135 37:=
  checked 283 196132627652554376 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3841:Covers book5_38 127 34 135 37:=
  byIndex 35 ubook5_3839 ubook5_3840
private theorem ubook5_3842:Covers book5_38 136 34 140 35:=
  checked 283 188477189675594023 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3843:Covers book5_38 141 34 144 34:=
  checked 283 190198039423875529 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3844:Covers book5_38 141 35 144 35:=
  checked 284 193129650846105425 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3845:Covers book5_38 141 34 144 35:=
  byIndex 34 ubook5_3843 ubook5_3844
private theorem ubook5_3846:Covers book5_38 136 34 144 35:=
  byTotal 140 ubook5_3842 ubook5_3845
private theorem ubook5_3847:Covers book5_38 136 36 140 37:=
  checked 284 202653058583801518 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3848:Covers book5_38 141 36 144 36:=
  checked 284 196847885910954443 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3849:Covers book5_38 141 37 144 37:=
  checked 284 208521595490769327 rfl (by decide) (by unfold Allows; decide)
private theorem ubook5_3850:Covers book5_38 141 36 144 37:=
  byIndex 36 ubook5_3848 ubook5_3849
private theorem ubook5_3851:Covers book5_38 136 36 144 37:=
  byTotal 140 ubook5_3847 ubook5_3850
private theorem ubook5_3852:Covers book5_38 136 34 144 37:=
  byIndex 35 ubook5_3846 ubook5_3851
private theorem ubook5_3853:Covers book5_38 127 34 144 37:=
  byTotal 135 ubook5_3841 ubook5_3852
private theorem ubook5_3854:Covers book5_38 127 30 144 37:=
  byIndex 33 ubook5_3838 ubook5_3853
private theorem ubook5_3855:Covers book5_38 109 30 144 37:=
  byTotal 126 ubook5_3827 ubook5_3854
private theorem ubook5_3856:Covers book5_38 109 21 144 37:=
  byIndex 29 ubook5_3824 ubook5_3855
private theorem ubook5_3857:Covers book5_38 73 21 144 37:=
  byTotal 108 ubook5_3819 ubook5_3856
private theorem ubook5_3858:Covers book5_38 73 3 144 37:=
  byIndex 20 ubook5_3816 ubook5_3857
private theorem ubook5_3859:Covers book5_38 1 3 144 37:=
  byTotal 72 ubook5_389 ubook5_3858
private theorem lbook5_381:LowCovers book5_38 1 2 72 37:=
  checkedLow 8324068480614043 rfl (by unfold Allows; decide)
private theorem lbook5_382:LowCovers book5_38 73 2 144 19:=
  checkedLow 5121066914359468 rfl (by unfold Allows; decide)
private theorem lbook5_383:LowCovers book5_38 73 20 144 37:=
  checkedLow 19413672597913507 rfl (by unfold Allows; decide)
private theorem lbook5_384:LowCovers book5_38 73 2 144 37:=
  lowIndex 19 lbook5_382 lbook5_383
private theorem lbook5_385:LowCovers book5_38 1 2 144 37:=
  lowTotal 72 lbook5_381 lbook5_384
theorem book5_38_cert:Certified book5_38 ∧ LowCertified book5_38:=
  ⟨ubook5_3859,lbook5_385⟩


end
end Koala6979.Proof08
