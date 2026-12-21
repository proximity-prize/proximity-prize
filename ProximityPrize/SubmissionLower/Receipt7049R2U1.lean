import ProximityPrize.SubmissionLower.Bundle7049R1
import ProximityPrize.SubmissionLower.Bundle7049R13
import ProximityPrize.SubmissionLower.Bundle7049R14
import ProximityPrize.SubmissionLower.Bundle7049R18
import ProximityPrize.SubmissionLower.Bundle7049R21
import ProximityPrize.SubmissionLower.Bundle7049R26
import ProximityPrize.SubmissionLower.Bundle7049R27
import ProximityPrize.SubmissionLower.Bundle7049R29
import ProximityPrize.SubmissionLower.Bundle7049R31
import ProximityPrize.SubmissionLower.Bundle7049R34
import ProximityPrize.SubmissionLower.Bundle7049R4

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 65000000
set_option maxRecDepth 24000
namespace Koala7049
open Koala7000.Anchor25QCert
noncomputable section
private def pr9_2_1 : Nat → Ticket 9 2 1
  | 0 => entry 510 c366_144_69 c357_142_68
  | 1 => entry 6297 c380_144_69 c371_142_68
  | 2 => entry 6604 c408_144_69 c399_142_68
  | 3 => entry 2746 c352_144_69 c343_142_68
  | 4 => entry 3018 c275_90_42 c266_88_41
  | 5 => entry 3040 c275_90_42 c266_88_41
  | 6 => entry 3022 c275_90_42 c266_88_41
  | 7 => entry 3140 c275_90_42 c266_88_41
  | 8 => entry 3797 c275_90_42 c266_88_41
  | 9 => entry 4045 c275_90_42 c266_88_41
  | 10 => entry 2346 c299_96_46 c290_94_45
  | 11 => entry 2010 c366_144_69 c357_142_68
  | _ => entry 4245 c275_90_42 c266_88_41
private def pr9_2_1i : List AQInterval := [⟨11, 382, 17, 1183153, 1233852, 41541790605, 27178103685, 0⟩, ⟨1, 377, 16, 1233853, 1255799, 201283901125, 187553457660, 0⟩, ⟨2, 406, 17, 1255800, 1278498, 0, 0, 0⟩, ⟨3, 354, 14, 1278499, 1329870, 120539491019, 109984477299, 0⟩, ⟨8, 277, 11, 1329871, 1353916, 0, 0, 0⟩, ⟨7, 280, 11, 1353917, 1402108, 0, 0, 0⟩, ⟨6, 276, 10, 1402109, 1475346, 67796555734, 65141385251, 0⟩, ⟨7, 272, 9, 1475347, 1588248, 69893187553, 67582327743, 0⟩, ⟨8, 277, 9, 1588249, 1774668, 11192612763, 8961803964, 0⟩, ⟨12, 256, 6, 1774669, 2160529, 198408622967, 196841414030, 0⟩, ⟨10, 220, 0, 2160530, 8400000, 0, 0, 0⟩]
private theorem pr9_2_1ok : Graded 9 2 1 :=
  ⟨13, pr9_2_1, pr9_2_1i, by decide +kernel⟩

private def pr10_2_1 : Nat → Ticket 10 2 1
  | 0 => entry 4585 c367_132_66 c357_130_65
  | 1 => entry 7988 c367_132_66 c357_130_65
  | _ => entry 3474 c367_132_66 c357_130_65
private def pr10_2_1i : List AQInterval := [⟨0, 373, 15, 1314224, 1369133, 11725137270, 1244074995, 0⟩, ⟨1, 366, 14, 1369134, 1488444, 142141580761, 132290126491, 0⟩, ⟨2, 374, 13, 1488445, 1587150, 145909365659, 136643814094, 0⟩, ⟨2, 372, 12, 1587151, 1720344, 119524740750, 111207057267, 0⟩, ⟨0, 371, 11, 1720345, 1942157, 128270074861, 120735722988, 0⟩, ⟨1, 341, 7, 1942158, 2418101, 850994467958, 845645826128, 0⟩, ⟨2, 270, 0, 2418102, 8400000, 0, 0, 0⟩]
private theorem pr10_2_1ok : Graded 10 2 1 :=
  ⟨3, pr10_2_1, pr10_2_1i, by decide +kernel⟩

private def pr11_2_1 : Nat → Ticket 11 2 1
  | 0 => entry 6607 c400_144_69 c389_142_68
  | 1 => entry 8721 c400_144_69 c389_142_68
  | 2 => entry 3793 c400_144_69 c389_142_68
  | 3 => entry 5125 c413_144_69 c402_142_68
  | 4 => entry 5006 c400_144_69 c389_142_68
  | _ => entry 2874 c400_144_69 c389_142_68
private def pr11_2_1i : List AQInterval := [⟨0, 405, 15, 1445295, 1533968, 0, 0, 0⟩, ⟨1, 392, 13, 1533969, 1700118, 341550941376, 329842418547, 0⟩, ⟨2, 413, 13, 1700119, 1837346, 0, 0, 0⟩, ⟨3, 411, 11, 1837347, 2058899, 500212605397, 489579940862, 0⟩, ⟨0, 381, 8, 2058900, 2481391, 907126011646, 899436140815, 0⟩, ⟨5, 294, 0, 2481392, 8400000, 0, 0, 0⟩]
private theorem pr11_2_1ok : Graded 11 2 1 :=
  ⟨6, pr11_2_1, pr11_2_1i, by decide +kernel⟩

private def pr12_2_1 : Nat → Ticket 12 2 1
  | 0 => entry 2529 c267_96_46 c255_94_45
  | 1 => entry 3338 c267_96_46 c255_94_45
  | 2 => entry 4406 c267_96_46 c255_94_45
  | _ => entry 4606 c267_96_46 c255_94_45
private def pr12_2_1i : List AQInterval := [⟨0, 272, 9, 1576366, 1649290, 84171466205, 81598994619, 0⟩, ⟨1, 274, 9, 1649291, 1776403, 11613011798, 9181538943, 0⟩, ⟨1, 272, 8, 1776404, 1978567, 40704008692, 38539812523, 0⟩, ⟨3, 257, 6, 1978568, 2369772, 170384731475, 168713998505, 0⟩, ⟨2, 193, 0, 2369773, 8400000, 717828650000, 717584588259, 0⟩]
private theorem pr12_2_1ok : Graded 12 2 1 :=
  ⟨4, pr12_2_1, pr12_2_1i, by decide +kernel⟩

private def pr13_2_1 : Nat → Ticket 13 2 1
  | 0 => entry 465 c342_123_60 c329_121_59
  | 1 => entry 4271 c342_123_60 c329_121_59
  | 2 => entry 2452 c342_123_60 c329_121_59
  | _ => entry 4771 c342_123_60 c329_121_59
private def pr13_2_1i : List AQInterval := [⟨0, 371, 12, 1707437, 1830717, 53006859741, 45685767360, 0⟩, ⟨1, 367, 11, 1830718, 1983545, 60572493748, 54035050979, 0⟩, ⟨1, 346, 9, 1983546, 2225022, 202504880841, 197347068975, 0⟩, ⟨3, 333, 7, 2225023, 2598776, 445832266619, 441659010518, 0⟩, ⟨2, 251, 0, 2598777, 8400000, 1564336250000, 1563804375675, 0⟩]
private theorem pr13_2_1ok : Graded 13 2 1 :=
  ⟨4, pr13_2_1, pr13_2_1i, by decide +kernel⟩

private def pr14_2_1 : Nat → Ticket 14 2 1
  | 0 => entry 363 c267_96_46 c253_94_45
  | 1 => entry 3338 c267_96_46 c253_94_45
  | 2 => entry 4406 c267_96_46 c253_94_45
  | _ => entry 5815 c267_96_46 c253_94_45
private def pr14_2_1i : List AQInterval := [⟨1, 280, 8, 1838508, 1990778, 63144010785, 60854008071, 0⟩, ⟨1, 270, 7, 1990779, 2228459, 85109920563, 83179812218, 0⟩, ⟨2, 266, 6, 2228460, 2661857, 82553523746, 80946427930, 0⟩, ⟨3, 191, 0, 2661858, 8400000, 701761700000, 701523101022, 0⟩]
private theorem pr14_2_1ok : Graded 14 2 1 :=
  ⟨4, pr14_2_1, pr14_2_1i, by decide +kernel⟩

private def pr15_2_1 : Nat → Ticket 15 2 1
  | 0 => entry 363 c267_96_46 c252_94_45
  | 1 => entry 3338 c267_96_46 c252_94_45
  | _ => entry 4406 c267_96_46 c252_94_45
private def pr15_2_1i : List AQInterval := [⟨1, 289, 8, 1969579, 2183084, 17495242587, 15206220246, 0⟩, ⟨1, 266, 6, 2183085, 2502100, 142217589537, 140522924919, 0⟩, ⟨2, 262, 5, 2502101, 3108170, 114748859006, 113398688831, 0⟩, ⟨1, 196, 0, 3108171, 8400000, 0, 0, 0⟩]
private theorem pr15_2_1ok : Graded 15 2 1 :=
  ⟨3, pr15_2_1, pr15_2_1i, by decide +kernel⟩

private def pr16_2_1 : Nat → Ticket 16 2 1
  | 0 => entry 363 c267_96_46 c251_94_45
  | 1 => entry 3338 c267_96_46 c251_94_45
  | _ => entry 4406 c267_96_46 c251_94_45
private def pr16_2_1i : List AQInterval := [⟨0, 295, 8, 2100650, 2281085, 0, 0, 0⟩, ⟨1, 269, 6, 2281086, 2607483, 92919331476, 91274936742, 0⟩, ⟨2, 265, 5, 2607484, 3226821, 73647382647, 72330076141, 0⟩, ⟨1, 196, 0, 3226822, 8400000, 0, 0, 0⟩]
private theorem pr16_2_1ok : Graded 16 2 1 :=
  ⟨3, pr16_2_1, pr16_2_1i, by decide +kernel⟩

private def pr17_2_1 : Nat → Ticket 17 2 1
  | 0 => entry 484 c356_128_63 c339_126_62
  | _ => entry 4449 c356_128_63 c339_126_62
private def pr17_2_1i : List AQInterval := [⟨1, 378, 9, 2231721, 2452616, 262076100759, 255875248725, 0⟩, ⟨1, 390, 9, 2452617, 2713615, 189733594121, 183472134741, 0⟩, ⟨1, 364, 7, 2713616, 3176213, 195075084138, 190641533013, 0⟩, ⟨1, 275, 1, 3176214, 8400000, 1488381082194, 1487221605354, 0⟩]
private theorem pr17_2_1ok : Graded 17 2 1 :=
  ⟨2, pr17_2_1, pr17_2_1i, by decide +kernel⟩

private def pr18_2_1 : Nat → Ticket 18 2 1
  | 0 => entry 484 c356_128_63 c338_126_62
  | 1 => entry 3371 c356_128_63 c338_126_62
  | _ => entry 4449 c356_128_63 c338_126_62
private def pr18_2_1i : List AQInterval := [⟨0, 386, 9, 2362792, 2609364, 160316436543, 154178774223, 0⟩, ⟨1, 360, 7, 2609365, 2928066, 290750547381, 286215146927, 0⟩, ⟨2, 356, 6, 2928067, 3487965, 352147452949, 348234827452, 0⟩, ⟨1, 263, 0, 3487966, 8400000, 1737129400000, 1736538776004, 0⟩]
private theorem pr18_2_1ok : Graded 18 2 1 :=
  ⟨3, pr18_2_1, pr18_2_1i, by decide +kernel⟩

private def pr19_2_1 : Nat → Ticket 19 2 1
  | 0 => entry 465 c342_123_60 c323_121_59
  | 1 => entry 4271 c342_123_60 c323_121_59
  | _ => entry 4771 c342_123_60 c323_121_59
private def pr19_2_1i : List AQInterval := [⟨0, 368, 8, 2493863, 2763835, 155195103135, 150390788844, 0⟩, ⟨2, 338, 6, 2763836, 3190829, 405025246969, 401449415153, 0⟩, ⟨2, 337, 5, 3190830, 3941766, 429750323570, 337724562148, 0⟩, ⟨1, 251, 0, 3941767, 8400000, 0, 0, 0⟩]
private theorem pr19_2_1ok : Graded 19 2 1 :=
  ⟨3, pr19_2_1, pr19_2_1i, by decide +kernel⟩

private def pr20_2_1 : Nat → Ticket 20 2 1
  | 0 => entry 363 c267_96_46 c247_94_45
  | 1 => entry 4406 c267_96_46 c247_94_45
  | _ => entry 4606 c267_96_46 c247_94_45
private def pr20_2_1i : List AQInterval := [⟨0, 290, 6, 2624934, 2980423, 46459706877, 44731553772, 0⟩, ⟨2, 257, 4, 2980424, 3683388, 179851213669, 178722334534, 0⟩, ⟨1, 194, 0, 3683389, 8400000, 685053200000, 684820281912, 0⟩]
private theorem pr20_2_1ok : Graded 20 2 1 :=
  ⟨3, pr20_2_1, pr20_2_1i, by decide +kernel⟩

private def pr21_2_1 : Nat → Ticket 21 2 1
  | 0 => entry 3338 c267_96_46 c246_94_45
  | _ => entry 4406 c267_96_46 c246_94_45
private def pr21_2_1i : List AQInterval := [⟨0, 268, 5, 2756005, 3115159, 83599597222, 82250602376, 0⟩, ⟨1, 262, 4, 3115160, 3882545, 157154904297, 156026253676, 0⟩, ⟨1, 195, 0, 3882546, 8400000, 684855800000, 684622949028, 0⟩]
private theorem pr21_2_1ok : Graded 21 2 1 :=
  ⟨2, pr21_2_1, pr21_2_1i, by decide +kernel⟩

private def pr22_2_1 : Nat → Ticket 22 2 1
  | 0 => entry 3338 c267_96_46 c245_94_45
  | _ => entry 4406 c267_96_46 c245_94_45
private def pr22_2_1i : List AQInterval := [⟨0, 272, 5, 2887076, 3283609, 47198109006, 45870906086, 0⟩, ⟨1, 265, 4, 3283610, 4106514, 81670601376, 80605231555, 0⟩, ⟨0, 197, 0, 4106515, 8400000, 689809600000, 689575064736, 0⟩]
private theorem pr22_2_1ok : Graded 22 2 1 :=
  ⟨2, pr22_2_1, pr22_2_1i, by decide +kernel⟩

private def pr23_2_1 : Nat → Ticket 23 2 1
  | 0 => entry 363 c267_96_46 c244_94_45
  | _ => entry 4406 c267_96_46 c244_94_45
private def pr23_2_1i : List AQInterval := [⟨0, 286, 5, 3018147, 3464197, 97896847065, 96423015660, 0⟩, ⟨1, 269, 4, 3464198, 4320185, 54645601375, 8907473422, 0⟩, ⟨1, 197, 0, 4320186, 8400000, 679234600000, 679003660236, 0⟩]
private theorem pr23_2_1ok : Graded 23 2 1 :=
  ⟨2, pr23_2_1, pr23_2_1i, by decide +kernel⟩

private def pr24_2_1 : Nat → Ticket 24 2 1
  | 0 => entry 363 c267_96_46 c243_94_45
  | _ => entry 4406 c267_96_46 c243_94_45
private def pr24_2_1i : List AQInterval := [⟨0, 289, 5, 3149218, 3609401, 58534369725, 57092027709, 0⟩, ⟨1, 273, 4, 3609402, 4490851, 27620601375, 0, 0⟩, ⟨1, 197, 0, 4490852, 8400000, 673829600000, 673600497936, 0⟩]
private theorem pr24_2_1ok : Graded 24 2 1 :=
  ⟨2, pr24_2_1, pr24_2_1i, by decide +kernel⟩

private def pr25_2_1 : Nat → Ticket 25 2 1
  | 0 => entry 2529 c267_96_46 c242_94_45
  | 1 => entry 4406 c267_96_46 c242_94_45
  | _ => entry 5906 c267_96_46 c242_94_45
private def pr25_2_1i : List AQInterval := [⟨0, 267, 4, 3280289, 3768068, 173224157834, 172052920513, 0⟩, ⟨2, 254, 3, 3768069, 4879354, 225119580208, 224228225396, 0⟩, ⟨1, 196, 0, 4879355, 8400000, 0, 0, 0⟩]
private theorem pr25_2_1ok : Graded 25 2 1 :=
  ⟨3, pr25_2_1, pr25_2_1i, by decide +kernel⟩

private def pr26_2_1 : Nat → Ticket 26 2 1
  | 0 => entry 2529 c267_96_46 c241_94_45
  | 1 => entry 4406 c267_96_46 c241_94_45
  | _ => entry 5815 c267_96_46 c241_94_45
private def pr26_2_1i : List AQInterval := [⟨0, 269, 4, 3411360, 3945946, 96531963669, 95431413079, 0⟩, ⟨1, 259, 3, 3945947, 5173802, 178030287209, 177160536558, 0⟩, ⟨2, 196, 0, 5173803, 8400000, 0, 0, 0⟩]
private theorem pr26_2_1ok : Graded 26 2 1 :=
  ⟨3, pr26_2_1, pr26_2_1i, by decide +kernel⟩

private def pr27_2_1 : Nat → Ticket 27 2 1
  | 0 => entry 465 c342_123_60 c315_121_59
  | 1 => entry 4271 c342_123_60 c315_121_59
  | _ => entry 4471 c342_123_60 c315_121_59
private def pr27_2_1i : List AQInterval := [⟨0, 375, 6, 3542431, 3999953, 33238774332, 29771262146, 0⟩, ⟨2, 336, 4, 3999954, 4882087, 393673876777, 391284270723, 0⟩, ⟨1, 250, 0, 4882088, 8400000, 1439974250000, 1439484658755, 0⟩]
private theorem pr27_2_1ok : Graded 27 2 1 :=
  ⟨3, pr27_2_1, pr27_2_1i, by decide +kernel⟩

private def pr28_2_1 : Nat → Ticket 28 2 1
  | 0 => entry 484 c356_128_63 c328_126_62
  | 1 => entry 4449 c356_128_63 c328_126_62
  | _ => entry 4949 c356_128_63 c328_126_62
private def pr28_2_1i : List AQInterval := [⟨0, 391, 6, 3673502, 4191381, 41162429895, 37257218319, 0⟩, ⟨2, 350, 4, 4191382, 5146135, 450440118793, 447745183678, 0⟩, ⟨1, 263, 0, 5146136, 8400000, 1650080700000, 1649519672562, 0⟩]
private theorem pr28_2_1ok : Graded 28 2 1 :=
  ⟨3, pr28_2_1, pr28_2_1i, by decide +kernel⟩

private def pr29_2_1 : Nat → Ticket 29 2 1
  | 0 => entry 484 c356_128_63 c327_126_62
  | _ => entry 4449 c356_128_63 c327_126_62
private def pr29_2_1i : List AQInterval := [⟨0, 395, 6, 3804573, 4307033, 0, 0, 0⟩, ⟨1, 355, 4, 4307034, 5314883, 410311502349, 407617071403, 0⟩, ⟨1, 263, 0, 5314884, 8400000, 1640457450000, 1639899694467, 0⟩]
private theorem pr29_2_1ok : Graded 29 2 1 :=
  ⟨2, pr29_2_1, pr29_2_1i, by decide +kernel⟩

private def pr30_2_1 : Nat → Ticket 30 2 1
  | 0 => entry 484 c356_128_63 c326_126_62
  | _ => entry 4449 c356_128_63 c326_126_62
private def pr30_2_1i : List AQInterval := [⟨1, 376, 5, 3935644, 4504658, 437234341015, 433642800859, 0⟩, ⟨1, 360, 4, 4504659, 5600852, 291218251785, 288603811925, 0⟩, ⟨1, 263, 0, 5600853, 8400000, 1621650400000, 1621099038864, 0⟩]
private theorem pr30_2_1ok : Graded 30 2 1 :=
  ⟨2, pr30_2_1, pr30_2_1i, by decide +kernel⟩

private def pr31_2_1 : Nat → Ticket 31 2 1
  | 0 => entry 544 c400_144_69 c369_142_68
  | 1 => entry 5006 c400_144_69 c369_142_68
  | _ => entry 5506 c400_144_69 c369_142_68
private def pr31_2_1i : List AQInterval := [⟨0, 436, 6, 4066715, 4628772, 177650721154, 172054169599, 0⟩, ⟨2, 392, 4, 4628773, 5656229, 756272442392, 752373778621, 0⟩, ⟨1, 295, 0, 5656230, 8400000, 2339972550000, 2339176959333, 0⟩]
private theorem pr31_2_1ok : Graded 31 2 1 :=
  ⟨3, pr31_2_1, pr31_2_1i, by decide +kernel⟩

private def pr32_2_1 : Nat → Ticket 32 2 1
  | 0 => entry 499 c367_132_66 c335_130_65
  | _ => entry 4585 c367_132_66 c335_130_65
private def pr32_2_1i : List AQInterval := [⟨0, 394, 5, 4197786, 4856814, 314667441605, 310878344704, 0⟩, ⟨1, 375, 4, 4856815, 6051243, 174413634901, 171665619020, 0⟩, ⟨1, 270, 0, 6051244, 8400000, 0, 0, 0⟩]
private theorem pr32_2_1ok : Graded 32 2 1 :=
  ⟨2, pr32_2_1, pr32_2_1i, by decide +kernel⟩

private def pr33_2_1 : Nat → Ticket 33 2 1
  | 0 => entry 2874 c400_144_69 c367_142_68
  | _ => entry 5006 c400_144_69 c367_142_68
private def pr33_2_1i : List AQInterval := [⟨0, 411, 5, 4328857, 4920213, 294834897661, 290338282265, 0⟩, ⟨1, 399, 4, 4920214, 6094350, 423221229496, 419585299297, 0⟩, ⟨1, 295, 0, 6094351, 8400000, 2304038700000, 2303255326842, 0⟩]
private theorem pr33_2_1ok : Graded 33 2 1 :=
  ⟨2, pr33_2_1, pr33_2_1i, by decide +kernel⟩

private def pr34_2_1 : Nat → Ticket 34 2 1
  | 0 => entry 544 c400_144_69 c366_142_68
  | _ => entry 5006 c400_144_69 c366_142_68
private def pr34_2_1i : List AQInterval := [⟨0, 425, 5, 4459928, 5126605, 532438210521, 527471585772, 0⟩, ⟨1, 404, 4, 5126606, 6375532, 270609942452, 267076201956, 0⟩, ⟨1, 294, 0, 6375533, 8400000, 0, 0, 0⟩]
private theorem pr34_2_1ok : Graded 34 2 1 :=
  ⟨2, pr34_2_1, pr34_2_1i, by decide +kernel⟩

private def pr35_2_1 : Nat → Ticket 35 2 1
  | 0 => entry 3039 c305_96_46 c270_94_45
  | 1 => entry 4558 c305_96_46 c270_94_45
  | _ => entry 6837 c305_96_46 c270_94_45
private def pr35_2_1i : List AQInterval := [⟨1, 322, 4, 4590999, 5063009, 108725796506, 107367687467, 0⟩, ⟨1, 334, 4, 5063010, 5802816, 0, 0, 0⟩, ⟨2, 283, 2, 5802817, 8400000, 280843001829, 280109775509, 0⟩]
private theorem pr35_2_1ok : Graded 35 2 1 :=
  ⟨3, pr35_2_1, pr35_2_1i, by decide +kernel⟩

private def pr36_2_1 : Nat → Ticket 36 2 1
  | 0 => entry 363 c267_96_46 c231_94_45
  | _ => entry 5815 c267_96_46 c231_94_45
private def pr36_2_1i : List AQInterval := [⟨1, 280, 3, 4722070, 5724997, 152864054737, 151936965449, 0⟩, ⟨1, 257, 2, 5724998, 8400000, 100034145955, 99477551369, 0⟩]
private theorem pr36_2_1ok : Graded 36 2 1 :=
  ⟨2, pr36_2_1, pr36_2_1i, by decide +kernel⟩

private def pr37_2_1 : Nat → Ticket 37 2 1
  | 0 => entry 363 c267_96_46 c230_94_45
  | _ => entry 5815 c267_96_46 c230_94_45
private def pr37_2_1i : List AQInterval := [⟨0, 283, 3, 4853141, 5892954, 69119495524, 68253467414, 0⟩, ⟨1, 223, 1, 5892955, 8400000, 397629057740, 397220398004, 0⟩]
private theorem pr37_2_1ok : Graded 37 2 1 :=
  ⟨2, pr37_2_1, pr37_2_1i, by decide +kernel⟩

private def pr38_2_1 : Nat → Ticket 38 2 1
  | 0 => entry 363 c267_96_46 c229_94_45
  | _ => entry 5815 c267_96_46 c229_94_45
private def pr38_2_1i : List AQInterval := [⟨0, 285, 3, 4984212, 6046067, 43483352414, 42631546504, 0⟩, ⟨1, 225, 1, 6046068, 8400000, 391725855420, 391317349092, 0⟩]
private theorem pr38_2_1ok : Graded 38 2 1 :=
  ⟨2, pr38_2_1, pr38_2_1i, by decide +kernel⟩

private def pr39_2_1 : Nat → Ticket 39 2 1
  | 0 => entry 363 c267_96_46 c228_94_45
  | _ => entry 5815 c267_96_46 c228_94_45
private def pr39_2_1i : List AQInterval := [⟨0, 287, 3, 5115283, 6167330, 17811959329, 16974406780, 0⟩, ⟨1, 225, 1, 6167331, 8400000, 376009057740, 375607748804, 0⟩]
private theorem pr39_2_1ok : Graded 39 2 1 :=
  ⟨2, pr39_2_1, pr39_2_1i, by decide +kernel⟩

private def pr40_2_1 : Nat → Ticket 40 2 1
  | 0 => entry 3236 c342_123_60 c302_121_59
  | _ => entry 4271 c342_123_60 c302_121_59
private def pr40_2_1i : List AQInterval := [⟨1, 333, 3, 5246354, 6297708, 386462438285, 384643779254, 0⟩, ⟨1, 319, 2, 6297709, 8400000, 626073793049, 624696823615, 0⟩]
private theorem pr40_2_1ok : Graded 40 2 1 :=
  ⟨2, pr40_2_1, pr40_2_1i, by decide +kernel⟩

private def pr41_2_1 : Nat → Ticket 41 2 1
  | _ => entry 3236 c342_123_60 c301_121_59
private def pr41_2_1i : List AQInterval := [⟨0, 337, 3, 5377425, 6535006, 302372411180, 300600635871, 0⟩, ⟨0, 324, 2, 6535007, 8400000, 622534670649, 621141006909, 0⟩]
private theorem pr41_2_1ok : Graded 41 2 1 :=
  ⟨1, pr41_2_1, pr41_2_1i, by decide +kernel⟩

private def pr42_2_1 : Nat → Ticket 42 2 1
  | _ => entry 3236 c342_123_60 c300_121_59
private def pr42_2_1i : List AQInterval := [⟨0, 339, 3, 5508496, 6715140, 259517822660, 257769791234, 0⟩, ⟨0, 327, 2, 6715141, 8400000, 603525513226, 602132381620, 0⟩]
private theorem pr42_2_1ok : Graded 42 2 1 :=
  ⟨1, pr42_2_1, pr42_2_1i, by decide +kernel⟩

private def pr43_2_1 : Nat → Ticket 43 2 1
  | 0 => entry 544 c400_144_69 c357_142_68
  | _ => entry 3793 c400_144_69 c357_142_68
private def pr43_2_1i : List AQInterval := [⟨0, 427, 4, 5639567, 6670770, 381792749168, 377906973267, 0⟩, ⟨1, 406, 3, 6670771, 8400000, 446860855016, 443996328156, 0⟩]
private theorem pr43_2_1ok : Graded 43 2 1 :=
  ⟨2, pr43_2_1, pr43_2_1i, by decide +kernel⟩

private def pr44_2_1 : Nat → Ticket 44 2 1
  | 0 => entry 2746 c299_96_46 c255_94_45
  | _ => entry 4783 c299_96_46 c255_94_45
private def pr44_2_1i : List AQInterval := [⟨0, 312, 3, 5770638, 6588061, 34367592305, 33430908625, 0⟩, ⟨1, 288, 2, 6588062, 8400000, 200477716275, 199783356511, 0⟩]
private theorem pr44_2_1ok : Graded 44 2 1 :=
  ⟨2, pr44_2_1, pr44_2_1i, by decide +kernel⟩

private def pr45_2_1 : Nat → Ticket 45 2 1
  | 0 => entry 3236 c342_123_60 c297_121_59
  | _ => entry 4271 c342_123_60 c297_121_59
private def pr45_2_1i : List AQInterval := [⟨0, 345, 3, 5901709, 7173680, 73397891953, 71768505634, 0⟩, ⟨1, 332, 2, 7173681, 8400000, 515938670649, 514581249549, 0⟩]
private theorem pr45_2_1ok : Graded 45 2 1 :=
  ⟨2, pr45_2_1, pr45_2_1i, by decide +kernel⟩

private def pr46_2_1 : Nat → Ticket 46 2 1
  | 0 => entry 365 c275_90_42 c229_88_41
  | _ => entry 3430 c299_96_46 c253_94_45
private def pr46_2_1i : List AQInterval := [⟨0, 309, 3, 6032780, 6832838, 0, 0, 0⟩, ⟨1, 292, 2, 6832839, 8400000, 193589856760, 192890236380, 0⟩]
private theorem pr46_2_1ok : Graded 46 2 1 :=
  ⟨2, pr46_2_1, pr46_2_1i, by decide +kernel⟩

private def pr47_2_1 : Nat → Ticket 47 2 1
  | 0 => entry 2709 c275_90_42 c228_88_41
  | _ => entry 2946 c299_96_46 c252_94_45
private def pr47_2_1i : List AQInterval := [⟨0, 264, 2, 6163851, 7171312, 147217474315, 146667497047, 0⟩, ⟨1, 299, 2, 7171313, 8400000, 200872483118, 200151497478, 0⟩]
private theorem pr47_2_1ok : Graded 47 2 1 :=
  ⟨2, pr47_2_1, pr47_2_1i, by decide +kernel⟩

private def pr48_2_1 : Nat → Ticket 48 2 1
  | 0 => entry 2464 c275_90_42 c227_88_41
  | 1 => entry 3207 c299_96_46 c251_94_45
  | _ => entry 2664 c275_90_42 c227_88_41
private def pr48_2_1i : List AQInterval := [⟨2, 267, 2, 6294922, 7487648, 136945620133, 136395794675, 0⟩, ⟨1, 304, 2, 7487649, 8400000, 198480169060, 197748764460, 0⟩]
private theorem pr48_2_1ok : Graded 48 2 1 :=
  ⟨3, pr48_2_1, pr48_2_1i, by decide +kernel⟩

private def pr49_2_1 : Nat → Ticket 49 2 1
  | 0 => entry 465 c342_123_60 c293_121_59
  | _ => entry 7440 c342_123_60 c293_121_59
private def pr49_2_1i : List AQInterval := [⟨0, 364, 3, 6425993, 7801316, 39856226873, 38146295762, 0⟩, ⟨1, 290, 1, 7801317, 8400000, 832914477158, 832053735232, 0⟩]
private theorem pr49_2_1ok : Graded 49 2 1 :=
  ⟨2, pr49_2_1, pr49_2_1i, by decide +kernel⟩

private def pr50_2_1 : Nat → Ticket 50 2 1
  | 0 => entry 2733 c395_123_60 c345_121_59
  | 1 => entry 4761 c395_123_60 c345_121_59
  | _ => entry 4961 c395_123_60 c345_121_59
private def pr50_2_1i : List AQInterval := [⟨0, 433, 4, 6557064, 7141802, 13309345851, 10584903666, 0⟩, ⟨2, 404, 3, 7141803, 8400000, 309205741049, 307056007579, 0⟩]
private theorem pr50_2_1ok : Graded 50 2 1 :=
  ⟨3, pr50_2_1, pr50_2_1i, by decide +kernel⟩

private def pr51_2_1 : Nat → Ticket 51 2 1
  | _ => entry 363 c267_96_46 c216_94_45
private def pr51_2_1i : List AQInterval := [⟨0, 274, 2, 6688135, 8400000, 22425372469, 21876399544, 0⟩]
private theorem pr51_2_1ok : Graded 51 2 1 :=
  ⟨1, pr51_2_1, pr51_2_1i, by decide +kernel⟩

private def pr52_2_1 : Nat → Ticket 52 2 1
  | _ => entry 363 c267_96_46 c215_94_45
private def pr52_2_1i : List AQInterval := [⟨0, 273, 2, 6819206, 8400000, 0, 0, 0⟩]
private theorem pr52_2_1ok : Graded 52 2 1 :=
  ⟨1, pr52_2_1, pr52_2_1i, by decide +kernel⟩

private def pr53_2_1 : Nat → Ticket 53 2 1
  | _ => entry 2154 c275_90_42 c222_88_41
private def pr53_2_1i : List AQInterval := [⟨0, 276, 2, 6950277, 8400000, 40076282694, 39569429054, 0⟩]
private theorem pr53_2_1ok : Graded 53 2 1 :=
  ⟨1, pr53_2_1, pr53_2_1i, by decide +kernel⟩

private def pr54_2_1 : Nat → Ticket 54 2 1
  | 0 => entry 2746 c299_96_46 c245_94_45
  | _ => entry 3246 c299_96_46 c245_94_45
private def pr54_2_1i : List AQInterval := [⟨1, 294, 2, 7081348, 8400000, 174216456760, 173523423336, 0⟩]
private theorem pr54_2_1ok : Graded 54 2 1 :=
  ⟨2, pr54_2_1, pr54_2_1i, by decide +kernel⟩

private def pr55_2_1 : Nat → Ticket 55 2 1
  | _ => entry 1952 c299_96_46 c244_94_45
private def pr55_2_1i : List AQInterval := [⟨0, 297, 2, 7212419, 8400000, 162414752014, 161721939114, 0⟩]
private theorem pr55_2_1ok : Graded 55 2 1 :=
  ⟨1, pr55_2_1, pr55_2_1i, by decide +kernel⟩

private def pr56_2_1 : Nat → Ticket 56 2 1
  | _ => entry 792 c299_96_46 c243_94_45
private def pr56_2_1i : List AQInterval := [⟨0, 300, 2, 7343490, 8400000, 150575447276, 149882874076, 0⟩]
private theorem pr56_2_1ok : Graded 56 2 1 :=
  ⟨1, pr56_2_1, pr56_2_1i, by decide +kernel⟩

private def pr57_2_1 : Nat → Ticket 57 2 1
  | _ => entry 395 c299_96_46 c242_94_45
private def pr57_2_1i : List AQInterval := [⟨0, 303, 2, 7474561, 8400000, 162520483119, 161812537159, 0⟩]
private theorem pr57_2_1ok : Graded 57 2 1 :=
  ⟨1, pr57_2_1, pr57_2_1i, by decide +kernel⟩

private def pr58_2_1 : Nat → Ticket 58 2 1
  | _ => entry 395 c299_96_46 c241_94_45
private def pr58_2_1i : List AQInterval := [⟨0, 305, 2, 7605632, 8400000, 169617473734, 168899616978, 0⟩]
private theorem pr58_2_1ok : Graded 58 2 1 :=
  ⟨1, pr58_2_1, pr58_2_1i, by decide +kernel⟩

private def pr59_2_1 : Nat → Ticket 59 2 1
  | _ => entry 395 c299_96_46 c240_94_45
private def pr59_2_1i : List AQInterval := [⟨0, 307, 2, 7736703, 8400000, 153402473734, 152690130078, 0⟩]
private theorem pr59_2_1ok : Graded 59 2 1 :=
  ⟨1, pr59_2_1, pr59_2_1i, by decide +kernel⟩

private def pr60_2_1 : Nat → Ticket 60 2 1
  | _ => entry 395 c299_96_46 c239_94_45
private def pr60_2_1i : List AQInterval := [⟨0, 308, 2, 7867774, 8400000, 156074419060, 155357432415, 0⟩]
private theorem pr60_2_1ok : Graded 60 2 1 :=
  ⟨1, pr60_2_1, pr60_2_1i, by decide +kernel⟩

theorem group_2_1 (d : Nat) (h1 : 1 ≤ d) (h2 : d ≤ 60)
    (hb : ¬skipCase d 2 1) : Graded d 2 1 := by
  unfold skipCase at hb
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => omega
  | 8 => omega
  | 9 => exact pr9_2_1ok
  | 10 => exact pr10_2_1ok
  | 11 => exact pr11_2_1ok
  | 12 => exact pr12_2_1ok
  | 13 => exact pr13_2_1ok
  | 14 => exact pr14_2_1ok
  | 15 => exact pr15_2_1ok
  | 16 => exact pr16_2_1ok
  | 17 => exact pr17_2_1ok
  | 18 => exact pr18_2_1ok
  | 19 => exact pr19_2_1ok
  | 20 => exact pr20_2_1ok
  | 21 => exact pr21_2_1ok
  | 22 => exact pr22_2_1ok
  | 23 => exact pr23_2_1ok
  | 24 => exact pr24_2_1ok
  | 25 => exact pr25_2_1ok
  | 26 => exact pr26_2_1ok
  | 27 => exact pr27_2_1ok
  | 28 => exact pr28_2_1ok
  | 29 => exact pr29_2_1ok
  | 30 => exact pr30_2_1ok
  | 31 => exact pr31_2_1ok
  | 32 => exact pr32_2_1ok
  | 33 => exact pr33_2_1ok
  | 34 => exact pr34_2_1ok
  | 35 => exact pr35_2_1ok
  | 36 => exact pr36_2_1ok
  | 37 => exact pr37_2_1ok
  | 38 => exact pr38_2_1ok
  | 39 => exact pr39_2_1ok
  | 40 => exact pr40_2_1ok
  | 41 => exact pr41_2_1ok
  | 42 => exact pr42_2_1ok
  | 43 => exact pr43_2_1ok
  | 44 => exact pr44_2_1ok
  | 45 => exact pr45_2_1ok
  | 46 => exact pr46_2_1ok
  | 47 => exact pr47_2_1ok
  | 48 => exact pr48_2_1ok
  | 49 => exact pr49_2_1ok
  | 50 => exact pr50_2_1ok
  | 51 => exact pr51_2_1ok
  | 52 => exact pr52_2_1ok
  | 53 => exact pr53_2_1ok
  | 54 => exact pr54_2_1ok
  | 55 => exact pr55_2_1ok
  | 56 => exact pr56_2_1ok
  | 57 => exact pr57_2_1ok
  | 58 => exact pr58_2_1ok
  | 59 => exact pr59_2_1ok
  | 60 => exact pr60_2_1ok
  | _ + 61 => omega

end
end Koala7049
