import ProximityPrize.SubmissionLower.Band78A2_WideShrink

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

namespace Koala6978.Band78A2.WideProfiles
noncomputable section

open _root_.Lower6960 _root_.Research6969 Research6966
open K1_14 (Shape)
open P1_7_4 (Mass)
open Koala6978.Band78A2.WideShrink
  (Profile weightedBill_eq_of_table running_eq_table_fast history_step_of_fast)

private abbrev HS0 : Fin 5 → Shape := ![⟨330,459,100,8728⟩,⟨385,536,117,10570⟩,⟨494,687,148,14426⟩,⟨913,1270,278,26534⟩,⟨2748,3824,824,79570⟩]
private abbrev M0 : Mass := ![17704, 222128, 1026382, 5520368]
private abbrev M1 : Mass := ![9514, 163674, 746523, 5237435]
private abbrev M2 : Mass := ![9514, 163674, 746523, 4814635]
private abbrev M3 : Mass := ![9022, 158515, 746523, 4814635]
private abbrev M4 : Mass := ![3208, 51057, 333051, 1982087]
private abbrev M5 : Mass := ![2738, 48944, 332760, 1982087]
private abbrev M6 : Mass := ![2071, 32002, 280446, 1332963]
private abbrev M7 : Mass := ![1658, 27372, 240576, 1332963]
private abbrev M8 : Mass := ![1256, 26010, 232747, 1332963]
private abbrev M9 : Mass := ![1151, 20281, 166701, 1062908]
private abbrev M10 : Mass := ![1151, 20281, 166701, 956733]
private abbrev M11 : Mass := ![727, 11587, 105256, 491528]
private abbrev M12 : Mass := ![501, 8995, 76700, 491528]
private abbrev M13 : Mass := ![379, 8995, 76700, 491528]
private abbrev M14 : Mass := ![281, 8995, 76700, 491528]
private abbrev M15 : Mass := ![281, (6539654 / 1083 : ℚ), 52974, 372487]
private abbrev M16 : Mass := ![(13259592 / 51529 : ℚ), (6539654 / 1083 : ℚ), 52974, 372487]
private def ML0 : List Mass := [M0,M1,M2,M3,M4,M5,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M14,M15,M16]
private abbrev M17 : Mass := ![0, 0, 0, 0]
private abbrev M18 : Mass := ![10570, 419, 117, 0]
private abbrev M19 : Mass := ![21140, 838, 234, 0]
private abbrev M20 : Mass := ![28852, 1078, 296, 0]
private abbrev M21 : Mass := ![43278, 1617, 444, 0]
private abbrev M22 : Mass := ![53068, 1984, 556, 0]
private abbrev M23 : Mass := ![79570, 3000, 824, 0]
private abbrev M24 : Mass := ![238710, 9000, 2472, 0]
private def ML1 : List Mass := [M17,M18,M18,M19,M19,M19,M19,M19,M19,M19,M20,M20,M20,M20,M20,M21,M21,M21,M21,M21,M22,M22,M23,M24,M24,M24]
private abbrev M25 : Mass := ![0, 0, 10570, 536]
private abbrev M26 : Mass := ![0, 0, 21140, 1072]
private abbrev M27 : Mass := ![0, 0, 28852, 1374]
private abbrev M28 : Mass := ![0, 0, 43278, 2061]
private abbrev M29 : Mass := ![0, 0, 53068, 2540]
private abbrev M30 : Mass := ![0, 0, 79570, 3824]
private abbrev M31 : Mass := ![0, 0, 238710, 11472]
private def ML2 : List Mass := [M17,M25,M25,M26,M26,M26,M26,M26,M26,M26,M27,M27,M27,M27,M27,M28,M28,M28,M28,M28,M29,M29,M30,M31,M31,M31]
private abbrev W0 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,some 1,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,some 0,some 2,none,some 0,some 0,some 3,some 3,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 6,some 5,none,none,none,none,none,none,none,none,some 2,some 2,some 13,none,some 2,none,none,none,some 5,none,none,none,none,some 15,some 79,some 73,some 16,none,none,none]
private abbrev HS1 : Fin 5 → Shape := ![⟨330,459,100,8728⟩,⟨385,536,117,10570⟩,⟨494,687,148,12260⟩,⟨913,1270,278,22460⟩,⟨2748,3824,824,79570⟩]
private abbrev M32 : Mass := ![2071, 28245, 247870, 1132824]
private abbrev M33 : Mass := ![1658, 24366, 214497, 1132824]
private abbrev M34 : Mass := ![1256, 23755, 212820, 1132824]
private abbrev M35 : Mass := ![1151, 18205, 166701, 903317]
private abbrev M36 : Mass := ![1151, 18205, 166701, 813084]
private abbrev M37 : Mass := ![727, 10253, 98331, 477619]
private abbrev M38 : Mass := ![501, 8078, 70948, 448076]
private abbrev M39 : Mass := ![379, 8078, 70948, 448076]
private abbrev M40 : Mass := ![281, 8078, 70948, 448076]
private def ML3 : List Mass := [M0,M1,M2,M3,M4,M5,M32,M33,M33,M34,M35,M35,M35,M36,M36,M36,M36,M37,M37,M37,M38,M39,M40,M15,M16]
private abbrev M41 : Mass := ![24520, 1078, 296, 0]
private abbrev M42 : Mass := ![36780, 1617, 444, 0]
private abbrev M43 : Mass := ![44920, 1984, 556, 0]
private def ML4 : List Mass := [M17,M18,M18,M19,M19,M19,M19,M19,M19,M19,M41,M41,M41,M41,M41,M42,M42,M42,M42,M42,M43,M43,M23,M24,M24,M24]
private abbrev M44 : Mass := ![0, 0, 24520, 1374]
private abbrev M45 : Mass := ![0, 0, 36780, 2061]
private abbrev M46 : Mass := ![0, 0, 44920, 2540]
private def ML5 : List Mass := [M17,M25,M25,M26,M26,M26,M26,M26,M26,M26,M44,M44,M44,M44,M44,M45,M45,M45,M45,M45,M46,M46,M30,M31,M31,M31]
private abbrev W1 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,some 1,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,some 0,some 2,none,some 0,some 0,some 3,some 3,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 6,some 6,none,none,none,none,none,none,none,none,some 2,some 2,some 13,some 12,some 2,none,none,none,some 5,none,none,none,none,some 15,some 79,some 73,some 16,none,none,none]
private abbrev HS2 : Fin 5 → Shape := ![⟨330,459,100,8728⟩,⟨385,536,117,10570⟩,⟨494,687,148,8826⟩,⟨913,1270,278,16006⟩,⟨2748,3824,824,79570⟩]
private abbrev M47 : Mass := ![2071, 22288, 196222, 815523]
private abbrev M48 : Mass := ![1658, 19600, 173152, 815523]
private abbrev M49 : Mass := ![1256, 19600, 173152, 815523]
private abbrev M50 : Mass := ![1151, 14913, 141381, 802840]
private abbrev M51 : Mass := ![1151, 14913, 141381, 687241]
private abbrev M52 : Mass := ![727, 8139, 86065, 354536]
private abbrev M53 : Mass := ![501, 6626, 61804, 354536]
private abbrev M54 : Mass := ![379, 6626, 61804, 354536]
private abbrev M55 : Mass := ![281, 6626, 61804, 354536]
private abbrev M56 : Mass := ![281, (6539654 / 1083 : ℚ), 52974, 354536]
private abbrev M57 : Mass := ![(13259592 / 51529 : ℚ), (6539654 / 1083 : ℚ), 52974, 354536]
private def ML6 : List Mass := [M0,M1,M2,M3,M4,M5,M47,M48,M48,M49,M50,M50,M50,M51,M51,M51,M51,M52,M52,M52,M53,M54,M55,M56,M57]
private abbrev M58 : Mass := ![21140, 1078, 296, 0]
private abbrev M59 : Mass := ![26478, 1617, 444, 0]
private abbrev M60 : Mass := ![32012, 1984, 556, 0]
private abbrev M61 : Mass := ![32312, 1984, 556, 0]
private def ML7 : List Mass := [M17,M18,M18,M19,M19,M19,M19,M19,M19,M19,M58,M58,M58,M58,M58,M59,M59,M59,M59,M59,M60,M61,M23,M24,M24,M24]
private abbrev M62 : Mass := ![0, 0, 21140, 1374]
private abbrev M63 : Mass := ![0, 0, 26478, 2061]
private abbrev M64 : Mass := ![0, 0, 32012, 2540]
private abbrev M65 : Mass := ![0, 0, 32312, 2540]
private def ML8 : List Mass := [M17,M25,M25,M26,M26,M26,M26,M26,M26,M26,M62,M62,M62,M62,M62,M63,M63,M63,M63,M63,M64,M65,M30,M31,M31,M31]
private abbrev W2 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,some 1,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,none,none,none,some 0,some 0,some 4,some 4,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 7,some 6,none,none,none,none,none,none,none,none,some 2,some 2,some 14,none,some 2,none,none,none,some 5,none,none,none,none,some 15,some 79,none,some 16,none,none,none]
private abbrev HS3 : Fin 5 → Shape := ![⟨330,459,100,7486⟩,⟨385,536,117,10570⟩,⟨494,687,148,8826⟩,⟨913,1270,278,16006⟩,⟨2748,3824,824,79570⟩]
private abbrev M66 : Mass := ![17704, 217160, 999058, 5262032]
private def ML9 : List Mass := [M66,M1,M2,M3,M4,M5,M47,M48,M48,M49,M50,M50,M50,M51,M51,M51,M51,M52,M52,M52,M53,M54,M55,M56,M57]
private abbrev HS4 : Fin 5 → Shape := ![⟨330,459,100,5348⟩,⟨385,536,117,10570⟩,⟨494,687,148,8826⟩,⟨913,1270,278,16006⟩,⟨2748,3824,824,79570⟩]
private abbrev M67 : Mass := ![17704, 209912, 959194, 4885136]
private abbrev M68 : Mass := ![9514, 163674, 746523, 4885136]
private def ML10 : List Mass := [M67,M68,M2,M3,M4,M5,M47,M48,M48,M49,M50,M50,M50,M51,M51,M51,M51,M52,M52,M52,M53,M54,M55,M56,M57]
private abbrev W3 : List (Option ℕ) := [some 0,some 0,some 0,none,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,some 1,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,none,none,none,some 0,some 0,some 4,some 4,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 7,some 6,none,none,none,none,none,none,none,none,some 2,some 2,some 14,none,some 2,none,none,none,some 5,none,none,none,none,some 15,some 79,none,some 16,none,none,none]
private abbrev HS5 : Fin 5 → Shape := ![⟨330,459,100,6202⟩,⟨385,536,117,7474⟩,⟨494,687,148,10202⟩,⟨913,1270,278,18590⟩,⟨2748,3824,824,79570⟩]
private abbrev M69 : Mass := ![17704, 212024, 970810, 4994960]
private abbrev M70 : Mass := ![9514, 132714, 721448, 3928324]
private abbrev M71 : Mass := ![9514, 132714, 721448, 3404407]
private abbrev M72 : Mass := ![9022, 128931, 721448, 3404407]
private abbrev M73 : Mass := ![3208, 40565, 322300, 1401525]
private abbrev M74 : Mass := ![2738, 40000, 322300, 1401525]
private abbrev M75 : Mass := ![2071, 24675, 216917, 942665]
private abbrev M76 : Mass := ![1658, 21510, 189719, 942665]
private abbrev M77 : Mass := ![1256, 21510, 189719, 942665]
private abbrev M78 : Mass := ![1151, 16232, 153680, 848241]
private abbrev M79 : Mass := ![1151, 16232, 153680, 687241]
private abbrev M80 : Mass := ![727, 8985, 94902, 395323]
private abbrev M81 : Mass := ![501, 7207, 66085, 386352]
private abbrev M82 : Mass := ![379, 7207, 66085, 386352]
private abbrev M83 : Mass := ![281, 7207, 66085, 386352]
private def ML11 : List Mass := [M69,M70,M71,M72,M73,M74,M75,M76,M76,M77,M78,M78,M78,M79,M79,M79,M79,M80,M80,M80,M81,M82,M83,M15,M16]
private abbrev M84 : Mass := ![7474, 419, 117, 0]
private abbrev M85 : Mass := ![14948, 838, 234, 0]
private abbrev M86 : Mass := ![20404, 1078, 296, 0]
private abbrev M87 : Mass := ![30606, 1617, 444, 0]
private abbrev M88 : Mass := ![37180, 1984, 556, 0]
private def ML12 : List Mass := [M17,M84,M84,M85,M85,M85,M85,M85,M85,M85,M86,M86,M86,M86,M86,M87,M87,M87,M87,M87,M88,M88,M23,M24,M24,M24]
private abbrev M89 : Mass := ![0, 0, 7474, 536]
private abbrev M90 : Mass := ![0, 0, 14948, 1072]
private abbrev M91 : Mass := ![0, 0, 20404, 1374]
private abbrev M92 : Mass := ![0, 0, 30606, 2061]
private abbrev M93 : Mass := ![0, 0, 37180, 2540]
private def ML13 : List Mass := [M17,M89,M89,M90,M90,M90,M90,M90,M90,M90,M91,M91,M91,M91,M91,M92,M92,M92,M92,M92,M93,M93,M30,M31,M31,M31]
private abbrev W4 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,none,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,none,none,none,some 0,some 0,some 4,some 3,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 7,some 6,none,none,none,none,none,none,none,none,some 2,some 2,some 14,some 13,some 2,none,none,none,some 5,none,none,none,none,some 15,some 79,some 73,some 16,none,none,none]
private abbrev HS6 : Fin 5 → Shape := ![⟨330,459,100,5348⟩,⟨385,536,117,6442⟩,⟨494,687,148,8826⟩,⟨913,1270,278,16006⟩,⟨2748,3824,824,79570⟩]
private abbrev M94 : Mass := ![9514, 122394, 721448, 3928324]
private abbrev M95 : Mass := ![9514, 122394, 721448, 3319684]
private abbrev M96 : Mass := ![9022, 119069, 721448, 3319684]
private abbrev M97 : Mass := ![3208, 37068, 322300, 1373584]
private abbrev M98 : Mass := ![2738, 37019, 322300, 1373584]
private def ML14 : List Mass := [M67,M94,M95,M96,M97,M98,M47,M48,M48,M49,M50,M50,M50,M51,M51,M51,M51,M52,M52,M52,M53,M54,M55,M56,M57]
private abbrev M99 : Mass := ![6442, 419, 117, 0]
private abbrev M100 : Mass := ![12884, 838, 234, 0]
private abbrev M101 : Mass := ![17652, 1078, 296, 0]
private def ML15 : List Mass := [M17,M99,M99,M100,M100,M100,M100,M100,M100,M100,M101,M101,M101,M101,M101,M59,M59,M59,M59,M59,M60,M61,M23,M24,M24,M24]
private abbrev M102 : Mass := ![0, 0, 6442, 536]
private abbrev M103 : Mass := ![0, 0, 12884, 1072]
private abbrev M104 : Mass := ![0, 0, 17652, 1374]
private def ML16 : List Mass := [M17,M102,M102,M103,M103,M103,M103,M103,M103,M103,M104,M104,M104,M104,M104,M63,M63,M63,M63,M63,M64,M65,M30,M31,M31,M31]
private abbrev W5 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,none,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,none,none,none,some 0,some 0,some 4,some 4,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 7,some 6,none,none,none,none,none,none,none,none,some 2,some 2,some 14,none,some 2,none,none,none,some 5,none,none,none,none,some 15,some 79,none,some 16,none,none,none]
private abbrev HS7 : Fin 5 → Shape := ![⟨330,459,100,8728⟩,⟨385,536,117,10570⟩,⟨494,687,148,14426⟩,⟨913,1270,278,26534⟩,⟨2748,3824,824,67796⟩]
private abbrev M105 : Mass := ![281, (5915632 / 1083 : ℚ), 49454, 334262]
private abbrev M106 : Mass := ![(13259592 / 51529 : ℚ), (5915632 / 1083 : ℚ), 49454, 334262]
private def ML17 : List Mass := [M0,M1,M2,M3,M4,M5,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M14,M105,M106]
private abbrev M107 : Mass := ![67796, 3000, 824, 0]
private abbrev M108 : Mass := ![203388, 9000, 2472, 0]
private abbrev M109 : Mass := ![228000, 9000, 2472, 0]
private def ML18 : List Mass := [M17,M18,M18,M19,M19,M19,M19,M19,M19,M19,M20,M20,M20,M20,M20,M21,M21,M21,M21,M21,M22,M22,M107,M108,M108,M109]
private abbrev M110 : Mass := ![0, 0, 67796, 3824]
private abbrev M111 : Mass := ![0, 0, 203388, 11472]
private abbrev M112 : Mass := ![0, 0, 228000, 11472]
private def ML19 : List Mass := [M17,M25,M25,M26,M26,M26,M26,M26,M26,M26,M27,M27,M27,M27,M27,M28,M28,M28,M28,M28,M29,M29,M110,M111,M111,M112]
private abbrev W6 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,some 1,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,some 0,some 2,none,some 0,some 0,some 3,some 3,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 6,some 5,none,none,none,none,none,none,none,none,some 2,some 2,some 13,none,some 2,none,none,none,some 5,none,none,none,none,some 15,some 82,some 77,some 16,none,none,none]
private abbrev HS8 : Fin 5 → Shape := ![⟨330,459,100,8728⟩,⟨385,536,117,10570⟩,⟨494,687,148,14426⟩,⟨913,1270,278,26534⟩,⟨2748,3824,824,56500⟩]
private abbrev M113 : Mass := ![281, 8639, 76700, 491528]
private abbrev M114 : Mass := ![281, (5316944 / 1083 : ℚ), 46247, 295203]
private abbrev M115 : Mass := ![(13259592 / 51529 : ℚ), (5316944 / 1083 : ℚ), 46247, 295203]
private def ML20 : List Mass := [M0,M1,M2,M3,M4,M5,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M113,M114,M115]
private abbrev M116 : Mass := ![56500, 3000, 824, 0]
private abbrev M117 : Mass := ![169500, 9000, 2472, 0]
private def ML21 : List Mass := [M17,M18,M18,M19,M19,M19,M19,M19,M19,M19,M20,M20,M20,M20,M20,M21,M21,M21,M21,M21,M22,M22,M116,M117,M117,M109]
private abbrev M118 : Mass := ![0, 0, 56500, 3824]
private abbrev M119 : Mass := ![0, 0, 169500, 11472]
private def ML22 : List Mass := [M17,M25,M25,M26,M26,M26,M26,M26,M26,M26,M27,M27,M27,M27,M27,M28,M28,M28,M28,M28,M29,M29,M118,M119,M119,M112]
private abbrev W7 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,some 1,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,some 0,some 2,none,some 0,some 0,some 3,some 3,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 6,some 5,none,none,none,none,none,none,none,none,some 2,some 2,some 13,none,some 2,none,none,none,some 5,some 5,none,none,none,some 15,some 85,some 82,some 16,none,none,none]
private abbrev HS9 : Fin 5 → Shape := ![⟨330,459,100,8728⟩,⟨385,536,117,10570⟩,⟨494,687,148,14426⟩,⟨913,1270,278,26534⟩,⟨2748,3824,824,48940⟩]
private abbrev M120 : Mass := ![281, 8325, 76700, 491528]
private abbrev M121 : Mass := ![281, (4916264 / 1083 : ℚ), 43937, 268682]
private abbrev M122 : Mass := ![(13259592 / 51529 : ℚ), (4916264 / 1083 : ℚ), 43937, 268682]
private def ML23 : List Mass := [M0,M1,M2,M3,M4,M5,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M120,M121,M122]
private abbrev M123 : Mass := ![53068, 3000, 824, 0]
private abbrev M124 : Mass := ![146820, 9000, 2472, 0]
private abbrev M125 : Mass := ![160472, 9000, 2472, 0]
private def ML24 : List Mass := [M17,M18,M18,M19,M19,M19,M19,M19,M19,M19,M20,M20,M20,M20,M20,M21,M21,M21,M21,M21,M22,M22,M123,M124,M125,M109]
private abbrev M126 : Mass := ![0, 0, 53068, 3824]
private abbrev M127 : Mass := ![0, 0, 146820, 11472]
private abbrev M128 : Mass := ![0, 0, 160472, 11472]
private def ML25 : List Mass := [M17,M25,M25,M26,M26,M26,M26,M26,M26,M26,M27,M27,M27,M27,M27,M28,M28,M28,M28,M28,M29,M29,M126,M127,M128,M112]
private abbrev W8 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,some 1,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,some 0,some 2,none,some 0,some 0,some 3,some 3,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 6,some 5,none,none,none,none,none,none,none,none,some 2,some 2,some 13,none,some 2,none,none,none,some 5,some 5,none,none,none,some 15,some 87,some 86,some 16,none,none,none]
private abbrev HS10 : Fin 5 → Shape := ![⟨330,459,100,7486⟩,⟨385,536,117,10570⟩,⟨494,687,148,14426⟩,⟨913,1270,278,26534⟩,⟨2748,3824,824,67796⟩]
private def ML26 : List Mass := [M66,M1,M2,M3,M4,M5,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M14,M105,M106]
private abbrev HS11 : Fin 5 → Shape := ![⟨330,459,100,7486⟩,⟨385,536,117,10570⟩,⟨494,687,148,14426⟩,⟨913,1270,278,26534⟩,⟨2748,3824,824,56500⟩]
private def ML27 : List Mass := [M66,M1,M2,M3,M4,M5,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M113,M114,M115]
private abbrev HS12 : Fin 5 → Shape := ![⟨330,459,100,7486⟩,⟨385,536,117,10570⟩,⟨494,687,148,14426⟩,⟨913,1270,278,26534⟩,⟨2748,3824,824,48940⟩]
private def ML28 : List Mass := [M66,M1,M2,M3,M4,M5,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M120,M121,M122]
private abbrev HS13 : Fin 5 → Shape := ![⟨330,459,100,6202⟩,⟨385,536,117,10570⟩,⟨494,687,148,14426⟩,⟨913,1270,278,26534⟩,⟨2748,3824,824,56500⟩]
private abbrev M129 : Mass := ![9514, 163674, 746523, 4994960]
private def ML29 : List Mass := [M69,M129,M2,M3,M4,M5,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M113,M114,M115]
private abbrev W9 : List (Option ℕ) := [some 0,some 0,some 0,none,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,some 1,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,some 0,some 2,none,some 0,some 0,some 3,some 3,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 6,some 5,none,none,none,none,none,none,none,none,some 2,some 2,some 13,none,some 2,none,none,none,some 5,some 5,none,none,none,some 15,some 85,some 82,some 16,none,none,none]
private abbrev HS14 : Fin 5 → Shape := ![⟨330,459,100,6202⟩,⟨385,536,117,10570⟩,⟨494,687,148,14426⟩,⟨913,1270,278,26534⟩,⟨2748,3824,824,48940⟩]
private def ML30 : List Mass := [M69,M129,M2,M3,M4,M5,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M120,M121,M122]
private abbrev W10 : List (Option ℕ) := [some 0,some 0,some 0,none,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,some 1,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,some 0,some 2,none,some 0,some 0,some 3,some 3,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 6,some 5,none,none,none,none,none,none,none,none,some 2,some 2,some 13,none,some 2,none,none,none,some 5,some 5,none,none,none,some 15,some 87,some 86,some 16,none,none,none]
private abbrev HS15 : Fin 5 → Shape := ![⟨330,459,100,5348⟩,⟨385,536,117,10570⟩,⟨494,687,148,14426⟩,⟨913,1270,278,26534⟩,⟨2748,3824,824,48940⟩]
private def ML31 : List Mass := [M67,M68,M2,M3,M4,M5,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M120,M121,M122]
private abbrev HS16 : Fin 5 → Shape := ![⟨330,459,100,5348⟩,⟨385,536,117,10570⟩,⟨494,687,148,14426⟩,⟨913,1270,278,26534⟩,⟨2748,3824,824,56500⟩]
private def ML32 : List Mass := [M67,M68,M2,M3,M4,M5,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M113,M114,M115]
private abbrev HS17 : Fin 5 → Shape := ![⟨330,459,100,6202⟩,⟨385,536,117,10570⟩,⟨494,687,148,14426⟩,⟨913,1270,278,26534⟩,⟨2748,3824,824,67796⟩]
private def ML33 : List Mass := [M69,M129,M2,M3,M4,M5,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M14,M105,M106]
private abbrev W11 : List (Option ℕ) := [some 0,some 0,some 0,none,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,some 1,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,some 0,some 2,none,some 0,some 0,some 3,some 3,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 6,some 5,none,none,none,none,none,none,none,none,some 2,some 2,some 13,none,some 2,none,none,none,some 5,none,none,none,none,some 15,some 82,some 77,some 16,none,none,none]
private abbrev HS18 : Fin 5 → Shape := ![⟨330,459,100,5348⟩,⟨385,536,117,10570⟩,⟨494,687,148,14426⟩,⟨913,1270,278,26534⟩,⟨2748,3824,824,67796⟩]
private def ML34 : List Mass := [M67,M68,M2,M3,M4,M5,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M14,M105,M106]
private abbrev HS19 : Fin 5 → Shape := ![⟨330,459,100,8728⟩,⟨385,536,117,9028⟩,⟨494,687,148,14426⟩,⟨913,1270,278,26534⟩,⟨2748,3824,824,56500⟩]
private abbrev M130 : Mass := ![9514, 148254, 721448, 4473374]
private abbrev M131 : Mass := ![9514, 148254, 721448, 4112254]
private abbrev M132 : Mass := ![9022, 143780, 721448, 4112254]
private abbrev M133 : Mass := ![3208, 45831, 322300, 1692931]
private abbrev M134 : Mass := ![2738, 44489, 322300, 1692931]
private def ML35 : List Mass := [M0,M130,M131,M132,M133,M134,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M113,M114,M115]
private abbrev M135 : Mass := ![9028, 419, 117, 0]
private abbrev M136 : Mass := ![18056, 838, 234, 0]
private def ML36 : List Mass := [M17,M135,M135,M136,M136,M136,M136,M136,M136,M136,M20,M20,M20,M20,M20,M21,M21,M21,M21,M21,M22,M22,M116,M117,M117,M109]
private abbrev M137 : Mass := ![0, 0, 9028, 536]
private abbrev M138 : Mass := ![0, 0, 18056, 1072]
private def ML37 : List Mass := [M17,M137,M137,M138,M138,M138,M138,M138,M138,M138,M27,M27,M27,M27,M27,M28,M28,M28,M28,M28,M29,M29,M118,M119,M119,M112]
private abbrev W12 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,none,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,some 0,some 2,none,some 0,some 0,some 3,some 3,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 6,some 5,none,none,none,none,none,none,none,none,some 2,some 2,some 13,none,some 2,none,none,none,some 5,some 5,none,none,none,some 15,some 85,some 82,some 16,none,none,none]
private abbrev HS20 : Fin 5 → Shape := ![⟨330,459,100,8728⟩,⟨385,536,117,9028⟩,⟨494,687,148,14426⟩,⟨913,1270,278,26534⟩,⟨2748,3824,824,48940⟩]
private def ML38 : List Mass := [M0,M130,M131,M132,M133,M134,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M120,M121,M122]
private def ML39 : List Mass := [M17,M135,M135,M136,M136,M136,M136,M136,M136,M136,M20,M20,M20,M20,M20,M21,M21,M21,M21,M21,M22,M22,M123,M124,M125,M109]
private def ML40 : List Mass := [M17,M137,M137,M138,M138,M138,M138,M138,M138,M138,M27,M27,M27,M27,M27,M28,M28,M28,M28,M28,M29,M29,M126,M127,M128,M112]
private abbrev W13 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,none,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,some 0,some 2,none,some 0,some 0,some 3,some 3,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 6,some 5,none,none,none,none,none,none,none,none,some 2,some 2,some 13,none,some 2,none,none,none,some 5,some 5,none,none,none,some 15,some 87,some 86,some 16,none,none,none]
private abbrev HS21 : Fin 5 → Shape := ![⟨330,459,100,8728⟩,⟨385,536,117,7474⟩,⟨494,687,148,14426⟩,⟨913,1270,278,26534⟩,⟨2748,3824,824,56500⟩]
private def ML41 : List Mass := [M0,M70,M71,M72,M73,M74,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M113,M114,M115]
private def ML42 : List Mass := [M17,M84,M84,M85,M85,M85,M85,M85,M85,M85,M20,M20,M20,M20,M20,M21,M21,M21,M21,M21,M22,M22,M116,M117,M117,M109]
private def ML43 : List Mass := [M17,M89,M89,M90,M90,M90,M90,M90,M90,M90,M27,M27,M27,M27,M27,M28,M28,M28,M28,M28,M29,M29,M118,M119,M119,M112]
private abbrev HS22 : Fin 5 → Shape := ![⟨330,459,100,8728⟩,⟨385,536,117,6442⟩,⟨494,687,148,14426⟩,⟨913,1270,278,26534⟩,⟨2748,3824,824,48940⟩]
private def ML44 : List Mass := [M0,M94,M95,M96,M97,M98,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M120,M121,M122]
private abbrev M139 : Mass := ![14426, 838, 234, 0]
private def ML45 : List Mass := [M17,M99,M99,M100,M100,M100,M139,M139,M139,M139,M20,M20,M20,M20,M20,M21,M21,M21,M21,M21,M22,M22,M123,M124,M125,M109]
private abbrev M140 : Mass := ![0, 0, 14426, 1072]
private def ML46 : List Mass := [M17,M102,M102,M103,M103,M103,M140,M140,M140,M140,M27,M27,M27,M27,M27,M28,M28,M28,M28,M28,M29,M29,M126,M127,M128,M112]
private abbrev HS23 : Fin 5 → Shape := ![⟨330,459,100,8728⟩,⟨385,536,117,6442⟩,⟨494,687,148,14426⟩,⟨913,1270,278,26534⟩,⟨2748,3824,824,56500⟩]
private def ML47 : List Mass := [M0,M94,M95,M96,M97,M98,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M113,M114,M115]
private def ML48 : List Mass := [M17,M99,M99,M100,M100,M100,M139,M139,M139,M139,M20,M20,M20,M20,M20,M21,M21,M21,M21,M21,M22,M22,M116,M117,M117,M109]
private def ML49 : List Mass := [M17,M102,M102,M103,M103,M103,M140,M140,M140,M140,M27,M27,M27,M27,M27,M28,M28,M28,M28,M28,M29,M29,M118,M119,M119,M112]
private abbrev HS24 : Fin 5 → Shape := ![⟨330,459,100,8728⟩,⟨385,536,117,6442⟩,⟨494,687,148,14426⟩,⟨913,1270,278,26534⟩,⟨2748,3824,824,67796⟩]
private def ML50 : List Mass := [M0,M94,M95,M96,M97,M98,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M14,M105,M106]
private def ML51 : List Mass := [M17,M99,M99,M100,M100,M100,M139,M139,M139,M139,M20,M20,M20,M20,M20,M21,M21,M21,M21,M21,M22,M22,M107,M108,M108,M109]
private def ML52 : List Mass := [M17,M102,M102,M103,M103,M103,M140,M140,M140,M140,M27,M27,M27,M27,M27,M28,M28,M28,M28,M28,M29,M29,M110,M111,M111,M112]
private abbrev W14 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,none,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,some 0,some 2,none,some 0,some 0,some 3,some 3,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 6,some 5,none,none,none,none,none,none,none,none,some 2,some 2,some 13,none,some 2,none,none,none,some 5,none,none,none,none,some 15,some 82,some 77,some 16,none,none,none]
private abbrev HS25 : Fin 5 → Shape := ![⟨330,459,100,7486⟩,⟨385,536,117,9028⟩,⟨494,687,148,14426⟩,⟨913,1270,278,26534⟩,⟨2748,3824,824,67796⟩]
private def ML53 : List Mass := [M66,M130,M131,M132,M133,M134,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M14,M105,M106]
private def ML54 : List Mass := [M17,M135,M135,M136,M136,M136,M136,M136,M136,M136,M20,M20,M20,M20,M20,M21,M21,M21,M21,M21,M22,M22,M107,M108,M108,M109]
private def ML55 : List Mass := [M17,M137,M137,M138,M138,M138,M138,M138,M138,M138,M27,M27,M27,M27,M27,M28,M28,M28,M28,M28,M29,M29,M110,M111,M111,M112]
private abbrev HS26 : Fin 5 → Shape := ![⟨330,459,100,7486⟩,⟨385,536,117,9028⟩,⟨494,687,148,14426⟩,⟨913,1270,278,26534⟩,⟨2748,3824,824,56500⟩]
private def ML56 : List Mass := [M66,M130,M131,M132,M133,M134,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M113,M114,M115]
private abbrev HS27 : Fin 5 → Shape := ![⟨330,459,100,7486⟩,⟨385,536,117,9028⟩,⟨494,687,148,14426⟩,⟨913,1270,278,26534⟩,⟨2748,3824,824,48940⟩]
private def ML57 : List Mass := [M66,M130,M131,M132,M133,M134,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M120,M121,M122]
private abbrev HS28 : Fin 5 → Shape := ![⟨330,459,100,6202⟩,⟨385,536,117,9028⟩,⟨494,687,148,14426⟩,⟨913,1270,278,26534⟩,⟨2748,3824,824,56500⟩]
private def ML58 : List Mass := [M69,M130,M131,M132,M133,M134,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M113,M114,M115]
private abbrev HS29 : Fin 5 → Shape := ![⟨330,459,100,6202⟩,⟨385,536,117,9028⟩,⟨494,687,148,14426⟩,⟨913,1270,278,26534⟩,⟨2748,3824,824,48940⟩]
private def ML59 : List Mass := [M69,M130,M131,M132,M133,M134,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M120,M121,M122]
private abbrev HS30 : Fin 5 → Shape := ![⟨330,459,100,5348⟩,⟨385,536,117,9028⟩,⟨494,687,148,14426⟩,⟨913,1270,278,26534⟩,⟨2748,3824,824,48940⟩]
private def ML60 : List Mass := [M67,M130,M131,M132,M133,M134,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M120,M121,M122]
private abbrev HS31 : Fin 5 → Shape := ![⟨330,459,100,5348⟩,⟨385,536,117,9028⟩,⟨494,687,148,14426⟩,⟨913,1270,278,26534⟩,⟨2748,3824,824,56500⟩]
private def ML61 : List Mass := [M67,M130,M131,M132,M133,M134,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M113,M114,M115]
private abbrev HS32 : Fin 5 → Shape := ![⟨330,459,100,7486⟩,⟨385,536,117,7474⟩,⟨494,687,148,14426⟩,⟨913,1270,278,26534⟩,⟨2748,3824,824,56500⟩]
private def ML62 : List Mass := [M66,M70,M71,M72,M73,M74,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M113,M114,M115]
private abbrev HS33 : Fin 5 → Shape := ![⟨330,459,100,7486⟩,⟨385,536,117,7474⟩,⟨494,687,148,14426⟩,⟨913,1270,278,26534⟩,⟨2748,3824,824,48940⟩]
private def ML63 : List Mass := [M66,M70,M71,M72,M73,M74,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M120,M121,M122]
private def ML64 : List Mass := [M17,M84,M84,M85,M85,M85,M85,M85,M85,M85,M20,M20,M20,M20,M20,M21,M21,M21,M21,M21,M22,M22,M123,M124,M125,M109]
private def ML65 : List Mass := [M17,M89,M89,M90,M90,M90,M90,M90,M90,M90,M27,M27,M27,M27,M27,M28,M28,M28,M28,M28,M29,M29,M126,M127,M128,M112]
private abbrev HS34 : Fin 5 → Shape := ![⟨330,459,100,7486⟩,⟨385,536,117,6442⟩,⟨494,687,148,14426⟩,⟨913,1270,278,26534⟩,⟨2748,3824,824,48940⟩]
private def ML66 : List Mass := [M66,M94,M95,M96,M97,M98,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M120,M121,M122]
private abbrev HS35 : Fin 5 → Shape := ![⟨330,459,100,7486⟩,⟨385,536,117,6442⟩,⟨494,687,148,14426⟩,⟨913,1270,278,26534⟩,⟨2748,3824,824,56500⟩]
private def ML67 : List Mass := [M66,M94,M95,M96,M97,M98,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M113,M114,M115]
private abbrev HS36 : Fin 5 → Shape := ![⟨330,459,100,6202⟩,⟨385,536,117,7474⟩,⟨494,687,148,14426⟩,⟨913,1270,278,26534⟩,⟨2748,3824,824,56500⟩]
private def ML68 : List Mass := [M69,M70,M71,M72,M73,M74,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M113,M114,M115]
private abbrev HS37 : Fin 5 → Shape := ![⟨330,459,100,6202⟩,⟨385,536,117,7474⟩,⟨494,687,148,14426⟩,⟨913,1270,278,26534⟩,⟨2748,3824,824,48940⟩]
private def ML69 : List Mass := [M69,M70,M71,M72,M73,M74,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M120,M121,M122]
private abbrev HS38 : Fin 5 → Shape := ![⟨330,459,100,5348⟩,⟨385,536,117,7474⟩,⟨494,687,148,14426⟩,⟨913,1270,278,26534⟩,⟨2748,3824,824,48940⟩]
private def ML70 : List Mass := [M67,M70,M71,M72,M73,M74,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M120,M121,M122]
private abbrev HS39 : Fin 5 → Shape := ![⟨330,459,100,6202⟩,⟨385,536,117,6442⟩,⟨494,687,148,14426⟩,⟨913,1270,278,26534⟩,⟨2748,3824,824,48940⟩]
private def ML71 : List Mass := [M69,M94,M95,M96,M97,M98,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M120,M121,M122]
private abbrev HS40 : Fin 5 → Shape := ![⟨330,459,100,5348⟩,⟨385,536,117,6442⟩,⟨494,687,148,14426⟩,⟨913,1270,278,26534⟩,⟨2748,3824,824,48940⟩]
private def ML72 : List Mass := [M67,M94,M95,M96,M97,M98,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M120,M121,M122]
private abbrev HS41 : Fin 5 → Shape := ![⟨330,459,100,5348⟩,⟨385,536,117,7474⟩,⟨494,687,148,14426⟩,⟨913,1270,278,26534⟩,⟨2748,3824,824,56500⟩]
private def ML73 : List Mass := [M67,M70,M71,M72,M73,M74,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M113,M114,M115]
private abbrev HS42 : Fin 5 → Shape := ![⟨330,459,100,6202⟩,⟨385,536,117,6442⟩,⟨494,687,148,14426⟩,⟨913,1270,278,26534⟩,⟨2748,3824,824,56500⟩]
private def ML74 : List Mass := [M69,M94,M95,M96,M97,M98,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M113,M114,M115]
private abbrev HS43 : Fin 5 → Shape := ![⟨330,459,100,5348⟩,⟨385,536,117,6442⟩,⟨494,687,148,14426⟩,⟨913,1270,278,26534⟩,⟨2748,3824,824,56500⟩]
private def ML75 : List Mass := [M67,M94,M95,M96,M97,M98,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M113,M114,M115]
private abbrev HS44 : Fin 5 → Shape := ![⟨330,459,100,6202⟩,⟨385,536,117,9028⟩,⟨494,687,148,14426⟩,⟨913,1270,278,26534⟩,⟨2748,3824,824,67796⟩]
private def ML76 : List Mass := [M69,M130,M131,M132,M133,M134,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M14,M105,M106]
private abbrev HS45 : Fin 5 → Shape := ![⟨330,459,100,5348⟩,⟨385,536,117,9028⟩,⟨494,687,148,14426⟩,⟨913,1270,278,26534⟩,⟨2748,3824,824,67796⟩]
private def ML77 : List Mass := [M67,M130,M131,M132,M133,M134,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M14,M105,M106]
private abbrev HS46 : Fin 5 → Shape := ![⟨330,459,100,7486⟩,⟨385,536,117,7474⟩,⟨494,687,148,14426⟩,⟨913,1270,278,26534⟩,⟨2748,3824,824,67796⟩]
private def ML78 : List Mass := [M66,M70,M71,M72,M73,M74,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M14,M105,M106]
private def ML79 : List Mass := [M17,M84,M84,M85,M85,M85,M85,M85,M85,M85,M20,M20,M20,M20,M20,M21,M21,M21,M21,M21,M22,M22,M107,M108,M108,M109]
private def ML80 : List Mass := [M17,M89,M89,M90,M90,M90,M90,M90,M90,M90,M27,M27,M27,M27,M27,M28,M28,M28,M28,M28,M29,M29,M110,M111,M111,M112]
private abbrev HS47 : Fin 5 → Shape := ![⟨330,459,100,7486⟩,⟨385,536,117,6442⟩,⟨494,687,148,14426⟩,⟨913,1270,278,26534⟩,⟨2748,3824,824,67796⟩]
private def ML81 : List Mass := [M66,M94,M95,M96,M97,M98,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M14,M105,M106]
private abbrev HS48 : Fin 5 → Shape := ![⟨330,459,100,6202⟩,⟨385,536,117,7474⟩,⟨494,687,148,14426⟩,⟨913,1270,278,26534⟩,⟨2748,3824,824,67796⟩]
private def ML82 : List Mass := [M69,M70,M71,M72,M73,M74,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M14,M105,M106]
private abbrev HS49 : Fin 5 → Shape := ![⟨330,459,100,5348⟩,⟨385,536,117,7474⟩,⟨494,687,148,14426⟩,⟨913,1270,278,26534⟩,⟨2748,3824,824,67796⟩]
private def ML83 : List Mass := [M67,M70,M71,M72,M73,M74,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M14,M105,M106]
private abbrev HS50 : Fin 5 → Shape := ![⟨330,459,100,6202⟩,⟨385,536,117,6442⟩,⟨494,687,148,14426⟩,⟨913,1270,278,26534⟩,⟨2748,3824,824,67796⟩]
private def ML84 : List Mass := [M69,M94,M95,M96,M97,M98,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M14,M105,M106]
private abbrev HS51 : Fin 5 → Shape := ![⟨330,459,100,5348⟩,⟨385,536,117,6442⟩,⟨494,687,148,14426⟩,⟨913,1270,278,26534⟩,⟨2748,3824,824,67796⟩]
private def ML85 : List Mass := [M67,M94,M95,M96,M97,M98,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M14,M105,M106]
private abbrev HS52 : Fin 5 → Shape := ![⟨330,459,100,7486⟩,⟨385,536,117,10570⟩,⟨494,687,148,14426⟩,⟨913,1270,278,26534⟩,⟨2748,3824,824,79570⟩]
private def ML86 : List Mass := [M66,M1,M2,M3,M4,M5,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M14,M15,M16]
private abbrev HS53 : Fin 5 → Shape := ![⟨330,459,100,6202⟩,⟨385,536,117,10570⟩,⟨494,687,148,14426⟩,⟨913,1270,278,26534⟩,⟨2748,3824,824,79570⟩]
private def ML87 : List Mass := [M69,M129,M2,M3,M4,M5,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M14,M15,M16]
private abbrev W15 : List (Option ℕ) := [some 0,some 0,some 0,none,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,some 1,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,some 0,some 2,none,some 0,some 0,some 3,some 3,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 6,some 5,none,none,none,none,none,none,none,none,some 2,some 2,some 13,none,some 2,none,none,none,some 5,none,none,none,none,some 15,some 79,some 73,some 16,none,none,none]
private abbrev HS54 : Fin 5 → Shape := ![⟨330,459,100,5348⟩,⟨385,536,117,10570⟩,⟨494,687,148,14426⟩,⟨913,1270,278,26534⟩,⟨2748,3824,824,79570⟩]
private def ML88 : List Mass := [M67,M68,M2,M3,M4,M5,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M14,M15,M16]
private abbrev HS55 : Fin 5 → Shape := ![⟨330,459,100,8728⟩,⟨385,536,117,10570⟩,⟨494,687,148,12260⟩,⟨913,1270,278,26534⟩,⟨2748,3824,824,67796⟩]
private def ML89 : List Mass := [M0,M1,M2,M3,M4,M5,M32,M33,M33,M34,M35,M35,M35,M36,M36,M36,M36,M11,M11,M11,M12,M13,M14,M105,M106]
private abbrev M141 : Mass := ![26534, 1078, 296, 0]
private def ML90 : List Mass := [M17,M18,M18,M19,M19,M19,M19,M19,M19,M19,M41,M41,M141,M141,M141,M42,M42,M42,M42,M42,M22,M22,M107,M108,M108,M109]
private abbrev M142 : Mass := ![0, 0, 26534, 1374]
private def ML91 : List Mass := [M17,M25,M25,M26,M26,M26,M26,M26,M26,M26,M44,M44,M142,M142,M142,M45,M45,M45,M45,M45,M29,M29,M110,M111,M111,M112]
private abbrev HS56 : Fin 5 → Shape := ![⟨330,459,100,8728⟩,⟨385,536,117,10570⟩,⟨494,687,148,14426⟩,⟨913,1270,278,22460⟩,⟨2748,3824,824,67796⟩]
private def ML92 : List Mass := [M0,M1,M2,M3,M4,M5,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M37,M37,M37,M38,M39,M40,M105,M106]
private def ML93 : List Mass := [M17,M18,M18,M19,M19,M19,M19,M19,M19,M19,M20,M20,M20,M20,M20,M21,M21,M21,M21,M21,M43,M43,M107,M108,M108,M109]
private def ML94 : List Mass := [M17,M25,M25,M26,M26,M26,M26,M26,M26,M26,M27,M27,M27,M27,M27,M28,M28,M28,M28,M28,M46,M46,M110,M111,M111,M112]
private abbrev W16 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,some 1,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,some 0,some 2,none,some 0,some 0,some 3,some 3,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 6,some 6,none,none,none,none,none,none,none,none,some 2,some 2,some 13,some 12,some 2,none,none,none,some 5,none,none,none,none,some 15,some 82,some 77,some 16,none,none,none]
private abbrev HS57 : Fin 5 → Shape := ![⟨330,459,100,8728⟩,⟨385,536,117,10570⟩,⟨494,687,148,14426⟩,⟨913,1270,278,16006⟩,⟨2748,3824,824,48940⟩]
private abbrev M143 : Mass := ![1151, 18842, 160892, 1062908]
private abbrev M144 : Mass := ![1151, 18842, 160892, 956733]
private def ML95 : List Mass := [M0,M1,M2,M3,M4,M5,M6,M7,M7,M8,M9,M9,M143,M144,M144,M144,M144,M52,M52,M52,M53,M54,M55,M121,M122]
private abbrev M145 : Mass := ![43278, 1984, 556, 0]
private abbrev M146 : Mass := ![48940, 3000, 824, 0]
private def ML96 : List Mass := [M17,M18,M18,M19,M19,M19,M19,M19,M19,M19,M20,M20,M20,M20,M20,M21,M21,M21,M21,M21,M145,M145,M146,M124,M125,M109]
private abbrev M147 : Mass := ![0, 0, 43278, 2540]
private abbrev M148 : Mass := ![0, 0, 48940, 3824]
private def ML97 : List Mass := [M17,M25,M25,M26,M26,M26,M26,M26,M26,M26,M27,M27,M27,M27,M27,M28,M28,M28,M28,M28,M147,M147,M148,M127,M128,M112]
private abbrev W17 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,some 1,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,some 0,some 2,none,some 0,some 0,some 3,some 3,none,none,none,none,none,some 0,some 3,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 7,some 6,none,none,none,none,none,none,none,none,some 2,some 2,some 14,none,some 2,none,none,none,some 5,none,none,none,none,some 15,some 87,some 86,some 16,none,none,none]
private abbrev HS58 : Fin 5 → Shape := ![⟨330,459,100,8728⟩,⟨385,536,117,10570⟩,⟨494,687,148,12260⟩,⟨913,1270,278,22460⟩,⟨2748,3824,824,67796⟩]
private def ML98 : List Mass := [M0,M1,M2,M3,M4,M5,M32,M33,M33,M34,M35,M35,M35,M36,M36,M36,M36,M37,M37,M37,M38,M39,M40,M105,M106]
private def ML99 : List Mass := [M17,M18,M18,M19,M19,M19,M19,M19,M19,M19,M41,M41,M41,M41,M41,M42,M42,M42,M42,M42,M43,M43,M107,M108,M108,M109]
private def ML100 : List Mass := [M17,M25,M25,M26,M26,M26,M26,M26,M26,M26,M44,M44,M44,M44,M44,M45,M45,M45,M45,M45,M46,M46,M110,M111,M111,M112]
private abbrev HS59 : Fin 5 → Shape := ![⟨330,459,100,8728⟩,⟨385,536,117,10570⟩,⟨494,687,148,8826⟩,⟨913,1270,278,16006⟩,⟨2748,3824,824,67796⟩]
private def ML101 : List Mass := [M0,M1,M2,M3,M4,M5,M47,M48,M48,M49,M50,M50,M50,M51,M51,M51,M51,M52,M52,M52,M53,M54,M55,M105,M106]
private def ML102 : List Mass := [M17,M18,M18,M19,M19,M19,M19,M19,M19,M19,M58,M58,M58,M58,M58,M59,M59,M59,M59,M59,M60,M61,M107,M108,M108,M109]
private def ML103 : List Mass := [M17,M25,M25,M26,M26,M26,M26,M26,M26,M26,M62,M62,M62,M62,M62,M63,M63,M63,M63,M63,M64,M65,M110,M111,M111,M112]
private abbrev W18 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,some 1,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,none,none,none,some 0,some 0,some 4,some 4,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 7,some 6,none,none,none,none,none,none,none,none,some 2,some 2,some 14,none,some 2,none,none,none,some 5,none,none,none,none,some 15,some 82,some 77,some 16,none,none,none]
private abbrev HS60 : Fin 5 → Shape := ![⟨330,459,100,8728⟩,⟨385,536,117,10570⟩,⟨494,687,148,12260⟩,⟨913,1270,278,16006⟩,⟨2748,3824,824,48940⟩]
private abbrev M149 : Mass := ![1151, 18205, 160892, 903317]
private abbrev M150 : Mass := ![1151, 18205, 160892, 813084]
private def ML104 : List Mass := [M0,M1,M2,M3,M4,M5,M32,M33,M33,M34,M35,M35,M149,M150,M150,M150,M150,M52,M52,M52,M53,M54,M55,M121,M122]
private abbrev M151 : Mass := ![36780, 1984, 556, 0]
private def ML105 : List Mass := [M17,M18,M18,M19,M19,M19,M19,M19,M19,M19,M41,M41,M41,M41,M41,M42,M42,M42,M42,M42,M151,M151,M146,M124,M125,M109]
private abbrev M152 : Mass := ![0, 0, 36780, 2540]
private def ML106 : List Mass := [M17,M25,M25,M26,M26,M26,M26,M26,M26,M26,M44,M44,M44,M44,M44,M45,M45,M45,M45,M45,M152,M152,M148,M127,M128,M112]
private abbrev W19 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,some 1,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,some 0,some 2,none,some 0,some 0,some 3,some 3,none,none,none,none,none,none,some 3,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 7,some 6,none,none,none,none,none,none,none,none,some 2,some 2,some 14,none,some 2,none,none,none,some 5,none,none,none,none,some 15,some 87,some 86,some 16,none,none,none]
private abbrev HS61 : Fin 5 → Shape := ![⟨330,459,100,8728⟩,⟨385,536,117,10570⟩,⟨494,687,148,8826⟩,⟨913,1270,278,16006⟩,⟨2748,3824,824,56500⟩]
private def ML107 : List Mass := [M0,M1,M2,M3,M4,M5,M47,M48,M48,M49,M50,M50,M50,M51,M51,M51,M51,M52,M52,M52,M53,M54,M55,M114,M115]
private def ML108 : List Mass := [M17,M18,M18,M19,M19,M19,M19,M19,M19,M19,M58,M58,M58,M58,M58,M59,M59,M59,M59,M59,M60,M61,M116,M117,M117,M109]
private def ML109 : List Mass := [M17,M25,M25,M26,M26,M26,M26,M26,M26,M26,M62,M62,M62,M62,M62,M63,M63,M63,M63,M63,M64,M65,M118,M119,M119,M112]
private abbrev W20 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,some 1,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,none,none,none,some 0,some 0,some 4,some 4,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 7,some 6,none,none,none,none,none,none,none,none,some 2,some 2,some 14,none,some 2,none,none,none,some 5,none,none,none,none,some 15,some 85,some 82,some 16,none,none,none]
private abbrev HS62 : Fin 5 → Shape := ![⟨330,459,100,8728⟩,⟨385,536,117,10570⟩,⟨494,687,148,10202⟩,⟨913,1270,278,16006⟩,⟨2748,3824,824,48940⟩]
private def ML110 : List Mass := [M0,M1,M2,M3,M4,M5,M75,M76,M76,M77,M78,M78,M78,M79,M79,M79,M79,M52,M52,M52,M53,M54,M55,M121,M122]
private def ML111 : List Mass := [M17,M18,M18,M19,M19,M19,M19,M19,M19,M19,M58,M58,M58,M58,M58,M87,M87,M87,M87,M87,M60,M61,M146,M124,M125,M109]
private def ML112 : List Mass := [M17,M25,M25,M26,M26,M26,M26,M26,M26,M26,M62,M62,M62,M62,M62,M92,M92,M92,M92,M92,M64,M65,M148,M127,M128,M112]
private abbrev W21 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,some 1,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,none,none,none,some 0,some 0,some 4,some 3,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 7,some 6,none,none,none,none,none,none,none,none,some 2,some 2,some 14,none,some 2,none,none,none,some 5,none,none,none,none,some 15,some 87,some 86,some 16,none,none,none]
private abbrev HS63 : Fin 5 → Shape := ![⟨330,459,100,8728⟩,⟨385,536,117,10570⟩,⟨494,687,148,8826⟩,⟨913,1270,278,16006⟩,⟨2748,3824,824,48940⟩]
private def ML113 : List Mass := [M0,M1,M2,M3,M4,M5,M47,M48,M48,M49,M50,M50,M50,M51,M51,M51,M51,M52,M52,M52,M53,M54,M55,M121,M122]
private def ML114 : List Mass := [M17,M18,M18,M19,M19,M19,M19,M19,M19,M19,M58,M58,M58,M58,M58,M59,M59,M59,M59,M59,M60,M61,M146,M124,M125,M109]
private def ML115 : List Mass := [M17,M25,M25,M26,M26,M26,M26,M26,M26,M26,M62,M62,M62,M62,M62,M63,M63,M63,M63,M63,M64,M65,M148,M127,M128,M112]
private abbrev W22 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,some 1,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,none,none,none,some 0,some 0,some 4,some 4,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 7,some 6,none,none,none,none,none,none,none,none,some 2,some 2,some 14,none,some 2,none,none,none,some 5,none,none,none,none,some 15,some 87,some 86,some 16,none,none,none]
private abbrev HS64 : Fin 5 → Shape := ![⟨330,459,100,8728⟩,⟨385,536,117,10570⟩,⟨494,687,148,8826⟩,⟨913,1270,278,22460⟩,⟨2748,3824,824,67796⟩]
private def ML116 : List Mass := [M0,M1,M2,M3,M4,M5,M47,M48,M48,M49,M50,M50,M50,M51,M51,M51,M51,M37,M37,M37,M38,M39,M40,M105,M106]
private abbrev M153 : Mass := ![22460, 1078, 296, 0]
private def ML117 : List Mass := [M17,M18,M18,M19,M19,M19,M19,M19,M19,M19,M58,M58,M153,M153,M153,M59,M59,M59,M59,M59,M43,M43,M107,M108,M108,M109]
private abbrev M154 : Mass := ![0, 0, 22460, 1374]
private def ML118 : List Mass := [M17,M25,M25,M26,M26,M26,M26,M26,M26,M26,M62,M62,M154,M154,M154,M63,M63,M63,M63,M63,M46,M46,M110,M111,M111,M112]
private abbrev W23 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,some 1,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,none,none,none,some 0,some 0,some 4,some 4,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 6,some 6,none,none,none,none,none,none,none,none,some 2,some 2,some 13,some 12,some 2,none,none,none,some 5,none,none,none,none,some 15,some 82,some 77,some 16,none,none,none]
private abbrev HS65 : Fin 5 → Shape := ![⟨330,459,100,7486⟩,⟨385,536,117,10570⟩,⟨494,687,148,8826⟩,⟨913,1270,278,16006⟩,⟨2748,3824,824,67796⟩]
private def ML119 : List Mass := [M66,M1,M2,M3,M4,M5,M47,M48,M48,M49,M50,M50,M50,M51,M51,M51,M51,M52,M52,M52,M53,M54,M55,M105,M106]
private abbrev HS66 : Fin 5 → Shape := ![⟨330,459,100,7486⟩,⟨385,536,117,10570⟩,⟨494,687,148,8826⟩,⟨913,1270,278,16006⟩,⟨2748,3824,824,56500⟩]
private def ML120 : List Mass := [M66,M1,M2,M3,M4,M5,M47,M48,M48,M49,M50,M50,M50,M51,M51,M51,M51,M52,M52,M52,M53,M54,M55,M114,M115]
private abbrev HS67 : Fin 5 → Shape := ![⟨330,459,100,7486⟩,⟨385,536,117,10570⟩,⟨494,687,148,8826⟩,⟨913,1270,278,16006⟩,⟨2748,3824,824,48940⟩]
private def ML121 : List Mass := [M66,M1,M2,M3,M4,M5,M47,M48,M48,M49,M50,M50,M50,M51,M51,M51,M51,M52,M52,M52,M53,M54,M55,M121,M122]
private abbrev HS68 : Fin 5 → Shape := ![⟨330,459,100,5348⟩,⟨385,536,117,10570⟩,⟨494,687,148,8826⟩,⟨913,1270,278,16006⟩,⟨2748,3824,824,56500⟩]
private def ML122 : List Mass := [M67,M68,M2,M3,M4,M5,M47,M48,M48,M49,M50,M50,M50,M51,M51,M51,M51,M52,M52,M52,M53,M54,M55,M114,M115]
private abbrev W24 : List (Option ℕ) := [some 0,some 0,some 0,none,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,some 1,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,none,none,none,some 0,some 0,some 4,some 4,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 7,some 6,none,none,none,none,none,none,none,none,some 2,some 2,some 14,none,some 2,none,none,none,some 5,none,none,none,none,some 15,some 85,some 82,some 16,none,none,none]
private abbrev HS69 : Fin 5 → Shape := ![⟨330,459,100,6202⟩,⟨385,536,117,10570⟩,⟨494,687,148,8826⟩,⟨913,1270,278,16006⟩,⟨2748,3824,824,48940⟩]
private def ML123 : List Mass := [M69,M129,M2,M3,M4,M5,M47,M48,M48,M49,M50,M50,M50,M51,M51,M51,M51,M52,M52,M52,M53,M54,M55,M121,M122]
private abbrev W25 : List (Option ℕ) := [some 0,some 0,some 0,none,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,some 1,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,none,none,none,some 0,some 0,some 4,some 4,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 7,some 6,none,none,none,none,none,none,none,none,some 2,some 2,some 14,none,some 2,none,none,none,some 5,none,none,none,none,some 15,some 87,some 86,some 16,none,none,none]
private abbrev HS70 : Fin 5 → Shape := ![⟨330,459,100,5348⟩,⟨385,536,117,10570⟩,⟨494,687,148,8826⟩,⟨913,1270,278,16006⟩,⟨2748,3824,824,48940⟩]
private def ML124 : List Mass := [M67,M68,M2,M3,M4,M5,M47,M48,M48,M49,M50,M50,M50,M51,M51,M51,M51,M52,M52,M52,M53,M54,M55,M121,M122]
private abbrev HS71 : Fin 5 → Shape := ![⟨330,459,100,7486⟩,⟨385,536,117,10570⟩,⟨494,687,148,8826⟩,⟨913,1270,278,22460⟩,⟨2748,3824,824,67796⟩]
private def ML125 : List Mass := [M66,M1,M2,M3,M4,M5,M47,M48,M48,M49,M50,M50,M50,M51,M51,M51,M51,M37,M37,M37,M38,M39,M40,M105,M106]
private abbrev HS72 : Fin 5 → Shape := ![⟨330,459,100,8728⟩,⟨385,536,117,9028⟩,⟨494,687,148,14426⟩,⟨913,1270,278,26534⟩,⟨2748,3824,824,79570⟩]
private def ML126 : List Mass := [M0,M130,M131,M132,M133,M134,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M14,M15,M16]
private def ML127 : List Mass := [M17,M135,M135,M136,M136,M136,M136,M136,M136,M136,M20,M20,M20,M20,M20,M21,M21,M21,M21,M21,M22,M22,M23,M24,M24,M24]
private def ML128 : List Mass := [M17,M137,M137,M138,M138,M138,M138,M138,M138,M138,M27,M27,M27,M27,M27,M28,M28,M28,M28,M28,M29,M29,M30,M31,M31,M31]
private abbrev W26 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,none,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,some 0,some 2,none,some 0,some 0,some 3,some 3,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 6,some 5,none,none,none,none,none,none,none,none,some 2,some 2,some 13,none,some 2,none,none,none,some 5,none,none,none,none,some 15,some 79,some 73,some 16,none,none,none]
private abbrev HS73 : Fin 5 → Shape := ![⟨330,459,100,8728⟩,⟨385,536,117,7474⟩,⟨494,687,148,14426⟩,⟨913,1270,278,26534⟩,⟨2748,3824,824,79570⟩]
private def ML129 : List Mass := [M0,M70,M71,M72,M73,M74,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M14,M15,M16]
private def ML130 : List Mass := [M17,M84,M84,M85,M85,M85,M85,M85,M85,M85,M20,M20,M20,M20,M20,M21,M21,M21,M21,M21,M22,M22,M23,M24,M24,M24]
private def ML131 : List Mass := [M17,M89,M89,M90,M90,M90,M90,M90,M90,M90,M27,M27,M27,M27,M27,M28,M28,M28,M28,M28,M29,M29,M30,M31,M31,M31]
private abbrev HS74 : Fin 5 → Shape := ![⟨330,459,100,8728⟩,⟨385,536,117,6442⟩,⟨494,687,148,14426⟩,⟨913,1270,278,26534⟩,⟨2748,3824,824,79570⟩]
private def ML132 : List Mass := [M0,M94,M95,M96,M97,M98,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M14,M15,M16]
private def ML133 : List Mass := [M17,M99,M99,M100,M100,M100,M139,M139,M139,M139,M20,M20,M20,M20,M20,M21,M21,M21,M21,M21,M22,M22,M23,M24,M24,M24]
private def ML134 : List Mass := [M17,M102,M102,M103,M103,M103,M140,M140,M140,M140,M27,M27,M27,M27,M27,M28,M28,M28,M28,M28,M29,M29,M30,M31,M31,M31]
private abbrev HS75 : Fin 5 → Shape := ![⟨330,459,100,8728⟩,⟨385,536,117,9028⟩,⟨494,687,148,8826⟩,⟨913,1270,278,16006⟩,⟨2748,3824,824,67796⟩]
private def ML135 : List Mass := [M0,M130,M131,M132,M133,M134,M47,M48,M48,M49,M50,M50,M50,M51,M51,M51,M51,M52,M52,M52,M53,M54,M55,M105,M106]
private abbrev M155 : Mass := ![18056, 1078, 296, 0]
private def ML136 : List Mass := [M17,M135,M135,M136,M136,M136,M136,M136,M136,M136,M155,M155,M155,M155,M155,M59,M59,M59,M59,M59,M60,M61,M107,M108,M108,M109]
private abbrev M156 : Mass := ![0, 0, 18056, 1374]
private def ML137 : List Mass := [M17,M137,M137,M138,M138,M138,M138,M138,M138,M138,M156,M156,M156,M156,M156,M63,M63,M63,M63,M63,M64,M65,M110,M111,M111,M112]
private abbrev W27 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,none,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,none,none,none,some 0,some 0,some 4,some 4,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 7,some 6,none,none,none,none,none,none,none,none,some 2,some 2,some 14,none,some 2,none,none,none,some 5,none,none,none,none,some 15,some 82,some 77,some 16,none,none,none]
private abbrev HS76 : Fin 5 → Shape := ![⟨330,459,100,8728⟩,⟨385,536,117,9028⟩,⟨494,687,148,8826⟩,⟨913,1270,278,16006⟩,⟨2748,3824,824,48940⟩]
private def ML138 : List Mass := [M0,M130,M131,M132,M133,M134,M47,M48,M48,M49,M50,M50,M50,M51,M51,M51,M51,M52,M52,M52,M53,M54,M55,M121,M122]
private def ML139 : List Mass := [M17,M135,M135,M136,M136,M136,M136,M136,M136,M136,M155,M155,M155,M155,M155,M59,M59,M59,M59,M59,M60,M61,M146,M124,M125,M109]
private def ML140 : List Mass := [M17,M137,M137,M138,M138,M138,M138,M138,M138,M138,M156,M156,M156,M156,M156,M63,M63,M63,M63,M63,M64,M65,M148,M127,M128,M112]
private abbrev W28 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,none,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,none,none,none,some 0,some 0,some 4,some 4,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 7,some 6,none,none,none,none,none,none,none,none,some 2,some 2,some 14,none,some 2,none,none,none,some 5,none,none,none,none,some 15,some 87,some 86,some 16,none,none,none]
private abbrev HS77 : Fin 5 → Shape := ![⟨330,459,100,8728⟩,⟨385,536,117,7474⟩,⟨494,687,148,8826⟩,⟨913,1270,278,16006⟩,⟨2748,3824,824,48940⟩]
private def ML141 : List Mass := [M0,M70,M71,M72,M73,M74,M47,M48,M48,M49,M50,M50,M50,M51,M51,M51,M51,M52,M52,M52,M53,M54,M55,M121,M122]
private def ML142 : List Mass := [M17,M84,M84,M85,M85,M85,M85,M85,M85,M85,M101,M101,M101,M101,M101,M59,M59,M59,M59,M59,M60,M61,M146,M124,M125,M109]
private def ML143 : List Mass := [M17,M89,M89,M90,M90,M90,M90,M90,M90,M90,M104,M104,M104,M104,M104,M63,M63,M63,M63,M63,M64,M65,M148,M127,M128,M112]
private abbrev HS78 : Fin 5 → Shape := ![⟨330,459,100,8728⟩,⟨385,536,117,6442⟩,⟨494,687,148,8826⟩,⟨913,1270,278,16006⟩,⟨2748,3824,824,48940⟩]
private def ML144 : List Mass := [M0,M94,M95,M96,M97,M98,M47,M48,M48,M49,M50,M50,M50,M51,M51,M51,M51,M52,M52,M52,M53,M54,M55,M121,M122]
private def ML145 : List Mass := [M17,M99,M99,M100,M100,M100,M100,M100,M100,M100,M101,M101,M101,M101,M101,M59,M59,M59,M59,M59,M60,M61,M146,M124,M125,M109]
private def ML146 : List Mass := [M17,M102,M102,M103,M103,M103,M103,M103,M103,M103,M104,M104,M104,M104,M104,M63,M63,M63,M63,M63,M64,M65,M148,M127,M128,M112]
private abbrev HS79 : Fin 5 → Shape := ![⟨330,459,100,7486⟩,⟨385,536,117,9028⟩,⟨494,687,148,8826⟩,⟨913,1270,278,16006⟩,⟨2748,3824,824,67796⟩]
private def ML147 : List Mass := [M66,M130,M131,M132,M133,M134,M47,M48,M48,M49,M50,M50,M50,M51,M51,M51,M51,M52,M52,M52,M53,M54,M55,M105,M106]
private abbrev HS80 : Fin 5 → Shape := ![⟨330,459,100,6202⟩,⟨385,536,117,7474⟩,⟨494,687,148,8826⟩,⟨913,1270,278,16006⟩,⟨2748,3824,824,48940⟩]
private def ML148 : List Mass := [M69,M70,M71,M72,M73,M74,M47,M48,M48,M49,M50,M50,M50,M51,M51,M51,M51,M52,M52,M52,M53,M54,M55,M121,M122]
private abbrev HS81 : Fin 5 → Shape := ![⟨330,459,100,5348⟩,⟨385,536,117,7474⟩,⟨494,687,148,8826⟩,⟨913,1270,278,16006⟩,⟨2748,3824,824,48940⟩]
private def ML149 : List Mass := [M67,M70,M71,M72,M73,M74,M47,M48,M48,M49,M50,M50,M50,M51,M51,M51,M51,M52,M52,M52,M53,M54,M55,M121,M122]
private abbrev HS82 : Fin 5 → Shape := ![⟨330,459,100,6202⟩,⟨385,536,117,6442⟩,⟨494,687,148,8826⟩,⟨913,1270,278,16006⟩,⟨2748,3824,824,48940⟩]
private def ML150 : List Mass := [M69,M94,M95,M96,M97,M98,M47,M48,M48,M49,M50,M50,M50,M51,M51,M51,M51,M52,M52,M52,M53,M54,M55,M121,M122]
private abbrev HS83 : Fin 5 → Shape := ![⟨330,459,100,5348⟩,⟨385,536,117,6442⟩,⟨494,687,148,8826⟩,⟨913,1270,278,16006⟩,⟨2748,3824,824,48940⟩]
private def ML151 : List Mass := [M67,M94,M95,M96,M97,M98,M47,M48,M48,M49,M50,M50,M50,M51,M51,M51,M51,M52,M52,M52,M53,M54,M55,M121,M122]
private abbrev HS84 : Fin 5 → Shape := ![⟨330,459,100,7486⟩,⟨385,536,117,9028⟩,⟨494,687,148,14426⟩,⟨913,1270,278,26534⟩,⟨2748,3824,824,79570⟩]
private def ML152 : List Mass := [M66,M130,M131,M132,M133,M134,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M14,M15,M16]
private abbrev HS85 : Fin 5 → Shape := ![⟨330,459,100,6202⟩,⟨385,536,117,9028⟩,⟨494,687,148,14426⟩,⟨913,1270,278,26534⟩,⟨2748,3824,824,79570⟩]
private def ML153 : List Mass := [M69,M130,M131,M132,M133,M134,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M14,M15,M16]
private abbrev HS86 : Fin 5 → Shape := ![⟨330,459,100,5348⟩,⟨385,536,117,9028⟩,⟨494,687,148,14426⟩,⟨913,1270,278,26534⟩,⟨2748,3824,824,79570⟩]
private def ML154 : List Mass := [M67,M130,M131,M132,M133,M134,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M14,M15,M16]
private abbrev HS87 : Fin 5 → Shape := ![⟨330,459,100,7486⟩,⟨385,536,117,7474⟩,⟨494,687,148,14426⟩,⟨913,1270,278,26534⟩,⟨2748,3824,824,79570⟩]
private def ML155 : List Mass := [M66,M70,M71,M72,M73,M74,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M14,M15,M16]
private abbrev HS88 : Fin 5 → Shape := ![⟨330,459,100,7486⟩,⟨385,536,117,6442⟩,⟨494,687,148,14426⟩,⟨913,1270,278,26534⟩,⟨2748,3824,824,79570⟩]
private def ML156 : List Mass := [M66,M94,M95,M96,M97,M98,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M14,M15,M16]
private abbrev HS89 : Fin 5 → Shape := ![⟨330,459,100,6202⟩,⟨385,536,117,7474⟩,⟨494,687,148,14426⟩,⟨913,1270,278,26534⟩,⟨2748,3824,824,79570⟩]
private def ML157 : List Mass := [M69,M70,M71,M72,M73,M74,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M14,M15,M16]
private abbrev HS90 : Fin 5 → Shape := ![⟨330,459,100,5348⟩,⟨385,536,117,7474⟩,⟨494,687,148,14426⟩,⟨913,1270,278,26534⟩,⟨2748,3824,824,79570⟩]
private def ML158 : List Mass := [M67,M70,M71,M72,M73,M74,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M14,M15,M16]
private abbrev HS91 : Fin 5 → Shape := ![⟨330,459,100,6202⟩,⟨385,536,117,6442⟩,⟨494,687,148,14426⟩,⟨913,1270,278,26534⟩,⟨2748,3824,824,79570⟩]
private def ML159 : List Mass := [M69,M94,M95,M96,M97,M98,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M14,M15,M16]
private abbrev HS92 : Fin 5 → Shape := ![⟨330,459,100,5348⟩,⟨385,536,117,6442⟩,⟨494,687,148,14426⟩,⟨913,1270,278,26534⟩,⟨2748,3824,824,79570⟩]
private def ML160 : List Mass := [M67,M94,M95,M96,M97,M98,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M14,M15,M16]
private abbrev HS93 : Fin 5 → Shape := ![⟨385,536,117,9028⟩,⟨385,536,117,9028⟩,⟨494,687,148,14426⟩,⟨913,1270,278,26534⟩,⟨2748,3824,824,67796⟩]
private abbrev M157 : Mass := ![17704, 223328, 1032982, 5582768]
private def ML161 : List Mass := [M157,M130,M131,M132,M133,M134,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M14,M105,M106]
private abbrev HS94 : Fin 5 → Shape := ![⟨385,536,117,9028⟩,⟨385,536,117,9028⟩,⟨494,687,148,14426⟩,⟨913,1270,278,26534⟩,⟨2748,3824,824,48940⟩]
private def ML162 : List Mass := [M157,M130,M131,M132,M133,M134,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M120,M121,M122]
private abbrev HS95 : Fin 5 → Shape := ![⟨385,536,117,8728⟩,⟨385,536,117,7474⟩,⟨494,687,148,14426⟩,⟨913,1270,278,26534⟩,⟨2748,3824,824,48940⟩]
private def ML163 : List Mass := [M0,M70,M71,M72,M73,M74,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M120,M121,M122]
private abbrev HS96 : Fin 5 → Shape := ![⟨385,536,117,8728⟩,⟨385,536,117,6442⟩,⟨494,687,148,14426⟩,⟨913,1270,278,26534⟩,⟨2748,3824,824,48940⟩]
private abbrev HS97 : Fin 5 → Shape := ![⟨385,536,117,10570⟩,⟨385,536,117,10570⟩,⟨494,687,148,8826⟩,⟨913,1270,278,16006⟩,⟨2748,3824,824,48940⟩]
private abbrev M158 : Mass := ![17704, 229496, 1066906, 5903504]
private def ML164 : List Mass := [M158,M1,M2,M3,M4,M5,M47,M48,M48,M49,M50,M50,M50,M51,M51,M51,M51,M52,M52,M52,M53,M54,M55,M121,M122]
private abbrev HS98 : Fin 5 → Shape := ![⟨385,536,117,9028⟩,⟨385,536,117,9028⟩,⟨494,687,148,14426⟩,⟨913,1270,278,26534⟩,⟨2748,3824,824,79570⟩]
private def ML165 : List Mass := [M157,M130,M131,M132,M133,M134,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M14,M15,M16]
private abbrev HS99 : Fin 5 → Shape := ![⟨385,536,117,8728⟩,⟨385,536,117,7474⟩,⟨494,687,148,14426⟩,⟨913,1270,278,26534⟩,⟨2748,3824,824,79570⟩]
private abbrev HS100 : Fin 5 → Shape := ![⟨385,536,117,8728⟩,⟨385,536,117,6442⟩,⟨494,687,148,14426⟩,⟨913,1270,278,26534⟩,⟨2748,3824,824,79570⟩]
private abbrev HS101 : Fin 5 → Shape := ![⟨385,536,117,9028⟩,⟨385,536,117,9028⟩,⟨494,687,148,12260⟩,⟨913,1270,278,22460⟩,⟨2748,3824,824,67796⟩]
private def ML166 : List Mass := [M157,M130,M131,M132,M133,M134,M32,M33,M33,M34,M35,M35,M35,M36,M36,M36,M36,M37,M37,M37,M38,M39,M40,M105,M106]
private def ML167 : List Mass := [M17,M135,M135,M136,M136,M136,M136,M136,M136,M136,M41,M41,M41,M41,M41,M42,M42,M42,M42,M42,M43,M43,M107,M108,M108,M109]
private def ML168 : List Mass := [M17,M137,M137,M138,M138,M138,M138,M138,M138,M138,M44,M44,M44,M44,M44,M45,M45,M45,M45,M45,M46,M46,M110,M111,M111,M112]
private abbrev W29 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,none,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,some 0,some 2,none,some 0,some 0,some 3,some 3,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 6,some 6,none,none,none,none,none,none,none,none,some 2,some 2,some 13,some 12,some 2,none,none,none,some 5,none,none,none,none,some 15,some 82,some 77,some 16,none,none,none]
private abbrev HS102 : Fin 5 → Shape := ![⟨385,536,117,9028⟩,⟨385,536,117,9028⟩,⟨494,687,148,12260⟩,⟨913,1270,278,22460⟩,⟨2748,3824,824,48940⟩]
private def ML169 : List Mass := [M157,M130,M131,M132,M133,M134,M32,M33,M33,M34,M35,M35,M35,M36,M36,M36,M36,M37,M37,M37,M38,M39,M40,M121,M122]
private def ML170 : List Mass := [M17,M135,M135,M136,M136,M136,M136,M136,M136,M136,M41,M41,M41,M41,M41,M42,M42,M42,M42,M42,M43,M43,M146,M124,M125,M109]
private def ML171 : List Mass := [M17,M137,M137,M138,M138,M138,M138,M138,M138,M138,M44,M44,M44,M44,M44,M45,M45,M45,M45,M45,M46,M46,M148,M127,M128,M112]
private abbrev W30 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,none,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,some 0,some 2,none,some 0,some 0,some 3,some 3,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 6,some 6,none,none,none,none,none,none,none,none,some 2,some 2,some 13,some 12,some 2,none,none,none,some 5,none,none,none,none,some 15,some 87,some 86,some 16,none,none,none]
private abbrev HS103 : Fin 5 → Shape := ![⟨385,536,117,9028⟩,⟨385,536,117,9028⟩,⟨494,687,148,10202⟩,⟨913,1270,278,18590⟩,⟨2748,3824,824,48940⟩]
private def ML172 : List Mass := [M157,M130,M131,M132,M133,M134,M75,M76,M76,M77,M78,M78,M78,M79,M79,M79,M79,M80,M80,M80,M81,M82,M83,M121,M122]
private def ML173 : List Mass := [M17,M135,M135,M136,M136,M136,M136,M136,M136,M136,M86,M86,M86,M86,M86,M87,M87,M87,M87,M87,M88,M88,M146,M124,M125,M109]
private def ML174 : List Mass := [M17,M137,M137,M138,M138,M138,M138,M138,M138,M138,M91,M91,M91,M91,M91,M92,M92,M92,M92,M92,M93,M93,M148,M127,M128,M112]
private abbrev W31 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,none,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,none,none,none,some 0,some 0,some 4,some 3,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 7,some 6,none,none,none,none,none,none,none,none,some 2,some 2,some 14,some 13,some 2,none,none,none,some 5,none,none,none,none,some 15,some 87,some 86,some 16,none,none,none]
private abbrev HS104 : Fin 5 → Shape := ![⟨385,536,117,9028⟩,⟨385,536,117,9028⟩,⟨494,687,148,8826⟩,⟨913,1270,278,16006⟩,⟨2748,3824,824,48940⟩]
private def ML175 : List Mass := [M157,M130,M131,M132,M133,M134,M47,M48,M48,M49,M50,M50,M50,M51,M51,M51,M51,M52,M52,M52,M53,M54,M55,M121,M122]
private abbrev HS105 : Fin 5 → Shape := ![⟨385,536,117,8728⟩,⟨385,536,117,7474⟩,⟨494,687,148,10202⟩,⟨913,1270,278,18590⟩,⟨2748,3824,824,48940⟩]
private def ML176 : List Mass := [M0,M70,M71,M72,M73,M74,M75,M76,M76,M77,M78,M78,M78,M79,M79,M79,M79,M80,M80,M80,M81,M82,M83,M121,M122]
private def ML177 : List Mass := [M17,M84,M84,M85,M85,M85,M85,M85,M85,M85,M86,M86,M86,M86,M86,M87,M87,M87,M87,M87,M88,M88,M146,M124,M125,M109]
private def ML178 : List Mass := [M17,M89,M89,M90,M90,M90,M90,M90,M90,M90,M91,M91,M91,M91,M91,M92,M92,M92,M92,M92,M93,M93,M148,M127,M128,M112]
private abbrev HS106 : Fin 5 → Shape := ![⟨385,536,117,8728⟩,⟨385,536,117,7474⟩,⟨494,687,148,8826⟩,⟨913,1270,278,16006⟩,⟨2748,3824,824,48940⟩]
private abbrev HS107 : Fin 5 → Shape := ![⟨385,536,117,8728⟩,⟨385,536,117,6442⟩,⟨494,687,148,8826⟩,⟨913,1270,278,16006⟩,⟨2748,3824,824,48940⟩]
private abbrev HS108 : Fin 5 → Shape := ![⟨330,459,100,8728⟩,⟨494,687,148,10570⟩,⟨494,687,148,8826⟩,⟨913,1270,278,16006⟩,⟨2748,3824,824,48940⟩]
private abbrev M159 : Mass := ![12124, 179034, 821344, 5237435]
private abbrev M160 : Mass := ![12124, 179034, 821344, 4814635]
private abbrev M161 : Mass := ![11498, 173753, 821344, 4814635]
private abbrev M162 : Mass := ![4088, 55094, 361367, 1982087]
private abbrev M163 : Mass := ![3490, 53821, 354363, 1982087]
private def ML179 : List Mass := [M0,M159,M160,M161,M162,M163,M47,M48,M48,M49,M50,M50,M50,M51,M51,M51,M51,M52,M52,M52,M53,M54,M55,M121,M122]
private abbrev M164 : Mass := ![10570, 539, 148, 0]
private def ML180 : List Mass := [M17,M164,M164,M58,M58,M58,M58,M58,M58,M58,M58,M58,M58,M58,M58,M59,M59,M59,M59,M59,M60,M61,M146,M124,M125,M109]
private abbrev M165 : Mass := ![0, 0, 10570, 687]
private def ML181 : List Mass := [M17,M165,M165,M62,M62,M62,M62,M62,M62,M62,M62,M62,M62,M62,M62,M63,M63,M63,M63,M63,M64,M65,M148,M127,M128,M112]
private abbrev HS109 : Fin 5 → Shape := ![⟨330,459,100,6202⟩,⟨494,687,148,10570⟩,⟨494,687,148,10202⟩,⟨913,1270,278,18590⟩,⟨2748,3824,824,56500⟩]
private abbrev M166 : Mass := ![12124, 179034, 821344, 4994960]
private def ML182 : List Mass := [M69,M166,M160,M161,M162,M163,M75,M76,M76,M77,M78,M78,M78,M79,M79,M79,M79,M80,M80,M80,M81,M82,M83,M114,M115]
private def ML183 : List Mass := [M17,M164,M164,M58,M58,M58,M58,M58,M58,M58,M58,M58,M58,M58,M58,M87,M87,M87,M87,M87,M88,M88,M116,M117,M117,M109]
private def ML184 : List Mass := [M17,M165,M165,M62,M62,M62,M62,M62,M62,M62,M62,M62,M62,M62,M62,M92,M92,M92,M92,M92,M93,M93,M118,M119,M119,M112]
private abbrev W32 : List (Option ℕ) := [some 0,some 0,some 0,none,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,some 1,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,none,none,none,some 0,some 0,some 4,some 3,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 7,some 6,none,none,none,none,none,none,none,none,some 2,some 2,some 14,some 13,some 2,none,none,none,some 5,none,none,none,none,some 15,some 85,some 82,some 16,none,none,none]
private abbrev HS110 : Fin 5 → Shape := ![⟨330,459,100,6202⟩,⟨494,687,148,10570⟩,⟨494,687,148,10202⟩,⟨913,1270,278,18590⟩,⟨2748,3824,824,48940⟩]
private def ML185 : List Mass := [M69,M166,M160,M161,M162,M163,M75,M76,M76,M77,M78,M78,M78,M79,M79,M79,M79,M80,M80,M80,M81,M82,M83,M121,M122]
private def ML186 : List Mass := [M17,M164,M164,M58,M58,M58,M58,M58,M58,M58,M58,M58,M58,M58,M58,M87,M87,M87,M87,M87,M88,M88,M146,M124,M125,M109]
private def ML187 : List Mass := [M17,M165,M165,M62,M62,M62,M62,M62,M62,M62,M62,M62,M62,M62,M62,M92,M92,M92,M92,M92,M93,M93,M148,M127,M128,M112]
private abbrev W33 : List (Option ℕ) := [some 0,some 0,some 0,none,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,some 1,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,none,none,none,some 0,some 0,some 4,some 3,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 7,some 6,none,none,none,none,none,none,none,none,some 2,some 2,some 14,some 13,some 2,none,none,none,some 5,none,none,none,none,some 15,some 87,some 86,some 16,none,none,none]
private abbrev HS111 : Fin 5 → Shape := ![⟨330,459,100,5348⟩,⟨494,687,148,10570⟩,⟨494,687,148,8826⟩,⟨913,1270,278,16006⟩,⟨2748,3824,824,48940⟩]
private abbrev M167 : Mass := ![12124, 179034, 821344, 4885136]
private def ML188 : List Mass := [M67,M167,M160,M161,M162,M163,M47,M48,M48,M49,M50,M50,M50,M51,M51,M51,M51,M52,M52,M52,M53,M54,M55,M121,M122]

section Prof_p_0_0_0_0_0
def p_0_0_0_0_0 : Profile := ⟨HS0, ML0, [], [], ![0, 0, 0, 0], 0, 0, 257, 6038⟩
private def p_0_0_0_0_0_seedTab (i : ℕ) : Mass := ML1.getD i (fun _ => 0)
private theorem p_0_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_0_0_0_0_0.cutWeight 0) i k = p_0_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_0_0_0_0_0.cutWeight 0) p_0_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_0_0_0_0_0_seedLimit_eq : p_0_0_0_0_0.seedLimit = 1027328851 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_0_0_0_0_0.cutWeight 0) p_0_0_0_0_0.history p_0_0_0_0_0_seedTab p_0_0_0_0_0_seedRun]; decide +kernel
private def p_0_0_0_0_0_pointTab (i : ℕ) : Mass := ML2.getD i (fun _ => 0)
private theorem p_0_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_0_0_0_0_0.cutWeight 2) i k = p_0_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_0_0_0_0_0.cutWeight 2) p_0_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_0_0_0_0_0_pointLimit_eq : p_0_0_0_0_0.pointLimit = 308337308916 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_0_0_0_0_0.cutWeight 2) (fun _ => p_0_0_0_0_0.initialMass) p_0_0_0_0_0_pointTab p_0_0_0_0_0_pointRun]; decide +kernel
theorem p_0_0_0_0_0_valid : p_0_0_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_0_0_0_0_0 W0 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_0_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_0_0_0_0_0

section Prof_p_12_0_0_0_0
def p_12_0_0_0_0 : Profile := ⟨HS1, ML3, [], [], ![0, 0, 0, 0], 0, 0, 257, 6038⟩
private def p_12_0_0_0_0_seedTab (i : ℕ) : Mass := ML4.getD i (fun _ => 0)
private theorem p_12_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_12_0_0_0_0.cutWeight 0) i k = p_12_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_12_0_0_0_0.cutWeight 0) p_12_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_12_0_0_0_0_seedLimit_eq : p_12_0_0_0_0.seedLimit = 999668015 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_12_0_0_0_0.cutWeight 0) p_12_0_0_0_0.history p_12_0_0_0_0_seedTab p_12_0_0_0_0_seedRun]; decide +kernel
private def p_12_0_0_0_0_pointTab (i : ℕ) : Mass := ML5.getD i (fun _ => 0)
private theorem p_12_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_12_0_0_0_0.cutWeight 2) i k = p_12_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_12_0_0_0_0.cutWeight 2) p_12_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_12_0_0_0_0_pointLimit_eq : p_12_0_0_0_0.pointLimit = 308337308916 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_12_0_0_0_0.cutWeight 2) (fun _ => p_12_0_0_0_0.initialMass) p_12_0_0_0_0_pointTab p_12_0_0_0_0_pointRun]; decide +kernel
theorem p_12_0_0_0_0_valid : p_12_0_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_12_0_0_0_0 W1 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_12_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_12_0_0_0_0

section Prof_p_12_12_12_0_0
def p_12_12_12_0_0 : Profile := ⟨HS2, ML6, [], [], ![0, 0, 0, 0], 0, 0, 257, 6038⟩
private def p_12_12_12_0_0_seedTab (i : ℕ) : Mass := ML7.getD i (fun _ => 0)
private theorem p_12_12_12_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_12_12_12_0_0.cutWeight 0) i k = p_12_12_12_0_0_seedTab i k := running_eq_table_fast 25 (p_12_12_12_0_0.cutWeight 0) p_12_12_12_0_0_seedTab (by decide) (by decide +kernel)
theorem p_12_12_12_0_0_seedLimit_eq : p_12_12_12_0_0.seedLimit = 951654553 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_12_12_12_0_0.cutWeight 0) p_12_12_12_0_0.history p_12_12_12_0_0_seedTab p_12_12_12_0_0_seedRun]; decide +kernel
private def p_12_12_12_0_0_pointTab (i : ℕ) : Mass := ML8.getD i (fun _ => 0)
private theorem p_12_12_12_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_12_12_12_0_0.cutWeight 2) i k = p_12_12_12_0_0_pointTab i k := running_eq_table_fast 25 (p_12_12_12_0_0.cutWeight 2) p_12_12_12_0_0_pointTab (by decide) (by decide +kernel)
theorem p_12_12_12_0_0_pointLimit_eq : p_12_12_12_0_0.pointLimit = 308337308916 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_12_12_12_0_0.cutWeight 2) (fun _ => p_12_12_12_0_0.initialMass) p_12_12_12_0_0_pointTab p_12_12_12_0_0_pointRun]; decide +kernel
theorem p_12_12_12_0_0_valid : p_12_12_12_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_12_12_12_0_0 W2 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_12_12_12_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_12_12_12_0_0

section Prof_p_13_12_12_0_0
def p_13_12_12_0_0 : Profile := ⟨HS3, ML9, [], [], ![0, 0, 0, 0], 0, 0, 257, 6038⟩
private def p_13_12_12_0_0_seedTab (i : ℕ) : Mass := ML7.getD i (fun _ => 0)
private theorem p_13_12_12_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_13_12_12_0_0.cutWeight 0) i k = p_13_12_12_0_0_seedTab i k := running_eq_table_fast 25 (p_13_12_12_0_0.cutWeight 0) p_13_12_12_0_0_seedTab (by decide) (by decide +kernel)
theorem p_13_12_12_0_0_seedLimit_eq : p_13_12_12_0_0.seedLimit = 946376053 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_13_12_12_0_0.cutWeight 0) p_13_12_12_0_0.history p_13_12_12_0_0_seedTab p_13_12_12_0_0_seedRun]; decide +kernel
private def p_13_12_12_0_0_pointTab (i : ℕ) : Mass := ML8.getD i (fun _ => 0)
private theorem p_13_12_12_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_13_12_12_0_0.cutWeight 2) i k = p_13_12_12_0_0_pointTab i k := running_eq_table_fast 25 (p_13_12_12_0_0.cutWeight 2) p_13_12_12_0_0_pointTab (by decide) (by decide +kernel)
theorem p_13_12_12_0_0_pointLimit_eq : p_13_12_12_0_0.pointLimit = 298851166284 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_13_12_12_0_0.cutWeight 2) (fun _ => p_13_12_12_0_0.initialMass) p_13_12_12_0_0_pointTab p_13_12_12_0_0_pointRun]; decide +kernel
theorem p_13_12_12_0_0_valid : p_13_12_12_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_13_12_12_0_0 W2 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_13_12_12_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_13_12_12_0_0

section Prof_p_13_13_13_0_0
def p_13_13_13_0_0 : Profile := ⟨HS4, ML10, [], [], ![0, 0, 0, 0], 0, 0, 257, 6038⟩
private def p_13_13_13_0_0_seedTab (i : ℕ) : Mass := ML7.getD i (fun _ => 0)
private theorem p_13_13_13_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_13_13_13_0_0.cutWeight 0) i k = p_13_13_13_0_0_seedTab i k := running_eq_table_fast 25 (p_13_13_13_0_0.cutWeight 0) p_13_13_13_0_0_seedTab (by decide) (by decide +kernel)
theorem p_13_13_13_0_0_seedLimit_eq : p_13_13_13_0_0.seedLimit = 938675053 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_13_13_13_0_0.cutWeight 0) p_13_13_13_0_0.history p_13_13_13_0_0_seedTab p_13_13_13_0_0_seedRun]; decide +kernel
private def p_13_13_13_0_0_pointTab (i : ℕ) : Mass := ML8.getD i (fun _ => 0)
private theorem p_13_13_13_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_13_13_13_0_0.cutWeight 2) i k = p_13_13_13_0_0_pointTab i k := running_eq_table_fast 25 (p_13_13_13_0_0.cutWeight 2) p_13_13_13_0_0_pointTab (by decide) (by decide +kernel)
theorem p_13_13_13_0_0_pointLimit_eq : p_13_13_13_0_0.pointLimit = 285011479932 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_13_13_13_0_0.cutWeight 2) (fun _ => p_13_13_13_0_0.initialMass) p_13_13_13_0_0_pointTab p_13_13_13_0_0_pointRun]; decide +kernel
theorem p_13_13_13_0_0_valid : p_13_13_13_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_13_13_13_0_0 W3 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_13_13_13_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_13_13_13_0_0

section Prof_p_15_15_0_0_0
def p_15_15_0_0_0 : Profile := ⟨HS5, ML11, [], [], ![0, 0, 0, 0], 0, 0, 257, 6038⟩
private def p_15_15_0_0_0_seedTab (i : ℕ) : Mass := ML12.getD i (fun _ => 0)
private theorem p_15_15_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_15_0_0_0.cutWeight 0) i k = p_15_15_0_0_0_seedTab i k := running_eq_table_fast 25 (p_15_15_0_0_0.cutWeight 0) p_15_15_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_15_0_0_0_seedLimit_eq : p_15_15_0_0_0.seedLimit = 869553783 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_15_0_0_0.cutWeight 0) p_15_15_0_0_0.history p_15_15_0_0_0_seedTab p_15_15_0_0_0_seedRun]; decide +kernel
private def p_15_15_0_0_0_pointTab (i : ℕ) : Mass := ML13.getD i (fun _ => 0)
private theorem p_15_15_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_15_0_0_0.cutWeight 2) i k = p_15_15_0_0_0_pointTab i k := running_eq_table_fast 25 (p_15_15_0_0_0.cutWeight 2) p_15_15_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_15_0_0_0_pointLimit_eq : p_15_15_0_0_0.pointLimit = 289044236220 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_15_0_0_0.cutWeight 2) (fun _ => p_15_15_0_0_0.initialMass) p_15_15_0_0_0_pointTab p_15_15_0_0_0_pointRun]; decide +kernel
theorem p_15_15_0_0_0_valid : p_15_15_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_15_15_0_0_0 W4 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_15_15_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_15_15_0_0_0

section Prof_p_15_15_15_0_0
def p_15_15_15_0_0 : Profile := ⟨HS6, ML14, [], [], ![0, 0, 0, 0], 0, 0, 257, 6038⟩
private def p_15_15_15_0_0_seedTab (i : ℕ) : Mass := ML15.getD i (fun _ => 0)
private theorem p_15_15_15_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_15_15_0_0.cutWeight 0) i k = p_15_15_15_0_0_seedTab i k := running_eq_table_fast 25 (p_15_15_15_0_0.cutWeight 0) p_15_15_15_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_15_15_0_0_seedLimit_eq : p_15_15_15_0_0.seedLimit = 816092350 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_15_15_0_0.cutWeight 0) p_15_15_15_0_0.history p_15_15_15_0_0_seedTab p_15_15_15_0_0_seedRun]; decide +kernel
private def p_15_15_15_0_0_pointTab (i : ℕ) : Mass := ML16.getD i (fun _ => 0)
private theorem p_15_15_15_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_15_15_0_0.cutWeight 2) i k = p_15_15_15_0_0_pointTab i k := running_eq_table_fast 25 (p_15_15_15_0_0.cutWeight 2) p_15_15_15_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_15_15_0_0_pointLimit_eq : p_15_15_15_0_0.pointLimit = 285011479932 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_15_15_0_0.cutWeight 2) (fun _ => p_15_15_15_0_0.initialMass) p_15_15_15_0_0_pointTab p_15_15_15_0_0_pointRun]; decide +kernel
theorem p_15_15_15_0_0_valid : p_15_15_15_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_15_15_15_0_0 W5 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_15_15_15_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_15_15_15_0_0

section Prof_p_16_0_0_0_0
def p_16_0_0_0_0 : Profile := ⟨HS7, ML17, [], [], ![0, 0, 0, 0], 0, 0, 257, 5462⟩
private def p_16_0_0_0_0_seedTab (i : ℕ) : Mass := ML18.getD i (fun _ => 0)
private theorem p_16_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_16_0_0_0_0.cutWeight 0) i k = p_16_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_16_0_0_0_0.cutWeight 0) p_16_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_16_0_0_0_0_seedLimit_eq : p_16_0_0_0_0.seedLimit = (52692666439797 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_16_0_0_0_0.cutWeight 0) p_16_0_0_0_0.history p_16_0_0_0_0_seedTab p_16_0_0_0_0_seedRun]; decide +kernel
private def p_16_0_0_0_0_pointTab (i : ℕ) : Mass := ML19.getD i (fun _ => 0)
private theorem p_16_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_16_0_0_0_0.cutWeight 2) i k = p_16_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_16_0_0_0_0.cutWeight 2) p_16_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_16_0_0_0_0_pointLimit_eq : p_16_0_0_0_0.pointLimit = 297344757696 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_16_0_0_0_0.cutWeight 2) (fun _ => p_16_0_0_0_0.initialMass) p_16_0_0_0_0_pointTab p_16_0_0_0_0_pointRun]; decide +kernel
theorem p_16_0_0_0_0_valid : p_16_0_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_16_0_0_0_0 W6 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_16_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_16_0_0_0_0

section Prof_p_16_16_0_0_0
def p_16_16_0_0_0 : Profile := ⟨HS8, ML20, [], [], ![0, 0, 0, 0], 0, 0, 257, 4909⟩
private def p_16_16_0_0_0_seedTab (i : ℕ) : Mass := ML21.getD i (fun _ => 0)
private theorem p_16_16_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_16_16_0_0_0.cutWeight 0) i k = p_16_16_0_0_0_seedTab i k := running_eq_table_fast 25 (p_16_16_0_0_0.cutWeight 0) p_16_16_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_16_16_0_0_0_seedLimit_eq : p_16_16_0_0_0.seedLimit = (52484212188949 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_16_16_0_0_0.cutWeight 0) p_16_16_0_0_0.history p_16_16_0_0_0_seedTab p_16_16_0_0_0_seedRun]; decide +kernel
private def p_16_16_0_0_0_pointTab (i : ℕ) : Mass := ML22.getD i (fun _ => 0)
private theorem p_16_16_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_16_16_0_0_0.cutWeight 2) i k = p_16_16_0_0_0_pointTab i k := running_eq_table_fast 25 (p_16_16_0_0_0.cutWeight 2) p_16_16_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_16_16_0_0_0_pointLimit_eq : p_16_16_0_0_0.pointLimit = 297344757696 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_16_16_0_0_0.cutWeight 2) (fun _ => p_16_16_0_0_0.initialMass) p_16_16_0_0_0_pointTab p_16_16_0_0_0_pointRun]; decide +kernel
theorem p_16_16_0_0_0_valid : p_16_16_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_16_16_0_0_0 W7 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_16_16_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_16_16_0_0_0

section Prof_p_16_16_16_0_0
def p_16_16_16_0_0 : Profile := ⟨HS9, ML23, [], [], ![0, 0, 0, 0], 0, 0, 257, 4539⟩
private def p_16_16_16_0_0_seedTab (i : ℕ) : Mass := ML24.getD i (fun _ => 0)
private theorem p_16_16_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_16_16_16_0_0.cutWeight 0) i k = p_16_16_16_0_0_seedTab i k := running_eq_table_fast 25 (p_16_16_16_0_0.cutWeight 0) p_16_16_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_16_16_16_0_0_seedLimit_eq : p_16_16_16_0_0.seedLimit = (52358785820609 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_16_16_16_0_0.cutWeight 0) p_16_16_16_0_0.history p_16_16_16_0_0_seedTab p_16_16_16_0_0_seedRun]; decide +kernel
private def p_16_16_16_0_0_pointTab (i : ℕ) : Mass := ML25.getD i (fun _ => 0)
private theorem p_16_16_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_16_16_16_0_0.cutWeight 2) i k = p_16_16_16_0_0_pointTab i k := running_eq_table_fast 25 (p_16_16_16_0_0.cutWeight 2) p_16_16_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_16_16_16_0_0_pointLimit_eq : p_16_16_16_0_0.pointLimit = 297344757696 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_16_16_16_0_0.cutWeight 2) (fun _ => p_16_16_16_0_0.initialMass) p_16_16_16_0_0_pointTab p_16_16_16_0_0_pointRun]; decide +kernel
theorem p_16_16_16_0_0_valid : p_16_16_16_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_16_16_16_0_0 W8 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_16_16_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_16_16_16_0_0

section Prof_p_17_0_0_0_0
def p_17_0_0_0_0 : Profile := ⟨HS10, ML26, [], [], ![0, 0, 0, 0], 0, 0, 257, 5462⟩
private def p_17_0_0_0_0_seedTab (i : ℕ) : Mass := ML18.getD i (fun _ => 0)
private theorem p_17_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_0_0_0_0.cutWeight 0) i k = p_17_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_17_0_0_0_0.cutWeight 0) p_17_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_17_0_0_0_0_seedLimit_eq : p_17_0_0_0_0.seedLimit = (52420670613297 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_17_0_0_0_0.cutWeight 0) p_17_0_0_0_0.history p_17_0_0_0_0_seedTab p_17_0_0_0_0_seedRun]; decide +kernel
private def p_17_0_0_0_0_pointTab (i : ℕ) : Mass := ML19.getD i (fun _ => 0)
private theorem p_17_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_0_0_0_0.cutWeight 2) i k = p_17_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_17_0_0_0_0.cutWeight 2) p_17_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_17_0_0_0_0_pointLimit_eq : p_17_0_0_0_0.pointLimit = 288151255104 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_17_0_0_0_0.cutWeight 2) (fun _ => p_17_0_0_0_0.initialMass) p_17_0_0_0_0_pointTab p_17_0_0_0_0_pointRun]; decide +kernel
theorem p_17_0_0_0_0_valid : p_17_0_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_17_0_0_0_0 W6 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_17_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_17_0_0_0_0

section Prof_p_17_16_0_0_0
def p_17_16_0_0_0 : Profile := ⟨HS11, ML27, [], [], ![0, 0, 0, 0], 0, 0, 257, 4909⟩
private def p_17_16_0_0_0_seedTab (i : ℕ) : Mass := ML21.getD i (fun _ => 0)
private theorem p_17_16_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_16_0_0_0.cutWeight 0) i k = p_17_16_0_0_0_seedTab i k := running_eq_table_fast 25 (p_17_16_0_0_0.cutWeight 0) p_17_16_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_17_16_0_0_0_seedLimit_eq : p_17_16_0_0_0.seedLimit = (52212216362449 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_17_16_0_0_0.cutWeight 0) p_17_16_0_0_0.history p_17_16_0_0_0_seedTab p_17_16_0_0_0_seedRun]; decide +kernel
private def p_17_16_0_0_0_pointTab (i : ℕ) : Mass := ML22.getD i (fun _ => 0)
private theorem p_17_16_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_16_0_0_0.cutWeight 2) i k = p_17_16_0_0_0_pointTab i k := running_eq_table_fast 25 (p_17_16_0_0_0.cutWeight 2) p_17_16_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_17_16_0_0_0_pointLimit_eq : p_17_16_0_0_0.pointLimit = 288151255104 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_17_16_0_0_0.cutWeight 2) (fun _ => p_17_16_0_0_0.initialMass) p_17_16_0_0_0_pointTab p_17_16_0_0_0_pointRun]; decide +kernel
theorem p_17_16_0_0_0_valid : p_17_16_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_17_16_0_0_0 W7 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_17_16_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_17_16_0_0_0

section Prof_p_17_16_16_0_0
def p_17_16_16_0_0 : Profile := ⟨HS12, ML28, [], [], ![0, 0, 0, 0], 0, 0, 257, 4539⟩
private def p_17_16_16_0_0_seedTab (i : ℕ) : Mass := ML24.getD i (fun _ => 0)
private theorem p_17_16_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_16_16_0_0.cutWeight 0) i k = p_17_16_16_0_0_seedTab i k := running_eq_table_fast 25 (p_17_16_16_0_0.cutWeight 0) p_17_16_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_17_16_16_0_0_seedLimit_eq : p_17_16_16_0_0.seedLimit = (52086789994109 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_17_16_16_0_0.cutWeight 0) p_17_16_16_0_0.history p_17_16_16_0_0_seedTab p_17_16_16_0_0_seedRun]; decide +kernel
private def p_17_16_16_0_0_pointTab (i : ℕ) : Mass := ML25.getD i (fun _ => 0)
private theorem p_17_16_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_16_16_0_0.cutWeight 2) i k = p_17_16_16_0_0_pointTab i k := running_eq_table_fast 25 (p_17_16_16_0_0.cutWeight 2) p_17_16_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_17_16_16_0_0_pointLimit_eq : p_17_16_16_0_0.pointLimit = 288151255104 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_17_16_16_0_0.cutWeight 2) (fun _ => p_17_16_16_0_0.initialMass) p_17_16_16_0_0_pointTab p_17_16_16_0_0_pointRun]; decide +kernel
theorem p_17_16_16_0_0_valid : p_17_16_16_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_17_16_16_0_0 W8 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_17_16_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_17_16_16_0_0

section Prof_p_17_17_0_0_0
def p_17_17_0_0_0 : Profile := ⟨HS13, ML29, [], [], ![0, 0, 0, 0], 0, 0, 257, 4909⟩
private def p_17_17_0_0_0_seedTab (i : ℕ) : Mass := ML21.getD i (fun _ => 0)
private theorem p_17_17_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_17_0_0_0.cutWeight 0) i k = p_17_17_0_0_0_seedTab i k := running_eq_table_fast 25 (p_17_17_0_0_0.cutWeight 0) p_17_17_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_17_17_0_0_0_seedLimit_eq : p_17_17_0_0_0.seedLimit = (51931022609449 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_17_17_0_0_0.cutWeight 0) p_17_17_0_0_0.history p_17_17_0_0_0_seedTab p_17_17_0_0_0_seedRun]; decide +kernel
private def p_17_17_0_0_0_pointTab (i : ℕ) : Mass := ML22.getD i (fun _ => 0)
private theorem p_17_17_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_17_0_0_0.cutWeight 2) i k = p_17_17_0_0_0_pointTab i k := running_eq_table_fast 25 (p_17_17_0_0_0.cutWeight 2) p_17_17_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_17_17_0_0_0_pointLimit_eq : p_17_17_0_0_0.pointLimit = 278646861120 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_17_17_0_0_0.cutWeight 2) (fun _ => p_17_17_0_0_0.initialMass) p_17_17_0_0_0_pointTab p_17_17_0_0_0_pointRun]; decide +kernel
theorem p_17_17_0_0_0_valid : p_17_17_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_17_17_0_0_0 W9 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_17_17_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_17_17_0_0_0

section Prof_p_17_17_16_0_0
def p_17_17_16_0_0 : Profile := ⟨HS14, ML30, [], [], ![0, 0, 0, 0], 0, 0, 257, 4539⟩
private def p_17_17_16_0_0_seedTab (i : ℕ) : Mass := ML24.getD i (fun _ => 0)
private theorem p_17_17_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_17_16_0_0.cutWeight 0) i k = p_17_17_16_0_0_seedTab i k := running_eq_table_fast 25 (p_17_17_16_0_0.cutWeight 0) p_17_17_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_17_17_16_0_0_seedLimit_eq : p_17_17_16_0_0.seedLimit = (51805596241109 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_17_17_16_0_0.cutWeight 0) p_17_17_16_0_0.history p_17_17_16_0_0_seedTab p_17_17_16_0_0_seedRun]; decide +kernel
private def p_17_17_16_0_0_pointTab (i : ℕ) : Mass := ML25.getD i (fun _ => 0)
private theorem p_17_17_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_17_16_0_0.cutWeight 2) i k = p_17_17_16_0_0_pointTab i k := running_eq_table_fast 25 (p_17_17_16_0_0.cutWeight 2) p_17_17_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_17_17_16_0_0_pointLimit_eq : p_17_17_16_0_0.pointLimit = 278646861120 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_17_17_16_0_0.cutWeight 2) (fun _ => p_17_17_16_0_0.initialMass) p_17_17_16_0_0_pointTab p_17_17_16_0_0_pointRun]; decide +kernel
theorem p_17_17_16_0_0_valid : p_17_17_16_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_17_17_16_0_0 W10 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_17_17_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_17_17_16_0_0

section Prof_p_17_17_17_0_0
def p_17_17_17_0_0 : Profile := ⟨HS15, ML31, [], [], ![0, 0, 0, 0], 0, 0, 257, 4539⟩
private def p_17_17_17_0_0_seedTab (i : ℕ) : Mass := ML24.getD i (fun _ => 0)
private theorem p_17_17_17_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_17_17_0_0.cutWeight 0) i k = p_17_17_17_0_0_seedTab i k := running_eq_table_fast 25 (p_17_17_17_0_0.cutWeight 0) p_17_17_17_0_0_seedTab (by decide) (by decide +kernel)
theorem p_17_17_17_0_0_seedLimit_eq : p_17_17_17_0_0.seedLimit = (51689965165109 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_17_17_17_0_0.cutWeight 0) p_17_17_17_0_0.history p_17_17_17_0_0_seedTab p_17_17_17_0_0_seedRun]; decide +kernel
private def p_17_17_17_0_0_pointTab (i : ℕ) : Mass := ML25.getD i (fun _ => 0)
private theorem p_17_17_17_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_17_17_0_0.cutWeight 2) i k = p_17_17_17_0_0_pointTab i k := running_eq_table_fast 25 (p_17_17_17_0_0.cutWeight 2) p_17_17_17_0_0_pointTab (by decide) (by decide +kernel)
theorem p_17_17_17_0_0_pointLimit_eq : p_17_17_17_0_0.pointLimit = 274738512192 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_17_17_17_0_0.cutWeight 2) (fun _ => p_17_17_17_0_0.initialMass) p_17_17_17_0_0_pointTab p_17_17_17_0_0_pointRun]; decide +kernel
theorem p_17_17_17_0_0_valid : p_17_17_17_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_17_17_17_0_0 W10 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_17_17_17_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_17_17_17_0_0

section Prof_p_17_17_1_0_0
def p_17_17_1_0_0 : Profile := ⟨HS16, ML32, [], [], ![0, 0, 0, 0], 0, 0, 257, 4909⟩
private def p_17_17_1_0_0_seedTab (i : ℕ) : Mass := ML21.getD i (fun _ => 0)
private theorem p_17_17_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_17_1_0_0.cutWeight 0) i k = p_17_17_1_0_0_seedTab i k := running_eq_table_fast 25 (p_17_17_1_0_0.cutWeight 0) p_17_17_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_17_17_1_0_0_seedLimit_eq : p_17_17_1_0_0.seedLimit = (51815391533449 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_17_17_1_0_0.cutWeight 0) p_17_17_1_0_0.history p_17_17_1_0_0_seedTab p_17_17_1_0_0_seedRun]; decide +kernel
private def p_17_17_1_0_0_pointTab (i : ℕ) : Mass := ML22.getD i (fun _ => 0)
private theorem p_17_17_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_17_1_0_0.cutWeight 2) i k = p_17_17_1_0_0_pointTab i k := running_eq_table_fast 25 (p_17_17_1_0_0.cutWeight 2) p_17_17_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_17_17_1_0_0_pointLimit_eq : p_17_17_1_0_0.pointLimit = 274738512192 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_17_17_1_0_0.cutWeight 2) (fun _ => p_17_17_1_0_0.initialMass) p_17_17_1_0_0_pointTab p_17_17_1_0_0_pointRun]; decide +kernel
theorem p_17_17_1_0_0_valid : p_17_17_1_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_17_17_1_0_0 W9 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_17_17_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_17_17_1_0_0

section Prof_p_17_1_0_0_0
def p_17_1_0_0_0 : Profile := ⟨HS17, ML33, [], [], ![0, 0, 0, 0], 0, 0, 257, 5462⟩
private def p_17_1_0_0_0_seedTab (i : ℕ) : Mass := ML18.getD i (fun _ => 0)
private theorem p_17_1_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_1_0_0_0.cutWeight 0) i k = p_17_1_0_0_0_seedTab i k := running_eq_table_fast 25 (p_17_1_0_0_0.cutWeight 0) p_17_1_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_17_1_0_0_0_seedLimit_eq : p_17_1_0_0_0.seedLimit = (52139476860297 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_17_1_0_0_0.cutWeight 0) p_17_1_0_0_0.history p_17_1_0_0_0_seedTab p_17_1_0_0_0_seedRun]; decide +kernel
private def p_17_1_0_0_0_pointTab (i : ℕ) : Mass := ML19.getD i (fun _ => 0)
private theorem p_17_1_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_1_0_0_0.cutWeight 2) i k = p_17_1_0_0_0_pointTab i k := running_eq_table_fast 25 (p_17_1_0_0_0.cutWeight 2) p_17_1_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_17_1_0_0_0_pointLimit_eq : p_17_1_0_0_0.pointLimit = 278646861120 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_17_1_0_0_0.cutWeight 2) (fun _ => p_17_1_0_0_0.initialMass) p_17_1_0_0_0_pointTab p_17_1_0_0_0_pointRun]; decide +kernel
theorem p_17_1_0_0_0_valid : p_17_1_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_17_1_0_0_0 W11 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_17_1_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_17_1_0_0_0

section Prof_p_17_1_1_0_0
def p_17_1_1_0_0 : Profile := ⟨HS18, ML34, [], [], ![0, 0, 0, 0], 0, 0, 257, 5462⟩
private def p_17_1_1_0_0_seedTab (i : ℕ) : Mass := ML18.getD i (fun _ => 0)
private theorem p_17_1_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_1_1_0_0.cutWeight 0) i k = p_17_1_1_0_0_seedTab i k := running_eq_table_fast 25 (p_17_1_1_0_0.cutWeight 0) p_17_1_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_17_1_1_0_0_seedLimit_eq : p_17_1_1_0_0.seedLimit = (52023845784297 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_17_1_1_0_0.cutWeight 0) p_17_1_1_0_0.history p_17_1_1_0_0_seedTab p_17_1_1_0_0_seedRun]; decide +kernel
private def p_17_1_1_0_0_pointTab (i : ℕ) : Mass := ML19.getD i (fun _ => 0)
private theorem p_17_1_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_1_1_0_0.cutWeight 2) i k = p_17_1_1_0_0_pointTab i k := running_eq_table_fast 25 (p_17_1_1_0_0.cutWeight 2) p_17_1_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_17_1_1_0_0_pointLimit_eq : p_17_1_1_0_0.pointLimit = 274738512192 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_17_1_1_0_0.cutWeight 2) (fun _ => p_17_1_1_0_0.initialMass) p_17_1_1_0_0_pointTab p_17_1_1_0_0_pointRun]; decide +kernel
theorem p_17_1_1_0_0_valid : p_17_1_1_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_17_1_1_0_0 W11 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_17_1_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_17_1_1_0_0

section Prof_p_18_16_0_0_0
def p_18_16_0_0_0 : Profile := ⟨HS19, ML35, [], [], ![0, 0, 0, 0], 0, 0, 257, 4909⟩
private def p_18_16_0_0_0_seedTab (i : ℕ) : Mass := ML36.getD i (fun _ => 0)
private theorem p_18_16_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_18_16_0_0_0.cutWeight 0) i k = p_18_16_0_0_0_seedTab i k := running_eq_table_fast 25 (p_18_16_0_0_0.cutWeight 0) p_18_16_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_18_16_0_0_0_seedLimit_eq : p_18_16_0_0_0.seedLimit = (50037027477646 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_18_16_0_0_0.cutWeight 0) p_18_16_0_0_0.history p_18_16_0_0_0_seedTab p_18_16_0_0_0_seedRun]; decide +kernel
private def p_18_16_0_0_0_pointTab (i : ℕ) : Mass := ML37.getD i (fun _ => 0)
private theorem p_18_16_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_18_16_0_0_0.cutWeight 2) i k = p_18_16_0_0_0_pointTab i k := running_eq_table_fast 25 (p_18_16_0_0_0.cutWeight 2) p_18_16_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_18_16_0_0_0_pointLimit_eq : p_18_16_0_0_0.pointLimit = 297344757696 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_18_16_0_0_0.cutWeight 2) (fun _ => p_18_16_0_0_0.initialMass) p_18_16_0_0_0_pointTab p_18_16_0_0_0_pointRun]; decide +kernel
theorem p_18_16_0_0_0_valid : p_18_16_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_18_16_0_0_0 W12 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_18_16_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_18_16_0_0_0

section Prof_p_18_16_16_0_0
def p_18_16_16_0_0 : Profile := ⟨HS20, ML38, [], [], ![0, 0, 0, 0], 0, 0, 257, 4539⟩
private def p_18_16_16_0_0_seedTab (i : ℕ) : Mass := ML39.getD i (fun _ => 0)
private theorem p_18_16_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_18_16_16_0_0.cutWeight 0) i k = p_18_16_16_0_0_seedTab i k := running_eq_table_fast 25 (p_18_16_16_0_0.cutWeight 0) p_18_16_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_18_16_16_0_0_seedLimit_eq : p_18_16_16_0_0.seedLimit = (49911601109306 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_18_16_16_0_0.cutWeight 0) p_18_16_16_0_0.history p_18_16_16_0_0_seedTab p_18_16_16_0_0_seedRun]; decide +kernel
private def p_18_16_16_0_0_pointTab (i : ℕ) : Mass := ML40.getD i (fun _ => 0)
private theorem p_18_16_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_18_16_16_0_0.cutWeight 2) i k = p_18_16_16_0_0_pointTab i k := running_eq_table_fast 25 (p_18_16_16_0_0.cutWeight 2) p_18_16_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_18_16_16_0_0_pointLimit_eq : p_18_16_16_0_0.pointLimit = 297344757696 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_18_16_16_0_0.cutWeight 2) (fun _ => p_18_16_16_0_0.initialMass) p_18_16_16_0_0_pointTab p_18_16_16_0_0_pointRun]; decide +kernel
theorem p_18_16_16_0_0_valid : p_18_16_16_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_18_16_16_0_0 W13 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_18_16_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_18_16_16_0_0

section Prof_p_18_18_0_0_0
def p_18_18_0_0_0 : Profile := ⟨HS21, ML41, [], [], ![0, 0, 0, 0], 0, 0, 257, 4909⟩
private def p_18_18_0_0_0_seedTab (i : ℕ) : Mass := ML42.getD i (fun _ => 0)
private theorem p_18_18_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_18_18_0_0_0.cutWeight 0) i k = p_18_18_0_0_0_seedTab i k := running_eq_table_fast 25 (p_18_18_0_0_0.cutWeight 0) p_18_18_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_18_18_0_0_0_seedLimit_eq : p_18_18_0_0_0.seedLimit = (47723149474510 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_18_18_0_0_0.cutWeight 0) p_18_18_0_0_0.history p_18_18_0_0_0_seedTab p_18_18_0_0_0_seedRun]; decide +kernel
private def p_18_18_0_0_0_pointTab (i : ℕ) : Mass := ML43.getD i (fun _ => 0)
private theorem p_18_18_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_18_18_0_0_0.cutWeight 2) i k = p_18_18_0_0_0_pointTab i k := running_eq_table_fast 25 (p_18_18_0_0_0.cutWeight 2) p_18_18_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_18_18_0_0_0_pointLimit_eq : p_18_18_0_0_0.pointLimit = 297344757696 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_18_18_0_0_0.cutWeight 2) (fun _ => p_18_18_0_0_0.initialMass) p_18_18_0_0_0_pointTab p_18_18_0_0_0_pointRun]; decide +kernel
theorem p_18_18_0_0_0_valid : p_18_18_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_18_18_0_0_0 W12 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_18_18_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_18_18_0_0_0

section Prof_p_18_18_18_0_0
def p_18_18_18_0_0 : Profile := ⟨HS22, ML44, [], [], ![0, 0, 0, 0], 0, 0, 257, 4539⟩
private def p_18_18_18_0_0_seedTab (i : ℕ) : Mass := ML45.getD i (fun _ => 0)
private theorem p_18_18_18_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_18_18_18_0_0.cutWeight 0) i k = p_18_18_18_0_0_seedTab i k := running_eq_table_fast 25 (p_18_18_18_0_0.cutWeight 0) p_18_18_18_0_0_seedTab (by decide) (by decide +kernel)
theorem p_18_18_18_0_0_seedLimit_eq : p_18_18_18_0_0.seedLimit = (46178850036758 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_18_18_18_0_0.cutWeight 0) p_18_18_18_0_0.history p_18_18_18_0_0_seedTab p_18_18_18_0_0_seedRun]; decide +kernel
private def p_18_18_18_0_0_pointTab (i : ℕ) : Mass := ML46.getD i (fun _ => 0)
private theorem p_18_18_18_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_18_18_18_0_0.cutWeight 2) i k = p_18_18_18_0_0_pointTab i k := running_eq_table_fast 25 (p_18_18_18_0_0.cutWeight 2) p_18_18_18_0_0_pointTab (by decide) (by decide +kernel)
theorem p_18_18_18_0_0_pointLimit_eq : p_18_18_18_0_0.pointLimit = 297344757696 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_18_18_18_0_0.cutWeight 2) (fun _ => p_18_18_18_0_0.initialMass) p_18_18_18_0_0_pointTab p_18_18_18_0_0_pointRun]; decide +kernel
theorem p_18_18_18_0_0_valid : p_18_18_18_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_18_18_18_0_0 W13 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_18_18_18_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_18_18_18_0_0

section Prof_p_18_18_2_0_0
def p_18_18_2_0_0 : Profile := ⟨HS23, ML47, [], [], ![0, 0, 0, 0], 0, 0, 257, 4909⟩
private def p_18_18_2_0_0_seedTab (i : ℕ) : Mass := ML48.getD i (fun _ => 0)
private theorem p_18_18_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_18_18_2_0_0.cutWeight 0) i k = p_18_18_2_0_0_seedTab i k := running_eq_table_fast 25 (p_18_18_2_0_0.cutWeight 0) p_18_18_2_0_0_seedTab (by decide) (by decide +kernel)
theorem p_18_18_2_0_0_seedLimit_eq : p_18_18_2_0_0.seedLimit = (46304276405098 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_18_18_2_0_0.cutWeight 0) p_18_18_2_0_0.history p_18_18_2_0_0_seedTab p_18_18_2_0_0_seedRun]; decide +kernel
private def p_18_18_2_0_0_pointTab (i : ℕ) : Mass := ML49.getD i (fun _ => 0)
private theorem p_18_18_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_18_18_2_0_0.cutWeight 2) i k = p_18_18_2_0_0_pointTab i k := running_eq_table_fast 25 (p_18_18_2_0_0.cutWeight 2) p_18_18_2_0_0_pointTab (by decide) (by decide +kernel)
theorem p_18_18_2_0_0_pointLimit_eq : p_18_18_2_0_0.pointLimit = 297344757696 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_18_18_2_0_0.cutWeight 2) (fun _ => p_18_18_2_0_0.initialMass) p_18_18_2_0_0_pointTab p_18_18_2_0_0_pointRun]; decide +kernel
theorem p_18_18_2_0_0_valid : p_18_18_2_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_18_18_2_0_0 W12 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_18_18_2_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_18_18_2_0_0

section Prof_p_18_2_2_0_0
def p_18_2_2_0_0 : Profile := ⟨HS24, ML50, [], [], ![0, 0, 0, 0], 0, 0, 257, 5462⟩
private def p_18_2_2_0_0_seedTab (i : ℕ) : Mass := ML51.getD i (fun _ => 0)
private theorem p_18_2_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_18_2_2_0_0.cutWeight 0) i k = p_18_2_2_0_0_seedTab i k := running_eq_table_fast 25 (p_18_2_2_0_0.cutWeight 0) p_18_2_2_0_0_seedTab (by decide) (by decide +kernel)
theorem p_18_2_2_0_0_seedLimit_eq : p_18_2_2_0_0.seedLimit = (46512730655946 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_18_2_2_0_0.cutWeight 0) p_18_2_2_0_0.history p_18_2_2_0_0_seedTab p_18_2_2_0_0_seedRun]; decide +kernel
private def p_18_2_2_0_0_pointTab (i : ℕ) : Mass := ML52.getD i (fun _ => 0)
private theorem p_18_2_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_18_2_2_0_0.cutWeight 2) i k = p_18_2_2_0_0_pointTab i k := running_eq_table_fast 25 (p_18_2_2_0_0.cutWeight 2) p_18_2_2_0_0_pointTab (by decide) (by decide +kernel)
theorem p_18_2_2_0_0_pointLimit_eq : p_18_2_2_0_0.pointLimit = 297344757696 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_18_2_2_0_0.cutWeight 2) (fun _ => p_18_2_2_0_0.initialMass) p_18_2_2_0_0_pointTab p_18_2_2_0_0_pointRun]; decide +kernel
theorem p_18_2_2_0_0_valid : p_18_2_2_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_18_2_2_0_0 W14 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_18_2_2_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_18_2_2_0_0

section Prof_p_19_0_0_0_0
def p_19_0_0_0_0 : Profile := ⟨HS25, ML53, [], [], ![0, 0, 0, 0], 0, 0, 257, 5462⟩
private def p_19_0_0_0_0_seedTab (i : ℕ) : Mass := ML54.getD i (fun _ => 0)
private theorem p_19_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_0_0_0_0.cutWeight 0) i k = p_19_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_19_0_0_0_0.cutWeight 0) p_19_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_0_0_0_0_seedLimit_eq : p_19_0_0_0_0.seedLimit = (49973485901994 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_0_0_0_0.cutWeight 0) p_19_0_0_0_0.history p_19_0_0_0_0_seedTab p_19_0_0_0_0_seedRun]; decide +kernel
private def p_19_0_0_0_0_pointTab (i : ℕ) : Mass := ML55.getD i (fun _ => 0)
private theorem p_19_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_0_0_0_0.cutWeight 2) i k = p_19_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_19_0_0_0_0.cutWeight 2) p_19_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_0_0_0_0_pointLimit_eq : p_19_0_0_0_0.pointLimit = 288151255104 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_0_0_0_0.cutWeight 2) (fun _ => p_19_0_0_0_0.initialMass) p_19_0_0_0_0_pointTab p_19_0_0_0_0_pointRun]; decide +kernel
theorem p_19_0_0_0_0_valid : p_19_0_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_0_0_0_0 W14 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_0_0_0_0

section Prof_p_19_16_0_0_0
def p_19_16_0_0_0 : Profile := ⟨HS26, ML56, [], [], ![0, 0, 0, 0], 0, 0, 257, 4909⟩
private def p_19_16_0_0_0_seedTab (i : ℕ) : Mass := ML36.getD i (fun _ => 0)
private theorem p_19_16_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_16_0_0_0.cutWeight 0) i k = p_19_16_0_0_0_seedTab i k := running_eq_table_fast 25 (p_19_16_0_0_0.cutWeight 0) p_19_16_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_16_0_0_0_seedLimit_eq : p_19_16_0_0_0.seedLimit = (49765031651146 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_16_0_0_0.cutWeight 0) p_19_16_0_0_0.history p_19_16_0_0_0_seedTab p_19_16_0_0_0_seedRun]; decide +kernel
private def p_19_16_0_0_0_pointTab (i : ℕ) : Mass := ML37.getD i (fun _ => 0)
private theorem p_19_16_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_16_0_0_0.cutWeight 2) i k = p_19_16_0_0_0_pointTab i k := running_eq_table_fast 25 (p_19_16_0_0_0.cutWeight 2) p_19_16_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_16_0_0_0_pointLimit_eq : p_19_16_0_0_0.pointLimit = 288151255104 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_16_0_0_0.cutWeight 2) (fun _ => p_19_16_0_0_0.initialMass) p_19_16_0_0_0_pointTab p_19_16_0_0_0_pointRun]; decide +kernel
theorem p_19_16_0_0_0_valid : p_19_16_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_16_0_0_0 W12 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_16_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_16_0_0_0

section Prof_p_19_16_16_0_0
def p_19_16_16_0_0 : Profile := ⟨HS27, ML57, [], [], ![0, 0, 0, 0], 0, 0, 257, 4539⟩
private def p_19_16_16_0_0_seedTab (i : ℕ) : Mass := ML39.getD i (fun _ => 0)
private theorem p_19_16_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_16_16_0_0.cutWeight 0) i k = p_19_16_16_0_0_seedTab i k := running_eq_table_fast 25 (p_19_16_16_0_0.cutWeight 0) p_19_16_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_16_16_0_0_seedLimit_eq : p_19_16_16_0_0.seedLimit = (49639605282806 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_16_16_0_0.cutWeight 0) p_19_16_16_0_0.history p_19_16_16_0_0_seedTab p_19_16_16_0_0_seedRun]; decide +kernel
private def p_19_16_16_0_0_pointTab (i : ℕ) : Mass := ML40.getD i (fun _ => 0)
private theorem p_19_16_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_16_16_0_0.cutWeight 2) i k = p_19_16_16_0_0_pointTab i k := running_eq_table_fast 25 (p_19_16_16_0_0.cutWeight 2) p_19_16_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_16_16_0_0_pointLimit_eq : p_19_16_16_0_0.pointLimit = 288151255104 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_16_16_0_0.cutWeight 2) (fun _ => p_19_16_16_0_0.initialMass) p_19_16_16_0_0_pointTab p_19_16_16_0_0_pointRun]; decide +kernel
theorem p_19_16_16_0_0_valid : p_19_16_16_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_16_16_0_0 W13 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_16_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_16_16_0_0

section Prof_p_19_17_0_0_0
def p_19_17_0_0_0 : Profile := ⟨HS28, ML58, [], [], ![0, 0, 0, 0], 0, 0, 257, 4909⟩
private def p_19_17_0_0_0_seedTab (i : ℕ) : Mass := ML36.getD i (fun _ => 0)
private theorem p_19_17_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_17_0_0_0.cutWeight 0) i k = p_19_17_0_0_0_seedTab i k := running_eq_table_fast 25 (p_19_17_0_0_0.cutWeight 0) p_19_17_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_17_0_0_0_seedLimit_eq : p_19_17_0_0_0.seedLimit = (49483837898146 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_17_0_0_0.cutWeight 0) p_19_17_0_0_0.history p_19_17_0_0_0_seedTab p_19_17_0_0_0_seedRun]; decide +kernel
private def p_19_17_0_0_0_pointTab (i : ℕ) : Mass := ML37.getD i (fun _ => 0)
private theorem p_19_17_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_17_0_0_0.cutWeight 2) i k = p_19_17_0_0_0_pointTab i k := running_eq_table_fast 25 (p_19_17_0_0_0.cutWeight 2) p_19_17_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_17_0_0_0_pointLimit_eq : p_19_17_0_0_0.pointLimit = 278646861120 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_17_0_0_0.cutWeight 2) (fun _ => p_19_17_0_0_0.initialMass) p_19_17_0_0_0_pointTab p_19_17_0_0_0_pointRun]; decide +kernel
theorem p_19_17_0_0_0_valid : p_19_17_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_17_0_0_0 W12 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_17_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_17_0_0_0

section Prof_p_19_17_16_0_0
def p_19_17_16_0_0 : Profile := ⟨HS29, ML59, [], [], ![0, 0, 0, 0], 0, 0, 257, 4539⟩
private def p_19_17_16_0_0_seedTab (i : ℕ) : Mass := ML39.getD i (fun _ => 0)
private theorem p_19_17_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_17_16_0_0.cutWeight 0) i k = p_19_17_16_0_0_seedTab i k := running_eq_table_fast 25 (p_19_17_16_0_0.cutWeight 0) p_19_17_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_17_16_0_0_seedLimit_eq : p_19_17_16_0_0.seedLimit = (49358411529806 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_17_16_0_0.cutWeight 0) p_19_17_16_0_0.history p_19_17_16_0_0_seedTab p_19_17_16_0_0_seedRun]; decide +kernel
private def p_19_17_16_0_0_pointTab (i : ℕ) : Mass := ML40.getD i (fun _ => 0)
private theorem p_19_17_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_17_16_0_0.cutWeight 2) i k = p_19_17_16_0_0_pointTab i k := running_eq_table_fast 25 (p_19_17_16_0_0.cutWeight 2) p_19_17_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_17_16_0_0_pointLimit_eq : p_19_17_16_0_0.pointLimit = 278646861120 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_17_16_0_0.cutWeight 2) (fun _ => p_19_17_16_0_0.initialMass) p_19_17_16_0_0_pointTab p_19_17_16_0_0_pointRun]; decide +kernel
theorem p_19_17_16_0_0_valid : p_19_17_16_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_17_16_0_0 W13 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_17_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_17_16_0_0

section Prof_p_19_17_17_0_0
def p_19_17_17_0_0 : Profile := ⟨HS30, ML60, [], [], ![0, 0, 0, 0], 0, 0, 257, 4539⟩
private def p_19_17_17_0_0_seedTab (i : ℕ) : Mass := ML39.getD i (fun _ => 0)
private theorem p_19_17_17_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_17_17_0_0.cutWeight 0) i k = p_19_17_17_0_0_seedTab i k := running_eq_table_fast 25 (p_19_17_17_0_0.cutWeight 0) p_19_17_17_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_17_17_0_0_seedLimit_eq : p_19_17_17_0_0.seedLimit = (49242780453806 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_17_17_0_0.cutWeight 0) p_19_17_17_0_0.history p_19_17_17_0_0_seedTab p_19_17_17_0_0_seedRun]; decide +kernel
private def p_19_17_17_0_0_pointTab (i : ℕ) : Mass := ML40.getD i (fun _ => 0)
private theorem p_19_17_17_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_17_17_0_0.cutWeight 2) i k = p_19_17_17_0_0_pointTab i k := running_eq_table_fast 25 (p_19_17_17_0_0.cutWeight 2) p_19_17_17_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_17_17_0_0_pointLimit_eq : p_19_17_17_0_0.pointLimit = 274738512192 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_17_17_0_0.cutWeight 2) (fun _ => p_19_17_17_0_0.initialMass) p_19_17_17_0_0_pointTab p_19_17_17_0_0_pointRun]; decide +kernel
theorem p_19_17_17_0_0_valid : p_19_17_17_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_17_17_0_0 W13 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_17_17_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_17_17_0_0

section Prof_p_19_17_1_0_0
def p_19_17_1_0_0 : Profile := ⟨HS31, ML61, [], [], ![0, 0, 0, 0], 0, 0, 257, 4909⟩
private def p_19_17_1_0_0_seedTab (i : ℕ) : Mass := ML36.getD i (fun _ => 0)
private theorem p_19_17_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_17_1_0_0.cutWeight 0) i k = p_19_17_1_0_0_seedTab i k := running_eq_table_fast 25 (p_19_17_1_0_0.cutWeight 0) p_19_17_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_17_1_0_0_seedLimit_eq : p_19_17_1_0_0.seedLimit = (49368206822146 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_17_1_0_0.cutWeight 0) p_19_17_1_0_0.history p_19_17_1_0_0_seedTab p_19_17_1_0_0_seedRun]; decide +kernel
private def p_19_17_1_0_0_pointTab (i : ℕ) : Mass := ML37.getD i (fun _ => 0)
private theorem p_19_17_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_17_1_0_0.cutWeight 2) i k = p_19_17_1_0_0_pointTab i k := running_eq_table_fast 25 (p_19_17_1_0_0.cutWeight 2) p_19_17_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_17_1_0_0_pointLimit_eq : p_19_17_1_0_0.pointLimit = 274738512192 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_17_1_0_0.cutWeight 2) (fun _ => p_19_17_1_0_0.initialMass) p_19_17_1_0_0_pointTab p_19_17_1_0_0_pointRun]; decide +kernel
theorem p_19_17_1_0_0_valid : p_19_17_1_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_17_1_0_0 W12 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_17_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_17_1_0_0

section Prof_p_19_18_0_0_0
def p_19_18_0_0_0 : Profile := ⟨HS32, ML62, [], [], ![0, 0, 0, 0], 0, 0, 257, 4909⟩
private def p_19_18_0_0_0_seedTab (i : ℕ) : Mass := ML42.getD i (fun _ => 0)
private theorem p_19_18_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_18_0_0_0.cutWeight 0) i k = p_19_18_0_0_0_seedTab i k := running_eq_table_fast 25 (p_19_18_0_0_0.cutWeight 0) p_19_18_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_18_0_0_0_seedLimit_eq : p_19_18_0_0_0.seedLimit = (47451153648010 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_18_0_0_0.cutWeight 0) p_19_18_0_0_0.history p_19_18_0_0_0_seedTab p_19_18_0_0_0_seedRun]; decide +kernel
private def p_19_18_0_0_0_pointTab (i : ℕ) : Mass := ML43.getD i (fun _ => 0)
private theorem p_19_18_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_18_0_0_0.cutWeight 2) i k = p_19_18_0_0_0_pointTab i k := running_eq_table_fast 25 (p_19_18_0_0_0.cutWeight 2) p_19_18_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_18_0_0_0_pointLimit_eq : p_19_18_0_0_0.pointLimit = 288151255104 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_18_0_0_0.cutWeight 2) (fun _ => p_19_18_0_0_0.initialMass) p_19_18_0_0_0_pointTab p_19_18_0_0_0_pointRun]; decide +kernel
theorem p_19_18_0_0_0_valid : p_19_18_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_18_0_0_0 W12 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_18_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_18_0_0_0

section Prof_p_19_18_16_0_0
def p_19_18_16_0_0 : Profile := ⟨HS33, ML63, [], [], ![0, 0, 0, 0], 0, 0, 257, 4539⟩
private def p_19_18_16_0_0_seedTab (i : ℕ) : Mass := ML64.getD i (fun _ => 0)
private theorem p_19_18_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_18_16_0_0.cutWeight 0) i k = p_19_18_16_0_0_seedTab i k := running_eq_table_fast 25 (p_19_18_16_0_0.cutWeight 0) p_19_18_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_18_16_0_0_seedLimit_eq : p_19_18_16_0_0.seedLimit = (47325727279670 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_18_16_0_0.cutWeight 0) p_19_18_16_0_0.history p_19_18_16_0_0_seedTab p_19_18_16_0_0_seedRun]; decide +kernel
private def p_19_18_16_0_0_pointTab (i : ℕ) : Mass := ML65.getD i (fun _ => 0)
private theorem p_19_18_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_18_16_0_0.cutWeight 2) i k = p_19_18_16_0_0_pointTab i k := running_eq_table_fast 25 (p_19_18_16_0_0.cutWeight 2) p_19_18_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_18_16_0_0_pointLimit_eq : p_19_18_16_0_0.pointLimit = 288151255104 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_18_16_0_0.cutWeight 2) (fun _ => p_19_18_16_0_0.initialMass) p_19_18_16_0_0_pointTab p_19_18_16_0_0_pointRun]; decide +kernel
theorem p_19_18_16_0_0_valid : p_19_18_16_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_18_16_0_0 W13 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_18_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_18_16_0_0

section Prof_p_19_18_18_0_0
def p_19_18_18_0_0 : Profile := ⟨HS34, ML66, [], [], ![0, 0, 0, 0], 0, 0, 257, 4539⟩
private def p_19_18_18_0_0_seedTab (i : ℕ) : Mass := ML45.getD i (fun _ => 0)
private theorem p_19_18_18_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_18_18_0_0.cutWeight 0) i k = p_19_18_18_0_0_seedTab i k := running_eq_table_fast 25 (p_19_18_18_0_0.cutWeight 0) p_19_18_18_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_18_18_0_0_seedLimit_eq : p_19_18_18_0_0.seedLimit = (45906854210258 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_18_18_0_0.cutWeight 0) p_19_18_18_0_0.history p_19_18_18_0_0_seedTab p_19_18_18_0_0_seedRun]; decide +kernel
private def p_19_18_18_0_0_pointTab (i : ℕ) : Mass := ML46.getD i (fun _ => 0)
private theorem p_19_18_18_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_18_18_0_0.cutWeight 2) i k = p_19_18_18_0_0_pointTab i k := running_eq_table_fast 25 (p_19_18_18_0_0.cutWeight 2) p_19_18_18_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_18_18_0_0_pointLimit_eq : p_19_18_18_0_0.pointLimit = 288151255104 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_18_18_0_0.cutWeight 2) (fun _ => p_19_18_18_0_0.initialMass) p_19_18_18_0_0_pointTab p_19_18_18_0_0_pointRun]; decide +kernel
theorem p_19_18_18_0_0_valid : p_19_18_18_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_18_18_0_0 W13 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_18_18_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_18_18_0_0

section Prof_p_19_18_2_0_0
def p_19_18_2_0_0 : Profile := ⟨HS35, ML67, [], [], ![0, 0, 0, 0], 0, 0, 257, 4909⟩
private def p_19_18_2_0_0_seedTab (i : ℕ) : Mass := ML48.getD i (fun _ => 0)
private theorem p_19_18_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_18_2_0_0.cutWeight 0) i k = p_19_18_2_0_0_seedTab i k := running_eq_table_fast 25 (p_19_18_2_0_0.cutWeight 0) p_19_18_2_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_18_2_0_0_seedLimit_eq : p_19_18_2_0_0.seedLimit = (46032280578598 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_18_2_0_0.cutWeight 0) p_19_18_2_0_0.history p_19_18_2_0_0_seedTab p_19_18_2_0_0_seedRun]; decide +kernel
private def p_19_18_2_0_0_pointTab (i : ℕ) : Mass := ML49.getD i (fun _ => 0)
private theorem p_19_18_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_18_2_0_0.cutWeight 2) i k = p_19_18_2_0_0_pointTab i k := running_eq_table_fast 25 (p_19_18_2_0_0.cutWeight 2) p_19_18_2_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_18_2_0_0_pointLimit_eq : p_19_18_2_0_0.pointLimit = 288151255104 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_18_2_0_0.cutWeight 2) (fun _ => p_19_18_2_0_0.initialMass) p_19_18_2_0_0_pointTab p_19_18_2_0_0_pointRun]; decide +kernel
theorem p_19_18_2_0_0_valid : p_19_18_2_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_18_2_0_0 W12 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_18_2_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_18_2_0_0

section Prof_p_19_19_0_0_0
def p_19_19_0_0_0 : Profile := ⟨HS36, ML68, [], [], ![0, 0, 0, 0], 0, 0, 257, 4909⟩
private def p_19_19_0_0_0_seedTab (i : ℕ) : Mass := ML42.getD i (fun _ => 0)
private theorem p_19_19_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_0_0_0.cutWeight 0) i k = p_19_19_0_0_0_seedTab i k := running_eq_table_fast 25 (p_19_19_0_0_0.cutWeight 0) p_19_19_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_19_0_0_0_seedLimit_eq : p_19_19_0_0_0.seedLimit = (47169959895010 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_19_0_0_0.cutWeight 0) p_19_19_0_0_0.history p_19_19_0_0_0_seedTab p_19_19_0_0_0_seedRun]; decide +kernel
private def p_19_19_0_0_0_pointTab (i : ℕ) : Mass := ML43.getD i (fun _ => 0)
private theorem p_19_19_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_0_0_0.cutWeight 2) i k = p_19_19_0_0_0_pointTab i k := running_eq_table_fast 25 (p_19_19_0_0_0.cutWeight 2) p_19_19_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_19_0_0_0_pointLimit_eq : p_19_19_0_0_0.pointLimit = 278646861120 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_19_0_0_0.cutWeight 2) (fun _ => p_19_19_0_0_0.initialMass) p_19_19_0_0_0_pointTab p_19_19_0_0_0_pointRun]; decide +kernel
theorem p_19_19_0_0_0_valid : p_19_19_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_19_0_0_0 W12 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_19_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_19_0_0_0

section Prof_p_19_19_16_0_0
def p_19_19_16_0_0 : Profile := ⟨HS37, ML69, [], [], ![0, 0, 0, 0], 0, 0, 257, 4539⟩
private def p_19_19_16_0_0_seedTab (i : ℕ) : Mass := ML64.getD i (fun _ => 0)
private theorem p_19_19_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_16_0_0.cutWeight 0) i k = p_19_19_16_0_0_seedTab i k := running_eq_table_fast 25 (p_19_19_16_0_0.cutWeight 0) p_19_19_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_19_16_0_0_seedLimit_eq : p_19_19_16_0_0.seedLimit = (47044533526670 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_19_16_0_0.cutWeight 0) p_19_19_16_0_0.history p_19_19_16_0_0_seedTab p_19_19_16_0_0_seedRun]; decide +kernel
private def p_19_19_16_0_0_pointTab (i : ℕ) : Mass := ML65.getD i (fun _ => 0)
private theorem p_19_19_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_16_0_0.cutWeight 2) i k = p_19_19_16_0_0_pointTab i k := running_eq_table_fast 25 (p_19_19_16_0_0.cutWeight 2) p_19_19_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_19_16_0_0_pointLimit_eq : p_19_19_16_0_0.pointLimit = 278646861120 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_19_16_0_0.cutWeight 2) (fun _ => p_19_19_16_0_0.initialMass) p_19_19_16_0_0_pointTab p_19_19_16_0_0_pointRun]; decide +kernel
theorem p_19_19_16_0_0_valid : p_19_19_16_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_19_16_0_0 W13 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_19_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_19_16_0_0

section Prof_p_19_19_17_0_0
def p_19_19_17_0_0 : Profile := ⟨HS38, ML70, [], [], ![0, 0, 0, 0], 0, 0, 257, 4539⟩
private def p_19_19_17_0_0_seedTab (i : ℕ) : Mass := ML64.getD i (fun _ => 0)
private theorem p_19_19_17_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_17_0_0.cutWeight 0) i k = p_19_19_17_0_0_seedTab i k := running_eq_table_fast 25 (p_19_19_17_0_0.cutWeight 0) p_19_19_17_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_19_17_0_0_seedLimit_eq : p_19_19_17_0_0.seedLimit = (46928902450670 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_19_17_0_0.cutWeight 0) p_19_19_17_0_0.history p_19_19_17_0_0_seedTab p_19_19_17_0_0_seedRun]; decide +kernel
private def p_19_19_17_0_0_pointTab (i : ℕ) : Mass := ML65.getD i (fun _ => 0)
private theorem p_19_19_17_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_17_0_0.cutWeight 2) i k = p_19_19_17_0_0_pointTab i k := running_eq_table_fast 25 (p_19_19_17_0_0.cutWeight 2) p_19_19_17_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_19_17_0_0_pointLimit_eq : p_19_19_17_0_0.pointLimit = 274738512192 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_19_17_0_0.cutWeight 2) (fun _ => p_19_19_17_0_0.initialMass) p_19_19_17_0_0_pointTab p_19_19_17_0_0_pointRun]; decide +kernel
theorem p_19_19_17_0_0_valid : p_19_19_17_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_19_17_0_0 W13 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_19_17_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_19_17_0_0

section Prof_p_19_19_18_0_0
def p_19_19_18_0_0 : Profile := ⟨HS39, ML71, [], [], ![0, 0, 0, 0], 0, 0, 257, 4539⟩
private def p_19_19_18_0_0_seedTab (i : ℕ) : Mass := ML45.getD i (fun _ => 0)
private theorem p_19_19_18_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_18_0_0.cutWeight 0) i k = p_19_19_18_0_0_seedTab i k := running_eq_table_fast 25 (p_19_19_18_0_0.cutWeight 0) p_19_19_18_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_19_18_0_0_seedLimit_eq : p_19_19_18_0_0.seedLimit = (45625660457258 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_19_18_0_0.cutWeight 0) p_19_19_18_0_0.history p_19_19_18_0_0_seedTab p_19_19_18_0_0_seedRun]; decide +kernel
private def p_19_19_18_0_0_pointTab (i : ℕ) : Mass := ML46.getD i (fun _ => 0)
private theorem p_19_19_18_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_18_0_0.cutWeight 2) i k = p_19_19_18_0_0_pointTab i k := running_eq_table_fast 25 (p_19_19_18_0_0.cutWeight 2) p_19_19_18_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_19_18_0_0_pointLimit_eq : p_19_19_18_0_0.pointLimit = 278646861120 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_19_18_0_0.cutWeight 2) (fun _ => p_19_19_18_0_0.initialMass) p_19_19_18_0_0_pointTab p_19_19_18_0_0_pointRun]; decide +kernel
theorem p_19_19_18_0_0_valid : p_19_19_18_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_19_18_0_0 W13 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_19_18_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_19_18_0_0

section Prof_p_19_19_19_0_0
def p_19_19_19_0_0 : Profile := ⟨HS40, ML72, [], [], ![0, 0, 0, 0], 0, 0, 257, 4539⟩
private def p_19_19_19_0_0_seedTab (i : ℕ) : Mass := ML45.getD i (fun _ => 0)
private theorem p_19_19_19_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_19_0_0.cutWeight 0) i k = p_19_19_19_0_0_seedTab i k := running_eq_table_fast 25 (p_19_19_19_0_0.cutWeight 0) p_19_19_19_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_19_19_0_0_seedLimit_eq : p_19_19_19_0_0.seedLimit = (45510029381258 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_19_19_0_0.cutWeight 0) p_19_19_19_0_0.history p_19_19_19_0_0_seedTab p_19_19_19_0_0_seedRun]; decide +kernel
private def p_19_19_19_0_0_pointTab (i : ℕ) : Mass := ML46.getD i (fun _ => 0)
private theorem p_19_19_19_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_19_0_0.cutWeight 2) i k = p_19_19_19_0_0_pointTab i k := running_eq_table_fast 25 (p_19_19_19_0_0.cutWeight 2) p_19_19_19_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_19_19_0_0_pointLimit_eq : p_19_19_19_0_0.pointLimit = 274738512192 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_19_19_0_0.cutWeight 2) (fun _ => p_19_19_19_0_0.initialMass) p_19_19_19_0_0_pointTab p_19_19_19_0_0_pointRun]; decide +kernel
theorem p_19_19_19_0_0_valid : p_19_19_19_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_19_19_0_0 W13 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_19_19_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_19_19_0_0

section Prof_p_19_19_1_0_0
def p_19_19_1_0_0 : Profile := ⟨HS41, ML73, [], [], ![0, 0, 0, 0], 0, 0, 257, 4909⟩
private def p_19_19_1_0_0_seedTab (i : ℕ) : Mass := ML42.getD i (fun _ => 0)
private theorem p_19_19_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_1_0_0.cutWeight 0) i k = p_19_19_1_0_0_seedTab i k := running_eq_table_fast 25 (p_19_19_1_0_0.cutWeight 0) p_19_19_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_19_1_0_0_seedLimit_eq : p_19_19_1_0_0.seedLimit = (47054328819010 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_19_1_0_0.cutWeight 0) p_19_19_1_0_0.history p_19_19_1_0_0_seedTab p_19_19_1_0_0_seedRun]; decide +kernel
private def p_19_19_1_0_0_pointTab (i : ℕ) : Mass := ML43.getD i (fun _ => 0)
private theorem p_19_19_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_1_0_0.cutWeight 2) i k = p_19_19_1_0_0_pointTab i k := running_eq_table_fast 25 (p_19_19_1_0_0.cutWeight 2) p_19_19_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_19_1_0_0_pointLimit_eq : p_19_19_1_0_0.pointLimit = 274738512192 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_19_1_0_0.cutWeight 2) (fun _ => p_19_19_1_0_0.initialMass) p_19_19_1_0_0_pointTab p_19_19_1_0_0_pointRun]; decide +kernel
theorem p_19_19_1_0_0_valid : p_19_19_1_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_19_1_0_0 W12 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_19_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_19_1_0_0

section Prof_p_19_19_2_0_0
def p_19_19_2_0_0 : Profile := ⟨HS42, ML74, [], [], ![0, 0, 0, 0], 0, 0, 257, 4909⟩
private def p_19_19_2_0_0_seedTab (i : ℕ) : Mass := ML48.getD i (fun _ => 0)
private theorem p_19_19_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_2_0_0.cutWeight 0) i k = p_19_19_2_0_0_seedTab i k := running_eq_table_fast 25 (p_19_19_2_0_0.cutWeight 0) p_19_19_2_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_19_2_0_0_seedLimit_eq : p_19_19_2_0_0.seedLimit = (45751086825598 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_19_2_0_0.cutWeight 0) p_19_19_2_0_0.history p_19_19_2_0_0_seedTab p_19_19_2_0_0_seedRun]; decide +kernel
private def p_19_19_2_0_0_pointTab (i : ℕ) : Mass := ML49.getD i (fun _ => 0)
private theorem p_19_19_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_2_0_0.cutWeight 2) i k = p_19_19_2_0_0_pointTab i k := running_eq_table_fast 25 (p_19_19_2_0_0.cutWeight 2) p_19_19_2_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_19_2_0_0_pointLimit_eq : p_19_19_2_0_0.pointLimit = 278646861120 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_19_2_0_0.cutWeight 2) (fun _ => p_19_19_2_0_0.initialMass) p_19_19_2_0_0_pointTab p_19_19_2_0_0_pointRun]; decide +kernel
theorem p_19_19_2_0_0_valid : p_19_19_2_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_19_2_0_0 W12 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_19_2_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_19_2_0_0

section Prof_p_19_19_3_0_0
def p_19_19_3_0_0 : Profile := ⟨HS43, ML75, [], [], ![0, 0, 0, 0], 0, 0, 257, 4909⟩
private def p_19_19_3_0_0_seedTab (i : ℕ) : Mass := ML48.getD i (fun _ => 0)
private theorem p_19_19_3_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_3_0_0.cutWeight 0) i k = p_19_19_3_0_0_seedTab i k := running_eq_table_fast 25 (p_19_19_3_0_0.cutWeight 0) p_19_19_3_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_19_3_0_0_seedLimit_eq : p_19_19_3_0_0.seedLimit = (45635455749598 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_19_3_0_0.cutWeight 0) p_19_19_3_0_0.history p_19_19_3_0_0_seedTab p_19_19_3_0_0_seedRun]; decide +kernel
private def p_19_19_3_0_0_pointTab (i : ℕ) : Mass := ML49.getD i (fun _ => 0)
private theorem p_19_19_3_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_3_0_0.cutWeight 2) i k = p_19_19_3_0_0_pointTab i k := running_eq_table_fast 25 (p_19_19_3_0_0.cutWeight 2) p_19_19_3_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_19_3_0_0_pointLimit_eq : p_19_19_3_0_0.pointLimit = 274738512192 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_19_3_0_0.cutWeight 2) (fun _ => p_19_19_3_0_0.initialMass) p_19_19_3_0_0_pointTab p_19_19_3_0_0_pointRun]; decide +kernel
theorem p_19_19_3_0_0_valid : p_19_19_3_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_19_3_0_0 W12 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_19_3_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_19_3_0_0

section Prof_p_19_1_0_0_0
def p_19_1_0_0_0 : Profile := ⟨HS44, ML76, [], [], ![0, 0, 0, 0], 0, 0, 257, 5462⟩
private def p_19_1_0_0_0_seedTab (i : ℕ) : Mass := ML54.getD i (fun _ => 0)
private theorem p_19_1_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_1_0_0_0.cutWeight 0) i k = p_19_1_0_0_0_seedTab i k := running_eq_table_fast 25 (p_19_1_0_0_0.cutWeight 0) p_19_1_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_1_0_0_0_seedLimit_eq : p_19_1_0_0_0.seedLimit = (49692292148994 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_1_0_0_0.cutWeight 0) p_19_1_0_0_0.history p_19_1_0_0_0_seedTab p_19_1_0_0_0_seedRun]; decide +kernel
private def p_19_1_0_0_0_pointTab (i : ℕ) : Mass := ML55.getD i (fun _ => 0)
private theorem p_19_1_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_1_0_0_0.cutWeight 2) i k = p_19_1_0_0_0_pointTab i k := running_eq_table_fast 25 (p_19_1_0_0_0.cutWeight 2) p_19_1_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_1_0_0_0_pointLimit_eq : p_19_1_0_0_0.pointLimit = 278646861120 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_1_0_0_0.cutWeight 2) (fun _ => p_19_1_0_0_0.initialMass) p_19_1_0_0_0_pointTab p_19_1_0_0_0_pointRun]; decide +kernel
theorem p_19_1_0_0_0_valid : p_19_1_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_1_0_0_0 W14 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_1_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_1_0_0_0

section Prof_p_19_1_1_0_0
def p_19_1_1_0_0 : Profile := ⟨HS45, ML77, [], [], ![0, 0, 0, 0], 0, 0, 257, 5462⟩
private def p_19_1_1_0_0_seedTab (i : ℕ) : Mass := ML54.getD i (fun _ => 0)
private theorem p_19_1_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_1_1_0_0.cutWeight 0) i k = p_19_1_1_0_0_seedTab i k := running_eq_table_fast 25 (p_19_1_1_0_0.cutWeight 0) p_19_1_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_1_1_0_0_seedLimit_eq : p_19_1_1_0_0.seedLimit = (49576661072994 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_1_1_0_0.cutWeight 0) p_19_1_1_0_0.history p_19_1_1_0_0_seedTab p_19_1_1_0_0_seedRun]; decide +kernel
private def p_19_1_1_0_0_pointTab (i : ℕ) : Mass := ML55.getD i (fun _ => 0)
private theorem p_19_1_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_1_1_0_0.cutWeight 2) i k = p_19_1_1_0_0_pointTab i k := running_eq_table_fast 25 (p_19_1_1_0_0.cutWeight 2) p_19_1_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_1_1_0_0_pointLimit_eq : p_19_1_1_0_0.pointLimit = 274738512192 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_1_1_0_0.cutWeight 2) (fun _ => p_19_1_1_0_0.initialMass) p_19_1_1_0_0_pointTab p_19_1_1_0_0_pointRun]; decide +kernel
theorem p_19_1_1_0_0_valid : p_19_1_1_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_1_1_0_0 W14 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_1_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_1_1_0_0

section Prof_p_19_2_0_0_0
def p_19_2_0_0_0 : Profile := ⟨HS46, ML78, [], [], ![0, 0, 0, 0], 0, 0, 257, 5462⟩
private def p_19_2_0_0_0_seedTab (i : ℕ) : Mass := ML79.getD i (fun _ => 0)
private theorem p_19_2_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_2_0_0_0.cutWeight 0) i k = p_19_2_0_0_0_seedTab i k := running_eq_table_fast 25 (p_19_2_0_0_0.cutWeight 0) p_19_2_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_2_0_0_0_seedLimit_eq : p_19_2_0_0_0.seedLimit = (47659607898858 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_2_0_0_0.cutWeight 0) p_19_2_0_0_0.history p_19_2_0_0_0_seedTab p_19_2_0_0_0_seedRun]; decide +kernel
private def p_19_2_0_0_0_pointTab (i : ℕ) : Mass := ML80.getD i (fun _ => 0)
private theorem p_19_2_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_2_0_0_0.cutWeight 2) i k = p_19_2_0_0_0_pointTab i k := running_eq_table_fast 25 (p_19_2_0_0_0.cutWeight 2) p_19_2_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_2_0_0_0_pointLimit_eq : p_19_2_0_0_0.pointLimit = 288151255104 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_2_0_0_0.cutWeight 2) (fun _ => p_19_2_0_0_0.initialMass) p_19_2_0_0_0_pointTab p_19_2_0_0_0_pointRun]; decide +kernel
theorem p_19_2_0_0_0_valid : p_19_2_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_2_0_0_0 W14 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_2_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_2_0_0_0

section Prof_p_19_2_2_0_0
def p_19_2_2_0_0 : Profile := ⟨HS47, ML81, [], [], ![0, 0, 0, 0], 0, 0, 257, 5462⟩
private def p_19_2_2_0_0_seedTab (i : ℕ) : Mass := ML51.getD i (fun _ => 0)
private theorem p_19_2_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_2_2_0_0.cutWeight 0) i k = p_19_2_2_0_0_seedTab i k := running_eq_table_fast 25 (p_19_2_2_0_0.cutWeight 0) p_19_2_2_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_2_2_0_0_seedLimit_eq : p_19_2_2_0_0.seedLimit = (46240734829446 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_2_2_0_0.cutWeight 0) p_19_2_2_0_0.history p_19_2_2_0_0_seedTab p_19_2_2_0_0_seedRun]; decide +kernel
private def p_19_2_2_0_0_pointTab (i : ℕ) : Mass := ML52.getD i (fun _ => 0)
private theorem p_19_2_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_2_2_0_0.cutWeight 2) i k = p_19_2_2_0_0_pointTab i k := running_eq_table_fast 25 (p_19_2_2_0_0.cutWeight 2) p_19_2_2_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_2_2_0_0_pointLimit_eq : p_19_2_2_0_0.pointLimit = 288151255104 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_2_2_0_0.cutWeight 2) (fun _ => p_19_2_2_0_0.initialMass) p_19_2_2_0_0_pointTab p_19_2_2_0_0_pointRun]; decide +kernel
theorem p_19_2_2_0_0_valid : p_19_2_2_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_2_2_0_0 W14 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_2_2_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_2_2_0_0

section Prof_p_19_3_0_0_0
def p_19_3_0_0_0 : Profile := ⟨HS48, ML82, [], [], ![0, 0, 0, 0], 0, 0, 257, 5462⟩
private def p_19_3_0_0_0_seedTab (i : ℕ) : Mass := ML79.getD i (fun _ => 0)
private theorem p_19_3_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_3_0_0_0.cutWeight 0) i k = p_19_3_0_0_0_seedTab i k := running_eq_table_fast 25 (p_19_3_0_0_0.cutWeight 0) p_19_3_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_3_0_0_0_seedLimit_eq : p_19_3_0_0_0.seedLimit = (47378414145858 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_3_0_0_0.cutWeight 0) p_19_3_0_0_0.history p_19_3_0_0_0_seedTab p_19_3_0_0_0_seedRun]; decide +kernel
private def p_19_3_0_0_0_pointTab (i : ℕ) : Mass := ML80.getD i (fun _ => 0)
private theorem p_19_3_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_3_0_0_0.cutWeight 2) i k = p_19_3_0_0_0_pointTab i k := running_eq_table_fast 25 (p_19_3_0_0_0.cutWeight 2) p_19_3_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_3_0_0_0_pointLimit_eq : p_19_3_0_0_0.pointLimit = 278646861120 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_3_0_0_0.cutWeight 2) (fun _ => p_19_3_0_0_0.initialMass) p_19_3_0_0_0_pointTab p_19_3_0_0_0_pointRun]; decide +kernel
theorem p_19_3_0_0_0_valid : p_19_3_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_3_0_0_0 W14 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_3_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_3_0_0_0

section Prof_p_19_3_1_0_0
def p_19_3_1_0_0 : Profile := ⟨HS49, ML83, [], [], ![0, 0, 0, 0], 0, 0, 257, 5462⟩
private def p_19_3_1_0_0_seedTab (i : ℕ) : Mass := ML79.getD i (fun _ => 0)
private theorem p_19_3_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_3_1_0_0.cutWeight 0) i k = p_19_3_1_0_0_seedTab i k := running_eq_table_fast 25 (p_19_3_1_0_0.cutWeight 0) p_19_3_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_3_1_0_0_seedLimit_eq : p_19_3_1_0_0.seedLimit = (47262783069858 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_3_1_0_0.cutWeight 0) p_19_3_1_0_0.history p_19_3_1_0_0_seedTab p_19_3_1_0_0_seedRun]; decide +kernel
private def p_19_3_1_0_0_pointTab (i : ℕ) : Mass := ML80.getD i (fun _ => 0)
private theorem p_19_3_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_3_1_0_0.cutWeight 2) i k = p_19_3_1_0_0_pointTab i k := running_eq_table_fast 25 (p_19_3_1_0_0.cutWeight 2) p_19_3_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_3_1_0_0_pointLimit_eq : p_19_3_1_0_0.pointLimit = 274738512192 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_3_1_0_0.cutWeight 2) (fun _ => p_19_3_1_0_0.initialMass) p_19_3_1_0_0_pointTab p_19_3_1_0_0_pointRun]; decide +kernel
theorem p_19_3_1_0_0_valid : p_19_3_1_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_3_1_0_0 W14 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_3_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_3_1_0_0

section Prof_p_19_3_2_0_0
def p_19_3_2_0_0 : Profile := ⟨HS50, ML84, [], [], ![0, 0, 0, 0], 0, 0, 257, 5462⟩
private def p_19_3_2_0_0_seedTab (i : ℕ) : Mass := ML51.getD i (fun _ => 0)
private theorem p_19_3_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_3_2_0_0.cutWeight 0) i k = p_19_3_2_0_0_seedTab i k := running_eq_table_fast 25 (p_19_3_2_0_0.cutWeight 0) p_19_3_2_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_3_2_0_0_seedLimit_eq : p_19_3_2_0_0.seedLimit = (45959541076446 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_3_2_0_0.cutWeight 0) p_19_3_2_0_0.history p_19_3_2_0_0_seedTab p_19_3_2_0_0_seedRun]; decide +kernel
private def p_19_3_2_0_0_pointTab (i : ℕ) : Mass := ML52.getD i (fun _ => 0)
private theorem p_19_3_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_3_2_0_0.cutWeight 2) i k = p_19_3_2_0_0_pointTab i k := running_eq_table_fast 25 (p_19_3_2_0_0.cutWeight 2) p_19_3_2_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_3_2_0_0_pointLimit_eq : p_19_3_2_0_0.pointLimit = 278646861120 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_3_2_0_0.cutWeight 2) (fun _ => p_19_3_2_0_0.initialMass) p_19_3_2_0_0_pointTab p_19_3_2_0_0_pointRun]; decide +kernel
theorem p_19_3_2_0_0_valid : p_19_3_2_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_3_2_0_0 W14 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_3_2_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_3_2_0_0

section Prof_p_19_3_3_0_0
def p_19_3_3_0_0 : Profile := ⟨HS51, ML85, [], [], ![0, 0, 0, 0], 0, 0, 257, 5462⟩
private def p_19_3_3_0_0_seedTab (i : ℕ) : Mass := ML51.getD i (fun _ => 0)
private theorem p_19_3_3_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_3_3_0_0.cutWeight 0) i k = p_19_3_3_0_0_seedTab i k := running_eq_table_fast 25 (p_19_3_3_0_0.cutWeight 0) p_19_3_3_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_3_3_0_0_seedLimit_eq : p_19_3_3_0_0.seedLimit = (45843910000446 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_3_3_0_0.cutWeight 0) p_19_3_3_0_0.history p_19_3_3_0_0_seedTab p_19_3_3_0_0_seedRun]; decide +kernel
private def p_19_3_3_0_0_pointTab (i : ℕ) : Mass := ML52.getD i (fun _ => 0)
private theorem p_19_3_3_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_3_3_0_0.cutWeight 2) i k = p_19_3_3_0_0_pointTab i k := running_eq_table_fast 25 (p_19_3_3_0_0.cutWeight 2) p_19_3_3_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_3_3_0_0_pointLimit_eq : p_19_3_3_0_0.pointLimit = 274738512192 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_3_3_0_0.cutWeight 2) (fun _ => p_19_3_3_0_0.initialMass) p_19_3_3_0_0_pointTab p_19_3_3_0_0_pointRun]; decide +kernel
theorem p_19_3_3_0_0_valid : p_19_3_3_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_3_3_0_0 W14 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_3_3_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_3_3_0_0

section Prof_p_1_0_0_0_0
def p_1_0_0_0_0 : Profile := ⟨HS52, ML86, [], [], ![0, 0, 0, 0], 0, 0, 257, 6038⟩
private def p_1_0_0_0_0_seedTab (i : ℕ) : Mass := ML1.getD i (fun _ => 0)
private theorem p_1_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_1_0_0_0_0.cutWeight 0) i k = p_1_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_1_0_0_0_0.cutWeight 0) p_1_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_1_0_0_0_0_seedLimit_eq : p_1_0_0_0_0.seedLimit = 1022050351 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_1_0_0_0_0.cutWeight 0) p_1_0_0_0_0.history p_1_0_0_0_0_seedTab p_1_0_0_0_0_seedRun]; decide +kernel
private def p_1_0_0_0_0_pointTab (i : ℕ) : Mass := ML2.getD i (fun _ => 0)
private theorem p_1_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_1_0_0_0_0.cutWeight 2) i k = p_1_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_1_0_0_0_0.cutWeight 2) p_1_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_1_0_0_0_0_pointLimit_eq : p_1_0_0_0_0.pointLimit = 298851166284 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_1_0_0_0_0.cutWeight 2) (fun _ => p_1_0_0_0_0.initialMass) p_1_0_0_0_0_pointTab p_1_0_0_0_0_pointRun]; decide +kernel
theorem p_1_0_0_0_0_valid : p_1_0_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_1_0_0_0_0 W0 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_1_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_1_0_0_0_0

section Prof_p_1_1_0_0_0
def p_1_1_0_0_0 : Profile := ⟨HS53, ML87, [], [], ![0, 0, 0, 0], 0, 0, 257, 6038⟩
private def p_1_1_0_0_0_seedTab (i : ℕ) : Mass := ML1.getD i (fun _ => 0)
private theorem p_1_1_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_1_1_0_0_0.cutWeight 0) i k = p_1_1_0_0_0_seedTab i k := running_eq_table_fast 25 (p_1_1_0_0_0.cutWeight 0) p_1_1_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_1_1_0_0_0_seedLimit_eq : p_1_1_0_0_0.seedLimit = 1016593351 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_1_1_0_0_0.cutWeight 0) p_1_1_0_0_0.history p_1_1_0_0_0_seedTab p_1_1_0_0_0_seedRun]; decide +kernel
private def p_1_1_0_0_0_pointTab (i : ℕ) : Mass := ML2.getD i (fun _ => 0)
private theorem p_1_1_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_1_1_0_0_0.cutWeight 2) i k = p_1_1_0_0_0_pointTab i k := running_eq_table_fast 25 (p_1_1_0_0_0.cutWeight 2) p_1_1_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_1_1_0_0_0_pointLimit_eq : p_1_1_0_0_0.pointLimit = 289044236220 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_1_1_0_0_0.cutWeight 2) (fun _ => p_1_1_0_0_0.initialMass) p_1_1_0_0_0_pointTab p_1_1_0_0_0_pointRun]; decide +kernel
theorem p_1_1_0_0_0_valid : p_1_1_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_1_1_0_0_0 W15 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_1_1_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_1_1_0_0_0

section Prof_p_1_1_1_0_0
def p_1_1_1_0_0 : Profile := ⟨HS54, ML88, [], [], ![0, 0, 0, 0], 0, 0, 257, 6038⟩
private def p_1_1_1_0_0_seedTab (i : ℕ) : Mass := ML1.getD i (fun _ => 0)
private theorem p_1_1_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_1_1_1_0_0.cutWeight 0) i k = p_1_1_1_0_0_seedTab i k := running_eq_table_fast 25 (p_1_1_1_0_0.cutWeight 0) p_1_1_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_1_1_1_0_0_seedLimit_eq : p_1_1_1_0_0.seedLimit = 1014349351 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_1_1_1_0_0.cutWeight 0) p_1_1_1_0_0.history p_1_1_1_0_0_seedTab p_1_1_1_0_0_seedRun]; decide +kernel
private def p_1_1_1_0_0_pointTab (i : ℕ) : Mass := ML2.getD i (fun _ => 0)
private theorem p_1_1_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_1_1_1_0_0.cutWeight 2) i k = p_1_1_1_0_0_pointTab i k := running_eq_table_fast 25 (p_1_1_1_0_0.cutWeight 2) p_1_1_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_1_1_1_0_0_pointLimit_eq : p_1_1_1_0_0.pointLimit = 285011479932 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_1_1_1_0_0.cutWeight 2) (fun _ => p_1_1_1_0_0.initialMass) p_1_1_1_0_0_pointTab p_1_1_1_0_0_pointRun]; decide +kernel
theorem p_1_1_1_0_0_valid : p_1_1_1_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_1_1_1_0_0 W15 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_1_1_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_1_1_1_0_0

section Prof_p_20_0_0_0_0
def p_20_0_0_0_0 : Profile := ⟨HS55, ML89, [], [], ![0, 0, 0, 0], 0, 0, 257, 5462⟩
private def p_20_0_0_0_0_seedTab (i : ℕ) : Mass := ML90.getD i (fun _ => 0)
private theorem p_20_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_20_0_0_0_0.cutWeight 0) i k = p_20_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_20_0_0_0_0.cutWeight 0) p_20_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_20_0_0_0_0_seedLimit_eq : p_20_0_0_0_0.seedLimit = (52378048400947 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_20_0_0_0_0.cutWeight 0) p_20_0_0_0_0.history p_20_0_0_0_0_seedTab p_20_0_0_0_0_seedRun]; decide +kernel
private def p_20_0_0_0_0_pointTab (i : ℕ) : Mass := ML91.getD i (fun _ => 0)
private theorem p_20_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_20_0_0_0_0.cutWeight 2) i k = p_20_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_20_0_0_0_0.cutWeight 2) p_20_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_20_0_0_0_0_pointLimit_eq : p_20_0_0_0_0.pointLimit = 297344757696 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_20_0_0_0_0.cutWeight 2) (fun _ => p_20_0_0_0_0.initialMass) p_20_0_0_0_0_pointTab p_20_0_0_0_0_pointRun]; decide +kernel
theorem p_20_0_0_0_0_valid : p_20_0_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_20_0_0_0_0 W6 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_20_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_20_0_0_0_0

section Prof_p_24_0_0_0_0
def p_24_0_0_0_0 : Profile := ⟨HS56, ML92, [], [], ![0, 0, 0, 0], 0, 0, 257, 5462⟩
private def p_24_0_0_0_0_seedTab (i : ℕ) : Mass := ML93.getD i (fun _ => 0)
private theorem p_24_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_24_0_0_0_0.cutWeight 0) i k = p_24_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_24_0_0_0_0.cutWeight 0) p_24_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_24_0_0_0_0_seedLimit_eq : p_24_0_0_0_0.seedLimit = (51581949260403 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_24_0_0_0_0.cutWeight 0) p_24_0_0_0_0.history p_24_0_0_0_0_seedTab p_24_0_0_0_0_seedRun]; decide +kernel
private def p_24_0_0_0_0_pointTab (i : ℕ) : Mass := ML94.getD i (fun _ => 0)
private theorem p_24_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_24_0_0_0_0.cutWeight 2) i k = p_24_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_24_0_0_0_0.cutWeight 2) p_24_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_24_0_0_0_0_pointLimit_eq : p_24_0_0_0_0.pointLimit = 297344757696 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_24_0_0_0_0.cutWeight 2) (fun _ => p_24_0_0_0_0.initialMass) p_24_0_0_0_0_pointTab p_24_0_0_0_0_pointRun]; decide +kernel
theorem p_24_0_0_0_0_valid : p_24_0_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_24_0_0_0_0 W16 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_24_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_24_0_0_0_0

section Prof_p_24_24_24_0_0
def p_24_24_24_0_0 : Profile := ⟨HS57, ML95, [], [], ![0, 0, 0, 0], 0, 0, 257, 4539⟩
private def p_24_24_24_0_0_seedTab (i : ℕ) : Mass := ML96.getD i (fun _ => 0)
private theorem p_24_24_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_24_24_24_0_0.cutWeight 0) i k = p_24_24_24_0_0_seedTab i k := running_eq_table_fast 25 (p_24_24_24_0_0.cutWeight 0) p_24_24_24_0_0_seedTab (by decide) (by decide +kernel)
theorem p_24_24_24_0_0_seedLimit_eq : p_24_24_24_0_0.seedLimit = (49782167578424 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_24_24_24_0_0.cutWeight 0) p_24_24_24_0_0.history p_24_24_24_0_0_seedTab p_24_24_24_0_0_seedRun]; decide +kernel
private def p_24_24_24_0_0_pointTab (i : ℕ) : Mass := ML97.getD i (fun _ => 0)
private theorem p_24_24_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_24_24_24_0_0.cutWeight 2) i k = p_24_24_24_0_0_pointTab i k := running_eq_table_fast 25 (p_24_24_24_0_0.cutWeight 2) p_24_24_24_0_0_pointTab (by decide) (by decide +kernel)
theorem p_24_24_24_0_0_pointLimit_eq : p_24_24_24_0_0.pointLimit = 297344757696 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_24_24_24_0_0.cutWeight 2) (fun _ => p_24_24_24_0_0.initialMass) p_24_24_24_0_0_pointTab p_24_24_24_0_0_pointRun]; decide +kernel
theorem p_24_24_24_0_0_valid : p_24_24_24_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_24_24_24_0_0 W17 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_24_24_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_24_24_24_0_0

section Prof_p_28_0_0_0_0
def p_28_0_0_0_0 : Profile := ⟨HS58, ML98, [], [], ![0, 0, 0, 0], 0, 0, 257, 5462⟩
private def p_28_0_0_0_0_seedTab (i : ℕ) : Mass := ML99.getD i (fun _ => 0)
private theorem p_28_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_28_0_0_0_0.cutWeight 0) i k = p_28_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_28_0_0_0_0.cutWeight 0) p_28_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_28_0_0_0_0_seedLimit_eq : p_28_0_0_0_0.seedLimit = (51267331221553 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_28_0_0_0_0.cutWeight 0) p_28_0_0_0_0.history p_28_0_0_0_0_seedTab p_28_0_0_0_0_seedRun]; decide +kernel
private def p_28_0_0_0_0_pointTab (i : ℕ) : Mass := ML100.getD i (fun _ => 0)
private theorem p_28_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_28_0_0_0_0.cutWeight 2) i k = p_28_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_28_0_0_0_0.cutWeight 2) p_28_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_28_0_0_0_0_pointLimit_eq : p_28_0_0_0_0.pointLimit = 297344757696 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_28_0_0_0_0.cutWeight 2) (fun _ => p_28_0_0_0_0.initialMass) p_28_0_0_0_0_pointTab p_28_0_0_0_0_pointRun]; decide +kernel
theorem p_28_0_0_0_0_valid : p_28_0_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_28_0_0_0_0 W16 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_28_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_28_0_0_0_0

section Prof_p_28_12_12_0_0
def p_28_12_12_0_0 : Profile := ⟨HS59, ML101, [], [], ![0, 0, 0, 0], 0, 0, 257, 5462⟩
private def p_28_12_12_0_0_seedTab (i : ℕ) : Mass := ML102.getD i (fun _ => 0)
private theorem p_28_12_12_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_28_12_12_0_0.cutWeight 0) i k = p_28_12_12_0_0_seedTab i k := running_eq_table_fast 25 (p_28_12_12_0_0.cutWeight 0) p_28_12_12_0_0_seedTab (by decide) (by decide +kernel)
theorem p_28_12_12_0_0_seedLimit_eq : p_28_12_12_0_0.seedLimit = (48793245538155 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_28_12_12_0_0.cutWeight 0) p_28_12_12_0_0.history p_28_12_12_0_0_seedTab p_28_12_12_0_0_seedRun]; decide +kernel
private def p_28_12_12_0_0_pointTab (i : ℕ) : Mass := ML103.getD i (fun _ => 0)
private theorem p_28_12_12_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_28_12_12_0_0.cutWeight 2) i k = p_28_12_12_0_0_pointTab i k := running_eq_table_fast 25 (p_28_12_12_0_0.cutWeight 2) p_28_12_12_0_0_pointTab (by decide) (by decide +kernel)
theorem p_28_12_12_0_0_pointLimit_eq : p_28_12_12_0_0.pointLimit = 297344757696 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_28_12_12_0_0.cutWeight 2) (fun _ => p_28_12_12_0_0.initialMass) p_28_12_12_0_0_pointTab p_28_12_12_0_0_pointRun]; decide +kernel
theorem p_28_12_12_0_0_valid : p_28_12_12_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_28_12_12_0_0 W18 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_28_12_12_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_28_12_12_0_0

section Prof_p_28_24_24_0_0
def p_28_24_24_0_0 : Profile := ⟨HS60, ML104, [], [], ![0, 0, 0, 0], 0, 0, 257, 4539⟩
private def p_28_24_24_0_0_seedTab (i : ℕ) : Mass := ML105.getD i (fun _ => 0)
private theorem p_28_24_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_28_24_24_0_0.cutWeight 0) i k = p_28_24_24_0_0_seedTab i k := running_eq_table_fast 25 (p_28_24_24_0_0.cutWeight 0) p_28_24_24_0_0_seedTab (by decide) (by decide +kernel)
theorem p_28_24_24_0_0_seedLimit_eq : p_28_24_24_0_0.seedLimit = (49390993780267 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_28_24_24_0_0.cutWeight 0) p_28_24_24_0_0.history p_28_24_24_0_0_seedTab p_28_24_24_0_0_seedRun]; decide +kernel
private def p_28_24_24_0_0_pointTab (i : ℕ) : Mass := ML106.getD i (fun _ => 0)
private theorem p_28_24_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_28_24_24_0_0.cutWeight 2) i k = p_28_24_24_0_0_pointTab i k := running_eq_table_fast 25 (p_28_24_24_0_0.cutWeight 2) p_28_24_24_0_0_pointTab (by decide) (by decide +kernel)
theorem p_28_24_24_0_0_pointLimit_eq : p_28_24_24_0_0.pointLimit = 297344757696 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_28_24_24_0_0.cutWeight 2) (fun _ => p_28_24_24_0_0.initialMass) p_28_24_24_0_0_pointTab p_28_24_24_0_0_pointRun]; decide +kernel
theorem p_28_24_24_0_0_valid : p_28_24_24_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_28_24_24_0_0 W19 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_28_24_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_28_24_24_0_0

section Prof_p_28_28_12_0_0
def p_28_28_12_0_0 : Profile := ⟨HS61, ML107, [], [], ![0, 0, 0, 0], 0, 0, 257, 4909⟩
private def p_28_28_12_0_0_seedTab (i : ℕ) : Mass := ML108.getD i (fun _ => 0)
private theorem p_28_28_12_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_28_28_12_0_0.cutWeight 0) i k = p_28_28_12_0_0_seedTab i k := running_eq_table_fast 25 (p_28_28_12_0_0.cutWeight 0) p_28_28_12_0_0_seedTab (by decide) (by decide +kernel)
theorem p_28_28_12_0_0_seedLimit_eq : p_28_28_12_0_0.seedLimit = (48694857231307 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_28_28_12_0_0.cutWeight 0) p_28_28_12_0_0.history p_28_28_12_0_0_seedTab p_28_28_12_0_0_seedRun]; decide +kernel
private def p_28_28_12_0_0_pointTab (i : ℕ) : Mass := ML109.getD i (fun _ => 0)
private theorem p_28_28_12_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_28_28_12_0_0.cutWeight 2) i k = p_28_28_12_0_0_pointTab i k := running_eq_table_fast 25 (p_28_28_12_0_0.cutWeight 2) p_28_28_12_0_0_pointTab (by decide) (by decide +kernel)
theorem p_28_28_12_0_0_pointLimit_eq : p_28_28_12_0_0.pointLimit = 297344757696 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_28_28_12_0_0.cutWeight 2) (fun _ => p_28_28_12_0_0.initialMass) p_28_28_12_0_0_pointTab p_28_28_12_0_0_pointRun]; decide +kernel
theorem p_28_28_12_0_0_valid : p_28_28_12_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_28_28_12_0_0 W20 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_28_28_12_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_28_28_12_0_0

section Prof_p_28_28_24_0_0
def p_28_28_24_0_0 : Profile := ⟨HS62, ML110, [], [], ![0, 0, 0, 0], 0, 0, 257, 4539⟩
private def p_28_28_24_0_0_seedTab (i : ℕ) : Mass := ML111.getD i (fun _ => 0)
private theorem p_28_28_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_28_28_24_0_0.cutWeight 0) i k = p_28_28_24_0_0_seedTab i k := running_eq_table_fast 25 (p_28_28_24_0_0.cutWeight 0) p_28_28_24_0_0_seedTab (by decide) (by decide +kernel)
theorem p_28_28_24_0_0_seedLimit_eq : p_28_28_24_0_0.seedLimit = (48942834473242 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_28_28_24_0_0.cutWeight 0) p_28_28_24_0_0.history p_28_28_24_0_0_seedTab p_28_28_24_0_0_seedRun]; decide +kernel
private def p_28_28_24_0_0_pointTab (i : ℕ) : Mass := ML112.getD i (fun _ => 0)
private theorem p_28_28_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_28_28_24_0_0.cutWeight 2) i k = p_28_28_24_0_0_pointTab i k := running_eq_table_fast 25 (p_28_28_24_0_0.cutWeight 2) p_28_28_24_0_0_pointTab (by decide) (by decide +kernel)
theorem p_28_28_24_0_0_pointLimit_eq : p_28_28_24_0_0.pointLimit = 297344757696 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_28_28_24_0_0.cutWeight 2) (fun _ => p_28_28_24_0_0.initialMass) p_28_28_24_0_0_pointTab p_28_28_24_0_0_pointRun]; decide +kernel
theorem p_28_28_24_0_0_valid : p_28_28_24_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_28_28_24_0_0 W21 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_28_28_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_28_28_24_0_0

section Prof_p_28_28_28_0_0
def p_28_28_28_0_0 : Profile := ⟨HS63, ML113, [], [], ![0, 0, 0, 0], 0, 0, 257, 4539⟩
private def p_28_28_28_0_0_seedTab (i : ℕ) : Mass := ML114.getD i (fun _ => 0)
private theorem p_28_28_28_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_28_28_28_0_0.cutWeight 0) i k = p_28_28_28_0_0_seedTab i k := running_eq_table_fast 25 (p_28_28_28_0_0.cutWeight 0) p_28_28_28_0_0_seedTab (by decide) (by decide +kernel)
theorem p_28_28_28_0_0_seedLimit_eq : p_28_28_28_0_0.seedLimit = (48645665751191 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_28_28_28_0_0.cutWeight 0) p_28_28_28_0_0.history p_28_28_28_0_0_seedTab p_28_28_28_0_0_seedRun]; decide +kernel
private def p_28_28_28_0_0_pointTab (i : ℕ) : Mass := ML115.getD i (fun _ => 0)
private theorem p_28_28_28_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_28_28_28_0_0.cutWeight 2) i k = p_28_28_28_0_0_pointTab i k := running_eq_table_fast 25 (p_28_28_28_0_0.cutWeight 2) p_28_28_28_0_0_pointTab (by decide) (by decide +kernel)
theorem p_28_28_28_0_0_pointLimit_eq : p_28_28_28_0_0.pointLimit = 297344757696 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_28_28_28_0_0.cutWeight 2) (fun _ => p_28_28_28_0_0.initialMass) p_28_28_28_0_0_pointTab p_28_28_28_0_0_pointRun]; decide +kernel
theorem p_28_28_28_0_0_valid : p_28_28_28_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_28_28_28_0_0 W22 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_28_28_28_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_28_28_28_0_0

section Prof_p_28_4_4_0_0
def p_28_4_4_0_0 : Profile := ⟨HS64, ML116, [], [], ![0, 0, 0, 0], 0, 0, 257, 5462⟩
private def p_28_4_4_0_0_seedTab (i : ℕ) : Mass := ML117.getD i (fun _ => 0)
private theorem p_28_4_4_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_28_4_4_0_0.cutWeight 0) i k = p_28_4_4_0_0_seedTab i k := running_eq_table_fast 25 (p_28_4_4_0_0.cutWeight 0) p_28_4_4_0_0_seedTab (by decide) (by decide +kernel)
theorem p_28_4_4_0_0_seedLimit_eq : p_28_4_4_0_0.seedLimit = (50561316315505 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_28_4_4_0_0.cutWeight 0) p_28_4_4_0_0.history p_28_4_4_0_0_seedTab p_28_4_4_0_0_seedRun]; decide +kernel
private def p_28_4_4_0_0_pointTab (i : ℕ) : Mass := ML118.getD i (fun _ => 0)
private theorem p_28_4_4_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_28_4_4_0_0.cutWeight 2) i k = p_28_4_4_0_0_pointTab i k := running_eq_table_fast 25 (p_28_4_4_0_0.cutWeight 2) p_28_4_4_0_0_pointTab (by decide) (by decide +kernel)
theorem p_28_4_4_0_0_pointLimit_eq : p_28_4_4_0_0.pointLimit = 297344757696 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_28_4_4_0_0.cutWeight 2) (fun _ => p_28_4_4_0_0.initialMass) p_28_4_4_0_0_pointTab p_28_4_4_0_0_pointRun]; decide +kernel
theorem p_28_4_4_0_0_valid : p_28_4_4_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_28_4_4_0_0 W23 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_28_4_4_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_28_4_4_0_0

section Prof_p_29_12_12_0_0
def p_29_12_12_0_0 : Profile := ⟨HS65, ML119, [], [], ![0, 0, 0, 0], 0, 0, 257, 5462⟩
private def p_29_12_12_0_0_seedTab (i : ℕ) : Mass := ML102.getD i (fun _ => 0)
private theorem p_29_12_12_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_29_12_12_0_0.cutWeight 0) i k = p_29_12_12_0_0_seedTab i k := running_eq_table_fast 25 (p_29_12_12_0_0.cutWeight 0) p_29_12_12_0_0_seedTab (by decide) (by decide +kernel)
theorem p_29_12_12_0_0_seedLimit_eq : p_29_12_12_0_0.seedLimit = (48521249711655 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_29_12_12_0_0.cutWeight 0) p_29_12_12_0_0.history p_29_12_12_0_0_seedTab p_29_12_12_0_0_seedRun]; decide +kernel
private def p_29_12_12_0_0_pointTab (i : ℕ) : Mass := ML103.getD i (fun _ => 0)
private theorem p_29_12_12_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_29_12_12_0_0.cutWeight 2) i k = p_29_12_12_0_0_pointTab i k := running_eq_table_fast 25 (p_29_12_12_0_0.cutWeight 2) p_29_12_12_0_0_pointTab (by decide) (by decide +kernel)
theorem p_29_12_12_0_0_pointLimit_eq : p_29_12_12_0_0.pointLimit = 288151255104 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_29_12_12_0_0.cutWeight 2) (fun _ => p_29_12_12_0_0.initialMass) p_29_12_12_0_0_pointTab p_29_12_12_0_0_pointRun]; decide +kernel
theorem p_29_12_12_0_0_valid : p_29_12_12_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_29_12_12_0_0 W18 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_29_12_12_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_29_12_12_0_0

section Prof_p_29_28_12_0_0
def p_29_28_12_0_0 : Profile := ⟨HS66, ML120, [], [], ![0, 0, 0, 0], 0, 0, 257, 4909⟩
private def p_29_28_12_0_0_seedTab (i : ℕ) : Mass := ML108.getD i (fun _ => 0)
private theorem p_29_28_12_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_29_28_12_0_0.cutWeight 0) i k = p_29_28_12_0_0_seedTab i k := running_eq_table_fast 25 (p_29_28_12_0_0.cutWeight 0) p_29_28_12_0_0_seedTab (by decide) (by decide +kernel)
theorem p_29_28_12_0_0_seedLimit_eq : p_29_28_12_0_0.seedLimit = (48422861404807 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_29_28_12_0_0.cutWeight 0) p_29_28_12_0_0.history p_29_28_12_0_0_seedTab p_29_28_12_0_0_seedRun]; decide +kernel
private def p_29_28_12_0_0_pointTab (i : ℕ) : Mass := ML109.getD i (fun _ => 0)
private theorem p_29_28_12_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_29_28_12_0_0.cutWeight 2) i k = p_29_28_12_0_0_pointTab i k := running_eq_table_fast 25 (p_29_28_12_0_0.cutWeight 2) p_29_28_12_0_0_pointTab (by decide) (by decide +kernel)
theorem p_29_28_12_0_0_pointLimit_eq : p_29_28_12_0_0.pointLimit = 288151255104 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_29_28_12_0_0.cutWeight 2) (fun _ => p_29_28_12_0_0.initialMass) p_29_28_12_0_0_pointTab p_29_28_12_0_0_pointRun]; decide +kernel
theorem p_29_28_12_0_0_valid : p_29_28_12_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_29_28_12_0_0 W20 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_29_28_12_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_29_28_12_0_0

section Prof_p_29_28_28_0_0
def p_29_28_28_0_0 : Profile := ⟨HS67, ML121, [], [], ![0, 0, 0, 0], 0, 0, 257, 4539⟩
private def p_29_28_28_0_0_seedTab (i : ℕ) : Mass := ML114.getD i (fun _ => 0)
private theorem p_29_28_28_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_29_28_28_0_0.cutWeight 0) i k = p_29_28_28_0_0_seedTab i k := running_eq_table_fast 25 (p_29_28_28_0_0.cutWeight 0) p_29_28_28_0_0_seedTab (by decide) (by decide +kernel)
theorem p_29_28_28_0_0_seedLimit_eq : p_29_28_28_0_0.seedLimit = (48373669924691 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_29_28_28_0_0.cutWeight 0) p_29_28_28_0_0.history p_29_28_28_0_0_seedTab p_29_28_28_0_0_seedRun]; decide +kernel
private def p_29_28_28_0_0_pointTab (i : ℕ) : Mass := ML115.getD i (fun _ => 0)
private theorem p_29_28_28_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_29_28_28_0_0.cutWeight 2) i k = p_29_28_28_0_0_pointTab i k := running_eq_table_fast 25 (p_29_28_28_0_0.cutWeight 2) p_29_28_28_0_0_pointTab (by decide) (by decide +kernel)
theorem p_29_28_28_0_0_pointLimit_eq : p_29_28_28_0_0.pointLimit = 288151255104 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_29_28_28_0_0.cutWeight 2) (fun _ => p_29_28_28_0_0.initialMass) p_29_28_28_0_0_pointTab p_29_28_28_0_0_pointRun]; decide +kernel
theorem p_29_28_28_0_0_valid : p_29_28_28_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_29_28_28_0_0 W22 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_29_28_28_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_29_28_28_0_0

section Prof_p_29_29_13_0_0
def p_29_29_13_0_0 : Profile := ⟨HS68, ML122, [], [], ![0, 0, 0, 0], 0, 0, 257, 4909⟩
private def p_29_29_13_0_0_seedTab (i : ℕ) : Mass := ML108.getD i (fun _ => 0)
private theorem p_29_29_13_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_29_29_13_0_0.cutWeight 0) i k = p_29_29_13_0_0_seedTab i k := running_eq_table_fast 25 (p_29_29_13_0_0.cutWeight 0) p_29_29_13_0_0_seedTab (by decide) (by decide +kernel)
theorem p_29_29_13_0_0_seedLimit_eq : p_29_29_13_0_0.seedLimit = (48026036575807 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_29_29_13_0_0.cutWeight 0) p_29_29_13_0_0.history p_29_29_13_0_0_seedTab p_29_29_13_0_0_seedRun]; decide +kernel
private def p_29_29_13_0_0_pointTab (i : ℕ) : Mass := ML109.getD i (fun _ => 0)
private theorem p_29_29_13_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_29_29_13_0_0.cutWeight 2) i k = p_29_29_13_0_0_pointTab i k := running_eq_table_fast 25 (p_29_29_13_0_0.cutWeight 2) p_29_29_13_0_0_pointTab (by decide) (by decide +kernel)
theorem p_29_29_13_0_0_pointLimit_eq : p_29_29_13_0_0.pointLimit = 274738512192 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_29_29_13_0_0.cutWeight 2) (fun _ => p_29_29_13_0_0.initialMass) p_29_29_13_0_0_pointTab p_29_29_13_0_0_pointRun]; decide +kernel
theorem p_29_29_13_0_0_valid : p_29_29_13_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_29_29_13_0_0 W24 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_29_29_13_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_29_29_13_0_0

section Prof_p_29_29_28_0_0
def p_29_29_28_0_0 : Profile := ⟨HS69, ML123, [], [], ![0, 0, 0, 0], 0, 0, 257, 4539⟩
private def p_29_29_28_0_0_seedTab (i : ℕ) : Mass := ML114.getD i (fun _ => 0)
private theorem p_29_29_28_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_29_29_28_0_0.cutWeight 0) i k = p_29_29_28_0_0_seedTab i k := running_eq_table_fast 25 (p_29_29_28_0_0.cutWeight 0) p_29_29_28_0_0_seedTab (by decide) (by decide +kernel)
theorem p_29_29_28_0_0_seedLimit_eq : p_29_29_28_0_0.seedLimit = (48092476171691 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_29_29_28_0_0.cutWeight 0) p_29_29_28_0_0.history p_29_29_28_0_0_seedTab p_29_29_28_0_0_seedRun]; decide +kernel
private def p_29_29_28_0_0_pointTab (i : ℕ) : Mass := ML115.getD i (fun _ => 0)
private theorem p_29_29_28_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_29_29_28_0_0.cutWeight 2) i k = p_29_29_28_0_0_pointTab i k := running_eq_table_fast 25 (p_29_29_28_0_0.cutWeight 2) p_29_29_28_0_0_pointTab (by decide) (by decide +kernel)
theorem p_29_29_28_0_0_pointLimit_eq : p_29_29_28_0_0.pointLimit = 278646861120 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_29_29_28_0_0.cutWeight 2) (fun _ => p_29_29_28_0_0.initialMass) p_29_29_28_0_0_pointTab p_29_29_28_0_0_pointRun]; decide +kernel
theorem p_29_29_28_0_0_valid : p_29_29_28_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_29_29_28_0_0 W25 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_29_29_28_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_29_29_28_0_0

section Prof_p_29_29_29_0_0
def p_29_29_29_0_0 : Profile := ⟨HS70, ML124, [], [], ![0, 0, 0, 0], 0, 0, 257, 4539⟩
private def p_29_29_29_0_0_seedTab (i : ℕ) : Mass := ML114.getD i (fun _ => 0)
private theorem p_29_29_29_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_29_29_29_0_0.cutWeight 0) i k = p_29_29_29_0_0_seedTab i k := running_eq_table_fast 25 (p_29_29_29_0_0.cutWeight 0) p_29_29_29_0_0_seedTab (by decide) (by decide +kernel)
theorem p_29_29_29_0_0_seedLimit_eq : p_29_29_29_0_0.seedLimit = (47976845095691 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_29_29_29_0_0.cutWeight 0) p_29_29_29_0_0.history p_29_29_29_0_0_seedTab p_29_29_29_0_0_seedRun]; decide +kernel
private def p_29_29_29_0_0_pointTab (i : ℕ) : Mass := ML115.getD i (fun _ => 0)
private theorem p_29_29_29_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_29_29_29_0_0.cutWeight 2) i k = p_29_29_29_0_0_pointTab i k := running_eq_table_fast 25 (p_29_29_29_0_0.cutWeight 2) p_29_29_29_0_0_pointTab (by decide) (by decide +kernel)
theorem p_29_29_29_0_0_pointLimit_eq : p_29_29_29_0_0.pointLimit = 274738512192 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_29_29_29_0_0.cutWeight 2) (fun _ => p_29_29_29_0_0.initialMass) p_29_29_29_0_0_pointTab p_29_29_29_0_0_pointRun]; decide +kernel
theorem p_29_29_29_0_0_valid : p_29_29_29_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_29_29_29_0_0 W25 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_29_29_29_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_29_29_29_0_0

section Prof_p_29_4_4_0_0
def p_29_4_4_0_0 : Profile := ⟨HS71, ML125, [], [], ![0, 0, 0, 0], 0, 0, 257, 5462⟩
private def p_29_4_4_0_0_seedTab (i : ℕ) : Mass := ML117.getD i (fun _ => 0)
private theorem p_29_4_4_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_29_4_4_0_0.cutWeight 0) i k = p_29_4_4_0_0_seedTab i k := running_eq_table_fast 25 (p_29_4_4_0_0.cutWeight 0) p_29_4_4_0_0_seedTab (by decide) (by decide +kernel)
theorem p_29_4_4_0_0_seedLimit_eq : p_29_4_4_0_0.seedLimit = (50289320489005 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_29_4_4_0_0.cutWeight 0) p_29_4_4_0_0.history p_29_4_4_0_0_seedTab p_29_4_4_0_0_seedRun]; decide +kernel
private def p_29_4_4_0_0_pointTab (i : ℕ) : Mass := ML118.getD i (fun _ => 0)
private theorem p_29_4_4_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_29_4_4_0_0.cutWeight 2) i k = p_29_4_4_0_0_pointTab i k := running_eq_table_fast 25 (p_29_4_4_0_0.cutWeight 2) p_29_4_4_0_0_pointTab (by decide) (by decide +kernel)
theorem p_29_4_4_0_0_pointLimit_eq : p_29_4_4_0_0.pointLimit = 288151255104 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_29_4_4_0_0.cutWeight 2) (fun _ => p_29_4_4_0_0.initialMass) p_29_4_4_0_0_pointTab p_29_4_4_0_0_pointRun]; decide +kernel
theorem p_29_4_4_0_0_valid : p_29_4_4_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_29_4_4_0_0 W23 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_29_4_4_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_29_4_4_0_0

section Prof_p_2_0_0_0_0
def p_2_0_0_0_0 : Profile := ⟨HS72, ML126, [], [], ![0, 0, 0, 0], 0, 0, 257, 6038⟩
private def p_2_0_0_0_0_seedTab (i : ℕ) : Mass := ML127.getD i (fun _ => 0)
private theorem p_2_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_2_0_0_0_0.cutWeight 0) i k = p_2_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_2_0_0_0_0.cutWeight 0) p_2_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_2_0_0_0_0_seedLimit_eq : p_2_0_0_0_0.seedLimit = 979837444 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_2_0_0_0_0.cutWeight 0) p_2_0_0_0_0.history p_2_0_0_0_0_seedTab p_2_0_0_0_0_seedRun]; decide +kernel
private def p_2_0_0_0_0_pointTab (i : ℕ) : Mass := ML128.getD i (fun _ => 0)
private theorem p_2_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_2_0_0_0_0.cutWeight 2) i k = p_2_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_2_0_0_0_0.cutWeight 2) p_2_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_2_0_0_0_0_pointLimit_eq : p_2_0_0_0_0.pointLimit = 308337308916 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_2_0_0_0_0.cutWeight 2) (fun _ => p_2_0_0_0_0.initialMass) p_2_0_0_0_0_pointTab p_2_0_0_0_0_pointRun]; decide +kernel
theorem p_2_0_0_0_0_valid : p_2_0_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_2_0_0_0_0 W26 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_2_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_2_0_0_0_0

section Prof_p_2_2_0_0_0
def p_2_2_0_0_0 : Profile := ⟨HS73, ML129, [], [], ![0, 0, 0, 0], 0, 0, 257, 6038⟩
private def p_2_2_0_0_0_seedTab (i : ℕ) : Mass := ML130.getD i (fun _ => 0)
private theorem p_2_2_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_2_2_0_0_0.cutWeight 0) i k = p_2_2_0_0_0_seedTab i k := running_eq_table_fast 25 (p_2_2_0_0_0.cutWeight 0) p_2_2_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_2_2_0_0_0_seedLimit_eq : p_2_2_0_0_0.seedLimit = 934933060 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_2_2_0_0_0.cutWeight 0) p_2_2_0_0_0.history p_2_2_0_0_0_seedTab p_2_2_0_0_0_seedRun]; decide +kernel
private def p_2_2_0_0_0_pointTab (i : ℕ) : Mass := ML131.getD i (fun _ => 0)
private theorem p_2_2_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_2_2_0_0_0.cutWeight 2) i k = p_2_2_0_0_0_pointTab i k := running_eq_table_fast 25 (p_2_2_0_0_0.cutWeight 2) p_2_2_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_2_2_0_0_0_pointLimit_eq : p_2_2_0_0_0.pointLimit = 308337308916 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_2_2_0_0_0.cutWeight 2) (fun _ => p_2_2_0_0_0.initialMass) p_2_2_0_0_0_pointTab p_2_2_0_0_0_pointRun]; decide +kernel
theorem p_2_2_0_0_0_valid : p_2_2_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_2_2_0_0_0 W26 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_2_2_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_2_2_0_0_0

section Prof_p_2_2_2_0_0
def p_2_2_2_0_0 : Profile := ⟨HS74, ML132, [], [], ![0, 0, 0, 0], 0, 0, 257, 6038⟩
private def p_2_2_2_0_0_seedTab (i : ℕ) : Mass := ML133.getD i (fun _ => 0)
private theorem p_2_2_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_2_2_2_0_0.cutWeight 0) i k = p_2_2_2_0_0_seedTab i k := running_eq_table_fast 25 (p_2_2_2_0_0.cutWeight 0) p_2_2_2_0_0_seedTab (by decide) (by decide +kernel)
theorem p_2_2_2_0_0_seedLimit_eq : p_2_2_2_0_0.seedLimit = 907397632 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_2_2_2_0_0.cutWeight 0) p_2_2_2_0_0.history p_2_2_2_0_0_seedTab p_2_2_2_0_0_seedRun]; decide +kernel
private def p_2_2_2_0_0_pointTab (i : ℕ) : Mass := ML134.getD i (fun _ => 0)
private theorem p_2_2_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_2_2_2_0_0.cutWeight 2) i k = p_2_2_2_0_0_pointTab i k := running_eq_table_fast 25 (p_2_2_2_0_0.cutWeight 2) p_2_2_2_0_0_pointTab (by decide) (by decide +kernel)
theorem p_2_2_2_0_0_pointLimit_eq : p_2_2_2_0_0.pointLimit = 308337308916 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_2_2_2_0_0.cutWeight 2) (fun _ => p_2_2_2_0_0.initialMass) p_2_2_2_0_0_pointTab p_2_2_2_0_0_pointRun]; decide +kernel
theorem p_2_2_2_0_0_valid : p_2_2_2_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_2_2_2_0_0 W26 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_2_2_2_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_2_2_2_0_0

section Prof_p_30_12_12_0_0
def p_30_12_12_0_0 : Profile := ⟨HS75, ML135, [], [], ![0, 0, 0, 0], 0, 0, 257, 5462⟩
private def p_30_12_12_0_0_seedTab (i : ℕ) : Mass := ML136.getD i (fun _ => 0)
private theorem p_30_12_12_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_30_12_12_0_0.cutWeight 0) i k = p_30_12_12_0_0_seedTab i k := running_eq_table_fast 25 (p_30_12_12_0_0.cutWeight 0) p_30_12_12_0_0_seedTab (by decide) (by decide +kernel)
theorem p_30_12_12_0_0_seedLimit_eq : p_30_12_12_0_0.seedLimit = (46329374706072 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_30_12_12_0_0.cutWeight 0) p_30_12_12_0_0.history p_30_12_12_0_0_seedTab p_30_12_12_0_0_seedRun]; decide +kernel
private def p_30_12_12_0_0_pointTab (i : ℕ) : Mass := ML137.getD i (fun _ => 0)
private theorem p_30_12_12_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_30_12_12_0_0.cutWeight 2) i k = p_30_12_12_0_0_pointTab i k := running_eq_table_fast 25 (p_30_12_12_0_0.cutWeight 2) p_30_12_12_0_0_pointTab (by decide) (by decide +kernel)
theorem p_30_12_12_0_0_pointLimit_eq : p_30_12_12_0_0.pointLimit = 297344757696 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_30_12_12_0_0.cutWeight 2) (fun _ => p_30_12_12_0_0.initialMass) p_30_12_12_0_0_pointTab p_30_12_12_0_0_pointRun]; decide +kernel
theorem p_30_12_12_0_0_valid : p_30_12_12_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_30_12_12_0_0 W27 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_30_12_12_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_30_12_12_0_0

section Prof_p_30_28_28_0_0
def p_30_28_28_0_0 : Profile := ⟨HS76, ML138, [], [], ![0, 0, 0, 0], 0, 0, 257, 4539⟩
private def p_30_28_28_0_0_seedTab (i : ℕ) : Mass := ML139.getD i (fun _ => 0)
private theorem p_30_28_28_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_30_28_28_0_0.cutWeight 0) i k = p_30_28_28_0_0_seedTab i k := running_eq_table_fast 25 (p_30_28_28_0_0.cutWeight 0) p_30_28_28_0_0_seedTab (by decide) (by decide +kernel)
theorem p_30_28_28_0_0_seedLimit_eq : p_30_28_28_0_0.seedLimit = (46181794919108 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_30_28_28_0_0.cutWeight 0) p_30_28_28_0_0.history p_30_28_28_0_0_seedTab p_30_28_28_0_0_seedRun]; decide +kernel
private def p_30_28_28_0_0_pointTab (i : ℕ) : Mass := ML140.getD i (fun _ => 0)
private theorem p_30_28_28_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_30_28_28_0_0.cutWeight 2) i k = p_30_28_28_0_0_pointTab i k := running_eq_table_fast 25 (p_30_28_28_0_0.cutWeight 2) p_30_28_28_0_0_pointTab (by decide) (by decide +kernel)
theorem p_30_28_28_0_0_pointLimit_eq : p_30_28_28_0_0.pointLimit = 297344757696 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_30_28_28_0_0.cutWeight 2) (fun _ => p_30_28_28_0_0.initialMass) p_30_28_28_0_0_pointTab p_30_28_28_0_0_pointRun]; decide +kernel
theorem p_30_28_28_0_0_valid : p_30_28_28_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_30_28_28_0_0 W28 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_30_28_28_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_30_28_28_0_0

section Prof_p_30_30_28_0_0
def p_30_30_28_0_0 : Profile := ⟨HS77, ML141, [], [], ![0, 0, 0, 0], 0, 0, 257, 4539⟩
private def p_30_30_28_0_0_seedTab (i : ℕ) : Mass := ML142.getD i (fun _ => 0)
private theorem p_30_30_28_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_30_30_28_0_0.cutWeight 0) i k = p_30_30_28_0_0_seedTab i k := running_eq_table_fast 25 (p_30_30_28_0_0.cutWeight 0) p_30_30_28_0_0_seedTab (by decide) (by decide +kernel)
theorem p_30_30_28_0_0_seedLimit_eq : p_30_30_28_0_0.seedLimit = (43865731055792 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_30_30_28_0_0.cutWeight 0) p_30_30_28_0_0.history p_30_30_28_0_0_seedTab p_30_30_28_0_0_seedRun]; decide +kernel
private def p_30_30_28_0_0_pointTab (i : ℕ) : Mass := ML143.getD i (fun _ => 0)
private theorem p_30_30_28_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_30_30_28_0_0.cutWeight 2) i k = p_30_30_28_0_0_pointTab i k := running_eq_table_fast 25 (p_30_30_28_0_0.cutWeight 2) p_30_30_28_0_0_pointTab (by decide) (by decide +kernel)
theorem p_30_30_28_0_0_pointLimit_eq : p_30_30_28_0_0.pointLimit = 297344757696 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_30_30_28_0_0.cutWeight 2) (fun _ => p_30_30_28_0_0.initialMass) p_30_30_28_0_0_pointTab p_30_30_28_0_0_pointRun]; decide +kernel
theorem p_30_30_28_0_0_valid : p_30_30_28_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_30_30_28_0_0 W28 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_30_30_28_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_30_30_28_0_0

section Prof_p_30_30_30_0_0
def p_30_30_30_0_0 : Profile := ⟨HS78, ML144, [], [], ![0, 0, 0, 0], 0, 0, 257, 4539⟩
private def p_30_30_30_0_0_seedTab (i : ℕ) : Mass := ML145.getD i (fun _ => 0)
private theorem p_30_30_30_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_30_30_30_0_0.cutWeight 0) i k = p_30_30_30_0_0_seedTab i k := running_eq_table_fast 25 (p_30_30_30_0_0.cutWeight 0) p_30_30_30_0_0_seedTab (by decide) (by decide +kernel)
theorem p_30_30_30_0_0_seedLimit_eq : p_30_30_30_0_0.seedLimit = (42329101648304 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_30_30_30_0_0.cutWeight 0) p_30_30_30_0_0.history p_30_30_30_0_0_seedTab p_30_30_30_0_0_seedRun]; decide +kernel
private def p_30_30_30_0_0_pointTab (i : ℕ) : Mass := ML146.getD i (fun _ => 0)
private theorem p_30_30_30_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_30_30_30_0_0.cutWeight 2) i k = p_30_30_30_0_0_pointTab i k := running_eq_table_fast 25 (p_30_30_30_0_0.cutWeight 2) p_30_30_30_0_0_pointTab (by decide) (by decide +kernel)
theorem p_30_30_30_0_0_pointLimit_eq : p_30_30_30_0_0.pointLimit = 297344757696 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_30_30_30_0_0.cutWeight 2) (fun _ => p_30_30_30_0_0.initialMass) p_30_30_30_0_0_pointTab p_30_30_30_0_0_pointRun]; decide +kernel
theorem p_30_30_30_0_0_valid : p_30_30_30_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_30_30_30_0_0 W28 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_30_30_30_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_30_30_30_0_0

section Prof_p_31_12_12_0_0
def p_31_12_12_0_0 : Profile := ⟨HS79, ML147, [], [], ![0, 0, 0, 0], 0, 0, 257, 5462⟩
private def p_31_12_12_0_0_seedTab (i : ℕ) : Mass := ML136.getD i (fun _ => 0)
private theorem p_31_12_12_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_12_12_0_0.cutWeight 0) i k = p_31_12_12_0_0_seedTab i k := running_eq_table_fast 25 (p_31_12_12_0_0.cutWeight 0) p_31_12_12_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_12_12_0_0_seedLimit_eq : p_31_12_12_0_0.seedLimit = (46057378879572 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_12_12_0_0.cutWeight 0) p_31_12_12_0_0.history p_31_12_12_0_0_seedTab p_31_12_12_0_0_seedRun]; decide +kernel
private def p_31_12_12_0_0_pointTab (i : ℕ) : Mass := ML137.getD i (fun _ => 0)
private theorem p_31_12_12_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_12_12_0_0.cutWeight 2) i k = p_31_12_12_0_0_pointTab i k := running_eq_table_fast 25 (p_31_12_12_0_0.cutWeight 2) p_31_12_12_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_12_12_0_0_pointLimit_eq : p_31_12_12_0_0.pointLimit = 288151255104 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_12_12_0_0.cutWeight 2) (fun _ => p_31_12_12_0_0.initialMass) p_31_12_12_0_0_pointTab p_31_12_12_0_0_pointRun]; decide +kernel
theorem p_31_12_12_0_0_valid : p_31_12_12_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_31_12_12_0_0 W27 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_12_12_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_12_12_0_0

section Prof_p_31_31_28_0_0
def p_31_31_28_0_0 : Profile := ⟨HS80, ML148, [], [], ![0, 0, 0, 0], 0, 0, 257, 4539⟩
private def p_31_31_28_0_0_seedTab (i : ℕ) : Mass := ML142.getD i (fun _ => 0)
private theorem p_31_31_28_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_28_0_0.cutWeight 0) i k = p_31_31_28_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_28_0_0.cutWeight 0) p_31_31_28_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_28_0_0_seedLimit_eq : p_31_31_28_0_0.seedLimit = (43312541476292 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_28_0_0.cutWeight 0) p_31_31_28_0_0.history p_31_31_28_0_0_seedTab p_31_31_28_0_0_seedRun]; decide +kernel
private def p_31_31_28_0_0_pointTab (i : ℕ) : Mass := ML143.getD i (fun _ => 0)
private theorem p_31_31_28_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_28_0_0.cutWeight 2) i k = p_31_31_28_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_28_0_0.cutWeight 2) p_31_31_28_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_28_0_0_pointLimit_eq : p_31_31_28_0_0.pointLimit = 278646861120 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_28_0_0.cutWeight 2) (fun _ => p_31_31_28_0_0.initialMass) p_31_31_28_0_0_pointTab p_31_31_28_0_0_pointRun]; decide +kernel
theorem p_31_31_28_0_0_valid : p_31_31_28_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_31_31_28_0_0 W28 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_31_28_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_31_28_0_0

section Prof_p_31_31_29_0_0
def p_31_31_29_0_0 : Profile := ⟨HS81, ML149, [], [], ![0, 0, 0, 0], 0, 0, 257, 4539⟩
private def p_31_31_29_0_0_seedTab (i : ℕ) : Mass := ML142.getD i (fun _ => 0)
private theorem p_31_31_29_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_29_0_0.cutWeight 0) i k = p_31_31_29_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_29_0_0.cutWeight 0) p_31_31_29_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_29_0_0_seedLimit_eq : p_31_31_29_0_0.seedLimit = (43196910400292 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_29_0_0.cutWeight 0) p_31_31_29_0_0.history p_31_31_29_0_0_seedTab p_31_31_29_0_0_seedRun]; decide +kernel
private def p_31_31_29_0_0_pointTab (i : ℕ) : Mass := ML143.getD i (fun _ => 0)
private theorem p_31_31_29_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_29_0_0.cutWeight 2) i k = p_31_31_29_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_29_0_0.cutWeight 2) p_31_31_29_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_29_0_0_pointLimit_eq : p_31_31_29_0_0.pointLimit = 274738512192 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_29_0_0.cutWeight 2) (fun _ => p_31_31_29_0_0.initialMass) p_31_31_29_0_0_pointTab p_31_31_29_0_0_pointRun]; decide +kernel
theorem p_31_31_29_0_0_valid : p_31_31_29_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_31_31_29_0_0 W28 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_31_29_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_31_29_0_0

section Prof_p_31_31_30_0_0
def p_31_31_30_0_0 : Profile := ⟨HS82, ML150, [], [], ![0, 0, 0, 0], 0, 0, 257, 4539⟩
private def p_31_31_30_0_0_seedTab (i : ℕ) : Mass := ML145.getD i (fun _ => 0)
private theorem p_31_31_30_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_30_0_0.cutWeight 0) i k = p_31_31_30_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_30_0_0.cutWeight 0) p_31_31_30_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_30_0_0_seedLimit_eq : p_31_31_30_0_0.seedLimit = (41775912068804 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_30_0_0.cutWeight 0) p_31_31_30_0_0.history p_31_31_30_0_0_seedTab p_31_31_30_0_0_seedRun]; decide +kernel
private def p_31_31_30_0_0_pointTab (i : ℕ) : Mass := ML146.getD i (fun _ => 0)
private theorem p_31_31_30_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_30_0_0.cutWeight 2) i k = p_31_31_30_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_30_0_0.cutWeight 2) p_31_31_30_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_30_0_0_pointLimit_eq : p_31_31_30_0_0.pointLimit = 278646861120 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_30_0_0.cutWeight 2) (fun _ => p_31_31_30_0_0.initialMass) p_31_31_30_0_0_pointTab p_31_31_30_0_0_pointRun]; decide +kernel
theorem p_31_31_30_0_0_valid : p_31_31_30_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_31_31_30_0_0 W28 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_31_30_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_31_30_0_0

section Prof_p_31_31_31_0_0
def p_31_31_31_0_0 : Profile := ⟨HS83, ML151, [], [], ![0, 0, 0, 0], 0, 0, 257, 4539⟩
private def p_31_31_31_0_0_seedTab (i : ℕ) : Mass := ML145.getD i (fun _ => 0)
private theorem p_31_31_31_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_31_0_0.cutWeight 0) i k = p_31_31_31_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_31_0_0.cutWeight 0) p_31_31_31_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_31_0_0_seedLimit_eq : p_31_31_31_0_0.seedLimit = (41660280992804 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_31_0_0.cutWeight 0) p_31_31_31_0_0.history p_31_31_31_0_0_seedTab p_31_31_31_0_0_seedRun]; decide +kernel
private def p_31_31_31_0_0_pointTab (i : ℕ) : Mass := ML146.getD i (fun _ => 0)
private theorem p_31_31_31_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_31_0_0.cutWeight 2) i k = p_31_31_31_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_31_0_0.cutWeight 2) p_31_31_31_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_31_0_0_pointLimit_eq : p_31_31_31_0_0.pointLimit = 274738512192 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_31_0_0.cutWeight 2) (fun _ => p_31_31_31_0_0.initialMass) p_31_31_31_0_0_pointTab p_31_31_31_0_0_pointRun]; decide +kernel
theorem p_31_31_31_0_0_valid : p_31_31_31_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_31_31_31_0_0 W28 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_31_31_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_31_31_0_0

section Prof_p_3_0_0_0_0
def p_3_0_0_0_0 : Profile := ⟨HS84, ML152, [], [], ![0, 0, 0, 0], 0, 0, 257, 6038⟩
private def p_3_0_0_0_0_seedTab (i : ℕ) : Mass := ML127.getD i (fun _ => 0)
private theorem p_3_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_3_0_0_0_0.cutWeight 0) i k = p_3_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_3_0_0_0_0.cutWeight 0) p_3_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_3_0_0_0_0_seedLimit_eq : p_3_0_0_0_0.seedLimit = 974558944 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_3_0_0_0_0.cutWeight 0) p_3_0_0_0_0.history p_3_0_0_0_0_seedTab p_3_0_0_0_0_seedRun]; decide +kernel
private def p_3_0_0_0_0_pointTab (i : ℕ) : Mass := ML128.getD i (fun _ => 0)
private theorem p_3_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_3_0_0_0_0.cutWeight 2) i k = p_3_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_3_0_0_0_0.cutWeight 2) p_3_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_3_0_0_0_0_pointLimit_eq : p_3_0_0_0_0.pointLimit = 298851166284 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_3_0_0_0_0.cutWeight 2) (fun _ => p_3_0_0_0_0.initialMass) p_3_0_0_0_0_pointTab p_3_0_0_0_0_pointRun]; decide +kernel
theorem p_3_0_0_0_0_valid : p_3_0_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_3_0_0_0_0 W26 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_3_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_3_0_0_0_0

section Prof_p_3_1_0_0_0
def p_3_1_0_0_0 : Profile := ⟨HS85, ML153, [], [], ![0, 0, 0, 0], 0, 0, 257, 6038⟩
private def p_3_1_0_0_0_seedTab (i : ℕ) : Mass := ML127.getD i (fun _ => 0)
private theorem p_3_1_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_3_1_0_0_0.cutWeight 0) i k = p_3_1_0_0_0_seedTab i k := running_eq_table_fast 25 (p_3_1_0_0_0.cutWeight 0) p_3_1_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_3_1_0_0_0_seedLimit_eq : p_3_1_0_0_0.seedLimit = 969101944 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_3_1_0_0_0.cutWeight 0) p_3_1_0_0_0.history p_3_1_0_0_0_seedTab p_3_1_0_0_0_seedRun]; decide +kernel
private def p_3_1_0_0_0_pointTab (i : ℕ) : Mass := ML128.getD i (fun _ => 0)
private theorem p_3_1_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_3_1_0_0_0.cutWeight 2) i k = p_3_1_0_0_0_pointTab i k := running_eq_table_fast 25 (p_3_1_0_0_0.cutWeight 2) p_3_1_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_3_1_0_0_0_pointLimit_eq : p_3_1_0_0_0.pointLimit = 289044236220 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_3_1_0_0_0.cutWeight 2) (fun _ => p_3_1_0_0_0.initialMass) p_3_1_0_0_0_pointTab p_3_1_0_0_0_pointRun]; decide +kernel
theorem p_3_1_0_0_0_valid : p_3_1_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_3_1_0_0_0 W26 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_3_1_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_3_1_0_0_0

section Prof_p_3_1_1_0_0
def p_3_1_1_0_0 : Profile := ⟨HS86, ML154, [], [], ![0, 0, 0, 0], 0, 0, 257, 6038⟩
private def p_3_1_1_0_0_seedTab (i : ℕ) : Mass := ML127.getD i (fun _ => 0)
private theorem p_3_1_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_3_1_1_0_0.cutWeight 0) i k = p_3_1_1_0_0_seedTab i k := running_eq_table_fast 25 (p_3_1_1_0_0.cutWeight 0) p_3_1_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_3_1_1_0_0_seedLimit_eq : p_3_1_1_0_0.seedLimit = 966857944 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_3_1_1_0_0.cutWeight 0) p_3_1_1_0_0.history p_3_1_1_0_0_seedTab p_3_1_1_0_0_seedRun]; decide +kernel
private def p_3_1_1_0_0_pointTab (i : ℕ) : Mass := ML128.getD i (fun _ => 0)
private theorem p_3_1_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_3_1_1_0_0.cutWeight 2) i k = p_3_1_1_0_0_pointTab i k := running_eq_table_fast 25 (p_3_1_1_0_0.cutWeight 2) p_3_1_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_3_1_1_0_0_pointLimit_eq : p_3_1_1_0_0.pointLimit = 285011479932 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_3_1_1_0_0.cutWeight 2) (fun _ => p_3_1_1_0_0.initialMass) p_3_1_1_0_0_pointTab p_3_1_1_0_0_pointRun]; decide +kernel
theorem p_3_1_1_0_0_valid : p_3_1_1_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_3_1_1_0_0 W26 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_3_1_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_3_1_1_0_0

section Prof_p_3_2_0_0_0
def p_3_2_0_0_0 : Profile := ⟨HS87, ML155, [], [], ![0, 0, 0, 0], 0, 0, 257, 6038⟩
private def p_3_2_0_0_0_seedTab (i : ℕ) : Mass := ML130.getD i (fun _ => 0)
private theorem p_3_2_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_3_2_0_0_0.cutWeight 0) i k = p_3_2_0_0_0_seedTab i k := running_eq_table_fast 25 (p_3_2_0_0_0.cutWeight 0) p_3_2_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_3_2_0_0_0_seedLimit_eq : p_3_2_0_0_0.seedLimit = 929654560 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_3_2_0_0_0.cutWeight 0) p_3_2_0_0_0.history p_3_2_0_0_0_seedTab p_3_2_0_0_0_seedRun]; decide +kernel
private def p_3_2_0_0_0_pointTab (i : ℕ) : Mass := ML131.getD i (fun _ => 0)
private theorem p_3_2_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_3_2_0_0_0.cutWeight 2) i k = p_3_2_0_0_0_pointTab i k := running_eq_table_fast 25 (p_3_2_0_0_0.cutWeight 2) p_3_2_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_3_2_0_0_0_pointLimit_eq : p_3_2_0_0_0.pointLimit = 298851166284 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_3_2_0_0_0.cutWeight 2) (fun _ => p_3_2_0_0_0.initialMass) p_3_2_0_0_0_pointTab p_3_2_0_0_0_pointRun]; decide +kernel
theorem p_3_2_0_0_0_valid : p_3_2_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_3_2_0_0_0 W26 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_3_2_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_3_2_0_0_0

section Prof_p_3_2_2_0_0
def p_3_2_2_0_0 : Profile := ⟨HS88, ML156, [], [], ![0, 0, 0, 0], 0, 0, 257, 6038⟩
private def p_3_2_2_0_0_seedTab (i : ℕ) : Mass := ML133.getD i (fun _ => 0)
private theorem p_3_2_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_3_2_2_0_0.cutWeight 0) i k = p_3_2_2_0_0_seedTab i k := running_eq_table_fast 25 (p_3_2_2_0_0.cutWeight 0) p_3_2_2_0_0_seedTab (by decide) (by decide +kernel)
theorem p_3_2_2_0_0_seedLimit_eq : p_3_2_2_0_0.seedLimit = 902119132 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_3_2_2_0_0.cutWeight 0) p_3_2_2_0_0.history p_3_2_2_0_0_seedTab p_3_2_2_0_0_seedRun]; decide +kernel
private def p_3_2_2_0_0_pointTab (i : ℕ) : Mass := ML134.getD i (fun _ => 0)
private theorem p_3_2_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_3_2_2_0_0.cutWeight 2) i k = p_3_2_2_0_0_pointTab i k := running_eq_table_fast 25 (p_3_2_2_0_0.cutWeight 2) p_3_2_2_0_0_pointTab (by decide) (by decide +kernel)
theorem p_3_2_2_0_0_pointLimit_eq : p_3_2_2_0_0.pointLimit = 298851166284 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_3_2_2_0_0.cutWeight 2) (fun _ => p_3_2_2_0_0.initialMass) p_3_2_2_0_0_pointTab p_3_2_2_0_0_pointRun]; decide +kernel
theorem p_3_2_2_0_0_valid : p_3_2_2_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_3_2_2_0_0 W26 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_3_2_2_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_3_2_2_0_0

section Prof_p_3_3_0_0_0
def p_3_3_0_0_0 : Profile := ⟨HS89, ML157, [], [], ![0, 0, 0, 0], 0, 0, 257, 6038⟩
private def p_3_3_0_0_0_seedTab (i : ℕ) : Mass := ML130.getD i (fun _ => 0)
private theorem p_3_3_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_3_3_0_0_0.cutWeight 0) i k = p_3_3_0_0_0_seedTab i k := running_eq_table_fast 25 (p_3_3_0_0_0.cutWeight 0) p_3_3_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_3_3_0_0_0_seedLimit_eq : p_3_3_0_0_0.seedLimit = 924197560 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_3_3_0_0_0.cutWeight 0) p_3_3_0_0_0.history p_3_3_0_0_0_seedTab p_3_3_0_0_0_seedRun]; decide +kernel
private def p_3_3_0_0_0_pointTab (i : ℕ) : Mass := ML131.getD i (fun _ => 0)
private theorem p_3_3_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_3_3_0_0_0.cutWeight 2) i k = p_3_3_0_0_0_pointTab i k := running_eq_table_fast 25 (p_3_3_0_0_0.cutWeight 2) p_3_3_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_3_3_0_0_0_pointLimit_eq : p_3_3_0_0_0.pointLimit = 289044236220 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_3_3_0_0_0.cutWeight 2) (fun _ => p_3_3_0_0_0.initialMass) p_3_3_0_0_0_pointTab p_3_3_0_0_0_pointRun]; decide +kernel
theorem p_3_3_0_0_0_valid : p_3_3_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_3_3_0_0_0 W26 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_3_3_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_3_3_0_0_0

section Prof_p_3_3_1_0_0
def p_3_3_1_0_0 : Profile := ⟨HS90, ML158, [], [], ![0, 0, 0, 0], 0, 0, 257, 6038⟩
private def p_3_3_1_0_0_seedTab (i : ℕ) : Mass := ML130.getD i (fun _ => 0)
private theorem p_3_3_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_3_3_1_0_0.cutWeight 0) i k = p_3_3_1_0_0_seedTab i k := running_eq_table_fast 25 (p_3_3_1_0_0.cutWeight 0) p_3_3_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_3_3_1_0_0_seedLimit_eq : p_3_3_1_0_0.seedLimit = 921953560 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_3_3_1_0_0.cutWeight 0) p_3_3_1_0_0.history p_3_3_1_0_0_seedTab p_3_3_1_0_0_seedRun]; decide +kernel
private def p_3_3_1_0_0_pointTab (i : ℕ) : Mass := ML131.getD i (fun _ => 0)
private theorem p_3_3_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_3_3_1_0_0.cutWeight 2) i k = p_3_3_1_0_0_pointTab i k := running_eq_table_fast 25 (p_3_3_1_0_0.cutWeight 2) p_3_3_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_3_3_1_0_0_pointLimit_eq : p_3_3_1_0_0.pointLimit = 285011479932 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_3_3_1_0_0.cutWeight 2) (fun _ => p_3_3_1_0_0.initialMass) p_3_3_1_0_0_pointTab p_3_3_1_0_0_pointRun]; decide +kernel
theorem p_3_3_1_0_0_valid : p_3_3_1_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_3_3_1_0_0 W26 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_3_3_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_3_3_1_0_0

section Prof_p_3_3_2_0_0
def p_3_3_2_0_0 : Profile := ⟨HS91, ML159, [], [], ![0, 0, 0, 0], 0, 0, 257, 6038⟩
private def p_3_3_2_0_0_seedTab (i : ℕ) : Mass := ML133.getD i (fun _ => 0)
private theorem p_3_3_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_3_3_2_0_0.cutWeight 0) i k = p_3_3_2_0_0_seedTab i k := running_eq_table_fast 25 (p_3_3_2_0_0.cutWeight 0) p_3_3_2_0_0_seedTab (by decide) (by decide +kernel)
theorem p_3_3_2_0_0_seedLimit_eq : p_3_3_2_0_0.seedLimit = 896662132 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_3_3_2_0_0.cutWeight 0) p_3_3_2_0_0.history p_3_3_2_0_0_seedTab p_3_3_2_0_0_seedRun]; decide +kernel
private def p_3_3_2_0_0_pointTab (i : ℕ) : Mass := ML134.getD i (fun _ => 0)
private theorem p_3_3_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_3_3_2_0_0.cutWeight 2) i k = p_3_3_2_0_0_pointTab i k := running_eq_table_fast 25 (p_3_3_2_0_0.cutWeight 2) p_3_3_2_0_0_pointTab (by decide) (by decide +kernel)
theorem p_3_3_2_0_0_pointLimit_eq : p_3_3_2_0_0.pointLimit = 289044236220 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_3_3_2_0_0.cutWeight 2) (fun _ => p_3_3_2_0_0.initialMass) p_3_3_2_0_0_pointTab p_3_3_2_0_0_pointRun]; decide +kernel
theorem p_3_3_2_0_0_valid : p_3_3_2_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_3_3_2_0_0 W26 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_3_3_2_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_3_3_2_0_0

section Prof_p_3_3_3_0_0
def p_3_3_3_0_0 : Profile := ⟨HS92, ML160, [], [], ![0, 0, 0, 0], 0, 0, 257, 6038⟩
private def p_3_3_3_0_0_seedTab (i : ℕ) : Mass := ML133.getD i (fun _ => 0)
private theorem p_3_3_3_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_3_3_3_0_0.cutWeight 0) i k = p_3_3_3_0_0_seedTab i k := running_eq_table_fast 25 (p_3_3_3_0_0.cutWeight 0) p_3_3_3_0_0_seedTab (by decide) (by decide +kernel)
theorem p_3_3_3_0_0_seedLimit_eq : p_3_3_3_0_0.seedLimit = 894418132 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_3_3_3_0_0.cutWeight 0) p_3_3_3_0_0.history p_3_3_3_0_0_seedTab p_3_3_3_0_0_seedRun]; decide +kernel
private def p_3_3_3_0_0_pointTab (i : ℕ) : Mass := ML134.getD i (fun _ => 0)
private theorem p_3_3_3_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_3_3_3_0_0.cutWeight 2) i k = p_3_3_3_0_0_pointTab i k := running_eq_table_fast 25 (p_3_3_3_0_0.cutWeight 2) p_3_3_3_0_0_pointTab (by decide) (by decide +kernel)
theorem p_3_3_3_0_0_pointLimit_eq : p_3_3_3_0_0.pointLimit = 285011479932 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_3_3_3_0_0.cutWeight 2) (fun _ => p_3_3_3_0_0.initialMass) p_3_3_3_0_0_pointTab p_3_3_3_0_0_pointRun]; decide +kernel
theorem p_3_3_3_0_0_valid : p_3_3_3_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_3_3_3_0_0 W26 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_3_3_3_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_3_3_3_0_0

section Prof_pk1_18_0_0_0
def pk1_18_0_0_0 : Profile := ⟨HS93, ML161, [], [], ![0, 0, 0, 0], 0, 0, 257, 5462⟩
private def pk1_18_0_0_0_seedTab (i : ℕ) : Mass := ML54.getD i (fun _ => 0)
private theorem pk1_18_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_0_0_0.cutWeight 0) i k = pk1_18_0_0_0_seedTab i k := running_eq_table_fast 25 (pk1_18_0_0_0.cutWeight 0) pk1_18_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_18_0_0_0_seedLimit_eq : pk1_18_0_0_0.seedLimit = (50311181203494 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_18_0_0_0.cutWeight 0) pk1_18_0_0_0.history pk1_18_0_0_0_seedTab pk1_18_0_0_0_seedRun]; decide +kernel
private def pk1_18_0_0_0_pointTab (i : ℕ) : Mass := ML55.getD i (fun _ => 0)
private theorem pk1_18_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_0_0_0.cutWeight 2) i k = pk1_18_0_0_0_pointTab i k := running_eq_table_fast 25 (pk1_18_0_0_0.cutWeight 2) pk1_18_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_18_0_0_0_pointLimit_eq : pk1_18_0_0_0.pointLimit = 299565410496 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_18_0_0_0.cutWeight 2) (fun _ => pk1_18_0_0_0.initialMass) pk1_18_0_0_0_pointTab pk1_18_0_0_0_pointRun]; decide +kernel
theorem pk1_18_0_0_0_valid : pk1_18_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_18_0_0_0 W14 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_18_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_18_0_0_0

section Prof_pk1_18_16_16_0
def pk1_18_16_16_0 : Profile := ⟨HS94, ML162, [], [], ![0, 0, 0, 0], 0, 0, 257, 4539⟩
private def pk1_18_16_16_0_seedTab (i : ℕ) : Mass := ML39.getD i (fun _ => 0)
private theorem pk1_18_16_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_16_16_0.cutWeight 0) i k = pk1_18_16_16_0_seedTab i k := running_eq_table_fast 25 (pk1_18_16_16_0.cutWeight 0) pk1_18_16_16_0_seedTab (by decide) (by decide +kernel)
theorem pk1_18_16_16_0_seedLimit_eq : pk1_18_16_16_0.seedLimit = (49977300584306 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_18_16_16_0.cutWeight 0) pk1_18_16_16_0.history pk1_18_16_16_0_seedTab pk1_18_16_16_0_seedRun]; decide +kernel
private def pk1_18_16_16_0_pointTab (i : ℕ) : Mass := ML40.getD i (fun _ => 0)
private theorem pk1_18_16_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_16_16_0.cutWeight 2) i k = pk1_18_16_16_0_pointTab i k := running_eq_table_fast 25 (pk1_18_16_16_0.cutWeight 2) pk1_18_16_16_0_pointTab (by decide) (by decide +kernel)
theorem pk1_18_16_16_0_pointLimit_eq : pk1_18_16_16_0.pointLimit = 299565410496 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_18_16_16_0.cutWeight 2) (fun _ => pk1_18_16_16_0.initialMass) pk1_18_16_16_0_pointTab pk1_18_16_16_0_pointRun]; decide +kernel
theorem pk1_18_16_16_0_valid : pk1_18_16_16_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_18_16_16_0 W13 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_18_16_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_18_16_16_0

section Prof_pk1_18_18_16_0
def pk1_18_18_16_0 : Profile := ⟨HS95, ML163, [], [], ![0, 0, 0, 0], 0, 0, 257, 4539⟩
private def pk1_18_18_16_0_seedTab (i : ℕ) : Mass := ML64.getD i (fun _ => 0)
private theorem pk1_18_18_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_18_16_0.cutWeight 0) i k = pk1_18_18_16_0_seedTab i k := running_eq_table_fast 25 (pk1_18_18_16_0.cutWeight 0) pk1_18_18_16_0_seedTab (by decide) (by decide +kernel)
theorem pk1_18_18_16_0_seedLimit_eq : pk1_18_18_16_0.seedLimit = (47597723106170 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_18_18_16_0.cutWeight 0) pk1_18_18_16_0.history pk1_18_18_16_0_seedTab pk1_18_18_16_0_seedRun]; decide +kernel
private def pk1_18_18_16_0_pointTab (i : ℕ) : Mass := ML65.getD i (fun _ => 0)
private theorem pk1_18_18_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_18_16_0.cutWeight 2) i k = pk1_18_18_16_0_pointTab i k := running_eq_table_fast 25 (pk1_18_18_16_0.cutWeight 2) pk1_18_18_16_0_pointTab (by decide) (by decide +kernel)
theorem pk1_18_18_16_0_pointLimit_eq : pk1_18_18_16_0.pointLimit = 297344757696 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_18_18_16_0.cutWeight 2) (fun _ => pk1_18_18_16_0.initialMass) pk1_18_18_16_0_pointTab pk1_18_18_16_0_pointRun]; decide +kernel
theorem pk1_18_18_16_0_valid : pk1_18_18_16_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_18_18_16_0 W13 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_18_18_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_18_18_16_0

section Prof_pk1_18_18_18_0
def pk1_18_18_18_0 : Profile := ⟨HS96, ML44, [], [], ![0, 0, 0, 0], 0, 0, 257, 4539⟩
private def pk1_18_18_18_0_seedTab (i : ℕ) : Mass := ML45.getD i (fun _ => 0)
private theorem pk1_18_18_18_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_18_18_0.cutWeight 0) i k = pk1_18_18_18_0_seedTab i k := running_eq_table_fast 25 (pk1_18_18_18_0.cutWeight 0) pk1_18_18_18_0_seedTab (by decide) (by decide +kernel)
theorem pk1_18_18_18_0_seedLimit_eq : pk1_18_18_18_0.seedLimit = (46178850036758 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_18_18_18_0.cutWeight 0) pk1_18_18_18_0.history pk1_18_18_18_0_seedTab pk1_18_18_18_0_seedRun]; decide +kernel
private def pk1_18_18_18_0_pointTab (i : ℕ) : Mass := ML46.getD i (fun _ => 0)
private theorem pk1_18_18_18_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_18_18_0.cutWeight 2) i k = pk1_18_18_18_0_pointTab i k := running_eq_table_fast 25 (pk1_18_18_18_0.cutWeight 2) pk1_18_18_18_0_pointTab (by decide) (by decide +kernel)
theorem pk1_18_18_18_0_pointLimit_eq : pk1_18_18_18_0.pointLimit = 297344757696 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_18_18_18_0.cutWeight 2) (fun _ => pk1_18_18_18_0.initialMass) pk1_18_18_18_0_pointTab pk1_18_18_18_0_pointRun]; decide +kernel
theorem pk1_18_18_18_0_valid : pk1_18_18_18_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_18_18_18_0 W13 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_18_18_18_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_18_18_18_0

section Prof_pk1_28_28_28_0
def pk1_28_28_28_0 : Profile := ⟨HS97, ML164, [], [], ![0, 0, 0, 0], 0, 0, 257, 4539⟩
private def pk1_28_28_28_0_seedTab (i : ℕ) : Mass := ML114.getD i (fun _ => 0)
private theorem pk1_28_28_28_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_28_28_28_0.cutWeight 0) i k = pk1_28_28_28_0_seedTab i k := running_eq_table_fast 25 (pk1_28_28_28_0.cutWeight 0) pk1_28_28_28_0_seedTab (by decide) (by decide +kernel)
theorem pk1_28_28_28_0_seedLimit_eq : pk1_28_28_28_0.seedLimit = (49049060527691 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_28_28_28_0.cutWeight 0) pk1_28_28_28_0.history pk1_28_28_28_0_seedTab pk1_28_28_28_0_seedRun]; decide +kernel
private def pk1_28_28_28_0_pointTab (i : ℕ) : Mass := ML115.getD i (fun _ => 0)
private theorem pk1_28_28_28_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_28_28_28_0.cutWeight 2) i k = pk1_28_28_28_0_pointTab i k := running_eq_table_fast 25 (pk1_28_28_28_0.cutWeight 2) pk1_28_28_28_0_pointTab (by decide) (by decide +kernel)
theorem pk1_28_28_28_0_pointLimit_eq : pk1_28_28_28_0.pointLimit = 310979565888 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_28_28_28_0.cutWeight 2) (fun _ => pk1_28_28_28_0.initialMass) pk1_28_28_28_0_pointTab pk1_28_28_28_0_pointRun]; decide +kernel
theorem pk1_28_28_28_0_valid : pk1_28_28_28_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_28_28_28_0 W22 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_28_28_28_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_28_28_28_0

section Prof_pk1_2_0_0_0
def pk1_2_0_0_0 : Profile := ⟨HS98, ML165, [], [], ![0, 0, 0, 0], 0, 0, 257, 6038⟩
private def pk1_2_0_0_0_seedTab (i : ℕ) : Mass := ML127.getD i (fun _ => 0)
private theorem pk1_2_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_2_0_0_0.cutWeight 0) i k = pk1_2_0_0_0_seedTab i k := running_eq_table_fast 25 (pk1_2_0_0_0.cutWeight 0) pk1_2_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_2_0_0_0_seedLimit_eq : pk1_2_0_0_0.seedLimit = 981112444 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_2_0_0_0.cutWeight 0) pk1_2_0_0_0.history pk1_2_0_0_0_seedTab pk1_2_0_0_0_seedRun]; decide +kernel
private def pk1_2_0_0_0_pointTab (i : ℕ) : Mass := ML128.getD i (fun _ => 0)
private theorem pk1_2_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_2_0_0_0.cutWeight 2) i k = pk1_2_0_0_0_pointTab i k := running_eq_table_fast 25 (pk1_2_0_0_0.cutWeight 2) pk1_2_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_2_0_0_0_pointLimit_eq : pk1_2_0_0_0.pointLimit = 310628647716 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_2_0_0_0.cutWeight 2) (fun _ => pk1_2_0_0_0.initialMass) pk1_2_0_0_0_pointTab pk1_2_0_0_0_pointRun]; decide +kernel
theorem pk1_2_0_0_0_valid : pk1_2_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_2_0_0_0 W26 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_2_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_2_0_0_0

section Prof_pk1_2_2_0_0
def pk1_2_2_0_0 : Profile := ⟨HS99, ML129, [], [], ![0, 0, 0, 0], 0, 0, 257, 6038⟩
private def pk1_2_2_0_0_seedTab (i : ℕ) : Mass := ML130.getD i (fun _ => 0)
private theorem pk1_2_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_2_2_0_0.cutWeight 0) i k = pk1_2_2_0_0_seedTab i k := running_eq_table_fast 25 (pk1_2_2_0_0.cutWeight 0) pk1_2_2_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_2_2_0_0_seedLimit_eq : pk1_2_2_0_0.seedLimit = 934933060 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_2_2_0_0.cutWeight 0) pk1_2_2_0_0.history pk1_2_2_0_0_seedTab pk1_2_2_0_0_seedRun]; decide +kernel
private def pk1_2_2_0_0_pointTab (i : ℕ) : Mass := ML131.getD i (fun _ => 0)
private theorem pk1_2_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_2_2_0_0.cutWeight 2) i k = pk1_2_2_0_0_pointTab i k := running_eq_table_fast 25 (pk1_2_2_0_0.cutWeight 2) pk1_2_2_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_2_2_0_0_pointLimit_eq : pk1_2_2_0_0.pointLimit = 308337308916 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_2_2_0_0.cutWeight 2) (fun _ => pk1_2_2_0_0.initialMass) pk1_2_2_0_0_pointTab pk1_2_2_0_0_pointRun]; decide +kernel
theorem pk1_2_2_0_0_valid : pk1_2_2_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_2_2_0_0 W26 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_2_2_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_2_2_0_0

section Prof_pk1_2_2_2_0
def pk1_2_2_2_0 : Profile := ⟨HS100, ML132, [], [], ![0, 0, 0, 0], 0, 0, 257, 6038⟩
private def pk1_2_2_2_0_seedTab (i : ℕ) : Mass := ML133.getD i (fun _ => 0)
private theorem pk1_2_2_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_2_2_2_0.cutWeight 0) i k = pk1_2_2_2_0_seedTab i k := running_eq_table_fast 25 (pk1_2_2_2_0.cutWeight 0) pk1_2_2_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_2_2_2_0_seedLimit_eq : pk1_2_2_2_0.seedLimit = 907397632 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_2_2_2_0.cutWeight 0) pk1_2_2_2_0.history pk1_2_2_2_0_seedTab pk1_2_2_2_0_seedRun]; decide +kernel
private def pk1_2_2_2_0_pointTab (i : ℕ) : Mass := ML134.getD i (fun _ => 0)
private theorem pk1_2_2_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_2_2_2_0.cutWeight 2) i k = pk1_2_2_2_0_pointTab i k := running_eq_table_fast 25 (pk1_2_2_2_0.cutWeight 2) pk1_2_2_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_2_2_2_0_pointLimit_eq : pk1_2_2_2_0.pointLimit = 308337308916 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_2_2_2_0.cutWeight 2) (fun _ => pk1_2_2_2_0.initialMass) pk1_2_2_2_0_pointTab pk1_2_2_2_0_pointRun]; decide +kernel
theorem pk1_2_2_2_0_valid : pk1_2_2_2_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_2_2_2_0 W26 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_2_2_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_2_2_2_0

section Prof_pk1_30_0_0_0
def pk1_30_0_0_0 : Profile := ⟨HS101, ML166, [], [], ![0, 0, 0, 0], 0, 0, 257, 5462⟩
private def pk1_30_0_0_0_seedTab (i : ℕ) : Mass := ML167.getD i (fun _ => 0)
private theorem pk1_30_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_0_0_0.cutWeight 0) i k = pk1_30_0_0_0_seedTab i k := running_eq_table_fast 25 (pk1_30_0_0_0.cutWeight 0) pk1_30_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_0_0_0_seedLimit_eq : pk1_30_0_0_0.seedLimit = (48885845985250 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_0_0_0.cutWeight 0) pk1_30_0_0_0.history pk1_30_0_0_0_seedTab pk1_30_0_0_0_seedRun]; decide +kernel
private def pk1_30_0_0_0_pointTab (i : ℕ) : Mass := ML168.getD i (fun _ => 0)
private theorem pk1_30_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_0_0_0.cutWeight 2) i k = pk1_30_0_0_0_pointTab i k := running_eq_table_fast 25 (pk1_30_0_0_0.cutWeight 2) pk1_30_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_0_0_0_pointLimit_eq : pk1_30_0_0_0.pointLimit = 299565410496 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_0_0_0.cutWeight 2) (fun _ => pk1_30_0_0_0.initialMass) pk1_30_0_0_0_pointTab pk1_30_0_0_0_pointRun]; decide +kernel
theorem pk1_30_0_0_0_valid : pk1_30_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_0_0_0 W29 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_0_0_0

section Prof_pk1_30_16_16_0
def pk1_30_16_16_0 : Profile := ⟨HS102, ML169, [], [], ![0, 0, 0, 0], 0, 0, 257, 4539⟩
private def pk1_30_16_16_0_seedTab (i : ℕ) : Mass := ML170.getD i (fun _ => 0)
private theorem pk1_30_16_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_16_16_0.cutWeight 0) i k = pk1_30_16_16_0_seedTab i k := running_eq_table_fast 25 (pk1_30_16_16_0.cutWeight 0) pk1_30_16_16_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_16_16_0_seedLimit_eq : pk1_30_16_16_0.seedLimit = (48738266198286 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_16_16_0.cutWeight 0) pk1_30_16_16_0.history pk1_30_16_16_0_seedTab pk1_30_16_16_0_seedRun]; decide +kernel
private def pk1_30_16_16_0_pointTab (i : ℕ) : Mass := ML171.getD i (fun _ => 0)
private theorem pk1_30_16_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_16_16_0.cutWeight 2) i k = pk1_30_16_16_0_pointTab i k := running_eq_table_fast 25 (pk1_30_16_16_0.cutWeight 2) pk1_30_16_16_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_16_16_0_pointLimit_eq : pk1_30_16_16_0.pointLimit = 299565410496 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_16_16_0.cutWeight 2) (fun _ => pk1_30_16_16_0.initialMass) pk1_30_16_16_0_pointTab pk1_30_16_16_0_pointRun]; decide +kernel
theorem pk1_30_16_16_0_valid : pk1_30_16_16_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_16_16_0 W30 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_16_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_16_16_0

section Prof_pk1_30_28_16_0
def pk1_30_28_16_0 : Profile := ⟨HS103, ML172, [], [], ![0, 0, 0, 0], 0, 0, 257, 4539⟩
private def pk1_30_28_16_0_seedTab (i : ℕ) : Mass := ML173.getD i (fun _ => 0)
private theorem pk1_30_28_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_28_16_0.cutWeight 0) i k = pk1_30_28_16_0_seedTab i k := running_eq_table_fast 25 (pk1_30_28_16_0.cutWeight 0) pk1_30_28_16_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_28_16_0_seedLimit_eq : pk1_30_28_16_0.seedLimit = (47347862231497 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_28_16_0.cutWeight 0) pk1_30_28_16_0.history pk1_30_28_16_0_seedTab pk1_30_28_16_0_seedRun]; decide +kernel
private def pk1_30_28_16_0_pointTab (i : ℕ) : Mass := ML174.getD i (fun _ => 0)
private theorem pk1_30_28_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_28_16_0.cutWeight 2) i k = pk1_30_28_16_0_pointTab i k := running_eq_table_fast 25 (pk1_30_28_16_0.cutWeight 2) pk1_30_28_16_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_28_16_0_pointLimit_eq : pk1_30_28_16_0.pointLimit = 299565410496 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_28_16_0.cutWeight 2) (fun _ => pk1_30_28_16_0.initialMass) pk1_30_28_16_0_pointTab pk1_30_28_16_0_pointRun]; decide +kernel
theorem pk1_30_28_16_0_valid : pk1_30_28_16_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_28_16_0 W31 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_28_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_28_16_0

section Prof_pk1_30_28_28_0
def pk1_30_28_28_0 : Profile := ⟨HS104, ML175, [], [], ![0, 0, 0, 0], 0, 0, 257, 4539⟩
private def pk1_30_28_28_0_seedTab (i : ℕ) : Mass := ML139.getD i (fun _ => 0)
private theorem pk1_30_28_28_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_28_28_0.cutWeight 0) i k = pk1_30_28_28_0_seedTab i k := running_eq_table_fast 25 (pk1_30_28_28_0.cutWeight 0) pk1_30_28_28_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_28_28_0_seedLimit_eq : pk1_30_28_28_0.seedLimit = (46247494394108 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_28_28_0.cutWeight 0) pk1_30_28_28_0.history pk1_30_28_28_0_seedTab pk1_30_28_28_0_seedRun]; decide +kernel
private def pk1_30_28_28_0_pointTab (i : ℕ) : Mass := ML140.getD i (fun _ => 0)
private theorem pk1_30_28_28_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_28_28_0.cutWeight 2) i k = pk1_30_28_28_0_pointTab i k := running_eq_table_fast 25 (pk1_30_28_28_0.cutWeight 2) pk1_30_28_28_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_28_28_0_pointLimit_eq : pk1_30_28_28_0.pointLimit = 299565410496 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_28_28_0.cutWeight 2) (fun _ => pk1_30_28_28_0.initialMass) pk1_30_28_28_0_pointTab pk1_30_28_28_0_pointRun]; decide +kernel
theorem pk1_30_28_28_0_valid : pk1_30_28_28_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_28_28_0 W28 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_28_28_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_28_28_0

section Prof_pk1_30_30_16_0
def pk1_30_30_16_0 : Profile := ⟨HS105, ML176, [], [], ![0, 0, 0, 0], 0, 0, 257, 4539⟩
private def pk1_30_30_16_0_seedTab (i : ℕ) : Mass := ML177.getD i (fun _ => 0)
private theorem pk1_30_30_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_16_0.cutWeight 0) i k = pk1_30_30_16_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_16_0.cutWeight 0) pk1_30_30_16_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_16_0_seedLimit_eq : pk1_30_30_16_0.seedLimit = (44968284753361 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_16_0.cutWeight 0) pk1_30_30_16_0.history pk1_30_30_16_0_seedTab pk1_30_30_16_0_seedRun]; decide +kernel
private def pk1_30_30_16_0_pointTab (i : ℕ) : Mass := ML178.getD i (fun _ => 0)
private theorem pk1_30_30_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_16_0.cutWeight 2) i k = pk1_30_30_16_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_16_0.cutWeight 2) pk1_30_30_16_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_16_0_pointLimit_eq : pk1_30_30_16_0.pointLimit = 297344757696 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_16_0.cutWeight 2) (fun _ => pk1_30_30_16_0.initialMass) pk1_30_30_16_0_pointTab pk1_30_30_16_0_pointRun]; decide +kernel
theorem pk1_30_30_16_0_valid : pk1_30_30_16_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_16_0 W31 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_16_0

section Prof_pk1_30_30_28_0
def pk1_30_30_28_0 : Profile := ⟨HS106, ML141, [], [], ![0, 0, 0, 0], 0, 0, 257, 4539⟩
private def pk1_30_30_28_0_seedTab (i : ℕ) : Mass := ML142.getD i (fun _ => 0)
private theorem pk1_30_30_28_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_28_0.cutWeight 0) i k = pk1_30_30_28_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_28_0.cutWeight 0) pk1_30_30_28_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_28_0_seedLimit_eq : pk1_30_30_28_0.seedLimit = (43865731055792 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_28_0.cutWeight 0) pk1_30_30_28_0.history pk1_30_30_28_0_seedTab pk1_30_30_28_0_seedRun]; decide +kernel
private def pk1_30_30_28_0_pointTab (i : ℕ) : Mass := ML143.getD i (fun _ => 0)
private theorem pk1_30_30_28_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_28_0.cutWeight 2) i k = pk1_30_30_28_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_28_0.cutWeight 2) pk1_30_30_28_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_28_0_pointLimit_eq : pk1_30_30_28_0.pointLimit = 297344757696 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_28_0.cutWeight 2) (fun _ => pk1_30_30_28_0.initialMass) pk1_30_30_28_0_pointTab pk1_30_30_28_0_pointRun]; decide +kernel
theorem pk1_30_30_28_0_valid : pk1_30_30_28_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_28_0 W28 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_28_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_28_0

section Prof_pk1_30_30_30_0
def pk1_30_30_30_0 : Profile := ⟨HS107, ML144, [], [], ![0, 0, 0, 0], 0, 0, 257, 4539⟩
private def pk1_30_30_30_0_seedTab (i : ℕ) : Mass := ML145.getD i (fun _ => 0)
private theorem pk1_30_30_30_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_30_0.cutWeight 0) i k = pk1_30_30_30_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_30_0.cutWeight 0) pk1_30_30_30_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_30_0_seedLimit_eq : pk1_30_30_30_0.seedLimit = (42329101648304 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_30_0.cutWeight 0) pk1_30_30_30_0.history pk1_30_30_30_0_seedTab pk1_30_30_30_0_seedRun]; decide +kernel
private def pk1_30_30_30_0_pointTab (i : ℕ) : Mass := ML146.getD i (fun _ => 0)
private theorem pk1_30_30_30_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_30_0.cutWeight 2) i k = pk1_30_30_30_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_30_0.cutWeight 2) pk1_30_30_30_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_30_0_pointLimit_eq : pk1_30_30_30_0.pointLimit = 297344757696 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_30_0.cutWeight 2) (fun _ => pk1_30_30_30_0.initialMass) pk1_30_30_30_0_pointTab pk1_30_30_30_0_pointRun]; decide +kernel
theorem pk1_30_30_30_0_valid : pk1_30_30_30_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_30_0 W28 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_30_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_30_0

section Prof_pk2_28_28_28_0
def pk2_28_28_28_0 : Profile := ⟨HS108, ML179, [], [], ![0, 0, 0, 0], 0, 0, 257, 4539⟩
private def pk2_28_28_28_0_seedTab (i : ℕ) : Mass := ML180.getD i (fun _ => 0)
private theorem pk2_28_28_28_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_28_28_0.cutWeight 0) i k = pk2_28_28_28_0_seedTab i k := running_eq_table_fast 25 (pk2_28_28_28_0.cutWeight 0) pk2_28_28_28_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_28_28_0_seedLimit_eq : pk2_28_28_28_0.seedLimit = (55486507336142 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_28_28_0.cutWeight 0) pk2_28_28_28_0.history pk2_28_28_28_0_seedTab pk2_28_28_28_0_seedRun]; decide +kernel
private def pk2_28_28_28_0_pointTab (i : ℕ) : Mass := ML181.getD i (fun _ => 0)
private theorem pk2_28_28_28_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_28_28_0.cutWeight 2) i k = pk2_28_28_28_0_pointTab i k := running_eq_table_fast 25 (pk2_28_28_28_0.cutWeight 2) pk2_28_28_28_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_28_28_0_pointLimit_eq : pk2_28_28_28_0.pointLimit = 297344757696 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_28_28_0.cutWeight 2) (fun _ => pk2_28_28_28_0.initialMass) pk2_28_28_28_0_pointTab pk2_28_28_28_0_pointRun]; decide +kernel
theorem pk2_28_28_28_0_valid : pk2_28_28_28_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_28_28_28_0 W22 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_28_28_28_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_28_28_28_0

section Prof_pk2_29_29_0_0
def pk2_29_29_0_0 : Profile := ⟨HS109, ML182, [], [], ![0, 0, 0, 0], 0, 0, 257, 4909⟩
private def pk2_29_29_0_0_seedTab (i : ℕ) : Mass := ML183.getD i (fun _ => 0)
private theorem pk2_29_29_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_0_0.cutWeight 0) i k = pk2_29_29_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_0_0.cutWeight 0) pk2_29_29_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_0_0_seedLimit_eq : pk2_29_29_0_0.seedLimit = (55842375463273 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_0_0.cutWeight 0) pk2_29_29_0_0.history pk2_29_29_0_0_seedTab pk2_29_29_0_0_seedRun]; decide +kernel
private def pk2_29_29_0_0_pointTab (i : ℕ) : Mass := ML184.getD i (fun _ => 0)
private theorem pk2_29_29_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_0_0.cutWeight 2) i k = pk2_29_29_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_0_0.cutWeight 2) pk2_29_29_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_0_0_pointLimit_eq : pk2_29_29_0_0.pointLimit = 278646861120 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_0_0.cutWeight 2) (fun _ => pk2_29_29_0_0.initialMass) pk2_29_29_0_0_pointTab pk2_29_29_0_0_pointRun]; decide +kernel
theorem pk2_29_29_0_0_valid : pk2_29_29_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_0_0 W32 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_0_0

section Prof_pk2_29_29_16_0
def pk2_29_29_16_0 : Profile := ⟨HS110, ML185, [], [], ![0, 0, 0, 0], 0, 0, 257, 4539⟩
private def pk2_29_29_16_0_seedTab (i : ℕ) : Mass := ML186.getD i (fun _ => 0)
private theorem pk2_29_29_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_16_0.cutWeight 0) i k = pk2_29_29_16_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_16_0.cutWeight 0) pk2_29_29_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_16_0_seedLimit_eq : pk2_29_29_16_0.seedLimit = (55793183983157 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_16_0.cutWeight 0) pk2_29_29_16_0.history pk2_29_29_16_0_seedTab pk2_29_29_16_0_seedRun]; decide +kernel
private def pk2_29_29_16_0_pointTab (i : ℕ) : Mass := ML187.getD i (fun _ => 0)
private theorem pk2_29_29_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_16_0.cutWeight 2) i k = pk2_29_29_16_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_16_0.cutWeight 2) pk2_29_29_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_16_0_pointLimit_eq : pk2_29_29_16_0.pointLimit = 278646861120 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_16_0.cutWeight 2) (fun _ => pk2_29_29_16_0.initialMass) pk2_29_29_16_0_pointTab pk2_29_29_16_0_pointRun]; decide +kernel
theorem pk2_29_29_16_0_valid : pk2_29_29_16_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_16_0 W33 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_16_0

section Prof_pk2_29_29_29_0
def pk2_29_29_29_0 : Profile := ⟨HS111, ML188, [], [], ![0, 0, 0, 0], 0, 0, 257, 4539⟩
private def pk2_29_29_29_0_seedTab (i : ℕ) : Mass := ML180.getD i (fun _ => 0)
private theorem pk2_29_29_29_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_29_0.cutWeight 0) i k = pk2_29_29_29_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_29_0.cutWeight 0) pk2_29_29_29_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_29_0_seedLimit_eq : pk2_29_29_29_0.seedLimit = (54634823244950 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_29_0.cutWeight 0) pk2_29_29_29_0.history pk2_29_29_29_0_seedTab pk2_29_29_29_0_seedRun]; decide +kernel
private def pk2_29_29_29_0_pointTab (i : ℕ) : Mass := ML181.getD i (fun _ => 0)
private theorem pk2_29_29_29_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_29_0.cutWeight 2) i k = pk2_29_29_29_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_29_0.cutWeight 2) pk2_29_29_29_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_29_0_pointLimit_eq : pk2_29_29_29_0.pointLimit = 274738512192 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_29_0.cutWeight 2) (fun _ => pk2_29_29_29_0.initialMass) pk2_29_29_29_0_pointTab pk2_29_29_29_0_pointRun]; decide +kernel
theorem pk2_29_29_29_0_valid : pk2_29_29_29_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_29_0 W25 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_29_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_29_0

end
end Koala6978.Band78A2.WideProfiles
