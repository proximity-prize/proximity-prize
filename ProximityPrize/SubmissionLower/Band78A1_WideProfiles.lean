import ProximityPrize.SubmissionLower.Band78A1_WideShrink

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

namespace Koala6978.Band78A1.WideProfiles
noncomputable section

open _root_.Lower6960 _root_.Research6969 Research6966
open K1_14 (Shape)
open P1_7_4 (Mass)
open Koala6978.Band78A1.WideShrink
  (Profile weightedBill_eq_of_table running_eq_table_fast history_step_of_fast)

private abbrev HS0 : Fin 5 → Shape := ![⟨330,459,100,8946⟩,⟨385,536,117,10840⟩,⟨494,687,148,14810⟩,⟨913,1270,278,27212⟩,⟨2748,3824,824,81542⟩]
private abbrev M0 : Mass := ![17704, 225837, 1043724, 5699992]
private abbrev M1 : Mass := ![9514, 167310, 763096, 5457940]
private abbrev M2 : Mass := ![9514, 167310, 763096, 4997240]
private abbrev M3 : Mass := ![9022, 162031, 763096, 4997240]
private abbrev M4 : Mass := ![3208, 52154, 340192, 2056999]
private abbrev M5 : Mass := ![2738, 50036, 338400, 2056999]
private abbrev M6 : Mass := ![2071, 32723, 286716, 1354896]
private abbrev M7 : Mass := ![1658, 27983, 245914, 1354896]
private abbrev M8 : Mass := ![1256, 26657, 238533, 1354896]
private abbrev M9 : Mass := ![1151, 20734, 168873, 1105419]
private abbrev M10 : Mass := ![1151, 20734, 168873, 992270]
private abbrev M11 : Mass := ![727, 11834, 107488, 508442]
private abbrev M12 : Mass := ![541, 9369, 80094, 454648]
private abbrev M13 : Mass := ![379, 9369, 80094, 454648]
private abbrev M14 : Mass := ![281, 9369, 80094, 454648]
private abbrev M15 : Mass := ![281, (6676615 / 1083 : ℚ), 53714, 387051]
private abbrev M16 : Mass := ![(13259592 / 51529 : ℚ), (6676615 / 1083 : ℚ), 53714, 387051]
private def ML0 : List Mass := [M0,M1,M2,M3,M4,M5,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M14,M15,M16]
private abbrev M17 : Mass := ![0, 0, 0, 0]
private abbrev M18 : Mass := ![10840, 419, 117, 0]
private abbrev M19 : Mass := ![21680, 838, 234, 0]
private abbrev M20 : Mass := ![29620, 1078, 296, 0]
private abbrev M21 : Mass := ![44430, 1617, 444, 0]
private abbrev M22 : Mass := ![54424, 1984, 556, 0]
private abbrev M23 : Mass := ![81542, 3000, 824, 0]
private abbrev M24 : Mass := ![244626, 9000, 2472, 0]
private def ML1 : List Mass := [M17,M18,M18,M19,M19,M19,M19,M19,M19,M19,M20,M20,M20,M20,M20,M21,M21,M21,M21,M21,M22,M22,M23,M24,M24,M24]
private abbrev M25 : Mass := ![0, 0, 10840, 536]
private abbrev M26 : Mass := ![0, 0, 21680, 1072]
private abbrev M27 : Mass := ![0, 0, 29620, 1374]
private abbrev M28 : Mass := ![0, 0, 44430, 2061]
private abbrev M29 : Mass := ![0, 0, 54424, 2540]
private abbrev M30 : Mass := ![0, 0, 81542, 3824]
private abbrev M31 : Mass := ![0, 0, 244626, 11472]
private def ML2 : List Mass := [M17,M25,M25,M26,M26,M26,M26,M26,M26,M26,M27,M27,M27,M27,M27,M28,M28,M28,M28,M28,M29,M29,M30,M31,M31,M31]
private abbrev W0 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,some 1,none,some 0,some 0,some 2,some 1,some 0,some 0,some 2,none,none,none,none,none,some 0,some 0,some 2,none,some 0,some 0,some 3,some 3,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 6,some 5,none,none,none,none,none,none,none,none,some 2,some 1,some 13,some 11,some 2,none,none,none,some 5,none,none,none,none,some 15,some 79,some 73,some 16,none,none,none]
private abbrev HS1 : Fin 5 → Shape := ![⟨330,459,100,8946⟩,⟨385,536,117,6580⟩,⟨494,687,148,14810⟩,⟨913,1270,278,16348⟩,⟨2748,3824,824,81542⟩]
private abbrev M32 : Mass := ![9514, 124710, 733096, 4056196]
private abbrev M33 : Mass := ![9514, 124710, 733096, 3400336]
private abbrev M34 : Mass := ![9022, 121324, 733096, 3400336]
private abbrev M35 : Mass := ![3208, 37717, 326150, 1406596]
private abbrev M36 : Mass := ![2738, 37717, 326150, 1406596]
private abbrev M37 : Mass := ![1151, 19248, 164374, 1105419]
private abbrev M38 : Mass := ![1151, 19248, 164374, 992270]
private abbrev M39 : Mass := ![727, 8276, 87505, 360687]
private abbrev M40 : Mass := ![541, 6755, 62000, 328821]
private abbrev M41 : Mass := ![379, 6755, 62000, 328821]
private abbrev M42 : Mass := ![281, 6755, 62000, 328821]
private abbrev M43 : Mass := ![281, (6676615 / 1083 : ℚ), 53714, 328821]
private abbrev M44 : Mass := ![(13259592 / 51529 : ℚ), (6676615 / 1083 : ℚ), 53714, 328821]
private def ML3 : List Mass := [M0,M32,M33,M34,M35,M36,M6,M7,M7,M8,M9,M9,M37,M38,M38,M38,M38,M39,M39,M39,M40,M41,M42,M43,M44]
private abbrev M45 : Mass := ![6580, 419, 117, 0]
private abbrev M46 : Mass := ![13160, 838, 234, 0]
private abbrev M47 : Mass := ![14810, 838, 234, 0]
private abbrev M48 : Mass := ![44430, 1984, 556, 0]
private def ML4 : List Mass := [M17,M45,M45,M46,M46,M46,M47,M47,M47,M47,M20,M20,M20,M20,M20,M21,M21,M21,M21,M21,M48,M48,M23,M24,M24,M24]
private abbrev M49 : Mass := ![0, 0, 6580, 536]
private abbrev M50 : Mass := ![0, 0, 13160, 1072]
private abbrev M51 : Mass := ![0, 0, 14810, 1072]
private abbrev M52 : Mass := ![0, 0, 44430, 2540]
private def ML5 : List Mass := [M17,M49,M49,M50,M50,M50,M51,M51,M51,M51,M27,M27,M27,M27,M27,M28,M28,M28,M28,M28,M52,M52,M30,M31,M31,M31]
private abbrev W1 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,none,none,none,some 0,some 0,some 2,some 1,some 0,some 0,some 2,none,none,none,none,none,some 0,some 0,some 2,none,some 0,some 0,some 3,some 3,none,none,none,none,none,some 0,some 3,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 7,some 6,none,none,none,none,none,none,none,none,some 2,some 2,some 14,some 13,some 2,none,none,none,some 5,none,none,none,none,some 15,some 79,none,some 16,none,none,none]
private abbrev HS2 : Fin 5 → Shape := ![⟨330,459,100,5462⟩,⟨385,536,117,6580⟩,⟨494,687,148,14810⟩,⟨913,1270,278,16348⟩,⟨2748,3824,824,81542⟩]
private abbrev M53 : Mass := ![17704, 213253, 974512, 5039332]
private def ML6 : List Mass := [M53,M32,M33,M34,M35,M36,M6,M7,M7,M8,M9,M9,M37,M38,M38,M38,M38,M39,M39,M39,M40,M41,M42,M43,M44]
private abbrev HS3 : Fin 5 → Shape := ![⟨330,459,100,8946⟩,⟨385,536,117,9228⟩,⟨494,687,148,9024⟩,⟨913,1270,278,16348⟩,⟨2748,3824,824,81542⟩]
private abbrev M54 : Mass := ![9514, 151190, 733096, 4646298]
private abbrev M55 : Mass := ![9514, 151190, 733096, 4254108]
private abbrev M56 : Mass := ![9022, 146627, 733096, 4254108]
private abbrev M57 : Mass := ![3208, 46691, 326150, 1751106]
private abbrev M58 : Mass := ![2738, 45379, 326150, 1751106]
private abbrev M59 : Mass := ![2071, 22686, 199695, 840315]
private abbrev M60 : Mass := ![1658, 19954, 176250, 840315]
private abbrev M61 : Mass := ![1256, 19954, 176250, 840315]
private abbrev M62 : Mass := ![1151, 15187, 143965, 831545]
private abbrev M63 : Mass := ![1151, 15187, 143965, 701407]
private def ML7 : List Mass := [M0,M54,M55,M56,M57,M58,M59,M60,M60,M61,M62,M62,M62,M63,M63,M63,M63,M39,M39,M39,M40,M41,M42,M43,M44]
private abbrev M64 : Mass := ![9228, 419, 117, 0]
private abbrev M65 : Mass := ![18456, 838, 234, 0]
private abbrev M66 : Mass := ![18456, 1078, 296, 0]
private abbrev M67 : Mass := ![27072, 1617, 444, 0]
private abbrev M68 : Mass := ![32696, 1984, 556, 0]
private abbrev M69 : Mass := ![34566, 1984, 556, 0]
private def ML8 : List Mass := [M17,M64,M64,M65,M65,M65,M65,M65,M65,M65,M66,M66,M66,M66,M66,M67,M67,M67,M67,M67,M68,M69,M23,M24,M24,M24]
private abbrev M70 : Mass := ![0, 0, 9228, 536]
private abbrev M71 : Mass := ![0, 0, 18456, 1072]
private abbrev M72 : Mass := ![0, 0, 18456, 1374]
private abbrev M73 : Mass := ![0, 0, 27072, 2061]
private abbrev M74 : Mass := ![0, 0, 32696, 2540]
private abbrev M75 : Mass := ![0, 0, 34566, 2540]
private def ML9 : List Mass := [M17,M70,M70,M71,M71,M71,M71,M71,M71,M71,M72,M72,M72,M72,M72,M73,M73,M73,M73,M73,M74,M75,M30,M31,M31,M31]
private abbrev W2 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,none,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,none,none,none,some 0,some 0,some 4,some 4,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 7,some 6,none,none,none,none,none,none,none,none,some 2,some 2,some 14,some 13,some 2,none,none,none,some 5,none,none,none,none,some 15,some 79,none,some 16,none,none,none]
private abbrev HS4 : Fin 5 → Shape := ![⟨330,459,100,8946⟩,⟨385,536,117,7638⟩,⟨494,687,148,10434⟩,⟨913,1270,278,18992⟩,⟨2748,3824,824,81542⟩]
private abbrev M76 : Mass := ![9514, 135290, 733096, 4056196]
private abbrev M77 : Mass := ![9514, 135290, 733096, 3521118]
private abbrev M78 : Mass := ![9022, 131434, 733096, 3521118]
private abbrev M79 : Mass := ![3208, 41303, 326150, 1449387]
private abbrev M80 : Mass := ![2738, 40786, 326150, 1449387]
private abbrev M81 : Mass := ![2071, 25132, 220901, 971615]
private abbrev M82 : Mass := ![1658, 21911, 193227, 971615]
private abbrev M83 : Mass := ![1256, 21911, 193227, 971615]
private abbrev M84 : Mass := ![1151, 16539, 156568, 870489]
private abbrev M85 : Mass := ![1151, 16539, 156568, 701407]
private abbrev M86 : Mass := ![727, 9142, 96548, 407360]
private abbrev M87 : Mass := ![541, 7396, 67821, 362587]
private abbrev M88 : Mass := ![379, 7396, 67821, 362587]
private abbrev M89 : Mass := ![281, 7396, 67821, 362587]
private abbrev M90 : Mass := ![281, (6676615 / 1083 : ℚ), 53714, 362587]
private abbrev M91 : Mass := ![(13259592 / 51529 : ℚ), (6676615 / 1083 : ℚ), 53714, 362587]
private def ML10 : List Mass := [M0,M76,M77,M78,M79,M80,M81,M82,M82,M83,M84,M84,M84,M85,M85,M85,M85,M86,M86,M86,M87,M88,M89,M90,M91]
private abbrev M92 : Mass := ![7638, 419, 117, 0]
private abbrev M93 : Mass := ![15276, 838, 234, 0]
private abbrev M94 : Mass := ![20868, 1078, 296, 0]
private abbrev M95 : Mass := ![31302, 1617, 444, 0]
private abbrev M96 : Mass := ![37984, 1984, 556, 0]
private def ML11 : List Mass := [M17,M92,M92,M93,M93,M93,M93,M93,M93,M93,M94,M94,M94,M94,M94,M95,M95,M95,M95,M95,M96,M96,M23,M24,M24,M24]
private abbrev M97 : Mass := ![0, 0, 7638, 536]
private abbrev M98 : Mass := ![0, 0, 15276, 1072]
private abbrev M99 : Mass := ![0, 0, 20868, 1374]
private abbrev M100 : Mass := ![0, 0, 31302, 2061]
private abbrev M101 : Mass := ![0, 0, 37984, 2540]
private def ML12 : List Mass := [M17,M97,M97,M98,M98,M98,M98,M98,M98,M98,M99,M99,M99,M99,M99,M100,M100,M100,M100,M100,M101,M101,M30,M31,M31,M31]
private abbrev W3 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,none,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,none,none,none,some 0,some 0,some 4,some 3,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 7,some 6,none,none,none,none,none,none,none,none,some 2,some 2,some 14,some 13,some 2,none,none,none,some 5,none,none,none,none,some 15,some 79,none,some 16,none,none,none]
private abbrev HS5 : Fin 5 → Shape := ![⟨330,459,100,8946⟩,⟨385,536,117,6580⟩,⟨494,687,148,9024⟩,⟨913,1270,278,16348⟩,⟨2748,3824,824,81542⟩]
private def ML13 : List Mass := [M0,M32,M33,M34,M35,M36,M59,M60,M60,M61,M62,M62,M62,M63,M63,M63,M63,M39,M39,M39,M40,M41,M42,M43,M44]
private abbrev M102 : Mass := ![18048, 1078, 296, 0]
private def ML14 : List Mass := [M17,M45,M45,M46,M46,M46,M46,M46,M46,M46,M102,M102,M102,M102,M102,M67,M67,M67,M67,M67,M68,M69,M23,M24,M24,M24]
private abbrev M103 : Mass := ![0, 0, 18048, 1374]
private def ML15 : List Mass := [M17,M49,M49,M50,M50,M50,M50,M50,M50,M50,M103,M103,M103,M103,M103,M73,M73,M73,M73,M73,M74,M75,M30,M31,M31,M31]
private abbrev W4 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,none,none,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,none,none,none,some 0,some 0,some 4,some 4,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 7,some 6,none,none,none,none,none,none,none,none,some 2,some 2,some 14,some 13,some 2,none,none,none,some 5,none,none,none,none,some 15,some 79,none,some 16,none,none,none]
private abbrev HS6 : Fin 5 → Shape := ![⟨330,459,100,7648⟩,⟨385,536,117,9228⟩,⟨494,687,148,9024⟩,⟨913,1270,278,16348⟩,⟨2748,3824,824,81542⟩]
private abbrev M104 : Mass := ![17704, 220645, 1015168, 5427412]
private def ML16 : List Mass := [M104,M54,M55,M56,M57,M58,M59,M60,M60,M61,M62,M62,M62,M63,M63,M63,M63,M39,M39,M39,M40,M41,M42,M43,M44]
private abbrev HS7 : Fin 5 → Shape := ![⟨330,459,100,6334⟩,⟨385,536,117,7638⟩,⟨494,687,148,10434⟩,⟨913,1270,278,18992⟩,⟨2748,3824,824,81542⟩]
private abbrev M105 : Mass := ![17704, 215389, 986260, 5151472]
private def ML17 : List Mass := [M105,M76,M77,M78,M79,M80,M81,M82,M82,M83,M84,M84,M84,M85,M85,M85,M85,M86,M86,M86,M87,M88,M89,M90,M91]
private abbrev HS8 : Fin 5 → Shape := ![⟨330,459,100,5462⟩,⟨385,536,117,6580⟩,⟨494,687,148,9024⟩,⟨913,1270,278,16348⟩,⟨2748,3824,824,81542⟩]
private def ML18 : List Mass := [M53,M32,M33,M34,M35,M36,M59,M60,M60,M61,M62,M62,M62,M63,M63,M63,M63,M39,M39,M39,M40,M41,M42,M43,M44]
private abbrev HS9 : Fin 5 → Shape := ![⟨330,459,100,8946⟩,⟨385,536,117,10840⟩,⟨494,687,148,14810⟩,⟨913,1270,278,27212⟩,⟨2748,3824,824,49960⟩]
private abbrev M106 : Mass := ![281, 8684, 80094, 454648]
private abbrev M107 : Mass := ![281, (5002769 / 1083 : ℚ), 44707, 278041]
private abbrev M108 : Mass := ![(13259592 / 51529 : ℚ), (5002769 / 1083 : ℚ), 44707, 278041]
private def ML19 : List Mass := [M0,M1,M2,M3,M4,M5,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M106,M107,M108]
private abbrev M109 : Mass := ![54424, 3000, 824, 0]
private abbrev M110 : Mass := ![149880, 9000, 2472, 0]
private abbrev M111 : Mass := ![171160, 9000, 2472, 0]
private abbrev M112 : Mass := ![231000, 9000, 2472, 0]
private def ML20 : List Mass := [M17,M18,M18,M19,M19,M19,M19,M19,M19,M19,M20,M20,M20,M20,M20,M21,M21,M21,M21,M21,M22,M22,M109,M110,M111,M112]
private abbrev M113 : Mass := ![0, 0, 54424, 3824]
private abbrev M114 : Mass := ![0, 0, 149880, 11472]
private abbrev M115 : Mass := ![0, 0, 171160, 11472]
private abbrev M116 : Mass := ![0, 0, 231000, 11472]
private def ML21 : List Mass := [M17,M25,M25,M26,M26,M26,M26,M26,M26,M26,M27,M27,M27,M27,M27,M28,M28,M28,M28,M28,M29,M29,M113,M114,M115,M116]
private abbrev W5 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,some 1,none,some 0,some 0,some 2,some 1,some 0,some 0,some 2,none,none,none,none,none,some 0,some 0,some 2,none,some 0,some 0,some 3,some 3,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 6,some 5,none,none,none,none,none,none,none,none,some 2,some 1,some 13,some 11,some 2,none,none,none,some 5,some 5,none,none,none,some 15,some 87,some 86,some 16,none,none,none]
private abbrev HS10 : Fin 5 → Shape := ![⟨330,459,100,7648⟩,⟨385,536,117,10840⟩,⟨494,687,148,14810⟩,⟨913,1270,278,27212⟩,⟨2748,3824,824,69242⟩]
private abbrev M117 : Mass := ![9514, 167310, 763096, 5427412]
private abbrev M118 : Mass := ![281, (6024715 / 1083 : ℚ), 50362, 344698]
private abbrev M119 : Mass := ![(13259592 / 51529 : ℚ), (6024715 / 1083 : ℚ), 50362, 344698]
private def ML22 : List Mass := [M104,M117,M2,M3,M4,M5,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M14,M118,M119]
private abbrev M120 : Mass := ![69242, 3000, 824, 0]
private abbrev M121 : Mass := ![207726, 9000, 2472, 0]
private def ML23 : List Mass := [M17,M18,M18,M19,M19,M19,M19,M19,M19,M19,M20,M20,M20,M20,M20,M21,M21,M21,M21,M21,M22,M22,M120,M121,M121,M112]
private abbrev M122 : Mass := ![0, 0, 69242, 3824]
private abbrev M123 : Mass := ![0, 0, 207726, 11472]
private def ML24 : List Mass := [M17,M25,M25,M26,M26,M26,M26,M26,M26,M26,M27,M27,M27,M27,M27,M28,M28,M28,M28,M28,M29,M29,M122,M123,M123,M116]
private abbrev W6 : List (Option ℕ) := [some 0,some 0,some 0,none,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,some 1,none,some 0,some 0,some 2,some 1,some 0,some 0,some 2,none,none,none,none,none,some 0,some 0,some 2,none,some 0,some 0,some 3,some 3,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 6,some 5,none,none,none,none,none,none,none,none,some 2,some 1,some 13,some 11,some 2,none,none,none,some 5,none,none,none,none,some 15,some 82,some 77,some 16,none,none,none]
private abbrev HS11 : Fin 5 → Shape := ![⟨330,459,100,7648⟩,⟨385,536,117,9228⟩,⟨494,687,148,14810⟩,⟨913,1270,278,27212⟩,⟨2748,3824,824,69242⟩]
private def ML25 : List Mass := [M104,M54,M55,M56,M57,M58,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M14,M118,M119]
private def ML26 : List Mass := [M17,M64,M64,M65,M65,M65,M65,M65,M65,M65,M20,M20,M20,M20,M20,M21,M21,M21,M21,M21,M22,M22,M120,M121,M121,M112]
private def ML27 : List Mass := [M17,M70,M70,M71,M71,M71,M71,M71,M71,M71,M27,M27,M27,M27,M27,M28,M28,M28,M28,M28,M29,M29,M122,M123,M123,M116]
private abbrev W7 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,none,none,some 0,some 0,some 2,some 1,some 0,some 0,some 2,none,none,none,none,none,some 0,some 0,some 2,none,some 0,some 0,some 3,some 3,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 6,some 5,none,none,none,none,none,none,none,none,some 2,some 1,some 13,some 11,some 2,none,none,none,some 5,none,none,none,none,some 15,some 82,some 77,some 16,none,none,none]
private abbrev HS12 : Fin 5 → Shape := ![⟨330,459,100,6334⟩,⟨385,536,117,9228⟩,⟨494,687,148,14810⟩,⟨913,1270,278,27212⟩,⟨2748,3824,824,49960⟩]
private def ML28 : List Mass := [M105,M54,M55,M56,M57,M58,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M106,M107,M108]
private def ML29 : List Mass := [M17,M64,M64,M65,M65,M65,M65,M65,M65,M65,M20,M20,M20,M20,M20,M21,M21,M21,M21,M21,M22,M22,M109,M110,M111,M112]
private def ML30 : List Mass := [M17,M70,M70,M71,M71,M71,M71,M71,M71,M71,M27,M27,M27,M27,M27,M28,M28,M28,M28,M28,M29,M29,M113,M114,M115,M116]
private abbrev W8 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,none,none,some 0,some 0,some 2,some 1,some 0,some 0,some 2,none,none,none,none,none,some 0,some 0,some 2,none,some 0,some 0,some 3,some 3,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 6,some 5,none,none,none,none,none,none,none,none,some 2,some 1,some 13,some 11,some 2,none,none,none,some 5,some 5,none,none,none,some 15,some 87,some 86,some 16,none,none,none]
private abbrev HS13 : Fin 5 → Shape := ![⟨330,459,100,7648⟩,⟨385,536,117,6580⟩,⟨494,687,148,14810⟩,⟨913,1270,278,27212⟩,⟨2748,3824,824,49960⟩]
private def ML31 : List Mass := [M104,M32,M33,M34,M35,M36,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M106,M107,M108]
private def ML32 : List Mass := [M17,M45,M45,M46,M46,M46,M47,M47,M47,M47,M20,M20,M20,M20,M20,M21,M21,M21,M21,M21,M22,M22,M109,M110,M111,M112]
private def ML33 : List Mass := [M17,M49,M49,M50,M50,M50,M51,M51,M51,M51,M27,M27,M27,M27,M27,M28,M28,M28,M28,M28,M29,M29,M113,M114,M115,M116]
private abbrev W9 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,none,none,none,some 0,some 0,some 2,some 1,some 0,some 0,some 2,none,none,none,none,none,some 0,some 0,some 2,none,some 0,some 0,some 3,some 3,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 6,some 5,none,none,none,none,none,none,none,none,some 2,some 1,some 13,some 11,some 2,none,none,none,some 5,some 5,none,none,none,some 15,some 87,some 86,some 16,none,none,none]
private abbrev HS14 : Fin 5 → Shape := ![⟨330,459,100,7648⟩,⟨385,536,117,6580⟩,⟨494,687,148,14810⟩,⟨913,1270,278,27212⟩,⟨2748,3824,824,57698⟩]
private abbrev M124 : Mass := ![281, 9005, 80094, 454648]
private abbrev M125 : Mass := ![281, (5412883 / 1083 : ℚ), 47077, 305347]
private abbrev M126 : Mass := ![(13259592 / 51529 : ℚ), (5412883 / 1083 : ℚ), 47077, 305347]
private def ML34 : List Mass := [M104,M32,M33,M34,M35,M36,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M124,M125,M126]
private abbrev M127 : Mass := ![57698, 3000, 824, 0]
private abbrev M128 : Mass := ![173094, 9000, 2472, 0]
private def ML35 : List Mass := [M17,M45,M45,M46,M46,M46,M47,M47,M47,M47,M20,M20,M20,M20,M20,M21,M21,M21,M21,M21,M22,M22,M127,M128,M128,M112]
private abbrev M129 : Mass := ![0, 0, 57698, 3824]
private abbrev M130 : Mass := ![0, 0, 173094, 11472]
private def ML36 : List Mass := [M17,M49,M49,M50,M50,M50,M51,M51,M51,M51,M27,M27,M27,M27,M27,M28,M28,M28,M28,M28,M29,M29,M129,M130,M130,M116]
private abbrev W10 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,none,none,none,some 0,some 0,some 2,some 1,some 0,some 0,some 2,none,none,none,none,none,some 0,some 0,some 2,none,some 0,some 0,some 3,some 3,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 6,some 5,none,none,none,none,none,none,none,none,some 2,some 1,some 13,some 11,some 2,none,none,none,some 5,some 5,none,none,none,some 15,some 85,some 82,some 16,none,none,none]
private abbrev HS15 : Fin 5 → Shape := ![⟨330,459,100,6334⟩,⟨385,536,117,7638⟩,⟨494,687,148,14810⟩,⟨913,1270,278,27212⟩,⟨2748,3824,824,57698⟩]
private def ML37 : List Mass := [M105,M76,M77,M78,M79,M80,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M124,M125,M126]
private def ML38 : List Mass := [M17,M92,M92,M93,M93,M93,M93,M93,M93,M93,M20,M20,M20,M20,M20,M21,M21,M21,M21,M21,M22,M22,M127,M128,M128,M112]
private def ML39 : List Mass := [M17,M97,M97,M98,M98,M98,M98,M98,M98,M98,M27,M27,M27,M27,M27,M28,M28,M28,M28,M28,M29,M29,M129,M130,M130,M116]
private abbrev W11 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,none,none,some 0,some 0,some 2,some 1,some 0,some 0,some 2,none,none,none,none,none,some 0,some 0,some 2,none,some 0,some 0,some 3,some 3,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 6,some 5,none,none,none,none,none,none,none,none,some 2,some 1,some 13,some 11,some 2,none,none,none,some 5,some 5,none,none,none,some 15,some 85,some 82,some 16,none,none,none]
private abbrev HS16 : Fin 5 → Shape := ![⟨330,459,100,6334⟩,⟨385,536,117,7638⟩,⟨494,687,148,14810⟩,⟨913,1270,278,27212⟩,⟨2748,3824,824,49960⟩]
private def ML40 : List Mass := [M105,M76,M77,M78,M79,M80,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M106,M107,M108]
private def ML41 : List Mass := [M17,M92,M92,M93,M93,M93,M93,M93,M93,M93,M20,M20,M20,M20,M20,M21,M21,M21,M21,M21,M22,M22,M109,M110,M111,M112]
private def ML42 : List Mass := [M17,M97,M97,M98,M98,M98,M98,M98,M98,M98,M27,M27,M27,M27,M27,M28,M28,M28,M28,M28,M29,M29,M113,M114,M115,M116]
private abbrev HS17 : Fin 5 → Shape := ![⟨330,459,100,5462⟩,⟨385,536,117,7638⟩,⟨494,687,148,14810⟩,⟨913,1270,278,27212⟩,⟨2748,3824,824,49960⟩]
private def ML43 : List Mass := [M53,M76,M77,M78,M79,M80,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M106,M107,M108]
private abbrev HS18 : Fin 5 → Shape := ![⟨330,459,100,6334⟩,⟨385,536,117,6580⟩,⟨494,687,148,14810⟩,⟨913,1270,278,27212⟩,⟨2748,3824,824,49960⟩]
private def ML44 : List Mass := [M105,M32,M33,M34,M35,M36,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M106,M107,M108]
private abbrev HS19 : Fin 5 → Shape := ![⟨330,459,100,5462⟩,⟨385,536,117,6580⟩,⟨494,687,148,14810⟩,⟨913,1270,278,27212⟩,⟨2748,3824,824,49960⟩]
private def ML45 : List Mass := [M53,M32,M33,M34,M35,M36,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M106,M107,M108]
private abbrev HS20 : Fin 5 → Shape := ![⟨330,459,100,5462⟩,⟨385,536,117,7638⟩,⟨494,687,148,14810⟩,⟨913,1270,278,27212⟩,⟨2748,3824,824,57698⟩]
private def ML46 : List Mass := [M53,M76,M77,M78,M79,M80,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M124,M125,M126]
private abbrev HS21 : Fin 5 → Shape := ![⟨330,459,100,6334⟩,⟨385,536,117,6580⟩,⟨494,687,148,14810⟩,⟨913,1270,278,27212⟩,⟨2748,3824,824,57698⟩]
private def ML47 : List Mass := [M105,M32,M33,M34,M35,M36,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M124,M125,M126]
private abbrev HS22 : Fin 5 → Shape := ![⟨330,459,100,5462⟩,⟨385,536,117,6580⟩,⟨494,687,148,14810⟩,⟨913,1270,278,27212⟩,⟨2748,3824,824,57698⟩]
private def ML48 : List Mass := [M53,M32,M33,M34,M35,M36,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M124,M125,M126]
private abbrev HS23 : Fin 5 → Shape := ![⟨330,459,100,6334⟩,⟨385,536,117,7638⟩,⟨494,687,148,14810⟩,⟨913,1270,278,27212⟩,⟨2748,3824,824,69242⟩]
private def ML49 : List Mass := [M105,M76,M77,M78,M79,M80,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M14,M118,M119]
private def ML50 : List Mass := [M17,M92,M92,M93,M93,M93,M93,M93,M93,M93,M20,M20,M20,M20,M20,M21,M21,M21,M21,M21,M22,M22,M120,M121,M121,M112]
private def ML51 : List Mass := [M17,M97,M97,M98,M98,M98,M98,M98,M98,M98,M27,M27,M27,M27,M27,M28,M28,M28,M28,M28,M29,M29,M122,M123,M123,M116]
private abbrev HS24 : Fin 5 → Shape := ![⟨330,459,100,6334⟩,⟨385,536,117,6580⟩,⟨494,687,148,14810⟩,⟨913,1270,278,27212⟩,⟨2748,3824,824,69242⟩]
private def ML52 : List Mass := [M105,M32,M33,M34,M35,M36,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M14,M118,M119]
private def ML53 : List Mass := [M17,M45,M45,M46,M46,M46,M47,M47,M47,M47,M20,M20,M20,M20,M20,M21,M21,M21,M21,M21,M22,M22,M120,M121,M121,M112]
private def ML54 : List Mass := [M17,M49,M49,M50,M50,M50,M51,M51,M51,M51,M27,M27,M27,M27,M27,M28,M28,M28,M28,M28,M29,M29,M122,M123,M123,M116]
private abbrev W12 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,none,none,none,some 0,some 0,some 2,some 1,some 0,some 0,some 2,none,none,none,none,none,some 0,some 0,some 2,none,some 0,some 0,some 3,some 3,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 6,some 5,none,none,none,none,none,none,none,none,some 2,some 1,some 13,some 11,some 2,none,none,none,some 5,none,none,none,none,some 15,some 82,some 77,some 16,none,none,none]
private abbrev HS25 : Fin 5 → Shape := ![⟨330,459,100,8946⟩,⟨385,536,117,9228⟩,⟨494,687,148,9024⟩,⟨913,1270,278,27212⟩,⟨2748,3824,824,49960⟩]
private def ML55 : List Mass := [M0,M54,M55,M56,M57,M58,M59,M60,M60,M61,M62,M62,M62,M63,M63,M63,M63,M11,M11,M11,M12,M13,M106,M107,M108]
private abbrev M131 : Mass := ![27212, 1078, 296, 0]
private abbrev M132 : Mass := ![27212, 1617, 444, 0]
private def ML56 : List Mass := [M17,M64,M64,M65,M65,M65,M65,M65,M65,M65,M66,M66,M131,M131,M131,M132,M132,M132,M132,M132,M22,M22,M109,M110,M111,M112]
private abbrev M133 : Mass := ![0, 0, 27212, 1374]
private abbrev M134 : Mass := ![0, 0, 27212, 2061]
private def ML57 : List Mass := [M17,M70,M70,M71,M71,M71,M71,M71,M71,M71,M72,M72,M133,M133,M133,M134,M134,M134,M134,M134,M29,M29,M113,M114,M115,M116]
private abbrev W13 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,none,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,none,none,none,some 0,some 0,some 4,some 4,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 6,some 5,none,none,none,none,none,none,none,none,some 2,some 1,some 13,some 11,some 2,none,none,none,some 5,some 5,none,none,none,some 15,some 87,some 86,some 16,none,none,none]
private abbrev HS26 : Fin 5 → Shape := ![⟨330,459,100,8946⟩,⟨385,536,117,7638⟩,⟨494,687,148,10434⟩,⟨913,1270,278,27212⟩,⟨2748,3824,824,57698⟩]
private def ML58 : List Mass := [M0,M76,M77,M78,M79,M80,M81,M82,M82,M83,M84,M84,M84,M85,M85,M85,M85,M11,M11,M11,M12,M13,M124,M125,M126]
private def ML59 : List Mass := [M17,M92,M92,M93,M93,M93,M93,M93,M93,M93,M94,M94,M131,M131,M131,M95,M95,M95,M95,M95,M22,M22,M127,M128,M128,M112]
private def ML60 : List Mass := [M17,M97,M97,M98,M98,M98,M98,M98,M98,M98,M99,M99,M133,M133,M133,M100,M100,M100,M100,M100,M29,M29,M129,M130,M130,M116]
private abbrev W14 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,none,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,none,none,none,some 0,some 0,some 4,some 3,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 6,some 5,none,none,none,none,none,none,none,none,some 2,some 1,some 13,some 11,some 2,none,none,none,some 5,some 5,none,none,none,some 15,some 85,some 82,some 16,none,none,none]
private abbrev HS27 : Fin 5 → Shape := ![⟨330,459,100,8946⟩,⟨385,536,117,6580⟩,⟨494,687,148,9024⟩,⟨913,1270,278,27212⟩,⟨2748,3824,824,49960⟩]
private def ML61 : List Mass := [M0,M32,M33,M34,M35,M36,M59,M60,M60,M61,M62,M62,M62,M63,M63,M63,M63,M11,M11,M11,M12,M13,M106,M107,M108]
private def ML62 : List Mass := [M17,M45,M45,M46,M46,M46,M46,M46,M46,M46,M102,M102,M131,M131,M131,M132,M132,M132,M132,M132,M22,M22,M109,M110,M111,M112]
private def ML63 : List Mass := [M17,M49,M49,M50,M50,M50,M50,M50,M50,M50,M103,M103,M133,M133,M133,M134,M134,M134,M134,M134,M29,M29,M113,M114,M115,M116]
private abbrev W15 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,none,none,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,none,none,none,some 0,some 0,some 4,some 4,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 6,some 5,none,none,none,none,none,none,none,none,some 2,some 1,some 13,some 11,some 2,none,none,none,some 5,some 5,none,none,none,some 15,some 87,some 86,some 16,none,none,none]
private abbrev HS28 : Fin 5 → Shape := ![⟨330,459,100,5462⟩,⟨385,536,117,6580⟩,⟨494,687,148,9024⟩,⟨913,1270,278,27212⟩,⟨2748,3824,824,49960⟩]
private def ML64 : List Mass := [M53,M32,M33,M34,M35,M36,M59,M60,M60,M61,M62,M62,M62,M63,M63,M63,M63,M11,M11,M11,M12,M13,M106,M107,M108]
private abbrev HS29 : Fin 5 → Shape := ![⟨330,459,100,5462⟩,⟨385,536,117,10840⟩,⟨494,687,148,14810⟩,⟨913,1270,278,16348⟩,⟨2748,3824,824,49960⟩]
private abbrev M135 : Mass := ![9514, 167310, 763096, 5039332]
private def ML65 : List Mass := [M53,M135,M2,M3,M4,M5,M6,M7,M7,M8,M9,M9,M37,M38,M38,M38,M38,M39,M39,M39,M40,M41,M42,M107,M108]
private abbrev M136 : Mass := ![49960, 3000, 824, 0]
private def ML66 : List Mass := [M17,M18,M18,M19,M19,M19,M19,M19,M19,M19,M20,M20,M20,M20,M20,M21,M21,M21,M21,M21,M48,M48,M136,M110,M111,M112]
private abbrev M137 : Mass := ![0, 0, 49960, 3824]
private def ML67 : List Mass := [M17,M25,M25,M26,M26,M26,M26,M26,M26,M26,M27,M27,M27,M27,M27,M28,M28,M28,M28,M28,M52,M52,M137,M114,M115,M116]
private abbrev W16 : List (Option ℕ) := [some 0,some 0,some 0,none,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,some 1,none,some 0,some 0,some 2,some 1,some 0,some 0,some 2,none,none,none,none,none,some 0,some 0,some 2,none,some 0,some 0,some 3,some 3,none,none,none,none,none,some 0,some 3,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 7,some 6,none,none,none,none,none,none,none,none,some 2,some 2,some 14,some 13,some 2,none,none,none,some 5,none,none,none,none,some 15,some 87,some 86,some 16,none,none,none]
private abbrev HS30 : Fin 5 → Shape := ![⟨330,459,100,8946⟩,⟨385,536,117,9228⟩,⟨494,687,148,14810⟩,⟨913,1270,278,16348⟩,⟨2748,3824,824,49960⟩]
private def ML68 : List Mass := [M0,M54,M55,M56,M57,M58,M6,M7,M7,M8,M9,M9,M37,M38,M38,M38,M38,M39,M39,M39,M40,M41,M42,M107,M108]
private def ML69 : List Mass := [M17,M64,M64,M65,M65,M65,M65,M65,M65,M65,M20,M20,M20,M20,M20,M21,M21,M21,M21,M21,M48,M48,M136,M110,M111,M112]
private def ML70 : List Mass := [M17,M70,M70,M71,M71,M71,M71,M71,M71,M71,M27,M27,M27,M27,M27,M28,M28,M28,M28,M28,M52,M52,M137,M114,M115,M116]
private abbrev W17 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,none,none,some 0,some 0,some 2,some 1,some 0,some 0,some 2,none,none,none,none,none,some 0,some 0,some 2,none,some 0,some 0,some 3,some 3,none,none,none,none,none,some 0,some 3,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 7,some 6,none,none,none,none,none,none,none,none,some 2,some 2,some 14,some 13,some 2,none,none,none,some 5,none,none,none,none,some 15,some 87,some 86,some 16,none,none,none]
private abbrev HS31 : Fin 5 → Shape := ![⟨330,459,100,8946⟩,⟨385,536,117,7638⟩,⟨494,687,148,14810⟩,⟨913,1270,278,18992⟩,⟨2748,3824,824,57698⟩]
private abbrev M138 : Mass := ![1151, 20647, 168873, 1105419]
private abbrev M139 : Mass := ![1151, 20647, 168873, 992270]
private def ML71 : List Mass := [M0,M76,M77,M78,M79,M80,M6,M7,M7,M8,M9,M9,M138,M139,M139,M139,M139,M86,M86,M86,M87,M88,M89,M125,M126]
private def ML72 : List Mass := [M17,M92,M92,M93,M93,M93,M93,M93,M93,M93,M20,M20,M20,M20,M20,M21,M21,M21,M21,M21,M48,M48,M127,M128,M128,M112]
private def ML73 : List Mass := [M17,M97,M97,M98,M98,M98,M98,M98,M98,M98,M27,M27,M27,M27,M27,M28,M28,M28,M28,M28,M52,M52,M129,M130,M130,M116]
private abbrev W18 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,none,none,some 0,some 0,some 2,some 1,some 0,some 0,some 2,none,none,none,none,none,some 0,some 0,some 2,none,some 0,some 0,some 3,some 3,none,none,none,none,none,some 0,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 7,some 6,none,none,none,none,none,none,none,none,some 2,some 2,some 14,some 13,some 2,none,none,none,some 5,none,none,none,none,some 15,some 85,some 82,some 16,none,none,none]
private abbrev HS32 : Fin 5 → Shape := ![⟨330,459,100,8946⟩,⟨385,536,117,6580⟩,⟨494,687,148,14810⟩,⟨913,1270,278,16348⟩,⟨2748,3824,824,49960⟩]
private def ML74 : List Mass := [M0,M32,M33,M34,M35,M36,M6,M7,M7,M8,M9,M9,M37,M38,M38,M38,M38,M39,M39,M39,M40,M41,M42,M107,M108]
private def ML75 : List Mass := [M17,M45,M45,M46,M46,M46,M47,M47,M47,M47,M20,M20,M20,M20,M20,M21,M21,M21,M21,M21,M48,M48,M136,M110,M111,M112]
private def ML76 : List Mass := [M17,M49,M49,M50,M50,M50,M51,M51,M51,M51,M27,M27,M27,M27,M27,M28,M28,M28,M28,M28,M52,M52,M137,M114,M115,M116]
private abbrev W19 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,none,none,none,some 0,some 0,some 2,some 1,some 0,some 0,some 2,none,none,none,none,none,some 0,some 0,some 2,none,some 0,some 0,some 3,some 3,none,none,none,none,none,some 0,some 3,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 7,some 6,none,none,none,none,none,none,none,none,some 2,some 2,some 14,some 13,some 2,none,none,none,some 5,none,none,none,none,some 15,some 87,some 86,some 16,none,none,none]
private abbrev HS33 : Fin 5 → Shape := ![⟨330,459,100,6334⟩,⟨385,536,117,7638⟩,⟨494,687,148,14810⟩,⟨913,1270,278,18992⟩,⟨2748,3824,824,57698⟩]
private def ML77 : List Mass := [M105,M76,M77,M78,M79,M80,M6,M7,M7,M8,M9,M9,M138,M139,M139,M139,M139,M86,M86,M86,M87,M88,M89,M125,M126]
private abbrev HS34 : Fin 5 → Shape := ![⟨330,459,100,5462⟩,⟨385,536,117,6580⟩,⟨494,687,148,14810⟩,⟨913,1270,278,16348⟩,⟨2748,3824,824,49960⟩]
private def ML78 : List Mass := [M53,M32,M33,M34,M35,M36,M6,M7,M7,M8,M9,M9,M37,M38,M38,M38,M38,M39,M39,M39,M40,M41,M42,M107,M108]
private abbrev HS35 : Fin 5 → Shape := ![⟨330,459,100,8946⟩,⟨385,536,117,10840⟩,⟨494,687,148,9024⟩,⟨913,1270,278,16348⟩,⟨2748,3824,824,69242⟩]
private abbrev M140 : Mass := ![281, (6024715 / 1083 : ℚ), 50362, 328821]
private abbrev M141 : Mass := ![(13259592 / 51529 : ℚ), (6024715 / 1083 : ℚ), 50362, 328821]
private def ML79 : List Mass := [M0,M1,M2,M3,M4,M5,M59,M60,M60,M61,M62,M62,M62,M63,M63,M63,M63,M39,M39,M39,M40,M41,M42,M140,M141]
private abbrev M142 : Mass := ![21680, 1078, 296, 0]
private def ML80 : List Mass := [M17,M18,M18,M19,M19,M19,M19,M19,M19,M19,M142,M142,M142,M142,M142,M67,M67,M67,M67,M67,M68,M69,M120,M121,M121,M112]
private abbrev M143 : Mass := ![0, 0, 21680, 1374]
private def ML81 : List Mass := [M17,M25,M25,M26,M26,M26,M26,M26,M26,M26,M143,M143,M143,M143,M143,M73,M73,M73,M73,M73,M74,M75,M122,M123,M123,M116]
private abbrev W20 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,some 1,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,none,none,none,some 0,some 0,some 4,some 4,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 7,some 6,none,none,none,none,none,none,none,none,some 2,some 2,some 14,some 13,some 2,none,none,none,some 5,none,none,none,none,some 15,some 82,none,some 16,none,none,none]
private abbrev HS36 : Fin 5 → Shape := ![⟨330,459,100,8946⟩,⟨385,536,117,10840⟩,⟨494,687,148,10434⟩,⟨913,1270,278,22950⟩,⟨2748,3824,824,57698⟩]
private abbrev M144 : Mass := ![727, 10438, 99181, 490934]
private abbrev M145 : Mass := ![541, 8356, 71347, 409428]
private abbrev M146 : Mass := ![379, 8356, 71347, 409428]
private abbrev M147 : Mass := ![281, 8356, 71347, 409428]
private def ML82 : List Mass := [M0,M1,M2,M3,M4,M5,M81,M82,M82,M83,M84,M84,M84,M85,M85,M85,M85,M144,M144,M144,M145,M146,M147,M125,M126]
private abbrev M148 : Mass := ![22950, 1078, 296, 0]
private abbrev M149 : Mass := ![45900, 1984, 556, 0]
private def ML83 : List Mass := [M17,M18,M18,M19,M19,M19,M19,M19,M19,M19,M142,M142,M148,M148,M148,M95,M95,M95,M95,M95,M149,M149,M127,M128,M128,M112]
private abbrev M150 : Mass := ![0, 0, 22950, 1374]
private abbrev M151 : Mass := ![0, 0, 45900, 2540]
private def ML84 : List Mass := [M17,M25,M25,M26,M26,M26,M26,M26,M26,M26,M143,M143,M150,M150,M150,M100,M100,M100,M100,M100,M151,M151,M129,M130,M130,M116]
private abbrev W21 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,some 1,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,none,none,none,some 0,some 0,some 4,some 3,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 6,some 5,none,none,none,none,none,none,none,none,some 2,some 2,some 13,some 12,some 2,none,none,none,some 5,none,none,none,none,some 15,some 85,some 82,some 16,none,none,none]
private abbrev HS37 : Fin 5 → Shape := ![⟨330,459,100,8946⟩,⟨385,536,117,10840⟩,⟨494,687,148,9024⟩,⟨913,1270,278,22950⟩,⟨2748,3824,824,49960⟩]
private def ML85 : List Mass := [M0,M1,M2,M3,M4,M5,M59,M60,M60,M61,M62,M62,M62,M63,M63,M63,M63,M144,M144,M144,M145,M146,M147,M107,M108]
private def ML86 : List Mass := [M17,M18,M18,M19,M19,M19,M19,M19,M19,M19,M142,M142,M148,M148,M148,M67,M67,M67,M67,M67,M149,M149,M136,M110,M111,M112]
private def ML87 : List Mass := [M17,M25,M25,M26,M26,M26,M26,M26,M26,M26,M143,M143,M150,M150,M150,M73,M73,M73,M73,M73,M151,M151,M137,M114,M115,M116]
private abbrev W22 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,some 1,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,none,none,none,some 0,some 0,some 4,some 4,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 6,some 5,none,none,none,none,none,none,none,none,some 2,some 2,some 13,some 12,some 2,none,none,none,some 5,none,none,none,none,some 15,some 87,some 86,some 16,none,none,none]
private abbrev HS38 : Fin 5 → Shape := ![⟨330,459,100,8946⟩,⟨385,536,117,10840⟩,⟨494,687,148,12540⟩,⟨913,1270,278,16348⟩,⟨2748,3824,824,49960⟩]
private abbrev M152 : Mass := ![2071, 28785, 252576, 1167725]
private abbrev M153 : Mass := ![1658, 24833, 218583, 1167725]
private abbrev M154 : Mass := ![1256, 24294, 217649, 1167725]
private abbrev M155 : Mass := ![1151, 18558, 168873, 935986]
private abbrev M156 : Mass := ![1151, 18558, 164374, 935986]
private abbrev M157 : Mass := ![1151, 18558, 164374, 840180]
private def ML88 : List Mass := [M0,M1,M2,M3,M4,M5,M152,M153,M153,M154,M155,M155,M156,M157,M157,M157,M157,M39,M39,M39,M40,M41,M42,M107,M108]
private abbrev M158 : Mass := ![25080, 1078, 296, 0]
private abbrev M159 : Mass := ![37620, 1617, 444, 0]
private abbrev M160 : Mass := ![37620, 1984, 556, 0]
private def ML89 : List Mass := [M17,M18,M18,M19,M19,M19,M19,M19,M19,M19,M158,M158,M158,M158,M158,M159,M159,M159,M159,M159,M160,M160,M136,M110,M111,M112]
private abbrev M161 : Mass := ![0, 0, 25080, 1374]
private abbrev M162 : Mass := ![0, 0, 37620, 2061]
private abbrev M163 : Mass := ![0, 0, 37620, 2540]
private def ML90 : List Mass := [M17,M25,M25,M26,M26,M26,M26,M26,M26,M26,M161,M161,M161,M161,M161,M162,M162,M162,M162,M162,M163,M163,M137,M114,M115,M116]
private abbrev W23 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,some 1,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,some 0,some 2,none,some 0,some 0,some 3,some 3,none,none,none,none,none,none,some 3,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 7,some 6,none,none,none,none,none,none,none,none,some 2,some 2,some 14,some 13,some 2,none,none,none,some 5,none,none,none,none,some 15,some 87,some 86,some 16,none,none,none]
private abbrev HS39 : Fin 5 → Shape := ![⟨330,459,100,8946⟩,⟨385,536,117,10840⟩,⟨494,687,148,9024⟩,⟨913,1270,278,16348⟩,⟨2748,3824,824,57698⟩]
private def ML91 : List Mass := [M0,M1,M2,M3,M4,M5,M59,M60,M60,M61,M62,M62,M62,M63,M63,M63,M63,M39,M39,M39,M40,M41,M42,M125,M126]
private def ML92 : List Mass := [M17,M18,M18,M19,M19,M19,M19,M19,M19,M19,M142,M142,M142,M142,M142,M67,M67,M67,M67,M67,M68,M69,M127,M128,M128,M112]
private def ML93 : List Mass := [M17,M25,M25,M26,M26,M26,M26,M26,M26,M26,M143,M143,M143,M143,M143,M73,M73,M73,M73,M73,M74,M75,M129,M130,M130,M116]
private abbrev W24 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,some 1,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,none,none,none,some 0,some 0,some 4,some 4,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 7,some 6,none,none,none,none,none,none,none,none,some 2,some 2,some 14,some 13,some 2,none,none,none,some 5,none,none,none,none,some 15,some 85,some 82,some 16,none,none,none]
private abbrev HS40 : Fin 5 → Shape := ![⟨330,459,100,8946⟩,⟨385,536,117,10840⟩,⟨494,687,148,9024⟩,⟨913,1270,278,18992⟩,⟨2748,3824,824,49960⟩]
private def ML94 : List Mass := [M0,M1,M2,M3,M4,M5,M59,M60,M60,M61,M62,M62,M62,M63,M63,M63,M63,M86,M86,M86,M87,M88,M89,M107,M108]
private def ML95 : List Mass := [M17,M18,M18,M19,M19,M19,M19,M19,M19,M19,M142,M142,M142,M142,M142,M67,M67,M67,M67,M67,M96,M96,M136,M110,M111,M112]
private def ML96 : List Mass := [M17,M25,M25,M26,M26,M26,M26,M26,M26,M26,M143,M143,M143,M143,M143,M73,M73,M73,M73,M73,M101,M101,M137,M114,M115,M116]
private abbrev W25 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,some 1,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,none,none,none,some 0,some 0,some 4,some 4,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 7,some 6,none,none,none,none,none,none,none,none,some 2,some 2,some 14,some 13,some 2,none,none,none,some 5,none,none,none,none,some 15,some 87,some 86,some 16,none,none,none]
private abbrev HS41 : Fin 5 → Shape := ![⟨330,459,100,8946⟩,⟨385,536,117,10840⟩,⟨494,687,148,9024⟩,⟨913,1270,278,16348⟩,⟨2748,3824,824,49960⟩]
private def ML97 : List Mass := [M0,M1,M2,M3,M4,M5,M59,M60,M60,M61,M62,M62,M62,M63,M63,M63,M63,M39,M39,M39,M40,M41,M42,M107,M108]
private def ML98 : List Mass := [M17,M18,M18,M19,M19,M19,M19,M19,M19,M19,M142,M142,M142,M142,M142,M67,M67,M67,M67,M67,M68,M69,M136,M110,M111,M112]
private def ML99 : List Mass := [M17,M25,M25,M26,M26,M26,M26,M26,M26,M26,M143,M143,M143,M143,M143,M73,M73,M73,M73,M73,M74,M75,M137,M114,M115,M116]
private abbrev HS42 : Fin 5 → Shape := ![⟨330,459,100,8946⟩,⟨385,536,117,10840⟩,⟨494,687,148,9024⟩,⟨913,1270,278,22950⟩,⟨2748,3824,824,69242⟩]
private def ML100 : List Mass := [M0,M1,M2,M3,M4,M5,M59,M60,M60,M61,M62,M62,M62,M63,M63,M63,M63,M144,M144,M144,M145,M146,M147,M118,M119]
private def ML101 : List Mass := [M17,M18,M18,M19,M19,M19,M19,M19,M19,M19,M142,M142,M148,M148,M148,M67,M67,M67,M67,M67,M149,M149,M120,M121,M121,M112]
private def ML102 : List Mass := [M17,M25,M25,M26,M26,M26,M26,M26,M26,M26,M143,M143,M150,M150,M150,M73,M73,M73,M73,M73,M151,M151,M122,M123,M123,M116]
private abbrev W26 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,some 1,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,none,none,none,some 0,some 0,some 4,some 4,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 6,some 5,none,none,none,none,none,none,none,none,some 2,some 2,some 13,some 12,some 2,none,none,none,some 5,none,none,none,none,some 15,some 82,some 77,some 16,none,none,none]
private abbrev HS43 : Fin 5 → Shape := ![⟨330,459,100,7648⟩,⟨385,536,117,10840⟩,⟨494,687,148,9024⟩,⟨913,1270,278,16348⟩,⟨2748,3824,824,69242⟩]
private def ML103 : List Mass := [M104,M117,M2,M3,M4,M5,M59,M60,M60,M61,M62,M62,M62,M63,M63,M63,M63,M39,M39,M39,M40,M41,M42,M140,M141]
private abbrev W27 : List (Option ℕ) := [some 0,some 0,some 0,none,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,some 1,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,none,none,none,some 0,some 0,some 4,some 4,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 7,some 6,none,none,none,none,none,none,none,none,some 2,some 2,some 14,some 13,some 2,none,none,none,some 5,none,none,none,none,some 15,some 82,none,some 16,none,none,none]
private abbrev HS44 : Fin 5 → Shape := ![⟨330,459,100,7648⟩,⟨385,536,117,10840⟩,⟨494,687,148,12540⟩,⟨913,1270,278,22950⟩,⟨2748,3824,824,49960⟩]
private abbrev M164 : Mass := ![1151, 18558, 168873, 840180]
private def ML104 : List Mass := [M104,M117,M2,M3,M4,M5,M152,M153,M153,M154,M155,M155,M155,M164,M164,M164,M164,M144,M144,M144,M145,M146,M147,M107,M108]
private def ML105 : List Mass := [M17,M18,M18,M19,M19,M19,M19,M19,M19,M19,M158,M158,M158,M158,M158,M159,M159,M159,M159,M159,M149,M149,M136,M110,M111,M112]
private def ML106 : List Mass := [M17,M25,M25,M26,M26,M26,M26,M26,M26,M26,M161,M161,M161,M161,M161,M162,M162,M162,M162,M162,M151,M151,M137,M114,M115,M116]
private abbrev W28 : List (Option ℕ) := [some 0,some 0,some 0,none,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,some 1,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,some 0,some 2,none,some 0,some 0,some 3,some 3,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 6,some 5,none,none,none,none,none,none,none,none,some 2,some 2,some 13,some 12,some 2,none,none,none,some 5,none,none,none,none,some 15,some 87,some 86,some 16,none,none,none]
private abbrev HS45 : Fin 5 → Shape := ![⟨330,459,100,7648⟩,⟨385,536,117,10840⟩,⟨494,687,148,9024⟩,⟨913,1270,278,22950⟩,⟨2748,3824,824,49960⟩]
private def ML107 : List Mass := [M104,M117,M2,M3,M4,M5,M59,M60,M60,M61,M62,M62,M62,M63,M63,M63,M63,M144,M144,M144,M145,M146,M147,M107,M108]
private abbrev W29 : List (Option ℕ) := [some 0,some 0,some 0,none,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,some 1,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,none,none,none,some 0,some 0,some 4,some 4,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 6,some 5,none,none,none,none,none,none,none,none,some 2,some 2,some 13,some 12,some 2,none,none,none,some 5,none,none,none,none,some 15,some 87,some 86,some 16,none,none,none]
private abbrev HS46 : Fin 5 → Shape := ![⟨330,459,100,7648⟩,⟨385,536,117,10840⟩,⟨494,687,148,9024⟩,⟨913,1270,278,16348⟩,⟨2748,3824,824,57698⟩]
private def ML108 : List Mass := [M104,M117,M2,M3,M4,M5,M59,M60,M60,M61,M62,M62,M62,M63,M63,M63,M63,M39,M39,M39,M40,M41,M42,M125,M126]
private abbrev W30 : List (Option ℕ) := [some 0,some 0,some 0,none,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,some 1,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,none,none,none,some 0,some 0,some 4,some 4,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 7,some 6,none,none,none,none,none,none,none,none,some 2,some 2,some 14,some 13,some 2,none,none,none,some 5,none,none,none,none,some 15,some 85,some 82,some 16,none,none,none]
private abbrev HS47 : Fin 5 → Shape := ![⟨330,459,100,7648⟩,⟨385,536,117,10840⟩,⟨494,687,148,9024⟩,⟨913,1270,278,16348⟩,⟨2748,3824,824,49960⟩]
private def ML109 : List Mass := [M104,M117,M2,M3,M4,M5,M59,M60,M60,M61,M62,M62,M62,M63,M63,M63,M63,M39,M39,M39,M40,M41,M42,M107,M108]
private abbrev W31 : List (Option ℕ) := [some 0,some 0,some 0,none,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,some 1,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,none,none,none,some 0,some 0,some 4,some 4,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 7,some 6,none,none,none,none,none,none,none,none,some 2,some 2,some 14,some 13,some 2,none,none,none,some 5,none,none,none,none,some 15,some 87,some 86,some 16,none,none,none]
private abbrev HS48 : Fin 5 → Shape := ![⟨330,459,100,6334⟩,⟨385,536,117,10840⟩,⟨494,687,148,10434⟩,⟨913,1270,278,18992⟩,⟨2748,3824,824,57698⟩]
private abbrev M165 : Mass := ![9514, 167310, 763096, 5151472]
private def ML110 : List Mass := [M105,M165,M2,M3,M4,M5,M81,M82,M82,M83,M84,M84,M84,M85,M85,M85,M85,M86,M86,M86,M87,M88,M89,M125,M126]
private def ML111 : List Mass := [M17,M18,M18,M19,M19,M19,M19,M19,M19,M19,M142,M142,M142,M142,M142,M95,M95,M95,M95,M95,M96,M96,M127,M128,M128,M112]
private def ML112 : List Mass := [M17,M25,M25,M26,M26,M26,M26,M26,M26,M26,M143,M143,M143,M143,M143,M100,M100,M100,M100,M100,M101,M101,M129,M130,M130,M116]
private abbrev W32 : List (Option ℕ) := [some 0,some 0,some 0,none,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,some 1,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,none,none,none,some 0,some 0,some 4,some 3,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 7,some 6,none,none,none,none,none,none,none,none,some 2,some 2,some 14,some 13,some 2,none,none,none,some 5,none,none,none,none,some 15,some 85,some 82,some 16,none,none,none]
private abbrev HS49 : Fin 5 → Shape := ![⟨330,459,100,5462⟩,⟨385,536,117,10840⟩,⟨494,687,148,9024⟩,⟨913,1270,278,16348⟩,⟨2748,3824,824,57698⟩]
private def ML113 : List Mass := [M53,M135,M2,M3,M4,M5,M59,M60,M60,M61,M62,M62,M62,M63,M63,M63,M63,M39,M39,M39,M40,M41,M42,M125,M126]
private abbrev HS50 : Fin 5 → Shape := ![⟨330,459,100,6334⟩,⟨385,536,117,10840⟩,⟨494,687,148,10434⟩,⟨913,1270,278,18992⟩,⟨2748,3824,824,49960⟩]
private def ML114 : List Mass := [M105,M165,M2,M3,M4,M5,M81,M82,M82,M83,M84,M84,M84,M85,M85,M85,M85,M86,M86,M86,M87,M88,M89,M107,M108]
private def ML115 : List Mass := [M17,M18,M18,M19,M19,M19,M19,M19,M19,M19,M142,M142,M142,M142,M142,M95,M95,M95,M95,M95,M96,M96,M136,M110,M111,M112]
private def ML116 : List Mass := [M17,M25,M25,M26,M26,M26,M26,M26,M26,M26,M143,M143,M143,M143,M143,M100,M100,M100,M100,M100,M101,M101,M137,M114,M115,M116]
private abbrev W33 : List (Option ℕ) := [some 0,some 0,some 0,none,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,some 1,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,none,none,none,some 0,some 0,some 4,some 3,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 7,some 6,none,none,none,none,none,none,none,none,some 2,some 2,some 14,some 13,some 2,none,none,none,some 5,none,none,none,none,some 15,some 87,some 86,some 16,none,none,none]
private abbrev HS51 : Fin 5 → Shape := ![⟨330,459,100,6334⟩,⟨385,536,117,10840⟩,⟨494,687,148,10434⟩,⟨913,1270,278,16348⟩,⟨2748,3824,824,49960⟩]
private def ML117 : List Mass := [M105,M165,M2,M3,M4,M5,M81,M82,M82,M83,M84,M84,M84,M85,M85,M85,M85,M39,M39,M39,M40,M41,M42,M107,M108]
private def ML118 : List Mass := [M17,M18,M18,M19,M19,M19,M19,M19,M19,M19,M142,M142,M142,M142,M142,M95,M95,M95,M95,M95,M68,M69,M136,M110,M111,M112]
private def ML119 : List Mass := [M17,M25,M25,M26,M26,M26,M26,M26,M26,M26,M143,M143,M143,M143,M143,M100,M100,M100,M100,M100,M74,M75,M137,M114,M115,M116]
private abbrev HS52 : Fin 5 → Shape := ![⟨330,459,100,6334⟩,⟨385,536,117,10840⟩,⟨494,687,148,9024⟩,⟨913,1270,278,16348⟩,⟨2748,3824,824,49960⟩]
private def ML120 : List Mass := [M105,M165,M2,M3,M4,M5,M59,M60,M60,M61,M62,M62,M62,M63,M63,M63,M63,M39,M39,M39,M40,M41,M42,M107,M108]
private abbrev HS53 : Fin 5 → Shape := ![⟨330,459,100,5462⟩,⟨385,536,117,10840⟩,⟨494,687,148,9024⟩,⟨913,1270,278,16348⟩,⟨2748,3824,824,49960⟩]
private def ML121 : List Mass := [M53,M135,M2,M3,M4,M5,M59,M60,M60,M61,M62,M62,M62,M63,M63,M63,M63,M39,M39,M39,M40,M41,M42,M107,M108]
private abbrev HS54 : Fin 5 → Shape := ![⟨330,459,100,5462⟩,⟨385,536,117,10840⟩,⟨494,687,148,10434⟩,⟨913,1270,278,22950⟩,⟨2748,3824,824,69242⟩]
private def ML122 : List Mass := [M53,M135,M2,M3,M4,M5,M81,M82,M82,M83,M84,M84,M84,M85,M85,M85,M85,M144,M144,M144,M145,M146,M147,M118,M119]
private def ML123 : List Mass := [M17,M18,M18,M19,M19,M19,M19,M19,M19,M19,M142,M142,M148,M148,M148,M95,M95,M95,M95,M95,M149,M149,M120,M121,M121,M112]
private def ML124 : List Mass := [M17,M25,M25,M26,M26,M26,M26,M26,M26,M26,M143,M143,M150,M150,M150,M100,M100,M100,M100,M100,M151,M151,M122,M123,M123,M116]
private abbrev W34 : List (Option ℕ) := [some 0,some 0,some 0,none,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,some 1,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,none,none,none,some 0,some 0,some 4,some 3,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 6,some 5,none,none,none,none,none,none,none,none,some 2,some 2,some 13,some 12,some 2,none,none,none,some 5,none,none,none,none,some 15,some 82,some 77,some 16,none,none,none]
private abbrev HS55 : Fin 5 → Shape := ![⟨330,459,100,8946⟩,⟨385,536,117,6580⟩,⟨494,687,148,12540⟩,⟨913,1270,278,22950⟩,⟨2748,3824,824,69242⟩]
private def ML125 : List Mass := [M0,M32,M33,M34,M35,M36,M152,M153,M153,M154,M155,M155,M155,M164,M164,M164,M164,M144,M144,M144,M145,M146,M147,M118,M119]
private def ML126 : List Mass := [M17,M45,M45,M46,M46,M46,M46,M46,M46,M46,M158,M158,M158,M158,M158,M159,M159,M159,M159,M159,M149,M149,M120,M121,M121,M112]
private def ML127 : List Mass := [M17,M49,M49,M50,M50,M50,M50,M50,M50,M50,M161,M161,M161,M161,M161,M162,M162,M162,M162,M162,M151,M151,M122,M123,M123,M116]
private abbrev W35 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,none,none,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,some 0,some 2,none,some 0,some 0,some 3,some 3,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 6,some 5,none,none,none,none,none,none,none,none,some 2,some 2,some 13,some 12,some 2,none,none,none,some 5,none,none,none,none,some 15,some 82,some 77,some 16,none,none,none]
private abbrev HS56 : Fin 5 → Shape := ![⟨330,459,100,8946⟩,⟨385,536,117,6580⟩,⟨494,687,148,10434⟩,⟨913,1270,278,22950⟩,⟨2748,3824,824,69242⟩]
private def ML128 : List Mass := [M0,M32,M33,M34,M35,M36,M81,M82,M82,M83,M84,M84,M84,M85,M85,M85,M85,M144,M144,M144,M145,M146,M147,M118,M119]
private def ML129 : List Mass := [M17,M45,M45,M46,M46,M46,M46,M46,M46,M46,M94,M94,M148,M148,M148,M95,M95,M95,M95,M95,M149,M149,M120,M121,M121,M112]
private def ML130 : List Mass := [M17,M49,M49,M50,M50,M50,M50,M50,M50,M50,M99,M99,M150,M150,M150,M100,M100,M100,M100,M100,M151,M151,M122,M123,M123,M116]
private abbrev W36 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,none,none,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,none,none,none,some 0,some 0,some 4,some 3,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 6,some 5,none,none,none,none,none,none,none,none,some 2,some 2,some 13,some 12,some 2,none,none,none,some 5,none,none,none,none,some 15,some 82,some 77,some 16,none,none,none]
private abbrev HS57 : Fin 5 → Shape := ![⟨330,459,100,7648⟩,⟨385,536,117,9228⟩,⟨494,687,148,10434⟩,⟨913,1270,278,18992⟩,⟨2748,3824,824,69242⟩]
private def ML131 : List Mass := [M104,M54,M55,M56,M57,M58,M81,M82,M82,M83,M84,M84,M84,M85,M85,M85,M85,M86,M86,M86,M87,M88,M89,M118,M119]
private def ML132 : List Mass := [M17,M64,M64,M65,M65,M65,M65,M65,M65,M65,M94,M94,M94,M94,M94,M95,M95,M95,M95,M95,M96,M96,M120,M121,M121,M112]
private def ML133 : List Mass := [M17,M70,M70,M71,M71,M71,M71,M71,M71,M71,M99,M99,M99,M99,M99,M100,M100,M100,M100,M100,M101,M101,M122,M123,M123,M116]
private abbrev W37 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,none,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,none,none,none,some 0,some 0,some 4,some 3,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 7,some 6,none,none,none,none,none,none,none,none,some 2,some 2,some 14,some 13,some 2,none,none,none,some 5,none,none,none,none,some 15,some 82,some 77,some 16,none,none,none]
private abbrev HS58 : Fin 5 → Shape := ![⟨330,459,100,7648⟩,⟨385,536,117,9228⟩,⟨494,687,148,9024⟩,⟨913,1270,278,16348⟩,⟨2748,3824,824,69242⟩]
private def ML134 : List Mass := [M104,M54,M55,M56,M57,M58,M59,M60,M60,M61,M62,M62,M62,M63,M63,M63,M63,M39,M39,M39,M40,M41,M42,M140,M141]
private def ML135 : List Mass := [M17,M64,M64,M65,M65,M65,M65,M65,M65,M65,M66,M66,M66,M66,M66,M67,M67,M67,M67,M67,M68,M69,M120,M121,M121,M112]
private def ML136 : List Mass := [M17,M70,M70,M71,M71,M71,M71,M71,M71,M71,M72,M72,M72,M72,M72,M73,M73,M73,M73,M73,M74,M75,M122,M123,M123,M116]
private abbrev W38 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,none,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,none,none,none,some 0,some 0,some 4,some 4,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 7,some 6,none,none,none,none,none,none,none,none,some 2,some 2,some 14,some 13,some 2,none,none,none,some 5,none,none,none,none,some 15,some 82,none,some 16,none,none,none]
private abbrev HS59 : Fin 5 → Shape := ![⟨330,459,100,7648⟩,⟨385,536,117,9228⟩,⟨494,687,148,12540⟩,⟨913,1270,278,22950⟩,⟨2748,3824,824,49960⟩]
private def ML137 : List Mass := [M104,M54,M55,M56,M57,M58,M152,M153,M153,M154,M155,M155,M155,M164,M164,M164,M164,M144,M144,M144,M145,M146,M147,M107,M108]
private def ML138 : List Mass := [M17,M64,M64,M65,M65,M65,M65,M65,M65,M65,M158,M158,M158,M158,M158,M159,M159,M159,M159,M159,M149,M149,M136,M110,M111,M112]
private def ML139 : List Mass := [M17,M70,M70,M71,M71,M71,M71,M71,M71,M71,M161,M161,M161,M161,M161,M162,M162,M162,M162,M162,M151,M151,M137,M114,M115,M116]
private abbrev W39 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,none,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,some 0,some 2,none,some 0,some 0,some 3,some 3,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 6,some 5,none,none,none,none,none,none,none,none,some 2,some 2,some 13,some 12,some 2,none,none,none,some 5,none,none,none,none,some 15,some 87,some 86,some 16,none,none,none]
private abbrev HS60 : Fin 5 → Shape := ![⟨330,459,100,7648⟩,⟨385,536,117,9228⟩,⟨494,687,148,10434⟩,⟨913,1270,278,22950⟩,⟨2748,3824,824,57698⟩]
private def ML140 : List Mass := [M104,M54,M55,M56,M57,M58,M81,M82,M82,M83,M84,M84,M84,M85,M85,M85,M85,M144,M144,M144,M145,M146,M147,M125,M126]
private def ML141 : List Mass := [M17,M64,M64,M65,M65,M65,M65,M65,M65,M65,M94,M94,M148,M148,M148,M95,M95,M95,M95,M95,M149,M149,M127,M128,M128,M112]
private def ML142 : List Mass := [M17,M70,M70,M71,M71,M71,M71,M71,M71,M71,M99,M99,M150,M150,M150,M100,M100,M100,M100,M100,M151,M151,M129,M130,M130,M116]
private abbrev W40 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,none,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,none,none,none,some 0,some 0,some 4,some 3,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 6,some 5,none,none,none,none,none,none,none,none,some 2,some 2,some 13,some 12,some 2,none,none,none,some 5,none,none,none,none,some 15,some 85,some 82,some 16,none,none,none]
private abbrev HS61 : Fin 5 → Shape := ![⟨330,459,100,7648⟩,⟨385,536,117,9228⟩,⟨494,687,148,9024⟩,⟨913,1270,278,22950⟩,⟨2748,3824,824,49960⟩]
private def ML143 : List Mass := [M104,M54,M55,M56,M57,M58,M59,M60,M60,M61,M62,M62,M62,M63,M63,M63,M63,M144,M144,M144,M145,M146,M147,M107,M108]
private def ML144 : List Mass := [M17,M64,M64,M65,M65,M65,M65,M65,M65,M65,M66,M66,M148,M148,M148,M67,M67,M67,M67,M67,M149,M149,M136,M110,M111,M112]
private def ML145 : List Mass := [M17,M70,M70,M71,M71,M71,M71,M71,M71,M71,M72,M72,M150,M150,M150,M73,M73,M73,M73,M73,M151,M151,M137,M114,M115,M116]
private abbrev W41 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,none,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,none,none,none,some 0,some 0,some 4,some 4,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 6,some 5,none,none,none,none,none,none,none,none,some 2,some 2,some 13,some 12,some 2,none,none,none,some 5,none,none,none,none,some 15,some 87,some 86,some 16,none,none,none]
private abbrev HS62 : Fin 5 → Shape := ![⟨330,459,100,7648⟩,⟨385,536,117,9228⟩,⟨494,687,148,12540⟩,⟨913,1270,278,16348⟩,⟨2748,3824,824,49960⟩]
private def ML146 : List Mass := [M104,M54,M55,M56,M57,M58,M152,M153,M153,M154,M155,M155,M156,M157,M157,M157,M157,M39,M39,M39,M40,M41,M42,M107,M108]
private def ML147 : List Mass := [M17,M64,M64,M65,M65,M65,M65,M65,M65,M65,M158,M158,M158,M158,M158,M159,M159,M159,M159,M159,M160,M160,M136,M110,M111,M112]
private def ML148 : List Mass := [M17,M70,M70,M71,M71,M71,M71,M71,M71,M71,M161,M161,M161,M161,M161,M162,M162,M162,M162,M162,M163,M163,M137,M114,M115,M116]
private abbrev W42 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,none,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,some 0,some 2,none,some 0,some 0,some 3,some 3,none,none,none,none,none,none,some 3,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 7,some 6,none,none,none,none,none,none,none,none,some 2,some 2,some 14,some 13,some 2,none,none,none,some 5,none,none,none,none,some 15,some 87,some 86,some 16,none,none,none]
private abbrev HS63 : Fin 5 → Shape := ![⟨330,459,100,7648⟩,⟨385,536,117,9228⟩,⟨494,687,148,10434⟩,⟨913,1270,278,18992⟩,⟨2748,3824,824,57698⟩]
private def ML149 : List Mass := [M104,M54,M55,M56,M57,M58,M81,M82,M82,M83,M84,M84,M84,M85,M85,M85,M85,M86,M86,M86,M87,M88,M89,M125,M126]
private def ML150 : List Mass := [M17,M64,M64,M65,M65,M65,M65,M65,M65,M65,M94,M94,M94,M94,M94,M95,M95,M95,M95,M95,M96,M96,M127,M128,M128,M112]
private def ML151 : List Mass := [M17,M70,M70,M71,M71,M71,M71,M71,M71,M71,M99,M99,M99,M99,M99,M100,M100,M100,M100,M100,M101,M101,M129,M130,M130,M116]
private abbrev W43 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,none,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,none,none,none,some 0,some 0,some 4,some 3,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 7,some 6,none,none,none,none,none,none,none,none,some 2,some 2,some 14,some 13,some 2,none,none,none,some 5,none,none,none,none,some 15,some 85,some 82,some 16,none,none,none]
private abbrev HS64 : Fin 5 → Shape := ![⟨330,459,100,7648⟩,⟨385,536,117,9228⟩,⟨494,687,148,9024⟩,⟨913,1270,278,16348⟩,⟨2748,3824,824,49960⟩]
private def ML152 : List Mass := [M104,M54,M55,M56,M57,M58,M59,M60,M60,M61,M62,M62,M62,M63,M63,M63,M63,M39,M39,M39,M40,M41,M42,M107,M108]
private def ML153 : List Mass := [M17,M64,M64,M65,M65,M65,M65,M65,M65,M65,M66,M66,M66,M66,M66,M67,M67,M67,M67,M67,M68,M69,M136,M110,M111,M112]
private def ML154 : List Mass := [M17,M70,M70,M71,M71,M71,M71,M71,M71,M71,M72,M72,M72,M72,M72,M73,M73,M73,M73,M73,M74,M75,M137,M114,M115,M116]
private abbrev W44 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,none,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,none,none,none,some 0,some 0,some 4,some 4,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 7,some 6,none,none,none,none,none,none,none,none,some 2,some 2,some 14,some 13,some 2,none,none,none,some 5,none,none,none,none,some 15,some 87,some 86,some 16,none,none,none]
private abbrev HS65 : Fin 5 → Shape := ![⟨330,459,100,7648⟩,⟨385,536,117,6580⟩,⟨494,687,148,12540⟩,⟨913,1270,278,22950⟩,⟨2748,3824,824,69242⟩]
private def ML155 : List Mass := [M104,M32,M33,M34,M35,M36,M152,M153,M153,M154,M155,M155,M155,M164,M164,M164,M164,M144,M144,M144,M145,M146,M147,M118,M119]
private abbrev HS66 : Fin 5 → Shape := ![⟨330,459,100,6334⟩,⟨385,536,117,7638⟩,⟨494,687,148,10434⟩,⟨913,1270,278,18992⟩,⟨2748,3824,824,57698⟩]
private def ML156 : List Mass := [M105,M76,M77,M78,M79,M80,M81,M82,M82,M83,M84,M84,M84,M85,M85,M85,M85,M86,M86,M86,M87,M88,M89,M125,M126]
private def ML157 : List Mass := [M17,M92,M92,M93,M93,M93,M93,M93,M93,M93,M94,M94,M94,M94,M94,M95,M95,M95,M95,M95,M96,M96,M127,M128,M128,M112]
private def ML158 : List Mass := [M17,M97,M97,M98,M98,M98,M98,M98,M98,M98,M99,M99,M99,M99,M99,M100,M100,M100,M100,M100,M101,M101,M129,M130,M130,M116]
private abbrev HS67 : Fin 5 → Shape := ![⟨330,459,100,6334⟩,⟨385,536,117,7638⟩,⟨494,687,148,10434⟩,⟨913,1270,278,18992⟩,⟨2748,3824,824,49960⟩]
private def ML159 : List Mass := [M105,M76,M77,M78,M79,M80,M81,M82,M82,M83,M84,M84,M84,M85,M85,M85,M85,M86,M86,M86,M87,M88,M89,M107,M108]
private def ML160 : List Mass := [M17,M92,M92,M93,M93,M93,M93,M93,M93,M93,M94,M94,M94,M94,M94,M95,M95,M95,M95,M95,M96,M96,M136,M110,M111,M112]
private def ML161 : List Mass := [M17,M97,M97,M98,M98,M98,M98,M98,M98,M98,M99,M99,M99,M99,M99,M100,M100,M100,M100,M100,M101,M101,M137,M114,M115,M116]
private abbrev W45 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,none,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,none,none,none,some 0,some 0,some 4,some 3,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 7,some 6,none,none,none,none,none,none,none,none,some 2,some 2,some 14,some 13,some 2,none,none,none,some 5,none,none,none,none,some 15,some 87,some 86,some 16,none,none,none]
private abbrev HS68 : Fin 5 → Shape := ![⟨330,459,100,6334⟩,⟨385,536,117,7638⟩,⟨494,687,148,10434⟩,⟨913,1270,278,16348⟩,⟨2748,3824,824,49960⟩]
private def ML162 : List Mass := [M105,M76,M77,M78,M79,M80,M81,M82,M82,M83,M84,M84,M84,M85,M85,M85,M85,M39,M39,M39,M40,M41,M42,M107,M108]
private def ML163 : List Mass := [M17,M92,M92,M93,M93,M93,M93,M93,M93,M93,M94,M94,M94,M94,M94,M95,M95,M95,M95,M95,M68,M69,M136,M110,M111,M112]
private def ML164 : List Mass := [M17,M97,M97,M98,M98,M98,M98,M98,M98,M98,M99,M99,M99,M99,M99,M100,M100,M100,M100,M100,M74,M75,M137,M114,M115,M116]
private abbrev HS69 : Fin 5 → Shape := ![⟨330,459,100,6334⟩,⟨385,536,117,7638⟩,⟨494,687,148,9024⟩,⟨913,1270,278,16348⟩,⟨2748,3824,824,49960⟩]
private def ML165 : List Mass := [M105,M76,M77,M78,M79,M80,M59,M60,M60,M61,M62,M62,M62,M63,M63,M63,M63,M39,M39,M39,M40,M41,M42,M107,M108]
private def ML166 : List Mass := [M17,M92,M92,M93,M93,M93,M93,M93,M93,M93,M102,M102,M102,M102,M102,M67,M67,M67,M67,M67,M68,M69,M136,M110,M111,M112]
private def ML167 : List Mass := [M17,M97,M97,M98,M98,M98,M98,M98,M98,M98,M103,M103,M103,M103,M103,M73,M73,M73,M73,M73,M74,M75,M137,M114,M115,M116]
private abbrev HS70 : Fin 5 → Shape := ![⟨330,459,100,5462⟩,⟨385,536,117,7638⟩,⟨494,687,148,9024⟩,⟨913,1270,278,16348⟩,⟨2748,3824,824,49960⟩]
private def ML168 : List Mass := [M53,M76,M77,M78,M79,M80,M59,M60,M60,M61,M62,M62,M62,M63,M63,M63,M63,M39,M39,M39,M40,M41,M42,M107,M108]
private abbrev HS71 : Fin 5 → Shape := ![⟨330,459,100,6334⟩,⟨385,536,117,6580⟩,⟨494,687,148,9024⟩,⟨913,1270,278,16348⟩,⟨2748,3824,824,49960⟩]
private def ML169 : List Mass := [M105,M32,M33,M34,M35,M36,M59,M60,M60,M61,M62,M62,M62,M63,M63,M63,M63,M39,M39,M39,M40,M41,M42,M107,M108]
private def ML170 : List Mass := [M17,M45,M45,M46,M46,M46,M46,M46,M46,M46,M102,M102,M102,M102,M102,M67,M67,M67,M67,M67,M68,M69,M136,M110,M111,M112]
private def ML171 : List Mass := [M17,M49,M49,M50,M50,M50,M50,M50,M50,M50,M103,M103,M103,M103,M103,M73,M73,M73,M73,M73,M74,M75,M137,M114,M115,M116]
private abbrev W46 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,none,none,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,none,none,none,some 0,some 0,some 4,some 4,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 7,some 6,none,none,none,none,none,none,none,none,some 2,some 2,some 14,some 13,some 2,none,none,none,some 5,none,none,none,none,some 15,some 87,some 86,some 16,none,none,none]
private abbrev HS72 : Fin 5 → Shape := ![⟨330,459,100,5462⟩,⟨385,536,117,6580⟩,⟨494,687,148,9024⟩,⟨913,1270,278,16348⟩,⟨2748,3824,824,49960⟩]
private def ML172 : List Mass := [M53,M32,M33,M34,M35,M36,M59,M60,M60,M61,M62,M62,M62,M63,M63,M63,M63,M39,M39,M39,M40,M41,M42,M107,M108]
private abbrev HS73 : Fin 5 → Shape := ![⟨330,459,100,5462⟩,⟨385,536,117,6580⟩,⟨494,687,148,12540⟩,⟨913,1270,278,22950⟩,⟨2748,3824,824,69242⟩]
private def ML173 : List Mass := [M53,M32,M33,M34,M35,M36,M152,M153,M153,M154,M155,M155,M155,M164,M164,M164,M164,M144,M144,M144,M145,M146,M147,M118,M119]
private abbrev HS74 : Fin 5 → Shape := ![⟨330,459,100,7648⟩,⟨385,536,117,9228⟩,⟨494,687,148,9024⟩,⟨913,1270,278,22950⟩,⟨2748,3824,824,69242⟩]
private def ML174 : List Mass := [M104,M54,M55,M56,M57,M58,M59,M60,M60,M61,M62,M62,M62,M63,M63,M63,M63,M144,M144,M144,M145,M146,M147,M118,M119]
private def ML175 : List Mass := [M17,M64,M64,M65,M65,M65,M65,M65,M65,M65,M66,M66,M148,M148,M148,M67,M67,M67,M67,M67,M149,M149,M120,M121,M121,M112]
private def ML176 : List Mass := [M17,M70,M70,M71,M71,M71,M71,M71,M71,M71,M72,M72,M150,M150,M150,M73,M73,M73,M73,M73,M151,M151,M122,M123,M123,M116]
private abbrev W47 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,none,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,none,none,none,some 0,some 0,some 4,some 4,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 6,some 5,none,none,none,none,none,none,none,none,some 2,some 2,some 13,some 12,some 2,none,none,none,some 5,none,none,none,none,some 15,some 82,some 77,some 16,none,none,none]
private abbrev HS75 : Fin 5 → Shape := ![⟨330,459,100,7648⟩,⟨385,536,117,9228⟩,⟨494,687,148,12540⟩,⟨913,1270,278,16348⟩,⟨2748,3824,824,69242⟩]
private def ML177 : List Mass := [M104,M54,M55,M56,M57,M58,M152,M153,M153,M154,M155,M155,M156,M157,M157,M157,M157,M39,M39,M39,M40,M41,M42,M140,M141]
private def ML178 : List Mass := [M17,M64,M64,M65,M65,M65,M65,M65,M65,M65,M158,M158,M158,M158,M158,M159,M159,M159,M159,M159,M160,M160,M120,M121,M121,M112]
private def ML179 : List Mass := [M17,M70,M70,M71,M71,M71,M71,M71,M71,M71,M161,M161,M161,M161,M161,M162,M162,M162,M162,M162,M163,M163,M122,M123,M123,M116]
private abbrev W48 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,none,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,some 0,some 2,none,some 0,some 0,some 3,some 3,none,none,none,none,none,none,some 3,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 7,some 6,none,none,none,none,none,none,none,none,some 2,some 2,some 14,some 13,some 2,none,none,none,some 5,none,none,none,none,some 15,some 82,none,some 16,none,none,none]
private abbrev HS76 : Fin 5 → Shape := ![⟨330,459,100,6334⟩,⟨385,536,117,6580⟩,⟨494,687,148,14810⟩,⟨913,1270,278,27212⟩,⟨2748,3824,824,81542⟩]
private def ML180 : List Mass := [M105,M32,M33,M34,M35,M36,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M14,M15,M16]
private def ML181 : List Mass := [M17,M45,M45,M46,M46,M46,M47,M47,M47,M47,M20,M20,M20,M20,M20,M21,M21,M21,M21,M21,M22,M22,M23,M24,M24,M24]
private def ML182 : List Mass := [M17,M49,M49,M50,M50,M50,M51,M51,M51,M51,M27,M27,M27,M27,M27,M28,M28,M28,M28,M28,M29,M29,M30,M31,M31,M31]
private abbrev W49 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,none,none,none,some 0,some 0,some 2,some 1,some 0,some 0,some 2,none,none,none,none,none,some 0,some 0,some 2,none,some 0,some 0,some 3,some 3,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 6,some 5,none,none,none,none,none,none,none,none,some 2,some 1,some 13,some 11,some 2,none,none,none,some 5,none,none,none,none,some 15,some 79,some 73,some 16,none,none,none]
private abbrev HS77 : Fin 5 → Shape := ![⟨330,459,100,8946⟩,⟨385,536,117,6580⟩,⟨494,687,148,9024⟩,⟨913,1270,278,27212⟩,⟨2748,3824,824,81542⟩]
private def ML183 : List Mass := [M0,M32,M33,M34,M35,M36,M59,M60,M60,M61,M62,M62,M62,M63,M63,M63,M63,M11,M11,M11,M12,M13,M14,M15,M16]
private def ML184 : List Mass := [M17,M45,M45,M46,M46,M46,M46,M46,M46,M46,M102,M102,M131,M131,M131,M132,M132,M132,M132,M132,M22,M22,M23,M24,M24,M24]
private def ML185 : List Mass := [M17,M49,M49,M50,M50,M50,M50,M50,M50,M50,M103,M103,M133,M133,M133,M134,M134,M134,M134,M134,M29,M29,M30,M31,M31,M31]
private abbrev W50 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,none,none,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,none,none,none,some 0,some 0,some 4,some 4,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 6,some 5,none,none,none,none,none,none,none,none,some 2,some 1,some 13,some 11,some 2,none,none,none,some 5,none,none,none,none,some 15,some 79,some 73,some 16,none,none,none]
private abbrev HS78 : Fin 5 → Shape := ![⟨330,459,100,5462⟩,⟨385,536,117,6580⟩,⟨494,687,148,9024⟩,⟨913,1270,278,27212⟩,⟨2748,3824,824,81542⟩]
private def ML186 : List Mass := [M53,M32,M33,M34,M35,M36,M59,M60,M60,M61,M62,M62,M62,M63,M63,M63,M63,M11,M11,M11,M12,M13,M14,M15,M16]
private abbrev HS79 : Fin 5 → Shape := ![⟨385,536,117,10840⟩,⟨385,536,117,10840⟩,⟨494,687,148,12540⟩,⟨913,1270,278,22950⟩,⟨2748,3824,824,81542⟩]
private abbrev M166 : Mass := ![17704, 233413, 1085392, 6097732]
private def ML187 : List Mass := [M166,M1,M2,M3,M4,M5,M152,M153,M153,M154,M155,M155,M155,M164,M164,M164,M164,M144,M144,M144,M145,M146,M147,M15,M16]
private def ML188 : List Mass := [M17,M18,M18,M19,M19,M19,M19,M19,M19,M19,M158,M158,M158,M158,M158,M159,M159,M159,M159,M159,M149,M149,M23,M24,M24,M24]
private def ML189 : List Mass := [M17,M25,M25,M26,M26,M26,M26,M26,M26,M26,M161,M161,M161,M161,M161,M162,M162,M162,M162,M162,M151,M151,M30,M31,M31,M31]
private abbrev W51 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,some 1,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,some 0,some 2,none,some 0,some 0,some 3,some 3,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 6,some 5,none,none,none,none,none,none,none,none,some 2,some 2,some 13,some 12,some 2,none,none,none,some 5,none,none,none,none,some 15,some 79,some 73,some 16,none,none,none]
private abbrev HS80 : Fin 5 → Shape := ![⟨385,536,117,9228⟩,⟨385,536,117,9228⟩,⟨494,687,148,14810⟩,⟨913,1270,278,27212⟩,⟨2748,3824,824,69242⟩]
private abbrev M167 : Mass := ![17704, 226965, 1049928, 5759212]
private def ML190 : List Mass := [M167,M54,M55,M56,M57,M58,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M14,M118,M119]
private abbrev HS81 : Fin 5 → Shape := ![⟨385,536,117,9228⟩,⟨385,536,117,9228⟩,⟨494,687,148,14810⟩,⟨913,1270,278,27212⟩,⟨2748,3824,824,49960⟩]
private def ML191 : List Mass := [M167,M54,M55,M56,M57,M58,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M106,M107,M108]
private abbrev HS82 : Fin 5 → Shape := ![⟨385,536,117,8946⟩,⟨385,536,117,7638⟩,⟨494,687,148,14810⟩,⟨913,1270,278,27212⟩,⟨2748,3824,824,49960⟩]
private def ML192 : List Mass := [M0,M76,M77,M78,M79,M80,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M106,M107,M108]
private abbrev HS83 : Fin 5 → Shape := ![⟨385,536,117,8946⟩,⟨385,536,117,6580⟩,⟨494,687,148,14810⟩,⟨913,1270,278,27212⟩,⟨2748,3824,824,49960⟩]
private def ML193 : List Mass := [M0,M32,M33,M34,M35,M36,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M106,M107,M108]
private abbrev HS84 : Fin 5 → Shape := ![⟨385,536,117,10840⟩,⟨385,536,117,10840⟩,⟨494,687,148,12540⟩,⟨913,1270,278,27212⟩,⟨2748,3824,824,69242⟩]
private def ML194 : List Mass := [M166,M1,M2,M3,M4,M5,M152,M153,M153,M154,M155,M155,M155,M164,M164,M164,M164,M11,M11,M11,M12,M13,M14,M118,M119]
private def ML195 : List Mass := [M17,M18,M18,M19,M19,M19,M19,M19,M19,M19,M158,M158,M131,M131,M131,M159,M159,M159,M159,M159,M22,M22,M120,M121,M121,M112]
private def ML196 : List Mass := [M17,M25,M25,M26,M26,M26,M26,M26,M26,M26,M161,M161,M133,M133,M133,M162,M162,M162,M162,M162,M29,M29,M122,M123,M123,M116]
private abbrev W52 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,some 1,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,some 0,some 2,none,some 0,some 0,some 3,some 3,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 6,some 5,none,none,none,none,none,none,none,none,some 2,some 1,some 13,some 11,some 2,none,none,none,some 5,none,none,none,none,some 15,some 82,some 77,some 16,none,none,none]
private abbrev HS85 : Fin 5 → Shape := ![⟨385,536,117,10840⟩,⟨385,536,117,10840⟩,⟨494,687,148,12540⟩,⟨913,1270,278,27212⟩,⟨2748,3824,824,49960⟩]
private def ML197 : List Mass := [M166,M1,M2,M3,M4,M5,M152,M153,M153,M154,M155,M155,M155,M164,M164,M164,M164,M11,M11,M11,M12,M13,M106,M107,M108]
private def ML198 : List Mass := [M17,M18,M18,M19,M19,M19,M19,M19,M19,M19,M158,M158,M131,M131,M131,M159,M159,M159,M159,M159,M22,M22,M109,M110,M111,M112]
private def ML199 : List Mass := [M17,M25,M25,M26,M26,M26,M26,M26,M26,M26,M161,M161,M133,M133,M133,M162,M162,M162,M162,M162,M29,M29,M113,M114,M115,M116]
private abbrev W53 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,some 1,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,some 0,some 2,none,some 0,some 0,some 3,some 3,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 6,some 5,none,none,none,none,none,none,none,none,some 2,some 1,some 13,some 11,some 2,none,none,none,some 5,some 5,none,none,none,some 15,some 87,some 86,some 16,none,none,none]
private abbrev HS86 : Fin 5 → Shape := ![⟨385,536,117,10840⟩,⟨385,536,117,10840⟩,⟨494,687,148,10434⟩,⟨913,1270,278,27212⟩,⟨2748,3824,824,57698⟩]
private def ML200 : List Mass := [M166,M1,M2,M3,M4,M5,M81,M82,M82,M83,M84,M84,M84,M85,M85,M85,M85,M11,M11,M11,M12,M13,M124,M125,M126]
private def ML201 : List Mass := [M17,M18,M18,M19,M19,M19,M19,M19,M19,M19,M142,M142,M131,M131,M131,M95,M95,M95,M95,M95,M22,M22,M127,M128,M128,M112]
private def ML202 : List Mass := [M17,M25,M25,M26,M26,M26,M26,M26,M26,M26,M143,M143,M133,M133,M133,M100,M100,M100,M100,M100,M29,M29,M129,M130,M130,M116]
private abbrev W54 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,some 1,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,none,none,none,some 0,some 0,some 4,some 3,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 6,some 5,none,none,none,none,none,none,none,none,some 2,some 1,some 13,some 11,some 2,none,none,none,some 5,some 5,none,none,none,some 15,some 85,some 82,some 16,none,none,none]
private abbrev HS87 : Fin 5 → Shape := ![⟨385,536,117,10840⟩,⟨385,536,117,10840⟩,⟨494,687,148,9024⟩,⟨913,1270,278,27212⟩,⟨2748,3824,824,49960⟩]
private def ML203 : List Mass := [M166,M1,M2,M3,M4,M5,M59,M60,M60,M61,M62,M62,M62,M63,M63,M63,M63,M11,M11,M11,M12,M13,M106,M107,M108]
private def ML204 : List Mass := [M17,M18,M18,M19,M19,M19,M19,M19,M19,M19,M142,M142,M131,M131,M131,M132,M132,M132,M132,M132,M22,M22,M109,M110,M111,M112]
private def ML205 : List Mass := [M17,M25,M25,M26,M26,M26,M26,M26,M26,M26,M143,M143,M133,M133,M133,M134,M134,M134,M134,M134,M29,M29,M113,M114,M115,M116]
private abbrev W55 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,some 1,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,none,none,none,some 0,some 0,some 4,some 4,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 6,some 5,none,none,none,none,none,none,none,none,some 2,some 1,some 13,some 11,some 2,none,none,none,some 5,some 5,none,none,none,some 15,some 87,some 86,some 16,none,none,none]
private abbrev HS88 : Fin 5 → Shape := ![⟨385,536,117,10840⟩,⟨385,536,117,10840⟩,⟨494,687,148,14810⟩,⟨913,1270,278,22950⟩,⟨2748,3824,824,69242⟩]
private def ML206 : List Mass := [M166,M1,M2,M3,M4,M5,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M144,M144,M144,M145,M146,M147,M118,M119]
private def ML207 : List Mass := [M17,M18,M18,M19,M19,M19,M19,M19,M19,M19,M20,M20,M20,M20,M20,M21,M21,M21,M21,M21,M149,M149,M120,M121,M121,M112]
private def ML208 : List Mass := [M17,M25,M25,M26,M26,M26,M26,M26,M26,M26,M27,M27,M27,M27,M27,M28,M28,M28,M28,M28,M151,M151,M122,M123,M123,M116]
private abbrev W56 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,some 1,none,some 0,some 0,some 2,some 1,some 0,some 0,some 2,none,none,none,none,none,some 0,some 0,some 2,none,some 0,some 0,some 3,some 3,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 6,some 5,none,none,none,none,none,none,none,none,some 2,some 2,some 13,some 12,some 2,none,none,none,some 5,none,none,none,none,some 15,some 82,some 77,some 16,none,none,none]
private abbrev HS89 : Fin 5 → Shape := ![⟨385,536,117,10840⟩,⟨385,536,117,10840⟩,⟨494,687,148,14810⟩,⟨913,1270,278,22950⟩,⟨2748,3824,824,49960⟩]
private def ML209 : List Mass := [M166,M1,M2,M3,M4,M5,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M144,M144,M144,M145,M146,M147,M107,M108]
private def ML210 : List Mass := [M17,M18,M18,M19,M19,M19,M19,M19,M19,M19,M20,M20,M20,M20,M20,M21,M21,M21,M21,M21,M149,M149,M136,M110,M111,M112]
private def ML211 : List Mass := [M17,M25,M25,M26,M26,M26,M26,M26,M26,M26,M27,M27,M27,M27,M27,M28,M28,M28,M28,M28,M151,M151,M137,M114,M115,M116]
private abbrev W57 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,some 1,none,some 0,some 0,some 2,some 1,some 0,some 0,some 2,none,none,none,none,none,some 0,some 0,some 2,none,some 0,some 0,some 3,some 3,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 6,some 5,none,none,none,none,none,none,none,none,some 2,some 2,some 13,some 12,some 2,none,none,none,some 5,none,none,none,none,some 15,some 87,some 86,some 16,none,none,none]
private abbrev HS90 : Fin 5 → Shape := ![⟨385,536,117,10840⟩,⟨385,536,117,10840⟩,⟨494,687,148,14810⟩,⟨913,1270,278,18992⟩,⟨2748,3824,824,57698⟩]
private def ML212 : List Mass := [M166,M1,M2,M3,M4,M5,M6,M7,M7,M8,M9,M9,M138,M139,M139,M139,M139,M86,M86,M86,M87,M88,M89,M125,M126]
private def ML213 : List Mass := [M17,M18,M18,M19,M19,M19,M19,M19,M19,M19,M20,M20,M20,M20,M20,M21,M21,M21,M21,M21,M48,M48,M127,M128,M128,M112]
private def ML214 : List Mass := [M17,M25,M25,M26,M26,M26,M26,M26,M26,M26,M27,M27,M27,M27,M27,M28,M28,M28,M28,M28,M52,M52,M129,M130,M130,M116]
private abbrev W58 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,some 1,none,some 0,some 0,some 2,some 1,some 0,some 0,some 2,none,none,none,none,none,some 0,some 0,some 2,none,some 0,some 0,some 3,some 3,none,none,none,none,none,some 0,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 7,some 6,none,none,none,none,none,none,none,none,some 2,some 2,some 14,some 13,some 2,none,none,none,some 5,none,none,none,none,some 15,some 85,some 82,some 16,none,none,none]
private abbrev HS91 : Fin 5 → Shape := ![⟨385,536,117,10840⟩,⟨385,536,117,10840⟩,⟨494,687,148,14810⟩,⟨913,1270,278,16348⟩,⟨2748,3824,824,49960⟩]
private def ML215 : List Mass := [M166,M1,M2,M3,M4,M5,M6,M7,M7,M8,M9,M9,M37,M38,M38,M38,M38,M39,M39,M39,M40,M41,M42,M107,M108]
private abbrev W59 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,some 1,none,some 0,some 0,some 2,some 1,some 0,some 0,some 2,none,none,none,none,none,some 0,some 0,some 2,none,some 0,some 0,some 3,some 3,none,none,none,none,none,some 0,some 3,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 7,some 6,none,none,none,none,none,none,none,none,some 2,some 2,some 14,some 13,some 2,none,none,none,some 5,none,none,none,none,some 15,some 87,some 86,some 16,none,none,none]
private abbrev HS92 : Fin 5 → Shape := ![⟨385,536,117,10840⟩,⟨385,536,117,10840⟩,⟨494,687,148,10434⟩,⟨913,1270,278,18992⟩,⟨2748,3824,824,69242⟩]
private def ML216 : List Mass := [M166,M1,M2,M3,M4,M5,M81,M82,M82,M83,M84,M84,M84,M85,M85,M85,M85,M86,M86,M86,M87,M88,M89,M118,M119]
private def ML217 : List Mass := [M17,M18,M18,M19,M19,M19,M19,M19,M19,M19,M142,M142,M142,M142,M142,M95,M95,M95,M95,M95,M96,M96,M120,M121,M121,M112]
private def ML218 : List Mass := [M17,M25,M25,M26,M26,M26,M26,M26,M26,M26,M143,M143,M143,M143,M143,M100,M100,M100,M100,M100,M101,M101,M122,M123,M123,M116]
private abbrev W60 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,some 1,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,none,none,none,some 0,some 0,some 4,some 3,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 7,some 6,none,none,none,none,none,none,none,none,some 2,some 2,some 14,some 13,some 2,none,none,none,some 5,none,none,none,none,some 15,some 82,some 77,some 16,none,none,none]
private abbrev HS93 : Fin 5 → Shape := ![⟨385,536,117,10840⟩,⟨385,536,117,10840⟩,⟨494,687,148,9024⟩,⟨913,1270,278,16348⟩,⟨2748,3824,824,69242⟩]
private def ML219 : List Mass := [M166,M1,M2,M3,M4,M5,M59,M60,M60,M61,M62,M62,M62,M63,M63,M63,M63,M39,M39,M39,M40,M41,M42,M140,M141]
private abbrev HS94 : Fin 5 → Shape := ![⟨385,536,117,10840⟩,⟨385,536,117,10840⟩,⟨494,687,148,10434⟩,⟨913,1270,278,22950⟩,⟨2748,3824,824,57698⟩]
private def ML220 : List Mass := [M166,M1,M2,M3,M4,M5,M81,M82,M82,M83,M84,M84,M84,M85,M85,M85,M85,M144,M144,M144,M145,M146,M147,M125,M126]
private abbrev HS95 : Fin 5 → Shape := ![⟨385,536,117,10840⟩,⟨385,536,117,10840⟩,⟨494,687,148,9024⟩,⟨913,1270,278,22950⟩,⟨2748,3824,824,49960⟩]
private def ML221 : List Mass := [M166,M1,M2,M3,M4,M5,M59,M60,M60,M61,M62,M62,M62,M63,M63,M63,M63,M144,M144,M144,M145,M146,M147,M107,M108]
private abbrev HS96 : Fin 5 → Shape := ![⟨385,536,117,10840⟩,⟨385,536,117,10840⟩,⟨494,687,148,12540⟩,⟨913,1270,278,16348⟩,⟨2748,3824,824,49960⟩]
private def ML222 : List Mass := [M166,M1,M2,M3,M4,M5,M152,M153,M153,M154,M155,M155,M156,M157,M157,M157,M157,M39,M39,M39,M40,M41,M42,M107,M108]
private abbrev HS97 : Fin 5 → Shape := ![⟨385,536,117,10840⟩,⟨385,536,117,10840⟩,⟨494,687,148,10434⟩,⟨913,1270,278,18992⟩,⟨2748,3824,824,57698⟩]
private def ML223 : List Mass := [M166,M1,M2,M3,M4,M5,M81,M82,M82,M83,M84,M84,M84,M85,M85,M85,M85,M86,M86,M86,M87,M88,M89,M125,M126]
private abbrev W61 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,some 1,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,none,none,none,some 0,some 0,some 4,some 3,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 7,some 6,none,none,none,none,none,none,none,none,some 2,some 2,some 14,some 13,some 2,none,none,none,some 5,none,none,none,none,some 15,some 85,some 82,some 16,none,none,none]
private abbrev HS98 : Fin 5 → Shape := ![⟨385,536,117,10840⟩,⟨385,536,117,10840⟩,⟨494,687,148,9024⟩,⟨913,1270,278,16348⟩,⟨2748,3824,824,49960⟩]
private def ML224 : List Mass := [M166,M1,M2,M3,M4,M5,M59,M60,M60,M61,M62,M62,M62,M63,M63,M63,M63,M39,M39,M39,M40,M41,M42,M107,M108]
private abbrev HS99 : Fin 5 → Shape := ![⟨385,536,117,10840⟩,⟨385,536,117,10840⟩,⟨494,687,148,9024⟩,⟨913,1270,278,22950⟩,⟨2748,3824,824,69242⟩]
private def ML225 : List Mass := [M166,M1,M2,M3,M4,M5,M59,M60,M60,M61,M62,M62,M62,M63,M63,M63,M63,M144,M144,M144,M145,M146,M147,M118,M119]
private abbrev HS100 : Fin 5 → Shape := ![⟨385,536,117,10840⟩,⟨385,536,117,10840⟩,⟨494,687,148,12540⟩,⟨913,1270,278,16348⟩,⟨2748,3824,824,69242⟩]
private def ML226 : List Mass := [M166,M1,M2,M3,M4,M5,M152,M153,M153,M154,M155,M155,M156,M157,M157,M157,M157,M39,M39,M39,M40,M41,M42,M140,M141]
private def ML227 : List Mass := [M17,M18,M18,M19,M19,M19,M19,M19,M19,M19,M158,M158,M158,M158,M158,M159,M159,M159,M159,M159,M160,M160,M120,M121,M121,M112]
private def ML228 : List Mass := [M17,M25,M25,M26,M26,M26,M26,M26,M26,M26,M161,M161,M161,M161,M161,M162,M162,M162,M162,M162,M163,M163,M122,M123,M123,M116]
private abbrev W62 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,some 1,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,some 0,some 2,none,some 0,some 0,some 3,some 3,none,none,none,none,none,none,some 3,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 7,some 6,none,none,none,none,none,none,none,none,some 2,some 2,some 14,some 13,some 2,none,none,none,some 5,none,none,none,none,some 15,some 82,none,some 16,none,none,none]
private abbrev HS101 : Fin 5 → Shape := ![⟨385,536,117,9228⟩,⟨385,536,117,9228⟩,⟨494,687,148,14810⟩,⟨913,1270,278,27212⟩,⟨2748,3824,824,81542⟩]
private def ML229 : List Mass := [M167,M54,M55,M56,M57,M58,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M14,M15,M16]
private def ML230 : List Mass := [M17,M64,M64,M65,M65,M65,M65,M65,M65,M65,M20,M20,M20,M20,M20,M21,M21,M21,M21,M21,M22,M22,M23,M24,M24,M24]
private def ML231 : List Mass := [M17,M70,M70,M71,M71,M71,M71,M71,M71,M71,M27,M27,M27,M27,M27,M28,M28,M28,M28,M28,M29,M29,M30,M31,M31,M31]
private abbrev W63 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,none,none,some 0,some 0,some 2,some 1,some 0,some 0,some 2,none,none,none,none,none,some 0,some 0,some 2,none,some 0,some 0,some 3,some 3,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 6,some 5,none,none,none,none,none,none,none,none,some 2,some 1,some 13,some 11,some 2,none,none,none,some 5,none,none,none,none,some 15,some 79,some 73,some 16,none,none,none]
private abbrev HS102 : Fin 5 → Shape := ![⟨385,536,117,8946⟩,⟨385,536,117,7638⟩,⟨494,687,148,14810⟩,⟨913,1270,278,27212⟩,⟨2748,3824,824,81542⟩]
private def ML232 : List Mass := [M0,M76,M77,M78,M79,M80,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M14,M15,M16]
private def ML233 : List Mass := [M17,M92,M92,M93,M93,M93,M93,M93,M93,M93,M20,M20,M20,M20,M20,M21,M21,M21,M21,M21,M22,M22,M23,M24,M24,M24]
private def ML234 : List Mass := [M17,M97,M97,M98,M98,M98,M98,M98,M98,M98,M27,M27,M27,M27,M27,M28,M28,M28,M28,M28,M29,M29,M30,M31,M31,M31]
private abbrev HS103 : Fin 5 → Shape := ![⟨385,536,117,8946⟩,⟨385,536,117,6580⟩,⟨494,687,148,14810⟩,⟨913,1270,278,27212⟩,⟨2748,3824,824,81542⟩]
private def ML235 : List Mass := [M0,M32,M33,M34,M35,M36,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M14,M15,M16]
private abbrev HS104 : Fin 5 → Shape := ![⟨385,536,117,9228⟩,⟨385,536,117,9228⟩,⟨494,687,148,12540⟩,⟨913,1270,278,22950⟩,⟨2748,3824,824,69242⟩]
private def ML236 : List Mass := [M167,M54,M55,M56,M57,M58,M152,M153,M153,M154,M155,M155,M155,M164,M164,M164,M164,M144,M144,M144,M145,M146,M147,M118,M119]
private def ML237 : List Mass := [M17,M64,M64,M65,M65,M65,M65,M65,M65,M65,M158,M158,M158,M158,M158,M159,M159,M159,M159,M159,M149,M149,M120,M121,M121,M112]
private def ML238 : List Mass := [M17,M70,M70,M71,M71,M71,M71,M71,M71,M71,M161,M161,M161,M161,M161,M162,M162,M162,M162,M162,M151,M151,M122,M123,M123,M116]
private abbrev W64 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,none,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,some 0,some 2,none,some 0,some 0,some 3,some 3,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 6,some 5,none,none,none,none,none,none,none,none,some 2,some 2,some 13,some 12,some 2,none,none,none,some 5,none,none,none,none,some 15,some 82,some 77,some 16,none,none,none]
private abbrev HS105 : Fin 5 → Shape := ![⟨385,536,117,9228⟩,⟨385,536,117,9228⟩,⟨494,687,148,10434⟩,⟨913,1270,278,18992⟩,⟨2748,3824,824,69242⟩]
private def ML239 : List Mass := [M167,M54,M55,M56,M57,M58,M81,M82,M82,M83,M84,M84,M84,M85,M85,M85,M85,M86,M86,M86,M87,M88,M89,M118,M119]
private abbrev HS106 : Fin 5 → Shape := ![⟨385,536,117,9228⟩,⟨385,536,117,9228⟩,⟨494,687,148,9024⟩,⟨913,1270,278,16348⟩,⟨2748,3824,824,69242⟩]
private def ML240 : List Mass := [M167,M54,M55,M56,M57,M58,M59,M60,M60,M61,M62,M62,M62,M63,M63,M63,M63,M39,M39,M39,M40,M41,M42,M140,M141]
private abbrev HS107 : Fin 5 → Shape := ![⟨385,536,117,9228⟩,⟨385,536,117,9228⟩,⟨494,687,148,12540⟩,⟨913,1270,278,22950⟩,⟨2748,3824,824,57698⟩]
private def ML241 : List Mass := [M167,M54,M55,M56,M57,M58,M152,M153,M153,M154,M155,M155,M155,M164,M164,M164,M164,M144,M144,M144,M145,M146,M147,M125,M126]
private def ML242 : List Mass := [M17,M64,M64,M65,M65,M65,M65,M65,M65,M65,M158,M158,M158,M158,M158,M159,M159,M159,M159,M159,M149,M149,M127,M128,M128,M112]
private def ML243 : List Mass := [M17,M70,M70,M71,M71,M71,M71,M71,M71,M71,M161,M161,M161,M161,M161,M162,M162,M162,M162,M162,M151,M151,M129,M130,M130,M116]
private abbrev W65 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,none,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,some 0,some 2,none,some 0,some 0,some 3,some 3,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 6,some 5,none,none,none,none,none,none,none,none,some 2,some 2,some 13,some 12,some 2,none,none,none,some 5,none,none,none,none,some 15,some 85,some 82,some 16,none,none,none]
private abbrev HS108 : Fin 5 → Shape := ![⟨385,536,117,9228⟩,⟨385,536,117,9228⟩,⟨494,687,148,12540⟩,⟨913,1270,278,22950⟩,⟨2748,3824,824,49960⟩]
private def ML244 : List Mass := [M167,M54,M55,M56,M57,M58,M152,M153,M153,M154,M155,M155,M155,M164,M164,M164,M164,M144,M144,M144,M145,M146,M147,M107,M108]
private abbrev HS109 : Fin 5 → Shape := ![⟨385,536,117,9228⟩,⟨385,536,117,9228⟩,⟨494,687,148,10434⟩,⟨913,1270,278,22950⟩,⟨2748,3824,824,57698⟩]
private def ML245 : List Mass := [M167,M54,M55,M56,M57,M58,M81,M82,M82,M83,M84,M84,M84,M85,M85,M85,M85,M144,M144,M144,M145,M146,M147,M125,M126]
private abbrev HS110 : Fin 5 → Shape := ![⟨385,536,117,9228⟩,⟨385,536,117,9228⟩,⟨494,687,148,9024⟩,⟨913,1270,278,22950⟩,⟨2748,3824,824,49960⟩]
private def ML246 : List Mass := [M167,M54,M55,M56,M57,M58,M59,M60,M60,M61,M62,M62,M62,M63,M63,M63,M63,M144,M144,M144,M145,M146,M147,M107,M108]
private abbrev HS111 : Fin 5 → Shape := ![⟨385,536,117,9228⟩,⟨385,536,117,9228⟩,⟨494,687,148,12540⟩,⟨913,1270,278,18992⟩,⟨2748,3824,824,57698⟩]
private def ML247 : List Mass := [M167,M54,M55,M56,M57,M58,M152,M153,M153,M154,M155,M155,M155,M164,M164,M164,M164,M86,M86,M86,M87,M88,M89,M125,M126]
private def ML248 : List Mass := [M17,M64,M64,M65,M65,M65,M65,M65,M65,M65,M158,M158,M158,M158,M158,M159,M159,M159,M159,M159,M96,M96,M127,M128,M128,M112]
private def ML249 : List Mass := [M17,M70,M70,M71,M71,M71,M71,M71,M71,M71,M161,M161,M161,M161,M161,M162,M162,M162,M162,M162,M101,M101,M129,M130,M130,M116]
private abbrev W66 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,none,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,some 0,some 2,none,some 0,some 0,some 3,some 3,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 7,some 6,none,none,none,none,none,none,none,none,some 2,some 2,some 14,some 13,some 2,none,none,none,some 5,none,none,none,none,some 15,some 85,some 82,some 16,none,none,none]
private abbrev HS112 : Fin 5 → Shape := ![⟨385,536,117,9228⟩,⟨385,536,117,9228⟩,⟨494,687,148,12540⟩,⟨913,1270,278,16348⟩,⟨2748,3824,824,49960⟩]
private def ML250 : List Mass := [M167,M54,M55,M56,M57,M58,M152,M153,M153,M154,M155,M155,M156,M157,M157,M157,M157,M39,M39,M39,M40,M41,M42,M107,M108]
private abbrev HS113 : Fin 5 → Shape := ![⟨385,536,117,9228⟩,⟨385,536,117,9228⟩,⟨494,687,148,10434⟩,⟨913,1270,278,18992⟩,⟨2748,3824,824,57698⟩]
private def ML251 : List Mass := [M167,M54,M55,M56,M57,M58,M81,M82,M82,M83,M84,M84,M84,M85,M85,M85,M85,M86,M86,M86,M87,M88,M89,M125,M126]
private abbrev HS114 : Fin 5 → Shape := ![⟨385,536,117,9228⟩,⟨385,536,117,9228⟩,⟨494,687,148,10434⟩,⟨913,1270,278,18992⟩,⟨2748,3824,824,49960⟩]
private def ML252 : List Mass := [M167,M54,M55,M56,M57,M58,M81,M82,M82,M83,M84,M84,M84,M85,M85,M85,M85,M86,M86,M86,M87,M88,M89,M107,M108]
private def ML253 : List Mass := [M17,M64,M64,M65,M65,M65,M65,M65,M65,M65,M94,M94,M94,M94,M94,M95,M95,M95,M95,M95,M96,M96,M136,M110,M111,M112]
private def ML254 : List Mass := [M17,M70,M70,M71,M71,M71,M71,M71,M71,M71,M99,M99,M99,M99,M99,M100,M100,M100,M100,M100,M101,M101,M137,M114,M115,M116]
private abbrev HS115 : Fin 5 → Shape := ![⟨385,536,117,9228⟩,⟨385,536,117,9228⟩,⟨494,687,148,9024⟩,⟨913,1270,278,16348⟩,⟨2748,3824,824,49960⟩]
private def ML255 : List Mass := [M167,M54,M55,M56,M57,M58,M59,M60,M60,M61,M62,M62,M62,M63,M63,M63,M63,M39,M39,M39,M40,M41,M42,M107,M108]
private abbrev HS116 : Fin 5 → Shape := ![⟨385,536,117,8946⟩,⟨385,536,117,7638⟩,⟨494,687,148,10434⟩,⟨913,1270,278,18992⟩,⟨2748,3824,824,57698⟩]
private def ML256 : List Mass := [M0,M76,M77,M78,M79,M80,M81,M82,M82,M83,M84,M84,M84,M85,M85,M85,M85,M86,M86,M86,M87,M88,M89,M125,M126]
private abbrev HS117 : Fin 5 → Shape := ![⟨385,536,117,8946⟩,⟨385,536,117,7638⟩,⟨494,687,148,10434⟩,⟨913,1270,278,18992⟩,⟨2748,3824,824,49960⟩]
private def ML257 : List Mass := [M0,M76,M77,M78,M79,M80,M81,M82,M82,M83,M84,M84,M84,M85,M85,M85,M85,M86,M86,M86,M87,M88,M89,M107,M108]
private abbrev HS118 : Fin 5 → Shape := ![⟨385,536,117,8946⟩,⟨385,536,117,7638⟩,⟨494,687,148,9024⟩,⟨913,1270,278,16348⟩,⟨2748,3824,824,49960⟩]
private def ML258 : List Mass := [M0,M76,M77,M78,M79,M80,M59,M60,M60,M61,M62,M62,M62,M63,M63,M63,M63,M39,M39,M39,M40,M41,M42,M107,M108]
private abbrev HS119 : Fin 5 → Shape := ![⟨385,536,117,8946⟩,⟨385,536,117,6580⟩,⟨494,687,148,9024⟩,⟨913,1270,278,16348⟩,⟨2748,3824,824,49960⟩]
private def ML259 : List Mass := [M0,M32,M33,M34,M35,M36,M59,M60,M60,M61,M62,M62,M62,M63,M63,M63,M63,M39,M39,M39,M40,M41,M42,M107,M108]
private abbrev HS120 : Fin 5 → Shape := ![⟨385,536,117,9228⟩,⟨385,536,117,9228⟩,⟨494,687,148,9024⟩,⟨913,1270,278,22950⟩,⟨2748,3824,824,69242⟩]
private def ML260 : List Mass := [M167,M54,M55,M56,M57,M58,M59,M60,M60,M61,M62,M62,M62,M63,M63,M63,M63,M144,M144,M144,M145,M146,M147,M118,M119]
private abbrev HS121 : Fin 5 → Shape := ![⟨385,536,117,9228⟩,⟨385,536,117,9228⟩,⟨494,687,148,12540⟩,⟨913,1270,278,16348⟩,⟨2748,3824,824,69242⟩]
private def ML261 : List Mass := [M167,M54,M55,M56,M57,M58,M152,M153,M153,M154,M155,M155,M156,M157,M157,M157,M157,M39,M39,M39,M40,M41,M42,M140,M141]
private abbrev HS122 : Fin 5 → Shape := ![⟨330,459,100,8946⟩,⟨494,687,148,10840⟩,⟨494,687,148,10434⟩,⟨913,1270,278,18992⟩,⟨2748,3824,824,81542⟩]
private abbrev M168 : Mass := ![12124, 182918, 839125, 5457940]
private abbrev M169 : Mass := ![12124, 182918, 839125, 4997240]
private abbrev M170 : Mass := ![11498, 177517, 839125, 4997240]
private abbrev M171 : Mass := ![4088, 56239, 368846, 2056999]
private abbrev M172 : Mass := ![3490, 54996, 362077, 2056999]
private def ML262 : List Mass := [M0,M168,M169,M170,M171,M172,M81,M82,M82,M83,M84,M84,M84,M85,M85,M85,M85,M86,M86,M86,M87,M88,M89,M90,M91]
private abbrev M173 : Mass := ![10840, 539, 148, 0]
private def ML263 : List Mass := [M17,M173,M173,M142,M142,M142,M142,M142,M142,M142,M142,M142,M142,M142,M142,M95,M95,M95,M95,M95,M96,M96,M23,M24,M24,M24]
private abbrev M174 : Mass := ![0, 0, 10840, 687]
private def ML264 : List Mass := [M17,M174,M174,M143,M143,M143,M143,M143,M143,M143,M143,M143,M143,M143,M143,M100,M100,M100,M100,M100,M101,M101,M30,M31,M31,M31]
private abbrev W67 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,some 1,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,none,none,none,some 0,some 0,some 4,some 3,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 7,some 6,none,none,none,none,none,none,none,none,some 2,some 2,some 14,some 13,some 2,none,none,none,some 5,none,none,none,none,some 15,some 79,none,some 16,none,none,none]
private abbrev HS123 : Fin 5 → Shape := ![⟨330,459,100,8946⟩,⟨494,687,148,10840⟩,⟨494,687,148,10434⟩,⟨913,1270,278,22950⟩,⟨2748,3824,824,81542⟩]
private def ML265 : List Mass := [M0,M168,M169,M170,M171,M172,M81,M82,M82,M83,M84,M84,M84,M85,M85,M85,M85,M144,M144,M144,M145,M146,M147,M15,M16]
private def ML266 : List Mass := [M17,M173,M173,M142,M142,M142,M142,M142,M142,M142,M142,M142,M148,M148,M148,M95,M95,M95,M95,M95,M149,M149,M23,M24,M24,M24]
private def ML267 : List Mass := [M17,M174,M174,M143,M143,M143,M143,M143,M143,M143,M143,M143,M150,M150,M150,M100,M100,M100,M100,M100,M151,M151,M30,M31,M31,M31]
private abbrev W68 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,some 1,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,none,none,none,some 0,some 0,some 4,some 3,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 6,some 5,none,none,none,none,none,none,none,none,some 2,some 2,some 13,some 12,some 2,none,none,none,some 5,none,none,none,none,some 15,some 79,some 73,some 16,none,none,none]
private abbrev HS124 : Fin 5 → Shape := ![⟨330,459,100,8946⟩,⟨494,687,148,10840⟩,⟨494,687,148,10434⟩,⟨913,1270,278,27212⟩,⟨2748,3824,824,57698⟩]
private def ML268 : List Mass := [M0,M168,M169,M170,M171,M172,M81,M82,M82,M83,M84,M84,M84,M85,M85,M85,M85,M11,M11,M11,M12,M13,M124,M125,M126]
private def ML269 : List Mass := [M17,M173,M173,M142,M142,M142,M142,M142,M142,M142,M142,M142,M131,M131,M131,M95,M95,M95,M95,M95,M22,M22,M127,M128,M128,M112]
private def ML270 : List Mass := [M17,M174,M174,M143,M143,M143,M143,M143,M143,M143,M143,M143,M133,M133,M133,M100,M100,M100,M100,M100,M29,M29,M129,M130,M130,M116]
private abbrev HS125 : Fin 5 → Shape := ![⟨330,459,100,8946⟩,⟨494,687,148,10840⟩,⟨494,687,148,9024⟩,⟨913,1270,278,27212⟩,⟨2748,3824,824,49960⟩]
private def ML271 : List Mass := [M0,M168,M169,M170,M171,M172,M59,M60,M60,M61,M62,M62,M62,M63,M63,M63,M63,M11,M11,M11,M12,M13,M106,M107,M108]
private def ML272 : List Mass := [M17,M173,M173,M142,M142,M142,M142,M142,M142,M142,M142,M142,M131,M131,M131,M132,M132,M132,M132,M132,M22,M22,M109,M110,M111,M112]
private def ML273 : List Mass := [M17,M174,M174,M143,M143,M143,M143,M143,M143,M143,M143,M143,M133,M133,M133,M134,M134,M134,M134,M134,M29,M29,M113,M114,M115,M116]
private abbrev HS126 : Fin 5 → Shape := ![⟨330,459,100,8946⟩,⟨494,687,148,10840⟩,⟨494,687,148,10434⟩,⟨913,1270,278,18992⟩,⟨2748,3824,824,69242⟩]
private def ML274 : List Mass := [M0,M168,M169,M170,M171,M172,M81,M82,M82,M83,M84,M84,M84,M85,M85,M85,M85,M86,M86,M86,M87,M88,M89,M118,M119]
private def ML275 : List Mass := [M17,M173,M173,M142,M142,M142,M142,M142,M142,M142,M142,M142,M142,M142,M142,M95,M95,M95,M95,M95,M96,M96,M120,M121,M121,M112]
private def ML276 : List Mass := [M17,M174,M174,M143,M143,M143,M143,M143,M143,M143,M143,M143,M143,M143,M143,M100,M100,M100,M100,M100,M101,M101,M122,M123,M123,M116]
private abbrev HS127 : Fin 5 → Shape := ![⟨330,459,100,6334⟩,⟨494,687,148,10840⟩,⟨494,687,148,10434⟩,⟨913,1270,278,18992⟩,⟨2748,3824,824,57698⟩]
private abbrev M175 : Mass := ![12124, 182918, 839125, 5151472]
private def ML277 : List Mass := [M105,M175,M169,M170,M171,M172,M81,M82,M82,M83,M84,M84,M84,M85,M85,M85,M85,M86,M86,M86,M87,M88,M89,M125,M126]
private def ML278 : List Mass := [M17,M173,M173,M142,M142,M142,M142,M142,M142,M142,M142,M142,M142,M142,M142,M95,M95,M95,M95,M95,M96,M96,M127,M128,M128,M112]
private def ML279 : List Mass := [M17,M174,M174,M143,M143,M143,M143,M143,M143,M143,M143,M143,M143,M143,M143,M100,M100,M100,M100,M100,M101,M101,M129,M130,M130,M116]
private abbrev HS128 : Fin 5 → Shape := ![⟨330,459,100,6334⟩,⟨494,687,148,10840⟩,⟨494,687,148,10434⟩,⟨913,1270,278,18992⟩,⟨2748,3824,824,49960⟩]
private def ML280 : List Mass := [M105,M175,M169,M170,M171,M172,M81,M82,M82,M83,M84,M84,M84,M85,M85,M85,M85,M86,M86,M86,M87,M88,M89,M107,M108]
private def ML281 : List Mass := [M17,M173,M173,M142,M142,M142,M142,M142,M142,M142,M142,M142,M142,M142,M142,M95,M95,M95,M95,M95,M96,M96,M136,M110,M111,M112]
private def ML282 : List Mass := [M17,M174,M174,M143,M143,M143,M143,M143,M143,M143,M143,M143,M143,M143,M143,M100,M100,M100,M100,M100,M101,M101,M137,M114,M115,M116]
private abbrev HS129 : Fin 5 → Shape := ![⟨330,459,100,5462⟩,⟨494,687,148,10840⟩,⟨494,687,148,9024⟩,⟨913,1270,278,16348⟩,⟨2748,3824,824,49960⟩]
private abbrev M176 : Mass := ![12124, 182918, 839125, 5039332]
private def ML283 : List Mass := [M53,M176,M169,M170,M171,M172,M59,M60,M60,M61,M62,M62,M62,M63,M63,M63,M63,M39,M39,M39,M40,M41,M42,M107,M108]
private def ML284 : List Mass := [M17,M173,M173,M142,M142,M142,M142,M142,M142,M142,M142,M142,M142,M142,M142,M67,M67,M67,M67,M67,M68,M69,M136,M110,M111,M112]
private def ML285 : List Mass := [M17,M174,M174,M143,M143,M143,M143,M143,M143,M143,M143,M143,M143,M143,M143,M73,M73,M73,M73,M73,M74,M75,M137,M114,M115,M116]
private abbrev HS130 : Fin 5 → Shape := ![⟨330,459,100,7648⟩,⟨494,687,148,10840⟩,⟨494,687,148,10434⟩,⟨913,1270,278,22950⟩,⟨2748,3824,824,69242⟩]
private abbrev M177 : Mass := ![12124, 182918, 839125, 5427412]
private def ML286 : List Mass := [M104,M177,M169,M170,M171,M172,M81,M82,M82,M83,M84,M84,M84,M85,M85,M85,M85,M144,M144,M144,M145,M146,M147,M118,M119]
private def ML287 : List Mass := [M17,M173,M173,M142,M142,M142,M142,M142,M142,M142,M142,M142,M148,M148,M148,M95,M95,M95,M95,M95,M149,M149,M120,M121,M121,M112]
private def ML288 : List Mass := [M17,M174,M174,M143,M143,M143,M143,M143,M143,M143,M143,M143,M150,M150,M150,M100,M100,M100,M100,M100,M151,M151,M122,M123,M123,M116]
private abbrev HS131 : Fin 5 → Shape := ![⟨330,459,100,5462⟩,⟨494,687,148,10840⟩,⟨494,687,148,10434⟩,⟨913,1270,278,22950⟩,⟨2748,3824,824,69242⟩]
private def ML289 : List Mass := [M53,M176,M169,M170,M171,M172,M81,M82,M82,M83,M84,M84,M84,M85,M85,M85,M85,M144,M144,M144,M145,M146,M147,M118,M119]

section Prof_p_0_0_0_0_0
def p_0_0_0_0_0 : Profile := ⟨HS0, ML0, [], [], ![0, 0, 0, 0], 0, 0, 257, 6164⟩
private def p_0_0_0_0_0_seedTab (i : ℕ) : Mass := ML1.getD i (fun _ => 0)
private theorem p_0_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_0_0_0_0_0.cutWeight 0) i k = p_0_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_0_0_0_0_0.cutWeight 0) p_0_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_0_0_0_0_0_seedLimit_eq : p_0_0_0_0_0.seedLimit = 1054488865 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_0_0_0_0_0.cutWeight 0) p_0_0_0_0_0.history p_0_0_0_0_0_seedTab p_0_0_0_0_0_seedRun]; decide +kernel
private def p_0_0_0_0_0_pointTab (i : ℕ) : Mass := ML2.getD i (fun _ => 0)
private theorem p_0_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_0_0_0_0_0.cutWeight 2) i k = p_0_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_0_0_0_0_0.cutWeight 2) p_0_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_0_0_0_0_0_pointLimit_eq : p_0_0_0_0_0.pointLimit = 320712335448 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_0_0_0_0_0.cutWeight 2) (fun _ => p_0_0_0_0_0.initialMass) p_0_0_0_0_0_pointTab p_0_0_0_0_0_pointRun]; decide +kernel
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

section Prof_p_10_10_10_0_0
def p_10_10_10_0_0 : Profile := ⟨HS1, ML3, [], [], ![0, 0, 0, 0], 0, 0, 257, 6164⟩
private def p_10_10_10_0_0_seedTab (i : ℕ) : Mass := ML4.getD i (fun _ => 0)
private theorem p_10_10_10_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_10_10_10_0_0.cutWeight 0) i k = p_10_10_10_0_0_seedTab i k := running_eq_table_fast 25 (p_10_10_10_0_0.cutWeight 0) p_10_10_10_0_0_seedTab (by decide) (by decide +kernel)
theorem p_10_10_10_0_0_seedLimit_eq : p_10_10_10_0_0.seedLimit = 868830677 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_10_10_10_0_0.cutWeight 0) p_10_10_10_0_0.history p_10_10_10_0_0_seedTab p_10_10_10_0_0_seedRun]; decide +kernel
private def p_10_10_10_0_0_pointTab (i : ℕ) : Mass := ML5.getD i (fun _ => 0)
private theorem p_10_10_10_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_10_10_10_0_0.cutWeight 2) i k = p_10_10_10_0_0_pointTab i k := running_eq_table_fast 25 (p_10_10_10_0_0.cutWeight 2) p_10_10_10_0_0_pointTab (by decide) (by decide +kernel)
theorem p_10_10_10_0_0_pointLimit_eq : p_10_10_10_0_0.pointLimit = 320712335448 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_10_10_10_0_0.cutWeight 2) (fun _ => p_10_10_10_0_0.initialMass) p_10_10_10_0_0_pointTab p_10_10_10_0_0_pointRun]; decide +kernel
theorem p_10_10_10_0_0_valid : p_10_10_10_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_10_10_10_0_0 W1 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_10_10_10_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_10_10_10_0_0

section Prof_p_11_11_11_0_0
def p_11_11_11_0_0 : Profile := ⟨HS2, ML6, [], [], ![0, 0, 0, 0], 0, 0, 257, 6164⟩
private def p_11_11_11_0_0_seedTab (i : ℕ) : Mass := ML4.getD i (fun _ => 0)
private theorem p_11_11_11_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_11_11_0_0.cutWeight 0) i k = p_11_11_11_0_0_seedTab i k := running_eq_table_fast 25 (p_11_11_11_0_0.cutWeight 0) p_11_11_11_0_0_seedTab (by decide) (by decide +kernel)
theorem p_11_11_11_0_0_seedLimit_eq : p_11_11_11_0_0.seedLimit = 855460177 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_11_11_11_0_0.cutWeight 0) p_11_11_11_0_0.history p_11_11_11_0_0_seedTab p_11_11_11_0_0_seedRun]; decide +kernel
private def p_11_11_11_0_0_pointTab (i : ℕ) : Mass := ML5.getD i (fun _ => 0)
private theorem p_11_11_11_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_11_11_0_0.cutWeight 2) i k = p_11_11_11_0_0_pointTab i k := running_eq_table_fast 25 (p_11_11_11_0_0.cutWeight 2) p_11_11_11_0_0_pointTab (by decide) (by decide +kernel)
theorem p_11_11_11_0_0_pointLimit_eq : p_11_11_11_0_0.pointLimit = 296202189216 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_11_11_11_0_0.cutWeight 2) (fun _ => p_11_11_11_0_0.initialMass) p_11_11_11_0_0_pointTab p_11_11_11_0_0_pointRun]; decide +kernel
theorem p_11_11_11_0_0_valid : p_11_11_11_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_11_11_11_0_0 W1 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_11_11_11_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_11_11_11_0_0

section Prof_p_14_12_12_0_0
def p_14_12_12_0_0 : Profile := ⟨HS3, ML7, [], [], ![0, 0, 0, 0], 0, 0, 257, 6164⟩
private def p_14_12_12_0_0_seedTab (i : ℕ) : Mass := ML8.getD i (fun _ => 0)
private theorem p_14_12_12_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_14_12_12_0_0.cutWeight 0) i k = p_14_12_12_0_0_seedTab i k := running_eq_table_fast 25 (p_14_12_12_0_0.cutWeight 0) p_14_12_12_0_0_seedTab (by decide) (by decide +kernel)
theorem p_14_12_12_0_0_seedLimit_eq : p_14_12_12_0_0.seedLimit = 919909804 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_14_12_12_0_0.cutWeight 0) p_14_12_12_0_0.history p_14_12_12_0_0_seedTab p_14_12_12_0_0_seedRun]; decide +kernel
private def p_14_12_12_0_0_pointTab (i : ℕ) : Mass := ML9.getD i (fun _ => 0)
private theorem p_14_12_12_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_14_12_12_0_0.cutWeight 2) i k = p_14_12_12_0_0_pointTab i k := running_eq_table_fast 25 (p_14_12_12_0_0.cutWeight 2) p_14_12_12_0_0_pointTab (by decide) (by decide +kernel)
theorem p_14_12_12_0_0_pointLimit_eq : p_14_12_12_0_0.pointLimit = 320712335448 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_14_12_12_0_0.cutWeight 2) (fun _ => p_14_12_12_0_0.initialMass) p_14_12_12_0_0_pointTab p_14_12_12_0_0_pointRun]; decide +kernel
theorem p_14_12_12_0_0_valid : p_14_12_12_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_14_12_12_0_0 W2 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_14_12_12_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_14_12_12_0_0

section Prof_p_14_14_0_0_0
def p_14_14_0_0_0 : Profile := ⟨HS4, ML10, [], [], ![0, 0, 0, 0], 0, 0, 257, 6164⟩
private def p_14_14_0_0_0_seedTab (i : ℕ) : Mass := ML11.getD i (fun _ => 0)
private theorem p_14_14_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_14_14_0_0_0.cutWeight 0) i k = p_14_14_0_0_0_seedTab i k := running_eq_table_fast 25 (p_14_14_0_0_0.cutWeight 0) p_14_14_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_14_14_0_0_0_seedLimit_eq : p_14_14_0_0_0.seedLimit = 898646384 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_14_14_0_0_0.cutWeight 0) p_14_14_0_0_0.history p_14_14_0_0_0_seedTab p_14_14_0_0_0_seedRun]; decide +kernel
private def p_14_14_0_0_0_pointTab (i : ℕ) : Mass := ML12.getD i (fun _ => 0)
private theorem p_14_14_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_14_14_0_0_0.cutWeight 2) i k = p_14_14_0_0_0_pointTab i k := running_eq_table_fast 25 (p_14_14_0_0_0.cutWeight 2) p_14_14_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_14_14_0_0_0_pointLimit_eq : p_14_14_0_0_0.pointLimit = 320712335448 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_14_14_0_0_0.cutWeight 2) (fun _ => p_14_14_0_0_0.initialMass) p_14_14_0_0_0_pointTab p_14_14_0_0_0_pointRun]; decide +kernel
theorem p_14_14_0_0_0_valid : p_14_14_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_14_14_0_0_0 W3 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_14_14_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_14_14_0_0_0

section Prof_p_14_14_14_0_0
def p_14_14_14_0_0 : Profile := ⟨HS5, ML13, [], [], ![0, 0, 0, 0], 0, 0, 257, 6164⟩
private def p_14_14_14_0_0_seedTab (i : ℕ) : Mass := ML14.getD i (fun _ => 0)
private theorem p_14_14_14_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_14_14_14_0_0.cutWeight 0) i k = p_14_14_14_0_0_seedTab i k := running_eq_table_fast 25 (p_14_14_14_0_0.cutWeight 0) p_14_14_14_0_0_seedTab (by decide) (by decide +kernel)
theorem p_14_14_14_0_0_seedLimit_eq : p_14_14_14_0_0.seedLimit = 843350356 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_14_14_14_0_0.cutWeight 0) p_14_14_14_0_0.history p_14_14_14_0_0_seedTab p_14_14_14_0_0_seedRun]; decide +kernel
private def p_14_14_14_0_0_pointTab (i : ℕ) : Mass := ML15.getD i (fun _ => 0)
private theorem p_14_14_14_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_14_14_14_0_0.cutWeight 2) i k = p_14_14_14_0_0_pointTab i k := running_eq_table_fast 25 (p_14_14_14_0_0.cutWeight 2) p_14_14_14_0_0_pointTab (by decide) (by decide +kernel)
theorem p_14_14_14_0_0_pointLimit_eq : p_14_14_14_0_0.pointLimit = 320712335448 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_14_14_14_0_0.cutWeight 2) (fun _ => p_14_14_14_0_0.initialMass) p_14_14_14_0_0_pointTab p_14_14_14_0_0_pointRun]; decide +kernel
theorem p_14_14_14_0_0_valid : p_14_14_14_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_14_14_14_0_0 W4 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_14_14_14_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_14_14_14_0_0

section Prof_p_15_12_12_0_0
def p_15_12_12_0_0 : Profile := ⟨HS6, ML16, [], [], ![0, 0, 0, 0], 0, 0, 257, 6164⟩
private def p_15_12_12_0_0_seedTab (i : ℕ) : Mass := ML8.getD i (fun _ => 0)
private theorem p_15_12_12_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_12_12_0_0.cutWeight 0) i k = p_15_12_12_0_0_seedTab i k := running_eq_table_fast 25 (p_15_12_12_0_0.cutWeight 0) p_15_12_12_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_12_12_0_0_seedLimit_eq : p_15_12_12_0_0.seedLimit = 914393304 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_12_12_0_0.cutWeight 0) p_15_12_12_0_0.history p_15_12_12_0_0_seedTab p_15_12_12_0_0_seedRun]; decide +kernel
private def p_15_12_12_0_0_pointTab (i : ℕ) : Mass := ML9.getD i (fun _ => 0)
private theorem p_15_12_12_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_12_12_0_0.cutWeight 2) i k = p_15_12_12_0_0_pointTab i k := running_eq_table_fast 25 (p_15_12_12_0_0.cutWeight 2) p_15_12_12_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_12_12_0_0_pointLimit_eq : p_15_12_12_0_0.pointLimit = 310599757632 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_12_12_0_0.cutWeight 2) (fun _ => p_15_12_12_0_0.initialMass) p_15_12_12_0_0_pointTab p_15_12_12_0_0_pointRun]; decide +kernel
theorem p_15_12_12_0_0_valid : p_15_12_12_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_15_12_12_0_0 W2 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_15_12_12_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_15_12_12_0_0

section Prof_p_15_15_0_0_0
def p_15_15_0_0_0 : Profile := ⟨HS7, ML17, [], [], ![0, 0, 0, 0], 0, 0, 257, 6164⟩
private def p_15_15_0_0_0_seedTab (i : ℕ) : Mass := ML11.getD i (fun _ => 0)
private theorem p_15_15_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_15_0_0_0.cutWeight 0) i k = p_15_15_0_0_0_seedTab i k := running_eq_table_fast 25 (p_15_15_0_0_0.cutWeight 0) p_15_15_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_15_0_0_0_seedLimit_eq : p_15_15_0_0_0.seedLimit = 887545384 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_15_0_0_0.cutWeight 0) p_15_15_0_0_0.history p_15_15_0_0_0_seedTab p_15_15_0_0_0_seedRun]; decide +kernel
private def p_15_15_0_0_0_pointTab (i : ℕ) : Mass := ML12.getD i (fun _ => 0)
private theorem p_15_15_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_15_0_0_0.cutWeight 2) i k = p_15_15_0_0_0_pointTab i k := running_eq_table_fast 25 (p_15_15_0_0_0.cutWeight 2) p_15_15_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_15_0_0_0_pointLimit_eq : p_15_15_0_0_0.pointLimit = 300362525544 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_15_0_0_0.cutWeight 2) (fun _ => p_15_15_0_0_0.initialMass) p_15_15_0_0_0_pointTab p_15_15_0_0_0_pointRun]; decide +kernel
theorem p_15_15_0_0_0_valid : p_15_15_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_15_15_0_0_0 W3 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_15_15_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_15_15_0_0_0

section Prof_p_15_15_15_0_0
def p_15_15_15_0_0 : Profile := ⟨HS8, ML18, [], [], ![0, 0, 0, 0], 0, 0, 257, 6164⟩
private def p_15_15_15_0_0_seedTab (i : ℕ) : Mass := ML14.getD i (fun _ => 0)
private theorem p_15_15_15_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_15_15_0_0.cutWeight 0) i k = p_15_15_15_0_0_seedTab i k := running_eq_table_fast 25 (p_15_15_15_0_0.cutWeight 0) p_15_15_15_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_15_15_0_0_seedLimit_eq : p_15_15_15_0_0.seedLimit = 829979856 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_15_15_0_0.cutWeight 0) p_15_15_15_0_0.history p_15_15_15_0_0_seedTab p_15_15_15_0_0_seedRun]; decide +kernel
private def p_15_15_15_0_0_pointTab (i : ℕ) : Mass := ML15.getD i (fun _ => 0)
private theorem p_15_15_15_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_15_15_0_0.cutWeight 2) i k = p_15_15_15_0_0_pointTab i k := running_eq_table_fast 25 (p_15_15_15_0_0.cutWeight 2) p_15_15_15_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_15_15_0_0_pointLimit_eq : p_15_15_15_0_0.pointLimit = 296202189216 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_15_15_0_0.cutWeight 2) (fun _ => p_15_15_15_0_0.initialMass) p_15_15_15_0_0_pointTab p_15_15_15_0_0_pointRun]; decide +kernel
theorem p_15_15_15_0_0_valid : p_15_15_15_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_15_15_15_0_0 W4 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_15_15_15_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_15_15_15_0_0

section Prof_p_16_16_16_0_0
def p_16_16_16_0_0 : Profile := ⟨HS9, ML19, [], [], ![0, 0, 0, 0], 0, 0, 257, 4619⟩
private def p_16_16_16_0_0_seedTab (i : ℕ) : Mass := ML20.getD i (fun _ => 0)
private theorem p_16_16_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_16_16_16_0_0.cutWeight 0) i k = p_16_16_16_0_0_seedTab i k := running_eq_table_fast 25 (p_16_16_16_0_0.cutWeight 0) p_16_16_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_16_16_16_0_0_seedLimit_eq : p_16_16_16_0_0.seedLimit = (53717723011075 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_16_16_16_0_0.cutWeight 0) p_16_16_16_0_0.history p_16_16_16_0_0_seedTab p_16_16_16_0_0_seedRun]; decide +kernel
private def p_16_16_16_0_0_pointTab (i : ℕ) : Mass := ML21.getD i (fun _ => 0)
private theorem p_16_16_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_16_16_16_0_0.cutWeight 2) i k = p_16_16_16_0_0_pointTab i k := running_eq_table_fast 25 (p_16_16_16_0_0.cutWeight 2) p_16_16_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_16_16_16_0_0_pointLimit_eq : p_16_16_16_0_0.pointLimit = 306490552224 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_16_16_16_0_0.cutWeight 2) (fun _ => p_16_16_16_0_0.initialMass) p_16_16_16_0_0_pointTab p_16_16_16_0_0_pointRun]; decide +kernel
theorem p_16_16_16_0_0_valid : p_16_16_16_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_16_16_16_0_0 W5 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_16_16_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_16_16_16_0_0

section Prof_p_17_0_0_0_0
def p_17_0_0_0_0 : Profile := ⟨HS10, ML22, [], [], ![0, 0, 0, 0], 0, 0, 257, 5562⟩
private def p_17_0_0_0_0_seedTab (i : ℕ) : Mass := ML23.getD i (fun _ => 0)
private theorem p_17_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_0_0_0_0.cutWeight 0) i k = p_17_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_17_0_0_0_0.cutWeight 0) p_17_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_17_0_0_0_0_seedLimit_eq : p_17_0_0_0_0.seedLimit = (53764688635593 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_17_0_0_0_0.cutWeight 0) p_17_0_0_0_0.history p_17_0_0_0_0_seedTab p_17_0_0_0_0_seedRun]; decide +kernel
private def p_17_0_0_0_0_pointTab (i : ℕ) : Mass := ML24.getD i (fun _ => 0)
private theorem p_17_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_0_0_0_0.cutWeight 2) i k = p_17_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_17_0_0_0_0.cutWeight 2) p_17_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_17_0_0_0_0_pointLimit_eq : p_17_0_0_0_0.pointLimit = 296767078464 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_17_0_0_0_0.cutWeight 2) (fun _ => p_17_0_0_0_0.initialMass) p_17_0_0_0_0_pointTab p_17_0_0_0_0_pointRun]; decide +kernel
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

section Prof_p_19_0_0_0_0
def p_19_0_0_0_0 : Profile := ⟨HS11, ML25, [], [], ![0, 0, 0, 0], 0, 0, 257, 5562⟩
private def p_19_0_0_0_0_seedTab (i : ℕ) : Mass := ML26.getD i (fun _ => 0)
private theorem p_19_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_0_0_0_0.cutWeight 0) i k = p_19_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_19_0_0_0_0.cutWeight 0) p_19_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_0_0_0_0_seedLimit_eq : p_19_0_0_0_0.seedLimit = (51183582887385 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_0_0_0_0.cutWeight 0) p_19_0_0_0_0.history p_19_0_0_0_0_seedTab p_19_0_0_0_0_seedRun]; decide +kernel
private def p_19_0_0_0_0_pointTab (i : ℕ) : Mass := ML27.getD i (fun _ => 0)
private theorem p_19_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_0_0_0_0.cutWeight 2) i k = p_19_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_19_0_0_0_0.cutWeight 2) p_19_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_0_0_0_0_pointLimit_eq : p_19_0_0_0_0.pointLimit = 296767078464 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_0_0_0_0.cutWeight 2) (fun _ => p_19_0_0_0_0.initialMass) p_19_0_0_0_0_pointTab p_19_0_0_0_0_pointRun]; decide +kernel
theorem p_19_0_0_0_0_valid : p_19_0_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_0_0_0_0 W7 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_0_0_0_0

section Prof_p_19_17_16_0_0
def p_19_17_16_0_0 : Profile := ⟨HS12, ML28, [], [], ![0, 0, 0, 0], 0, 0, 257, 4619⟩
private def p_19_17_16_0_0_seedTab (i : ℕ) : Mass := ML29.getD i (fun _ => 0)
private theorem p_19_17_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_17_16_0_0.cutWeight 0) i k = p_19_17_16_0_0_seedTab i k := running_eq_table_fast 25 (p_19_17_16_0_0.cutWeight 0) p_19_17_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_17_16_0_0_seedLimit_eq : p_19_17_16_0_0.seedLimit = (50564593833867 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_17_16_0_0.cutWeight 0) p_19_17_16_0_0.history p_19_17_16_0_0_seedTab p_19_17_16_0_0_seedRun]; decide +kernel
private def p_19_17_16_0_0_pointTab (i : ℕ) : Mass := ML30.getD i (fun _ => 0)
private theorem p_19_17_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_17_16_0_0.cutWeight 2) i k = p_19_17_16_0_0_pointTab i k := running_eq_table_fast 25 (p_19_17_16_0_0.cutWeight 2) p_19_17_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_17_16_0_0_pointLimit_eq : p_19_17_16_0_0.pointLimit = 286923746784 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_17_16_0_0.cutWeight 2) (fun _ => p_19_17_16_0_0.initialMass) p_19_17_16_0_0_pointTab p_19_17_16_0_0_pointRun]; decide +kernel
theorem p_19_17_16_0_0_valid : p_19_17_16_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_17_16_0_0 W8 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_17_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_17_16_0_0

section Prof_p_19_18_18_0_0
def p_19_18_18_0_0 : Profile := ⟨HS13, ML31, [], [], ![0, 0, 0, 0], 0, 0, 257, 4619⟩
private def p_19_18_18_0_0_seedTab (i : ℕ) : Mass := ML32.getD i (fun _ => 0)
private theorem p_19_18_18_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_18_18_0_0.cutWeight 0) i k = p_19_18_18_0_0_seedTab i k := running_eq_table_fast 25 (p_19_18_18_0_0.cutWeight 0) p_19_18_18_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_18_18_0_0_seedLimit_eq : p_19_18_18_0_0.seedLimit = (47035537104435 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_18_18_0_0.cutWeight 0) p_19_18_18_0_0.history p_19_18_18_0_0_seedTab p_19_18_18_0_0_seedRun]; decide +kernel
private def p_19_18_18_0_0_pointTab (i : ℕ) : Mass := ML33.getD i (fun _ => 0)
private theorem p_19_18_18_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_18_18_0_0.cutWeight 2) i k = p_19_18_18_0_0_pointTab i k := running_eq_table_fast 25 (p_19_18_18_0_0.cutWeight 2) p_19_18_18_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_18_18_0_0_pointLimit_eq : p_19_18_18_0_0.pointLimit = 296767078464 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_18_18_0_0.cutWeight 2) (fun _ => p_19_18_18_0_0.initialMass) p_19_18_18_0_0_pointTab p_19_18_18_0_0_pointRun]; decide +kernel
theorem p_19_18_18_0_0_valid : p_19_18_18_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_18_18_0_0 W9 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_18_18_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_18_18_0_0

section Prof_p_19_18_2_0_0
def p_19_18_2_0_0 : Profile := ⟨HS14, ML34, [], [], ![0, 0, 0, 0], 0, 0, 257, 4998⟩
private def p_19_18_2_0_0_seedTab (i : ℕ) : Mass := ML35.getD i (fun _ => 0)
private theorem p_19_18_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_18_2_0_0.cutWeight 0) i k = p_19_18_2_0_0_seedTab i k := running_eq_table_fast 25 (p_19_18_2_0_0.cutWeight 0) p_19_18_2_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_18_2_0_0_seedLimit_eq : p_19_18_2_0_0.seedLimit = (47153674731381 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_18_2_0_0.cutWeight 0) p_19_18_2_0_0.history p_19_18_2_0_0_seedTab p_19_18_2_0_0_seedRun]; decide +kernel
private def p_19_18_2_0_0_pointTab (i : ℕ) : Mass := ML36.getD i (fun _ => 0)
private theorem p_19_18_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_18_2_0_0.cutWeight 2) i k = p_19_18_2_0_0_pointTab i k := running_eq_table_fast 25 (p_19_18_2_0_0.cutWeight 2) p_19_18_2_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_18_2_0_0_pointLimit_eq : p_19_18_2_0_0.pointLimit = 296767078464 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_18_2_0_0.cutWeight 2) (fun _ => p_19_18_2_0_0.initialMass) p_19_18_2_0_0_pointTab p_19_18_2_0_0_pointRun]; decide +kernel
theorem p_19_18_2_0_0_valid : p_19_18_2_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_18_2_0_0 W10 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_18_2_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_18_2_0_0

section Prof_p_19_19_0_0_0
def p_19_19_0_0_0 : Profile := ⟨HS15, ML37, [], [], ![0, 0, 0, 0], 0, 0, 257, 4998⟩
private def p_19_19_0_0_0_seedTab (i : ℕ) : Mass := ML38.getD i (fun _ => 0)
private theorem p_19_19_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_0_0_0.cutWeight 0) i k = p_19_19_0_0_0_seedTab i k := running_eq_table_fast 25 (p_19_19_0_0_0.cutWeight 0) p_19_19_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_19_0_0_0_seedLimit_eq : p_19_19_0_0_0.seedLimit = (48315250106253 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_19_0_0_0.cutWeight 0) p_19_19_0_0_0.history p_19_19_0_0_0_seedTab p_19_19_0_0_0_seedRun]; decide +kernel
private def p_19_19_0_0_0_pointTab (i : ℕ) : Mass := ML39.getD i (fun _ => 0)
private theorem p_19_19_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_0_0_0.cutWeight 2) i k = p_19_19_0_0_0_pointTab i k := running_eq_table_fast 25 (p_19_19_0_0_0.cutWeight 2) p_19_19_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_19_0_0_0_pointLimit_eq : p_19_19_0_0_0.pointLimit = 286923746784 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_19_0_0_0.cutWeight 2) (fun _ => p_19_19_0_0_0.initialMass) p_19_19_0_0_0_pointTab p_19_19_0_0_0_pointRun]; decide +kernel
theorem p_19_19_0_0_0_valid : p_19_19_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_19_0_0_0 W11 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_19_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_19_0_0_0

section Prof_p_19_19_16_0_0
def p_19_19_16_0_0 : Profile := ⟨HS16, ML40, [], [], ![0, 0, 0, 0], 0, 0, 257, 4619⟩
private def p_19_19_16_0_0_seedTab (i : ℕ) : Mass := ML41.getD i (fun _ => 0)
private theorem p_19_19_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_16_0_0.cutWeight 0) i k = p_19_19_16_0_0_seedTab i k := running_eq_table_fast 25 (p_19_19_16_0_0.cutWeight 0) p_19_19_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_19_16_0_0_seedLimit_eq : p_19_19_16_0_0.seedLimit = (48197112479307 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_19_16_0_0.cutWeight 0) p_19_19_16_0_0.history p_19_19_16_0_0_seedTab p_19_19_16_0_0_seedRun]; decide +kernel
private def p_19_19_16_0_0_pointTab (i : ℕ) : Mass := ML42.getD i (fun _ => 0)
private theorem p_19_19_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_16_0_0.cutWeight 2) i k = p_19_19_16_0_0_pointTab i k := running_eq_table_fast 25 (p_19_19_16_0_0.cutWeight 2) p_19_19_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_19_16_0_0_pointLimit_eq : p_19_19_16_0_0.pointLimit = 286923746784 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_19_16_0_0.cutWeight 2) (fun _ => p_19_19_16_0_0.initialMass) p_19_19_16_0_0_pointTab p_19_19_16_0_0_pointRun]; decide +kernel
theorem p_19_19_16_0_0_valid : p_19_19_16_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_19_16_0_0 W8 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_19_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_19_16_0_0

section Prof_p_19_19_17_0_0
def p_19_19_17_0_0 : Profile := ⟨HS17, ML43, [], [], ![0, 0, 0, 0], 0, 0, 257, 4619⟩
private def p_19_19_17_0_0_seedTab (i : ℕ) : Mass := ML41.getD i (fun _ => 0)
private theorem p_19_19_17_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_17_0_0.cutWeight 0) i k = p_19_19_17_0_0_seedTab i k := running_eq_table_fast 25 (p_19_19_17_0_0.cutWeight 0) p_19_19_17_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_19_17_0_0_seedLimit_eq : p_19_19_17_0_0.seedLimit = (48080167413807 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_19_17_0_0.cutWeight 0) p_19_19_17_0_0.history p_19_19_17_0_0_seedTab p_19_19_17_0_0_seedRun]; decide +kernel
private def p_19_19_17_0_0_pointTab (i : ℕ) : Mass := ML42.getD i (fun _ => 0)
private theorem p_19_19_17_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_17_0_0.cutWeight 2) i k = p_19_19_17_0_0_pointTab i k := running_eq_table_fast 25 (p_19_19_17_0_0.cutWeight 2) p_19_19_17_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_19_17_0_0_pointLimit_eq : p_19_19_17_0_0.pointLimit = 282923488704 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_19_17_0_0.cutWeight 2) (fun _ => p_19_19_17_0_0.initialMass) p_19_19_17_0_0_pointTab p_19_19_17_0_0_pointRun]; decide +kernel
theorem p_19_19_17_0_0_valid : p_19_19_17_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_19_17_0_0 W8 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_19_17_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_19_17_0_0

section Prof_p_19_19_18_0_0
def p_19_19_18_0_0 : Profile := ⟨HS18, ML44, [], [], ![0, 0, 0, 0], 0, 0, 257, 4619⟩
private def p_19_19_18_0_0_seedTab (i : ℕ) : Mass := ML32.getD i (fun _ => 0)
private theorem p_19_19_18_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_18_0_0.cutWeight 0) i k = p_19_19_18_0_0_seedTab i k := running_eq_table_fast 25 (p_19_19_18_0_0.cutWeight 0) p_19_19_18_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_19_18_0_0_seedLimit_eq : p_19_19_18_0_0.seedLimit = (46747773403935 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_19_18_0_0.cutWeight 0) p_19_19_18_0_0.history p_19_19_18_0_0_seedTab p_19_19_18_0_0_seedRun]; decide +kernel
private def p_19_19_18_0_0_pointTab (i : ℕ) : Mass := ML33.getD i (fun _ => 0)
private theorem p_19_19_18_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_18_0_0.cutWeight 2) i k = p_19_19_18_0_0_pointTab i k := running_eq_table_fast 25 (p_19_19_18_0_0.cutWeight 2) p_19_19_18_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_19_18_0_0_pointLimit_eq : p_19_19_18_0_0.pointLimit = 286923746784 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_19_18_0_0.cutWeight 2) (fun _ => p_19_19_18_0_0.initialMass) p_19_19_18_0_0_pointTab p_19_19_18_0_0_pointRun]; decide +kernel
theorem p_19_19_18_0_0_valid : p_19_19_18_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_19_18_0_0 W9 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_19_18_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_19_18_0_0

section Prof_p_19_19_19_0_0
def p_19_19_19_0_0 : Profile := ⟨HS19, ML45, [], [], ![0, 0, 0, 0], 0, 0, 257, 4619⟩
private def p_19_19_19_0_0_seedTab (i : ℕ) : Mass := ML32.getD i (fun _ => 0)
private theorem p_19_19_19_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_19_0_0.cutWeight 0) i k = p_19_19_19_0_0_seedTab i k := running_eq_table_fast 25 (p_19_19_19_0_0.cutWeight 0) p_19_19_19_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_19_19_0_0_seedLimit_eq : p_19_19_19_0_0.seedLimit = (46630828338435 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_19_19_0_0.cutWeight 0) p_19_19_19_0_0.history p_19_19_19_0_0_seedTab p_19_19_19_0_0_seedRun]; decide +kernel
private def p_19_19_19_0_0_pointTab (i : ℕ) : Mass := ML33.getD i (fun _ => 0)
private theorem p_19_19_19_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_19_0_0.cutWeight 2) i k = p_19_19_19_0_0_pointTab i k := running_eq_table_fast 25 (p_19_19_19_0_0.cutWeight 2) p_19_19_19_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_19_19_0_0_pointLimit_eq : p_19_19_19_0_0.pointLimit = 282923488704 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_19_19_0_0.cutWeight 2) (fun _ => p_19_19_19_0_0.initialMass) p_19_19_19_0_0_pointTab p_19_19_19_0_0_pointRun]; decide +kernel
theorem p_19_19_19_0_0_valid : p_19_19_19_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_19_19_0_0 W9 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_19_19_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_19_19_0_0

section Prof_p_19_19_1_0_0
def p_19_19_1_0_0 : Profile := ⟨HS20, ML46, [], [], ![0, 0, 0, 0], 0, 0, 257, 4998⟩
private def p_19_19_1_0_0_seedTab (i : ℕ) : Mass := ML38.getD i (fun _ => 0)
private theorem p_19_19_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_1_0_0.cutWeight 0) i k = p_19_19_1_0_0_seedTab i k := running_eq_table_fast 25 (p_19_19_1_0_0.cutWeight 0) p_19_19_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_19_1_0_0_seedLimit_eq : p_19_19_1_0_0.seedLimit = (48198305040753 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_19_1_0_0.cutWeight 0) p_19_19_1_0_0.history p_19_19_1_0_0_seedTab p_19_19_1_0_0_seedRun]; decide +kernel
private def p_19_19_1_0_0_pointTab (i : ℕ) : Mass := ML39.getD i (fun _ => 0)
private theorem p_19_19_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_1_0_0.cutWeight 2) i k = p_19_19_1_0_0_pointTab i k := running_eq_table_fast 25 (p_19_19_1_0_0.cutWeight 2) p_19_19_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_19_1_0_0_pointLimit_eq : p_19_19_1_0_0.pointLimit = 282923488704 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_19_1_0_0.cutWeight 2) (fun _ => p_19_19_1_0_0.initialMass) p_19_19_1_0_0_pointTab p_19_19_1_0_0_pointRun]; decide +kernel
theorem p_19_19_1_0_0_valid : p_19_19_1_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_19_1_0_0 W11 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_19_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_19_1_0_0

section Prof_p_19_19_2_0_0
def p_19_19_2_0_0 : Profile := ⟨HS21, ML47, [], [], ![0, 0, 0, 0], 0, 0, 257, 4998⟩
private def p_19_19_2_0_0_seedTab (i : ℕ) : Mass := ML35.getD i (fun _ => 0)
private theorem p_19_19_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_2_0_0.cutWeight 0) i k = p_19_19_2_0_0_seedTab i k := running_eq_table_fast 25 (p_19_19_2_0_0.cutWeight 0) p_19_19_2_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_19_2_0_0_seedLimit_eq : p_19_19_2_0_0.seedLimit = (46865911030881 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_19_2_0_0.cutWeight 0) p_19_19_2_0_0.history p_19_19_2_0_0_seedTab p_19_19_2_0_0_seedRun]; decide +kernel
private def p_19_19_2_0_0_pointTab (i : ℕ) : Mass := ML36.getD i (fun _ => 0)
private theorem p_19_19_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_2_0_0.cutWeight 2) i k = p_19_19_2_0_0_pointTab i k := running_eq_table_fast 25 (p_19_19_2_0_0.cutWeight 2) p_19_19_2_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_19_2_0_0_pointLimit_eq : p_19_19_2_0_0.pointLimit = 286923746784 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_19_2_0_0.cutWeight 2) (fun _ => p_19_19_2_0_0.initialMass) p_19_19_2_0_0_pointTab p_19_19_2_0_0_pointRun]; decide +kernel
theorem p_19_19_2_0_0_valid : p_19_19_2_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_19_2_0_0 W10 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_19_2_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_19_2_0_0

section Prof_p_19_19_3_0_0
def p_19_19_3_0_0 : Profile := ⟨HS22, ML48, [], [], ![0, 0, 0, 0], 0, 0, 257, 4998⟩
private def p_19_19_3_0_0_seedTab (i : ℕ) : Mass := ML35.getD i (fun _ => 0)
private theorem p_19_19_3_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_3_0_0.cutWeight 0) i k = p_19_19_3_0_0_seedTab i k := running_eq_table_fast 25 (p_19_19_3_0_0.cutWeight 0) p_19_19_3_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_19_3_0_0_seedLimit_eq : p_19_19_3_0_0.seedLimit = (46748965965381 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_19_3_0_0.cutWeight 0) p_19_19_3_0_0.history p_19_19_3_0_0_seedTab p_19_19_3_0_0_seedRun]; decide +kernel
private def p_19_19_3_0_0_pointTab (i : ℕ) : Mass := ML36.getD i (fun _ => 0)
private theorem p_19_19_3_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_3_0_0.cutWeight 2) i k = p_19_19_3_0_0_pointTab i k := running_eq_table_fast 25 (p_19_19_3_0_0.cutWeight 2) p_19_19_3_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_19_3_0_0_pointLimit_eq : p_19_19_3_0_0.pointLimit = 282923488704 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_19_3_0_0.cutWeight 2) (fun _ => p_19_19_3_0_0.initialMass) p_19_19_3_0_0_pointTab p_19_19_3_0_0_pointRun]; decide +kernel
theorem p_19_19_3_0_0_valid : p_19_19_3_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_19_3_0_0 W10 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_19_3_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_19_3_0_0

section Prof_p_19_3_0_0_0
def p_19_3_0_0_0 : Profile := ⟨HS23, ML49, [], [], ![0, 0, 0, 0], 0, 0, 257, 5562⟩
private def p_19_3_0_0_0_seedTab (i : ℕ) : Mass := ML50.getD i (fun _ => 0)
private theorem p_19_3_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_3_0_0_0.cutWeight 0) i k = p_19_3_0_0_0_seedTab i k := running_eq_table_fast 25 (p_19_3_0_0_0.cutWeight 0) p_19_3_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_3_0_0_0_seedLimit_eq : p_19_3_0_0_0.seedLimit = (48528337832325 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_3_0_0_0.cutWeight 0) p_19_3_0_0_0.history p_19_3_0_0_0_seedTab p_19_3_0_0_0_seedRun]; decide +kernel
private def p_19_3_0_0_0_pointTab (i : ℕ) : Mass := ML51.getD i (fun _ => 0)
private theorem p_19_3_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_3_0_0_0.cutWeight 2) i k = p_19_3_0_0_0_pointTab i k := running_eq_table_fast 25 (p_19_3_0_0_0.cutWeight 2) p_19_3_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_3_0_0_0_pointLimit_eq : p_19_3_0_0_0.pointLimit = 286923746784 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_3_0_0_0.cutWeight 2) (fun _ => p_19_3_0_0_0.initialMass) p_19_3_0_0_0_pointTab p_19_3_0_0_0_pointRun]; decide +kernel
theorem p_19_3_0_0_0_valid : p_19_3_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_3_0_0_0 W7 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_3_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_3_0_0_0

section Prof_p_19_3_2_0_0
def p_19_3_2_0_0 : Profile := ⟨HS24, ML52, [], [], ![0, 0, 0, 0], 0, 0, 257, 5562⟩
private def p_19_3_2_0_0_seedTab (i : ℕ) : Mass := ML53.getD i (fun _ => 0)
private theorem p_19_3_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_3_2_0_0.cutWeight 0) i k = p_19_3_2_0_0_seedTab i k := running_eq_table_fast 25 (p_19_3_2_0_0.cutWeight 0) p_19_3_2_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_3_2_0_0_seedLimit_eq : p_19_3_2_0_0.seedLimit = (47078998756953 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_3_2_0_0.cutWeight 0) p_19_3_2_0_0.history p_19_3_2_0_0_seedTab p_19_3_2_0_0_seedRun]; decide +kernel
private def p_19_3_2_0_0_pointTab (i : ℕ) : Mass := ML54.getD i (fun _ => 0)
private theorem p_19_3_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_3_2_0_0.cutWeight 2) i k = p_19_3_2_0_0_pointTab i k := running_eq_table_fast 25 (p_19_3_2_0_0.cutWeight 2) p_19_3_2_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_3_2_0_0_pointLimit_eq : p_19_3_2_0_0.pointLimit = 286923746784 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_3_2_0_0.cutWeight 2) (fun _ => p_19_3_2_0_0.initialMass) p_19_3_2_0_0_pointTab p_19_3_2_0_0_pointRun]; decide +kernel
theorem p_19_3_2_0_0_valid : p_19_3_2_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_3_2_0_0 W12 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_3_2_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_3_2_0_0

section Prof_p_22_20_20_0_0
def p_22_20_20_0_0 : Profile := ⟨HS25, ML55, [], [], ![0, 0, 0, 0], 0, 0, 257, 4619⟩
private def p_22_20_20_0_0_seedTab (i : ℕ) : Mass := ML56.getD i (fun _ => 0)
private theorem p_22_20_20_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_22_20_20_0_0.cutWeight 0) i k = p_22_20_20_0_0_seedTab i k := running_eq_table_fast 25 (p_22_20_20_0_0.cutWeight 0) p_22_20_20_0_0_seedTab (by decide) (by decide +kernel)
theorem p_22_20_20_0_0_seedLimit_eq : p_22_20_20_0_0.seedLimit = (50074133855452 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_22_20_20_0_0.cutWeight 0) p_22_20_20_0_0.history p_22_20_20_0_0_seedTab p_22_20_20_0_0_seedRun]; decide +kernel
private def p_22_20_20_0_0_pointTab (i : ℕ) : Mass := ML57.getD i (fun _ => 0)
private theorem p_22_20_20_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_22_20_20_0_0.cutWeight 2) i k = p_22_20_20_0_0_pointTab i k := running_eq_table_fast 25 (p_22_20_20_0_0.cutWeight 2) p_22_20_20_0_0_pointTab (by decide) (by decide +kernel)
theorem p_22_20_20_0_0_pointLimit_eq : p_22_20_20_0_0.pointLimit = 306490552224 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_22_20_20_0_0.cutWeight 2) (fun _ => p_22_20_20_0_0.initialMass) p_22_20_20_0_0_pointTab p_22_20_20_0_0_pointRun]; decide +kernel
theorem p_22_20_20_0_0_valid : p_22_20_20_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_22_20_20_0_0 W13 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_22_20_20_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_22_20_20_0_0

section Prof_p_22_22_0_0_0
def p_22_22_0_0_0 : Profile := ⟨HS26, ML58, [], [], ![0, 0, 0, 0], 0, 0, 257, 4998⟩
private def p_22_22_0_0_0_seedTab (i : ℕ) : Mass := ML59.getD i (fun _ => 0)
private theorem p_22_22_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_22_22_0_0_0.cutWeight 0) i k = p_22_22_0_0_0_seedTab i k := running_eq_table_fast 25 (p_22_22_0_0_0.cutWeight 0) p_22_22_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_22_22_0_0_0_seedLimit_eq : p_22_22_0_0_0.seedLimit = (48139304902572 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_22_22_0_0_0.cutWeight 0) p_22_22_0_0_0.history p_22_22_0_0_0_seedTab p_22_22_0_0_0_seedRun]; decide +kernel
private def p_22_22_0_0_0_pointTab (i : ℕ) : Mass := ML60.getD i (fun _ => 0)
private theorem p_22_22_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_22_22_0_0_0.cutWeight 2) i k = p_22_22_0_0_0_pointTab i k := running_eq_table_fast 25 (p_22_22_0_0_0.cutWeight 2) p_22_22_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_22_22_0_0_0_pointLimit_eq : p_22_22_0_0_0.pointLimit = 306490552224 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_22_22_0_0_0.cutWeight 2) (fun _ => p_22_22_0_0_0.initialMass) p_22_22_0_0_0_pointTab p_22_22_0_0_0_pointRun]; decide +kernel
theorem p_22_22_0_0_0_valid : p_22_22_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_22_22_0_0_0 W14 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_22_22_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_22_22_0_0_0

section Prof_p_22_22_22_0_0
def p_22_22_22_0_0 : Profile := ⟨HS27, ML61, [], [], ![0, 0, 0, 0], 0, 0, 257, 4619⟩
private def p_22_22_22_0_0_seedTab (i : ℕ) : Mass := ML62.getD i (fun _ => 0)
private theorem p_22_22_22_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_22_22_22_0_0.cutWeight 0) i k = p_22_22_22_0_0_seedTab i k := running_eq_table_fast 25 (p_22_22_22_0_0.cutWeight 0) p_22_22_22_0_0_seedTab (by decide) (by decide +kernel)
theorem p_22_22_22_0_0_seedLimit_eq : p_22_22_22_0_0.seedLimit = (46129102059460 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_22_22_22_0_0.cutWeight 0) p_22_22_22_0_0.history p_22_22_22_0_0_seedTab p_22_22_22_0_0_seedRun]; decide +kernel
private def p_22_22_22_0_0_pointTab (i : ℕ) : Mass := ML63.getD i (fun _ => 0)
private theorem p_22_22_22_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_22_22_22_0_0.cutWeight 2) i k = p_22_22_22_0_0_pointTab i k := running_eq_table_fast 25 (p_22_22_22_0_0.cutWeight 2) p_22_22_22_0_0_pointTab (by decide) (by decide +kernel)
theorem p_22_22_22_0_0_pointLimit_eq : p_22_22_22_0_0.pointLimit = 306490552224 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_22_22_22_0_0.cutWeight 2) (fun _ => p_22_22_22_0_0.initialMass) p_22_22_22_0_0_pointTab p_22_22_22_0_0_pointRun]; decide +kernel
theorem p_22_22_22_0_0_valid : p_22_22_22_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_22_22_22_0_0 W15 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_22_22_22_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_22_22_22_0_0

section Prof_p_23_23_23_0_0
def p_23_23_23_0_0 : Profile := ⟨HS28, ML64, [], [], ![0, 0, 0, 0], 0, 0, 257, 4619⟩
private def p_23_23_23_0_0_seedTab (i : ℕ) : Mass := ML62.getD i (fun _ => 0)
private theorem p_23_23_23_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_23_23_23_0_0.cutWeight 0) i k = p_23_23_23_0_0_seedTab i k := running_eq_table_fast 25 (p_23_23_23_0_0.cutWeight 0) p_23_23_23_0_0_seedTab (by decide) (by decide +kernel)
theorem p_23_23_23_0_0_seedLimit_eq : p_23_23_23_0_0.seedLimit = (45440133564960 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_23_23_23_0_0.cutWeight 0) p_23_23_23_0_0.history p_23_23_23_0_0_seedTab p_23_23_23_0_0_seedRun]; decide +kernel
private def p_23_23_23_0_0_pointTab (i : ℕ) : Mass := ML63.getD i (fun _ => 0)
private theorem p_23_23_23_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_23_23_23_0_0.cutWeight 2) i k = p_23_23_23_0_0_pointTab i k := running_eq_table_fast 25 (p_23_23_23_0_0.cutWeight 2) p_23_23_23_0_0_pointTab (by decide) (by decide +kernel)
theorem p_23_23_23_0_0_pointLimit_eq : p_23_23_23_0_0.pointLimit = 282923488704 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_23_23_23_0_0.cutWeight 2) (fun _ => p_23_23_23_0_0.initialMass) p_23_23_23_0_0_pointTab p_23_23_23_0_0_pointRun]; decide +kernel
theorem p_23_23_23_0_0_valid : p_23_23_23_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_23_23_23_0_0 W15 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_23_23_23_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_23_23_23_0_0

section Prof_p_25_25_25_0_0
def p_25_25_25_0_0 : Profile := ⟨HS29, ML65, [], [], ![0, 0, 0, 0], 0, 0, 257, 4619⟩
private def p_25_25_25_0_0_seedTab (i : ℕ) : Mass := ML66.getD i (fun _ => 0)
private theorem p_25_25_25_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_25_25_0_0.cutWeight 0) i k = p_25_25_25_0_0_seedTab i k := running_eq_table_fast 25 (p_25_25_25_0_0.cutWeight 0) p_25_25_25_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_25_25_0_0_seedLimit_eq : p_25_25_25_0_0.seedLimit = (50049141620575 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_25_25_0_0.cutWeight 0) p_25_25_25_0_0.history p_25_25_25_0_0_seedTab p_25_25_25_0_0_seedRun]; decide +kernel
private def p_25_25_25_0_0_pointTab (i : ℕ) : Mass := ML67.getD i (fun _ => 0)
private theorem p_25_25_25_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_25_25_0_0.cutWeight 2) i k = p_25_25_25_0_0_pointTab i k := running_eq_table_fast 25 (p_25_25_25_0_0.cutWeight 2) p_25_25_25_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_25_25_0_0_pointLimit_eq : p_25_25_25_0_0.pointLimit = 282923488704 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_25_25_0_0.cutWeight 2) (fun _ => p_25_25_25_0_0.initialMass) p_25_25_25_0_0_pointTab p_25_25_25_0_0_pointRun]; decide +kernel
theorem p_25_25_25_0_0_valid : p_25_25_25_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_25_25_25_0_0 W16 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_25_25_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_25_25_0_0

section Prof_p_26_24_24_0_0
def p_26_24_24_0_0 : Profile := ⟨HS30, ML68, [], [], ![0, 0, 0, 0], 0, 0, 257, 4619⟩
private def p_26_24_24_0_0_seedTab (i : ℕ) : Mass := ML69.getD i (fun _ => 0)
private theorem p_26_24_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_26_24_24_0_0.cutWeight 0) i k = p_26_24_24_0_0_seedTab i k := running_eq_table_fast 25 (p_26_24_24_0_0.cutWeight 0) p_26_24_24_0_0_seedTab (by decide) (by decide +kernel)
theorem p_26_24_24_0_0_seedLimit_eq : p_26_24_24_0_0.seedLimit = (48157004366867 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_26_24_24_0_0.cutWeight 0) p_26_24_24_0_0.history p_26_24_24_0_0_seedTab p_26_24_24_0_0_seedRun]; decide +kernel
private def p_26_24_24_0_0_pointTab (i : ℕ) : Mass := ML70.getD i (fun _ => 0)
private theorem p_26_24_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_26_24_24_0_0.cutWeight 2) i k = p_26_24_24_0_0_pointTab i k := running_eq_table_fast 25 (p_26_24_24_0_0.cutWeight 2) p_26_24_24_0_0_pointTab (by decide) (by decide +kernel)
theorem p_26_24_24_0_0_pointLimit_eq : p_26_24_24_0_0.pointLimit = 306490552224 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_26_24_24_0_0.cutWeight 2) (fun _ => p_26_24_24_0_0.initialMass) p_26_24_24_0_0_pointTab p_26_24_24_0_0_pointRun]; decide +kernel
theorem p_26_24_24_0_0_valid : p_26_24_24_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_26_24_24_0_0 W17 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_26_24_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_26_24_24_0_0

section Prof_p_26_26_0_0_0
def p_26_26_0_0_0 : Profile := ⟨HS31, ML71, [], [], ![0, 0, 0, 0], 0, 0, 257, 4998⟩
private def p_26_26_0_0_0_seedTab (i : ℕ) : Mass := ML72.getD i (fun _ => 0)
private theorem p_26_26_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_26_26_0_0_0.cutWeight 0) i k = p_26_26_0_0_0_seedTab i k := running_eq_table_fast 25 (p_26_26_0_0_0.cutWeight 0) p_26_26_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_26_26_0_0_0_seedLimit_eq : p_26_26_0_0_0.seedLimit = (46779135318888 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_26_26_0_0_0.cutWeight 0) p_26_26_0_0_0.history p_26_26_0_0_0_seedTab p_26_26_0_0_0_seedRun]; decide +kernel
private def p_26_26_0_0_0_pointTab (i : ℕ) : Mass := ML73.getD i (fun _ => 0)
private theorem p_26_26_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_26_26_0_0_0.cutWeight 2) i k = p_26_26_0_0_0_pointTab i k := running_eq_table_fast 25 (p_26_26_0_0_0.cutWeight 2) p_26_26_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_26_26_0_0_0_pointLimit_eq : p_26_26_0_0_0.pointLimit = 306490552224 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_26_26_0_0_0.cutWeight 2) (fun _ => p_26_26_0_0_0.initialMass) p_26_26_0_0_0_pointTab p_26_26_0_0_0_pointRun]; decide +kernel
theorem p_26_26_0_0_0_valid : p_26_26_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_26_26_0_0_0 W18 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_26_26_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_26_26_0_0_0

section Prof_p_26_26_26_0_0
def p_26_26_26_0_0 : Profile := ⟨HS32, ML74, [], [], ![0, 0, 0, 0], 0, 0, 257, 4619⟩
private def p_26_26_26_0_0_seedTab (i : ℕ) : Mass := ML75.getD i (fun _ => 0)
private theorem p_26_26_26_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_26_26_26_0_0.cutWeight 0) i k = p_26_26_26_0_0_seedTab i k := running_eq_table_fast 25 (p_26_26_26_0_0.cutWeight 0) p_26_26_26_0_0_seedTab (by decide) (by decide +kernel)
theorem p_26_26_26_0_0_seedLimit_eq : p_26_26_26_0_0.seedLimit = (44340183936935 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_26_26_26_0_0.cutWeight 0) p_26_26_26_0_0.history p_26_26_26_0_0_seedTab p_26_26_26_0_0_seedRun]; decide +kernel
private def p_26_26_26_0_0_pointTab (i : ℕ) : Mass := ML76.getD i (fun _ => 0)
private theorem p_26_26_26_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_26_26_26_0_0.cutWeight 2) i k = p_26_26_26_0_0_pointTab i k := running_eq_table_fast 25 (p_26_26_26_0_0.cutWeight 2) p_26_26_26_0_0_pointTab (by decide) (by decide +kernel)
theorem p_26_26_26_0_0_pointLimit_eq : p_26_26_26_0_0.pointLimit = 306490552224 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_26_26_26_0_0.cutWeight 2) (fun _ => p_26_26_26_0_0.initialMass) p_26_26_26_0_0_pointTab p_26_26_26_0_0_pointRun]; decide +kernel
theorem p_26_26_26_0_0_valid : p_26_26_26_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_26_26_26_0_0 W19 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_26_26_26_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_26_26_26_0_0

section Prof_p_27_27_0_0_0
def p_27_27_0_0_0 : Profile := ⟨HS33, ML77, [], [], ![0, 0, 0, 0], 0, 0, 257, 4998⟩
private def p_27_27_0_0_0_seedTab (i : ℕ) : Mass := ML72.getD i (fun _ => 0)
private theorem p_27_27_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_27_0_0_0.cutWeight 0) i k = p_27_27_0_0_0_seedTab i k := running_eq_table_fast 25 (p_27_27_0_0_0.cutWeight 0) p_27_27_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_27_0_0_0_seedLimit_eq : p_27_27_0_0_0.seedLimit = (46207111889888 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_27_0_0_0.cutWeight 0) p_27_27_0_0_0.history p_27_27_0_0_0_seedTab p_27_27_0_0_0_seedRun]; decide +kernel
private def p_27_27_0_0_0_pointTab (i : ℕ) : Mass := ML73.getD i (fun _ => 0)
private theorem p_27_27_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_27_0_0_0.cutWeight 2) i k = p_27_27_0_0_0_pointTab i k := running_eq_table_fast 25 (p_27_27_0_0_0.cutWeight 2) p_27_27_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_27_0_0_0_pointLimit_eq : p_27_27_0_0_0.pointLimit = 286923746784 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_27_0_0_0.cutWeight 2) (fun _ => p_27_27_0_0_0.initialMass) p_27_27_0_0_0_pointTab p_27_27_0_0_0_pointRun]; decide +kernel
theorem p_27_27_0_0_0_valid : p_27_27_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_27_27_0_0_0 W18 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_27_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_27_0_0_0

section Prof_p_27_27_27_0_0
def p_27_27_27_0_0 : Profile := ⟨HS34, ML78, [], [], ![0, 0, 0, 0], 0, 0, 257, 4619⟩
private def p_27_27_27_0_0_seedTab (i : ℕ) : Mass := ML75.getD i (fun _ => 0)
private theorem p_27_27_27_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_27_27_0_0.cutWeight 0) i k = p_27_27_27_0_0_seedTab i k := running_eq_table_fast 25 (p_27_27_27_0_0.cutWeight 0) p_27_27_27_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_27_27_0_0_seedLimit_eq : p_27_27_27_0_0.seedLimit = (43651215442435 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_27_27_0_0.cutWeight 0) p_27_27_27_0_0.history p_27_27_27_0_0_seedTab p_27_27_27_0_0_seedRun]; decide +kernel
private def p_27_27_27_0_0_pointTab (i : ℕ) : Mass := ML76.getD i (fun _ => 0)
private theorem p_27_27_27_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_27_27_0_0.cutWeight 2) i k = p_27_27_27_0_0_pointTab i k := running_eq_table_fast 25 (p_27_27_27_0_0.cutWeight 2) p_27_27_27_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_27_27_0_0_pointLimit_eq : p_27_27_27_0_0.pointLimit = 282923488704 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_27_27_0_0.cutWeight 2) (fun _ => p_27_27_27_0_0.initialMass) p_27_27_27_0_0_pointTab p_27_27_27_0_0_pointRun]; decide +kernel
theorem p_27_27_27_0_0_valid : p_27_27_27_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_27_27_27_0_0 W19 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_27_27_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_27_27_0_0

section Prof_p_28_12_12_0_0
def p_28_12_12_0_0 : Profile := ⟨HS35, ML79, [], [], ![0, 0, 0, 0], 0, 0, 257, 5562⟩
private def p_28_12_12_0_0_seedTab (i : ℕ) : Mass := ML80.getD i (fun _ => 0)
private theorem p_28_12_12_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_28_12_12_0_0.cutWeight 0) i k = p_28_12_12_0_0_seedTab i k := running_eq_table_fast 25 (p_28_12_12_0_0.cutWeight 0) p_28_12_12_0_0_seedTab (by decide) (by decide +kernel)
theorem p_28_12_12_0_0_seedLimit_eq : p_28_12_12_0_0.seedLimit = (49712773275112 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_28_12_12_0_0.cutWeight 0) p_28_12_12_0_0.history p_28_12_12_0_0_seedTab p_28_12_12_0_0_seedRun]; decide +kernel
private def p_28_12_12_0_0_pointTab (i : ℕ) : Mass := ML81.getD i (fun _ => 0)
private theorem p_28_12_12_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_28_12_12_0_0.cutWeight 2) i k = p_28_12_12_0_0_pointTab i k := running_eq_table_fast 25 (p_28_12_12_0_0.cutWeight 2) p_28_12_12_0_0_pointTab (by decide) (by decide +kernel)
theorem p_28_12_12_0_0_pointLimit_eq : p_28_12_12_0_0.pointLimit = 306490552224 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_28_12_12_0_0.cutWeight 2) (fun _ => p_28_12_12_0_0.initialMass) p_28_12_12_0_0_pointTab p_28_12_12_0_0_pointRun]; decide +kernel
theorem p_28_12_12_0_0_valid : p_28_12_12_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_28_12_12_0_0 W20 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_28_12_12_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_28_12_12_0_0

section Prof_p_28_20_0_0_0
def p_28_20_0_0_0 : Profile := ⟨HS36, ML82, [], [], ![0, 0, 0, 0], 0, 0, 257, 4998⟩
private def p_28_20_0_0_0_seedTab (i : ℕ) : Mass := ML83.getD i (fun _ => 0)
private theorem p_28_20_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_28_20_0_0_0.cutWeight 0) i k = p_28_20_0_0_0_seedTab i k := running_eq_table_fast 25 (p_28_20_0_0_0.cutWeight 0) p_28_20_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_28_20_0_0_0_seedLimit_eq : p_28_20_0_0_0.seedLimit = (51747815021568 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_28_20_0_0_0.cutWeight 0) p_28_20_0_0_0.history p_28_20_0_0_0_seedTab p_28_20_0_0_0_seedRun]; decide +kernel
private def p_28_20_0_0_0_pointTab (i : ℕ) : Mass := ML84.getD i (fun _ => 0)
private theorem p_28_20_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_28_20_0_0_0.cutWeight 2) i k = p_28_20_0_0_0_pointTab i k := running_eq_table_fast 25 (p_28_20_0_0_0.cutWeight 2) p_28_20_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_28_20_0_0_0_pointLimit_eq : p_28_20_0_0_0.pointLimit = 306490552224 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_28_20_0_0_0.cutWeight 2) (fun _ => p_28_20_0_0_0.initialMass) p_28_20_0_0_0_pointTab p_28_20_0_0_0_pointRun]; decide +kernel
theorem p_28_20_0_0_0_valid : p_28_20_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_28_20_0_0_0 W21 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_28_20_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_28_20_0_0_0

section Prof_p_28_20_20_0_0
def p_28_20_20_0_0 : Profile := ⟨HS37, ML85, [], [], ![0, 0, 0, 0], 0, 0, 257, 4619⟩
private def p_28_20_20_0_0_seedTab (i : ℕ) : Mass := ML86.getD i (fun _ => 0)
private theorem p_28_20_20_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_28_20_20_0_0.cutWeight 0) i k = p_28_20_20_0_0_seedTab i k := running_eq_table_fast 25 (p_28_20_20_0_0.cutWeight 0) p_28_20_20_0_0_seedTab (by decide) (by decide +kernel)
theorem p_28_20_20_0_0_seedLimit_eq : p_28_20_20_0_0.seedLimit = (51401856452300 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_28_20_20_0_0.cutWeight 0) p_28_20_20_0_0.history p_28_20_20_0_0_seedTab p_28_20_20_0_0_seedRun]; decide +kernel
private def p_28_20_20_0_0_pointTab (i : ℕ) : Mass := ML87.getD i (fun _ => 0)
private theorem p_28_20_20_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_28_20_20_0_0.cutWeight 2) i k = p_28_20_20_0_0_pointTab i k := running_eq_table_fast 25 (p_28_20_20_0_0.cutWeight 2) p_28_20_20_0_0_pointTab (by decide) (by decide +kernel)
theorem p_28_20_20_0_0_pointLimit_eq : p_28_20_20_0_0.pointLimit = 306490552224 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_28_20_20_0_0.cutWeight 2) (fun _ => p_28_20_20_0_0.initialMass) p_28_20_20_0_0_pointTab p_28_20_20_0_0_pointRun]; decide +kernel
theorem p_28_20_20_0_0_valid : p_28_20_20_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_28_20_20_0_0 W22 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_28_20_20_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_28_20_20_0_0

section Prof_p_28_24_24_0_0
def p_28_24_24_0_0 : Profile := ⟨HS38, ML88, [], [], ![0, 0, 0, 0], 0, 0, 257, 4619⟩
private def p_28_24_24_0_0_seedTab (i : ℕ) : Mass := ML89.getD i (fun _ => 0)
private theorem p_28_24_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_28_24_24_0_0.cutWeight 0) i k = p_28_24_24_0_0_seedTab i k := running_eq_table_fast 25 (p_28_24_24_0_0.cutWeight 0) p_28_24_24_0_0_seedTab (by decide) (by decide +kernel)
theorem p_28_24_24_0_0_seedLimit_eq : p_28_24_24_0_0.seedLimit = (50327534360193 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_28_24_24_0_0.cutWeight 0) p_28_24_24_0_0.history p_28_24_24_0_0_seedTab p_28_24_24_0_0_seedRun]; decide +kernel
private def p_28_24_24_0_0_pointTab (i : ℕ) : Mass := ML90.getD i (fun _ => 0)
private theorem p_28_24_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_28_24_24_0_0.cutWeight 2) i k = p_28_24_24_0_0_pointTab i k := running_eq_table_fast 25 (p_28_24_24_0_0.cutWeight 2) p_28_24_24_0_0_pointTab (by decide) (by decide +kernel)
theorem p_28_24_24_0_0_pointLimit_eq : p_28_24_24_0_0.pointLimit = 306490552224 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_28_24_24_0_0.cutWeight 2) (fun _ => p_28_24_24_0_0.initialMass) p_28_24_24_0_0_pointTab p_28_24_24_0_0_pointRun]; decide +kernel
theorem p_28_24_24_0_0_valid : p_28_24_24_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_28_24_24_0_0 W23 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_28_24_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_28_24_24_0_0

section Prof_p_28_28_12_0_0
def p_28_28_12_0_0 : Profile := ⟨HS39, ML91, [], [], ![0, 0, 0, 0], 0, 0, 257, 4998⟩
private def p_28_28_12_0_0_seedTab (i : ℕ) : Mass := ML92.getD i (fun _ => 0)
private theorem p_28_28_12_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_28_28_12_0_0.cutWeight 0) i k = p_28_28_12_0_0_seedTab i k := running_eq_table_fast 25 (p_28_28_12_0_0.cutWeight 0) p_28_28_12_0_0_seedTab (by decide) (by decide +kernel)
theorem p_28_28_12_0_0_seedLimit_eq : p_28_28_12_0_0.seedLimit = (49612224885040 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_28_28_12_0_0.cutWeight 0) p_28_28_12_0_0.history p_28_28_12_0_0_seedTab p_28_28_12_0_0_seedRun]; decide +kernel
private def p_28_28_12_0_0_pointTab (i : ℕ) : Mass := ML93.getD i (fun _ => 0)
private theorem p_28_28_12_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_28_28_12_0_0.cutWeight 2) i k = p_28_28_12_0_0_pointTab i k := running_eq_table_fast 25 (p_28_28_12_0_0.cutWeight 2) p_28_28_12_0_0_pointTab (by decide) (by decide +kernel)
theorem p_28_28_12_0_0_pointLimit_eq : p_28_28_12_0_0.pointLimit = 306490552224 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_28_28_12_0_0.cutWeight 2) (fun _ => p_28_28_12_0_0.initialMass) p_28_28_12_0_0_pointTab p_28_28_12_0_0_pointRun]; decide +kernel
theorem p_28_28_12_0_0_valid : p_28_28_12_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_28_28_12_0_0 W24 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_28_28_12_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_28_28_12_0_0

section Prof_p_28_28_20_0_0
def p_28_28_20_0_0 : Profile := ⟨HS40, ML94, [], [], ![0, 0, 0, 0], 0, 0, 257, 4619⟩
private def p_28_28_20_0_0_seedTab (i : ℕ) : Mass := ML95.getD i (fun _ => 0)
private theorem p_28_28_20_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_28_28_20_0_0.cutWeight 0) i k = p_28_28_20_0_0_seedTab i k := running_eq_table_fast 25 (p_28_28_20_0_0.cutWeight 0) p_28_28_20_0_0_seedTab (by decide) (by decide +kernel)
theorem p_28_28_20_0_0_seedLimit_eq : p_28_28_20_0_0.seedLimit = (50525014666612 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_28_28_20_0_0.cutWeight 0) p_28_28_20_0_0.history p_28_28_20_0_0_seedTab p_28_28_20_0_0_seedRun]; decide +kernel
private def p_28_28_20_0_0_pointTab (i : ℕ) : Mass := ML96.getD i (fun _ => 0)
private theorem p_28_28_20_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_28_28_20_0_0.cutWeight 2) i k = p_28_28_20_0_0_pointTab i k := running_eq_table_fast 25 (p_28_28_20_0_0.cutWeight 2) p_28_28_20_0_0_pointTab (by decide) (by decide +kernel)
theorem p_28_28_20_0_0_pointLimit_eq : p_28_28_20_0_0.pointLimit = 306490552224 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_28_28_20_0_0.cutWeight 2) (fun _ => p_28_28_20_0_0.initialMass) p_28_28_20_0_0_pointTab p_28_28_20_0_0_pointRun]; decide +kernel
theorem p_28_28_20_0_0_valid : p_28_28_20_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_28_28_20_0_0 W25 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_28_28_20_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_28_28_20_0_0

section Prof_p_28_28_28_0_0
def p_28_28_28_0_0 : Profile := ⟨HS41, ML97, [], [], ![0, 0, 0, 0], 0, 0, 257, 4619⟩
private def p_28_28_28_0_0_seedTab (i : ℕ) : Mass := ML98.getD i (fun _ => 0)
private theorem p_28_28_28_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_28_28_28_0_0.cutWeight 0) i k = p_28_28_28_0_0_seedTab i k := running_eq_table_fast 25 (p_28_28_28_0_0.cutWeight 0) p_28_28_28_0_0_seedTab (by decide) (by decide +kernel)
theorem p_28_28_28_0_0_seedLimit_eq : p_28_28_28_0_0.seedLimit = (49570789617406 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_28_28_28_0_0.cutWeight 0) p_28_28_28_0_0.history p_28_28_28_0_0_seedTab p_28_28_28_0_0_seedRun]; decide +kernel
private def p_28_28_28_0_0_pointTab (i : ℕ) : Mass := ML99.getD i (fun _ => 0)
private theorem p_28_28_28_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_28_28_28_0_0.cutWeight 2) i k = p_28_28_28_0_0_pointTab i k := running_eq_table_fast 25 (p_28_28_28_0_0.cutWeight 2) p_28_28_28_0_0_pointTab (by decide) (by decide +kernel)
theorem p_28_28_28_0_0_pointLimit_eq : p_28_28_28_0_0.pointLimit = 306490552224 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_28_28_28_0_0.cutWeight 2) (fun _ => p_28_28_28_0_0.initialMass) p_28_28_28_0_0_pointTab p_28_28_28_0_0_pointRun]; decide +kernel
theorem p_28_28_28_0_0_valid : p_28_28_28_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_28_28_28_0_0 W25 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_28_28_28_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_28_28_28_0_0

section Prof_p_28_4_4_0_0
def p_28_4_4_0_0 : Profile := ⟨HS42, ML100, [], [], ![0, 0, 0, 0], 0, 0, 257, 5562⟩
private def p_28_4_4_0_0_seedTab (i : ℕ) : Mass := ML101.getD i (fun _ => 0)
private theorem p_28_4_4_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_28_4_4_0_0.cutWeight 0) i k = p_28_4_4_0_0_seedTab i k := running_eq_table_fast 25 (p_28_4_4_0_0.cutWeight 0) p_28_4_4_0_0_seedTab (by decide) (by decide +kernel)
theorem p_28_4_4_0_0_seedLimit_eq : p_28_4_4_0_0.seedLimit = (51543840110006 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_28_4_4_0_0.cutWeight 0) p_28_4_4_0_0.history p_28_4_4_0_0_seedTab p_28_4_4_0_0_seedRun]; decide +kernel
private def p_28_4_4_0_0_pointTab (i : ℕ) : Mass := ML102.getD i (fun _ => 0)
private theorem p_28_4_4_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_28_4_4_0_0.cutWeight 2) i k = p_28_4_4_0_0_pointTab i k := running_eq_table_fast 25 (p_28_4_4_0_0.cutWeight 2) p_28_4_4_0_0_pointTab (by decide) (by decide +kernel)
theorem p_28_4_4_0_0_pointLimit_eq : p_28_4_4_0_0.pointLimit = 306490552224 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_28_4_4_0_0.cutWeight 2) (fun _ => p_28_4_4_0_0.initialMass) p_28_4_4_0_0_pointTab p_28_4_4_0_0_pointRun]; decide +kernel
theorem p_28_4_4_0_0_valid : p_28_4_4_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_28_4_4_0_0 W26 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_28_4_4_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_28_4_4_0_0

section Prof_p_29_12_12_0_0
def p_29_12_12_0_0 : Profile := ⟨HS43, ML103, [], [], ![0, 0, 0, 0], 0, 0, 257, 5562⟩
private def p_29_12_12_0_0_seedTab (i : ℕ) : Mass := ML80.getD i (fun _ => 0)
private theorem p_29_12_12_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_29_12_12_0_0.cutWeight 0) i k = p_29_12_12_0_0_seedTab i k := running_eq_table_fast 25 (p_29_12_12_0_0.cutWeight 0) p_29_12_12_0_0_seedTab (by decide) (by decide +kernel)
theorem p_29_12_12_0_0_seedLimit_eq : p_29_12_12_0_0.seedLimit = (49428513546612 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_29_12_12_0_0.cutWeight 0) p_29_12_12_0_0.history p_29_12_12_0_0_seedTab p_29_12_12_0_0_seedRun]; decide +kernel
private def p_29_12_12_0_0_pointTab (i : ℕ) : Mass := ML81.getD i (fun _ => 0)
private theorem p_29_12_12_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_29_12_12_0_0.cutWeight 2) i k = p_29_12_12_0_0_pointTab i k := running_eq_table_fast 25 (p_29_12_12_0_0.cutWeight 2) p_29_12_12_0_0_pointTab (by decide) (by decide +kernel)
theorem p_29_12_12_0_0_pointLimit_eq : p_29_12_12_0_0.pointLimit = 296767078464 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_29_12_12_0_0.cutWeight 2) (fun _ => p_29_12_12_0_0.initialMass) p_29_12_12_0_0_pointTab p_29_12_12_0_0_pointRun]; decide +kernel
theorem p_29_12_12_0_0_valid : p_29_12_12_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_29_12_12_0_0 W27 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_29_12_12_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_29_12_12_0_0

section Prof_p_29_16_16_0_0
def p_29_16_16_0_0 : Profile := ⟨HS44, ML104, [], [], ![0, 0, 0, 0], 0, 0, 257, 4619⟩
private def p_29_16_16_0_0_seedTab (i : ℕ) : Mass := ML105.getD i (fun _ => 0)
private theorem p_29_16_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_29_16_16_0_0.cutWeight 0) i k = p_29_16_16_0_0_seedTab i k := running_eq_table_fast 25 (p_29_16_16_0_0.cutWeight 0) p_29_16_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_29_16_16_0_0_seedLimit_eq : p_29_16_16_0_0.seedLimit = (51835964728547 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_29_16_16_0_0.cutWeight 0) p_29_16_16_0_0.history p_29_16_16_0_0_seedTab p_29_16_16_0_0_seedRun]; decide +kernel
private def p_29_16_16_0_0_pointTab (i : ℕ) : Mass := ML106.getD i (fun _ => 0)
private theorem p_29_16_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_29_16_16_0_0.cutWeight 2) i k = p_29_16_16_0_0_pointTab i k := running_eq_table_fast 25 (p_29_16_16_0_0.cutWeight 2) p_29_16_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_29_16_16_0_0_pointLimit_eq : p_29_16_16_0_0.pointLimit = 296767078464 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_29_16_16_0_0.cutWeight 2) (fun _ => p_29_16_16_0_0.initialMass) p_29_16_16_0_0_pointTab p_29_16_16_0_0_pointRun]; decide +kernel
theorem p_29_16_16_0_0_valid : p_29_16_16_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_29_16_16_0_0 W28 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_29_16_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_29_16_16_0_0

section Prof_p_29_20_20_0_0
def p_29_20_20_0_0 : Profile := ⟨HS45, ML107, [], [], ![0, 0, 0, 0], 0, 0, 257, 4619⟩
private def p_29_20_20_0_0_seedTab (i : ℕ) : Mass := ML86.getD i (fun _ => 0)
private theorem p_29_20_20_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_29_20_20_0_0.cutWeight 0) i k = p_29_20_20_0_0_seedTab i k := running_eq_table_fast 25 (p_29_20_20_0_0.cutWeight 0) p_29_20_20_0_0_seedTab (by decide) (by decide +kernel)
theorem p_29_20_20_0_0_seedLimit_eq : p_29_20_20_0_0.seedLimit = (51117596723800 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_29_20_20_0_0.cutWeight 0) p_29_20_20_0_0.history p_29_20_20_0_0_seedTab p_29_20_20_0_0_seedRun]; decide +kernel
private def p_29_20_20_0_0_pointTab (i : ℕ) : Mass := ML87.getD i (fun _ => 0)
private theorem p_29_20_20_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_29_20_20_0_0.cutWeight 2) i k = p_29_20_20_0_0_pointTab i k := running_eq_table_fast 25 (p_29_20_20_0_0.cutWeight 2) p_29_20_20_0_0_pointTab (by decide) (by decide +kernel)
theorem p_29_20_20_0_0_pointLimit_eq : p_29_20_20_0_0.pointLimit = 296767078464 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_29_20_20_0_0.cutWeight 2) (fun _ => p_29_20_20_0_0.initialMass) p_29_20_20_0_0_pointTab p_29_20_20_0_0_pointRun]; decide +kernel
theorem p_29_20_20_0_0_valid : p_29_20_20_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_29_20_20_0_0 W29 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_29_20_20_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_29_20_20_0_0

section Prof_p_29_28_12_0_0
def p_29_28_12_0_0 : Profile := ⟨HS46, ML108, [], [], ![0, 0, 0, 0], 0, 0, 257, 4998⟩
private def p_29_28_12_0_0_seedTab (i : ℕ) : Mass := ML92.getD i (fun _ => 0)
private theorem p_29_28_12_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_29_28_12_0_0.cutWeight 0) i k = p_29_28_12_0_0_seedTab i k := running_eq_table_fast 25 (p_29_28_12_0_0.cutWeight 0) p_29_28_12_0_0_seedTab (by decide) (by decide +kernel)
theorem p_29_28_12_0_0_seedLimit_eq : p_29_28_12_0_0.seedLimit = (49327965156540 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_29_28_12_0_0.cutWeight 0) p_29_28_12_0_0.history p_29_28_12_0_0_seedTab p_29_28_12_0_0_seedRun]; decide +kernel
private def p_29_28_12_0_0_pointTab (i : ℕ) : Mass := ML93.getD i (fun _ => 0)
private theorem p_29_28_12_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_29_28_12_0_0.cutWeight 2) i k = p_29_28_12_0_0_pointTab i k := running_eq_table_fast 25 (p_29_28_12_0_0.cutWeight 2) p_29_28_12_0_0_pointTab (by decide) (by decide +kernel)
theorem p_29_28_12_0_0_pointLimit_eq : p_29_28_12_0_0.pointLimit = 296767078464 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_29_28_12_0_0.cutWeight 2) (fun _ => p_29_28_12_0_0.initialMass) p_29_28_12_0_0_pointTab p_29_28_12_0_0_pointRun]; decide +kernel
theorem p_29_28_12_0_0_valid : p_29_28_12_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_29_28_12_0_0 W30 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_29_28_12_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_29_28_12_0_0

section Prof_p_29_28_28_0_0
def p_29_28_28_0_0 : Profile := ⟨HS47, ML109, [], [], ![0, 0, 0, 0], 0, 0, 257, 4619⟩
private def p_29_28_28_0_0_seedTab (i : ℕ) : Mass := ML98.getD i (fun _ => 0)
private theorem p_29_28_28_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_29_28_28_0_0.cutWeight 0) i k = p_29_28_28_0_0_seedTab i k := running_eq_table_fast 25 (p_29_28_28_0_0.cutWeight 0) p_29_28_28_0_0_seedTab (by decide) (by decide +kernel)
theorem p_29_28_28_0_0_seedLimit_eq : p_29_28_28_0_0.seedLimit = (49286529888906 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_29_28_28_0_0.cutWeight 0) p_29_28_28_0_0.history p_29_28_28_0_0_seedTab p_29_28_28_0_0_seedRun]; decide +kernel
private def p_29_28_28_0_0_pointTab (i : ℕ) : Mass := ML99.getD i (fun _ => 0)
private theorem p_29_28_28_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_29_28_28_0_0.cutWeight 2) i k = p_29_28_28_0_0_pointTab i k := running_eq_table_fast 25 (p_29_28_28_0_0.cutWeight 2) p_29_28_28_0_0_pointTab (by decide) (by decide +kernel)
theorem p_29_28_28_0_0_pointLimit_eq : p_29_28_28_0_0.pointLimit = 296767078464 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_29_28_28_0_0.cutWeight 2) (fun _ => p_29_28_28_0_0.initialMass) p_29_28_28_0_0_pointTab p_29_28_28_0_0_pointRun]; decide +kernel
theorem p_29_28_28_0_0_valid : p_29_28_28_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_29_28_28_0_0 W31 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_29_28_28_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_29_28_28_0_0

section Prof_p_29_29_0_0_0
def p_29_29_0_0_0 : Profile := ⟨HS48, ML110, [], [], ![0, 0, 0, 0], 0, 0, 257, 4998⟩
private def p_29_29_0_0_0_seedTab (i : ℕ) : Mass := ML111.getD i (fun _ => 0)
private theorem p_29_29_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_29_29_0_0_0.cutWeight 0) i k = p_29_29_0_0_0_seedTab i k := running_eq_table_fast 25 (p_29_29_0_0_0.cutWeight 0) p_29_29_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_29_29_0_0_0_seedLimit_eq : p_29_29_0_0_0.seedLimit = (50298949806880 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_29_29_0_0_0.cutWeight 0) p_29_29_0_0_0.history p_29_29_0_0_0_seedTab p_29_29_0_0_0_seedRun]; decide +kernel
private def p_29_29_0_0_0_pointTab (i : ℕ) : Mass := ML112.getD i (fun _ => 0)
private theorem p_29_29_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_29_29_0_0_0.cutWeight 2) i k = p_29_29_0_0_0_pointTab i k := running_eq_table_fast 25 (p_29_29_0_0_0.cutWeight 2) p_29_29_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_29_29_0_0_0_pointLimit_eq : p_29_29_0_0_0.pointLimit = 286923746784 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_29_29_0_0_0.cutWeight 2) (fun _ => p_29_29_0_0_0.initialMass) p_29_29_0_0_0_pointTab p_29_29_0_0_0_pointRun]; decide +kernel
theorem p_29_29_0_0_0_valid : p_29_29_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_29_29_0_0_0 W32 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_29_29_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_29_29_0_0_0

section Prof_p_29_29_13_0_0
def p_29_29_13_0_0 : Profile := ⟨HS49, ML113, [], [], ![0, 0, 0, 0], 0, 0, 257, 4998⟩
private def p_29_29_13_0_0_seedTab (i : ℕ) : Mass := ML92.getD i (fun _ => 0)
private theorem p_29_29_13_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_29_29_13_0_0.cutWeight 0) i k = p_29_29_13_0_0_seedTab i k := running_eq_table_fast 25 (p_29_29_13_0_0.cutWeight 0) p_29_29_13_0_0_seedTab (by decide) (by decide +kernel)
theorem p_29_29_13_0_0_seedLimit_eq : p_29_29_13_0_0.seedLimit = (48923256390540 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_29_29_13_0_0.cutWeight 0) p_29_29_13_0_0.history p_29_29_13_0_0_seedTab p_29_29_13_0_0_seedRun]; decide +kernel
private def p_29_29_13_0_0_pointTab (i : ℕ) : Mass := ML93.getD i (fun _ => 0)
private theorem p_29_29_13_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_29_29_13_0_0.cutWeight 2) i k = p_29_29_13_0_0_pointTab i k := running_eq_table_fast 25 (p_29_29_13_0_0.cutWeight 2) p_29_29_13_0_0_pointTab (by decide) (by decide +kernel)
theorem p_29_29_13_0_0_pointLimit_eq : p_29_29_13_0_0.pointLimit = 282923488704 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_29_29_13_0_0.cutWeight 2) (fun _ => p_29_29_13_0_0.initialMass) p_29_29_13_0_0_pointTab p_29_29_13_0_0_pointRun]; decide +kernel
theorem p_29_29_13_0_0_valid : p_29_29_13_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_29_29_13_0_0 W30 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_29_29_13_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_29_29_13_0_0

section Prof_p_29_29_16_0_0
def p_29_29_16_0_0 : Profile := ⟨HS50, ML114, [], [], ![0, 0, 0, 0], 0, 0, 257, 4619⟩
private def p_29_29_16_0_0_seedTab (i : ℕ) : Mass := ML115.getD i (fun _ => 0)
private theorem p_29_29_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_29_29_16_0_0.cutWeight 0) i k = p_29_29_16_0_0_seedTab i k := running_eq_table_fast 25 (p_29_29_16_0_0.cutWeight 0) p_29_29_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_29_29_16_0_0_seedLimit_eq : p_29_29_16_0_0.seedLimit = (50257514539246 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_29_29_16_0_0.cutWeight 0) p_29_29_16_0_0.history p_29_29_16_0_0_seedTab p_29_29_16_0_0_seedRun]; decide +kernel
private def p_29_29_16_0_0_pointTab (i : ℕ) : Mass := ML116.getD i (fun _ => 0)
private theorem p_29_29_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_29_29_16_0_0.cutWeight 2) i k = p_29_29_16_0_0_pointTab i k := running_eq_table_fast 25 (p_29_29_16_0_0.cutWeight 2) p_29_29_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_29_29_16_0_0_pointLimit_eq : p_29_29_16_0_0.pointLimit = 286923746784 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_29_29_16_0_0.cutWeight 2) (fun _ => p_29_29_16_0_0.initialMass) p_29_29_16_0_0_pointTab p_29_29_16_0_0_pointRun]; decide +kernel
theorem p_29_29_16_0_0_valid : p_29_29_16_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_29_29_16_0_0 W33 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_29_29_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_29_29_16_0_0

section Prof_p_29_29_24_0_0
def p_29_29_24_0_0 : Profile := ⟨HS51, ML117, [], [], ![0, 0, 0, 0], 0, 0, 257, 4619⟩
private def p_29_29_24_0_0_seedTab (i : ℕ) : Mass := ML118.getD i (fun _ => 0)
private theorem p_29_29_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_29_29_24_0_0.cutWeight 0) i k = p_29_29_24_0_0_seedTab i k := running_eq_table_fast 25 (p_29_29_24_0_0.cutWeight 0) p_29_29_24_0_0_seedTab (by decide) (by decide +kernel)
theorem p_29_29_24_0_0_seedLimit_eq : p_29_29_24_0_0.seedLimit = (49303289490040 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_29_29_24_0_0.cutWeight 0) p_29_29_24_0_0.history p_29_29_24_0_0_seedTab p_29_29_24_0_0_seedRun]; decide +kernel
private def p_29_29_24_0_0_pointTab (i : ℕ) : Mass := ML119.getD i (fun _ => 0)
private theorem p_29_29_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_29_29_24_0_0.cutWeight 2) i k = p_29_29_24_0_0_pointTab i k := running_eq_table_fast 25 (p_29_29_24_0_0.cutWeight 2) p_29_29_24_0_0_pointTab (by decide) (by decide +kernel)
theorem p_29_29_24_0_0_pointLimit_eq : p_29_29_24_0_0.pointLimit = 286923746784 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_29_29_24_0_0.cutWeight 2) (fun _ => p_29_29_24_0_0.initialMass) p_29_29_24_0_0_pointTab p_29_29_24_0_0_pointRun]; decide +kernel
theorem p_29_29_24_0_0_valid : p_29_29_24_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_29_29_24_0_0 W33 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_29_29_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_29_29_24_0_0

section Prof_p_29_29_28_0_0
def p_29_29_28_0_0 : Profile := ⟨HS52, ML120, [], [], ![0, 0, 0, 0], 0, 0, 257, 4619⟩
private def p_29_29_28_0_0_seedTab (i : ℕ) : Mass := ML98.getD i (fun _ => 0)
private theorem p_29_29_28_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_29_29_28_0_0.cutWeight 0) i k = p_29_29_28_0_0_seedTab i k := running_eq_table_fast 25 (p_29_29_28_0_0.cutWeight 0) p_29_29_28_0_0_seedTab (by decide) (by decide +kernel)
theorem p_29_29_28_0_0_seedLimit_eq : p_29_29_28_0_0.seedLimit = (48998766188406 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_29_29_28_0_0.cutWeight 0) p_29_29_28_0_0.history p_29_29_28_0_0_seedTab p_29_29_28_0_0_seedRun]; decide +kernel
private def p_29_29_28_0_0_pointTab (i : ℕ) : Mass := ML99.getD i (fun _ => 0)
private theorem p_29_29_28_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_29_29_28_0_0.cutWeight 2) i k = p_29_29_28_0_0_pointTab i k := running_eq_table_fast 25 (p_29_29_28_0_0.cutWeight 2) p_29_29_28_0_0_pointTab (by decide) (by decide +kernel)
theorem p_29_29_28_0_0_pointLimit_eq : p_29_29_28_0_0.pointLimit = 286923746784 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_29_29_28_0_0.cutWeight 2) (fun _ => p_29_29_28_0_0.initialMass) p_29_29_28_0_0_pointTab p_29_29_28_0_0_pointRun]; decide +kernel
theorem p_29_29_28_0_0_valid : p_29_29_28_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_29_29_28_0_0 W31 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_29_29_28_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_29_29_28_0_0

section Prof_p_29_29_29_0_0
def p_29_29_29_0_0 : Profile := ⟨HS53, ML121, [], [], ![0, 0, 0, 0], 0, 0, 257, 4619⟩
private def p_29_29_29_0_0_seedTab (i : ℕ) : Mass := ML98.getD i (fun _ => 0)
private theorem p_29_29_29_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_29_29_29_0_0.cutWeight 0) i k = p_29_29_29_0_0_seedTab i k := running_eq_table_fast 25 (p_29_29_29_0_0.cutWeight 0) p_29_29_29_0_0_seedTab (by decide) (by decide +kernel)
theorem p_29_29_29_0_0_seedLimit_eq : p_29_29_29_0_0.seedLimit = (48881821122906 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_29_29_29_0_0.cutWeight 0) p_29_29_29_0_0.history p_29_29_29_0_0_seedTab p_29_29_29_0_0_seedRun]; decide +kernel
private def p_29_29_29_0_0_pointTab (i : ℕ) : Mass := ML99.getD i (fun _ => 0)
private theorem p_29_29_29_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_29_29_29_0_0.cutWeight 2) i k = p_29_29_29_0_0_pointTab i k := running_eq_table_fast 25 (p_29_29_29_0_0.cutWeight 2) p_29_29_29_0_0_pointTab (by decide) (by decide +kernel)
theorem p_29_29_29_0_0_pointLimit_eq : p_29_29_29_0_0.pointLimit = 282923488704 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_29_29_29_0_0.cutWeight 2) (fun _ => p_29_29_29_0_0.initialMass) p_29_29_29_0_0_pointTab p_29_29_29_0_0_pointRun]; decide +kernel
theorem p_29_29_29_0_0_valid : p_29_29_29_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_29_29_29_0_0 W31 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_29_29_29_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_29_29_29_0_0

section Prof_p_29_5_1_0_0
def p_29_5_1_0_0 : Profile := ⟨HS54, ML122, [], [], ![0, 0, 0, 0], 0, 0, 257, 5562⟩
private def p_29_5_1_0_0_seedTab (i : ℕ) : Mass := ML123.getD i (fun _ => 0)
private theorem p_29_5_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_29_5_1_0_0.cutWeight 0) i k = p_29_5_1_0_0_seedTab i k := running_eq_table_fast 25 (p_29_5_1_0_0.cutWeight 0) p_29_5_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_29_5_1_0_0_seedLimit_eq : p_29_5_1_0_0.seedLimit = (51159394917140 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_29_5_1_0_0.cutWeight 0) p_29_5_1_0_0.history p_29_5_1_0_0_seedTab p_29_5_1_0_0_seedRun]; decide +kernel
private def p_29_5_1_0_0_pointTab (i : ℕ) : Mass := ML124.getD i (fun _ => 0)
private theorem p_29_5_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_29_5_1_0_0.cutWeight 2) i k = p_29_5_1_0_0_pointTab i k := running_eq_table_fast 25 (p_29_5_1_0_0.cutWeight 2) p_29_5_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_29_5_1_0_0_pointLimit_eq : p_29_5_1_0_0.pointLimit = 282923488704 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_29_5_1_0_0.cutWeight 2) (fun _ => p_29_5_1_0_0.initialMass) p_29_5_1_0_0_pointTab p_29_5_1_0_0_pointRun]; decide +kernel
theorem p_29_5_1_0_0_valid : p_29_5_1_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_29_5_1_0_0 W34 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_29_5_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_29_5_1_0_0

section Prof_p_30_2_2_0_0
def p_30_2_2_0_0 : Profile := ⟨HS55, ML125, [], [], ![0, 0, 0, 0], 0, 0, 257, 5562⟩
private def p_30_2_2_0_0_seedTab (i : ℕ) : Mass := ML126.getD i (fun _ => 0)
private theorem p_30_2_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_30_2_2_0_0.cutWeight 0) i k = p_30_2_2_0_0_seedTab i k := running_eq_table_fast 25 (p_30_2_2_0_0.cutWeight 0) p_30_2_2_0_0_seedTab (by decide) (by decide +kernel)
theorem p_30_2_2_0_0_seedLimit_eq : p_30_2_2_0_0.seedLimit = (45738278072913 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_30_2_2_0_0.cutWeight 0) p_30_2_2_0_0.history p_30_2_2_0_0_seedTab p_30_2_2_0_0_seedRun]; decide +kernel
private def p_30_2_2_0_0_pointTab (i : ℕ) : Mass := ML127.getD i (fun _ => 0)
private theorem p_30_2_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_30_2_2_0_0.cutWeight 2) i k = p_30_2_2_0_0_pointTab i k := running_eq_table_fast 25 (p_30_2_2_0_0.cutWeight 2) p_30_2_2_0_0_pointTab (by decide) (by decide +kernel)
theorem p_30_2_2_0_0_pointLimit_eq : p_30_2_2_0_0.pointLimit = 306490552224 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_30_2_2_0_0.cutWeight 2) (fun _ => p_30_2_2_0_0.initialMass) p_30_2_2_0_0_pointTab p_30_2_2_0_0_pointRun]; decide +kernel
theorem p_30_2_2_0_0_valid : p_30_2_2_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_30_2_2_0_0 W35 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_30_2_2_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_30_2_2_0_0

section Prof_p_30_6_2_0_0
def p_30_6_2_0_0 : Profile := ⟨HS56, ML128, [], [], ![0, 0, 0, 0], 0, 0, 257, 5562⟩
private def p_30_6_2_0_0_seedTab (i : ℕ) : Mass := ML129.getD i (fun _ => 0)
private theorem p_30_6_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_30_6_2_0_0.cutWeight 0) i k = p_30_6_2_0_0_seedTab i k := running_eq_table_fast 25 (p_30_6_2_0_0.cutWeight 0) p_30_6_2_0_0_seedTab (by decide) (by decide +kernel)
theorem p_30_6_2_0_0_seedLimit_eq : p_30_6_2_0_0.seedLimit = (45320040007260 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_30_6_2_0_0.cutWeight 0) p_30_6_2_0_0.history p_30_6_2_0_0_seedTab p_30_6_2_0_0_seedRun]; decide +kernel
private def p_30_6_2_0_0_pointTab (i : ℕ) : Mass := ML130.getD i (fun _ => 0)
private theorem p_30_6_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_30_6_2_0_0.cutWeight 2) i k = p_30_6_2_0_0_pointTab i k := running_eq_table_fast 25 (p_30_6_2_0_0.cutWeight 2) p_30_6_2_0_0_pointTab (by decide) (by decide +kernel)
theorem p_30_6_2_0_0_pointLimit_eq : p_30_6_2_0_0.pointLimit = 306490552224 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_30_6_2_0_0.cutWeight 2) (fun _ => p_30_6_2_0_0.initialMass) p_30_6_2_0_0_pointTab p_30_6_2_0_0_pointRun]; decide +kernel
theorem p_30_6_2_0_0_valid : p_30_6_2_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_30_6_2_0_0 W36 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_30_6_2_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_30_6_2_0_0

section Prof_p_31_12_0_0_0
def p_31_12_0_0_0 : Profile := ⟨HS57, ML131, [], [], ![0, 0, 0, 0], 0, 0, 257, 5562⟩
private def p_31_12_0_0_0_seedTab (i : ℕ) : Mass := ML132.getD i (fun _ => 0)
private theorem p_31_12_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_12_0_0_0.cutWeight 0) i k = p_31_12_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_12_0_0_0.cutWeight 0) p_31_12_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_12_0_0_0_seedLimit_eq : p_31_12_0_0_0.seedLimit = (48101762786704 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_12_0_0_0.cutWeight 0) p_31_12_0_0_0.history p_31_12_0_0_0_seedTab p_31_12_0_0_0_seedRun]; decide +kernel
private def p_31_12_0_0_0_pointTab (i : ℕ) : Mass := ML133.getD i (fun _ => 0)
private theorem p_31_12_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_12_0_0_0.cutWeight 2) i k = p_31_12_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_12_0_0_0.cutWeight 2) p_31_12_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_12_0_0_0_pointLimit_eq : p_31_12_0_0_0.pointLimit = 296767078464 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_12_0_0_0.cutWeight 2) (fun _ => p_31_12_0_0_0.initialMass) p_31_12_0_0_0_pointTab p_31_12_0_0_0_pointRun]; decide +kernel
theorem p_31_12_0_0_0_valid : p_31_12_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_31_12_0_0_0 W37 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_12_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_12_0_0_0

section Prof_p_31_12_12_0_0
def p_31_12_12_0_0 : Profile := ⟨HS58, ML134, [], [], ![0, 0, 0, 0], 0, 0, 257, 5562⟩
private def p_31_12_12_0_0_seedTab (i : ℕ) : Mass := ML135.getD i (fun _ => 0)
private theorem p_31_12_12_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_12_12_0_0.cutWeight 0) i k = p_31_12_12_0_0_seedTab i k := running_eq_table_fast 25 (p_31_12_12_0_0.cutWeight 0) p_31_12_12_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_12_12_0_0_seedLimit_eq : p_31_12_12_0_0.seedLimit = (46829964201324 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_12_12_0_0.cutWeight 0) p_31_12_12_0_0.history p_31_12_12_0_0_seedTab p_31_12_12_0_0_seedRun]; decide +kernel
private def p_31_12_12_0_0_pointTab (i : ℕ) : Mass := ML136.getD i (fun _ => 0)
private theorem p_31_12_12_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_12_12_0_0.cutWeight 2) i k = p_31_12_12_0_0_pointTab i k := running_eq_table_fast 25 (p_31_12_12_0_0.cutWeight 2) p_31_12_12_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_12_12_0_0_pointLimit_eq : p_31_12_12_0_0.pointLimit = 296767078464 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_12_12_0_0.cutWeight 2) (fun _ => p_31_12_12_0_0.initialMass) p_31_12_12_0_0_pointTab p_31_12_12_0_0_pointRun]; decide +kernel
theorem p_31_12_12_0_0_valid : p_31_12_12_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_31_12_12_0_0 W38 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_12_12_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_12_12_0_0

section Prof_p_31_16_16_0_0
def p_31_16_16_0_0 : Profile := ⟨HS59, ML137, [], [], ![0, 0, 0, 0], 0, 0, 257, 4619⟩
private def p_31_16_16_0_0_seedTab (i : ℕ) : Mass := ML138.getD i (fun _ => 0)
private theorem p_31_16_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_16_16_0_0.cutWeight 0) i k = p_31_16_16_0_0_seedTab i k := running_eq_table_fast 25 (p_31_16_16_0_0.cutWeight 0) p_31_16_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_16_16_0_0_seedLimit_eq : p_31_16_16_0_0.seedLimit = (49254858980339 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_16_16_0_0.cutWeight 0) p_31_16_16_0_0.history p_31_16_16_0_0_seedTab p_31_16_16_0_0_seedRun]; decide +kernel
private def p_31_16_16_0_0_pointTab (i : ℕ) : Mass := ML139.getD i (fun _ => 0)
private theorem p_31_16_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_16_16_0_0.cutWeight 2) i k = p_31_16_16_0_0_pointTab i k := running_eq_table_fast 25 (p_31_16_16_0_0.cutWeight 2) p_31_16_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_16_16_0_0_pointLimit_eq : p_31_16_16_0_0.pointLimit = 296767078464 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_16_16_0_0.cutWeight 2) (fun _ => p_31_16_16_0_0.initialMass) p_31_16_16_0_0_pointTab p_31_16_16_0_0_pointRun]; decide +kernel
theorem p_31_16_16_0_0_valid : p_31_16_16_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_31_16_16_0_0 W39 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_16_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_16_16_0_0

section Prof_p_31_20_0_0_0
def p_31_20_0_0_0 : Profile := ⟨HS60, ML140, [], [], ![0, 0, 0, 0], 0, 0, 257, 4998⟩
private def p_31_20_0_0_0_seedTab (i : ℕ) : Mass := ML141.getD i (fun _ => 0)
private theorem p_31_20_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_20_0_0_0.cutWeight 0) i k = p_31_20_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_20_0_0_0.cutWeight 0) p_31_20_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_20_0_0_0_seedLimit_eq : p_31_20_0_0_0.seedLimit = (48878056182320 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_20_0_0_0.cutWeight 0) p_31_20_0_0_0.history p_31_20_0_0_0_seedTab p_31_20_0_0_0_seedRun]; decide +kernel
private def p_31_20_0_0_0_pointTab (i : ℕ) : Mass := ML142.getD i (fun _ => 0)
private theorem p_31_20_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_20_0_0_0.cutWeight 2) i k = p_31_20_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_20_0_0_0.cutWeight 2) p_31_20_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_20_0_0_0_pointLimit_eq : p_31_20_0_0_0.pointLimit = 296767078464 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_20_0_0_0.cutWeight 2) (fun _ => p_31_20_0_0_0.initialMass) p_31_20_0_0_0_pointTab p_31_20_0_0_0_pointRun]; decide +kernel
theorem p_31_20_0_0_0_valid : p_31_20_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_31_20_0_0_0 W40 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_20_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_20_0_0_0

section Prof_p_31_20_20_0_0
def p_31_20_20_0_0 : Profile := ⟨HS61, ML143, [], [], ![0, 0, 0, 0], 0, 0, 257, 4619⟩
private def p_31_20_20_0_0_seedTab (i : ℕ) : Mass := ML144.getD i (fun _ => 0)
private theorem p_31_20_20_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_20_20_0_0.cutWeight 0) i k = p_31_20_20_0_0_seedTab i k := running_eq_table_fast 25 (p_31_20_20_0_0.cutWeight 0) p_31_20_20_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_20_20_0_0_seedLimit_eq : p_31_20_20_0_0.seedLimit = (48519047378512 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_20_20_0_0.cutWeight 0) p_31_20_20_0_0.history p_31_20_20_0_0_seedTab p_31_20_20_0_0_seedRun]; decide +kernel
private def p_31_20_20_0_0_pointTab (i : ℕ) : Mass := ML145.getD i (fun _ => 0)
private theorem p_31_20_20_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_20_20_0_0.cutWeight 2) i k = p_31_20_20_0_0_pointTab i k := running_eq_table_fast 25 (p_31_20_20_0_0.cutWeight 2) p_31_20_20_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_20_20_0_0_pointLimit_eq : p_31_20_20_0_0.pointLimit = 296767078464 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_20_20_0_0.cutWeight 2) (fun _ => p_31_20_20_0_0.initialMass) p_31_20_20_0_0_pointTab p_31_20_20_0_0_pointRun]; decide +kernel
theorem p_31_20_20_0_0_valid : p_31_20_20_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_31_20_20_0_0 W41 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_20_20_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_20_20_0_0

section Prof_p_31_24_24_0_0
def p_31_24_24_0_0 : Profile := ⟨HS62, ML146, [], [], ![0, 0, 0, 0], 0, 0, 257, 4619⟩
private def p_31_24_24_0_0_seedTab (i : ℕ) : Mass := ML147.getD i (fun _ => 0)
private theorem p_31_24_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_24_24_0_0.cutWeight 0) i k = p_31_24_24_0_0_seedTab i k := running_eq_table_fast 25 (p_31_24_24_0_0.cutWeight 0) p_31_24_24_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_24_24_0_0_seedLimit_eq : p_31_24_24_0_0.seedLimit = (47462168883485 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_24_24_0_0.cutWeight 0) p_31_24_24_0_0.history p_31_24_24_0_0_seedTab p_31_24_24_0_0_seedRun]; decide +kernel
private def p_31_24_24_0_0_pointTab (i : ℕ) : Mass := ML148.getD i (fun _ => 0)
private theorem p_31_24_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_24_24_0_0.cutWeight 2) i k = p_31_24_24_0_0_pointTab i k := running_eq_table_fast 25 (p_31_24_24_0_0.cutWeight 2) p_31_24_24_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_24_24_0_0_pointLimit_eq : p_31_24_24_0_0.pointLimit = 296767078464 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_24_24_0_0.cutWeight 2) (fun _ => p_31_24_24_0_0.initialMass) p_31_24_24_0_0_pointTab p_31_24_24_0_0_pointRun]; decide +kernel
theorem p_31_24_24_0_0_valid : p_31_24_24_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_31_24_24_0_0 W42 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_24_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_24_24_0_0

section Prof_p_31_28_0_0_0
def p_31_28_0_0_0 : Profile := ⟨HS63, ML149, [], [], ![0, 0, 0, 0], 0, 0, 257, 4998⟩
private def p_31_28_0_0_0_seedTab (i : ℕ) : Mass := ML150.getD i (fun _ => 0)
private theorem p_31_28_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_28_0_0_0.cutWeight 0) i k = p_31_28_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_28_0_0_0.cutWeight 0) p_31_28_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_28_0_0_0_seedLimit_eq : p_31_28_0_0_0.seedLimit = (48001214396632 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_28_0_0_0.cutWeight 0) p_31_28_0_0_0.history p_31_28_0_0_0_seedTab p_31_28_0_0_0_seedRun]; decide +kernel
private def p_31_28_0_0_0_pointTab (i : ℕ) : Mass := ML151.getD i (fun _ => 0)
private theorem p_31_28_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_28_0_0_0.cutWeight 2) i k = p_31_28_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_28_0_0_0.cutWeight 2) p_31_28_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_28_0_0_0_pointLimit_eq : p_31_28_0_0_0.pointLimit = 296767078464 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_28_0_0_0.cutWeight 2) (fun _ => p_31_28_0_0_0.initialMass) p_31_28_0_0_0_pointTab p_31_28_0_0_0_pointRun]; decide +kernel
theorem p_31_28_0_0_0_valid : p_31_28_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_31_28_0_0_0 W43 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_28_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_28_0_0_0

section Prof_p_31_28_28_0_0
def p_31_28_28_0_0 : Profile := ⟨HS64, ML152, [], [], ![0, 0, 0, 0], 0, 0, 257, 4619⟩
private def p_31_28_28_0_0_seedTab (i : ℕ) : Mass := ML153.getD i (fun _ => 0)
private theorem p_31_28_28_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_28_28_0_0.cutWeight 0) i k = p_31_28_28_0_0_seedTab i k := running_eq_table_fast 25 (p_31_28_28_0_0.cutWeight 0) p_31_28_28_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_28_28_0_0_seedLimit_eq : p_31_28_28_0_0.seedLimit = (46687980543618 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_28_28_0_0.cutWeight 0) p_31_28_28_0_0.history p_31_28_28_0_0_seedTab p_31_28_28_0_0_seedRun]; decide +kernel
private def p_31_28_28_0_0_pointTab (i : ℕ) : Mass := ML154.getD i (fun _ => 0)
private theorem p_31_28_28_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_28_28_0_0.cutWeight 2) i k = p_31_28_28_0_0_pointTab i k := running_eq_table_fast 25 (p_31_28_28_0_0.cutWeight 2) p_31_28_28_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_28_28_0_0_pointLimit_eq : p_31_28_28_0_0.pointLimit = 296767078464 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_28_28_0_0.cutWeight 2) (fun _ => p_31_28_28_0_0.initialMass) p_31_28_28_0_0_pointTab p_31_28_28_0_0_pointRun]; decide +kernel
theorem p_31_28_28_0_0_valid : p_31_28_28_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_31_28_28_0_0 W44 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_28_28_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_28_28_0_0

section Prof_p_31_2_2_0_0
def p_31_2_2_0_0 : Profile := ⟨HS65, ML155, [], [], ![0, 0, 0, 0], 0, 0, 257, 5562⟩
private def p_31_2_2_0_0_seedTab (i : ℕ) : Mass := ML126.getD i (fun _ => 0)
private theorem p_31_2_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_2_2_0_0.cutWeight 0) i k = p_31_2_2_0_0_seedTab i k := running_eq_table_fast 25 (p_31_2_2_0_0.cutWeight 0) p_31_2_2_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_2_2_0_0_seedLimit_eq : p_31_2_2_0_0.seedLimit = (45454018344413 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_2_2_0_0.cutWeight 0) p_31_2_2_0_0.history p_31_2_2_0_0_seedTab p_31_2_2_0_0_seedRun]; decide +kernel
private def p_31_2_2_0_0_pointTab (i : ℕ) : Mass := ML127.getD i (fun _ => 0)
private theorem p_31_2_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_2_2_0_0.cutWeight 2) i k = p_31_2_2_0_0_pointTab i k := running_eq_table_fast 25 (p_31_2_2_0_0.cutWeight 2) p_31_2_2_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_2_2_0_0_pointLimit_eq : p_31_2_2_0_0.pointLimit = 296767078464 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_2_2_0_0.cutWeight 2) (fun _ => p_31_2_2_0_0.initialMass) p_31_2_2_0_0_pointTab p_31_2_2_0_0_pointRun]; decide +kernel
theorem p_31_2_2_0_0_valid : p_31_2_2_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_31_2_2_0_0 W35 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_2_2_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_2_2_0_0

section Prof_p_31_31_0_0_0
def p_31_31_0_0_0 : Profile := ⟨HS66, ML156, [], [], ![0, 0, 0, 0], 0, 0, 257, 4998⟩
private def p_31_31_0_0_0_seedTab (i : ℕ) : Mass := ML157.getD i (fun _ => 0)
private theorem p_31_31_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_0_0_0.cutWeight 0) i k = p_31_31_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_0_0_0.cutWeight 0) p_31_31_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_0_0_0_seedLimit_eq : p_31_31_0_0_0.seedLimit = (45345969341572 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_0_0_0.cutWeight 0) p_31_31_0_0_0.history p_31_31_0_0_0_seedTab p_31_31_0_0_0_seedRun]; decide +kernel
private def p_31_31_0_0_0_pointTab (i : ℕ) : Mass := ML158.getD i (fun _ => 0)
private theorem p_31_31_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_0_0_0.cutWeight 2) i k = p_31_31_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_0_0_0.cutWeight 2) p_31_31_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_0_0_0_pointLimit_eq : p_31_31_0_0_0.pointLimit = 286923746784 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_0_0_0.cutWeight 2) (fun _ => p_31_31_0_0_0.initialMass) p_31_31_0_0_0_pointTab p_31_31_0_0_0_pointRun]; decide +kernel
theorem p_31_31_0_0_0_valid : p_31_31_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_31_31_0_0_0 W43 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_31_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_31_0_0_0

section Prof_p_31_31_16_0_0
def p_31_31_16_0_0 : Profile := ⟨HS67, ML159, [], [], ![0, 0, 0, 0], 0, 0, 257, 4619⟩
private def p_31_31_16_0_0_seedTab (i : ℕ) : Mass := ML160.getD i (fun _ => 0)
private theorem p_31_31_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_16_0_0.cutWeight 0) i k = p_31_31_16_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_16_0_0.cutWeight 0) p_31_31_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_16_0_0_seedLimit_eq : p_31_31_16_0_0.seedLimit = (45304534073938 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_16_0_0.cutWeight 0) p_31_31_16_0_0.history p_31_31_16_0_0_seedTab p_31_31_16_0_0_seedRun]; decide +kernel
private def p_31_31_16_0_0_pointTab (i : ℕ) : Mass := ML161.getD i (fun _ => 0)
private theorem p_31_31_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_16_0_0.cutWeight 2) i k = p_31_31_16_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_16_0_0.cutWeight 2) p_31_31_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_16_0_0_pointLimit_eq : p_31_31_16_0_0.pointLimit = 286923746784 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_16_0_0.cutWeight 2) (fun _ => p_31_31_16_0_0.initialMass) p_31_31_16_0_0_pointTab p_31_31_16_0_0_pointRun]; decide +kernel
theorem p_31_31_16_0_0_valid : p_31_31_16_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_31_31_16_0_0 W45 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_31_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_31_16_0_0

section Prof_p_31_31_24_0_0
def p_31_31_24_0_0 : Profile := ⟨HS68, ML162, [], [], ![0, 0, 0, 0], 0, 0, 257, 4619⟩
private def p_31_31_24_0_0_seedTab (i : ℕ) : Mass := ML163.getD i (fun _ => 0)
private theorem p_31_31_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_24_0_0.cutWeight 0) i k = p_31_31_24_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_24_0_0.cutWeight 0) p_31_31_24_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_24_0_0_seedLimit_eq : p_31_31_24_0_0.seedLimit = (44350309024732 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_24_0_0.cutWeight 0) p_31_31_24_0_0.history p_31_31_24_0_0_seedTab p_31_31_24_0_0_seedRun]; decide +kernel
private def p_31_31_24_0_0_pointTab (i : ℕ) : Mass := ML164.getD i (fun _ => 0)
private theorem p_31_31_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_24_0_0.cutWeight 2) i k = p_31_31_24_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_24_0_0.cutWeight 2) p_31_31_24_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_24_0_0_pointLimit_eq : p_31_31_24_0_0.pointLimit = 286923746784 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_24_0_0.cutWeight 2) (fun _ => p_31_31_24_0_0.initialMass) p_31_31_24_0_0_pointTab p_31_31_24_0_0_pointRun]; decide +kernel
theorem p_31_31_24_0_0_valid : p_31_31_24_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_31_31_24_0_0 W45 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_31_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_31_24_0_0

section Prof_p_31_31_28_0_0
def p_31_31_28_0_0 : Profile := ⟨HS69, ML165, [], [], ![0, 0, 0, 0], 0, 0, 257, 4619⟩
private def p_31_31_28_0_0_seedTab (i : ℕ) : Mass := ML166.getD i (fun _ => 0)
private theorem p_31_31_28_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_28_0_0.cutWeight 0) i k = p_31_31_28_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_28_0_0.cutWeight 0) p_31_31_28_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_28_0_0_seedLimit_eq : p_31_31_28_0_0.seedLimit = (44030527986198 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_28_0_0.cutWeight 0) p_31_31_28_0_0.history p_31_31_28_0_0_seedTab p_31_31_28_0_0_seedRun]; decide +kernel
private def p_31_31_28_0_0_pointTab (i : ℕ) : Mass := ML167.getD i (fun _ => 0)
private theorem p_31_31_28_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_28_0_0.cutWeight 2) i k = p_31_31_28_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_28_0_0.cutWeight 2) p_31_31_28_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_28_0_0_pointLimit_eq : p_31_31_28_0_0.pointLimit = 286923746784 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_28_0_0.cutWeight 2) (fun _ => p_31_31_28_0_0.initialMass) p_31_31_28_0_0_pointTab p_31_31_28_0_0_pointRun]; decide +kernel
theorem p_31_31_28_0_0_valid : p_31_31_28_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_31_31_28_0_0 W44 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_31_28_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_31_28_0_0

section Prof_p_31_31_29_0_0
def p_31_31_29_0_0 : Profile := ⟨HS70, ML168, [], [], ![0, 0, 0, 0], 0, 0, 257, 4619⟩
private def p_31_31_29_0_0_seedTab (i : ℕ) : Mass := ML166.getD i (fun _ => 0)
private theorem p_31_31_29_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_29_0_0.cutWeight 0) i k = p_31_31_29_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_29_0_0.cutWeight 0) p_31_31_29_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_29_0_0_seedLimit_eq : p_31_31_29_0_0.seedLimit = (43913582920698 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_29_0_0.cutWeight 0) p_31_31_29_0_0.history p_31_31_29_0_0_seedTab p_31_31_29_0_0_seedRun]; decide +kernel
private def p_31_31_29_0_0_pointTab (i : ℕ) : Mass := ML167.getD i (fun _ => 0)
private theorem p_31_31_29_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_29_0_0.cutWeight 2) i k = p_31_31_29_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_29_0_0.cutWeight 2) p_31_31_29_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_29_0_0_pointLimit_eq : p_31_31_29_0_0.pointLimit = 282923488704 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_29_0_0.cutWeight 2) (fun _ => p_31_31_29_0_0.initialMass) p_31_31_29_0_0_pointTab p_31_31_29_0_0_pointRun]; decide +kernel
theorem p_31_31_29_0_0_valid : p_31_31_29_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_31_31_29_0_0 W44 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_31_29_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_31_29_0_0

section Prof_p_31_31_30_0_0
def p_31_31_30_0_0 : Profile := ⟨HS71, ML169, [], [], ![0, 0, 0, 0], 0, 0, 257, 4619⟩
private def p_31_31_30_0_0_seedTab (i : ℕ) : Mass := ML170.getD i (fun _ => 0)
private theorem p_31_31_30_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_30_0_0.cutWeight 0) i k = p_31_31_30_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_30_0_0.cutWeight 0) p_31_31_30_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_30_0_0_seedLimit_eq : p_31_31_30_0_0.seedLimit = (42455185047126 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_30_0_0.cutWeight 0) p_31_31_30_0_0.history p_31_31_30_0_0_seedTab p_31_31_30_0_0_seedRun]; decide +kernel
private def p_31_31_30_0_0_pointTab (i : ℕ) : Mass := ML171.getD i (fun _ => 0)
private theorem p_31_31_30_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_30_0_0.cutWeight 2) i k = p_31_31_30_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_30_0_0.cutWeight 2) p_31_31_30_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_30_0_0_pointLimit_eq : p_31_31_30_0_0.pointLimit = 286923746784 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_30_0_0.cutWeight 2) (fun _ => p_31_31_30_0_0.initialMass) p_31_31_30_0_0_pointTab p_31_31_30_0_0_pointRun]; decide +kernel
theorem p_31_31_30_0_0_valid : p_31_31_30_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_31_31_30_0_0 W46 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_31_30_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_31_30_0_0

section Prof_p_31_31_31_0_0
def p_31_31_31_0_0 : Profile := ⟨HS72, ML172, [], [], ![0, 0, 0, 0], 0, 0, 257, 4619⟩
private def p_31_31_31_0_0_seedTab (i : ℕ) : Mass := ML170.getD i (fun _ => 0)
private theorem p_31_31_31_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_31_0_0.cutWeight 0) i k = p_31_31_31_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_31_0_0.cutWeight 0) p_31_31_31_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_31_0_0_seedLimit_eq : p_31_31_31_0_0.seedLimit = (42338239981626 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_31_0_0.cutWeight 0) p_31_31_31_0_0.history p_31_31_31_0_0_seedTab p_31_31_31_0_0_seedRun]; decide +kernel
private def p_31_31_31_0_0_pointTab (i : ℕ) : Mass := ML171.getD i (fun _ => 0)
private theorem p_31_31_31_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_31_0_0.cutWeight 2) i k = p_31_31_31_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_31_0_0.cutWeight 2) p_31_31_31_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_31_0_0_pointLimit_eq : p_31_31_31_0_0.pointLimit = 282923488704 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_31_0_0.cutWeight 2) (fun _ => p_31_31_31_0_0.initialMass) p_31_31_31_0_0_pointTab p_31_31_31_0_0_pointRun]; decide +kernel
theorem p_31_31_31_0_0_valid : p_31_31_31_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_31_31_31_0_0 W46 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_31_31_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_31_31_0_0

section Prof_p_31_3_3_0_0
def p_31_3_3_0_0 : Profile := ⟨HS73, ML173, [], [], ![0, 0, 0, 0], 0, 0, 257, 5562⟩
private def p_31_3_3_0_0_seedTab (i : ℕ) : Mass := ML126.getD i (fun _ => 0)
private theorem p_31_3_3_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_3_3_0_0.cutWeight 0) i k = p_31_3_3_0_0_seedTab i k := running_eq_table_fast 25 (p_31_3_3_0_0.cutWeight 0) p_31_3_3_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_3_3_0_0_seedLimit_eq : p_31_3_3_0_0.seedLimit = (45049309578413 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_3_3_0_0.cutWeight 0) p_31_3_3_0_0.history p_31_3_3_0_0_seedTab p_31_3_3_0_0_seedRun]; decide +kernel
private def p_31_3_3_0_0_pointTab (i : ℕ) : Mass := ML127.getD i (fun _ => 0)
private theorem p_31_3_3_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_3_3_0_0.cutWeight 2) i k = p_31_3_3_0_0_pointTab i k := running_eq_table_fast 25 (p_31_3_3_0_0.cutWeight 2) p_31_3_3_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_3_3_0_0_pointLimit_eq : p_31_3_3_0_0.pointLimit = 282923488704 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_3_3_0_0.cutWeight 2) (fun _ => p_31_3_3_0_0.initialMass) p_31_3_3_0_0_pointTab p_31_3_3_0_0_pointRun]; decide +kernel
theorem p_31_3_3_0_0_valid : p_31_3_3_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_31_3_3_0_0 W35 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_3_3_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_3_3_0_0

section Prof_p_31_4_4_0_0
def p_31_4_4_0_0 : Profile := ⟨HS74, ML174, [], [], ![0, 0, 0, 0], 0, 0, 257, 5562⟩
private def p_31_4_4_0_0_seedTab (i : ℕ) : Mass := ML175.getD i (fun _ => 0)
private theorem p_31_4_4_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_4_4_0_0.cutWeight 0) i k = p_31_4_4_0_0_seedTab i k := running_eq_table_fast 25 (p_31_4_4_0_0.cutWeight 0) p_31_4_4_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_4_4_0_0_seedLimit_eq : p_31_4_4_0_0.seedLimit = (48661031036218 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_4_4_0_0.cutWeight 0) p_31_4_4_0_0.history p_31_4_4_0_0_seedTab p_31_4_4_0_0_seedRun]; decide +kernel
private def p_31_4_4_0_0_pointTab (i : ℕ) : Mass := ML176.getD i (fun _ => 0)
private theorem p_31_4_4_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_4_4_0_0.cutWeight 2) i k = p_31_4_4_0_0_pointTab i k := running_eq_table_fast 25 (p_31_4_4_0_0.cutWeight 2) p_31_4_4_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_4_4_0_0_pointLimit_eq : p_31_4_4_0_0.pointLimit = 296767078464 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_4_4_0_0.cutWeight 2) (fun _ => p_31_4_4_0_0.initialMass) p_31_4_4_0_0_pointTab p_31_4_4_0_0_pointRun]; decide +kernel
theorem p_31_4_4_0_0_valid : p_31_4_4_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_31_4_4_0_0 W47 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_4_4_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_4_4_0_0

section Prof_p_31_8_8_0_0
def p_31_8_8_0_0 : Profile := ⟨HS75, ML177, [], [], ![0, 0, 0, 0], 0, 0, 257, 5562⟩
private def p_31_8_8_0_0_seedTab (i : ℕ) : Mass := ML178.getD i (fun _ => 0)
private theorem p_31_8_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_8_8_0_0.cutWeight 0) i k = p_31_8_8_0_0_seedTab i k := running_eq_table_fast 25 (p_31_8_8_0_0.cutWeight 0) p_31_8_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_8_8_0_0_seedLimit_eq : p_31_8_8_0_0.seedLimit = (47604152541191 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_8_8_0_0.cutWeight 0) p_31_8_8_0_0.history p_31_8_8_0_0_seedTab p_31_8_8_0_0_seedRun]; decide +kernel
private def p_31_8_8_0_0_pointTab (i : ℕ) : Mass := ML179.getD i (fun _ => 0)
private theorem p_31_8_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_8_8_0_0.cutWeight 2) i k = p_31_8_8_0_0_pointTab i k := running_eq_table_fast 25 (p_31_8_8_0_0.cutWeight 2) p_31_8_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_8_8_0_0_pointLimit_eq : p_31_8_8_0_0.pointLimit = 296767078464 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_8_8_0_0.cutWeight 2) (fun _ => p_31_8_8_0_0.initialMass) p_31_8_8_0_0_pointTab p_31_8_8_0_0_pointRun]; decide +kernel
theorem p_31_8_8_0_0_valid : p_31_8_8_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_31_8_8_0_0 W48 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_8_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_8_8_0_0

section Prof_p_3_3_2_0_0
def p_3_3_2_0_0 : Profile := ⟨HS76, ML180, [], [], ![0, 0, 0, 0], 0, 0, 257, 6164⟩
private def p_3_3_2_0_0_seedTab (i : ℕ) : Mass := ML181.getD i (fun _ => 0)
private theorem p_3_3_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_3_3_2_0_0.cutWeight 0) i k = p_3_3_2_0_0_seedTab i k := running_eq_table_fast 25 (p_3_3_2_0_0.cutWeight 0) p_3_3_2_0_0_seedTab (by decide) (by decide +kernel)
theorem p_3_3_2_0_0_seedLimit_eq : p_3_3_2_0_0.seedLimit = 919226205 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_3_3_2_0_0.cutWeight 0) p_3_3_2_0_0.history p_3_3_2_0_0_seedTab p_3_3_2_0_0_seedRun]; decide +kernel
private def p_3_3_2_0_0_pointTab (i : ℕ) : Mass := ML182.getD i (fun _ => 0)
private theorem p_3_3_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_3_3_2_0_0.cutWeight 2) i k = p_3_3_2_0_0_pointTab i k := running_eq_table_fast 25 (p_3_3_2_0_0.cutWeight 2) p_3_3_2_0_0_pointTab (by decide) (by decide +kernel)
theorem p_3_3_2_0_0_pointLimit_eq : p_3_3_2_0_0.pointLimit = 300362525544 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_3_3_2_0_0.cutWeight 2) (fun _ => p_3_3_2_0_0.initialMass) p_3_3_2_0_0_pointTab p_3_3_2_0_0_pointRun]; decide +kernel
theorem p_3_3_2_0_0_valid : p_3_3_2_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_3_3_2_0_0 W49 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_3_3_2_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_3_3_2_0_0

section Prof_p_6_6_6_0_0
def p_6_6_6_0_0 : Profile := ⟨HS77, ML183, [], [], ![0, 0, 0, 0], 0, 0, 257, 6164⟩
private def p_6_6_6_0_0_seedTab (i : ℕ) : Mass := ML184.getD i (fun _ => 0)
private theorem p_6_6_6_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_6_6_6_0_0.cutWeight 0) i k = p_6_6_6_0_0_seedTab i k := running_eq_table_fast 25 (p_6_6_6_0_0.cutWeight 0) p_6_6_6_0_0_seedTab (by decide) (by decide +kernel)
theorem p_6_6_6_0_0_seedLimit_eq : p_6_6_6_0_0.seedLimit = 907219930 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_6_6_6_0_0.cutWeight 0) p_6_6_6_0_0.history p_6_6_6_0_0_seedTab p_6_6_6_0_0_seedRun]; decide +kernel
private def p_6_6_6_0_0_pointTab (i : ℕ) : Mass := ML185.getD i (fun _ => 0)
private theorem p_6_6_6_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_6_6_6_0_0.cutWeight 2) i k = p_6_6_6_0_0_pointTab i k := running_eq_table_fast 25 (p_6_6_6_0_0.cutWeight 2) p_6_6_6_0_0_pointTab (by decide) (by decide +kernel)
theorem p_6_6_6_0_0_pointLimit_eq : p_6_6_6_0_0.pointLimit = 320712335448 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_6_6_6_0_0.cutWeight 2) (fun _ => p_6_6_6_0_0.initialMass) p_6_6_6_0_0_pointTab p_6_6_6_0_0_pointRun]; decide +kernel
theorem p_6_6_6_0_0_valid : p_6_6_6_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_6_6_6_0_0 W50 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_6_6_6_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_6_6_6_0_0

section Prof_p_7_7_7_0_0
def p_7_7_7_0_0 : Profile := ⟨HS78, ML186, [], [], ![0, 0, 0, 0], 0, 0, 257, 6164⟩
private def p_7_7_7_0_0_seedTab (i : ℕ) : Mass := ML184.getD i (fun _ => 0)
private theorem p_7_7_7_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_7_7_7_0_0.cutWeight 0) i k = p_7_7_7_0_0_seedTab i k := running_eq_table_fast 25 (p_7_7_7_0_0.cutWeight 0) p_7_7_7_0_0_seedTab (by decide) (by decide +kernel)
theorem p_7_7_7_0_0_seedLimit_eq : p_7_7_7_0_0.seedLimit = 893849430 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_7_7_7_0_0.cutWeight 0) p_7_7_7_0_0.history p_7_7_7_0_0_seedTab p_7_7_7_0_0_seedRun]; decide +kernel
private def p_7_7_7_0_0_pointTab (i : ℕ) : Mass := ML185.getD i (fun _ => 0)
private theorem p_7_7_7_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_7_7_7_0_0.cutWeight 2) i k = p_7_7_7_0_0_pointTab i k := running_eq_table_fast 25 (p_7_7_7_0_0.cutWeight 2) p_7_7_7_0_0_pointTab (by decide) (by decide +kernel)
theorem p_7_7_7_0_0_pointLimit_eq : p_7_7_7_0_0.pointLimit = 296202189216 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_7_7_7_0_0.cutWeight 2) (fun _ => p_7_7_7_0_0.initialMass) p_7_7_7_0_0_pointTab p_7_7_7_0_0_pointRun]; decide +kernel
theorem p_7_7_7_0_0_valid : p_7_7_7_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_7_7_7_0_0 W50 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_7_7_7_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_7_7_7_0_0

section Prof_pk1_12_0_0_0
def pk1_12_0_0_0 : Profile := ⟨HS79, ML187, [], [], ![0, 0, 0, 0], 0, 0, 257, 6164⟩
private def pk1_12_0_0_0_seedTab (i : ℕ) : Mass := ML188.getD i (fun _ => 0)
private theorem pk1_12_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_12_0_0_0.cutWeight 0) i k = pk1_12_0_0_0_seedTab i k := running_eq_table_fast 25 (pk1_12_0_0_0.cutWeight 0) pk1_12_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_12_0_0_0_seedLimit_eq : pk1_12_0_0_0.seedLimit = 1027863905 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_12_0_0_0.cutWeight 0) pk1_12_0_0_0.history pk1_12_0_0_0_seedTab pk1_12_0_0_0_seedRun]; decide +kernel
private def pk1_12_0_0_0_pointTab (i : ℕ) : Mass := ML189.getD i (fun _ => 0)
private theorem pk1_12_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_12_0_0_0.cutWeight 2) i k = pk1_12_0_0_0_pointTab i k := running_eq_table_fast 25 (pk1_12_0_0_0.cutWeight 2) pk1_12_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_12_0_0_0_pointLimit_eq : pk1_12_0_0_0.pointLimit = 335468284896 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_12_0_0_0.cutWeight 2) (fun _ => pk1_12_0_0_0.initialMass) pk1_12_0_0_0_pointTab pk1_12_0_0_0_pointRun]; decide +kernel
theorem pk1_12_0_0_0_valid : pk1_12_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_12_0_0_0 W51 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_12_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_12_0_0_0

section Prof_pk1_18_0_0_0
def pk1_18_0_0_0 : Profile := ⟨HS80, ML190, [], [], ![0, 0, 0, 0], 0, 0, 257, 5562⟩
private def pk1_18_0_0_0_seedTab (i : ℕ) : Mass := ML26.getD i (fun _ => 0)
private theorem pk1_18_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_0_0_0.cutWeight 0) i k = pk1_18_0_0_0_seedTab i k := running_eq_table_fast 25 (pk1_18_0_0_0.cutWeight 0) pk1_18_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_18_0_0_0_seedLimit_eq : pk1_18_0_0_0.seedLimit = (51529600122385 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_18_0_0_0.cutWeight 0) pk1_18_0_0_0.history pk1_18_0_0_0_seedTab pk1_18_0_0_0_seedRun]; decide +kernel
private def pk1_18_0_0_0_pointTab (i : ℕ) : Mass := ML27.getD i (fun _ => 0)
private theorem pk1_18_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_0_0_0.cutWeight 2) i k = pk1_18_0_0_0_pointTab i k := running_eq_table_fast 25 (pk1_18_0_0_0.cutWeight 2) pk1_18_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_18_0_0_0_pointLimit_eq : pk1_18_0_0_0.pointLimit = 308603048064 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_18_0_0_0.cutWeight 2) (fun _ => pk1_18_0_0_0.initialMass) pk1_18_0_0_0_pointTab pk1_18_0_0_0_pointRun]; decide +kernel
theorem pk1_18_0_0_0_valid : pk1_18_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_18_0_0_0 W7 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_18_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_18_0_0_0

section Prof_pk1_18_16_16_0
def pk1_18_16_16_0 : Profile := ⟨HS81, ML191, [], [], ![0, 0, 0, 0], 0, 0, 257, 4619⟩
private def pk1_18_16_16_0_seedTab (i : ℕ) : Mass := ML29.getD i (fun _ => 0)
private theorem pk1_18_16_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_16_16_0.cutWeight 0) i k = pk1_18_16_16_0_seedTab i k := running_eq_table_fast 25 (pk1_18_16_16_0.cutWeight 0) pk1_18_16_16_0_seedTab (by decide) (by decide +kernel)
theorem pk1_18_16_16_0_seedLimit_eq : pk1_18_16_16_0.seedLimit = (51198374769367 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_18_16_16_0.cutWeight 0) pk1_18_16_16_0.history pk1_18_16_16_0_seedTab pk1_18_16_16_0_seedRun]; decide +kernel
private def pk1_18_16_16_0_pointTab (i : ℕ) : Mass := ML30.getD i (fun _ => 0)
private theorem pk1_18_16_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_16_16_0.cutWeight 2) i k = pk1_18_16_16_0_pointTab i k := running_eq_table_fast 25 (pk1_18_16_16_0.cutWeight 2) pk1_18_16_16_0_pointTab (by decide) (by decide +kernel)
theorem pk1_18_16_16_0_pointLimit_eq : pk1_18_16_16_0.pointLimit = 308603048064 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_18_16_16_0.cutWeight 2) (fun _ => pk1_18_16_16_0.initialMass) pk1_18_16_16_0_pointTab pk1_18_16_16_0_pointRun]; decide +kernel
theorem pk1_18_16_16_0_valid : pk1_18_16_16_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_18_16_16_0 W8 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_18_16_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_18_16_16_0

section Prof_pk1_18_18_16_0
def pk1_18_18_16_0 : Profile := ⟨HS82, ML192, [], [], ![0, 0, 0, 0], 0, 0, 257, 4619⟩
private def pk1_18_18_16_0_seedTab (i : ℕ) : Mass := ML41.getD i (fun _ => 0)
private theorem pk1_18_18_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_18_16_0.cutWeight 0) i k = pk1_18_18_16_0_seedTab i k := running_eq_table_fast 25 (pk1_18_18_16_0.cutWeight 0) pk1_18_18_16_0_seedTab (by decide) (by decide +kernel)
theorem pk1_18_18_16_0_seedLimit_eq : pk1_18_18_16_0.seedLimit = (48769135908307 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_18_18_16_0.cutWeight 0) pk1_18_18_16_0.history pk1_18_18_16_0_seedTab pk1_18_18_16_0_seedRun]; decide +kernel
private def pk1_18_18_16_0_pointTab (i : ℕ) : Mass := ML42.getD i (fun _ => 0)
private theorem pk1_18_18_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_18_16_0.cutWeight 2) i k = pk1_18_18_16_0_pointTab i k := running_eq_table_fast 25 (pk1_18_18_16_0.cutWeight 2) pk1_18_18_16_0_pointTab (by decide) (by decide +kernel)
theorem pk1_18_18_16_0_pointLimit_eq : pk1_18_18_16_0.pointLimit = 306490552224 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_18_18_16_0.cutWeight 2) (fun _ => pk1_18_18_16_0.initialMass) pk1_18_18_16_0_pointTab pk1_18_18_16_0_pointRun]; decide +kernel
theorem pk1_18_18_16_0_valid : pk1_18_18_16_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_18_18_16_0 W8 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_18_18_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_18_18_16_0

section Prof_pk1_18_18_18_0
def pk1_18_18_18_0 : Profile := ⟨HS83, ML193, [], [], ![0, 0, 0, 0], 0, 0, 257, 4619⟩
private def pk1_18_18_18_0_seedTab (i : ℕ) : Mass := ML32.getD i (fun _ => 0)
private theorem pk1_18_18_18_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_18_18_0.cutWeight 0) i k = pk1_18_18_18_0_seedTab i k := running_eq_table_fast 25 (pk1_18_18_18_0.cutWeight 0) pk1_18_18_18_0_seedTab (by decide) (by decide +kernel)
theorem pk1_18_18_18_0_seedLimit_eq : pk1_18_18_18_0.seedLimit = (47319796832935 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_18_18_18_0.cutWeight 0) pk1_18_18_18_0.history pk1_18_18_18_0_seedTab pk1_18_18_18_0_seedRun]; decide +kernel
private def pk1_18_18_18_0_pointTab (i : ℕ) : Mass := ML33.getD i (fun _ => 0)
private theorem pk1_18_18_18_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_18_18_0.cutWeight 2) i k = pk1_18_18_18_0_pointTab i k := running_eq_table_fast 25 (pk1_18_18_18_0.cutWeight 2) pk1_18_18_18_0_pointTab (by decide) (by decide +kernel)
theorem pk1_18_18_18_0_pointLimit_eq : pk1_18_18_18_0.pointLimit = 306490552224 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_18_18_18_0.cutWeight 2) (fun _ => pk1_18_18_18_0.initialMass) pk1_18_18_18_0_pointTab pk1_18_18_18_0_pointRun]; decide +kernel
theorem pk1_18_18_18_0_valid : pk1_18_18_18_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_18_18_18_0 W9 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_18_18_18_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_18_18_18_0

section Prof_pk1_20_0_0_0
def pk1_20_0_0_0 : Profile := ⟨HS84, ML194, [], [], ![0, 0, 0, 0], 0, 0, 257, 5562⟩
private def pk1_20_0_0_0_seedTab (i : ℕ) : Mass := ML195.getD i (fun _ => 0)
private theorem pk1_20_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_20_0_0_0.cutWeight 0) i k = pk1_20_0_0_0_seedTab i k := running_eq_table_fast 25 (pk1_20_0_0_0.cutWeight 0) pk1_20_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_20_0_0_0_seedLimit_eq : pk1_20_0_0_0.seedLimit = (54134000482565 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_20_0_0_0.cutWeight 0) pk1_20_0_0_0.history pk1_20_0_0_0_seedTab pk1_20_0_0_0_seedRun]; decide +kernel
private def pk1_20_0_0_0_pointTab (i : ℕ) : Mass := ML196.getD i (fun _ => 0)
private theorem pk1_20_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_20_0_0_0.cutWeight 2) i k = pk1_20_0_0_0_pointTab i k := running_eq_table_fast 25 (pk1_20_0_0_0.cutWeight 2) pk1_20_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_20_0_0_0_pointLimit_eq : pk1_20_0_0_0.pointLimit = 320678733504 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_20_0_0_0.cutWeight 2) (fun _ => pk1_20_0_0_0.initialMass) pk1_20_0_0_0_pointTab pk1_20_0_0_0_pointRun]; decide +kernel
theorem pk1_20_0_0_0_valid : pk1_20_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_20_0_0_0 W52 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_20_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_20_0_0_0

section Prof_pk1_20_16_16_0
def pk1_20_16_16_0 : Profile := ⟨HS85, ML197, [], [], ![0, 0, 0, 0], 0, 0, 257, 4619⟩
private def pk1_20_16_16_0_seedTab (i : ℕ) : Mass := ML198.getD i (fun _ => 0)
private theorem pk1_20_16_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_20_16_16_0.cutWeight 0) i k = pk1_20_16_16_0_seedTab i k := running_eq_table_fast 25 (pk1_20_16_16_0.cutWeight 0) pk1_20_16_16_0_seedTab (by decide) (by decide +kernel)
theorem pk1_20_16_16_0_seedLimit_eq : pk1_20_16_16_0.seedLimit = (53802775129547 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_20_16_16_0.cutWeight 0) pk1_20_16_16_0.history pk1_20_16_16_0_seedTab pk1_20_16_16_0_seedRun]; decide +kernel
private def pk1_20_16_16_0_pointTab (i : ℕ) : Mass := ML199.getD i (fun _ => 0)
private theorem pk1_20_16_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_20_16_16_0.cutWeight 2) i k = pk1_20_16_16_0_pointTab i k := running_eq_table_fast 25 (pk1_20_16_16_0.cutWeight 2) pk1_20_16_16_0_pointTab (by decide) (by decide +kernel)
theorem pk1_20_16_16_0_pointLimit_eq : pk1_20_16_16_0.pointLimit = 320678733504 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_20_16_16_0.cutWeight 2) (fun _ => pk1_20_16_16_0.initialMass) pk1_20_16_16_0_pointTab pk1_20_16_16_0_pointRun]; decide +kernel
theorem pk1_20_16_16_0_valid : pk1_20_16_16_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_20_16_16_0 W53 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_20_16_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_20_16_16_0

section Prof_pk1_20_20_0_0
def pk1_20_20_0_0 : Profile := ⟨HS86, ML200, [], [], ![0, 0, 0, 0], 0, 0, 257, 4998⟩
private def pk1_20_20_0_0_seedTab (i : ℕ) : Mass := ML201.getD i (fun _ => 0)
private theorem pk1_20_20_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_20_20_0_0.cutWeight 0) i k = pk1_20_20_0_0_seedTab i k := running_eq_table_fast 25 (pk1_20_20_0_0.cutWeight 0) pk1_20_20_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_20_20_0_0_seedLimit_eq : pk1_20_20_0_0.seedLimit = (53507068053380 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_20_20_0_0.cutWeight 0) pk1_20_20_0_0.history pk1_20_20_0_0_seedTab pk1_20_20_0_0_seedRun]; decide +kernel
private def pk1_20_20_0_0_pointTab (i : ℕ) : Mass := ML202.getD i (fun _ => 0)
private theorem pk1_20_20_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_20_20_0_0.cutWeight 2) i k = pk1_20_20_0_0_pointTab i k := running_eq_table_fast 25 (pk1_20_20_0_0.cutWeight 2) pk1_20_20_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_20_20_0_0_pointLimit_eq : pk1_20_20_0_0.pointLimit = 320678733504 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_20_20_0_0.cutWeight 2) (fun _ => pk1_20_20_0_0.initialMass) pk1_20_20_0_0_pointTab pk1_20_20_0_0_pointRun]; decide +kernel
theorem pk1_20_20_0_0_valid : pk1_20_20_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_20_20_0_0 W54 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_20_20_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_20_20_0_0

section Prof_pk1_20_20_20_0
def pk1_20_20_20_0 : Profile := ⟨HS87, ML203, [], [], ![0, 0, 0, 0], 0, 0, 257, 4619⟩
private def pk1_20_20_20_0_seedTab (i : ℕ) : Mass := ML204.getD i (fun _ => 0)
private theorem pk1_20_20_20_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_20_20_20_0.cutWeight 0) i k = pk1_20_20_20_0_seedTab i k := running_eq_table_fast 25 (pk1_20_20_20_0.cutWeight 0) pk1_20_20_20_0_seedTab (by decide) (by decide +kernel)
theorem pk1_20_20_20_0_seedLimit_eq : pk1_20_20_20_0.seedLimit = (53087465886240 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_20_20_20_0.cutWeight 0) pk1_20_20_20_0.history pk1_20_20_20_0_seedTab pk1_20_20_20_0_seedRun]; decide +kernel
private def pk1_20_20_20_0_pointTab (i : ℕ) : Mass := ML205.getD i (fun _ => 0)
private theorem pk1_20_20_20_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_20_20_20_0.cutWeight 2) i k = pk1_20_20_20_0_pointTab i k := running_eq_table_fast 25 (pk1_20_20_20_0.cutWeight 2) pk1_20_20_20_0_pointTab (by decide) (by decide +kernel)
theorem pk1_20_20_20_0_pointLimit_eq : pk1_20_20_20_0.pointLimit = 320678733504 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_20_20_20_0.cutWeight 2) (fun _ => pk1_20_20_20_0.initialMass) pk1_20_20_20_0_pointTab pk1_20_20_20_0_pointRun]; decide +kernel
theorem pk1_20_20_20_0_valid : pk1_20_20_20_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_20_20_20_0 W55 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_20_20_20_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_20_20_20_0

section Prof_pk1_24_0_0_0
def pk1_24_0_0_0 : Profile := ⟨HS88, ML206, [], [], ![0, 0, 0, 0], 0, 0, 257, 5562⟩
private def pk1_24_0_0_0_seedTab (i : ℕ) : Mass := ML207.getD i (fun _ => 0)
private theorem pk1_24_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_24_0_0_0.cutWeight 0) i k = pk1_24_0_0_0_seedTab i k := running_eq_table_fast 25 (pk1_24_0_0_0.cutWeight 0) pk1_24_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_24_0_0_0_seedLimit_eq : pk1_24_0_0_0.seedLimit = (53006721367281 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_24_0_0_0.cutWeight 0) pk1_24_0_0_0.history pk1_24_0_0_0_seedTab pk1_24_0_0_0_seedRun]; decide +kernel
private def pk1_24_0_0_0_pointTab (i : ℕ) : Mass := ML208.getD i (fun _ => 0)
private theorem pk1_24_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_24_0_0_0.cutWeight 2) i k = pk1_24_0_0_0_pointTab i k := running_eq_table_fast 25 (pk1_24_0_0_0.cutWeight 2) pk1_24_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_24_0_0_0_pointLimit_eq : pk1_24_0_0_0.pointLimit = 320678733504 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_24_0_0_0.cutWeight 2) (fun _ => pk1_24_0_0_0.initialMass) pk1_24_0_0_0_pointTab pk1_24_0_0_0_pointRun]; decide +kernel
theorem pk1_24_0_0_0_valid : pk1_24_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_24_0_0_0 W56 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_24_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_24_0_0_0

section Prof_pk1_24_16_16_0
def pk1_24_16_16_0 : Profile := ⟨HS89, ML209, [], [], ![0, 0, 0, 0], 0, 0, 257, 4619⟩
private def pk1_24_16_16_0_seedTab (i : ℕ) : Mass := ML210.getD i (fun _ => 0)
private theorem pk1_24_16_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_24_16_16_0.cutWeight 0) i k = pk1_24_16_16_0_seedTab i k := running_eq_table_fast 25 (pk1_24_16_16_0.cutWeight 0) pk1_24_16_16_0_seedTab (by decide) (by decide +kernel)
theorem pk1_24_16_16_0_seedLimit_eq : pk1_24_16_16_0.seedLimit = (52864737709575 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_24_16_16_0.cutWeight 0) pk1_24_16_16_0.history pk1_24_16_16_0_seedTab pk1_24_16_16_0_seedRun]; decide +kernel
private def pk1_24_16_16_0_pointTab (i : ℕ) : Mass := ML211.getD i (fun _ => 0)
private theorem pk1_24_16_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_24_16_16_0.cutWeight 2) i k = pk1_24_16_16_0_pointTab i k := running_eq_table_fast 25 (pk1_24_16_16_0.cutWeight 2) pk1_24_16_16_0_pointTab (by decide) (by decide +kernel)
theorem pk1_24_16_16_0_pointLimit_eq : pk1_24_16_16_0.pointLimit = 320678733504 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_24_16_16_0.cutWeight 2) (fun _ => pk1_24_16_16_0.initialMass) pk1_24_16_16_0_pointTab pk1_24_16_16_0_pointRun]; decide +kernel
theorem pk1_24_16_16_0_valid : pk1_24_16_16_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_24_16_16_0 W57 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_24_16_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_24_16_16_0

section Prof_pk1_24_24_0_0
def pk1_24_24_0_0 : Profile := ⟨HS90, ML212, [], [], ![0, 0, 0, 0], 0, 0, 257, 4998⟩
private def pk1_24_24_0_0_seedTab (i : ℕ) : Mass := ML213.getD i (fun _ => 0)
private theorem pk1_24_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_24_24_0_0.cutWeight 0) i k = pk1_24_24_0_0_seedTab i k := running_eq_table_fast 25 (pk1_24_24_0_0.cutWeight 0) pk1_24_24_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_24_24_0_0_seedLimit_eq : pk1_24_24_0_0.seedLimit = (52142505107156 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_24_24_0_0.cutWeight 0) pk1_24_24_0_0.history pk1_24_24_0_0_seedTab pk1_24_24_0_0_seedRun]; decide +kernel
private def pk1_24_24_0_0_pointTab (i : ℕ) : Mass := ML214.getD i (fun _ => 0)
private theorem pk1_24_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_24_24_0_0.cutWeight 2) i k = pk1_24_24_0_0_pointTab i k := running_eq_table_fast 25 (pk1_24_24_0_0.cutWeight 2) pk1_24_24_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_24_24_0_0_pointLimit_eq : pk1_24_24_0_0.pointLimit = 320678733504 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_24_24_0_0.cutWeight 2) (fun _ => pk1_24_24_0_0.initialMass) pk1_24_24_0_0_pointTab pk1_24_24_0_0_pointRun]; decide +kernel
theorem pk1_24_24_0_0_valid : pk1_24_24_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_24_24_0_0 W58 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_24_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_24_24_0_0

section Prof_pk1_24_24_24_0
def pk1_24_24_24_0 : Profile := ⟨HS91, ML215, [], [], ![0, 0, 0, 0], 0, 0, 257, 4619⟩
private def pk1_24_24_24_0_seedTab (i : ℕ) : Mass := ML66.getD i (fun _ => 0)
private theorem pk1_24_24_24_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_24_24_24_0.cutWeight 0) i k = pk1_24_24_24_0_seedTab i k := running_eq_table_fast 25 (pk1_24_24_24_0.cutWeight 0) pk1_24_24_24_0_seedTab (by decide) (by decide +kernel)
theorem pk1_24_24_24_0_seedLimit_eq : pk1_24_24_24_0.seedLimit = (51152892800575 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_24_24_24_0.cutWeight 0) pk1_24_24_24_0.history pk1_24_24_24_0_seedTab pk1_24_24_24_0_seedRun]; decide +kernel
private def pk1_24_24_24_0_pointTab (i : ℕ) : Mass := ML67.getD i (fun _ => 0)
private theorem pk1_24_24_24_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_24_24_24_0.cutWeight 2) i k = pk1_24_24_24_0_pointTab i k := running_eq_table_fast 25 (pk1_24_24_24_0.cutWeight 2) pk1_24_24_24_0_pointTab (by decide) (by decide +kernel)
theorem pk1_24_24_24_0_pointLimit_eq : pk1_24_24_24_0.pointLimit = 320678733504 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_24_24_24_0.cutWeight 2) (fun _ => pk1_24_24_24_0.initialMass) pk1_24_24_24_0_pointTab pk1_24_24_24_0_pointRun]; decide +kernel
theorem pk1_24_24_24_0_valid : pk1_24_24_24_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_24_24_24_0 W59 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_24_24_24_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_24_24_24_0

section Prof_pk1_28_12_0_0
def pk1_28_12_0_0 : Profile := ⟨HS92, ML216, [], [], ![0, 0, 0, 0], 0, 0, 257, 5562⟩
private def pk1_28_12_0_0_seedTab (i : ℕ) : Mass := ML217.getD i (fun _ => 0)
private theorem pk1_28_12_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_28_12_0_0.cutWeight 0) i k = pk1_28_12_0_0_seedTab i k := running_eq_table_fast 25 (pk1_28_12_0_0.cutWeight 0) pk1_28_12_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_28_12_0_0_seedLimit_eq : pk1_28_12_0_0.seedLimit = (51386304311452 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_28_12_0_0.cutWeight 0) pk1_28_12_0_0.history pk1_28_12_0_0_seedTab pk1_28_12_0_0_seedRun]; decide +kernel
private def pk1_28_12_0_0_pointTab (i : ℕ) : Mass := ML218.getD i (fun _ => 0)
private theorem pk1_28_12_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_28_12_0_0.cutWeight 2) i k = pk1_28_12_0_0_pointTab i k := running_eq_table_fast 25 (pk1_28_12_0_0.cutWeight 2) pk1_28_12_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_28_12_0_0_pointLimit_eq : pk1_28_12_0_0.pointLimit = 320678733504 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_28_12_0_0.cutWeight 2) (fun _ => pk1_28_12_0_0.initialMass) pk1_28_12_0_0_pointTab pk1_28_12_0_0_pointRun]; decide +kernel
theorem pk1_28_12_0_0_valid : pk1_28_12_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_28_12_0_0 W60 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_28_12_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_28_12_0_0

section Prof_pk1_28_12_12_0
def pk1_28_12_12_0 : Profile := ⟨HS93, ML219, [], [], ![0, 0, 0, 0], 0, 0, 257, 5562⟩
private def pk1_28_12_12_0_seedTab (i : ℕ) : Mass := ML80.getD i (fun _ => 0)
private theorem pk1_28_12_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_28_12_12_0.cutWeight 0) i k = pk1_28_12_12_0_seedTab i k := running_eq_table_fast 25 (pk1_28_12_12_0.cutWeight 0) pk1_28_12_12_0_seedTab (by decide) (by decide +kernel)
theorem pk1_28_12_12_0_seedLimit_eq : pk1_28_12_12_0.seedLimit = (50127555960612 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_28_12_12_0.cutWeight 0) pk1_28_12_12_0.history pk1_28_12_12_0_seedTab pk1_28_12_12_0_seedRun]; decide +kernel
private def pk1_28_12_12_0_pointTab (i : ℕ) : Mass := ML81.getD i (fun _ => 0)
private theorem pk1_28_12_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_28_12_12_0.cutWeight 2) i k = pk1_28_12_12_0_pointTab i k := running_eq_table_fast 25 (pk1_28_12_12_0.cutWeight 2) pk1_28_12_12_0_pointTab (by decide) (by decide +kernel)
theorem pk1_28_12_12_0_pointLimit_eq : pk1_28_12_12_0.pointLimit = 320678733504 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_28_12_12_0.cutWeight 2) (fun _ => pk1_28_12_12_0.initialMass) pk1_28_12_12_0_pointTab pk1_28_12_12_0_pointRun]; decide +kernel
theorem pk1_28_12_12_0_valid : pk1_28_12_12_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_28_12_12_0 W20 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_28_12_12_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_28_12_12_0

section Prof_pk1_28_20_0_0
def pk1_28_20_0_0 : Profile := ⟨HS94, ML220, [], [], ![0, 0, 0, 0], 0, 0, 257, 4998⟩
private def pk1_28_20_0_0_seedTab (i : ℕ) : Mass := ML83.getD i (fun _ => 0)
private theorem pk1_28_20_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_28_20_0_0.cutWeight 0) i k = pk1_28_20_0_0_seedTab i k := running_eq_table_fast 25 (pk1_28_20_0_0.cutWeight 0) pk1_28_20_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_28_20_0_0_seedLimit_eq : pk1_28_20_0_0.seedLimit = (52162597707068 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_28_20_0_0.cutWeight 0) pk1_28_20_0_0.history pk1_28_20_0_0_seedTab pk1_28_20_0_0_seedRun]; decide +kernel
private def pk1_28_20_0_0_pointTab (i : ℕ) : Mass := ML84.getD i (fun _ => 0)
private theorem pk1_28_20_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_28_20_0_0.cutWeight 2) i k = pk1_28_20_0_0_pointTab i k := running_eq_table_fast 25 (pk1_28_20_0_0.cutWeight 2) pk1_28_20_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_28_20_0_0_pointLimit_eq : pk1_28_20_0_0.pointLimit = 320678733504 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_28_20_0_0.cutWeight 2) (fun _ => pk1_28_20_0_0.initialMass) pk1_28_20_0_0_pointTab pk1_28_20_0_0_pointRun]; decide +kernel
theorem pk1_28_20_0_0_valid : pk1_28_20_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_28_20_0_0 W21 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_28_20_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_28_20_0_0

section Prof_pk1_28_20_20_0
def pk1_28_20_20_0 : Profile := ⟨HS95, ML221, [], [], ![0, 0, 0, 0], 0, 0, 257, 4619⟩
private def pk1_28_20_20_0_seedTab (i : ℕ) : Mass := ML86.getD i (fun _ => 0)
private theorem pk1_28_20_20_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_28_20_20_0.cutWeight 0) i k = pk1_28_20_20_0_seedTab i k := running_eq_table_fast 25 (pk1_28_20_20_0.cutWeight 0) pk1_28_20_20_0_seedTab (by decide) (by decide +kernel)
theorem pk1_28_20_20_0_seedLimit_eq : pk1_28_20_20_0.seedLimit = (51816639137800 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_28_20_20_0.cutWeight 0) pk1_28_20_20_0.history pk1_28_20_20_0_seedTab pk1_28_20_20_0_seedRun]; decide +kernel
private def pk1_28_20_20_0_pointTab (i : ℕ) : Mass := ML87.getD i (fun _ => 0)
private theorem pk1_28_20_20_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_28_20_20_0.cutWeight 2) i k = pk1_28_20_20_0_pointTab i k := running_eq_table_fast 25 (pk1_28_20_20_0.cutWeight 2) pk1_28_20_20_0_pointTab (by decide) (by decide +kernel)
theorem pk1_28_20_20_0_pointLimit_eq : pk1_28_20_20_0.pointLimit = 320678733504 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_28_20_20_0.cutWeight 2) (fun _ => pk1_28_20_20_0.initialMass) pk1_28_20_20_0_pointTab pk1_28_20_20_0_pointRun]; decide +kernel
theorem pk1_28_20_20_0_valid : pk1_28_20_20_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_28_20_20_0 W22 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_28_20_20_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_28_20_20_0

section Prof_pk1_28_24_24_0
def pk1_28_24_24_0 : Profile := ⟨HS96, ML222, [], [], ![0, 0, 0, 0], 0, 0, 257, 4619⟩
private def pk1_28_24_24_0_seedTab (i : ℕ) : Mass := ML89.getD i (fun _ => 0)
private theorem pk1_28_24_24_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_28_24_24_0.cutWeight 0) i k = pk1_28_24_24_0_seedTab i k := running_eq_table_fast 25 (pk1_28_24_24_0.cutWeight 0) pk1_28_24_24_0_seedTab (by decide) (by decide +kernel)
theorem pk1_28_24_24_0_seedLimit_eq : pk1_28_24_24_0.seedLimit = (50742317045693 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_28_24_24_0.cutWeight 0) pk1_28_24_24_0.history pk1_28_24_24_0_seedTab pk1_28_24_24_0_seedRun]; decide +kernel
private def pk1_28_24_24_0_pointTab (i : ℕ) : Mass := ML90.getD i (fun _ => 0)
private theorem pk1_28_24_24_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_28_24_24_0.cutWeight 2) i k = pk1_28_24_24_0_pointTab i k := running_eq_table_fast 25 (pk1_28_24_24_0.cutWeight 2) pk1_28_24_24_0_pointTab (by decide) (by decide +kernel)
theorem pk1_28_24_24_0_pointLimit_eq : pk1_28_24_24_0.pointLimit = 320678733504 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_28_24_24_0.cutWeight 2) (fun _ => pk1_28_24_24_0.initialMass) pk1_28_24_24_0_pointTab pk1_28_24_24_0_pointRun]; decide +kernel
theorem pk1_28_24_24_0_valid : pk1_28_24_24_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_28_24_24_0 W23 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_28_24_24_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_28_24_24_0

section Prof_pk1_28_28_0_0
def pk1_28_28_0_0 : Profile := ⟨HS97, ML223, [], [], ![0, 0, 0, 0], 0, 0, 257, 4998⟩
private def pk1_28_28_0_0_seedTab (i : ℕ) : Mass := ML111.getD i (fun _ => 0)
private theorem pk1_28_28_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_28_28_0_0.cutWeight 0) i k = pk1_28_28_0_0_seedTab i k := running_eq_table_fast 25 (pk1_28_28_0_0.cutWeight 0) pk1_28_28_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_28_28_0_0_seedLimit_eq : pk1_28_28_0_0.seedLimit = (51285755921380 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_28_28_0_0.cutWeight 0) pk1_28_28_0_0.history pk1_28_28_0_0_seedTab pk1_28_28_0_0_seedRun]; decide +kernel
private def pk1_28_28_0_0_pointTab (i : ℕ) : Mass := ML112.getD i (fun _ => 0)
private theorem pk1_28_28_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_28_28_0_0.cutWeight 2) i k = pk1_28_28_0_0_pointTab i k := running_eq_table_fast 25 (pk1_28_28_0_0.cutWeight 2) pk1_28_28_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_28_28_0_0_pointLimit_eq : pk1_28_28_0_0.pointLimit = 320678733504 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_28_28_0_0.cutWeight 2) (fun _ => pk1_28_28_0_0.initialMass) pk1_28_28_0_0_pointTab pk1_28_28_0_0_pointRun]; decide +kernel
theorem pk1_28_28_0_0_valid : pk1_28_28_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_28_28_0_0 W61 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_28_28_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_28_28_0_0

section Prof_pk1_28_28_28_0
def pk1_28_28_28_0 : Profile := ⟨HS98, ML224, [], [], ![0, 0, 0, 0], 0, 0, 257, 4619⟩
private def pk1_28_28_28_0_seedTab (i : ℕ) : Mass := ML98.getD i (fun _ => 0)
private theorem pk1_28_28_28_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_28_28_28_0.cutWeight 0) i k = pk1_28_28_28_0_seedTab i k := running_eq_table_fast 25 (pk1_28_28_28_0.cutWeight 0) pk1_28_28_28_0_seedTab (by decide) (by decide +kernel)
theorem pk1_28_28_28_0_seedLimit_eq : pk1_28_28_28_0.seedLimit = (49985572302906 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_28_28_28_0.cutWeight 0) pk1_28_28_28_0.history pk1_28_28_28_0_seedTab pk1_28_28_28_0_seedRun]; decide +kernel
private def pk1_28_28_28_0_pointTab (i : ℕ) : Mass := ML99.getD i (fun _ => 0)
private theorem pk1_28_28_28_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_28_28_28_0.cutWeight 2) i k = pk1_28_28_28_0_pointTab i k := running_eq_table_fast 25 (pk1_28_28_28_0.cutWeight 2) pk1_28_28_28_0_pointTab (by decide) (by decide +kernel)
theorem pk1_28_28_28_0_pointLimit_eq : pk1_28_28_28_0.pointLimit = 320678733504 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_28_28_28_0.cutWeight 2) (fun _ => pk1_28_28_28_0.initialMass) pk1_28_28_28_0_pointTab pk1_28_28_28_0_pointRun]; decide +kernel
theorem pk1_28_28_28_0_valid : pk1_28_28_28_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_28_28_28_0 W25 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_28_28_28_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_28_28_28_0

section Prof_pk1_28_4_4_0
def pk1_28_4_4_0 : Profile := ⟨HS99, ML225, [], [], ![0, 0, 0, 0], 0, 0, 257, 5562⟩
private def pk1_28_4_4_0_seedTab (i : ℕ) : Mass := ML101.getD i (fun _ => 0)
private theorem pk1_28_4_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_28_4_4_0.cutWeight 0) i k = pk1_28_4_4_0_seedTab i k := running_eq_table_fast 25 (pk1_28_4_4_0.cutWeight 0) pk1_28_4_4_0_seedTab (by decide) (by decide +kernel)
theorem pk1_28_4_4_0_seedLimit_eq : pk1_28_4_4_0.seedLimit = (51958622795506 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_28_4_4_0.cutWeight 0) pk1_28_4_4_0.history pk1_28_4_4_0_seedTab pk1_28_4_4_0_seedRun]; decide +kernel
private def pk1_28_4_4_0_pointTab (i : ℕ) : Mass := ML102.getD i (fun _ => 0)
private theorem pk1_28_4_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_28_4_4_0.cutWeight 2) i k = pk1_28_4_4_0_pointTab i k := running_eq_table_fast 25 (pk1_28_4_4_0.cutWeight 2) pk1_28_4_4_0_pointTab (by decide) (by decide +kernel)
theorem pk1_28_4_4_0_pointLimit_eq : pk1_28_4_4_0.pointLimit = 320678733504 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_28_4_4_0.cutWeight 2) (fun _ => pk1_28_4_4_0.initialMass) pk1_28_4_4_0_pointTab pk1_28_4_4_0_pointRun]; decide +kernel
theorem pk1_28_4_4_0_valid : pk1_28_4_4_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_28_4_4_0 W26 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_28_4_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_28_4_4_0

section Prof_pk1_28_8_8_0
def pk1_28_8_8_0 : Profile := ⟨HS100, ML226, [], [], ![0, 0, 0, 0], 0, 0, 257, 5562⟩
private def pk1_28_8_8_0_seedTab (i : ℕ) : Mass := ML227.getD i (fun _ => 0)
private theorem pk1_28_8_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_28_8_8_0.cutWeight 0) i k = pk1_28_8_8_0_seedTab i k := running_eq_table_fast 25 (pk1_28_8_8_0.cutWeight 0) pk1_28_8_8_0_seedTab (by decide) (by decide +kernel)
theorem pk1_28_8_8_0_seedLimit_eq : pk1_28_8_8_0.seedLimit = (50884300703399 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_28_8_8_0.cutWeight 0) pk1_28_8_8_0.history pk1_28_8_8_0_seedTab pk1_28_8_8_0_seedRun]; decide +kernel
private def pk1_28_8_8_0_pointTab (i : ℕ) : Mass := ML228.getD i (fun _ => 0)
private theorem pk1_28_8_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_28_8_8_0.cutWeight 2) i k = pk1_28_8_8_0_pointTab i k := running_eq_table_fast 25 (pk1_28_8_8_0.cutWeight 2) pk1_28_8_8_0_pointTab (by decide) (by decide +kernel)
theorem pk1_28_8_8_0_pointLimit_eq : pk1_28_8_8_0.pointLimit = 320678733504 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_28_8_8_0.cutWeight 2) (fun _ => pk1_28_8_8_0.initialMass) pk1_28_8_8_0_pointTab pk1_28_8_8_0_pointRun]; decide +kernel
theorem pk1_28_8_8_0_valid : pk1_28_8_8_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_28_8_8_0 W62 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_28_8_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_28_8_8_0

section Prof_pk1_2_0_0_0
def pk1_2_0_0_0 : Profile := ⟨HS101, ML229, [], [], ![0, 0, 0, 0], 0, 0, 257, 6164⟩
private def pk1_2_0_0_0_seedTab (i : ℕ) : Mass := ML230.getD i (fun _ => 0)
private theorem pk1_2_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_2_0_0_0.cutWeight 0) i k = pk1_2_0_0_0_seedTab i k := running_eq_table_fast 25 (pk1_2_0_0_0.cutWeight 0) pk1_2_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_2_0_0_0_seedLimit_eq : pk1_2_0_0_0.seedLimit = 1005597013 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_2_0_0_0.cutWeight 0) pk1_2_0_0_0.history pk1_2_0_0_0_seedTab pk1_2_0_0_0_seedRun]; decide +kernel
private def pk1_2_0_0_0_pointTab (i : ℕ) : Mass := ML231.getD i (fun _ => 0)
private theorem pk1_2_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_2_0_0_0.cutWeight 2) i k = pk1_2_0_0_0_pointTab i k := running_eq_table_fast 25 (pk1_2_0_0_0.cutWeight 2) pk1_2_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_2_0_0_0_pointLimit_eq : pk1_2_0_0_0.pointLimit = 322909366992 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_2_0_0_0.cutWeight 2) (fun _ => pk1_2_0_0_0.initialMass) pk1_2_0_0_0_pointTab pk1_2_0_0_0_pointRun]; decide +kernel
theorem pk1_2_0_0_0_valid : pk1_2_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_2_0_0_0 W63 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_2_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_2_0_0_0

section Prof_pk1_2_2_0_0
def pk1_2_2_0_0 : Profile := ⟨HS102, ML232, [], [], ![0, 0, 0, 0], 0, 0, 257, 6164⟩
private def pk1_2_2_0_0_seedTab (i : ℕ) : Mass := ML233.getD i (fun _ => 0)
private theorem pk1_2_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_2_2_0_0.cutWeight 0) i k = pk1_2_2_0_0_seedTab i k := running_eq_table_fast 25 (pk1_2_2_0_0.cutWeight 0) pk1_2_2_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_2_2_0_0_seedLimit_eq : pk1_2_2_0_0.seedLimit = 958453873 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_2_2_0_0.cutWeight 0) pk1_2_2_0_0.history pk1_2_2_0_0_seedTab pk1_2_2_0_0_seedRun]; decide +kernel
private def pk1_2_2_0_0_pointTab (i : ℕ) : Mass := ML234.getD i (fun _ => 0)
private theorem pk1_2_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_2_2_0_0.cutWeight 2) i k = pk1_2_2_0_0_pointTab i k := running_eq_table_fast 25 (pk1_2_2_0_0.cutWeight 2) pk1_2_2_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_2_2_0_0_pointLimit_eq : pk1_2_2_0_0.pointLimit = 320712335448 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_2_2_0_0.cutWeight 2) (fun _ => pk1_2_2_0_0.initialMass) pk1_2_2_0_0_pointTab pk1_2_2_0_0_pointRun]; decide +kernel
theorem pk1_2_2_0_0_valid : pk1_2_2_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_2_2_0_0 W63 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_2_2_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_2_2_0_0

section Prof_pk1_2_2_2_0
def pk1_2_2_2_0 : Profile := ⟨HS103, ML235, [], [], ![0, 0, 0, 0], 0, 0, 257, 6164⟩
private def pk1_2_2_2_0_seedTab (i : ℕ) : Mass := ML181.getD i (fun _ => 0)
private theorem pk1_2_2_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_2_2_2_0.cutWeight 0) i k = pk1_2_2_2_0_seedTab i k := running_eq_table_fast 25 (pk1_2_2_2_0.cutWeight 0) pk1_2_2_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_2_2_2_0_seedLimit_eq : pk1_2_2_2_0.seedLimit = 930327205 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_2_2_2_0.cutWeight 0) pk1_2_2_2_0.history pk1_2_2_2_0_seedTab pk1_2_2_2_0_seedRun]; decide +kernel
private def pk1_2_2_2_0_pointTab (i : ℕ) : Mass := ML182.getD i (fun _ => 0)
private theorem pk1_2_2_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_2_2_2_0.cutWeight 2) i k = pk1_2_2_2_0_pointTab i k := running_eq_table_fast 25 (pk1_2_2_2_0.cutWeight 2) pk1_2_2_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_2_2_2_0_pointLimit_eq : pk1_2_2_2_0.pointLimit = 320712335448 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_2_2_2_0.cutWeight 2) (fun _ => pk1_2_2_2_0.initialMass) pk1_2_2_2_0_pointTab pk1_2_2_2_0_pointRun]; decide +kernel
theorem pk1_2_2_2_0_valid : pk1_2_2_2_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_2_2_2_0 W49 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_2_2_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_2_2_2_0

section Prof_pk1_30_0_0_0
def pk1_30_0_0_0 : Profile := ⟨HS104, ML236, [], [], ![0, 0, 0, 0], 0, 0, 257, 5562⟩
private def pk1_30_0_0_0_seedTab (i : ℕ) : Mass := ML237.getD i (fun _ => 0)
private theorem pk1_30_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_0_0_0.cutWeight 0) i k = pk1_30_0_0_0_seedTab i k := running_eq_table_fast 25 (pk1_30_0_0_0.cutWeight 0) pk1_30_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_0_0_0_seedLimit_eq : pk1_30_0_0_0.seedLimit = (49742859873045 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_0_0_0.cutWeight 0) pk1_30_0_0_0.history pk1_30_0_0_0_seedTab pk1_30_0_0_0_seedRun]; decide +kernel
private def pk1_30_0_0_0_pointTab (i : ℕ) : Mass := ML238.getD i (fun _ => 0)
private theorem pk1_30_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_0_0_0.cutWeight 2) i k = pk1_30_0_0_0_pointTab i k := running_eq_table_fast 25 (pk1_30_0_0_0.cutWeight 2) pk1_30_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_0_0_0_pointLimit_eq : pk1_30_0_0_0.pointLimit = 308603048064 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_0_0_0.cutWeight 2) (fun _ => pk1_30_0_0_0.initialMass) pk1_30_0_0_0_pointTab pk1_30_0_0_0_pointRun]; decide +kernel
theorem pk1_30_0_0_0_valid : pk1_30_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_0_0_0 W64 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_0_0_0

section Prof_pk1_30_12_0_0
def pk1_30_12_0_0 : Profile := ⟨HS105, ML239, [], [], ![0, 0, 0, 0], 0, 0, 257, 5562⟩
private def pk1_30_12_0_0_seedTab (i : ℕ) : Mass := ML132.getD i (fun _ => 0)
private theorem pk1_30_12_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_12_0_0.cutWeight 0) i k = pk1_30_12_0_0_seedTab i k := running_eq_table_fast 25 (pk1_30_12_0_0.cutWeight 0) pk1_30_12_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_12_0_0_seedLimit_eq : pk1_30_12_0_0.seedLimit = (48447780021704 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_12_0_0.cutWeight 0) pk1_30_12_0_0.history pk1_30_12_0_0_seedTab pk1_30_12_0_0_seedRun]; decide +kernel
private def pk1_30_12_0_0_pointTab (i : ℕ) : Mass := ML133.getD i (fun _ => 0)
private theorem pk1_30_12_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_12_0_0.cutWeight 2) i k = pk1_30_12_0_0_pointTab i k := running_eq_table_fast 25 (pk1_30_12_0_0.cutWeight 2) pk1_30_12_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_12_0_0_pointLimit_eq : pk1_30_12_0_0.pointLimit = 308603048064 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_12_0_0.cutWeight 2) (fun _ => pk1_30_12_0_0.initialMass) pk1_30_12_0_0_pointTab pk1_30_12_0_0_pointRun]; decide +kernel
theorem pk1_30_12_0_0_valid : pk1_30_12_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_12_0_0 W37 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_12_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_12_0_0

section Prof_pk1_30_12_12_0
def pk1_30_12_12_0 : Profile := ⟨HS106, ML240, [], [], ![0, 0, 0, 0], 0, 0, 257, 5562⟩
private def pk1_30_12_12_0_seedTab (i : ℕ) : Mass := ML135.getD i (fun _ => 0)
private theorem pk1_30_12_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_12_12_0.cutWeight 0) i k = pk1_30_12_12_0_seedTab i k := running_eq_table_fast 25 (pk1_30_12_12_0.cutWeight 0) pk1_30_12_12_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_12_12_0_seedLimit_eq : pk1_30_12_12_0.seedLimit = (47175981436324 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_12_12_0.cutWeight 0) pk1_30_12_12_0.history pk1_30_12_12_0_seedTab pk1_30_12_12_0_seedRun]; decide +kernel
private def pk1_30_12_12_0_pointTab (i : ℕ) : Mass := ML136.getD i (fun _ => 0)
private theorem pk1_30_12_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_12_12_0.cutWeight 2) i k = pk1_30_12_12_0_pointTab i k := running_eq_table_fast 25 (pk1_30_12_12_0.cutWeight 2) pk1_30_12_12_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_12_12_0_pointLimit_eq : pk1_30_12_12_0.pointLimit = 308603048064 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_12_12_0.cutWeight 2) (fun _ => pk1_30_12_12_0.initialMass) pk1_30_12_12_0_pointTab pk1_30_12_12_0_pointRun]; decide +kernel
theorem pk1_30_12_12_0_valid : pk1_30_12_12_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_12_12_0 W38 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_12_12_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_12_12_0

section Prof_pk1_30_16_0_0
def pk1_30_16_0_0 : Profile := ⟨HS107, ML241, [], [], ![0, 0, 0, 0], 0, 0, 257, 4998⟩
private def pk1_30_16_0_0_seedTab (i : ℕ) : Mass := ML242.getD i (fun _ => 0)
private theorem pk1_30_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_16_0_0.cutWeight 0) i k = pk1_30_16_0_0_seedTab i k := running_eq_table_fast 25 (pk1_30_16_0_0.cutWeight 0) pk1_30_16_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_16_0_0_seedLimit_eq : pk1_30_16_0_0.seedLimit = (49642311482973 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_16_0_0.cutWeight 0) pk1_30_16_0_0.history pk1_30_16_0_0_seedTab pk1_30_16_0_0_seedRun]; decide +kernel
private def pk1_30_16_0_0_pointTab (i : ℕ) : Mass := ML243.getD i (fun _ => 0)
private theorem pk1_30_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_16_0_0.cutWeight 2) i k = pk1_30_16_0_0_pointTab i k := running_eq_table_fast 25 (pk1_30_16_0_0.cutWeight 2) pk1_30_16_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_16_0_0_pointLimit_eq : pk1_30_16_0_0.pointLimit = 308603048064 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_16_0_0.cutWeight 2) (fun _ => pk1_30_16_0_0.initialMass) pk1_30_16_0_0_pointTab pk1_30_16_0_0_pointRun]; decide +kernel
theorem pk1_30_16_0_0_valid : pk1_30_16_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_16_0_0 W65 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_16_0_0

section Prof_pk1_30_16_16_0
def pk1_30_16_16_0 : Profile := ⟨HS108, ML244, [], [], ![0, 0, 0, 0], 0, 0, 257, 4619⟩
private def pk1_30_16_16_0_seedTab (i : ℕ) : Mass := ML138.getD i (fun _ => 0)
private theorem pk1_30_16_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_16_16_0.cutWeight 0) i k = pk1_30_16_16_0_seedTab i k := running_eq_table_fast 25 (pk1_30_16_16_0.cutWeight 0) pk1_30_16_16_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_16_16_0_seedLimit_eq : pk1_30_16_16_0.seedLimit = (49600876215339 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_16_16_0.cutWeight 0) pk1_30_16_16_0.history pk1_30_16_16_0_seedTab pk1_30_16_16_0_seedRun]; decide +kernel
private def pk1_30_16_16_0_pointTab (i : ℕ) : Mass := ML139.getD i (fun _ => 0)
private theorem pk1_30_16_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_16_16_0.cutWeight 2) i k = pk1_30_16_16_0_pointTab i k := running_eq_table_fast 25 (pk1_30_16_16_0.cutWeight 2) pk1_30_16_16_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_16_16_0_pointLimit_eq : pk1_30_16_16_0.pointLimit = 308603048064 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_16_16_0.cutWeight 2) (fun _ => pk1_30_16_16_0.initialMass) pk1_30_16_16_0_pointTab pk1_30_16_16_0_pointRun]; decide +kernel
theorem pk1_30_16_16_0_valid : pk1_30_16_16_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_16_16_0 W39 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_16_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_16_16_0

section Prof_pk1_30_20_0_0
def pk1_30_20_0_0 : Profile := ⟨HS109, ML245, [], [], ![0, 0, 0, 0], 0, 0, 257, 4998⟩
private def pk1_30_20_0_0_seedTab (i : ℕ) : Mass := ML141.getD i (fun _ => 0)
private theorem pk1_30_20_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_20_0_0.cutWeight 0) i k = pk1_30_20_0_0_seedTab i k := running_eq_table_fast 25 (pk1_30_20_0_0.cutWeight 0) pk1_30_20_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_20_0_0_seedLimit_eq : pk1_30_20_0_0.seedLimit = (49224073417320 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_20_0_0.cutWeight 0) pk1_30_20_0_0.history pk1_30_20_0_0_seedTab pk1_30_20_0_0_seedRun]; decide +kernel
private def pk1_30_20_0_0_pointTab (i : ℕ) : Mass := ML142.getD i (fun _ => 0)
private theorem pk1_30_20_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_20_0_0.cutWeight 2) i k = pk1_30_20_0_0_pointTab i k := running_eq_table_fast 25 (pk1_30_20_0_0.cutWeight 2) pk1_30_20_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_20_0_0_pointLimit_eq : pk1_30_20_0_0.pointLimit = 308603048064 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_20_0_0.cutWeight 2) (fun _ => pk1_30_20_0_0.initialMass) pk1_30_20_0_0_pointTab pk1_30_20_0_0_pointRun]; decide +kernel
theorem pk1_30_20_0_0_valid : pk1_30_20_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_20_0_0 W40 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_20_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_20_0_0

section Prof_pk1_30_20_20_0
def pk1_30_20_20_0 : Profile := ⟨HS110, ML246, [], [], ![0, 0, 0, 0], 0, 0, 257, 4619⟩
private def pk1_30_20_20_0_seedTab (i : ℕ) : Mass := ML144.getD i (fun _ => 0)
private theorem pk1_30_20_20_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_20_20_0.cutWeight 0) i k = pk1_30_20_20_0_seedTab i k := running_eq_table_fast 25 (pk1_30_20_20_0.cutWeight 0) pk1_30_20_20_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_20_20_0_seedLimit_eq : pk1_30_20_20_0.seedLimit = (48865064613512 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_20_20_0.cutWeight 0) pk1_30_20_20_0.history pk1_30_20_20_0_seedTab pk1_30_20_20_0_seedRun]; decide +kernel
private def pk1_30_20_20_0_pointTab (i : ℕ) : Mass := ML145.getD i (fun _ => 0)
private theorem pk1_30_20_20_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_20_20_0.cutWeight 2) i k = pk1_30_20_20_0_pointTab i k := running_eq_table_fast 25 (pk1_30_20_20_0.cutWeight 2) pk1_30_20_20_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_20_20_0_pointLimit_eq : pk1_30_20_20_0.pointLimit = 308603048064 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_20_20_0.cutWeight 2) (fun _ => pk1_30_20_20_0.initialMass) pk1_30_20_20_0_pointTab pk1_30_20_20_0_pointRun]; decide +kernel
theorem pk1_30_20_20_0_valid : pk1_30_20_20_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_20_20_0 W41 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_20_20_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_20_20_0

section Prof_pk1_30_24_0_0
def pk1_30_24_0_0 : Profile := ⟨HS111, ML247, [], [], ![0, 0, 0, 0], 0, 0, 257, 4998⟩
private def pk1_30_24_0_0_seedTab (i : ℕ) : Mass := ML248.getD i (fun _ => 0)
private theorem pk1_30_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_24_0_0.cutWeight 0) i k = pk1_30_24_0_0_seedTab i k := running_eq_table_fast 25 (pk1_30_24_0_0.cutWeight 0) pk1_30_24_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_24_0_0_seedLimit_eq : pk1_30_24_0_0.seedLimit = (48765469697285 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_24_0_0.cutWeight 0) pk1_30_24_0_0.history pk1_30_24_0_0_seedTab pk1_30_24_0_0_seedRun]; decide +kernel
private def pk1_30_24_0_0_pointTab (i : ℕ) : Mass := ML249.getD i (fun _ => 0)
private theorem pk1_30_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_24_0_0.cutWeight 2) i k = pk1_30_24_0_0_pointTab i k := running_eq_table_fast 25 (pk1_30_24_0_0.cutWeight 2) pk1_30_24_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_24_0_0_pointLimit_eq : pk1_30_24_0_0.pointLimit = 308603048064 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_24_0_0.cutWeight 2) (fun _ => pk1_30_24_0_0.initialMass) pk1_30_24_0_0_pointTab pk1_30_24_0_0_pointRun]; decide +kernel
theorem pk1_30_24_0_0_valid : pk1_30_24_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_24_0_0 W66 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_24_0_0

section Prof_pk1_30_24_24_0
def pk1_30_24_24_0 : Profile := ⟨HS112, ML250, [], [], ![0, 0, 0, 0], 0, 0, 257, 4619⟩
private def pk1_30_24_24_0_seedTab (i : ℕ) : Mass := ML147.getD i (fun _ => 0)
private theorem pk1_30_24_24_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_24_24_0.cutWeight 0) i k = pk1_30_24_24_0_seedTab i k := running_eq_table_fast 25 (pk1_30_24_24_0.cutWeight 0) pk1_30_24_24_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_24_24_0_seedLimit_eq : pk1_30_24_24_0.seedLimit = (47808186118485 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_24_24_0.cutWeight 0) pk1_30_24_24_0.history pk1_30_24_24_0_seedTab pk1_30_24_24_0_seedRun]; decide +kernel
private def pk1_30_24_24_0_pointTab (i : ℕ) : Mass := ML148.getD i (fun _ => 0)
private theorem pk1_30_24_24_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_24_24_0.cutWeight 2) i k = pk1_30_24_24_0_pointTab i k := running_eq_table_fast 25 (pk1_30_24_24_0.cutWeight 2) pk1_30_24_24_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_24_24_0_pointLimit_eq : pk1_30_24_24_0.pointLimit = 308603048064 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_24_24_0.cutWeight 2) (fun _ => pk1_30_24_24_0.initialMass) pk1_30_24_24_0_pointTab pk1_30_24_24_0_pointRun]; decide +kernel
theorem pk1_30_24_24_0_valid : pk1_30_24_24_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_24_24_0 W42 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_24_24_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_24_24_0

section Prof_pk1_30_28_0_0
def pk1_30_28_0_0 : Profile := ⟨HS113, ML251, [], [], ![0, 0, 0, 0], 0, 0, 257, 4998⟩
private def pk1_30_28_0_0_seedTab (i : ℕ) : Mass := ML150.getD i (fun _ => 0)
private theorem pk1_30_28_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_28_0_0.cutWeight 0) i k = pk1_30_28_0_0_seedTab i k := running_eq_table_fast 25 (pk1_30_28_0_0.cutWeight 0) pk1_30_28_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_28_0_0_seedLimit_eq : pk1_30_28_0_0.seedLimit = (48347231631632 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_28_0_0.cutWeight 0) pk1_30_28_0_0.history pk1_30_28_0_0_seedTab pk1_30_28_0_0_seedRun]; decide +kernel
private def pk1_30_28_0_0_pointTab (i : ℕ) : Mass := ML151.getD i (fun _ => 0)
private theorem pk1_30_28_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_28_0_0.cutWeight 2) i k = pk1_30_28_0_0_pointTab i k := running_eq_table_fast 25 (pk1_30_28_0_0.cutWeight 2) pk1_30_28_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_28_0_0_pointLimit_eq : pk1_30_28_0_0.pointLimit = 308603048064 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_28_0_0.cutWeight 2) (fun _ => pk1_30_28_0_0.initialMass) pk1_30_28_0_0_pointTab pk1_30_28_0_0_pointRun]; decide +kernel
theorem pk1_30_28_0_0_valid : pk1_30_28_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_28_0_0 W43 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_28_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_28_0_0

section Prof_pk1_30_28_16_0
def pk1_30_28_16_0 : Profile := ⟨HS114, ML252, [], [], ![0, 0, 0, 0], 0, 0, 257, 4619⟩
private def pk1_30_28_16_0_seedTab (i : ℕ) : Mass := ML253.getD i (fun _ => 0)
private theorem pk1_30_28_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_28_16_0.cutWeight 0) i k = pk1_30_28_16_0_seedTab i k := running_eq_table_fast 25 (pk1_30_28_16_0.cutWeight 0) pk1_30_28_16_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_28_16_0_seedLimit_eq : pk1_30_28_16_0.seedLimit = (48305796363998 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_28_16_0.cutWeight 0) pk1_30_28_16_0.history pk1_30_28_16_0_seedTab pk1_30_28_16_0_seedRun]; decide +kernel
private def pk1_30_28_16_0_pointTab (i : ℕ) : Mass := ML254.getD i (fun _ => 0)
private theorem pk1_30_28_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_28_16_0.cutWeight 2) i k = pk1_30_28_16_0_pointTab i k := running_eq_table_fast 25 (pk1_30_28_16_0.cutWeight 2) pk1_30_28_16_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_28_16_0_pointLimit_eq : pk1_30_28_16_0.pointLimit = 308603048064 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_28_16_0.cutWeight 2) (fun _ => pk1_30_28_16_0.initialMass) pk1_30_28_16_0_pointTab pk1_30_28_16_0_pointRun]; decide +kernel
theorem pk1_30_28_16_0_valid : pk1_30_28_16_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_28_16_0 W45 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_28_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_28_16_0

section Prof_pk1_30_28_28_0
def pk1_30_28_28_0 : Profile := ⟨HS115, ML255, [], [], ![0, 0, 0, 0], 0, 0, 257, 4619⟩
private def pk1_30_28_28_0_seedTab (i : ℕ) : Mass := ML153.getD i (fun _ => 0)
private theorem pk1_30_28_28_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_28_28_0.cutWeight 0) i k = pk1_30_28_28_0_seedTab i k := running_eq_table_fast 25 (pk1_30_28_28_0.cutWeight 0) pk1_30_28_28_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_28_28_0_seedLimit_eq : pk1_30_28_28_0.seedLimit = (47033997778618 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_28_28_0.cutWeight 0) pk1_30_28_28_0.history pk1_30_28_28_0_seedTab pk1_30_28_28_0_seedRun]; decide +kernel
private def pk1_30_28_28_0_pointTab (i : ℕ) : Mass := ML154.getD i (fun _ => 0)
private theorem pk1_30_28_28_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_28_28_0.cutWeight 2) i k = pk1_30_28_28_0_pointTab i k := running_eq_table_fast 25 (pk1_30_28_28_0.cutWeight 2) pk1_30_28_28_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_28_28_0_pointLimit_eq : pk1_30_28_28_0.pointLimit = 308603048064 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_28_28_0.cutWeight 2) (fun _ => pk1_30_28_28_0.initialMass) pk1_30_28_28_0_pointTab pk1_30_28_28_0_pointRun]; decide +kernel
theorem pk1_30_28_28_0_valid : pk1_30_28_28_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_28_28_0 W44 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_28_28_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_28_28_0

section Prof_pk1_30_30_0_0
def pk1_30_30_0_0 : Profile := ⟨HS116, ML256, [], [], ![0, 0, 0, 0], 0, 0, 257, 4998⟩
private def pk1_30_30_0_0_seedTab (i : ℕ) : Mass := ML157.getD i (fun _ => 0)
private theorem pk1_30_30_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_0_0.cutWeight 0) i k = pk1_30_30_0_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_0_0.cutWeight 0) pk1_30_30_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_0_0_seedLimit_eq : pk1_30_30_0_0.seedLimit = (45917992770572 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_0_0.cutWeight 0) pk1_30_30_0_0.history pk1_30_30_0_0_seedTab pk1_30_30_0_0_seedRun]; decide +kernel
private def pk1_30_30_0_0_pointTab (i : ℕ) : Mass := ML158.getD i (fun _ => 0)
private theorem pk1_30_30_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_0_0.cutWeight 2) i k = pk1_30_30_0_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_0_0.cutWeight 2) pk1_30_30_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_0_0_pointLimit_eq : pk1_30_30_0_0.pointLimit = 306490552224 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_0_0.cutWeight 2) (fun _ => pk1_30_30_0_0.initialMass) pk1_30_30_0_0_pointTab pk1_30_30_0_0_pointRun]; decide +kernel
theorem pk1_30_30_0_0_valid : pk1_30_30_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_0_0 W43 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_0_0

section Prof_pk1_30_30_16_0
def pk1_30_30_16_0 : Profile := ⟨HS117, ML257, [], [], ![0, 0, 0, 0], 0, 0, 257, 4619⟩
private def pk1_30_30_16_0_seedTab (i : ℕ) : Mass := ML160.getD i (fun _ => 0)
private theorem pk1_30_30_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_16_0.cutWeight 0) i k = pk1_30_30_16_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_16_0.cutWeight 0) pk1_30_30_16_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_16_0_seedLimit_eq : pk1_30_30_16_0.seedLimit = (45876557502938 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_16_0.cutWeight 0) pk1_30_30_16_0.history pk1_30_30_16_0_seedTab pk1_30_30_16_0_seedRun]; decide +kernel
private def pk1_30_30_16_0_pointTab (i : ℕ) : Mass := ML161.getD i (fun _ => 0)
private theorem pk1_30_30_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_16_0.cutWeight 2) i k = pk1_30_30_16_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_16_0.cutWeight 2) pk1_30_30_16_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_16_0_pointLimit_eq : pk1_30_30_16_0.pointLimit = 306490552224 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_16_0.cutWeight 2) (fun _ => pk1_30_30_16_0.initialMass) pk1_30_30_16_0_pointTab pk1_30_30_16_0_pointRun]; decide +kernel
theorem pk1_30_30_16_0_valid : pk1_30_30_16_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_16_0 W45 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_16_0

section Prof_pk1_30_30_28_0
def pk1_30_30_28_0 : Profile := ⟨HS118, ML258, [], [], ![0, 0, 0, 0], 0, 0, 257, 4619⟩
private def pk1_30_30_28_0_seedTab (i : ℕ) : Mass := ML166.getD i (fun _ => 0)
private theorem pk1_30_30_28_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_28_0.cutWeight 0) i k = pk1_30_30_28_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_28_0.cutWeight 0) pk1_30_30_28_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_28_0_seedLimit_eq : pk1_30_30_28_0.seedLimit = (44602551415198 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_28_0.cutWeight 0) pk1_30_30_28_0.history pk1_30_30_28_0_seedTab pk1_30_30_28_0_seedRun]; decide +kernel
private def pk1_30_30_28_0_pointTab (i : ℕ) : Mass := ML167.getD i (fun _ => 0)
private theorem pk1_30_30_28_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_28_0.cutWeight 2) i k = pk1_30_30_28_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_28_0.cutWeight 2) pk1_30_30_28_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_28_0_pointLimit_eq : pk1_30_30_28_0.pointLimit = 306490552224 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_28_0.cutWeight 2) (fun _ => pk1_30_30_28_0.initialMass) pk1_30_30_28_0_pointTab pk1_30_30_28_0_pointRun]; decide +kernel
theorem pk1_30_30_28_0_valid : pk1_30_30_28_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_28_0 W44 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_28_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_28_0

section Prof_pk1_30_30_30_0
def pk1_30_30_30_0 : Profile := ⟨HS119, ML259, [], [], ![0, 0, 0, 0], 0, 0, 257, 4619⟩
private def pk1_30_30_30_0_seedTab (i : ℕ) : Mass := ML170.getD i (fun _ => 0)
private theorem pk1_30_30_30_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_30_0.cutWeight 0) i k = pk1_30_30_30_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_30_0.cutWeight 0) pk1_30_30_30_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_30_0_seedLimit_eq : pk1_30_30_30_0.seedLimit = (43027208476126 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_30_0.cutWeight 0) pk1_30_30_30_0.history pk1_30_30_30_0_seedTab pk1_30_30_30_0_seedRun]; decide +kernel
private def pk1_30_30_30_0_pointTab (i : ℕ) : Mass := ML171.getD i (fun _ => 0)
private theorem pk1_30_30_30_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_30_0.cutWeight 2) i k = pk1_30_30_30_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_30_0.cutWeight 2) pk1_30_30_30_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_30_0_pointLimit_eq : pk1_30_30_30_0.pointLimit = 306490552224 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_30_0.cutWeight 2) (fun _ => pk1_30_30_30_0.initialMass) pk1_30_30_30_0_pointTab pk1_30_30_30_0_pointRun]; decide +kernel
theorem pk1_30_30_30_0_valid : pk1_30_30_30_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_30_0 W46 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_30_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_30_0

section Prof_pk1_30_4_4_0
def pk1_30_4_4_0 : Profile := ⟨HS120, ML260, [], [], ![0, 0, 0, 0], 0, 0, 257, 5562⟩
private def pk1_30_4_4_0_seedTab (i : ℕ) : Mass := ML175.getD i (fun _ => 0)
private theorem pk1_30_4_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_4_4_0.cutWeight 0) i k = pk1_30_4_4_0_seedTab i k := running_eq_table_fast 25 (pk1_30_4_4_0.cutWeight 0) pk1_30_4_4_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_4_4_0_seedLimit_eq : pk1_30_4_4_0.seedLimit = (49007048271218 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_4_4_0.cutWeight 0) pk1_30_4_4_0.history pk1_30_4_4_0_seedTab pk1_30_4_4_0_seedRun]; decide +kernel
private def pk1_30_4_4_0_pointTab (i : ℕ) : Mass := ML176.getD i (fun _ => 0)
private theorem pk1_30_4_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_4_4_0.cutWeight 2) i k = pk1_30_4_4_0_pointTab i k := running_eq_table_fast 25 (pk1_30_4_4_0.cutWeight 2) pk1_30_4_4_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_4_4_0_pointLimit_eq : pk1_30_4_4_0.pointLimit = 308603048064 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_4_4_0.cutWeight 2) (fun _ => pk1_30_4_4_0.initialMass) pk1_30_4_4_0_pointTab pk1_30_4_4_0_pointRun]; decide +kernel
theorem pk1_30_4_4_0_valid : pk1_30_4_4_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_4_4_0 W47 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_4_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_4_4_0

section Prof_pk1_30_8_8_0
def pk1_30_8_8_0 : Profile := ⟨HS121, ML261, [], [], ![0, 0, 0, 0], 0, 0, 257, 5562⟩
private def pk1_30_8_8_0_seedTab (i : ℕ) : Mass := ML178.getD i (fun _ => 0)
private theorem pk1_30_8_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_8_8_0.cutWeight 0) i k = pk1_30_8_8_0_seedTab i k := running_eq_table_fast 25 (pk1_30_8_8_0.cutWeight 0) pk1_30_8_8_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_8_8_0_seedLimit_eq : pk1_30_8_8_0.seedLimit = (47950169776191 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_8_8_0.cutWeight 0) pk1_30_8_8_0.history pk1_30_8_8_0_seedTab pk1_30_8_8_0_seedRun]; decide +kernel
private def pk1_30_8_8_0_pointTab (i : ℕ) : Mass := ML179.getD i (fun _ => 0)
private theorem pk1_30_8_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_8_8_0.cutWeight 2) i k = pk1_30_8_8_0_pointTab i k := running_eq_table_fast 25 (pk1_30_8_8_0.cutWeight 2) pk1_30_8_8_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_8_8_0_pointLimit_eq : pk1_30_8_8_0.pointLimit = 308603048064 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_8_8_0.cutWeight 2) (fun _ => pk1_30_8_8_0.initialMass) pk1_30_8_8_0_pointTab pk1_30_8_8_0_pointRun]; decide +kernel
theorem pk1_30_8_8_0_valid : pk1_30_8_8_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_8_8_0 W48 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_8_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_8_8_0

section Prof_pk2_12_12_0_0
def pk2_12_12_0_0 : Profile := ⟨HS122, ML262, [], [], ![0, 0, 0, 0], 0, 0, 257, 6164⟩
private def pk2_12_12_0_0_seedTab (i : ℕ) : Mass := ML263.getD i (fun _ => 0)
private theorem pk2_12_12_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_12_0_0.cutWeight 0) i k = pk2_12_12_0_0_seedTab i k := running_eq_table_fast 25 (pk2_12_12_0_0.cutWeight 0) pk2_12_12_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_12_12_0_0_seedLimit_eq : pk2_12_12_0_0.seedLimit = 1128674386 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_12_12_0_0.cutWeight 0) pk2_12_12_0_0.history pk2_12_12_0_0_seedTab pk2_12_12_0_0_seedRun]; decide +kernel
private def pk2_12_12_0_0_pointTab (i : ℕ) : Mass := ML264.getD i (fun _ => 0)
private theorem pk2_12_12_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_12_0_0.cutWeight 2) i k = pk2_12_12_0_0_pointTab i k := running_eq_table_fast 25 (pk2_12_12_0_0.cutWeight 2) pk2_12_12_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_12_12_0_0_pointLimit_eq : pk2_12_12_0_0.pointLimit = 320712335448 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_12_12_0_0.cutWeight 2) (fun _ => pk2_12_12_0_0.initialMass) pk2_12_12_0_0_pointTab pk2_12_12_0_0_pointRun]; decide +kernel
theorem pk2_12_12_0_0_valid : pk2_12_12_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_12_12_0_0 W67 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_12_12_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_12_12_0_0

section Prof_pk2_12_4_0_0
def pk2_12_4_0_0 : Profile := ⟨HS123, ML265, [], [], ![0, 0, 0, 0], 0, 0, 257, 6164⟩
private def pk2_12_4_0_0_seedTab (i : ℕ) : Mass := ML266.getD i (fun _ => 0)
private theorem pk2_12_4_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_4_0_0.cutWeight 0) i k = pk2_12_4_0_0_seedTab i k := running_eq_table_fast 25 (pk2_12_4_0_0.cutWeight 0) pk2_12_4_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_12_4_0_0_seedLimit_eq : pk2_12_4_0_0.seedLimit = 1145690858 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_12_4_0_0.cutWeight 0) pk2_12_4_0_0.history pk2_12_4_0_0_seedTab pk2_12_4_0_0_seedRun]; decide +kernel
private def pk2_12_4_0_0_pointTab (i : ℕ) : Mass := ML267.getD i (fun _ => 0)
private theorem pk2_12_4_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_4_0_0.cutWeight 2) i k = pk2_12_4_0_0_pointTab i k := running_eq_table_fast 25 (pk2_12_4_0_0.cutWeight 2) pk2_12_4_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_12_4_0_0_pointLimit_eq : pk2_12_4_0_0.pointLimit = 320712335448 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_12_4_0_0.cutWeight 2) (fun _ => pk2_12_4_0_0.initialMass) pk2_12_4_0_0_pointTab pk2_12_4_0_0_pointRun]; decide +kernel
theorem pk2_12_4_0_0_valid : pk2_12_4_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_12_4_0_0 W68 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_12_4_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_12_4_0_0

section Prof_pk2_20_20_0_0
def pk2_20_20_0_0 : Profile := ⟨HS124, ML268, [], [], ![0, 0, 0, 0], 0, 0, 257, 4998⟩
private def pk2_20_20_0_0_seedTab (i : ℕ) : Mass := ML269.getD i (fun _ => 0)
private theorem pk2_20_20_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_20_0_0.cutWeight 0) i k = pk2_20_20_0_0_seedTab i k := running_eq_table_fast 25 (pk2_20_20_0_0.cutWeight 0) pk2_20_20_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_20_20_0_0_seedLimit_eq : pk2_20_20_0_0.seedLimit = (59992417817630 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_20_20_0_0.cutWeight 0) pk2_20_20_0_0.history pk2_20_20_0_0_seedTab pk2_20_20_0_0_seedRun]; decide +kernel
private def pk2_20_20_0_0_pointTab (i : ℕ) : Mass := ML270.getD i (fun _ => 0)
private theorem pk2_20_20_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_20_0_0.cutWeight 2) i k = pk2_20_20_0_0_pointTab i k := running_eq_table_fast 25 (pk2_20_20_0_0.cutWeight 2) pk2_20_20_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_20_20_0_0_pointLimit_eq : pk2_20_20_0_0.pointLimit = 306490552224 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_20_20_0_0.cutWeight 2) (fun _ => pk2_20_20_0_0.initialMass) pk2_20_20_0_0_pointTab pk2_20_20_0_0_pointRun]; decide +kernel
theorem pk2_20_20_0_0_valid : pk2_20_20_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_20_20_0_0 W54 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_20_20_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_20_20_0_0

section Prof_pk2_20_20_20_0
def pk2_20_20_20_0 : Profile := ⟨HS125, ML271, [], [], ![0, 0, 0, 0], 0, 0, 257, 4619⟩
private def pk2_20_20_20_0_seedTab (i : ℕ) : Mass := ML272.getD i (fun _ => 0)
private theorem pk2_20_20_20_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_20_20_0.cutWeight 0) i k = pk2_20_20_20_0_seedTab i k := running_eq_table_fast 25 (pk2_20_20_20_0.cutWeight 0) pk2_20_20_20_0_seedTab (by decide) (by decide +kernel)
theorem pk2_20_20_20_0_seedLimit_eq : pk2_20_20_20_0.seedLimit = (59651255876856 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_20_20_20_0.cutWeight 0) pk2_20_20_20_0.history pk2_20_20_20_0_seedTab pk2_20_20_20_0_seedRun]; decide +kernel
private def pk2_20_20_20_0_pointTab (i : ℕ) : Mass := ML273.getD i (fun _ => 0)
private theorem pk2_20_20_20_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_20_20_0.cutWeight 2) i k = pk2_20_20_20_0_pointTab i k := running_eq_table_fast 25 (pk2_20_20_20_0.cutWeight 2) pk2_20_20_20_0_pointTab (by decide) (by decide +kernel)
theorem pk2_20_20_20_0_pointLimit_eq : pk2_20_20_20_0.pointLimit = 306490552224 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_20_20_20_0.cutWeight 2) (fun _ => pk2_20_20_20_0.initialMass) pk2_20_20_20_0_pointTab pk2_20_20_20_0_pointRun]; decide +kernel
theorem pk2_20_20_20_0_valid : pk2_20_20_20_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_20_20_20_0 W55 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_20_20_20_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_20_20_20_0

section Prof_pk2_28_12_0_0
def pk2_28_12_0_0 : Profile := ⟨HS126, ML274, [], [], ![0, 0, 0, 0], 0, 0, 257, 5562⟩
private def pk2_28_12_0_0_seedTab (i : ℕ) : Mass := ML275.getD i (fun _ => 0)
private theorem pk2_28_12_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_12_0_0.cutWeight 0) i k = pk2_28_12_0_0_seedTab i k := running_eq_table_fast 25 (pk2_28_12_0_0.cutWeight 0) pk2_28_12_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_12_0_0_seedLimit_eq : pk2_28_12_0_0.seedLimit = (57871654075702 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_12_0_0.cutWeight 0) pk2_28_12_0_0.history pk2_28_12_0_0_seedTab pk2_28_12_0_0_seedRun]; decide +kernel
private def pk2_28_12_0_0_pointTab (i : ℕ) : Mass := ML276.getD i (fun _ => 0)
private theorem pk2_28_12_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_12_0_0.cutWeight 2) i k = pk2_28_12_0_0_pointTab i k := running_eq_table_fast 25 (pk2_28_12_0_0.cutWeight 2) pk2_28_12_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_12_0_0_pointLimit_eq : pk2_28_12_0_0.pointLimit = 306490552224 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_12_0_0.cutWeight 2) (fun _ => pk2_28_12_0_0.initialMass) pk2_28_12_0_0_pointTab pk2_28_12_0_0_pointRun]; decide +kernel
theorem pk2_28_12_0_0_valid : pk2_28_12_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_28_12_0_0 W60 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_28_12_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_28_12_0_0

section Prof_pk2_29_29_0_0
def pk2_29_29_0_0 : Profile := ⟨HS127, ML277, [], [], ![0, 0, 0, 0], 0, 0, 257, 4998⟩
private def pk2_29_29_0_0_seedTab (i : ℕ) : Mass := ML278.getD i (fun _ => 0)
private theorem pk2_29_29_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_0_0.cutWeight 0) i k = pk2_29_29_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_0_0.cutWeight 0) pk2_29_29_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_0_0_seedLimit_eq : pk2_29_29_0_0.seedLimit = (57042684321454 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_0_0.cutWeight 0) pk2_29_29_0_0.history pk2_29_29_0_0_seedTab pk2_29_29_0_0_seedRun]; decide +kernel
private def pk2_29_29_0_0_pointTab (i : ℕ) : Mass := ML279.getD i (fun _ => 0)
private theorem pk2_29_29_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_0_0.cutWeight 2) i k = pk2_29_29_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_0_0.cutWeight 2) pk2_29_29_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_0_0_pointLimit_eq : pk2_29_29_0_0.pointLimit = 286923746784 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_0_0.cutWeight 2) (fun _ => pk2_29_29_0_0.initialMass) pk2_29_29_0_0_pointTab pk2_29_29_0_0_pointRun]; decide +kernel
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
def pk2_29_29_16_0 : Profile := ⟨HS128, ML280, [], [], ![0, 0, 0, 0], 0, 0, 257, 4619⟩
private def pk2_29_29_16_0_seedTab (i : ℕ) : Mass := ML281.getD i (fun _ => 0)
private theorem pk2_29_29_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_16_0.cutWeight 0) i k = pk2_29_29_16_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_16_0.cutWeight 0) pk2_29_29_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_16_0_seedLimit_eq : pk2_29_29_16_0.seedLimit = (57001249053820 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_16_0.cutWeight 0) pk2_29_29_16_0.history pk2_29_29_16_0_seedTab pk2_29_29_16_0_seedRun]; decide +kernel
private def pk2_29_29_16_0_pointTab (i : ℕ) : Mass := ML282.getD i (fun _ => 0)
private theorem pk2_29_29_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_16_0.cutWeight 2) i k = pk2_29_29_16_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_16_0.cutWeight 2) pk2_29_29_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_16_0_pointLimit_eq : pk2_29_29_16_0.pointLimit = 286923746784 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_16_0.cutWeight 2) (fun _ => pk2_29_29_16_0.initialMass) pk2_29_29_16_0_pointTab pk2_29_29_16_0_pointRun]; decide +kernel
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
def pk2_29_29_29_0 : Profile := ⟨HS129, ML283, [], [], ![0, 0, 0, 0], 0, 0, 257, 4619⟩
private def pk2_29_29_29_0_seedTab (i : ℕ) : Mass := ML284.getD i (fun _ => 0)
private theorem pk2_29_29_29_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_29_0.cutWeight 0) i k = pk2_29_29_29_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_29_0.cutWeight 0) pk2_29_29_29_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_29_0_seedLimit_eq : pk2_29_29_29_0.seedLimit = (55672021707114 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_29_0.cutWeight 0) pk2_29_29_29_0.history pk2_29_29_29_0_seedTab pk2_29_29_29_0_seedRun]; decide +kernel
private def pk2_29_29_29_0_pointTab (i : ℕ) : Mass := ML285.getD i (fun _ => 0)
private theorem pk2_29_29_29_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_29_0.cutWeight 2) i k = pk2_29_29_29_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_29_0.cutWeight 2) pk2_29_29_29_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_29_0_pointLimit_eq : pk2_29_29_29_0.pointLimit = 282923488704 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_29_0.cutWeight 2) (fun _ => pk2_29_29_29_0.initialMass) pk2_29_29_29_0_pointTab pk2_29_29_29_0_pointRun]; decide +kernel
theorem pk2_29_29_29_0_valid : pk2_29_29_29_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_29_0 W31 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_29_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_29_0

section Prof_pk2_29_4_0_0
def pk2_29_4_0_0 : Profile := ⟨HS130, ML286, [], [], ![0, 0, 0, 0], 0, 0, 257, 5562⟩
private def pk2_29_4_0_0_seedTab (i : ℕ) : Mass := ML287.getD i (fun _ => 0)
private theorem pk2_29_4_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_4_0_0.cutWeight 0) i k = pk2_29_4_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_4_0_0.cutWeight 0) pk2_29_4_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_4_0_0_seedLimit_eq : pk2_29_4_0_0.seedLimit = (58386516178886 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_4_0_0.cutWeight 0) pk2_29_4_0_0.history pk2_29_4_0_0_seedTab pk2_29_4_0_0_seedRun]; decide +kernel
private def pk2_29_4_0_0_pointTab (i : ℕ) : Mass := ML288.getD i (fun _ => 0)
private theorem pk2_29_4_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_4_0_0.cutWeight 2) i k = pk2_29_4_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_4_0_0.cutWeight 2) pk2_29_4_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_4_0_0_pointLimit_eq : pk2_29_4_0_0.pointLimit = 296767078464 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_4_0_0.cutWeight 2) (fun _ => pk2_29_4_0_0.initialMass) pk2_29_4_0_0_pointTab pk2_29_4_0_0_pointRun]; decide +kernel
theorem pk2_29_4_0_0_valid : pk2_29_4_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_29_4_0_0 W34 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_4_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_4_0_0

section Prof_pk2_29_5_1_0
def pk2_29_5_1_0 : Profile := ⟨HS131, ML289, [], [], ![0, 0, 0, 0], 0, 0, 257, 5562⟩
private def pk2_29_5_1_0_seedTab (i : ℕ) : Mass := ML287.getD i (fun _ => 0)
private theorem pk2_29_5_1_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_5_1_0.cutWeight 0) i k = pk2_29_5_1_0_seedTab i k := running_eq_table_fast 25 (pk2_29_5_1_0.cutWeight 0) pk2_29_5_1_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_5_1_0_seedLimit_eq : pk2_29_5_1_0.seedLimit = (57871155274982 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_5_1_0.cutWeight 0) pk2_29_5_1_0.history pk2_29_5_1_0_seedTab pk2_29_5_1_0_seedRun]; decide +kernel
private def pk2_29_5_1_0_pointTab (i : ℕ) : Mass := ML288.getD i (fun _ => 0)
private theorem pk2_29_5_1_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_5_1_0.cutWeight 2) i k = pk2_29_5_1_0_pointTab i k := running_eq_table_fast 25 (pk2_29_5_1_0.cutWeight 2) pk2_29_5_1_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_5_1_0_pointLimit_eq : pk2_29_5_1_0.pointLimit = 282923488704 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_5_1_0.cutWeight 2) (fun _ => pk2_29_5_1_0.initialMass) pk2_29_5_1_0_pointTab pk2_29_5_1_0_pointRun]; decide +kernel
theorem pk2_29_5_1_0_valid : pk2_29_5_1_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_29_5_1_0 W34 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_5_1_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_5_1_0

end
end Koala6978.Band78A1.WideProfiles
