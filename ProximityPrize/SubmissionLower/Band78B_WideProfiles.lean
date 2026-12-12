import ProximityPrize.SubmissionLower.Band78B_WideShrink

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

namespace Koala6978.Band78B.WideProfiles
noncomputable section

open _root_.Lower6960 _root_.Research6969 Research6966
open K1_14 (Shape)
open P1_7_4 (Mass)
open Koala6978.Band78B.WideShrink
  (Profile weightedBill_eq_of_table running_eq_table_fast history_step_of_fast)

private abbrev HS0 : Fin 5 → Shape := ![⟨334,465,105,9130⟩,⟨390,542,122,10768⟩,⟨516,718,162,14404⟩,⟨952,1327,299,26804⟩,⟨2868,3997,899,78168⟩]
private abbrev M0 : Mass := ![17704, 221558, 1025588, 5504405]
private abbrev M1 : Mass := ![9751, 167460, 755524, 5276320]
private abbrev M2 : Mass := ![9751, 167460, 755524, 4861752]
private abbrev M3 : Mass := ![9246, 162105, 755524, 4861752]
private abbrev M4 : Mass := ![3288, 52244, 337665, 2001987]
private abbrev M5 : Mass := ![2807, 50072, 328765, 2001987]
private abbrev M6 : Mass := ![2208, 32584, 282635, 1320201]
private abbrev M7 : Mass := ![1767, 27971, 242755, 1320201]
private abbrev M8 : Mass := ![1340, 26835, 235392, 1320201]
private abbrev M9 : Mass := ![1227, 20802, 165072, 1050916]
private abbrev M10 : Mass := ![1227, 20802, 165072, 947784]
private abbrev M11 : Mass := ![769, 11873, 107074, 493194]
private abbrev M12 : Mass := ![528, 9126, 78121, 493194]
private abbrev M13 : Mass := ![401, 9126, 78121, 493194]
private abbrev M14 : Mass := ![298, 9126, 78121, 493194]
private abbrev M15 : Mass := ![298, (319242684 / 52441 : ℚ), 52675, 363838]
private abbrev M16 : Mass := ![(1568873 / 5776 : ℚ), (319242684 / 52441 : ℚ), 52675, 363838]
private def ML0 : List Mass := [M0,M1,M2,M3,M4,M5,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M14,M15,M16]
private abbrev M17 : Mass := ![0, 0, 0, 0]
private abbrev M18 : Mass := ![10768, 420, 122, 0]
private abbrev M19 : Mass := ![21536, 840, 244, 0]
private abbrev M20 : Mass := ![28808, 1112, 324, 0]
private abbrev M21 : Mass := ![43212, 1668, 486, 0]
private abbrev M22 : Mass := ![53608, 2056, 598, 0]
private abbrev M23 : Mass := ![78168, 3098, 899, 0]
private abbrev M24 : Mass := ![234504, 9294, 2697, 0]
private abbrev M25 : Mass := ![259000, 9294, 2697, 0]
private def ML1 : List Mass := [M17,M18,M18,M19,M19,M19,M19,M19,M19,M19,M20,M20,M20,M20,M20,M21,M21,M21,M21,M21,M22,M22,M23,M24,M24,M25]
private abbrev M26 : Mass := ![0, 0, 10768, 542]
private abbrev M27 : Mass := ![0, 0, 21536, 1084]
private abbrev M28 : Mass := ![0, 0, 28808, 1436]
private abbrev M29 : Mass := ![0, 0, 43212, 2154]
private abbrev M30 : Mass := ![0, 0, 53608, 2654]
private abbrev M31 : Mass := ![0, 0, 78168, 3997]
private abbrev M32 : Mass := ![0, 0, 234504, 11991]
private abbrev M33 : Mass := ![0, 0, 259000, 11991]
private def ML2 : List Mass := [M17,M26,M26,M27,M27,M27,M27,M27,M27,M27,M28,M28,M28,M28,M28,M29,M29,M29,M29,M29,M30,M30,M31,M32,M32,M33]
private abbrev W0 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,some 1,none,some 0,some 0,some 2,some 1,some 0,some 0,some 2,none,none,none,none,none,some 0,some 0,some 2,none,some 0,some 0,some 3,some 3,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 6,some 5,none,none,none,none,none,none,none,none,some 1,some 1,some 13,none,some 2,none,none,none,some 4,none,none,none,none,some 14,some 79,some 73,some 15,none,none,none]
private abbrev HS1 : Fin 5 → Shape := ![⟨334,465,105,9130⟩,⟨390,542,122,10768⟩,⟨516,718,162,8440⟩,⟨952,1327,299,15758⟩,⟨2868,3997,899,78168⟩]
private abbrev M34 : Mass := ![2208, 22239, 192937, 775805]
private abbrev M35 : Mass := ![1767, 19694, 170948, 775805]
private abbrev M36 : Mass := ![1340, 19694, 170948, 775805]
private abbrev M37 : Mass := ![1227, 15085, 140113, 760226]
private abbrev M38 : Mass := ![1227, 15085, 140113, 676507]
private abbrev M39 : Mass := ![769, 8256, 86402, 349788]
private abbrev M40 : Mass := ![528, 6761, 61286, 346355]
private abbrev M41 : Mass := ![401, 6761, 61286, 346355]
private abbrev M42 : Mass := ![298, 6761, 61286, 346355]
private abbrev M43 : Mass := ![298, (319242684 / 52441 : ℚ), 52675, 346355]
private abbrev M44 : Mass := ![(1568873 / 5776 : ℚ), (319242684 / 52441 : ℚ), 52675, 346355]
private def ML3 : List Mass := [M0,M1,M2,M3,M4,M5,M34,M35,M35,M36,M37,M37,M37,M38,M38,M38,M38,M39,M39,M39,M40,M41,M42,M43,M44]
private abbrev M45 : Mass := ![21536, 1112, 324, 0]
private abbrev M46 : Mass := ![25320, 1668, 486, 0]
private abbrev M47 : Mass := ![31516, 2056, 598, 0]
private def ML4 : List Mass := [M17,M18,M18,M19,M19,M19,M19,M19,M19,M19,M45,M45,M45,M45,M45,M46,M46,M46,M46,M46,M47,M47,M23,M24,M24,M25]
private abbrev M48 : Mass := ![0, 0, 21536, 1436]
private abbrev M49 : Mass := ![0, 0, 25320, 2154]
private abbrev M50 : Mass := ![0, 0, 31516, 2654]
private def ML5 : List Mass := [M17,M26,M26,M27,M27,M27,M27,M27,M27,M27,M48,M48,M48,M48,M48,M49,M49,M49,M49,M49,M50,M50,M31,M32,M32,M33]
private abbrev W1 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,some 1,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,none,none,none,some 0,some 0,some 4,some 4,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 7,some 6,none,none,none,none,none,none,none,none,some 1,some 1,some 14,some 14,some 2,none,none,none,some 4,none,none,none,none,some 14,some 79,none,some 15,none,none,none]
private abbrev HS2 : Fin 5 → Shape := ![⟨334,465,105,7702⟩,⟨390,542,122,10768⟩,⟨516,718,162,8440⟩,⟨952,1327,299,15758⟩,⟨2868,3997,899,78168⟩]
private abbrev M51 : Mass := ![17704, 215846, 994172, 5208809]
private abbrev M52 : Mass := ![9751, 167460, 755524, 5208809]
private def ML6 : List Mass := [M51,M52,M2,M3,M4,M5,M34,M35,M35,M36,M37,M37,M37,M38,M38,M38,M38,M39,M39,M39,M40,M41,M42,M43,M44]
private abbrev W2 : List (Option ℕ) := [some 0,some 0,some 0,none,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,some 1,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,none,none,none,some 0,some 0,some 4,some 4,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 7,some 6,none,none,none,none,none,none,none,none,some 1,some 1,some 14,some 14,some 2,none,none,none,some 4,none,none,none,none,some 14,some 79,none,some 15,none,none,none]
private abbrev HS3 : Fin 5 → Shape := ![⟨334,465,105,5354⟩,⟨390,542,122,10768⟩,⟨516,718,162,8440⟩,⟨952,1327,299,15758⟩,⟨2868,3997,899,78168⟩]
private abbrev M53 : Mass := ![17704, 207366, 947532, 4769969]
private abbrev M54 : Mass := ![9751, 167460, 755524, 4769969]
private abbrev M55 : Mass := ![9246, 162105, 755524, 4769969]
private def ML7 : List Mass := [M53,M54,M54,M55,M4,M5,M34,M35,M35,M36,M37,M37,M37,M38,M38,M38,M38,M39,M39,M39,M40,M41,M42,M43,M44]
private abbrev W3 : List (Option ℕ) := [some 0,some 0,some 0,none,none,none,none,none,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,some 1,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,none,none,none,some 0,some 0,some 4,some 4,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 7,some 6,none,none,none,none,none,none,none,none,some 1,some 1,some 14,some 14,some 2,none,none,none,some 4,none,none,none,none,some 14,some 79,none,some 15,none,none,none]
private abbrev HS4 : Fin 5 → Shape := ![⟨334,465,105,9130⟩,⟨390,542,122,10768⟩,⟨516,718,162,14404⟩,⟨952,1327,299,26804⟩,⟨2868,3997,899,66182⟩]
private abbrev M56 : Mass := ![298, (288750300 / 52441 : ℚ), 49442, 325521]
private abbrev M57 : Mass := ![(1568873 / 5776 : ℚ), (288750300 / 52441 : ℚ), 49442, 325521]
private def ML8 : List Mass := [M0,M1,M2,M3,M4,M5,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M14,M56,M57]
private abbrev M58 : Mass := ![66182, 3098, 899, 0]
private abbrev M59 : Mass := ![198546, 9294, 2697, 0]
private def ML9 : List Mass := [M17,M18,M18,M19,M19,M19,M19,M19,M19,M19,M20,M20,M20,M20,M20,M21,M21,M21,M21,M21,M22,M22,M58,M59,M59,M25]
private abbrev M60 : Mass := ![0, 0, 66182, 3997]
private abbrev M61 : Mass := ![0, 0, 198546, 11991]
private def ML10 : List Mass := [M17,M26,M26,M27,M27,M27,M27,M27,M27,M27,M28,M28,M28,M28,M28,M29,M29,M29,M29,M29,M30,M30,M60,M61,M61,M33]
private abbrev W4 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,some 1,none,some 0,some 0,some 2,some 1,some 0,some 0,some 2,none,none,none,none,none,some 0,some 0,some 2,none,some 0,some 0,some 3,some 3,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 6,some 5,none,none,none,none,none,none,none,none,some 1,some 1,some 13,none,some 2,none,none,none,some 4,none,none,none,none,some 14,some 82,some 78,some 15,none,none,none]
private abbrev HS5 : Fin 5 → Shape := ![⟨334,465,105,9130⟩,⟨390,542,122,10768⟩,⟨516,718,162,14404⟩,⟨952,1327,299,26804⟩,⟨2868,3997,899,54254⟩]
private abbrev M62 : Mass := ![298, 8881, 78121, 493194]
private abbrev M63 : Mass := ![298, (258405468 / 52441 : ℚ), 45949, 283791]
private abbrev M64 : Mass := ![(1568873 / 5776 : ℚ), (258405468 / 52441 : ℚ), 45949, 283791]
private def ML11 : List Mass := [M0,M1,M2,M3,M4,M5,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M62,M63,M64]
private abbrev M65 : Mass := ![54254, 3098, 899, 0]
private abbrev M66 : Mass := ![162762, 9294, 2697, 0]
private def ML12 : List Mass := [M17,M18,M18,M19,M19,M19,M19,M19,M19,M19,M20,M20,M20,M20,M20,M21,M21,M21,M21,M21,M22,M22,M65,M66,M66,M25]
private abbrev M67 : Mass := ![0, 0, 54254, 3997]
private abbrev M68 : Mass := ![0, 0, 162762, 11991]
private def ML13 : List Mass := [M17,M26,M26,M27,M27,M27,M27,M27,M27,M27,M28,M28,M28,M28,M28,M29,M29,M29,M29,M29,M30,M30,M67,M68,M68,M33]
private abbrev W5 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,some 1,none,some 0,some 0,some 2,some 1,some 0,some 0,some 2,none,none,none,none,none,some 0,some 0,some 2,none,some 0,some 0,some 3,some 3,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 6,some 5,none,none,none,none,none,none,none,none,some 1,some 1,some 13,none,some 2,none,none,none,some 4,some 5,none,none,none,some 14,some 85,some 83,some 15,none,none,none]
private abbrev HS6 : Fin 5 → Shape := ![⟨334,465,105,9130⟩,⟨390,542,122,10768⟩,⟨516,718,162,14404⟩,⟨952,1327,299,26804⟩,⟨2868,3997,899,46364⟩]
private abbrev M69 : Mass := ![298, 8553, 78121, 493194]
private abbrev M70 : Mass := ![298, (238333308 / 52441 : ℚ), 43478, 257280]
private abbrev M71 : Mass := ![(1568873 / 5776 : ℚ), (238333308 / 52441 : ℚ), 43478, 257280]
private def ML14 : List Mass := [M0,M1,M2,M3,M4,M5,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M69,M70,M71]
private abbrev M72 : Mass := ![53608, 3098, 899, 0]
private abbrev M73 : Mass := ![139092, 9294, 2697, 0]
private abbrev M74 : Mass := ![153312, 9294, 2697, 0]
private def ML15 : List Mass := [M17,M18,M18,M19,M19,M19,M19,M19,M19,M19,M20,M20,M20,M20,M20,M21,M21,M21,M21,M21,M22,M22,M72,M73,M74,M25]
private abbrev M75 : Mass := ![0, 0, 53608, 3997]
private abbrev M76 : Mass := ![0, 0, 139092, 11991]
private abbrev M77 : Mass := ![0, 0, 153312, 11991]
private def ML16 : List Mass := [M17,M26,M26,M27,M27,M27,M27,M27,M27,M27,M28,M28,M28,M28,M28,M29,M29,M29,M29,M29,M30,M30,M75,M76,M77,M33]
private abbrev W6 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,some 1,none,some 0,some 0,some 2,some 1,some 0,some 0,some 2,none,none,none,none,none,some 0,some 0,some 2,none,some 0,some 0,some 3,some 3,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 6,some 5,none,none,none,none,none,none,none,none,some 1,some 1,some 13,none,some 2,none,none,none,some 4,some 5,none,none,none,some 14,some 87,some 87,some 15,none,none,none]
private abbrev HS7 : Fin 5 → Shape := ![⟨334,465,105,7702⟩,⟨390,542,122,10768⟩,⟨516,718,162,14404⟩,⟨952,1327,299,26804⟩,⟨2868,3997,899,66182⟩]
private def ML17 : List Mass := [M51,M52,M2,M3,M4,M5,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M14,M56,M57]
private abbrev W7 : List (Option ℕ) := [some 0,some 0,some 0,none,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,some 1,none,some 0,some 0,some 2,some 1,some 0,some 0,some 2,none,none,none,none,none,some 0,some 0,some 2,none,some 0,some 0,some 3,some 3,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 6,some 5,none,none,none,none,none,none,none,none,some 1,some 1,some 13,none,some 2,none,none,none,some 4,none,none,none,none,some 14,some 82,some 78,some 15,none,none,none]
private abbrev HS8 : Fin 5 → Shape := ![⟨334,465,105,7702⟩,⟨390,542,122,10768⟩,⟨516,718,162,14404⟩,⟨952,1327,299,26804⟩,⟨2868,3997,899,54254⟩]
private def ML18 : List Mass := [M51,M52,M2,M3,M4,M5,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M62,M63,M64]
private abbrev W8 : List (Option ℕ) := [some 0,some 0,some 0,none,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,some 1,none,some 0,some 0,some 2,some 1,some 0,some 0,some 2,none,none,none,none,none,some 0,some 0,some 2,none,some 0,some 0,some 3,some 3,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 6,some 5,none,none,none,none,none,none,none,none,some 1,some 1,some 13,none,some 2,none,none,none,some 4,some 5,none,none,none,some 14,some 85,some 83,some 15,none,none,none]
private abbrev HS9 : Fin 5 → Shape := ![⟨334,465,105,7702⟩,⟨390,542,122,10768⟩,⟨516,718,162,14404⟩,⟨952,1327,299,26804⟩,⟨2868,3997,899,46364⟩]
private def ML19 : List Mass := [M51,M52,M2,M3,M4,M5,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M69,M70,M71]
private abbrev W9 : List (Option ℕ) := [some 0,some 0,some 0,none,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,some 1,none,some 0,some 0,some 2,some 1,some 0,some 0,some 2,none,none,none,none,none,some 0,some 0,some 2,none,some 0,some 0,some 3,some 3,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 6,some 5,none,none,none,none,none,none,none,none,some 1,some 1,some 13,none,some 2,none,none,none,some 4,some 5,none,none,none,some 14,some 87,some 87,some 15,none,none,none]
private abbrev HS10 : Fin 5 → Shape := ![⟨334,465,105,6288⟩,⟨390,542,122,10768⟩,⟨516,718,162,14404⟩,⟨952,1327,299,26804⟩,⟨2868,3997,899,54254⟩]
private abbrev M78 : Mass := ![17704, 210190, 963064, 4916111]
private abbrev M79 : Mass := ![9751, 167460, 755524, 4916111]
private def ML20 : List Mass := [M78,M79,M2,M3,M4,M5,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M62,M63,M64]
private abbrev HS11 : Fin 5 → Shape := ![⟨334,465,105,6288⟩,⟨390,542,122,10768⟩,⟨516,718,162,14404⟩,⟨952,1327,299,26804⟩,⟨2868,3997,899,46364⟩]
private def ML21 : List Mass := [M78,M79,M2,M3,M4,M5,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M69,M70,M71]
private abbrev HS12 : Fin 5 → Shape := ![⟨334,465,105,5354⟩,⟨390,542,122,10768⟩,⟨516,718,162,14404⟩,⟨952,1327,299,26804⟩,⟨2868,3997,899,46364⟩]
private def ML22 : List Mass := [M53,M54,M54,M55,M4,M5,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M69,M70,M71]
private abbrev W10 : List (Option ℕ) := [some 0,some 0,some 0,none,none,none,none,none,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,some 1,none,some 0,some 0,some 2,some 1,some 0,some 0,some 2,none,none,none,none,none,some 0,some 0,some 2,none,some 0,some 0,some 3,some 3,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 6,some 5,none,none,none,none,none,none,none,none,some 1,some 1,some 13,none,some 2,none,none,none,some 4,some 5,none,none,none,some 14,some 87,some 87,some 15,none,none,none]
private abbrev HS13 : Fin 5 → Shape := ![⟨334,465,105,5354⟩,⟨390,542,122,10768⟩,⟨516,718,162,14404⟩,⟨952,1327,299,26804⟩,⟨2868,3997,899,54254⟩]
private def ML23 : List Mass := [M53,M54,M54,M55,M4,M5,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M62,M63,M64]
private abbrev W11 : List (Option ℕ) := [some 0,some 0,some 0,none,none,none,none,none,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,some 1,none,some 0,some 0,some 2,some 1,some 0,some 0,some 2,none,none,none,none,none,some 0,some 0,some 2,none,some 0,some 0,some 3,some 3,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 6,some 5,none,none,none,none,none,none,none,none,some 1,some 1,some 13,none,some 2,none,none,none,some 4,some 5,none,none,none,some 14,some 85,some 83,some 15,none,none,none]
private abbrev HS14 : Fin 5 → Shape := ![⟨334,465,105,6288⟩,⟨390,542,122,10768⟩,⟨516,718,162,14404⟩,⟨952,1327,299,26804⟩,⟨2868,3997,899,66182⟩]
private def ML24 : List Mass := [M78,M79,M2,M3,M4,M5,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M14,M56,M57]
private abbrev HS15 : Fin 5 → Shape := ![⟨334,465,105,5354⟩,⟨390,542,122,10768⟩,⟨516,718,162,14404⟩,⟨952,1327,299,26804⟩,⟨2868,3997,899,66182⟩]
private def ML25 : List Mass := [M53,M54,M54,M55,M4,M5,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M14,M56,M57]
private abbrev W12 : List (Option ℕ) := [some 0,some 0,some 0,none,none,none,none,none,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,some 1,none,some 0,some 0,some 2,some 1,some 0,some 0,some 2,none,none,none,none,none,some 0,some 0,some 2,none,some 0,some 0,some 3,some 3,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 6,some 5,none,none,none,none,none,none,none,none,some 1,some 1,some 13,none,some 2,none,none,none,some 4,none,none,none,none,some 14,some 82,some 78,some 15,none,none,none]
private abbrev HS16 : Fin 5 → Shape := ![⟨334,465,105,9130⟩,⟨390,542,122,9080⟩,⟨516,718,162,14404⟩,⟨952,1327,299,26804⟩,⟨2868,3997,899,54254⟩]
private abbrev M80 : Mass := ![9751, 150580, 713440, 4449200]
private abbrev M81 : Mass := ![9751, 150580, 713440, 4099620]
private abbrev M82 : Mass := ![9246, 145976, 713440, 4099620]
private abbrev M83 : Mass := ![3288, 46523, 319550, 1688154]
private abbrev M84 : Mass := ![2807, 45196, 319550, 1688154]
private def ML26 : List Mass := [M0,M80,M81,M82,M83,M84,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M62,M63,M64]
private abbrev M85 : Mass := ![9080, 420, 122, 0]
private abbrev M86 : Mass := ![18160, 840, 244, 0]
private def ML27 : List Mass := [M17,M85,M85,M86,M86,M86,M86,M86,M86,M86,M20,M20,M20,M20,M20,M21,M21,M21,M21,M21,M22,M22,M65,M66,M66,M25]
private abbrev M87 : Mass := ![0, 0, 9080, 542]
private abbrev M88 : Mass := ![0, 0, 18160, 1084]
private def ML28 : List Mass := [M17,M87,M87,M88,M88,M88,M88,M88,M88,M88,M28,M28,M28,M28,M28,M29,M29,M29,M29,M29,M30,M30,M67,M68,M68,M33]
private abbrev W13 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,none,none,some 0,some 0,some 2,some 1,some 0,some 0,some 2,none,none,none,none,none,some 0,some 0,some 2,none,some 0,some 0,some 3,some 3,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 6,some 5,none,none,none,none,none,none,none,none,some 1,some 1,some 13,none,some 2,none,none,none,some 4,some 5,none,none,none,some 14,some 85,some 83,some 15,none,none,none]
private abbrev HS17 : Fin 5 → Shape := ![⟨334,465,105,9130⟩,⟨390,542,122,7424⟩,⟨516,718,162,14404⟩,⟨952,1327,299,26804⟩,⟨2868,3997,899,54254⟩]
private abbrev M89 : Mass := ![9751, 134020, 713440, 3841600]
private abbrev M90 : Mass := ![9751, 134020, 713440, 3351936]
private abbrev M91 : Mass := ![9246, 130152, 713440, 3351936]
private abbrev M92 : Mass := ![3288, 40911, 319550, 1380271]
private abbrev M93 : Mass := ![2807, 40412, 319550, 1380271]
private def ML29 : List Mass := [M0,M89,M90,M91,M92,M93,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M62,M63,M64]
private abbrev M94 : Mass := ![7424, 420, 122, 0]
private abbrev M95 : Mass := ![14848, 840, 244, 0]
private def ML30 : List Mass := [M17,M94,M94,M95,M95,M95,M95,M95,M95,M95,M20,M20,M20,M20,M20,M21,M21,M21,M21,M21,M22,M22,M65,M66,M66,M25]
private abbrev M96 : Mass := ![0, 0, 7424, 542]
private abbrev M97 : Mass := ![0, 0, 14848, 1084]
private def ML31 : List Mass := [M17,M96,M96,M97,M97,M97,M97,M97,M97,M97,M28,M28,M28,M28,M28,M29,M29,M29,M29,M29,M30,M30,M67,M68,M68,M33]
private abbrev HS18 : Fin 5 → Shape := ![⟨334,465,105,9130⟩,⟨390,542,122,6328⟩,⟨516,718,162,14404⟩,⟨952,1327,299,26804⟩,⟨2868,3997,899,54254⟩]
private abbrev M98 : Mass := ![9751, 123060, 713440, 3841600]
private abbrev M99 : Mass := ![9751, 123060, 713440, 3261636]
private abbrev M100 : Mass := ![9246, 119679, 713440, 3261636]
private abbrev M101 : Mass := ![3288, 37197, 319550, 1350244]
private abbrev M102 : Mass := ![2807, 37197, 319550, 1350244]
private def ML32 : List Mass := [M0,M98,M99,M100,M101,M102,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M62,M63,M64]
private abbrev M103 : Mass := ![6328, 420, 122, 0]
private abbrev M104 : Mass := ![12656, 840, 244, 0]
private abbrev M105 : Mass := ![14404, 840, 244, 0]
private def ML33 : List Mass := [M17,M103,M103,M104,M104,M104,M105,M105,M105,M105,M20,M20,M20,M20,M20,M21,M21,M21,M21,M21,M22,M22,M65,M66,M66,M25]
private abbrev M106 : Mass := ![0, 0, 6328, 542]
private abbrev M107 : Mass := ![0, 0, 12656, 1084]
private abbrev M108 : Mass := ![0, 0, 14404, 1084]
private def ML34 : List Mass := [M17,M106,M106,M107,M107,M107,M108,M108,M108,M108,M28,M28,M28,M28,M28,M29,M29,M29,M29,M29,M30,M30,M67,M68,M68,M33]
private abbrev W14 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,none,none,none,some 0,some 0,some 2,some 1,some 0,some 0,some 2,none,none,none,none,none,some 0,some 0,some 2,none,some 0,some 0,some 3,some 3,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 6,some 5,none,none,none,none,none,none,none,none,some 1,some 1,some 13,none,some 2,none,none,none,some 4,some 5,none,none,none,some 14,some 85,some 83,some 15,none,none,none]
private abbrev HS19 : Fin 5 → Shape := ![⟨334,465,105,9130⟩,⟨390,542,122,7424⟩,⟨516,718,162,14404⟩,⟨952,1327,299,26804⟩,⟨2868,3997,899,66182⟩]
private def ML35 : List Mass := [M0,M89,M90,M91,M92,M93,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M14,M56,M57]
private def ML36 : List Mass := [M17,M94,M94,M95,M95,M95,M95,M95,M95,M95,M20,M20,M20,M20,M20,M21,M21,M21,M21,M21,M22,M22,M58,M59,M59,M25]
private def ML37 : List Mass := [M17,M96,M96,M97,M97,M97,M97,M97,M97,M97,M28,M28,M28,M28,M28,M29,M29,M29,M29,M29,M30,M30,M60,M61,M61,M33]
private abbrev W15 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,none,none,some 0,some 0,some 2,some 1,some 0,some 0,some 2,none,none,none,none,none,some 0,some 0,some 2,none,some 0,some 0,some 3,some 3,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 6,some 5,none,none,none,none,none,none,none,none,some 1,some 1,some 13,none,some 2,none,none,none,some 4,none,none,none,none,some 14,some 82,some 78,some 15,none,none,none]
private abbrev HS20 : Fin 5 → Shape := ![⟨334,465,105,9130⟩,⟨390,542,122,6328⟩,⟨516,718,162,14404⟩,⟨952,1327,299,26804⟩,⟨2868,3997,899,66182⟩]
private def ML38 : List Mass := [M0,M98,M99,M100,M101,M102,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M14,M56,M57]
private def ML39 : List Mass := [M17,M103,M103,M104,M104,M104,M105,M105,M105,M105,M20,M20,M20,M20,M20,M21,M21,M21,M21,M21,M22,M22,M58,M59,M59,M25]
private def ML40 : List Mass := [M17,M106,M106,M107,M107,M107,M108,M108,M108,M108,M28,M28,M28,M28,M28,M29,M29,M29,M29,M29,M30,M30,M60,M61,M61,M33]
private abbrev W16 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,none,none,none,some 0,some 0,some 2,some 1,some 0,some 0,some 2,none,none,none,none,none,some 0,some 0,some 2,none,some 0,some 0,some 3,some 3,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 6,some 5,none,none,none,none,none,none,none,none,some 1,some 1,some 13,none,some 2,none,none,none,some 4,none,none,none,none,some 14,some 82,some 78,some 15,none,none,none]
private abbrev HS21 : Fin 5 → Shape := ![⟨334,465,105,7702⟩,⟨390,542,122,9080⟩,⟨516,718,162,14404⟩,⟨952,1327,299,26804⟩,⟨2868,3997,899,66182⟩]
private def ML41 : List Mass := [M51,M80,M81,M82,M83,M84,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M14,M56,M57]
private def ML42 : List Mass := [M17,M85,M85,M86,M86,M86,M86,M86,M86,M86,M20,M20,M20,M20,M20,M21,M21,M21,M21,M21,M22,M22,M58,M59,M59,M25]
private def ML43 : List Mass := [M17,M87,M87,M88,M88,M88,M88,M88,M88,M88,M28,M28,M28,M28,M28,M29,M29,M29,M29,M29,M30,M30,M60,M61,M61,M33]
private abbrev HS22 : Fin 5 → Shape := ![⟨334,465,105,7702⟩,⟨390,542,122,9080⟩,⟨516,718,162,14404⟩,⟨952,1327,299,26804⟩,⟨2868,3997,899,54254⟩]
private def ML44 : List Mass := [M51,M80,M81,M82,M83,M84,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M62,M63,M64]
private abbrev HS23 : Fin 5 → Shape := ![⟨334,465,105,7702⟩,⟨390,542,122,9080⟩,⟨516,718,162,14404⟩,⟨952,1327,299,26804⟩,⟨2868,3997,899,46364⟩]
private def ML45 : List Mass := [M51,M80,M81,M82,M83,M84,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M69,M70,M71]
private def ML46 : List Mass := [M17,M85,M85,M86,M86,M86,M86,M86,M86,M86,M20,M20,M20,M20,M20,M21,M21,M21,M21,M21,M22,M22,M72,M73,M74,M25]
private def ML47 : List Mass := [M17,M87,M87,M88,M88,M88,M88,M88,M88,M88,M28,M28,M28,M28,M28,M29,M29,M29,M29,M29,M30,M30,M75,M76,M77,M33]
private abbrev W17 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,none,none,some 0,some 0,some 2,some 1,some 0,some 0,some 2,none,none,none,none,none,some 0,some 0,some 2,none,some 0,some 0,some 3,some 3,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 6,some 5,none,none,none,none,none,none,none,none,some 1,some 1,some 13,none,some 2,none,none,none,some 4,some 5,none,none,none,some 14,some 87,some 87,some 15,none,none,none]
private abbrev HS24 : Fin 5 → Shape := ![⟨334,465,105,6288⟩,⟨390,542,122,9080⟩,⟨516,718,162,14404⟩,⟨952,1327,299,26804⟩,⟨2868,3997,899,54254⟩]
private def ML48 : List Mass := [M78,M80,M81,M82,M83,M84,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M62,M63,M64]
private abbrev HS25 : Fin 5 → Shape := ![⟨334,465,105,6288⟩,⟨390,542,122,9080⟩,⟨516,718,162,14404⟩,⟨952,1327,299,26804⟩,⟨2868,3997,899,46364⟩]
private def ML49 : List Mass := [M78,M80,M81,M82,M83,M84,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M69,M70,M71]
private abbrev HS26 : Fin 5 → Shape := ![⟨334,465,105,5354⟩,⟨390,542,122,9080⟩,⟨516,718,162,14404⟩,⟨952,1327,299,26804⟩,⟨2868,3997,899,46364⟩]
private def ML50 : List Mass := [M53,M80,M81,M82,M83,M84,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M69,M70,M71]
private abbrev HS27 : Fin 5 → Shape := ![⟨334,465,105,5354⟩,⟨390,542,122,9080⟩,⟨516,718,162,14404⟩,⟨952,1327,299,26804⟩,⟨2868,3997,899,54254⟩]
private def ML51 : List Mass := [M53,M80,M81,M82,M83,M84,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M62,M63,M64]
private abbrev HS28 : Fin 5 → Shape := ![⟨334,465,105,7702⟩,⟨390,542,122,7424⟩,⟨516,718,162,14404⟩,⟨952,1327,299,26804⟩,⟨2868,3997,899,54254⟩]
private def ML52 : List Mass := [M51,M89,M90,M91,M92,M93,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M62,M63,M64]
private abbrev HS29 : Fin 5 → Shape := ![⟨334,465,105,7702⟩,⟨390,542,122,7424⟩,⟨516,718,162,14404⟩,⟨952,1327,299,26804⟩,⟨2868,3997,899,46364⟩]
private def ML53 : List Mass := [M51,M89,M90,M91,M92,M93,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M69,M70,M71]
private def ML54 : List Mass := [M17,M94,M94,M95,M95,M95,M95,M95,M95,M95,M20,M20,M20,M20,M20,M21,M21,M21,M21,M21,M22,M22,M72,M73,M74,M25]
private def ML55 : List Mass := [M17,M96,M96,M97,M97,M97,M97,M97,M97,M97,M28,M28,M28,M28,M28,M29,M29,M29,M29,M29,M30,M30,M75,M76,M77,M33]
private abbrev HS30 : Fin 5 → Shape := ![⟨334,465,105,7702⟩,⟨390,542,122,6328⟩,⟨516,718,162,14404⟩,⟨952,1327,299,26804⟩,⟨2868,3997,899,46364⟩]
private def ML56 : List Mass := [M51,M98,M99,M100,M101,M102,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M69,M70,M71]
private def ML57 : List Mass := [M17,M103,M103,M104,M104,M104,M105,M105,M105,M105,M20,M20,M20,M20,M20,M21,M21,M21,M21,M21,M22,M22,M72,M73,M74,M25]
private def ML58 : List Mass := [M17,M106,M106,M107,M107,M107,M108,M108,M108,M108,M28,M28,M28,M28,M28,M29,M29,M29,M29,M29,M30,M30,M75,M76,M77,M33]
private abbrev W18 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,none,none,none,some 0,some 0,some 2,some 1,some 0,some 0,some 2,none,none,none,none,none,some 0,some 0,some 2,none,some 0,some 0,some 3,some 3,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 6,some 5,none,none,none,none,none,none,none,none,some 1,some 1,some 13,none,some 2,none,none,none,some 4,some 5,none,none,none,some 14,some 87,some 87,some 15,none,none,none]
private abbrev HS31 : Fin 5 → Shape := ![⟨334,465,105,7702⟩,⟨390,542,122,6328⟩,⟨516,718,162,14404⟩,⟨952,1327,299,26804⟩,⟨2868,3997,899,54254⟩]
private def ML59 : List Mass := [M51,M98,M99,M100,M101,M102,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M62,M63,M64]
private abbrev HS32 : Fin 5 → Shape := ![⟨334,465,105,6288⟩,⟨390,542,122,7424⟩,⟨516,718,162,14404⟩,⟨952,1327,299,26804⟩,⟨2868,3997,899,54254⟩]
private def ML60 : List Mass := [M78,M89,M90,M91,M92,M93,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M62,M63,M64]
private abbrev HS33 : Fin 5 → Shape := ![⟨334,465,105,6288⟩,⟨390,542,122,7424⟩,⟨516,718,162,14404⟩,⟨952,1327,299,26804⟩,⟨2868,3997,899,46364⟩]
private def ML61 : List Mass := [M78,M89,M90,M91,M92,M93,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M69,M70,M71]
private abbrev HS34 : Fin 5 → Shape := ![⟨334,465,105,5354⟩,⟨390,542,122,7424⟩,⟨516,718,162,14404⟩,⟨952,1327,299,26804⟩,⟨2868,3997,899,46364⟩]
private def ML62 : List Mass := [M53,M89,M90,M91,M92,M93,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M69,M70,M71]
private abbrev HS35 : Fin 5 → Shape := ![⟨334,465,105,6288⟩,⟨390,542,122,6328⟩,⟨516,718,162,14404⟩,⟨952,1327,299,26804⟩,⟨2868,3997,899,46364⟩]
private def ML63 : List Mass := [M78,M98,M99,M100,M101,M102,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M69,M70,M71]
private abbrev HS36 : Fin 5 → Shape := ![⟨334,465,105,5354⟩,⟨390,542,122,6328⟩,⟨516,718,162,14404⟩,⟨952,1327,299,26804⟩,⟨2868,3997,899,46364⟩]
private def ML64 : List Mass := [M53,M98,M99,M100,M101,M102,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M69,M70,M71]
private abbrev HS37 : Fin 5 → Shape := ![⟨334,465,105,5354⟩,⟨390,542,122,7424⟩,⟨516,718,162,14404⟩,⟨952,1327,299,26804⟩,⟨2868,3997,899,54254⟩]
private def ML65 : List Mass := [M53,M89,M90,M91,M92,M93,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M62,M63,M64]
private abbrev HS38 : Fin 5 → Shape := ![⟨334,465,105,6288⟩,⟨390,542,122,6328⟩,⟨516,718,162,14404⟩,⟨952,1327,299,26804⟩,⟨2868,3997,899,54254⟩]
private def ML66 : List Mass := [M78,M98,M99,M100,M101,M102,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M62,M63,M64]
private abbrev HS39 : Fin 5 → Shape := ![⟨334,465,105,5354⟩,⟨390,542,122,6328⟩,⟨516,718,162,14404⟩,⟨952,1327,299,26804⟩,⟨2868,3997,899,54254⟩]
private def ML67 : List Mass := [M53,M98,M99,M100,M101,M102,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M62,M63,M64]
private abbrev HS40 : Fin 5 → Shape := ![⟨334,465,105,6288⟩,⟨390,542,122,9080⟩,⟨516,718,162,14404⟩,⟨952,1327,299,26804⟩,⟨2868,3997,899,66182⟩]
private def ML68 : List Mass := [M78,M80,M81,M82,M83,M84,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M14,M56,M57]
private abbrev HS41 : Fin 5 → Shape := ![⟨334,465,105,5354⟩,⟨390,542,122,9080⟩,⟨516,718,162,14404⟩,⟨952,1327,299,26804⟩,⟨2868,3997,899,66182⟩]
private def ML69 : List Mass := [M53,M80,M81,M82,M83,M84,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M14,M56,M57]
private abbrev HS42 : Fin 5 → Shape := ![⟨334,465,105,7702⟩,⟨390,542,122,7424⟩,⟨516,718,162,14404⟩,⟨952,1327,299,26804⟩,⟨2868,3997,899,66182⟩]
private def ML70 : List Mass := [M51,M89,M90,M91,M92,M93,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M14,M56,M57]
private abbrev HS43 : Fin 5 → Shape := ![⟨334,465,105,7702⟩,⟨390,542,122,6328⟩,⟨516,718,162,14404⟩,⟨952,1327,299,26804⟩,⟨2868,3997,899,66182⟩]
private def ML71 : List Mass := [M51,M98,M99,M100,M101,M102,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M14,M56,M57]
private abbrev HS44 : Fin 5 → Shape := ![⟨334,465,105,6288⟩,⟨390,542,122,7424⟩,⟨516,718,162,14404⟩,⟨952,1327,299,26804⟩,⟨2868,3997,899,66182⟩]
private def ML72 : List Mass := [M78,M89,M90,M91,M92,M93,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M14,M56,M57]
private abbrev HS45 : Fin 5 → Shape := ![⟨334,465,105,5354⟩,⟨390,542,122,7424⟩,⟨516,718,162,14404⟩,⟨952,1327,299,26804⟩,⟨2868,3997,899,66182⟩]
private def ML73 : List Mass := [M53,M89,M90,M91,M92,M93,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M14,M56,M57]
private abbrev HS46 : Fin 5 → Shape := ![⟨334,465,105,6288⟩,⟨390,542,122,6328⟩,⟨516,718,162,14404⟩,⟨952,1327,299,26804⟩,⟨2868,3997,899,66182⟩]
private def ML74 : List Mass := [M78,M98,M99,M100,M101,M102,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M14,M56,M57]
private abbrev HS47 : Fin 5 → Shape := ![⟨334,465,105,5354⟩,⟨390,542,122,6328⟩,⟨516,718,162,14404⟩,⟨952,1327,299,26804⟩,⟨2868,3997,899,66182⟩]
private def ML75 : List Mass := [M53,M98,M99,M100,M101,M102,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M14,M56,M57]
private abbrev HS48 : Fin 5 → Shape := ![⟨334,465,105,7702⟩,⟨390,542,122,10768⟩,⟨516,718,162,14404⟩,⟨952,1327,299,26804⟩,⟨2868,3997,899,78168⟩]
private def ML76 : List Mass := [M51,M52,M2,M3,M4,M5,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M14,M15,M16]
private abbrev W19 : List (Option ℕ) := [some 0,some 0,some 0,none,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,some 1,none,some 0,some 0,some 2,some 1,some 0,some 0,some 2,none,none,none,none,none,some 0,some 0,some 2,none,some 0,some 0,some 3,some 3,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 6,some 5,none,none,none,none,none,none,none,none,some 1,some 1,some 13,none,some 2,none,none,none,some 4,none,none,none,none,some 14,some 79,some 73,some 15,none,none,none]
private abbrev HS49 : Fin 5 → Shape := ![⟨334,465,105,6288⟩,⟨390,542,122,10768⟩,⟨516,718,162,14404⟩,⟨952,1327,299,26804⟩,⟨2868,3997,899,78168⟩]
private def ML77 : List Mass := [M78,M79,M2,M3,M4,M5,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M14,M15,M16]
private abbrev HS50 : Fin 5 → Shape := ![⟨334,465,105,5354⟩,⟨390,542,122,10768⟩,⟨516,718,162,14404⟩,⟨952,1327,299,26804⟩,⟨2868,3997,899,78168⟩]
private def ML78 : List Mass := [M53,M54,M54,M55,M4,M5,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M14,M15,M16]
private abbrev W20 : List (Option ℕ) := [some 0,some 0,some 0,none,none,none,none,none,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,some 1,none,some 0,some 0,some 2,some 1,some 0,some 0,some 2,none,none,none,none,none,some 0,some 0,some 2,none,some 0,some 0,some 3,some 3,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 6,some 5,none,none,none,none,none,none,none,none,some 1,some 1,some 13,none,some 2,none,none,none,some 4,none,none,none,none,some 14,some 79,some 73,some 15,none,none,none]
private abbrev HS51 : Fin 5 → Shape := ![⟨334,465,105,9130⟩,⟨390,542,122,10768⟩,⟨516,718,162,8440⟩,⟨952,1327,299,15758⟩,⟨2868,3997,899,66182⟩]
private def ML79 : List Mass := [M0,M1,M2,M3,M4,M5,M34,M35,M35,M36,M37,M37,M37,M38,M38,M38,M38,M39,M39,M39,M40,M41,M42,M56,M57]
private def ML80 : List Mass := [M17,M18,M18,M19,M19,M19,M19,M19,M19,M19,M45,M45,M45,M45,M45,M46,M46,M46,M46,M46,M47,M47,M58,M59,M59,M25]
private def ML81 : List Mass := [M17,M26,M26,M27,M27,M27,M27,M27,M27,M27,M48,M48,M48,M48,M48,M49,M49,M49,M49,M49,M50,M50,M60,M61,M61,M33]
private abbrev W21 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,some 1,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,none,none,none,some 0,some 0,some 4,some 4,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 7,some 6,none,none,none,none,none,none,none,none,some 1,some 1,some 14,some 14,some 2,none,none,none,some 4,none,none,none,none,some 14,some 82,some 78,some 15,none,none,none]
private abbrev HS52 : Fin 5 → Shape := ![⟨334,465,105,9130⟩,⟨390,542,122,10768⟩,⟨516,718,162,8440⟩,⟨952,1327,299,15758⟩,⟨2868,3997,899,54254⟩]
private def ML82 : List Mass := [M0,M1,M2,M3,M4,M5,M34,M35,M35,M36,M37,M37,M37,M38,M38,M38,M38,M39,M39,M39,M40,M41,M42,M63,M64]
private def ML83 : List Mass := [M17,M18,M18,M19,M19,M19,M19,M19,M19,M19,M45,M45,M45,M45,M45,M46,M46,M46,M46,M46,M47,M47,M65,M66,M66,M25]
private def ML84 : List Mass := [M17,M26,M26,M27,M27,M27,M27,M27,M27,M27,M48,M48,M48,M48,M48,M49,M49,M49,M49,M49,M50,M50,M67,M68,M68,M33]
private abbrev W22 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,some 1,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,none,none,none,some 0,some 0,some 4,some 4,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 7,some 6,none,none,none,none,none,none,none,none,some 1,some 1,some 14,some 14,some 2,none,none,none,some 4,none,none,none,none,some 14,some 85,some 83,some 15,none,none,none]
private abbrev HS53 : Fin 5 → Shape := ![⟨334,465,105,9130⟩,⟨390,542,122,10768⟩,⟨516,718,162,8440⟩,⟨952,1327,299,15758⟩,⟨2868,3997,899,46364⟩]
private def ML85 : List Mass := [M0,M1,M2,M3,M4,M5,M34,M35,M35,M36,M37,M37,M37,M38,M38,M38,M38,M39,M39,M39,M40,M41,M42,M70,M71]
private abbrev M109 : Mass := ![46364, 3098, 899, 0]
private def ML86 : List Mass := [M17,M18,M18,M19,M19,M19,M19,M19,M19,M19,M45,M45,M45,M45,M45,M46,M46,M46,M46,M46,M47,M47,M109,M73,M74,M25]
private abbrev M110 : Mass := ![0, 0, 46364, 3997]
private def ML87 : List Mass := [M17,M26,M26,M27,M27,M27,M27,M27,M27,M27,M48,M48,M48,M48,M48,M49,M49,M49,M49,M49,M50,M50,M110,M76,M77,M33]
private abbrev W23 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,some 1,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,none,none,none,some 0,some 0,some 4,some 4,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 7,some 6,none,none,none,none,none,none,none,none,some 1,some 1,some 14,some 14,some 2,none,none,none,some 4,none,none,none,none,some 14,some 87,some 87,some 15,none,none,none]
private abbrev HS54 : Fin 5 → Shape := ![⟨334,465,105,9130⟩,⟨390,542,122,10768⟩,⟨516,718,162,8440⟩,⟨952,1327,299,22564⟩,⟨2868,3997,899,66182⟩]
private abbrev M111 : Mass := ![769, 10485, 97671, 476100]
private abbrev M112 : Mass := ![528, 8218, 70247, 439264]
private abbrev M113 : Mass := ![401, 8218, 70247, 439264]
private abbrev M114 : Mass := ![298, 8218, 70247, 439264]
private def ML88 : List Mass := [M0,M1,M2,M3,M4,M5,M34,M35,M35,M36,M37,M37,M37,M38,M38,M38,M38,M111,M111,M111,M112,M113,M114,M56,M57]
private abbrev M115 : Mass := ![22564, 1112, 324, 0]
private abbrev M116 : Mass := ![45128, 2056, 598, 0]
private def ML89 : List Mass := [M17,M18,M18,M19,M19,M19,M19,M19,M19,M19,M45,M45,M115,M115,M115,M46,M46,M46,M46,M46,M116,M116,M58,M59,M59,M25]
private abbrev M117 : Mass := ![0, 0, 22564, 1436]
private abbrev M118 : Mass := ![0, 0, 45128, 2654]
private def ML90 : List Mass := [M17,M26,M26,M27,M27,M27,M27,M27,M27,M27,M48,M48,M117,M117,M117,M49,M49,M49,M49,M49,M118,M118,M60,M61,M61,M33]
private abbrev W24 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,some 1,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,none,none,none,some 0,some 0,some 4,some 4,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 6,some 5,none,none,none,none,none,none,none,none,some 1,some 1,some 13,some 12,some 2,none,none,none,some 4,none,none,none,none,some 14,some 82,some 78,some 15,none,none,none]
private abbrev HS55 : Fin 5 → Shape := ![⟨334,465,105,7702⟩,⟨390,542,122,10768⟩,⟨516,718,162,8440⟩,⟨952,1327,299,15758⟩,⟨2868,3997,899,66182⟩]
private def ML91 : List Mass := [M51,M52,M2,M3,M4,M5,M34,M35,M35,M36,M37,M37,M37,M38,M38,M38,M38,M39,M39,M39,M40,M41,M42,M56,M57]
private abbrev W25 : List (Option ℕ) := [some 0,some 0,some 0,none,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,some 1,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,none,none,none,some 0,some 0,some 4,some 4,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 7,some 6,none,none,none,none,none,none,none,none,some 1,some 1,some 14,some 14,some 2,none,none,none,some 4,none,none,none,none,some 14,some 82,some 78,some 15,none,none,none]
private abbrev HS56 : Fin 5 → Shape := ![⟨334,465,105,7702⟩,⟨390,542,122,10768⟩,⟨516,718,162,8440⟩,⟨952,1327,299,15758⟩,⟨2868,3997,899,54254⟩]
private def ML92 : List Mass := [M51,M52,M2,M3,M4,M5,M34,M35,M35,M36,M37,M37,M37,M38,M38,M38,M38,M39,M39,M39,M40,M41,M42,M63,M64]
private abbrev W26 : List (Option ℕ) := [some 0,some 0,some 0,none,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,some 1,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,none,none,none,some 0,some 0,some 4,some 4,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 7,some 6,none,none,none,none,none,none,none,none,some 1,some 1,some 14,some 14,some 2,none,none,none,some 4,none,none,none,none,some 14,some 85,some 83,some 15,none,none,none]
private abbrev HS57 : Fin 5 → Shape := ![⟨334,465,105,7702⟩,⟨390,542,122,10768⟩,⟨516,718,162,8440⟩,⟨952,1327,299,15758⟩,⟨2868,3997,899,46364⟩]
private def ML93 : List Mass := [M51,M52,M2,M3,M4,M5,M34,M35,M35,M36,M37,M37,M37,M38,M38,M38,M38,M39,M39,M39,M40,M41,M42,M70,M71]
private abbrev W27 : List (Option ℕ) := [some 0,some 0,some 0,none,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,some 1,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,none,none,none,some 0,some 0,some 4,some 4,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 7,some 6,none,none,none,none,none,none,none,none,some 1,some 1,some 14,some 14,some 2,none,none,none,some 4,none,none,none,none,some 14,some 87,some 87,some 15,none,none,none]
private abbrev HS58 : Fin 5 → Shape := ![⟨334,465,105,5354⟩,⟨390,542,122,10768⟩,⟨516,718,162,8440⟩,⟨952,1327,299,15758⟩,⟨2868,3997,899,54254⟩]
private def ML94 : List Mass := [M53,M54,M54,M55,M4,M5,M34,M35,M35,M36,M37,M37,M37,M38,M38,M38,M38,M39,M39,M39,M40,M41,M42,M63,M64]
private abbrev W28 : List (Option ℕ) := [some 0,some 0,some 0,none,none,none,none,none,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,some 1,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,none,none,none,some 0,some 0,some 4,some 4,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 7,some 6,none,none,none,none,none,none,none,none,some 1,some 1,some 14,some 14,some 2,none,none,none,some 4,none,none,none,none,some 14,some 85,some 83,some 15,none,none,none]
private abbrev HS59 : Fin 5 → Shape := ![⟨334,465,105,5354⟩,⟨390,542,122,10768⟩,⟨516,718,162,8440⟩,⟨952,1327,299,15758⟩,⟨2868,3997,899,46364⟩]
private def ML95 : List Mass := [M53,M54,M54,M55,M4,M5,M34,M35,M35,M36,M37,M37,M37,M38,M38,M38,M38,M39,M39,M39,M40,M41,M42,M70,M71]
private abbrev W29 : List (Option ℕ) := [some 0,some 0,some 0,none,none,none,none,none,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,some 1,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,none,none,none,some 0,some 0,some 4,some 4,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 7,some 6,none,none,none,none,none,none,none,none,some 1,some 1,some 14,some 14,some 2,none,none,none,some 4,none,none,none,none,some 14,some 87,some 87,some 15,none,none,none]
private abbrev HS60 : Fin 5 → Shape := ![⟨334,465,105,7702⟩,⟨390,542,122,10768⟩,⟨516,718,162,8440⟩,⟨952,1327,299,22564⟩,⟨2868,3997,899,66182⟩]
private def ML96 : List Mass := [M51,M52,M2,M3,M4,M5,M34,M35,M35,M36,M37,M37,M37,M38,M38,M38,M38,M111,M111,M111,M112,M113,M114,M56,M57]
private abbrev W30 : List (Option ℕ) := [some 0,some 0,some 0,none,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,some 1,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,none,none,none,some 0,some 0,some 4,some 4,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 6,some 5,none,none,none,none,none,none,none,none,some 1,some 1,some 13,some 12,some 2,none,none,none,some 4,none,none,none,none,some 14,some 82,some 78,some 15,none,none,none]
private abbrev HS61 : Fin 5 → Shape := ![⟨334,465,105,9130⟩,⟨390,542,122,9080⟩,⟨516,718,162,14404⟩,⟨952,1327,299,26804⟩,⟨2868,3997,899,78168⟩]
private def ML97 : List Mass := [M0,M80,M81,M82,M83,M84,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M14,M15,M16]
private def ML98 : List Mass := [M17,M85,M85,M86,M86,M86,M86,M86,M86,M86,M20,M20,M20,M20,M20,M21,M21,M21,M21,M21,M22,M22,M23,M24,M24,M25]
private def ML99 : List Mass := [M17,M87,M87,M88,M88,M88,M88,M88,M88,M88,M28,M28,M28,M28,M28,M29,M29,M29,M29,M29,M30,M30,M31,M32,M32,M33]
private abbrev W31 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,none,none,some 0,some 0,some 2,some 1,some 0,some 0,some 2,none,none,none,none,none,some 0,some 0,some 2,none,some 0,some 0,some 3,some 3,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 6,some 5,none,none,none,none,none,none,none,none,some 1,some 1,some 13,none,some 2,none,none,none,some 4,none,none,none,none,some 14,some 79,some 73,some 15,none,none,none]
private abbrev HS62 : Fin 5 → Shape := ![⟨334,465,105,9130⟩,⟨390,542,122,7424⟩,⟨516,718,162,14404⟩,⟨952,1327,299,26804⟩,⟨2868,3997,899,78168⟩]
private def ML100 : List Mass := [M0,M89,M90,M91,M92,M93,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M14,M15,M16]
private def ML101 : List Mass := [M17,M94,M94,M95,M95,M95,M95,M95,M95,M95,M20,M20,M20,M20,M20,M21,M21,M21,M21,M21,M22,M22,M23,M24,M24,M25]
private def ML102 : List Mass := [M17,M96,M96,M97,M97,M97,M97,M97,M97,M97,M28,M28,M28,M28,M28,M29,M29,M29,M29,M29,M30,M30,M31,M32,M32,M33]
private abbrev HS63 : Fin 5 → Shape := ![⟨334,465,105,9130⟩,⟨390,542,122,6328⟩,⟨516,718,162,14404⟩,⟨952,1327,299,26804⟩,⟨2868,3997,899,78168⟩]
private def ML103 : List Mass := [M0,M98,M99,M100,M101,M102,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M14,M15,M16]
private def ML104 : List Mass := [M17,M103,M103,M104,M104,M104,M105,M105,M105,M105,M20,M20,M20,M20,M20,M21,M21,M21,M21,M21,M22,M22,M23,M24,M24,M25]
private def ML105 : List Mass := [M17,M106,M106,M107,M107,M107,M108,M108,M108,M108,M28,M28,M28,M28,M28,M29,M29,M29,M29,M29,M30,M30,M31,M32,M32,M33]
private abbrev W32 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,none,none,none,some 0,some 0,some 2,some 1,some 0,some 0,some 2,none,none,none,none,none,some 0,some 0,some 2,none,some 0,some 0,some 3,some 3,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 6,some 5,none,none,none,none,none,none,none,none,some 1,some 1,some 13,none,some 2,none,none,none,some 4,none,none,none,none,some 14,some 79,some 73,some 15,none,none,none]
private abbrev HS64 : Fin 5 → Shape := ![⟨334,465,105,9130⟩,⟨390,542,122,9080⟩,⟨516,718,162,8440⟩,⟨952,1327,299,15758⟩,⟨2868,3997,899,66182⟩]
private def ML106 : List Mass := [M0,M80,M81,M82,M83,M84,M34,M35,M35,M36,M37,M37,M37,M38,M38,M38,M38,M39,M39,M39,M40,M41,M42,M56,M57]
private abbrev M119 : Mass := ![18160, 1112, 324, 0]
private def ML107 : List Mass := [M17,M85,M85,M86,M86,M86,M86,M86,M86,M86,M119,M119,M119,M119,M119,M46,M46,M46,M46,M46,M47,M47,M58,M59,M59,M25]
private abbrev M120 : Mass := ![0, 0, 18160, 1436]
private def ML108 : List Mass := [M17,M87,M87,M88,M88,M88,M88,M88,M88,M88,M120,M120,M120,M120,M120,M49,M49,M49,M49,M49,M50,M50,M60,M61,M61,M33]
private abbrev W33 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,none,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,none,none,none,some 0,some 0,some 4,some 4,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 7,some 6,none,none,none,none,none,none,none,none,some 1,some 1,some 14,some 14,some 2,none,none,none,some 4,none,none,none,none,some 14,some 82,some 78,some 15,none,none,none]
private abbrev HS65 : Fin 5 → Shape := ![⟨334,465,105,7702⟩,⟨390,542,122,9080⟩,⟨516,718,162,8440⟩,⟨952,1327,299,15758⟩,⟨2868,3997,899,66182⟩]
private def ML109 : List Mass := [M51,M80,M81,M82,M83,M84,M34,M35,M35,M36,M37,M37,M37,M38,M38,M38,M38,M39,M39,M39,M40,M41,M42,M56,M57]
private abbrev HS66 : Fin 5 → Shape := ![⟨334,465,105,5354⟩,⟨390,542,122,6328⟩,⟨516,718,162,8440⟩,⟨952,1327,299,15758⟩,⟨2868,3997,899,46364⟩]
private def ML110 : List Mass := [M53,M98,M99,M100,M101,M102,M34,M35,M35,M36,M37,M37,M37,M38,M38,M38,M38,M39,M39,M39,M40,M41,M42,M70,M71]
private abbrev M121 : Mass := ![16880, 1112, 324, 0]
private def ML111 : List Mass := [M17,M103,M103,M104,M104,M104,M104,M104,M104,M104,M121,M121,M121,M121,M121,M46,M46,M46,M46,M46,M47,M47,M109,M73,M74,M25]
private abbrev M122 : Mass := ![0, 0, 16880, 1436]
private def ML112 : List Mass := [M17,M106,M106,M107,M107,M107,M107,M107,M107,M107,M122,M122,M122,M122,M122,M49,M49,M49,M49,M49,M50,M50,M110,M76,M77,M33]
private abbrev W34 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,none,none,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,none,none,none,some 0,some 0,some 4,some 4,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 7,some 6,none,none,none,none,none,none,none,none,some 1,some 1,some 14,some 14,some 2,none,none,none,some 4,none,none,none,none,some 14,some 87,some 87,some 15,none,none,none]
private abbrev HS67 : Fin 5 → Shape := ![⟨334,465,105,7702⟩,⟨390,542,122,9080⟩,⟨516,718,162,14404⟩,⟨952,1327,299,26804⟩,⟨2868,3997,899,78168⟩]
private def ML113 : List Mass := [M51,M80,M81,M82,M83,M84,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M14,M15,M16]
private abbrev HS68 : Fin 5 → Shape := ![⟨334,465,105,6288⟩,⟨390,542,122,9080⟩,⟨516,718,162,14404⟩,⟨952,1327,299,26804⟩,⟨2868,3997,899,78168⟩]
private def ML114 : List Mass := [M78,M80,M81,M82,M83,M84,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M14,M15,M16]
private abbrev HS69 : Fin 5 → Shape := ![⟨334,465,105,5354⟩,⟨390,542,122,9080⟩,⟨516,718,162,14404⟩,⟨952,1327,299,26804⟩,⟨2868,3997,899,78168⟩]
private def ML115 : List Mass := [M53,M80,M81,M82,M83,M84,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M14,M15,M16]
private abbrev HS70 : Fin 5 → Shape := ![⟨334,465,105,7702⟩,⟨390,542,122,7424⟩,⟨516,718,162,14404⟩,⟨952,1327,299,26804⟩,⟨2868,3997,899,78168⟩]
private def ML116 : List Mass := [M51,M89,M90,M91,M92,M93,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M14,M15,M16]
private abbrev HS71 : Fin 5 → Shape := ![⟨334,465,105,7702⟩,⟨390,542,122,6328⟩,⟨516,718,162,14404⟩,⟨952,1327,299,26804⟩,⟨2868,3997,899,78168⟩]
private def ML117 : List Mass := [M51,M98,M99,M100,M101,M102,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M14,M15,M16]
private abbrev HS72 : Fin 5 → Shape := ![⟨334,465,105,6288⟩,⟨390,542,122,7424⟩,⟨516,718,162,14404⟩,⟨952,1327,299,26804⟩,⟨2868,3997,899,78168⟩]
private def ML118 : List Mass := [M78,M89,M90,M91,M92,M93,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M14,M15,M16]
private abbrev HS73 : Fin 5 → Shape := ![⟨334,465,105,5354⟩,⟨390,542,122,7424⟩,⟨516,718,162,14404⟩,⟨952,1327,299,26804⟩,⟨2868,3997,899,78168⟩]
private def ML119 : List Mass := [M53,M89,M90,M91,M92,M93,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M14,M15,M16]
private abbrev HS74 : Fin 5 → Shape := ![⟨334,465,105,6288⟩,⟨390,542,122,6328⟩,⟨516,718,162,14404⟩,⟨952,1327,299,26804⟩,⟨2868,3997,899,78168⟩]
private def ML120 : List Mass := [M78,M98,M99,M100,M101,M102,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M14,M15,M16]
private abbrev HS75 : Fin 5 → Shape := ![⟨334,465,105,5354⟩,⟨390,542,122,6328⟩,⟨516,718,162,14404⟩,⟨952,1327,299,26804⟩,⟨2868,3997,899,78168⟩]
private def ML121 : List Mass := [M53,M98,M99,M100,M101,M102,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M14,M15,M16]
private abbrev HS76 : Fin 5 → Shape := ![⟨390,542,122,9130⟩,⟨390,542,122,9080⟩,⟨516,718,162,14404⟩,⟨952,1327,299,26804⟩,⟨2868,3997,899,66182⟩]
private def ML122 : List Mass := [M0,M80,M81,M82,M83,M84,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M14,M56,M57]
private abbrev HS77 : Fin 5 → Shape := ![⟨390,542,122,9130⟩,⟨390,542,122,9080⟩,⟨516,718,162,14404⟩,⟨952,1327,299,26804⟩,⟨2868,3997,899,46364⟩]
private def ML123 : List Mass := [M0,M80,M81,M82,M83,M84,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M69,M70,M71]
private abbrev HS78 : Fin 5 → Shape := ![⟨390,542,122,9130⟩,⟨390,542,122,7424⟩,⟨516,718,162,14404⟩,⟨952,1327,299,26804⟩,⟨2868,3997,899,46364⟩]
private def ML124 : List Mass := [M0,M89,M90,M91,M92,M93,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M69,M70,M71]
private abbrev HS79 : Fin 5 → Shape := ![⟨390,542,122,9130⟩,⟨390,542,122,6328⟩,⟨516,718,162,14404⟩,⟨952,1327,299,26804⟩,⟨2868,3997,899,46364⟩]
private def ML125 : List Mass := [M0,M98,M99,M100,M101,M102,M6,M7,M7,M8,M9,M9,M9,M10,M10,M10,M10,M11,M11,M11,M12,M13,M69,M70,M71]
private abbrev HS80 : Fin 5 → Shape := ![⟨390,542,122,9130⟩,⟨390,542,122,9080⟩,⟨516,718,162,14404⟩,⟨952,1327,299,26804⟩,⟨2868,3997,899,78168⟩]
private abbrev HS81 : Fin 5 → Shape := ![⟨390,542,122,9130⟩,⟨390,542,122,7424⟩,⟨516,718,162,14404⟩,⟨952,1327,299,26804⟩,⟨2868,3997,899,78168⟩]
private abbrev HS82 : Fin 5 → Shape := ![⟨390,542,122,9130⟩,⟨390,542,122,6328⟩,⟨516,718,162,14404⟩,⟨952,1327,299,26804⟩,⟨2868,3997,899,78168⟩]
private abbrev HS83 : Fin 5 → Shape := ![⟨390,542,122,9130⟩,⟨390,542,122,9080⟩,⟨516,718,162,12124⟩,⟨952,1327,299,22564⟩,⟨2868,3997,899,66182⟩]
private abbrev M123 : Mass := ![2208, 28629, 248344, 1114439]
private abbrev M124 : Mass := ![1767, 24807, 215304, 1114439]
private abbrev M125 : Mass := ![1340, 24462, 214416, 1114439]
private abbrev M126 : Mass := ![1227, 18616, 165072, 884568]
private abbrev M127 : Mass := ![1227, 18616, 165072, 797760]
private def ML126 : List Mass := [M0,M80,M81,M82,M83,M84,M123,M124,M124,M125,M126,M126,M126,M127,M127,M127,M127,M111,M111,M111,M112,M113,M114,M56,M57]
private abbrev M128 : Mass := ![24248, 1112, 324, 0]
private abbrev M129 : Mass := ![36372, 1668, 486, 0]
private def ML127 : List Mass := [M17,M85,M85,M86,M86,M86,M86,M86,M86,M86,M128,M128,M128,M128,M128,M129,M129,M129,M129,M129,M116,M116,M58,M59,M59,M25]
private abbrev M130 : Mass := ![0, 0, 24248, 1436]
private abbrev M131 : Mass := ![0, 0, 36372, 2154]
private def ML128 : List Mass := [M17,M87,M87,M88,M88,M88,M88,M88,M88,M88,M130,M130,M130,M130,M130,M131,M131,M131,M131,M131,M118,M118,M60,M61,M61,M33]
private abbrev W35 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,none,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,some 0,some 2,none,some 0,some 0,some 3,some 3,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 6,some 5,none,none,none,none,none,none,none,none,some 1,some 1,some 13,some 12,some 2,none,none,none,some 4,none,none,none,none,some 14,some 82,some 78,some 15,none,none,none]
private abbrev HS84 : Fin 5 → Shape := ![⟨390,542,122,9130⟩,⟨390,542,122,9080⟩,⟨516,718,162,12124⟩,⟨952,1327,299,22564⟩,⟨2868,3997,899,46364⟩]
private def ML129 : List Mass := [M0,M80,M81,M82,M83,M84,M123,M124,M124,M125,M126,M126,M126,M127,M127,M127,M127,M111,M111,M111,M112,M113,M114,M70,M71]
private def ML130 : List Mass := [M17,M85,M85,M86,M86,M86,M86,M86,M86,M86,M128,M128,M128,M128,M128,M129,M129,M129,M129,M129,M116,M116,M109,M73,M74,M25]
private def ML131 : List Mass := [M17,M87,M87,M88,M88,M88,M88,M88,M88,M88,M130,M130,M130,M130,M130,M131,M131,M131,M131,M131,M118,M118,M110,M76,M77,M33]
private abbrev W36 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,none,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,some 0,some 2,none,some 0,some 0,some 3,some 3,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 6,some 5,none,none,none,none,none,none,none,none,some 1,some 1,some 13,some 12,some 2,none,none,none,some 4,none,none,none,none,some 14,some 87,some 87,some 15,none,none,none]
private abbrev HS85 : Fin 5 → Shape := ![⟨390,542,122,9130⟩,⟨390,542,122,9080⟩,⟨516,718,162,9906⟩,⟨952,1327,299,18470⟩,⟨2868,3997,899,46364⟩]
private abbrev M132 : Mass := ![2208, 24782, 214985, 910560]
private abbrev M133 : Mass := ![1767, 21729, 188599, 910560]
private abbrev M134 : Mass := ![1340, 21729, 188599, 910560]
private abbrev M135 : Mass := ![1227, 16490, 153216, 831744]
private abbrev M136 : Mass := ![1227, 16490, 153216, 676507]
private abbrev M137 : Mass := ![769, 9144, 95678, 390132]
private abbrev M138 : Mass := ![528, 7341, 66814, 378753]
private abbrev M139 : Mass := ![401, 7341, 66814, 378753]
private abbrev M140 : Mass := ![298, 7341, 66814, 378753]
private def ML132 : List Mass := [M0,M80,M81,M82,M83,M84,M132,M133,M133,M134,M135,M135,M135,M136,M136,M136,M136,M137,M137,M137,M138,M139,M140,M70,M71]
private abbrev M141 : Mass := ![19812, 1112, 324, 0]
private abbrev M142 : Mass := ![29718, 1668, 486, 0]
private abbrev M143 : Mass := ![36940, 2056, 598, 0]
private def ML133 : List Mass := [M17,M85,M85,M86,M86,M86,M86,M86,M86,M86,M141,M141,M141,M141,M141,M142,M142,M142,M142,M142,M143,M143,M109,M73,M74,M25]
private abbrev M144 : Mass := ![0, 0, 19812, 1436]
private abbrev M145 : Mass := ![0, 0, 29718, 2154]
private abbrev M146 : Mass := ![0, 0, 36940, 2654]
private def ML134 : List Mass := [M17,M87,M87,M88,M88,M88,M88,M88,M88,M88,M144,M144,M144,M144,M144,M145,M145,M145,M145,M145,M146,M146,M110,M76,M77,M33]
private abbrev W37 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,none,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,none,none,none,some 0,some 0,some 4,some 3,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 7,some 6,none,none,none,none,none,none,none,none,some 1,some 1,some 14,some 13,some 2,none,none,none,some 4,none,none,none,none,some 14,some 87,some 87,some 15,none,none,none]
private abbrev HS86 : Fin 5 → Shape := ![⟨390,542,122,9130⟩,⟨390,542,122,9080⟩,⟨516,718,162,8440⟩,⟨952,1327,299,15758⟩,⟨2868,3997,899,46364⟩]
private def ML135 : List Mass := [M0,M80,M81,M82,M83,M84,M34,M35,M35,M36,M37,M37,M37,M38,M38,M38,M38,M39,M39,M39,M40,M41,M42,M70,M71]
private def ML136 : List Mass := [M17,M85,M85,M86,M86,M86,M86,M86,M86,M86,M119,M119,M119,M119,M119,M46,M46,M46,M46,M46,M47,M47,M109,M73,M74,M25]
private def ML137 : List Mass := [M17,M87,M87,M88,M88,M88,M88,M88,M88,M88,M120,M120,M120,M120,M120,M49,M49,M49,M49,M49,M50,M50,M110,M76,M77,M33]
private abbrev W38 : List (Option ℕ) := [some 0,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,none,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,none,none,none,some 0,some 0,some 4,some 4,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 7,some 6,none,none,none,none,none,none,none,none,some 1,some 1,some 14,some 14,some 2,none,none,none,some 4,none,none,none,none,some 14,some 87,some 87,some 15,none,none,none]
private abbrev HS87 : Fin 5 → Shape := ![⟨390,542,122,9130⟩,⟨390,542,122,7424⟩,⟨516,718,162,9906⟩,⟨952,1327,299,18470⟩,⟨2868,3997,899,46364⟩]
private def ML138 : List Mass := [M0,M89,M90,M91,M92,M93,M132,M133,M133,M134,M135,M135,M135,M136,M136,M136,M136,M137,M137,M137,M138,M139,M140,M70,M71]
private def ML139 : List Mass := [M17,M94,M94,M95,M95,M95,M95,M95,M95,M95,M141,M141,M141,M141,M141,M142,M142,M142,M142,M142,M143,M143,M109,M73,M74,M25]
private def ML140 : List Mass := [M17,M96,M96,M97,M97,M97,M97,M97,M97,M97,M144,M144,M144,M144,M144,M145,M145,M145,M145,M145,M146,M146,M110,M76,M77,M33]
private abbrev HS88 : Fin 5 → Shape := ![⟨390,542,122,9130⟩,⟨390,542,122,6328⟩,⟨516,718,162,8440⟩,⟨952,1327,299,15758⟩,⟨2868,3997,899,46364⟩]
private def ML141 : List Mass := [M0,M98,M99,M100,M101,M102,M34,M35,M35,M36,M37,M37,M37,M38,M38,M38,M38,M39,M39,M39,M40,M41,M42,M70,M71]
private abbrev HS89 : Fin 5 → Shape := ![⟨334,465,105,6288⟩,⟨516,718,162,10768⟩,⟨516,718,162,9906⟩,⟨952,1327,299,18470⟩,⟨2868,3997,899,54254⟩]
private abbrev M147 : Mass := ![12931, 187060, 841764, 4916111]
private abbrev M148 : Mass := ![12931, 187060, 841764, 4861752]
private abbrev M149 : Mass := ![12261, 181519, 841764, 4861752]
private abbrev M150 : Mass := ![4360, 57408, 370387, 2001987]
private abbrev M151 : Mass := ![3722, 56290, 363156, 2001987]
private def ML142 : List Mass := [M78,M147,M148,M149,M150,M151,M132,M133,M133,M134,M135,M135,M135,M136,M136,M136,M136,M137,M137,M137,M138,M139,M140,M63,M64]
private abbrev M152 : Mass := ![10768, 556, 162, 0]
private def ML143 : List Mass := [M17,M152,M152,M45,M45,M45,M45,M45,M45,M45,M45,M45,M45,M45,M45,M142,M142,M142,M142,M142,M143,M143,M65,M66,M66,M25]
private abbrev M153 : Mass := ![0, 0, 10768, 718]
private def ML144 : List Mass := [M17,M153,M153,M48,M48,M48,M48,M48,M48,M48,M48,M48,M48,M48,M48,M145,M145,M145,M145,M145,M146,M146,M67,M68,M68,M33]
private abbrev W39 : List (Option ℕ) := [some 0,some 0,some 0,none,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,some 1,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,none,none,none,some 0,some 0,some 4,some 3,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 7,some 6,none,none,none,none,none,none,none,none,some 1,some 1,some 14,some 13,some 2,none,none,none,some 4,none,none,none,none,some 14,some 85,some 83,some 15,none,none,none]
private abbrev HS90 : Fin 5 → Shape := ![⟨334,465,105,6288⟩,⟨516,718,162,10768⟩,⟨516,718,162,9906⟩,⟨952,1327,299,18470⟩,⟨2868,3997,899,46364⟩]
private def ML145 : List Mass := [M78,M147,M148,M149,M150,M151,M132,M133,M133,M134,M135,M135,M135,M136,M136,M136,M136,M137,M137,M137,M138,M139,M140,M70,M71]
private def ML146 : List Mass := [M17,M152,M152,M45,M45,M45,M45,M45,M45,M45,M45,M45,M45,M45,M45,M142,M142,M142,M142,M142,M143,M143,M109,M73,M74,M25]
private def ML147 : List Mass := [M17,M153,M153,M48,M48,M48,M48,M48,M48,M48,M48,M48,M48,M48,M48,M145,M145,M145,M145,M145,M146,M146,M110,M76,M77,M33]
private abbrev W40 : List (Option ℕ) := [some 0,some 0,some 0,none,none,none,none,some 0,some 0,some 0,none,none,some 0,some 0,some 1,some 1,some 0,some 0,some 1,none,some 0,some 0,some 2,some 2,some 0,some 0,some 2,none,none,none,none,none,some 0,none,none,none,some 0,some 0,some 4,some 3,none,none,none,none,none,none,none,none,none,none,none,some 3,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 0,some 7,some 6,none,none,none,none,none,none,none,none,some 1,some 1,some 14,some 13,some 2,none,none,none,some 4,none,none,none,none,some 14,some 87,some 87,some 15,none,none,none]
private abbrev HS91 : Fin 5 → Shape := ![⟨334,465,105,5354⟩,⟨516,718,162,10768⟩,⟨516,718,162,8440⟩,⟨952,1327,299,15758⟩,⟨2868,3997,899,46364⟩]
private abbrev M154 : Mass := ![12931, 187060, 841764, 4769969]
private abbrev M155 : Mass := ![12261, 181519, 841764, 4769969]
private def ML148 : List Mass := [M53,M154,M154,M155,M150,M151,M34,M35,M35,M36,M37,M37,M37,M38,M38,M38,M38,M39,M39,M39,M40,M41,M42,M70,M71]
private def ML149 : List Mass := [M17,M152,M152,M45,M45,M45,M45,M45,M45,M45,M45,M45,M45,M45,M45,M46,M46,M46,M46,M46,M47,M47,M109,M73,M74,M25]
private def ML150 : List Mass := [M17,M153,M153,M48,M48,M48,M48,M48,M48,M48,M48,M48,M48,M48,M48,M49,M49,M49,M49,M49,M50,M50,M110,M76,M77,M33]

section Prof_p_0_0_0_0_0
def p_0_0_0_0_0 : Profile := ⟨HS0, ML0, [], [], ![0, 0, 0, 0], 0, 0, 271, 6087⟩
private def p_0_0_0_0_0_seedTab (i : ℕ) : Mass := ML1.getD i (fun _ => 0)
private theorem p_0_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_0_0_0_0_0.cutWeight 0) i k = p_0_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_0_0_0_0_0.cutWeight 0) p_0_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_0_0_0_0_0_seedLimit_eq : p_0_0_0_0_0.seedLimit = (392005815302 / 361 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_0_0_0_0_0.cutWeight 0) p_0_0_0_0_0.history p_0_0_0_0_0_seedTab p_0_0_0_0_0_seedRun]; decide +kernel
private def p_0_0_0_0_0_pointTab (i : ℕ) : Mass := ML2.getD i (fun _ => 0)
private theorem p_0_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_0_0_0_0_0.cutWeight 2) i k = p_0_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_0_0_0_0_0.cutWeight 2) p_0_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_0_0_0_0_0_pointLimit_eq : p_0_0_0_0_0.pointLimit = 331630612355 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_0_0_0_0_0.cutWeight 2) (fun _ => p_0_0_0_0_0.initialMass) p_0_0_0_0_0_pointTab p_0_0_0_0_0_pointRun]; decide +kernel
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

section Prof_p_12_12_12_0_0
def p_12_12_12_0_0 : Profile := ⟨HS1, ML3, [], [], ![0, 0, 0, 0], 0, 0, 271, 6087⟩
private def p_12_12_12_0_0_seedTab (i : ℕ) : Mass := ML4.getD i (fun _ => 0)
private theorem p_12_12_12_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_12_12_12_0_0.cutWeight 0) i k = p_12_12_12_0_0_seedTab i k := running_eq_table_fast 25 (p_12_12_12_0_0.cutWeight 0) p_12_12_12_0_0_seedTab (by decide) (by decide +kernel)
theorem p_12_12_12_0_0_seedLimit_eq : p_12_12_12_0_0.seedLimit = (360368062297 / 361 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_12_12_12_0_0.cutWeight 0) p_12_12_12_0_0.history p_12_12_12_0_0_seedTab p_12_12_12_0_0_seedRun]; decide +kernel
private def p_12_12_12_0_0_pointTab (i : ℕ) : Mass := ML5.getD i (fun _ => 0)
private theorem p_12_12_12_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_12_12_12_0_0.cutWeight 2) i k = p_12_12_12_0_0_pointTab i k := running_eq_table_fast 25 (p_12_12_12_0_0.cutWeight 2) p_12_12_12_0_0_pointTab (by decide) (by decide +kernel)
theorem p_12_12_12_0_0_pointLimit_eq : p_12_12_12_0_0.pointLimit = 331630612355 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_12_12_12_0_0.cutWeight 2) (fun _ => p_12_12_12_0_0.initialMass) p_12_12_12_0_0_pointTab p_12_12_12_0_0_pointRun]; decide +kernel
theorem p_12_12_12_0_0_valid : p_12_12_12_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_12_12_12_0_0 W1 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_12_12_12_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_12_12_12_0_0

section Prof_p_13_12_12_0_0
def p_13_12_12_0_0 : Profile := ⟨HS2, ML6, [], [], ![0, 0, 0, 0], 0, 0, 271, 6087⟩
private def p_13_12_12_0_0_seedTab (i : ℕ) : Mass := ML4.getD i (fun _ => 0)
private theorem p_13_12_12_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_13_12_12_0_0.cutWeight 0) i k = p_13_12_12_0_0_seedTab i k := running_eq_table_fast 25 (p_13_12_12_0_0.cutWeight 0) p_13_12_12_0_0_seedTab (by decide) (by decide +kernel)
theorem p_13_12_12_0_0_seedLimit_eq : p_13_12_12_0_0.seedLimit = (358118385385 / 361 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_13_12_12_0_0.cutWeight 0) p_13_12_12_0_0.history p_13_12_12_0_0_seedTab p_13_12_12_0_0_seedRun]; decide +kernel
private def p_13_12_12_0_0_pointTab (i : ℕ) : Mass := ML5.getD i (fun _ => 0)
private theorem p_13_12_12_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_13_12_12_0_0.cutWeight 2) i k = p_13_12_12_0_0_pointTab i k := running_eq_table_fast 25 (p_13_12_12_0_0.cutWeight 2) p_13_12_12_0_0_pointTab (by decide) (by decide +kernel)
theorem p_13_12_12_0_0_pointLimit_eq : p_13_12_12_0_0.pointLimit = 319949376719 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_13_12_12_0_0.cutWeight 2) (fun _ => p_13_12_12_0_0.initialMass) p_13_12_12_0_0_pointTab p_13_12_12_0_0_pointRun]; decide +kernel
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
def p_13_13_13_0_0 : Profile := ⟨HS3, ML7, [], [], ![0, 0, 0, 0], 0, 0, 271, 6087⟩
private def p_13_13_13_0_0_seedTab (i : ℕ) : Mass := ML4.getD i (fun _ => 0)
private theorem p_13_13_13_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_13_13_13_0_0.cutWeight 0) i k = p_13_13_13_0_0_seedTab i k := running_eq_table_fast 25 (p_13_13_13_0_0.cutWeight 0) p_13_13_13_0_0_seedTab (by decide) (by decide +kernel)
theorem p_13_13_13_0_0_seedLimit_eq : p_13_13_13_0_0.seedLimit = (354778528905 / 361 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_13_13_13_0_0.cutWeight 0) p_13_13_13_0_0.history p_13_13_13_0_0_seedTab p_13_13_13_0_0_seedRun]; decide +kernel
private def p_13_13_13_0_0_pointTab (i : ℕ) : Mass := ML5.getD i (fun _ => 0)
private theorem p_13_13_13_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_13_13_13_0_0.cutWeight 2) i k = p_13_13_13_0_0_pointTab i k := running_eq_table_fast 25 (p_13_13_13_0_0.cutWeight 2) p_13_13_13_0_0_pointTab (by decide) (by decide +kernel)
theorem p_13_13_13_0_0_pointLimit_eq : p_13_13_13_0_0.pointLimit = 302607486279 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_13_13_13_0_0.cutWeight 2) (fun _ => p_13_13_13_0_0.initialMass) p_13_13_13_0_0_pointTab p_13_13_13_0_0_pointRun]; decide +kernel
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

section Prof_p_16_0_0_0_0
def p_16_0_0_0_0 : Profile := ⟨HS4, ML8, [], [], ![0, 0, 0, 0], 0, 0, 271, 5506⟩
private def p_16_0_0_0_0_seedTab (i : ℕ) : Mass := ML9.getD i (fun _ => 0)
private theorem p_16_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_16_0_0_0_0.cutWeight 0) i k = p_16_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_16_0_0_0_0.cutWeight 0) p_16_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_16_0_0_0_0_seedLimit_eq : p_16_0_0_0_0.seedLimit = (3129741568787 / 2888 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_16_0_0_0_0.cutWeight 0) p_16_0_0_0_0.history p_16_0_0_0_0_seedTab p_16_0_0_0_0_seedRun]; decide +kernel
private def p_16_0_0_0_0_pointTab (i : ℕ) : Mass := ML10.getD i (fun _ => 0)
private theorem p_16_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_16_0_0_0_0.cutWeight 2) i k = p_16_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_16_0_0_0_0.cutWeight 2) p_16_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_16_0_0_0_0_pointLimit_eq : p_16_0_0_0_0.pointLimit = 331630612355 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_16_0_0_0_0.cutWeight 2) (fun _ => p_16_0_0_0_0.initialMass) p_16_0_0_0_0_pointTab p_16_0_0_0_0_pointRun]; decide +kernel
theorem p_16_0_0_0_0_valid : p_16_0_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_16_0_0_0_0 W4 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_16_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_16_0_0_0_0

section Prof_p_16_16_0_0_0
def p_16_16_0_0_0 : Profile := ⟨HS5, ML11, [], [], ![0, 0, 0, 0], 0, 0, 271, 4927⟩
private def p_16_16_0_0_0_seedTab (i : ℕ) : Mass := ML12.getD i (fun _ => 0)
private theorem p_16_16_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_16_16_0_0_0.cutWeight 0) i k = p_16_16_0_0_0_seedTab i k := running_eq_table_fast 25 (p_16_16_0_0_0.cutWeight 0) p_16_16_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_16_16_0_0_0_seedLimit_eq : p_16_16_0_0_0.seedLimit = (3119083082935 / 2888 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_16_16_0_0_0.cutWeight 0) p_16_16_0_0_0.history p_16_16_0_0_0_seedTab p_16_16_0_0_0_seedRun]; decide +kernel
private def p_16_16_0_0_0_pointTab (i : ℕ) : Mass := ML13.getD i (fun _ => 0)
private theorem p_16_16_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_16_16_0_0_0.cutWeight 2) i k = p_16_16_0_0_0_pointTab i k := running_eq_table_fast 25 (p_16_16_0_0_0.cutWeight 2) p_16_16_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_16_16_0_0_0_pointLimit_eq : p_16_16_0_0_0.pointLimit = 331630612355 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_16_16_0_0_0.cutWeight 2) (fun _ => p_16_16_0_0_0.initialMass) p_16_16_0_0_0_pointTab p_16_16_0_0_0_pointRun]; decide +kernel
theorem p_16_16_0_0_0_valid : p_16_16_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_16_16_0_0_0 W5 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_16_16_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_16_16_0_0_0

section Prof_p_16_16_16_0_0
def p_16_16_16_0_0 : Profile := ⟨HS6, ML14, [], [], ![0, 0, 0, 0], 0, 0, 271, 4544⟩
private def p_16_16_16_0_0_seedTab (i : ℕ) : Mass := ML15.getD i (fun _ => 0)
private theorem p_16_16_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_16_16_16_0_0.cutWeight 0) i k = p_16_16_16_0_0_seedTab i k := running_eq_table_fast 25 (p_16_16_16_0_0.cutWeight 0) p_16_16_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_16_16_16_0_0_seedLimit_eq : p_16_16_16_0_0.seedLimit = (778075425393 / 722 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_16_16_16_0_0.cutWeight 0) p_16_16_16_0_0.history p_16_16_16_0_0_seedTab p_16_16_16_0_0_seedRun]; decide +kernel
private def p_16_16_16_0_0_pointTab (i : ℕ) : Mass := ML16.getD i (fun _ => 0)
private theorem p_16_16_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_16_16_16_0_0.cutWeight 2) i k = p_16_16_16_0_0_pointTab i k := running_eq_table_fast 25 (p_16_16_16_0_0.cutWeight 2) p_16_16_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_16_16_16_0_0_pointLimit_eq : p_16_16_16_0_0.pointLimit = 331630612355 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_16_16_16_0_0.cutWeight 2) (fun _ => p_16_16_16_0_0.initialMass) p_16_16_16_0_0_pointTab p_16_16_16_0_0_pointRun]; decide +kernel
theorem p_16_16_16_0_0_valid : p_16_16_16_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_16_16_16_0_0 W6 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_16_16_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_16_16_16_0_0

section Prof_p_17_0_0_0_0
def p_17_0_0_0_0 : Profile := ⟨HS7, ML17, [], [], ![0, 0, 0, 0], 0, 0, 271, 5506⟩
private def p_17_0_0_0_0_seedTab (i : ℕ) : Mass := ML9.getD i (fun _ => 0)
private theorem p_17_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_0_0_0_0.cutWeight 0) i k = p_17_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_17_0_0_0_0.cutWeight 0) p_17_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_17_0_0_0_0_seedLimit_eq : p_17_0_0_0_0.seedLimit = (3111744153491 / 2888 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_17_0_0_0_0.cutWeight 0) p_17_0_0_0_0.history p_17_0_0_0_0_seedTab p_17_0_0_0_0_seedRun]; decide +kernel
private def p_17_0_0_0_0_pointTab (i : ℕ) : Mass := ML10.getD i (fun _ => 0)
private theorem p_17_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_0_0_0_0.cutWeight 2) i k = p_17_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_17_0_0_0_0.cutWeight 2) p_17_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_17_0_0_0_0_pointLimit_eq : p_17_0_0_0_0.pointLimit = 319949376719 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_17_0_0_0_0.cutWeight 2) (fun _ => p_17_0_0_0_0.initialMass) p_17_0_0_0_0_pointTab p_17_0_0_0_0_pointRun]; decide +kernel
theorem p_17_0_0_0_0_valid : p_17_0_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_17_0_0_0_0 W7 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_17_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_17_0_0_0_0

section Prof_p_17_16_0_0_0
def p_17_16_0_0_0 : Profile := ⟨HS8, ML18, [], [], ![0, 0, 0, 0], 0, 0, 271, 4927⟩
private def p_17_16_0_0_0_seedTab (i : ℕ) : Mass := ML12.getD i (fun _ => 0)
private theorem p_17_16_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_16_0_0_0.cutWeight 0) i k = p_17_16_0_0_0_seedTab i k := running_eq_table_fast 25 (p_17_16_0_0_0.cutWeight 0) p_17_16_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_17_16_0_0_0_seedLimit_eq : p_17_16_0_0_0.seedLimit = (3101085667639 / 2888 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_17_16_0_0_0.cutWeight 0) p_17_16_0_0_0.history p_17_16_0_0_0_seedTab p_17_16_0_0_0_seedRun]; decide +kernel
private def p_17_16_0_0_0_pointTab (i : ℕ) : Mass := ML13.getD i (fun _ => 0)
private theorem p_17_16_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_16_0_0_0.cutWeight 2) i k = p_17_16_0_0_0_pointTab i k := running_eq_table_fast 25 (p_17_16_0_0_0.cutWeight 2) p_17_16_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_17_16_0_0_0_pointLimit_eq : p_17_16_0_0_0.pointLimit = 319949376719 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_17_16_0_0_0.cutWeight 2) (fun _ => p_17_16_0_0_0.initialMass) p_17_16_0_0_0_pointTab p_17_16_0_0_0_pointRun]; decide +kernel
theorem p_17_16_0_0_0_valid : p_17_16_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_17_16_0_0_0 W8 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_17_16_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_17_16_0_0_0

section Prof_p_17_16_16_0_0
def p_17_16_16_0_0 : Profile := ⟨HS9, ML19, [], [], ![0, 0, 0, 0], 0, 0, 271, 4544⟩
private def p_17_16_16_0_0_seedTab (i : ℕ) : Mass := ML15.getD i (fun _ => 0)
private theorem p_17_16_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_16_16_0_0.cutWeight 0) i k = p_17_16_16_0_0_seedTab i k := running_eq_table_fast 25 (p_17_16_16_0_0.cutWeight 0) p_17_16_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_17_16_16_0_0_seedLimit_eq : p_17_16_16_0_0.seedLimit = (773576071569 / 722 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_17_16_16_0_0.cutWeight 0) p_17_16_16_0_0.history p_17_16_16_0_0_seedTab p_17_16_16_0_0_seedRun]; decide +kernel
private def p_17_16_16_0_0_pointTab (i : ℕ) : Mass := ML16.getD i (fun _ => 0)
private theorem p_17_16_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_16_16_0_0.cutWeight 2) i k = p_17_16_16_0_0_pointTab i k := running_eq_table_fast 25 (p_17_16_16_0_0.cutWeight 2) p_17_16_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_17_16_16_0_0_pointLimit_eq : p_17_16_16_0_0.pointLimit = 319949376719 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_17_16_16_0_0.cutWeight 2) (fun _ => p_17_16_16_0_0.initialMass) p_17_16_16_0_0_pointTab p_17_16_16_0_0_pointRun]; decide +kernel
theorem p_17_16_16_0_0_valid : p_17_16_16_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_17_16_16_0_0 W9 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_17_16_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_17_16_16_0_0

section Prof_p_17_17_0_0_0
def p_17_17_0_0_0 : Profile := ⟨HS10, ML20, [], [], ![0, 0, 0, 0], 0, 0, 271, 4927⟩
private def p_17_17_0_0_0_seedTab (i : ℕ) : Mass := ML12.getD i (fun _ => 0)
private theorem p_17_17_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_17_0_0_0.cutWeight 0) i k = p_17_17_0_0_0_seedTab i k := running_eq_table_fast 25 (p_17_17_0_0_0.cutWeight 0) p_17_17_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_17_17_0_0_0_seedLimit_eq : p_17_17_0_0_0.seedLimit = (3083264697591 / 2888 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_17_17_0_0_0.cutWeight 0) p_17_17_0_0_0.history p_17_17_0_0_0_seedTab p_17_17_0_0_0_seedRun]; decide +kernel
private def p_17_17_0_0_0_pointTab (i : ℕ) : Mass := ML13.getD i (fun _ => 0)
private theorem p_17_17_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_17_0_0_0.cutWeight 2) i k = p_17_17_0_0_0_pointTab i k := running_eq_table_fast 25 (p_17_17_0_0_0.cutWeight 2) p_17_17_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_17_17_0_0_0_pointLimit_eq : p_17_17_0_0_0.pointLimit = 308382663001 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_17_17_0_0_0.cutWeight 2) (fun _ => p_17_17_0_0_0.initialMass) p_17_17_0_0_0_pointTab p_17_17_0_0_0_pointRun]; decide +kernel
theorem p_17_17_0_0_0_valid : p_17_17_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_17_17_0_0_0 W8 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_17_17_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_17_17_0_0_0

section Prof_p_17_17_16_0_0
def p_17_17_16_0_0 : Profile := ⟨HS11, ML21, [], [], ![0, 0, 0, 0], 0, 0, 271, 4544⟩
private def p_17_17_16_0_0_seedTab (i : ℕ) : Mass := ML15.getD i (fun _ => 0)
private theorem p_17_17_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_17_16_0_0.cutWeight 0) i k = p_17_17_16_0_0_seedTab i k := running_eq_table_fast 25 (p_17_17_16_0_0.cutWeight 0) p_17_17_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_17_17_16_0_0_seedLimit_eq : p_17_17_16_0_0.seedLimit = (769120829057 / 722 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_17_17_16_0_0.cutWeight 0) p_17_17_16_0_0.history p_17_17_16_0_0_seedTab p_17_17_16_0_0_seedRun]; decide +kernel
private def p_17_17_16_0_0_pointTab (i : ℕ) : Mass := ML16.getD i (fun _ => 0)
private theorem p_17_17_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_17_16_0_0.cutWeight 2) i k = p_17_17_16_0_0_pointTab i k := running_eq_table_fast 25 (p_17_17_16_0_0.cutWeight 2) p_17_17_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_17_17_16_0_0_pointLimit_eq : p_17_17_16_0_0.pointLimit = 308382663001 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_17_17_16_0_0.cutWeight 2) (fun _ => p_17_17_16_0_0.initialMass) p_17_17_16_0_0_pointTab p_17_17_16_0_0_pointRun]; decide +kernel
theorem p_17_17_16_0_0_valid : p_17_17_16_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_17_17_16_0_0 W9 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_17_17_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_17_17_16_0_0

section Prof_p_17_17_17_0_0
def p_17_17_17_0_0 : Profile := ⟨HS12, ML22, [], [], ![0, 0, 0, 0], 0, 0, 271, 4544⟩
private def p_17_17_17_0_0_seedTab (i : ℕ) : Mass := ML15.getD i (fun _ => 0)
private theorem p_17_17_17_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_17_17_0_0.cutWeight 0) i k = p_17_17_17_0_0_seedTab i k := running_eq_table_fast 25 (p_17_17_17_0_0.cutWeight 0) p_17_17_17_0_0_seedTab (by decide) (by decide +kernel)
theorem p_17_17_17_0_0_seedLimit_eq : p_17_17_17_0_0.seedLimit = (766896358609 / 722 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_17_17_17_0_0.cutWeight 0) p_17_17_17_0_0.history p_17_17_17_0_0_seedTab p_17_17_17_0_0_seedRun]; decide +kernel
private def p_17_17_17_0_0_pointTab (i : ℕ) : Mass := ML16.getD i (fun _ => 0)
private theorem p_17_17_17_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_17_17_0_0.cutWeight 2) i k = p_17_17_17_0_0_pointTab i k := running_eq_table_fast 25 (p_17_17_17_0_0.cutWeight 2) p_17_17_17_0_0_pointTab (by decide) (by decide +kernel)
theorem p_17_17_17_0_0_pointLimit_eq : p_17_17_17_0_0.pointLimit = 302607486279 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_17_17_17_0_0.cutWeight 2) (fun _ => p_17_17_17_0_0.initialMass) p_17_17_17_0_0_pointTab p_17_17_17_0_0_pointRun]; decide +kernel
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
def p_17_17_1_0_0 : Profile := ⟨HS13, ML23, [], [], ![0, 0, 0, 0], 0, 0, 271, 4927⟩
private def p_17_17_1_0_0_seedTab (i : ℕ) : Mass := ML12.getD i (fun _ => 0)
private theorem p_17_17_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_17_1_0_0.cutWeight 0) i k = p_17_17_1_0_0_seedTab i k := running_eq_table_fast 25 (p_17_17_1_0_0.cutWeight 0) p_17_17_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_17_17_1_0_0_seedLimit_eq : p_17_17_1_0_0.seedLimit = (3074366815799 / 2888 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_17_17_1_0_0.cutWeight 0) p_17_17_1_0_0.history p_17_17_1_0_0_seedTab p_17_17_1_0_0_seedRun]; decide +kernel
private def p_17_17_1_0_0_pointTab (i : ℕ) : Mass := ML13.getD i (fun _ => 0)
private theorem p_17_17_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_17_1_0_0.cutWeight 2) i k = p_17_17_1_0_0_pointTab i k := running_eq_table_fast 25 (p_17_17_1_0_0.cutWeight 2) p_17_17_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_17_17_1_0_0_pointLimit_eq : p_17_17_1_0_0.pointLimit = 302607486279 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_17_17_1_0_0.cutWeight 2) (fun _ => p_17_17_1_0_0.initialMass) p_17_17_1_0_0_pointTab p_17_17_1_0_0_pointRun]; decide +kernel
theorem p_17_17_1_0_0_valid : p_17_17_1_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_17_17_1_0_0 W11 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_17_17_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_17_17_1_0_0

section Prof_p_17_1_0_0_0
def p_17_1_0_0_0 : Profile := ⟨HS14, ML24, [], [], ![0, 0, 0, 0], 0, 0, 271, 5506⟩
private def p_17_1_0_0_0_seedTab (i : ℕ) : Mass := ML9.getD i (fun _ => 0)
private theorem p_17_1_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_1_0_0_0.cutWeight 0) i k = p_17_1_0_0_0_seedTab i k := running_eq_table_fast 25 (p_17_1_0_0_0.cutWeight 0) p_17_1_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_17_1_0_0_0_seedLimit_eq : p_17_1_0_0_0.seedLimit = (3093923183443 / 2888 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_17_1_0_0_0.cutWeight 0) p_17_1_0_0_0.history p_17_1_0_0_0_seedTab p_17_1_0_0_0_seedRun]; decide +kernel
private def p_17_1_0_0_0_pointTab (i : ℕ) : Mass := ML10.getD i (fun _ => 0)
private theorem p_17_1_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_1_0_0_0.cutWeight 2) i k = p_17_1_0_0_0_pointTab i k := running_eq_table_fast 25 (p_17_1_0_0_0.cutWeight 2) p_17_1_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_17_1_0_0_0_pointLimit_eq : p_17_1_0_0_0.pointLimit = 308382663001 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_17_1_0_0_0.cutWeight 2) (fun _ => p_17_1_0_0_0.initialMass) p_17_1_0_0_0_pointTab p_17_1_0_0_0_pointRun]; decide +kernel
theorem p_17_1_0_0_0_valid : p_17_1_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_17_1_0_0_0 W7 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_17_1_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_17_1_0_0_0

section Prof_p_17_1_1_0_0
def p_17_1_1_0_0 : Profile := ⟨HS15, ML25, [], [], ![0, 0, 0, 0], 0, 0, 271, 5506⟩
private def p_17_1_1_0_0_seedTab (i : ℕ) : Mass := ML9.getD i (fun _ => 0)
private theorem p_17_1_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_1_1_0_0.cutWeight 0) i k = p_17_1_1_0_0_seedTab i k := running_eq_table_fast 25 (p_17_1_1_0_0.cutWeight 0) p_17_1_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_17_1_1_0_0_seedLimit_eq : p_17_1_1_0_0.seedLimit = (3085025301651 / 2888 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_17_1_1_0_0.cutWeight 0) p_17_1_1_0_0.history p_17_1_1_0_0_seedTab p_17_1_1_0_0_seedRun]; decide +kernel
private def p_17_1_1_0_0_pointTab (i : ℕ) : Mass := ML10.getD i (fun _ => 0)
private theorem p_17_1_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_1_1_0_0.cutWeight 2) i k = p_17_1_1_0_0_pointTab i k := running_eq_table_fast 25 (p_17_1_1_0_0.cutWeight 2) p_17_1_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_17_1_1_0_0_pointLimit_eq : p_17_1_1_0_0.pointLimit = 302607486279 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_17_1_1_0_0.cutWeight 2) (fun _ => p_17_1_1_0_0.initialMass) p_17_1_1_0_0_pointTab p_17_1_1_0_0_pointRun]; decide +kernel
theorem p_17_1_1_0_0_valid : p_17_1_1_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_17_1_1_0_0 W12 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_17_1_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_17_1_1_0_0

section Prof_p_18_16_0_0_0
def p_18_16_0_0_0 : Profile := ⟨HS16, ML26, [], [], ![0, 0, 0, 0], 0, 0, 271, 4927⟩
private def p_18_16_0_0_0_seedTab (i : ℕ) : Mass := ML27.getD i (fun _ => 0)
private theorem p_18_16_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_18_16_0_0_0.cutWeight 0) i k = p_18_16_0_0_0_seedTab i k := running_eq_table_fast 25 (p_18_16_0_0_0.cutWeight 0) p_18_16_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_18_16_0_0_0_seedLimit_eq : p_18_16_0_0_0.seedLimit = (2963003872311 / 2888 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_18_16_0_0_0.cutWeight 0) p_18_16_0_0_0.history p_18_16_0_0_0_seedTab p_18_16_0_0_0_seedRun]; decide +kernel
private def p_18_16_0_0_0_pointTab (i : ℕ) : Mass := ML28.getD i (fun _ => 0)
private theorem p_18_16_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_18_16_0_0_0.cutWeight 2) i k = p_18_16_0_0_0_pointTab i k := running_eq_table_fast 25 (p_18_16_0_0_0.cutWeight 2) p_18_16_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_18_16_0_0_0_pointLimit_eq : p_18_16_0_0_0.pointLimit = 331630612355 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_18_16_0_0_0.cutWeight 2) (fun _ => p_18_16_0_0_0.initialMass) p_18_16_0_0_0_pointTab p_18_16_0_0_0_pointRun]; decide +kernel
theorem p_18_16_0_0_0_valid : p_18_16_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_18_16_0_0_0 W13 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_18_16_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_18_16_0_0_0

section Prof_p_18_18_0_0_0
def p_18_18_0_0_0 : Profile := ⟨HS17, ML29, [], [], ![0, 0, 0, 0], 0, 0, 271, 4927⟩
private def p_18_18_0_0_0_seedTab (i : ℕ) : Mass := ML30.getD i (fun _ => 0)
private theorem p_18_18_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_18_18_0_0_0.cutWeight 0) i k = p_18_18_0_0_0_seedTab i k := running_eq_table_fast 25 (p_18_18_0_0_0.cutWeight 0) p_18_18_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_18_18_0_0_0_seedLimit_eq : p_18_18_0_0_0.seedLimit = (2824430123511 / 2888 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_18_18_0_0_0.cutWeight 0) p_18_18_0_0_0.history p_18_18_0_0_0_seedTab p_18_18_0_0_0_seedRun]; decide +kernel
private def p_18_18_0_0_0_pointTab (i : ℕ) : Mass := ML31.getD i (fun _ => 0)
private theorem p_18_18_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_18_18_0_0_0.cutWeight 2) i k = p_18_18_0_0_0_pointTab i k := running_eq_table_fast 25 (p_18_18_0_0_0.cutWeight 2) p_18_18_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_18_18_0_0_0_pointLimit_eq : p_18_18_0_0_0.pointLimit = 331630612355 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_18_18_0_0_0.cutWeight 2) (fun _ => p_18_18_0_0_0.initialMass) p_18_18_0_0_0_pointTab p_18_18_0_0_0_pointRun]; decide +kernel
theorem p_18_18_0_0_0_valid : p_18_18_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_18_18_0_0_0 W13 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_18_18_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_18_18_0_0_0

section Prof_p_18_18_2_0_0
def p_18_18_2_0_0 : Profile := ⟨HS18, ML32, [], [], ![0, 0, 0, 0], 0, 0, 271, 4927⟩
private def p_18_18_2_0_0_seedTab (i : ℕ) : Mass := ML33.getD i (fun _ => 0)
private theorem p_18_18_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_18_18_2_0_0.cutWeight 0) i k = p_18_18_2_0_0_seedTab i k := running_eq_table_fast 25 (p_18_18_2_0_0.cutWeight 0) p_18_18_2_0_0_seedTab (by decide) (by decide +kernel)
theorem p_18_18_2_0_0_seedLimit_eq : p_18_18_2_0_0.seedLimit = (2740122807319 / 2888 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_18_18_2_0_0.cutWeight 0) p_18_18_2_0_0.history p_18_18_2_0_0_seedTab p_18_18_2_0_0_seedRun]; decide +kernel
private def p_18_18_2_0_0_pointTab (i : ℕ) : Mass := ML34.getD i (fun _ => 0)
private theorem p_18_18_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_18_18_2_0_0.cutWeight 2) i k = p_18_18_2_0_0_pointTab i k := running_eq_table_fast 25 (p_18_18_2_0_0.cutWeight 2) p_18_18_2_0_0_pointTab (by decide) (by decide +kernel)
theorem p_18_18_2_0_0_pointLimit_eq : p_18_18_2_0_0.pointLimit = 331630612355 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_18_18_2_0_0.cutWeight 2) (fun _ => p_18_18_2_0_0.initialMass) p_18_18_2_0_0_pointTab p_18_18_2_0_0_pointRun]; decide +kernel
theorem p_18_18_2_0_0_valid : p_18_18_2_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_18_18_2_0_0 W14 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_18_18_2_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_18_18_2_0_0

section Prof_p_18_2_0_0_0
def p_18_2_0_0_0 : Profile := ⟨HS19, ML35, [], [], ![0, 0, 0, 0], 0, 0, 271, 5506⟩
private def p_18_2_0_0_0_seedTab (i : ℕ) : Mass := ML36.getD i (fun _ => 0)
private theorem p_18_2_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_18_2_0_0_0.cutWeight 0) i k = p_18_2_0_0_0_seedTab i k := running_eq_table_fast 25 (p_18_2_0_0_0.cutWeight 0) p_18_2_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_18_2_0_0_0_seedLimit_eq : p_18_2_0_0_0.seedLimit = (2835088609363 / 2888 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_18_2_0_0_0.cutWeight 0) p_18_2_0_0_0.history p_18_2_0_0_0_seedTab p_18_2_0_0_0_seedRun]; decide +kernel
private def p_18_2_0_0_0_pointTab (i : ℕ) : Mass := ML37.getD i (fun _ => 0)
private theorem p_18_2_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_18_2_0_0_0.cutWeight 2) i k = p_18_2_0_0_0_pointTab i k := running_eq_table_fast 25 (p_18_2_0_0_0.cutWeight 2) p_18_2_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_18_2_0_0_0_pointLimit_eq : p_18_2_0_0_0.pointLimit = 331630612355 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_18_2_0_0_0.cutWeight 2) (fun _ => p_18_2_0_0_0.initialMass) p_18_2_0_0_0_pointTab p_18_2_0_0_0_pointRun]; decide +kernel
theorem p_18_2_0_0_0_valid : p_18_2_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_18_2_0_0_0 W15 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_18_2_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_18_2_0_0_0

section Prof_p_18_2_2_0_0
def p_18_2_2_0_0 : Profile := ⟨HS20, ML38, [], [], ![0, 0, 0, 0], 0, 0, 271, 5506⟩
private def p_18_2_2_0_0_seedTab (i : ℕ) : Mass := ML39.getD i (fun _ => 0)
private theorem p_18_2_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_18_2_2_0_0.cutWeight 0) i k = p_18_2_2_0_0_seedTab i k := running_eq_table_fast 25 (p_18_2_2_0_0.cutWeight 0) p_18_2_2_0_0_seedTab (by decide) (by decide +kernel)
theorem p_18_2_2_0_0_seedLimit_eq : p_18_2_2_0_0.seedLimit = (2750781293171 / 2888 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_18_2_2_0_0.cutWeight 0) p_18_2_2_0_0.history p_18_2_2_0_0_seedTab p_18_2_2_0_0_seedRun]; decide +kernel
private def p_18_2_2_0_0_pointTab (i : ℕ) : Mass := ML40.getD i (fun _ => 0)
private theorem p_18_2_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_18_2_2_0_0.cutWeight 2) i k = p_18_2_2_0_0_pointTab i k := running_eq_table_fast 25 (p_18_2_2_0_0.cutWeight 2) p_18_2_2_0_0_pointTab (by decide) (by decide +kernel)
theorem p_18_2_2_0_0_pointLimit_eq : p_18_2_2_0_0.pointLimit = 331630612355 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_18_2_2_0_0.cutWeight 2) (fun _ => p_18_2_2_0_0.initialMass) p_18_2_2_0_0_pointTab p_18_2_2_0_0_pointRun]; decide +kernel
theorem p_18_2_2_0_0_valid : p_18_2_2_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_18_2_2_0_0 W16 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_18_2_2_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_18_2_2_0_0

section Prof_p_19_0_0_0_0
def p_19_0_0_0_0 : Profile := ⟨HS21, ML41, [], [], ![0, 0, 0, 0], 0, 0, 271, 5506⟩
private def p_19_0_0_0_0_seedTab (i : ℕ) : Mass := ML42.getD i (fun _ => 0)
private theorem p_19_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_0_0_0_0.cutWeight 0) i k = p_19_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_19_0_0_0_0.cutWeight 0) p_19_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_0_0_0_0_seedLimit_eq : p_19_0_0_0_0.seedLimit = (2955664942867 / 2888 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_0_0_0_0.cutWeight 0) p_19_0_0_0_0.history p_19_0_0_0_0_seedTab p_19_0_0_0_0_seedRun]; decide +kernel
private def p_19_0_0_0_0_pointTab (i : ℕ) : Mass := ML43.getD i (fun _ => 0)
private theorem p_19_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_0_0_0_0.cutWeight 2) i k = p_19_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_19_0_0_0_0.cutWeight 2) p_19_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_0_0_0_0_pointLimit_eq : p_19_0_0_0_0.pointLimit = 319949376719 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_0_0_0_0.cutWeight 2) (fun _ => p_19_0_0_0_0.initialMass) p_19_0_0_0_0_pointTab p_19_0_0_0_0_pointRun]; decide +kernel
theorem p_19_0_0_0_0_valid : p_19_0_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_0_0_0_0 W15 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_0_0_0_0

section Prof_p_19_16_0_0_0
def p_19_16_0_0_0 : Profile := ⟨HS22, ML44, [], [], ![0, 0, 0, 0], 0, 0, 271, 4927⟩
private def p_19_16_0_0_0_seedTab (i : ℕ) : Mass := ML27.getD i (fun _ => 0)
private theorem p_19_16_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_16_0_0_0.cutWeight 0) i k = p_19_16_0_0_0_seedTab i k := running_eq_table_fast 25 (p_19_16_0_0_0.cutWeight 0) p_19_16_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_16_0_0_0_seedLimit_eq : p_19_16_0_0_0.seedLimit = (2945006457015 / 2888 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_16_0_0_0.cutWeight 0) p_19_16_0_0_0.history p_19_16_0_0_0_seedTab p_19_16_0_0_0_seedRun]; decide +kernel
private def p_19_16_0_0_0_pointTab (i : ℕ) : Mass := ML28.getD i (fun _ => 0)
private theorem p_19_16_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_16_0_0_0.cutWeight 2) i k = p_19_16_0_0_0_pointTab i k := running_eq_table_fast 25 (p_19_16_0_0_0.cutWeight 2) p_19_16_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_16_0_0_0_pointLimit_eq : p_19_16_0_0_0.pointLimit = 319949376719 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_16_0_0_0.cutWeight 2) (fun _ => p_19_16_0_0_0.initialMass) p_19_16_0_0_0_pointTab p_19_16_0_0_0_pointRun]; decide +kernel
theorem p_19_16_0_0_0_valid : p_19_16_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_16_0_0_0 W13 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_16_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_16_0_0_0

section Prof_p_19_16_16_0_0
def p_19_16_16_0_0 : Profile := ⟨HS23, ML45, [], [], ![0, 0, 0, 0], 0, 0, 271, 4544⟩
private def p_19_16_16_0_0_seedTab (i : ℕ) : Mass := ML46.getD i (fun _ => 0)
private theorem p_19_16_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_16_16_0_0.cutWeight 0) i k = p_19_16_16_0_0_seedTab i k := running_eq_table_fast 25 (p_19_16_16_0_0.cutWeight 0) p_19_16_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_16_16_0_0_seedLimit_eq : p_19_16_16_0_0.seedLimit = (734556268913 / 722 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_16_16_0_0.cutWeight 0) p_19_16_16_0_0.history p_19_16_16_0_0_seedTab p_19_16_16_0_0_seedRun]; decide +kernel
private def p_19_16_16_0_0_pointTab (i : ℕ) : Mass := ML47.getD i (fun _ => 0)
private theorem p_19_16_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_16_16_0_0.cutWeight 2) i k = p_19_16_16_0_0_pointTab i k := running_eq_table_fast 25 (p_19_16_16_0_0.cutWeight 2) p_19_16_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_16_16_0_0_pointLimit_eq : p_19_16_16_0_0.pointLimit = 319949376719 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_16_16_0_0.cutWeight 2) (fun _ => p_19_16_16_0_0.initialMass) p_19_16_16_0_0_pointTab p_19_16_16_0_0_pointRun]; decide +kernel
theorem p_19_16_16_0_0_valid : p_19_16_16_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_16_16_0_0 W17 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_16_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_16_16_0_0

section Prof_p_19_17_0_0_0
def p_19_17_0_0_0 : Profile := ⟨HS24, ML48, [], [], ![0, 0, 0, 0], 0, 0, 271, 4927⟩
private def p_19_17_0_0_0_seedTab (i : ℕ) : Mass := ML27.getD i (fun _ => 0)
private theorem p_19_17_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_17_0_0_0.cutWeight 0) i k = p_19_17_0_0_0_seedTab i k := running_eq_table_fast 25 (p_19_17_0_0_0.cutWeight 0) p_19_17_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_17_0_0_0_seedLimit_eq : p_19_17_0_0_0.seedLimit = (2927185486967 / 2888 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_17_0_0_0.cutWeight 0) p_19_17_0_0_0.history p_19_17_0_0_0_seedTab p_19_17_0_0_0_seedRun]; decide +kernel
private def p_19_17_0_0_0_pointTab (i : ℕ) : Mass := ML28.getD i (fun _ => 0)
private theorem p_19_17_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_17_0_0_0.cutWeight 2) i k = p_19_17_0_0_0_pointTab i k := running_eq_table_fast 25 (p_19_17_0_0_0.cutWeight 2) p_19_17_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_17_0_0_0_pointLimit_eq : p_19_17_0_0_0.pointLimit = 308382663001 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_17_0_0_0.cutWeight 2) (fun _ => p_19_17_0_0_0.initialMass) p_19_17_0_0_0_pointTab p_19_17_0_0_0_pointRun]; decide +kernel
theorem p_19_17_0_0_0_valid : p_19_17_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_17_0_0_0 W13 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_17_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_17_0_0_0

section Prof_p_19_17_16_0_0
def p_19_17_16_0_0 : Profile := ⟨HS25, ML49, [], [], ![0, 0, 0, 0], 0, 0, 271, 4544⟩
private def p_19_17_16_0_0_seedTab (i : ℕ) : Mass := ML46.getD i (fun _ => 0)
private theorem p_19_17_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_17_16_0_0.cutWeight 0) i k = p_19_17_16_0_0_seedTab i k := running_eq_table_fast 25 (p_19_17_16_0_0.cutWeight 0) p_19_17_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_17_16_0_0_seedLimit_eq : p_19_17_16_0_0.seedLimit = (730101026401 / 722 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_17_16_0_0.cutWeight 0) p_19_17_16_0_0.history p_19_17_16_0_0_seedTab p_19_17_16_0_0_seedRun]; decide +kernel
private def p_19_17_16_0_0_pointTab (i : ℕ) : Mass := ML47.getD i (fun _ => 0)
private theorem p_19_17_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_17_16_0_0.cutWeight 2) i k = p_19_17_16_0_0_pointTab i k := running_eq_table_fast 25 (p_19_17_16_0_0.cutWeight 2) p_19_17_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_17_16_0_0_pointLimit_eq : p_19_17_16_0_0.pointLimit = 308382663001 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_17_16_0_0.cutWeight 2) (fun _ => p_19_17_16_0_0.initialMass) p_19_17_16_0_0_pointTab p_19_17_16_0_0_pointRun]; decide +kernel
theorem p_19_17_16_0_0_valid : p_19_17_16_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_17_16_0_0 W17 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_17_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_17_16_0_0

section Prof_p_19_17_17_0_0
def p_19_17_17_0_0 : Profile := ⟨HS26, ML50, [], [], ![0, 0, 0, 0], 0, 0, 271, 4544⟩
private def p_19_17_17_0_0_seedTab (i : ℕ) : Mass := ML46.getD i (fun _ => 0)
private theorem p_19_17_17_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_17_17_0_0.cutWeight 0) i k = p_19_17_17_0_0_seedTab i k := running_eq_table_fast 25 (p_19_17_17_0_0.cutWeight 0) p_19_17_17_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_17_17_0_0_seedLimit_eq : p_19_17_17_0_0.seedLimit = (727876555953 / 722 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_17_17_0_0.cutWeight 0) p_19_17_17_0_0.history p_19_17_17_0_0_seedTab p_19_17_17_0_0_seedRun]; decide +kernel
private def p_19_17_17_0_0_pointTab (i : ℕ) : Mass := ML47.getD i (fun _ => 0)
private theorem p_19_17_17_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_17_17_0_0.cutWeight 2) i k = p_19_17_17_0_0_pointTab i k := running_eq_table_fast 25 (p_19_17_17_0_0.cutWeight 2) p_19_17_17_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_17_17_0_0_pointLimit_eq : p_19_17_17_0_0.pointLimit = 302607486279 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_17_17_0_0.cutWeight 2) (fun _ => p_19_17_17_0_0.initialMass) p_19_17_17_0_0_pointTab p_19_17_17_0_0_pointRun]; decide +kernel
theorem p_19_17_17_0_0_valid : p_19_17_17_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_17_17_0_0 W17 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_17_17_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_17_17_0_0

section Prof_p_19_17_1_0_0
def p_19_17_1_0_0 : Profile := ⟨HS27, ML51, [], [], ![0, 0, 0, 0], 0, 0, 271, 4927⟩
private def p_19_17_1_0_0_seedTab (i : ℕ) : Mass := ML27.getD i (fun _ => 0)
private theorem p_19_17_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_17_1_0_0.cutWeight 0) i k = p_19_17_1_0_0_seedTab i k := running_eq_table_fast 25 (p_19_17_1_0_0.cutWeight 0) p_19_17_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_17_1_0_0_seedLimit_eq : p_19_17_1_0_0.seedLimit = (2918287605175 / 2888 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_17_1_0_0.cutWeight 0) p_19_17_1_0_0.history p_19_17_1_0_0_seedTab p_19_17_1_0_0_seedRun]; decide +kernel
private def p_19_17_1_0_0_pointTab (i : ℕ) : Mass := ML28.getD i (fun _ => 0)
private theorem p_19_17_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_17_1_0_0.cutWeight 2) i k = p_19_17_1_0_0_pointTab i k := running_eq_table_fast 25 (p_19_17_1_0_0.cutWeight 2) p_19_17_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_17_1_0_0_pointLimit_eq : p_19_17_1_0_0.pointLimit = 302607486279 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_17_1_0_0.cutWeight 2) (fun _ => p_19_17_1_0_0.initialMass) p_19_17_1_0_0_pointTab p_19_17_1_0_0_pointRun]; decide +kernel
theorem p_19_17_1_0_0_valid : p_19_17_1_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_17_1_0_0 W13 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_17_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_17_1_0_0

section Prof_p_19_18_0_0_0
def p_19_18_0_0_0 : Profile := ⟨HS28, ML52, [], [], ![0, 0, 0, 0], 0, 0, 271, 4927⟩
private def p_19_18_0_0_0_seedTab (i : ℕ) : Mass := ML30.getD i (fun _ => 0)
private theorem p_19_18_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_18_0_0_0.cutWeight 0) i k = p_19_18_0_0_0_seedTab i k := running_eq_table_fast 25 (p_19_18_0_0_0.cutWeight 0) p_19_18_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_18_0_0_0_seedLimit_eq : p_19_18_0_0_0.seedLimit = (2806432708215 / 2888 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_18_0_0_0.cutWeight 0) p_19_18_0_0_0.history p_19_18_0_0_0_seedTab p_19_18_0_0_0_seedRun]; decide +kernel
private def p_19_18_0_0_0_pointTab (i : ℕ) : Mass := ML31.getD i (fun _ => 0)
private theorem p_19_18_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_18_0_0_0.cutWeight 2) i k = p_19_18_0_0_0_pointTab i k := running_eq_table_fast 25 (p_19_18_0_0_0.cutWeight 2) p_19_18_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_18_0_0_0_pointLimit_eq : p_19_18_0_0_0.pointLimit = 319949376719 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_18_0_0_0.cutWeight 2) (fun _ => p_19_18_0_0_0.initialMass) p_19_18_0_0_0_pointTab p_19_18_0_0_0_pointRun]; decide +kernel
theorem p_19_18_0_0_0_valid : p_19_18_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_18_0_0_0 W13 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_18_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_18_0_0_0

section Prof_p_19_18_16_0_0
def p_19_18_16_0_0 : Profile := ⟨HS29, ML53, [], [], ![0, 0, 0, 0], 0, 0, 271, 4544⟩
private def p_19_18_16_0_0_seedTab (i : ℕ) : Mass := ML54.getD i (fun _ => 0)
private theorem p_19_18_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_18_16_0_0.cutWeight 0) i k = p_19_18_16_0_0_seedTab i k := running_eq_table_fast 25 (p_19_18_16_0_0.cutWeight 0) p_19_18_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_18_16_0_0_seedLimit_eq : p_19_18_16_0_0.seedLimit = (699912831713 / 722 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_18_16_0_0.cutWeight 0) p_19_18_16_0_0.history p_19_18_16_0_0_seedTab p_19_18_16_0_0_seedRun]; decide +kernel
private def p_19_18_16_0_0_pointTab (i : ℕ) : Mass := ML55.getD i (fun _ => 0)
private theorem p_19_18_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_18_16_0_0.cutWeight 2) i k = p_19_18_16_0_0_pointTab i k := running_eq_table_fast 25 (p_19_18_16_0_0.cutWeight 2) p_19_18_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_18_16_0_0_pointLimit_eq : p_19_18_16_0_0.pointLimit = 319949376719 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_18_16_0_0.cutWeight 2) (fun _ => p_19_18_16_0_0.initialMass) p_19_18_16_0_0_pointTab p_19_18_16_0_0_pointRun]; decide +kernel
theorem p_19_18_16_0_0_valid : p_19_18_16_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_18_16_0_0 W17 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_18_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_18_16_0_0

section Prof_p_19_18_18_0_0
def p_19_18_18_0_0 : Profile := ⟨HS30, ML56, [], [], ![0, 0, 0, 0], 0, 0, 271, 4544⟩
private def p_19_18_18_0_0_seedTab (i : ℕ) : Mass := ML57.getD i (fun _ => 0)
private theorem p_19_18_18_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_18_18_0_0.cutWeight 0) i k = p_19_18_18_0_0_seedTab i k := running_eq_table_fast 25 (p_19_18_18_0_0.cutWeight 0) p_19_18_18_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_18_18_0_0_seedLimit_eq : p_19_18_18_0_0.seedLimit = (678836002665 / 722 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_18_18_0_0.cutWeight 0) p_19_18_18_0_0.history p_19_18_18_0_0_seedTab p_19_18_18_0_0_seedRun]; decide +kernel
private def p_19_18_18_0_0_pointTab (i : ℕ) : Mass := ML58.getD i (fun _ => 0)
private theorem p_19_18_18_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_18_18_0_0.cutWeight 2) i k = p_19_18_18_0_0_pointTab i k := running_eq_table_fast 25 (p_19_18_18_0_0.cutWeight 2) p_19_18_18_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_18_18_0_0_pointLimit_eq : p_19_18_18_0_0.pointLimit = 319949376719 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_18_18_0_0.cutWeight 2) (fun _ => p_19_18_18_0_0.initialMass) p_19_18_18_0_0_pointTab p_19_18_18_0_0_pointRun]; decide +kernel
theorem p_19_18_18_0_0_valid : p_19_18_18_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_18_18_0_0 W18 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_18_18_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_18_18_0_0

section Prof_p_19_18_2_0_0
def p_19_18_2_0_0 : Profile := ⟨HS31, ML59, [], [], ![0, 0, 0, 0], 0, 0, 271, 4927⟩
private def p_19_18_2_0_0_seedTab (i : ℕ) : Mass := ML33.getD i (fun _ => 0)
private theorem p_19_18_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_18_2_0_0.cutWeight 0) i k = p_19_18_2_0_0_seedTab i k := running_eq_table_fast 25 (p_19_18_2_0_0.cutWeight 0) p_19_18_2_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_18_2_0_0_seedLimit_eq : p_19_18_2_0_0.seedLimit = (2722125392023 / 2888 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_18_2_0_0.cutWeight 0) p_19_18_2_0_0.history p_19_18_2_0_0_seedTab p_19_18_2_0_0_seedRun]; decide +kernel
private def p_19_18_2_0_0_pointTab (i : ℕ) : Mass := ML34.getD i (fun _ => 0)
private theorem p_19_18_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_18_2_0_0.cutWeight 2) i k = p_19_18_2_0_0_pointTab i k := running_eq_table_fast 25 (p_19_18_2_0_0.cutWeight 2) p_19_18_2_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_18_2_0_0_pointLimit_eq : p_19_18_2_0_0.pointLimit = 319949376719 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_18_2_0_0.cutWeight 2) (fun _ => p_19_18_2_0_0.initialMass) p_19_18_2_0_0_pointTab p_19_18_2_0_0_pointRun]; decide +kernel
theorem p_19_18_2_0_0_valid : p_19_18_2_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_18_2_0_0 W14 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_18_2_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_18_2_0_0

section Prof_p_19_19_0_0_0
def p_19_19_0_0_0 : Profile := ⟨HS32, ML60, [], [], ![0, 0, 0, 0], 0, 0, 271, 4927⟩
private def p_19_19_0_0_0_seedTab (i : ℕ) : Mass := ML30.getD i (fun _ => 0)
private theorem p_19_19_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_0_0_0.cutWeight 0) i k = p_19_19_0_0_0_seedTab i k := running_eq_table_fast 25 (p_19_19_0_0_0.cutWeight 0) p_19_19_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_19_0_0_0_seedLimit_eq : p_19_19_0_0_0.seedLimit = (2788611738167 / 2888 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_19_0_0_0.cutWeight 0) p_19_19_0_0_0.history p_19_19_0_0_0_seedTab p_19_19_0_0_0_seedRun]; decide +kernel
private def p_19_19_0_0_0_pointTab (i : ℕ) : Mass := ML31.getD i (fun _ => 0)
private theorem p_19_19_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_0_0_0.cutWeight 2) i k = p_19_19_0_0_0_pointTab i k := running_eq_table_fast 25 (p_19_19_0_0_0.cutWeight 2) p_19_19_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_19_0_0_0_pointLimit_eq : p_19_19_0_0_0.pointLimit = 308382663001 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_19_0_0_0.cutWeight 2) (fun _ => p_19_19_0_0_0.initialMass) p_19_19_0_0_0_pointTab p_19_19_0_0_0_pointRun]; decide +kernel
theorem p_19_19_0_0_0_valid : p_19_19_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_19_0_0_0 W13 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_19_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_19_0_0_0

section Prof_p_19_19_16_0_0
def p_19_19_16_0_0 : Profile := ⟨HS33, ML61, [], [], ![0, 0, 0, 0], 0, 0, 271, 4544⟩
private def p_19_19_16_0_0_seedTab (i : ℕ) : Mass := ML54.getD i (fun _ => 0)
private theorem p_19_19_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_16_0_0.cutWeight 0) i k = p_19_19_16_0_0_seedTab i k := running_eq_table_fast 25 (p_19_19_16_0_0.cutWeight 0) p_19_19_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_19_16_0_0_seedLimit_eq : p_19_19_16_0_0.seedLimit = (695457589201 / 722 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_19_16_0_0.cutWeight 0) p_19_19_16_0_0.history p_19_19_16_0_0_seedTab p_19_19_16_0_0_seedRun]; decide +kernel
private def p_19_19_16_0_0_pointTab (i : ℕ) : Mass := ML55.getD i (fun _ => 0)
private theorem p_19_19_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_16_0_0.cutWeight 2) i k = p_19_19_16_0_0_pointTab i k := running_eq_table_fast 25 (p_19_19_16_0_0.cutWeight 2) p_19_19_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_19_16_0_0_pointLimit_eq : p_19_19_16_0_0.pointLimit = 308382663001 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_19_16_0_0.cutWeight 2) (fun _ => p_19_19_16_0_0.initialMass) p_19_19_16_0_0_pointTab p_19_19_16_0_0_pointRun]; decide +kernel
theorem p_19_19_16_0_0_valid : p_19_19_16_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_19_16_0_0 W17 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_19_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_19_16_0_0

section Prof_p_19_19_17_0_0
def p_19_19_17_0_0 : Profile := ⟨HS34, ML62, [], [], ![0, 0, 0, 0], 0, 0, 271, 4544⟩
private def p_19_19_17_0_0_seedTab (i : ℕ) : Mass := ML54.getD i (fun _ => 0)
private theorem p_19_19_17_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_17_0_0.cutWeight 0) i k = p_19_19_17_0_0_seedTab i k := running_eq_table_fast 25 (p_19_19_17_0_0.cutWeight 0) p_19_19_17_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_19_17_0_0_seedLimit_eq : p_19_19_17_0_0.seedLimit = (693233118753 / 722 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_19_17_0_0.cutWeight 0) p_19_19_17_0_0.history p_19_19_17_0_0_seedTab p_19_19_17_0_0_seedRun]; decide +kernel
private def p_19_19_17_0_0_pointTab (i : ℕ) : Mass := ML55.getD i (fun _ => 0)
private theorem p_19_19_17_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_17_0_0.cutWeight 2) i k = p_19_19_17_0_0_pointTab i k := running_eq_table_fast 25 (p_19_19_17_0_0.cutWeight 2) p_19_19_17_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_19_17_0_0_pointLimit_eq : p_19_19_17_0_0.pointLimit = 302607486279 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_19_17_0_0.cutWeight 2) (fun _ => p_19_19_17_0_0.initialMass) p_19_19_17_0_0_pointTab p_19_19_17_0_0_pointRun]; decide +kernel
theorem p_19_19_17_0_0_valid : p_19_19_17_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_19_17_0_0 W17 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_19_17_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_19_17_0_0

section Prof_p_19_19_18_0_0
def p_19_19_18_0_0 : Profile := ⟨HS35, ML63, [], [], ![0, 0, 0, 0], 0, 0, 271, 4544⟩
private def p_19_19_18_0_0_seedTab (i : ℕ) : Mass := ML57.getD i (fun _ => 0)
private theorem p_19_19_18_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_18_0_0.cutWeight 0) i k = p_19_19_18_0_0_seedTab i k := running_eq_table_fast 25 (p_19_19_18_0_0.cutWeight 0) p_19_19_18_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_19_18_0_0_seedLimit_eq : p_19_19_18_0_0.seedLimit = (674380760153 / 722 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_19_18_0_0.cutWeight 0) p_19_19_18_0_0.history p_19_19_18_0_0_seedTab p_19_19_18_0_0_seedRun]; decide +kernel
private def p_19_19_18_0_0_pointTab (i : ℕ) : Mass := ML58.getD i (fun _ => 0)
private theorem p_19_19_18_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_18_0_0.cutWeight 2) i k = p_19_19_18_0_0_pointTab i k := running_eq_table_fast 25 (p_19_19_18_0_0.cutWeight 2) p_19_19_18_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_19_18_0_0_pointLimit_eq : p_19_19_18_0_0.pointLimit = 308382663001 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_19_18_0_0.cutWeight 2) (fun _ => p_19_19_18_0_0.initialMass) p_19_19_18_0_0_pointTab p_19_19_18_0_0_pointRun]; decide +kernel
theorem p_19_19_18_0_0_valid : p_19_19_18_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_19_18_0_0 W18 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_19_18_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_19_18_0_0

section Prof_p_19_19_19_0_0
def p_19_19_19_0_0 : Profile := ⟨HS36, ML64, [], [], ![0, 0, 0, 0], 0, 0, 271, 4544⟩
private def p_19_19_19_0_0_seedTab (i : ℕ) : Mass := ML57.getD i (fun _ => 0)
private theorem p_19_19_19_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_19_0_0.cutWeight 0) i k = p_19_19_19_0_0_seedTab i k := running_eq_table_fast 25 (p_19_19_19_0_0.cutWeight 0) p_19_19_19_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_19_19_0_0_seedLimit_eq : p_19_19_19_0_0.seedLimit = (672156289705 / 722 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_19_19_0_0.cutWeight 0) p_19_19_19_0_0.history p_19_19_19_0_0_seedTab p_19_19_19_0_0_seedRun]; decide +kernel
private def p_19_19_19_0_0_pointTab (i : ℕ) : Mass := ML58.getD i (fun _ => 0)
private theorem p_19_19_19_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_19_0_0.cutWeight 2) i k = p_19_19_19_0_0_pointTab i k := running_eq_table_fast 25 (p_19_19_19_0_0.cutWeight 2) p_19_19_19_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_19_19_0_0_pointLimit_eq : p_19_19_19_0_0.pointLimit = 302607486279 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_19_19_0_0.cutWeight 2) (fun _ => p_19_19_19_0_0.initialMass) p_19_19_19_0_0_pointTab p_19_19_19_0_0_pointRun]; decide +kernel
theorem p_19_19_19_0_0_valid : p_19_19_19_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_19_19_0_0 W18 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_19_19_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_19_19_0_0

section Prof_p_19_19_1_0_0
def p_19_19_1_0_0 : Profile := ⟨HS37, ML65, [], [], ![0, 0, 0, 0], 0, 0, 271, 4927⟩
private def p_19_19_1_0_0_seedTab (i : ℕ) : Mass := ML30.getD i (fun _ => 0)
private theorem p_19_19_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_1_0_0.cutWeight 0) i k = p_19_19_1_0_0_seedTab i k := running_eq_table_fast 25 (p_19_19_1_0_0.cutWeight 0) p_19_19_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_19_1_0_0_seedLimit_eq : p_19_19_1_0_0.seedLimit = (2779713856375 / 2888 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_19_1_0_0.cutWeight 0) p_19_19_1_0_0.history p_19_19_1_0_0_seedTab p_19_19_1_0_0_seedRun]; decide +kernel
private def p_19_19_1_0_0_pointTab (i : ℕ) : Mass := ML31.getD i (fun _ => 0)
private theorem p_19_19_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_1_0_0.cutWeight 2) i k = p_19_19_1_0_0_pointTab i k := running_eq_table_fast 25 (p_19_19_1_0_0.cutWeight 2) p_19_19_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_19_1_0_0_pointLimit_eq : p_19_19_1_0_0.pointLimit = 302607486279 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_19_1_0_0.cutWeight 2) (fun _ => p_19_19_1_0_0.initialMass) p_19_19_1_0_0_pointTab p_19_19_1_0_0_pointRun]; decide +kernel
theorem p_19_19_1_0_0_valid : p_19_19_1_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_19_1_0_0 W13 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_19_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_19_1_0_0

section Prof_p_19_19_2_0_0
def p_19_19_2_0_0 : Profile := ⟨HS38, ML66, [], [], ![0, 0, 0, 0], 0, 0, 271, 4927⟩
private def p_19_19_2_0_0_seedTab (i : ℕ) : Mass := ML33.getD i (fun _ => 0)
private theorem p_19_19_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_2_0_0.cutWeight 0) i k = p_19_19_2_0_0_seedTab i k := running_eq_table_fast 25 (p_19_19_2_0_0.cutWeight 0) p_19_19_2_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_19_2_0_0_seedLimit_eq : p_19_19_2_0_0.seedLimit = (2704304421975 / 2888 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_19_2_0_0.cutWeight 0) p_19_19_2_0_0.history p_19_19_2_0_0_seedTab p_19_19_2_0_0_seedRun]; decide +kernel
private def p_19_19_2_0_0_pointTab (i : ℕ) : Mass := ML34.getD i (fun _ => 0)
private theorem p_19_19_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_2_0_0.cutWeight 2) i k = p_19_19_2_0_0_pointTab i k := running_eq_table_fast 25 (p_19_19_2_0_0.cutWeight 2) p_19_19_2_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_19_2_0_0_pointLimit_eq : p_19_19_2_0_0.pointLimit = 308382663001 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_19_2_0_0.cutWeight 2) (fun _ => p_19_19_2_0_0.initialMass) p_19_19_2_0_0_pointTab p_19_19_2_0_0_pointRun]; decide +kernel
theorem p_19_19_2_0_0_valid : p_19_19_2_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_19_2_0_0 W14 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_19_2_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_19_2_0_0

section Prof_p_19_19_3_0_0
def p_19_19_3_0_0 : Profile := ⟨HS39, ML67, [], [], ![0, 0, 0, 0], 0, 0, 271, 4927⟩
private def p_19_19_3_0_0_seedTab (i : ℕ) : Mass := ML33.getD i (fun _ => 0)
private theorem p_19_19_3_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_3_0_0.cutWeight 0) i k = p_19_19_3_0_0_seedTab i k := running_eq_table_fast 25 (p_19_19_3_0_0.cutWeight 0) p_19_19_3_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_19_3_0_0_seedLimit_eq : p_19_19_3_0_0.seedLimit = (2695406540183 / 2888 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_19_3_0_0.cutWeight 0) p_19_19_3_0_0.history p_19_19_3_0_0_seedTab p_19_19_3_0_0_seedRun]; decide +kernel
private def p_19_19_3_0_0_pointTab (i : ℕ) : Mass := ML34.getD i (fun _ => 0)
private theorem p_19_19_3_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_3_0_0.cutWeight 2) i k = p_19_19_3_0_0_pointTab i k := running_eq_table_fast 25 (p_19_19_3_0_0.cutWeight 2) p_19_19_3_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_19_3_0_0_pointLimit_eq : p_19_19_3_0_0.pointLimit = 302607486279 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_19_3_0_0.cutWeight 2) (fun _ => p_19_19_3_0_0.initialMass) p_19_19_3_0_0_pointTab p_19_19_3_0_0_pointRun]; decide +kernel
theorem p_19_19_3_0_0_valid : p_19_19_3_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_19_3_0_0 W14 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_19_3_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_19_3_0_0

section Prof_p_19_1_0_0_0
def p_19_1_0_0_0 : Profile := ⟨HS40, ML68, [], [], ![0, 0, 0, 0], 0, 0, 271, 5506⟩
private def p_19_1_0_0_0_seedTab (i : ℕ) : Mass := ML42.getD i (fun _ => 0)
private theorem p_19_1_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_1_0_0_0.cutWeight 0) i k = p_19_1_0_0_0_seedTab i k := running_eq_table_fast 25 (p_19_1_0_0_0.cutWeight 0) p_19_1_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_1_0_0_0_seedLimit_eq : p_19_1_0_0_0.seedLimit = (2937843972819 / 2888 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_1_0_0_0.cutWeight 0) p_19_1_0_0_0.history p_19_1_0_0_0_seedTab p_19_1_0_0_0_seedRun]; decide +kernel
private def p_19_1_0_0_0_pointTab (i : ℕ) : Mass := ML43.getD i (fun _ => 0)
private theorem p_19_1_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_1_0_0_0.cutWeight 2) i k = p_19_1_0_0_0_pointTab i k := running_eq_table_fast 25 (p_19_1_0_0_0.cutWeight 2) p_19_1_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_1_0_0_0_pointLimit_eq : p_19_1_0_0_0.pointLimit = 308382663001 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_1_0_0_0.cutWeight 2) (fun _ => p_19_1_0_0_0.initialMass) p_19_1_0_0_0_pointTab p_19_1_0_0_0_pointRun]; decide +kernel
theorem p_19_1_0_0_0_valid : p_19_1_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_1_0_0_0 W15 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_1_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_1_0_0_0

section Prof_p_19_1_1_0_0
def p_19_1_1_0_0 : Profile := ⟨HS41, ML69, [], [], ![0, 0, 0, 0], 0, 0, 271, 5506⟩
private def p_19_1_1_0_0_seedTab (i : ℕ) : Mass := ML42.getD i (fun _ => 0)
private theorem p_19_1_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_1_1_0_0.cutWeight 0) i k = p_19_1_1_0_0_seedTab i k := running_eq_table_fast 25 (p_19_1_1_0_0.cutWeight 0) p_19_1_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_1_1_0_0_seedLimit_eq : p_19_1_1_0_0.seedLimit = (2928946091027 / 2888 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_1_1_0_0.cutWeight 0) p_19_1_1_0_0.history p_19_1_1_0_0_seedTab p_19_1_1_0_0_seedRun]; decide +kernel
private def p_19_1_1_0_0_pointTab (i : ℕ) : Mass := ML43.getD i (fun _ => 0)
private theorem p_19_1_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_1_1_0_0.cutWeight 2) i k = p_19_1_1_0_0_pointTab i k := running_eq_table_fast 25 (p_19_1_1_0_0.cutWeight 2) p_19_1_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_1_1_0_0_pointLimit_eq : p_19_1_1_0_0.pointLimit = 302607486279 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_1_1_0_0.cutWeight 2) (fun _ => p_19_1_1_0_0.initialMass) p_19_1_1_0_0_pointTab p_19_1_1_0_0_pointRun]; decide +kernel
theorem p_19_1_1_0_0_valid : p_19_1_1_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_1_1_0_0 W15 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_1_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_1_1_0_0

section Prof_p_19_2_0_0_0
def p_19_2_0_0_0 : Profile := ⟨HS42, ML70, [], [], ![0, 0, 0, 0], 0, 0, 271, 5506⟩
private def p_19_2_0_0_0_seedTab (i : ℕ) : Mass := ML36.getD i (fun _ => 0)
private theorem p_19_2_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_2_0_0_0.cutWeight 0) i k = p_19_2_0_0_0_seedTab i k := running_eq_table_fast 25 (p_19_2_0_0_0.cutWeight 0) p_19_2_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_2_0_0_0_seedLimit_eq : p_19_2_0_0_0.seedLimit = (2817091194067 / 2888 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_2_0_0_0.cutWeight 0) p_19_2_0_0_0.history p_19_2_0_0_0_seedTab p_19_2_0_0_0_seedRun]; decide +kernel
private def p_19_2_0_0_0_pointTab (i : ℕ) : Mass := ML37.getD i (fun _ => 0)
private theorem p_19_2_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_2_0_0_0.cutWeight 2) i k = p_19_2_0_0_0_pointTab i k := running_eq_table_fast 25 (p_19_2_0_0_0.cutWeight 2) p_19_2_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_2_0_0_0_pointLimit_eq : p_19_2_0_0_0.pointLimit = 319949376719 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_2_0_0_0.cutWeight 2) (fun _ => p_19_2_0_0_0.initialMass) p_19_2_0_0_0_pointTab p_19_2_0_0_0_pointRun]; decide +kernel
theorem p_19_2_0_0_0_valid : p_19_2_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_2_0_0_0 W15 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_2_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_2_0_0_0

section Prof_p_19_2_2_0_0
def p_19_2_2_0_0 : Profile := ⟨HS43, ML71, [], [], ![0, 0, 0, 0], 0, 0, 271, 5506⟩
private def p_19_2_2_0_0_seedTab (i : ℕ) : Mass := ML39.getD i (fun _ => 0)
private theorem p_19_2_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_2_2_0_0.cutWeight 0) i k = p_19_2_2_0_0_seedTab i k := running_eq_table_fast 25 (p_19_2_2_0_0.cutWeight 0) p_19_2_2_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_2_2_0_0_seedLimit_eq : p_19_2_2_0_0.seedLimit = (2732783877875 / 2888 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_2_2_0_0.cutWeight 0) p_19_2_2_0_0.history p_19_2_2_0_0_seedTab p_19_2_2_0_0_seedRun]; decide +kernel
private def p_19_2_2_0_0_pointTab (i : ℕ) : Mass := ML40.getD i (fun _ => 0)
private theorem p_19_2_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_2_2_0_0.cutWeight 2) i k = p_19_2_2_0_0_pointTab i k := running_eq_table_fast 25 (p_19_2_2_0_0.cutWeight 2) p_19_2_2_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_2_2_0_0_pointLimit_eq : p_19_2_2_0_0.pointLimit = 319949376719 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_2_2_0_0.cutWeight 2) (fun _ => p_19_2_2_0_0.initialMass) p_19_2_2_0_0_pointTab p_19_2_2_0_0_pointRun]; decide +kernel
theorem p_19_2_2_0_0_valid : p_19_2_2_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_2_2_0_0 W16 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_2_2_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_2_2_0_0

section Prof_p_19_3_0_0_0
def p_19_3_0_0_0 : Profile := ⟨HS44, ML72, [], [], ![0, 0, 0, 0], 0, 0, 271, 5506⟩
private def p_19_3_0_0_0_seedTab (i : ℕ) : Mass := ML36.getD i (fun _ => 0)
private theorem p_19_3_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_3_0_0_0.cutWeight 0) i k = p_19_3_0_0_0_seedTab i k := running_eq_table_fast 25 (p_19_3_0_0_0.cutWeight 0) p_19_3_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_3_0_0_0_seedLimit_eq : p_19_3_0_0_0.seedLimit = (2799270224019 / 2888 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_3_0_0_0.cutWeight 0) p_19_3_0_0_0.history p_19_3_0_0_0_seedTab p_19_3_0_0_0_seedRun]; decide +kernel
private def p_19_3_0_0_0_pointTab (i : ℕ) : Mass := ML37.getD i (fun _ => 0)
private theorem p_19_3_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_3_0_0_0.cutWeight 2) i k = p_19_3_0_0_0_pointTab i k := running_eq_table_fast 25 (p_19_3_0_0_0.cutWeight 2) p_19_3_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_3_0_0_0_pointLimit_eq : p_19_3_0_0_0.pointLimit = 308382663001 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_3_0_0_0.cutWeight 2) (fun _ => p_19_3_0_0_0.initialMass) p_19_3_0_0_0_pointTab p_19_3_0_0_0_pointRun]; decide +kernel
theorem p_19_3_0_0_0_valid : p_19_3_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_3_0_0_0 W15 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_3_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_3_0_0_0

section Prof_p_19_3_1_0_0
def p_19_3_1_0_0 : Profile := ⟨HS45, ML73, [], [], ![0, 0, 0, 0], 0, 0, 271, 5506⟩
private def p_19_3_1_0_0_seedTab (i : ℕ) : Mass := ML36.getD i (fun _ => 0)
private theorem p_19_3_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_3_1_0_0.cutWeight 0) i k = p_19_3_1_0_0_seedTab i k := running_eq_table_fast 25 (p_19_3_1_0_0.cutWeight 0) p_19_3_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_3_1_0_0_seedLimit_eq : p_19_3_1_0_0.seedLimit = (2790372342227 / 2888 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_3_1_0_0.cutWeight 0) p_19_3_1_0_0.history p_19_3_1_0_0_seedTab p_19_3_1_0_0_seedRun]; decide +kernel
private def p_19_3_1_0_0_pointTab (i : ℕ) : Mass := ML37.getD i (fun _ => 0)
private theorem p_19_3_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_3_1_0_0.cutWeight 2) i k = p_19_3_1_0_0_pointTab i k := running_eq_table_fast 25 (p_19_3_1_0_0.cutWeight 2) p_19_3_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_3_1_0_0_pointLimit_eq : p_19_3_1_0_0.pointLimit = 302607486279 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_3_1_0_0.cutWeight 2) (fun _ => p_19_3_1_0_0.initialMass) p_19_3_1_0_0_pointTab p_19_3_1_0_0_pointRun]; decide +kernel
theorem p_19_3_1_0_0_valid : p_19_3_1_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_3_1_0_0 W15 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_3_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_3_1_0_0

section Prof_p_19_3_2_0_0
def p_19_3_2_0_0 : Profile := ⟨HS46, ML74, [], [], ![0, 0, 0, 0], 0, 0, 271, 5506⟩
private def p_19_3_2_0_0_seedTab (i : ℕ) : Mass := ML39.getD i (fun _ => 0)
private theorem p_19_3_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_3_2_0_0.cutWeight 0) i k = p_19_3_2_0_0_seedTab i k := running_eq_table_fast 25 (p_19_3_2_0_0.cutWeight 0) p_19_3_2_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_3_2_0_0_seedLimit_eq : p_19_3_2_0_0.seedLimit = (2714962907827 / 2888 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_3_2_0_0.cutWeight 0) p_19_3_2_0_0.history p_19_3_2_0_0_seedTab p_19_3_2_0_0_seedRun]; decide +kernel
private def p_19_3_2_0_0_pointTab (i : ℕ) : Mass := ML40.getD i (fun _ => 0)
private theorem p_19_3_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_3_2_0_0.cutWeight 2) i k = p_19_3_2_0_0_pointTab i k := running_eq_table_fast 25 (p_19_3_2_0_0.cutWeight 2) p_19_3_2_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_3_2_0_0_pointLimit_eq : p_19_3_2_0_0.pointLimit = 308382663001 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_3_2_0_0.cutWeight 2) (fun _ => p_19_3_2_0_0.initialMass) p_19_3_2_0_0_pointTab p_19_3_2_0_0_pointRun]; decide +kernel
theorem p_19_3_2_0_0_valid : p_19_3_2_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_3_2_0_0 W16 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_3_2_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_3_2_0_0

section Prof_p_19_3_3_0_0
def p_19_3_3_0_0 : Profile := ⟨HS47, ML75, [], [], ![0, 0, 0, 0], 0, 0, 271, 5506⟩
private def p_19_3_3_0_0_seedTab (i : ℕ) : Mass := ML39.getD i (fun _ => 0)
private theorem p_19_3_3_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_3_3_0_0.cutWeight 0) i k = p_19_3_3_0_0_seedTab i k := running_eq_table_fast 25 (p_19_3_3_0_0.cutWeight 0) p_19_3_3_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_3_3_0_0_seedLimit_eq : p_19_3_3_0_0.seedLimit = (2706065026035 / 2888 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_3_3_0_0.cutWeight 0) p_19_3_3_0_0.history p_19_3_3_0_0_seedTab p_19_3_3_0_0_seedRun]; decide +kernel
private def p_19_3_3_0_0_pointTab (i : ℕ) : Mass := ML40.getD i (fun _ => 0)
private theorem p_19_3_3_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_3_3_0_0.cutWeight 2) i k = p_19_3_3_0_0_pointTab i k := running_eq_table_fast 25 (p_19_3_3_0_0.cutWeight 2) p_19_3_3_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_3_3_0_0_pointLimit_eq : p_19_3_3_0_0.pointLimit = 302607486279 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_3_3_0_0.cutWeight 2) (fun _ => p_19_3_3_0_0.initialMass) p_19_3_3_0_0_pointTab p_19_3_3_0_0_pointRun]; decide +kernel
theorem p_19_3_3_0_0_valid : p_19_3_3_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_3_3_0_0 W16 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_3_3_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_3_3_0_0

section Prof_p_1_0_0_0_0
def p_1_0_0_0_0 : Profile := ⟨HS48, ML76, [], [], ![0, 0, 0, 0], 0, 0, 271, 6087⟩
private def p_1_0_0_0_0_seedTab (i : ℕ) : Mass := ML1.getD i (fun _ => 0)
private theorem p_1_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_1_0_0_0_0.cutWeight 0) i k = p_1_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_1_0_0_0_0.cutWeight 0) p_1_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_1_0_0_0_0_seedLimit_eq : p_1_0_0_0_0.seedLimit = (389756138390 / 361 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_1_0_0_0_0.cutWeight 0) p_1_0_0_0_0.history p_1_0_0_0_0_seedTab p_1_0_0_0_0_seedRun]; decide +kernel
private def p_1_0_0_0_0_pointTab (i : ℕ) : Mass := ML2.getD i (fun _ => 0)
private theorem p_1_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_1_0_0_0_0.cutWeight 2) i k = p_1_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_1_0_0_0_0.cutWeight 2) p_1_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_1_0_0_0_0_pointLimit_eq : p_1_0_0_0_0.pointLimit = 319949376719 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_1_0_0_0_0.cutWeight 2) (fun _ => p_1_0_0_0_0.initialMass) p_1_0_0_0_0_pointTab p_1_0_0_0_0_pointRun]; decide +kernel
theorem p_1_0_0_0_0_valid : p_1_0_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_1_0_0_0_0 W19 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_1_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_1_0_0_0_0

section Prof_p_1_1_0_0_0
def p_1_1_0_0_0 : Profile := ⟨HS49, ML77, [], [], ![0, 0, 0, 0], 0, 0, 271, 6087⟩
private def p_1_1_0_0_0_seedTab (i : ℕ) : Mass := ML1.getD i (fun _ => 0)
private theorem p_1_1_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_1_1_0_0_0.cutWeight 0) i k = p_1_1_0_0_0_seedTab i k := running_eq_table_fast 25 (p_1_1_0_0_0.cutWeight 0) p_1_1_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_1_1_0_0_0_seedLimit_eq : p_1_1_0_0_0.seedLimit = (387528517134 / 361 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_1_1_0_0_0.cutWeight 0) p_1_1_0_0_0.history p_1_1_0_0_0_seedTab p_1_1_0_0_0_seedRun]; decide +kernel
private def p_1_1_0_0_0_pointTab (i : ℕ) : Mass := ML2.getD i (fun _ => 0)
private theorem p_1_1_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_1_1_0_0_0.cutWeight 2) i k = p_1_1_0_0_0_pointTab i k := running_eq_table_fast 25 (p_1_1_0_0_0.cutWeight 2) p_1_1_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_1_1_0_0_0_pointLimit_eq : p_1_1_0_0_0.pointLimit = 308382663001 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_1_1_0_0_0.cutWeight 2) (fun _ => p_1_1_0_0_0.initialMass) p_1_1_0_0_0_pointTab p_1_1_0_0_0_pointRun]; decide +kernel
theorem p_1_1_0_0_0_valid : p_1_1_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_1_1_0_0_0 W19 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_1_1_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_1_1_0_0_0

section Prof_p_1_1_1_0_0
def p_1_1_1_0_0 : Profile := ⟨HS50, ML78, [], [], ![0, 0, 0, 0], 0, 0, 271, 6087⟩
private def p_1_1_1_0_0_seedTab (i : ℕ) : Mass := ML1.getD i (fun _ => 0)
private theorem p_1_1_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_1_1_1_0_0.cutWeight 0) i k = p_1_1_1_0_0_seedTab i k := running_eq_table_fast 25 (p_1_1_1_0_0.cutWeight 0) p_1_1_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_1_1_1_0_0_seedLimit_eq : p_1_1_1_0_0.seedLimit = (386416281910 / 361 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_1_1_1_0_0.cutWeight 0) p_1_1_1_0_0.history p_1_1_1_0_0_seedTab p_1_1_1_0_0_seedRun]; decide +kernel
private def p_1_1_1_0_0_pointTab (i : ℕ) : Mass := ML2.getD i (fun _ => 0)
private theorem p_1_1_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_1_1_1_0_0.cutWeight 2) i k = p_1_1_1_0_0_pointTab i k := running_eq_table_fast 25 (p_1_1_1_0_0.cutWeight 2) p_1_1_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_1_1_1_0_0_pointLimit_eq : p_1_1_1_0_0.pointLimit = 302607486279 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_1_1_1_0_0.cutWeight 2) (fun _ => p_1_1_1_0_0.initialMass) p_1_1_1_0_0_pointTab p_1_1_1_0_0_pointRun]; decide +kernel
theorem p_1_1_1_0_0_valid : p_1_1_1_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_1_1_1_0_0 W20 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_1_1_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_1_1_1_0_0

section Prof_p_28_12_12_0_0
def p_28_12_12_0_0 : Profile := ⟨HS51, ML79, [], [], ![0, 0, 0, 0], 0, 0, 271, 5506⟩
private def p_28_12_12_0_0_seedTab (i : ℕ) : Mass := ML80.getD i (fun _ => 0)
private theorem p_28_12_12_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_28_12_12_0_0.cutWeight 0) i k = p_28_12_12_0_0_seedTab i k := running_eq_table_fast 25 (p_28_12_12_0_0.cutWeight 0) p_28_12_12_0_0_seedTab (by decide) (by decide +kernel)
theorem p_28_12_12_0_0_seedLimit_eq : p_28_12_12_0_0.seedLimit = (2876639544747 / 2888 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_28_12_12_0_0.cutWeight 0) p_28_12_12_0_0.history p_28_12_12_0_0_seedTab p_28_12_12_0_0_seedRun]; decide +kernel
private def p_28_12_12_0_0_pointTab (i : ℕ) : Mass := ML81.getD i (fun _ => 0)
private theorem p_28_12_12_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_28_12_12_0_0.cutWeight 2) i k = p_28_12_12_0_0_pointTab i k := running_eq_table_fast 25 (p_28_12_12_0_0.cutWeight 2) p_28_12_12_0_0_pointTab (by decide) (by decide +kernel)
theorem p_28_12_12_0_0_pointLimit_eq : p_28_12_12_0_0.pointLimit = 331630612355 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_28_12_12_0_0.cutWeight 2) (fun _ => p_28_12_12_0_0.initialMass) p_28_12_12_0_0_pointTab p_28_12_12_0_0_pointRun]; decide +kernel
theorem p_28_12_12_0_0_valid : p_28_12_12_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_28_12_12_0_0 W21 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_28_12_12_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_28_12_12_0_0

section Prof_p_28_28_12_0_0
def p_28_28_12_0_0 : Profile := ⟨HS52, ML82, [], [], ![0, 0, 0, 0], 0, 0, 271, 4927⟩
private def p_28_28_12_0_0_seedTab (i : ℕ) : Mass := ML83.getD i (fun _ => 0)
private theorem p_28_28_12_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_28_28_12_0_0.cutWeight 0) i k = p_28_28_12_0_0_seedTab i k := running_eq_table_fast 25 (p_28_28_12_0_0.cutWeight 0) p_28_28_12_0_0_seedTab (by decide) (by decide +kernel)
theorem p_28_28_12_0_0_seedLimit_eq : p_28_28_12_0_0.seedLimit = (2870365100655 / 2888 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_28_28_12_0_0.cutWeight 0) p_28_28_12_0_0.history p_28_28_12_0_0_seedTab p_28_28_12_0_0_seedRun]; decide +kernel
private def p_28_28_12_0_0_pointTab (i : ℕ) : Mass := ML84.getD i (fun _ => 0)
private theorem p_28_28_12_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_28_28_12_0_0.cutWeight 2) i k = p_28_28_12_0_0_pointTab i k := running_eq_table_fast 25 (p_28_28_12_0_0.cutWeight 2) p_28_28_12_0_0_pointTab (by decide) (by decide +kernel)
theorem p_28_28_12_0_0_pointLimit_eq : p_28_28_12_0_0.pointLimit = 331630612355 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_28_28_12_0_0.cutWeight 2) (fun _ => p_28_28_12_0_0.initialMass) p_28_28_12_0_0_pointTab p_28_28_12_0_0_pointRun]; decide +kernel
theorem p_28_28_12_0_0_valid : p_28_28_12_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_28_28_12_0_0 W22 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_28_28_12_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_28_28_12_0_0

section Prof_p_28_28_28_0_0
def p_28_28_28_0_0 : Profile := ⟨HS53, ML85, [], [], ![0, 0, 0, 0], 0, 0, 271, 4544⟩
private def p_28_28_28_0_0_seedTab (i : ℕ) : Mass := ML86.getD i (fun _ => 0)
private theorem p_28_28_28_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_28_28_28_0_0.cutWeight 0) i k = p_28_28_28_0_0_seedTab i k := running_eq_table_fast 25 (p_28_28_28_0_0.cutWeight 0) p_28_28_28_0_0_seedTab (by decide) (by decide +kernel)
theorem p_28_28_28_0_0_seedLimit_eq : p_28_28_28_0_0.seedLimit = (716824534455 / 722 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_28_28_28_0_0.cutWeight 0) p_28_28_28_0_0.history p_28_28_28_0_0_seedTab p_28_28_28_0_0_seedRun]; decide +kernel
private def p_28_28_28_0_0_pointTab (i : ℕ) : Mass := ML87.getD i (fun _ => 0)
private theorem p_28_28_28_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_28_28_28_0_0.cutWeight 2) i k = p_28_28_28_0_0_pointTab i k := running_eq_table_fast 25 (p_28_28_28_0_0.cutWeight 2) p_28_28_28_0_0_pointTab (by decide) (by decide +kernel)
theorem p_28_28_28_0_0_pointLimit_eq : p_28_28_28_0_0.pointLimit = 331630612355 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_28_28_28_0_0.cutWeight 2) (fun _ => p_28_28_28_0_0.initialMass) p_28_28_28_0_0_pointTab p_28_28_28_0_0_pointRun]; decide +kernel
theorem p_28_28_28_0_0_valid : p_28_28_28_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_28_28_28_0_0 W23 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_28_28_28_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_28_28_28_0_0

section Prof_p_28_4_4_0_0
def p_28_4_4_0_0 : Profile := ⟨HS54, ML88, [], [], ![0, 0, 0, 0], 0, 0, 271, 5506⟩
private def p_28_4_4_0_0_seedTab (i : ℕ) : Mass := ML89.getD i (fun _ => 0)
private theorem p_28_4_4_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_28_4_4_0_0.cutWeight 0) i k = p_28_4_4_0_0_seedTab i k := running_eq_table_fast 25 (p_28_4_4_0_0.cutWeight 0) p_28_4_4_0_0_seedTab (by decide) (by decide +kernel)
theorem p_28_4_4_0_0_seedLimit_eq : p_28_4_4_0_0.seedLimit = (2982025844435 / 2888 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_28_4_4_0_0.cutWeight 0) p_28_4_4_0_0.history p_28_4_4_0_0_seedTab p_28_4_4_0_0_seedRun]; decide +kernel
private def p_28_4_4_0_0_pointTab (i : ℕ) : Mass := ML90.getD i (fun _ => 0)
private theorem p_28_4_4_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_28_4_4_0_0.cutWeight 2) i k = p_28_4_4_0_0_pointTab i k := running_eq_table_fast 25 (p_28_4_4_0_0.cutWeight 2) p_28_4_4_0_0_pointTab (by decide) (by decide +kernel)
theorem p_28_4_4_0_0_pointLimit_eq : p_28_4_4_0_0.pointLimit = 331630612355 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_28_4_4_0_0.cutWeight 2) (fun _ => p_28_4_4_0_0.initialMass) p_28_4_4_0_0_pointTab p_28_4_4_0_0_pointRun]; decide +kernel
theorem p_28_4_4_0_0_valid : p_28_4_4_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_28_4_4_0_0 W24 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_28_4_4_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_28_4_4_0_0

section Prof_p_29_12_12_0_0
def p_29_12_12_0_0 : Profile := ⟨HS55, ML91, [], [], ![0, 0, 0, 0], 0, 0, 271, 5506⟩
private def p_29_12_12_0_0_seedTab (i : ℕ) : Mass := ML80.getD i (fun _ => 0)
private theorem p_29_12_12_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_29_12_12_0_0.cutWeight 0) i k = p_29_12_12_0_0_seedTab i k := running_eq_table_fast 25 (p_29_12_12_0_0.cutWeight 0) p_29_12_12_0_0_seedTab (by decide) (by decide +kernel)
theorem p_29_12_12_0_0_seedLimit_eq : p_29_12_12_0_0.seedLimit = (2858642129451 / 2888 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_29_12_12_0_0.cutWeight 0) p_29_12_12_0_0.history p_29_12_12_0_0_seedTab p_29_12_12_0_0_seedRun]; decide +kernel
private def p_29_12_12_0_0_pointTab (i : ℕ) : Mass := ML81.getD i (fun _ => 0)
private theorem p_29_12_12_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_29_12_12_0_0.cutWeight 2) i k = p_29_12_12_0_0_pointTab i k := running_eq_table_fast 25 (p_29_12_12_0_0.cutWeight 2) p_29_12_12_0_0_pointTab (by decide) (by decide +kernel)
theorem p_29_12_12_0_0_pointLimit_eq : p_29_12_12_0_0.pointLimit = 319949376719 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_29_12_12_0_0.cutWeight 2) (fun _ => p_29_12_12_0_0.initialMass) p_29_12_12_0_0_pointTab p_29_12_12_0_0_pointRun]; decide +kernel
theorem p_29_12_12_0_0_valid : p_29_12_12_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_29_12_12_0_0 W25 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_29_12_12_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_29_12_12_0_0

section Prof_p_29_28_12_0_0
def p_29_28_12_0_0 : Profile := ⟨HS56, ML92, [], [], ![0, 0, 0, 0], 0, 0, 271, 4927⟩
private def p_29_28_12_0_0_seedTab (i : ℕ) : Mass := ML83.getD i (fun _ => 0)
private theorem p_29_28_12_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_29_28_12_0_0.cutWeight 0) i k = p_29_28_12_0_0_seedTab i k := running_eq_table_fast 25 (p_29_28_12_0_0.cutWeight 0) p_29_28_12_0_0_seedTab (by decide) (by decide +kernel)
theorem p_29_28_12_0_0_seedLimit_eq : p_29_28_12_0_0.seedLimit = (2852367685359 / 2888 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_29_28_12_0_0.cutWeight 0) p_29_28_12_0_0.history p_29_28_12_0_0_seedTab p_29_28_12_0_0_seedRun]; decide +kernel
private def p_29_28_12_0_0_pointTab (i : ℕ) : Mass := ML84.getD i (fun _ => 0)
private theorem p_29_28_12_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_29_28_12_0_0.cutWeight 2) i k = p_29_28_12_0_0_pointTab i k := running_eq_table_fast 25 (p_29_28_12_0_0.cutWeight 2) p_29_28_12_0_0_pointTab (by decide) (by decide +kernel)
theorem p_29_28_12_0_0_pointLimit_eq : p_29_28_12_0_0.pointLimit = 319949376719 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_29_28_12_0_0.cutWeight 2) (fun _ => p_29_28_12_0_0.initialMass) p_29_28_12_0_0_pointTab p_29_28_12_0_0_pointRun]; decide +kernel
theorem p_29_28_12_0_0_valid : p_29_28_12_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_29_28_12_0_0 W26 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_29_28_12_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_29_28_12_0_0

section Prof_p_29_28_28_0_0
def p_29_28_28_0_0 : Profile := ⟨HS57, ML93, [], [], ![0, 0, 0, 0], 0, 0, 271, 4544⟩
private def p_29_28_28_0_0_seedTab (i : ℕ) : Mass := ML86.getD i (fun _ => 0)
private theorem p_29_28_28_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_29_28_28_0_0.cutWeight 0) i k = p_29_28_28_0_0_seedTab i k := running_eq_table_fast 25 (p_29_28_28_0_0.cutWeight 0) p_29_28_28_0_0_seedTab (by decide) (by decide +kernel)
theorem p_29_28_28_0_0_seedLimit_eq : p_29_28_28_0_0.seedLimit = (712325180631 / 722 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_29_28_28_0_0.cutWeight 0) p_29_28_28_0_0.history p_29_28_28_0_0_seedTab p_29_28_28_0_0_seedRun]; decide +kernel
private def p_29_28_28_0_0_pointTab (i : ℕ) : Mass := ML87.getD i (fun _ => 0)
private theorem p_29_28_28_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_29_28_28_0_0.cutWeight 2) i k = p_29_28_28_0_0_pointTab i k := running_eq_table_fast 25 (p_29_28_28_0_0.cutWeight 2) p_29_28_28_0_0_pointTab (by decide) (by decide +kernel)
theorem p_29_28_28_0_0_pointLimit_eq : p_29_28_28_0_0.pointLimit = 319949376719 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_29_28_28_0_0.cutWeight 2) (fun _ => p_29_28_28_0_0.initialMass) p_29_28_28_0_0_pointTab p_29_28_28_0_0_pointRun]; decide +kernel
theorem p_29_28_28_0_0_valid : p_29_28_28_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_29_28_28_0_0 W27 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_29_28_28_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_29_28_28_0_0

section Prof_p_29_29_13_0_0
def p_29_29_13_0_0 : Profile := ⟨HS58, ML94, [], [], ![0, 0, 0, 0], 0, 0, 271, 4927⟩
private def p_29_29_13_0_0_seedTab (i : ℕ) : Mass := ML83.getD i (fun _ => 0)
private theorem p_29_29_13_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_29_29_13_0_0.cutWeight 0) i k = p_29_29_13_0_0_seedTab i k := running_eq_table_fast 25 (p_29_29_13_0_0.cutWeight 0) p_29_29_13_0_0_seedTab (by decide) (by decide +kernel)
theorem p_29_29_13_0_0_seedLimit_eq : p_29_29_13_0_0.seedLimit = (2825648833519 / 2888 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_29_29_13_0_0.cutWeight 0) p_29_29_13_0_0.history p_29_29_13_0_0_seedTab p_29_29_13_0_0_seedRun]; decide +kernel
private def p_29_29_13_0_0_pointTab (i : ℕ) : Mass := ML84.getD i (fun _ => 0)
private theorem p_29_29_13_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_29_29_13_0_0.cutWeight 2) i k = p_29_29_13_0_0_pointTab i k := running_eq_table_fast 25 (p_29_29_13_0_0.cutWeight 2) p_29_29_13_0_0_pointTab (by decide) (by decide +kernel)
theorem p_29_29_13_0_0_pointLimit_eq : p_29_29_13_0_0.pointLimit = 302607486279 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_29_29_13_0_0.cutWeight 2) (fun _ => p_29_29_13_0_0.initialMass) p_29_29_13_0_0_pointTab p_29_29_13_0_0_pointRun]; decide +kernel
theorem p_29_29_13_0_0_valid : p_29_29_13_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_29_29_13_0_0 W28 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_29_29_13_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_29_29_13_0_0

section Prof_p_29_29_29_0_0
def p_29_29_29_0_0 : Profile := ⟨HS59, ML95, [], [], ![0, 0, 0, 0], 0, 0, 271, 4544⟩
private def p_29_29_29_0_0_seedTab (i : ℕ) : Mass := ML86.getD i (fun _ => 0)
private theorem p_29_29_29_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_29_29_29_0_0.cutWeight 0) i k = p_29_29_29_0_0_seedTab i k := running_eq_table_fast 25 (p_29_29_29_0_0.cutWeight 0) p_29_29_29_0_0_seedTab (by decide) (by decide +kernel)
theorem p_29_29_29_0_0_seedLimit_eq : p_29_29_29_0_0.seedLimit = (705645467671 / 722 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_29_29_29_0_0.cutWeight 0) p_29_29_29_0_0.history p_29_29_29_0_0_seedTab p_29_29_29_0_0_seedRun]; decide +kernel
private def p_29_29_29_0_0_pointTab (i : ℕ) : Mass := ML87.getD i (fun _ => 0)
private theorem p_29_29_29_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_29_29_29_0_0.cutWeight 2) i k = p_29_29_29_0_0_pointTab i k := running_eq_table_fast 25 (p_29_29_29_0_0.cutWeight 2) p_29_29_29_0_0_pointTab (by decide) (by decide +kernel)
theorem p_29_29_29_0_0_pointLimit_eq : p_29_29_29_0_0.pointLimit = 302607486279 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_29_29_29_0_0.cutWeight 2) (fun _ => p_29_29_29_0_0.initialMass) p_29_29_29_0_0_pointTab p_29_29_29_0_0_pointRun]; decide +kernel
theorem p_29_29_29_0_0_valid : p_29_29_29_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_29_29_29_0_0 W29 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_29_29_29_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_29_29_29_0_0

section Prof_p_29_4_4_0_0
def p_29_4_4_0_0 : Profile := ⟨HS60, ML96, [], [], ![0, 0, 0, 0], 0, 0, 271, 5506⟩
private def p_29_4_4_0_0_seedTab (i : ℕ) : Mass := ML89.getD i (fun _ => 0)
private theorem p_29_4_4_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_29_4_4_0_0.cutWeight 0) i k = p_29_4_4_0_0_seedTab i k := running_eq_table_fast 25 (p_29_4_4_0_0.cutWeight 0) p_29_4_4_0_0_seedTab (by decide) (by decide +kernel)
theorem p_29_4_4_0_0_seedLimit_eq : p_29_4_4_0_0.seedLimit = (2964028429139 / 2888 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_29_4_4_0_0.cutWeight 0) p_29_4_4_0_0.history p_29_4_4_0_0_seedTab p_29_4_4_0_0_seedRun]; decide +kernel
private def p_29_4_4_0_0_pointTab (i : ℕ) : Mass := ML90.getD i (fun _ => 0)
private theorem p_29_4_4_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_29_4_4_0_0.cutWeight 2) i k = p_29_4_4_0_0_pointTab i k := running_eq_table_fast 25 (p_29_4_4_0_0.cutWeight 2) p_29_4_4_0_0_pointTab (by decide) (by decide +kernel)
theorem p_29_4_4_0_0_pointLimit_eq : p_29_4_4_0_0.pointLimit = 319949376719 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_29_4_4_0_0.cutWeight 2) (fun _ => p_29_4_4_0_0.initialMass) p_29_4_4_0_0_pointTab p_29_4_4_0_0_pointRun]; decide +kernel
theorem p_29_4_4_0_0_valid : p_29_4_4_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_29_4_4_0_0 W30 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_29_4_4_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_29_4_4_0_0

section Prof_p_2_0_0_0_0
def p_2_0_0_0_0 : Profile := ⟨HS61, ML97, [], [], ![0, 0, 0, 0], 0, 0, 271, 6087⟩
private def p_2_0_0_0_0_seedTab (i : ℕ) : Mass := ML98.getD i (fun _ => 0)
private theorem p_2_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_2_0_0_0_0.cutWeight 0) i k = p_2_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_2_0_0_0_0.cutWeight 0) p_2_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_2_0_0_0_0_seedLimit_eq : p_2_0_0_0_0.seedLimit = (372495913974 / 361 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_2_0_0_0_0.cutWeight 0) p_2_0_0_0_0.history p_2_0_0_0_0_seedTab p_2_0_0_0_0_seedRun]; decide +kernel
private def p_2_0_0_0_0_pointTab (i : ℕ) : Mass := ML99.getD i (fun _ => 0)
private theorem p_2_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_2_0_0_0_0.cutWeight 2) i k = p_2_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_2_0_0_0_0.cutWeight 2) p_2_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_2_0_0_0_0_pointLimit_eq : p_2_0_0_0_0.pointLimit = 331630612355 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_2_0_0_0_0.cutWeight 2) (fun _ => p_2_0_0_0_0.initialMass) p_2_0_0_0_0_pointTab p_2_0_0_0_0_pointRun]; decide +kernel
theorem p_2_0_0_0_0_valid : p_2_0_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_2_0_0_0_0 W31 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_2_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_2_0_0_0_0

section Prof_p_2_2_0_0_0
def p_2_2_0_0_0 : Profile := ⟨HS62, ML100, [], [], ![0, 0, 0, 0], 0, 0, 271, 6087⟩
private def p_2_2_0_0_0_seedTab (i : ℕ) : Mass := ML101.getD i (fun _ => 0)
private theorem p_2_2_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_2_2_0_0_0.cutWeight 0) i k = p_2_2_0_0_0_seedTab i k := running_eq_table_fast 25 (p_2_2_0_0_0.cutWeight 0) p_2_2_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_2_2_0_0_0_seedLimit_eq : p_2_2_0_0_0.seedLimit = (355174195374 / 361 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_2_2_0_0_0.cutWeight 0) p_2_2_0_0_0.history p_2_2_0_0_0_seedTab p_2_2_0_0_0_seedRun]; decide +kernel
private def p_2_2_0_0_0_pointTab (i : ℕ) : Mass := ML102.getD i (fun _ => 0)
private theorem p_2_2_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_2_2_0_0_0.cutWeight 2) i k = p_2_2_0_0_0_pointTab i k := running_eq_table_fast 25 (p_2_2_0_0_0.cutWeight 2) p_2_2_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_2_2_0_0_0_pointLimit_eq : p_2_2_0_0_0.pointLimit = 331630612355 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_2_2_0_0_0.cutWeight 2) (fun _ => p_2_2_0_0_0.initialMass) p_2_2_0_0_0_pointTab p_2_2_0_0_0_pointRun]; decide +kernel
theorem p_2_2_0_0_0_valid : p_2_2_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_2_2_0_0_0 W31 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_2_2_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_2_2_0_0_0

section Prof_p_2_2_2_0_0
def p_2_2_2_0_0 : Profile := ⟨HS63, ML103, [], [], ![0, 0, 0, 0], 0, 0, 271, 6087⟩
private def p_2_2_2_0_0_seedTab (i : ℕ) : Mass := ML104.getD i (fun _ => 0)
private theorem p_2_2_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_2_2_2_0_0.cutWeight 0) i k = p_2_2_2_0_0_seedTab i k := running_eq_table_fast 25 (p_2_2_2_0_0.cutWeight 0) p_2_2_2_0_0_seedTab (by decide) (by decide +kernel)
theorem p_2_2_2_0_0_seedLimit_eq : p_2_2_2_0_0.seedLimit = (344635780850 / 361 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_2_2_2_0_0.cutWeight 0) p_2_2_2_0_0.history p_2_2_2_0_0_seedTab p_2_2_2_0_0_seedRun]; decide +kernel
private def p_2_2_2_0_0_pointTab (i : ℕ) : Mass := ML105.getD i (fun _ => 0)
private theorem p_2_2_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_2_2_2_0_0.cutWeight 2) i k = p_2_2_2_0_0_pointTab i k := running_eq_table_fast 25 (p_2_2_2_0_0.cutWeight 2) p_2_2_2_0_0_pointTab (by decide) (by decide +kernel)
theorem p_2_2_2_0_0_pointLimit_eq : p_2_2_2_0_0.pointLimit = 331630612355 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_2_2_2_0_0.cutWeight 2) (fun _ => p_2_2_2_0_0.initialMass) p_2_2_2_0_0_pointTab p_2_2_2_0_0_pointRun]; decide +kernel
theorem p_2_2_2_0_0_valid : p_2_2_2_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_2_2_2_0_0 W32 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_2_2_2_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_2_2_2_0_0

section Prof_p_30_12_12_0_0
def p_30_12_12_0_0 : Profile := ⟨HS64, ML106, [], [], ![0, 0, 0, 0], 0, 0, 271, 5506⟩
private def p_30_12_12_0_0_seedTab (i : ℕ) : Mass := ML107.getD i (fun _ => 0)
private theorem p_30_12_12_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_30_12_12_0_0.cutWeight 0) i k = p_30_12_12_0_0_seedTab i k := running_eq_table_fast 25 (p_30_12_12_0_0.cutWeight 0) p_30_12_12_0_0_seedTab (by decide) (by decide +kernel)
theorem p_30_12_12_0_0_seedLimit_eq : p_30_12_12_0_0.seedLimit = (2719458596779 / 2888 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_30_12_12_0_0.cutWeight 0) p_30_12_12_0_0.history p_30_12_12_0_0_seedTab p_30_12_12_0_0_seedRun]; decide +kernel
private def p_30_12_12_0_0_pointTab (i : ℕ) : Mass := ML108.getD i (fun _ => 0)
private theorem p_30_12_12_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_30_12_12_0_0.cutWeight 2) i k = p_30_12_12_0_0_pointTab i k := running_eq_table_fast 25 (p_30_12_12_0_0.cutWeight 2) p_30_12_12_0_0_pointTab (by decide) (by decide +kernel)
theorem p_30_12_12_0_0_pointLimit_eq : p_30_12_12_0_0.pointLimit = 331630612355 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_30_12_12_0_0.cutWeight 2) (fun _ => p_30_12_12_0_0.initialMass) p_30_12_12_0_0_pointTab p_30_12_12_0_0_pointRun]; decide +kernel
theorem p_30_12_12_0_0_valid : p_30_12_12_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_30_12_12_0_0 W33 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_30_12_12_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_30_12_12_0_0

section Prof_p_31_12_12_0_0
def p_31_12_12_0_0 : Profile := ⟨HS65, ML109, [], [], ![0, 0, 0, 0], 0, 0, 271, 5506⟩
private def p_31_12_12_0_0_seedTab (i : ℕ) : Mass := ML107.getD i (fun _ => 0)
private theorem p_31_12_12_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_12_12_0_0.cutWeight 0) i k = p_31_12_12_0_0_seedTab i k := running_eq_table_fast 25 (p_31_12_12_0_0.cutWeight 0) p_31_12_12_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_12_12_0_0_seedLimit_eq : p_31_12_12_0_0.seedLimit = (2701461181483 / 2888 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_12_12_0_0.cutWeight 0) p_31_12_12_0_0.history p_31_12_12_0_0_seedTab p_31_12_12_0_0_seedRun]; decide +kernel
private def p_31_12_12_0_0_pointTab (i : ℕ) : Mass := ML108.getD i (fun _ => 0)
private theorem p_31_12_12_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_12_12_0_0.cutWeight 2) i k = p_31_12_12_0_0_pointTab i k := running_eq_table_fast 25 (p_31_12_12_0_0.cutWeight 2) p_31_12_12_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_12_12_0_0_pointLimit_eq : p_31_12_12_0_0.pointLimit = 319949376719 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_12_12_0_0.cutWeight 2) (fun _ => p_31_12_12_0_0.initialMass) p_31_12_12_0_0_pointTab p_31_12_12_0_0_pointRun]; decide +kernel
theorem p_31_12_12_0_0_valid : p_31_12_12_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_31_12_12_0_0 W33 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_12_12_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_12_12_0_0

section Prof_p_31_31_31_0_0
def p_31_31_31_0_0 : Profile := ⟨HS66, ML110, [], [], ![0, 0, 0, 0], 0, 0, 271, 4544⟩
private def p_31_31_31_0_0_seedTab (i : ℕ) : Mass := ML111.getD i (fun _ => 0)
private theorem p_31_31_31_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_31_0_0.cutWeight 0) i k = p_31_31_31_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_31_0_0.cutWeight 0) p_31_31_31_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_31_0_0_seedLimit_eq : p_31_31_31_0_0.seedLimit = (608674098199 / 722 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_31_0_0.cutWeight 0) p_31_31_31_0_0.history p_31_31_31_0_0_seedTab p_31_31_31_0_0_seedRun]; decide +kernel
private def p_31_31_31_0_0_pointTab (i : ℕ) : Mass := ML112.getD i (fun _ => 0)
private theorem p_31_31_31_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_31_0_0.cutWeight 2) i k = p_31_31_31_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_31_0_0.cutWeight 2) p_31_31_31_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_31_0_0_pointLimit_eq : p_31_31_31_0_0.pointLimit = 302607486279 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_31_0_0.cutWeight 2) (fun _ => p_31_31_31_0_0.initialMass) p_31_31_31_0_0_pointTab p_31_31_31_0_0_pointRun]; decide +kernel
theorem p_31_31_31_0_0_valid : p_31_31_31_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_31_31_31_0_0 W34 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_31_31_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_31_31_0_0

section Prof_p_3_0_0_0_0
def p_3_0_0_0_0 : Profile := ⟨HS67, ML113, [], [], ![0, 0, 0, 0], 0, 0, 271, 6087⟩
private def p_3_0_0_0_0_seedTab (i : ℕ) : Mass := ML98.getD i (fun _ => 0)
private theorem p_3_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_3_0_0_0_0.cutWeight 0) i k = p_3_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_3_0_0_0_0.cutWeight 0) p_3_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_3_0_0_0_0_seedLimit_eq : p_3_0_0_0_0.seedLimit = (370246237062 / 361 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_3_0_0_0_0.cutWeight 0) p_3_0_0_0_0.history p_3_0_0_0_0_seedTab p_3_0_0_0_0_seedRun]; decide +kernel
private def p_3_0_0_0_0_pointTab (i : ℕ) : Mass := ML99.getD i (fun _ => 0)
private theorem p_3_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_3_0_0_0_0.cutWeight 2) i k = p_3_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_3_0_0_0_0.cutWeight 2) p_3_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_3_0_0_0_0_pointLimit_eq : p_3_0_0_0_0.pointLimit = 319949376719 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_3_0_0_0_0.cutWeight 2) (fun _ => p_3_0_0_0_0.initialMass) p_3_0_0_0_0_pointTab p_3_0_0_0_0_pointRun]; decide +kernel
theorem p_3_0_0_0_0_valid : p_3_0_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_3_0_0_0_0 W31 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_3_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_3_0_0_0_0

section Prof_p_3_1_0_0_0
def p_3_1_0_0_0 : Profile := ⟨HS68, ML114, [], [], ![0, 0, 0, 0], 0, 0, 271, 6087⟩
private def p_3_1_0_0_0_seedTab (i : ℕ) : Mass := ML98.getD i (fun _ => 0)
private theorem p_3_1_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_3_1_0_0_0.cutWeight 0) i k = p_3_1_0_0_0_seedTab i k := running_eq_table_fast 25 (p_3_1_0_0_0.cutWeight 0) p_3_1_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_3_1_0_0_0_seedLimit_eq : p_3_1_0_0_0.seedLimit = (368018615806 / 361 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_3_1_0_0_0.cutWeight 0) p_3_1_0_0_0.history p_3_1_0_0_0_seedTab p_3_1_0_0_0_seedRun]; decide +kernel
private def p_3_1_0_0_0_pointTab (i : ℕ) : Mass := ML99.getD i (fun _ => 0)
private theorem p_3_1_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_3_1_0_0_0.cutWeight 2) i k = p_3_1_0_0_0_pointTab i k := running_eq_table_fast 25 (p_3_1_0_0_0.cutWeight 2) p_3_1_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_3_1_0_0_0_pointLimit_eq : p_3_1_0_0_0.pointLimit = 308382663001 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_3_1_0_0_0.cutWeight 2) (fun _ => p_3_1_0_0_0.initialMass) p_3_1_0_0_0_pointTab p_3_1_0_0_0_pointRun]; decide +kernel
theorem p_3_1_0_0_0_valid : p_3_1_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_3_1_0_0_0 W31 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_3_1_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_3_1_0_0_0

section Prof_p_3_1_1_0_0
def p_3_1_1_0_0 : Profile := ⟨HS69, ML115, [], [], ![0, 0, 0, 0], 0, 0, 271, 6087⟩
private def p_3_1_1_0_0_seedTab (i : ℕ) : Mass := ML98.getD i (fun _ => 0)
private theorem p_3_1_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_3_1_1_0_0.cutWeight 0) i k = p_3_1_1_0_0_seedTab i k := running_eq_table_fast 25 (p_3_1_1_0_0.cutWeight 0) p_3_1_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_3_1_1_0_0_seedLimit_eq : p_3_1_1_0_0.seedLimit = (366906380582 / 361 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_3_1_1_0_0.cutWeight 0) p_3_1_1_0_0.history p_3_1_1_0_0_seedTab p_3_1_1_0_0_seedRun]; decide +kernel
private def p_3_1_1_0_0_pointTab (i : ℕ) : Mass := ML99.getD i (fun _ => 0)
private theorem p_3_1_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_3_1_1_0_0.cutWeight 2) i k = p_3_1_1_0_0_pointTab i k := running_eq_table_fast 25 (p_3_1_1_0_0.cutWeight 2) p_3_1_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_3_1_1_0_0_pointLimit_eq : p_3_1_1_0_0.pointLimit = 302607486279 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_3_1_1_0_0.cutWeight 2) (fun _ => p_3_1_1_0_0.initialMass) p_3_1_1_0_0_pointTab p_3_1_1_0_0_pointRun]; decide +kernel
theorem p_3_1_1_0_0_valid : p_3_1_1_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_3_1_1_0_0 W31 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_3_1_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_3_1_1_0_0

section Prof_p_3_2_0_0_0
def p_3_2_0_0_0 : Profile := ⟨HS70, ML116, [], [], ![0, 0, 0, 0], 0, 0, 271, 6087⟩
private def p_3_2_0_0_0_seedTab (i : ℕ) : Mass := ML101.getD i (fun _ => 0)
private theorem p_3_2_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_3_2_0_0_0.cutWeight 0) i k = p_3_2_0_0_0_seedTab i k := running_eq_table_fast 25 (p_3_2_0_0_0.cutWeight 0) p_3_2_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_3_2_0_0_0_seedLimit_eq : p_3_2_0_0_0.seedLimit = (352924518462 / 361 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_3_2_0_0_0.cutWeight 0) p_3_2_0_0_0.history p_3_2_0_0_0_seedTab p_3_2_0_0_0_seedRun]; decide +kernel
private def p_3_2_0_0_0_pointTab (i : ℕ) : Mass := ML102.getD i (fun _ => 0)
private theorem p_3_2_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_3_2_0_0_0.cutWeight 2) i k = p_3_2_0_0_0_pointTab i k := running_eq_table_fast 25 (p_3_2_0_0_0.cutWeight 2) p_3_2_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_3_2_0_0_0_pointLimit_eq : p_3_2_0_0_0.pointLimit = 319949376719 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_3_2_0_0_0.cutWeight 2) (fun _ => p_3_2_0_0_0.initialMass) p_3_2_0_0_0_pointTab p_3_2_0_0_0_pointRun]; decide +kernel
theorem p_3_2_0_0_0_valid : p_3_2_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_3_2_0_0_0 W31 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_3_2_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_3_2_0_0_0

section Prof_p_3_2_2_0_0
def p_3_2_2_0_0 : Profile := ⟨HS71, ML117, [], [], ![0, 0, 0, 0], 0, 0, 271, 6087⟩
private def p_3_2_2_0_0_seedTab (i : ℕ) : Mass := ML104.getD i (fun _ => 0)
private theorem p_3_2_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_3_2_2_0_0.cutWeight 0) i k = p_3_2_2_0_0_seedTab i k := running_eq_table_fast 25 (p_3_2_2_0_0.cutWeight 0) p_3_2_2_0_0_seedTab (by decide) (by decide +kernel)
theorem p_3_2_2_0_0_seedLimit_eq : p_3_2_2_0_0.seedLimit = (342386103938 / 361 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_3_2_2_0_0.cutWeight 0) p_3_2_2_0_0.history p_3_2_2_0_0_seedTab p_3_2_2_0_0_seedRun]; decide +kernel
private def p_3_2_2_0_0_pointTab (i : ℕ) : Mass := ML105.getD i (fun _ => 0)
private theorem p_3_2_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_3_2_2_0_0.cutWeight 2) i k = p_3_2_2_0_0_pointTab i k := running_eq_table_fast 25 (p_3_2_2_0_0.cutWeight 2) p_3_2_2_0_0_pointTab (by decide) (by decide +kernel)
theorem p_3_2_2_0_0_pointLimit_eq : p_3_2_2_0_0.pointLimit = 319949376719 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_3_2_2_0_0.cutWeight 2) (fun _ => p_3_2_2_0_0.initialMass) p_3_2_2_0_0_pointTab p_3_2_2_0_0_pointRun]; decide +kernel
theorem p_3_2_2_0_0_valid : p_3_2_2_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_3_2_2_0_0 W32 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_3_2_2_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_3_2_2_0_0

section Prof_p_3_3_0_0_0
def p_3_3_0_0_0 : Profile := ⟨HS72, ML118, [], [], ![0, 0, 0, 0], 0, 0, 271, 6087⟩
private def p_3_3_0_0_0_seedTab (i : ℕ) : Mass := ML101.getD i (fun _ => 0)
private theorem p_3_3_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_3_3_0_0_0.cutWeight 0) i k = p_3_3_0_0_0_seedTab i k := running_eq_table_fast 25 (p_3_3_0_0_0.cutWeight 0) p_3_3_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_3_3_0_0_0_seedLimit_eq : p_3_3_0_0_0.seedLimit = (350696897206 / 361 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_3_3_0_0_0.cutWeight 0) p_3_3_0_0_0.history p_3_3_0_0_0_seedTab p_3_3_0_0_0_seedRun]; decide +kernel
private def p_3_3_0_0_0_pointTab (i : ℕ) : Mass := ML102.getD i (fun _ => 0)
private theorem p_3_3_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_3_3_0_0_0.cutWeight 2) i k = p_3_3_0_0_0_pointTab i k := running_eq_table_fast 25 (p_3_3_0_0_0.cutWeight 2) p_3_3_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_3_3_0_0_0_pointLimit_eq : p_3_3_0_0_0.pointLimit = 308382663001 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_3_3_0_0_0.cutWeight 2) (fun _ => p_3_3_0_0_0.initialMass) p_3_3_0_0_0_pointTab p_3_3_0_0_0_pointRun]; decide +kernel
theorem p_3_3_0_0_0_valid : p_3_3_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_3_3_0_0_0 W31 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_3_3_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_3_3_0_0_0

section Prof_p_3_3_1_0_0
def p_3_3_1_0_0 : Profile := ⟨HS73, ML119, [], [], ![0, 0, 0, 0], 0, 0, 271, 6087⟩
private def p_3_3_1_0_0_seedTab (i : ℕ) : Mass := ML101.getD i (fun _ => 0)
private theorem p_3_3_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_3_3_1_0_0.cutWeight 0) i k = p_3_3_1_0_0_seedTab i k := running_eq_table_fast 25 (p_3_3_1_0_0.cutWeight 0) p_3_3_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_3_3_1_0_0_seedLimit_eq : p_3_3_1_0_0.seedLimit = (349584661982 / 361 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_3_3_1_0_0.cutWeight 0) p_3_3_1_0_0.history p_3_3_1_0_0_seedTab p_3_3_1_0_0_seedRun]; decide +kernel
private def p_3_3_1_0_0_pointTab (i : ℕ) : Mass := ML102.getD i (fun _ => 0)
private theorem p_3_3_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_3_3_1_0_0.cutWeight 2) i k = p_3_3_1_0_0_pointTab i k := running_eq_table_fast 25 (p_3_3_1_0_0.cutWeight 2) p_3_3_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_3_3_1_0_0_pointLimit_eq : p_3_3_1_0_0.pointLimit = 302607486279 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_3_3_1_0_0.cutWeight 2) (fun _ => p_3_3_1_0_0.initialMass) p_3_3_1_0_0_pointTab p_3_3_1_0_0_pointRun]; decide +kernel
theorem p_3_3_1_0_0_valid : p_3_3_1_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_3_3_1_0_0 W31 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_3_3_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_3_3_1_0_0

section Prof_p_3_3_2_0_0
def p_3_3_2_0_0 : Profile := ⟨HS74, ML120, [], [], ![0, 0, 0, 0], 0, 0, 271, 6087⟩
private def p_3_3_2_0_0_seedTab (i : ℕ) : Mass := ML104.getD i (fun _ => 0)
private theorem p_3_3_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_3_3_2_0_0.cutWeight 0) i k = p_3_3_2_0_0_seedTab i k := running_eq_table_fast 25 (p_3_3_2_0_0.cutWeight 0) p_3_3_2_0_0_seedTab (by decide) (by decide +kernel)
theorem p_3_3_2_0_0_seedLimit_eq : p_3_3_2_0_0.seedLimit = (340158482682 / 361 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_3_3_2_0_0.cutWeight 0) p_3_3_2_0_0.history p_3_3_2_0_0_seedTab p_3_3_2_0_0_seedRun]; decide +kernel
private def p_3_3_2_0_0_pointTab (i : ℕ) : Mass := ML105.getD i (fun _ => 0)
private theorem p_3_3_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_3_3_2_0_0.cutWeight 2) i k = p_3_3_2_0_0_pointTab i k := running_eq_table_fast 25 (p_3_3_2_0_0.cutWeight 2) p_3_3_2_0_0_pointTab (by decide) (by decide +kernel)
theorem p_3_3_2_0_0_pointLimit_eq : p_3_3_2_0_0.pointLimit = 308382663001 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_3_3_2_0_0.cutWeight 2) (fun _ => p_3_3_2_0_0.initialMass) p_3_3_2_0_0_pointTab p_3_3_2_0_0_pointRun]; decide +kernel
theorem p_3_3_2_0_0_valid : p_3_3_2_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_3_3_2_0_0 W32 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_3_3_2_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_3_3_2_0_0

section Prof_p_3_3_3_0_0
def p_3_3_3_0_0 : Profile := ⟨HS75, ML121, [], [], ![0, 0, 0, 0], 0, 0, 271, 6087⟩
private def p_3_3_3_0_0_seedTab (i : ℕ) : Mass := ML104.getD i (fun _ => 0)
private theorem p_3_3_3_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_3_3_3_0_0.cutWeight 0) i k = p_3_3_3_0_0_seedTab i k := running_eq_table_fast 25 (p_3_3_3_0_0.cutWeight 0) p_3_3_3_0_0_seedTab (by decide) (by decide +kernel)
theorem p_3_3_3_0_0_seedLimit_eq : p_3_3_3_0_0.seedLimit = (339046247458 / 361 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_3_3_3_0_0.cutWeight 0) p_3_3_3_0_0.history p_3_3_3_0_0_seedTab p_3_3_3_0_0_seedRun]; decide +kernel
private def p_3_3_3_0_0_pointTab (i : ℕ) : Mass := ML105.getD i (fun _ => 0)
private theorem p_3_3_3_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_3_3_3_0_0.cutWeight 2) i k = p_3_3_3_0_0_pointTab i k := running_eq_table_fast 25 (p_3_3_3_0_0.cutWeight 2) p_3_3_3_0_0_pointTab (by decide) (by decide +kernel)
theorem p_3_3_3_0_0_pointLimit_eq : p_3_3_3_0_0.pointLimit = 302607486279 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_3_3_3_0_0.cutWeight 2) (fun _ => p_3_3_3_0_0.initialMass) p_3_3_3_0_0_pointTab p_3_3_3_0_0_pointRun]; decide +kernel
theorem p_3_3_3_0_0_valid : p_3_3_3_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_3_3_3_0_0 W32 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_3_3_3_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_3_3_3_0_0

section Prof_pk1_18_0_0_0
def pk1_18_0_0_0 : Profile := ⟨HS76, ML122, [], [], ![0, 0, 0, 0], 0, 0, 271, 5506⟩
private def pk1_18_0_0_0_seedTab (i : ℕ) : Mass := ML42.getD i (fun _ => 0)
private theorem pk1_18_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_0_0_0.cutWeight 0) i k = pk1_18_0_0_0_seedTab i k := running_eq_table_fast 25 (pk1_18_0_0_0.cutWeight 0) pk1_18_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_18_0_0_0_seedLimit_eq : pk1_18_0_0_0.seedLimit = (2973662358163 / 2888 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_18_0_0_0.cutWeight 0) pk1_18_0_0_0.history pk1_18_0_0_0_seedTab pk1_18_0_0_0_seedRun]; decide +kernel
private def pk1_18_0_0_0_pointTab (i : ℕ) : Mass := ML43.getD i (fun _ => 0)
private theorem pk1_18_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_0_0_0.cutWeight 2) i k = pk1_18_0_0_0_pointTab i k := running_eq_table_fast 25 (pk1_18_0_0_0.cutWeight 2) pk1_18_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_18_0_0_0_pointLimit_eq : pk1_18_0_0_0.pointLimit = 331630612355 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_18_0_0_0.cutWeight 2) (fun _ => pk1_18_0_0_0.initialMass) pk1_18_0_0_0_pointTab pk1_18_0_0_0_pointRun]; decide +kernel
theorem pk1_18_0_0_0_valid : pk1_18_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_18_0_0_0 W15 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_18_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_18_0_0_0

section Prof_pk1_18_16_16_0
def pk1_18_16_16_0 : Profile := ⟨HS77, ML123, [], [], ![0, 0, 0, 0], 0, 0, 271, 4544⟩
private def pk1_18_16_16_0_seedTab (i : ℕ) : Mass := ML46.getD i (fun _ => 0)
private theorem pk1_18_16_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_16_16_0.cutWeight 0) i k = pk1_18_16_16_0_seedTab i k := running_eq_table_fast 25 (pk1_18_16_16_0.cutWeight 0) pk1_18_16_16_0_seedTab (by decide) (by decide +kernel)
theorem pk1_18_16_16_0_seedLimit_eq : pk1_18_16_16_0.seedLimit = (739055622737 / 722 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_18_16_16_0.cutWeight 0) pk1_18_16_16_0.history pk1_18_16_16_0_seedTab pk1_18_16_16_0_seedRun]; decide +kernel
private def pk1_18_16_16_0_pointTab (i : ℕ) : Mass := ML47.getD i (fun _ => 0)
private theorem pk1_18_16_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_16_16_0.cutWeight 2) i k = pk1_18_16_16_0_pointTab i k := running_eq_table_fast 25 (pk1_18_16_16_0.cutWeight 2) pk1_18_16_16_0_pointTab (by decide) (by decide +kernel)
theorem pk1_18_16_16_0_pointLimit_eq : pk1_18_16_16_0.pointLimit = 331630612355 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_18_16_16_0.cutWeight 2) (fun _ => pk1_18_16_16_0.initialMass) pk1_18_16_16_0_pointTab pk1_18_16_16_0_pointRun]; decide +kernel
theorem pk1_18_16_16_0_valid : pk1_18_16_16_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_18_16_16_0 W17 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_18_16_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_18_16_16_0

section Prof_pk1_18_18_16_0
def pk1_18_18_16_0 : Profile := ⟨HS78, ML124, [], [], ![0, 0, 0, 0], 0, 0, 271, 4544⟩
private def pk1_18_18_16_0_seedTab (i : ℕ) : Mass := ML54.getD i (fun _ => 0)
private theorem pk1_18_18_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_18_16_0.cutWeight 0) i k = pk1_18_18_16_0_seedTab i k := running_eq_table_fast 25 (pk1_18_18_16_0.cutWeight 0) pk1_18_18_16_0_seedTab (by decide) (by decide +kernel)
theorem pk1_18_18_16_0_seedLimit_eq : pk1_18_18_16_0.seedLimit = (704412185537 / 722 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_18_18_16_0.cutWeight 0) pk1_18_18_16_0.history pk1_18_18_16_0_seedTab pk1_18_18_16_0_seedRun]; decide +kernel
private def pk1_18_18_16_0_pointTab (i : ℕ) : Mass := ML55.getD i (fun _ => 0)
private theorem pk1_18_18_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_18_16_0.cutWeight 2) i k = pk1_18_18_16_0_pointTab i k := running_eq_table_fast 25 (pk1_18_18_16_0.cutWeight 2) pk1_18_18_16_0_pointTab (by decide) (by decide +kernel)
theorem pk1_18_18_16_0_pointLimit_eq : pk1_18_18_16_0.pointLimit = 331630612355 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_18_18_16_0.cutWeight 2) (fun _ => pk1_18_18_16_0.initialMass) pk1_18_18_16_0_pointTab pk1_18_18_16_0_pointRun]; decide +kernel
theorem pk1_18_18_16_0_valid : pk1_18_18_16_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_18_18_16_0 W17 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_18_18_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_18_18_16_0

section Prof_pk1_18_18_18_0
def pk1_18_18_18_0 : Profile := ⟨HS79, ML125, [], [], ![0, 0, 0, 0], 0, 0, 271, 4544⟩
private def pk1_18_18_18_0_seedTab (i : ℕ) : Mass := ML57.getD i (fun _ => 0)
private theorem pk1_18_18_18_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_18_18_0.cutWeight 0) i k = pk1_18_18_18_0_seedTab i k := running_eq_table_fast 25 (pk1_18_18_18_0.cutWeight 0) pk1_18_18_18_0_seedTab (by decide) (by decide +kernel)
theorem pk1_18_18_18_0_seedLimit_eq : pk1_18_18_18_0.seedLimit = (683335356489 / 722 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_18_18_18_0.cutWeight 0) pk1_18_18_18_0.history pk1_18_18_18_0_seedTab pk1_18_18_18_0_seedRun]; decide +kernel
private def pk1_18_18_18_0_pointTab (i : ℕ) : Mass := ML58.getD i (fun _ => 0)
private theorem pk1_18_18_18_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_18_18_0.cutWeight 2) i k = pk1_18_18_18_0_pointTab i k := running_eq_table_fast 25 (pk1_18_18_18_0.cutWeight 2) pk1_18_18_18_0_pointTab (by decide) (by decide +kernel)
theorem pk1_18_18_18_0_pointLimit_eq : pk1_18_18_18_0.pointLimit = 331630612355 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_18_18_18_0.cutWeight 2) (fun _ => pk1_18_18_18_0.initialMass) pk1_18_18_18_0_pointTab pk1_18_18_18_0_pointRun]; decide +kernel
theorem pk1_18_18_18_0_valid : pk1_18_18_18_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_18_18_18_0 W18 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_18_18_18_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_18_18_18_0

section Prof_pk1_2_0_0_0
def pk1_2_0_0_0 : Profile := ⟨HS80, ML97, [], [], ![0, 0, 0, 0], 0, 0, 271, 6087⟩
private def pk1_2_0_0_0_seedTab (i : ℕ) : Mass := ML98.getD i (fun _ => 0)
private theorem pk1_2_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_2_0_0_0.cutWeight 0) i k = pk1_2_0_0_0_seedTab i k := running_eq_table_fast 25 (pk1_2_0_0_0.cutWeight 0) pk1_2_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_2_0_0_0_seedLimit_eq : pk1_2_0_0_0.seedLimit = (372495913974 / 361 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_2_0_0_0.cutWeight 0) pk1_2_0_0_0.history pk1_2_0_0_0_seedTab pk1_2_0_0_0_seedRun]; decide +kernel
private def pk1_2_0_0_0_pointTab (i : ℕ) : Mass := ML99.getD i (fun _ => 0)
private theorem pk1_2_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_2_0_0_0.cutWeight 2) i k = pk1_2_0_0_0_pointTab i k := running_eq_table_fast 25 (pk1_2_0_0_0.cutWeight 2) pk1_2_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_2_0_0_0_pointLimit_eq : pk1_2_0_0_0.pointLimit = 331630612355 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_2_0_0_0.cutWeight 2) (fun _ => pk1_2_0_0_0.initialMass) pk1_2_0_0_0_pointTab pk1_2_0_0_0_pointRun]; decide +kernel
theorem pk1_2_0_0_0_valid : pk1_2_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_2_0_0_0 W31 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_2_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_2_0_0_0

section Prof_pk1_2_2_0_0
def pk1_2_2_0_0 : Profile := ⟨HS81, ML100, [], [], ![0, 0, 0, 0], 0, 0, 271, 6087⟩
private def pk1_2_2_0_0_seedTab (i : ℕ) : Mass := ML101.getD i (fun _ => 0)
private theorem pk1_2_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_2_2_0_0.cutWeight 0) i k = pk1_2_2_0_0_seedTab i k := running_eq_table_fast 25 (pk1_2_2_0_0.cutWeight 0) pk1_2_2_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_2_2_0_0_seedLimit_eq : pk1_2_2_0_0.seedLimit = (355174195374 / 361 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_2_2_0_0.cutWeight 0) pk1_2_2_0_0.history pk1_2_2_0_0_seedTab pk1_2_2_0_0_seedRun]; decide +kernel
private def pk1_2_2_0_0_pointTab (i : ℕ) : Mass := ML102.getD i (fun _ => 0)
private theorem pk1_2_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_2_2_0_0.cutWeight 2) i k = pk1_2_2_0_0_pointTab i k := running_eq_table_fast 25 (pk1_2_2_0_0.cutWeight 2) pk1_2_2_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_2_2_0_0_pointLimit_eq : pk1_2_2_0_0.pointLimit = 331630612355 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_2_2_0_0.cutWeight 2) (fun _ => pk1_2_2_0_0.initialMass) pk1_2_2_0_0_pointTab pk1_2_2_0_0_pointRun]; decide +kernel
theorem pk1_2_2_0_0_valid : pk1_2_2_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_2_2_0_0 W31 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_2_2_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_2_2_0_0

section Prof_pk1_2_2_2_0
def pk1_2_2_2_0 : Profile := ⟨HS82, ML103, [], [], ![0, 0, 0, 0], 0, 0, 271, 6087⟩
private def pk1_2_2_2_0_seedTab (i : ℕ) : Mass := ML104.getD i (fun _ => 0)
private theorem pk1_2_2_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_2_2_2_0.cutWeight 0) i k = pk1_2_2_2_0_seedTab i k := running_eq_table_fast 25 (pk1_2_2_2_0.cutWeight 0) pk1_2_2_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_2_2_2_0_seedLimit_eq : pk1_2_2_2_0.seedLimit = (344635780850 / 361 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_2_2_2_0.cutWeight 0) pk1_2_2_2_0.history pk1_2_2_2_0_seedTab pk1_2_2_2_0_seedRun]; decide +kernel
private def pk1_2_2_2_0_pointTab (i : ℕ) : Mass := ML105.getD i (fun _ => 0)
private theorem pk1_2_2_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_2_2_2_0.cutWeight 2) i k = pk1_2_2_2_0_pointTab i k := running_eq_table_fast 25 (pk1_2_2_2_0.cutWeight 2) pk1_2_2_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_2_2_2_0_pointLimit_eq : pk1_2_2_2_0.pointLimit = 331630612355 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_2_2_2_0.cutWeight 2) (fun _ => pk1_2_2_2_0.initialMass) pk1_2_2_2_0_pointTab pk1_2_2_2_0_pointRun]; decide +kernel
theorem pk1_2_2_2_0_valid : pk1_2_2_2_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_2_2_2_0 W32 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_2_2_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_2_2_2_0

section Prof_pk1_30_0_0_0
def pk1_30_0_0_0 : Profile := ⟨HS83, ML126, [], [], ![0, 0, 0, 0], 0, 0, 271, 5506⟩
private def pk1_30_0_0_0_seedTab (i : ℕ) : Mass := ML127.getD i (fun _ => 0)
private theorem pk1_30_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_0_0_0.cutWeight 0) i k = pk1_30_0_0_0_seedTab i k := running_eq_table_fast 25 (pk1_30_0_0_0.cutWeight 0) pk1_30_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_0_0_0_seedLimit_eq : pk1_30_0_0_0.seedLimit = (2872585529187 / 2888 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_0_0_0.cutWeight 0) pk1_30_0_0_0.history pk1_30_0_0_0_seedTab pk1_30_0_0_0_seedRun]; decide +kernel
private def pk1_30_0_0_0_pointTab (i : ℕ) : Mass := ML128.getD i (fun _ => 0)
private theorem pk1_30_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_0_0_0.cutWeight 2) i k = pk1_30_0_0_0_pointTab i k := running_eq_table_fast 25 (pk1_30_0_0_0.cutWeight 2) pk1_30_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_0_0_0_pointLimit_eq : pk1_30_0_0_0.pointLimit = 331630612355 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_0_0_0.cutWeight 2) (fun _ => pk1_30_0_0_0.initialMass) pk1_30_0_0_0_pointTab pk1_30_0_0_0_pointRun]; decide +kernel
theorem pk1_30_0_0_0_valid : pk1_30_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_0_0_0 W35 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_0_0_0

section Prof_pk1_30_16_16_0
def pk1_30_16_16_0 : Profile := ⟨HS84, ML129, [], [], ![0, 0, 0, 0], 0, 0, 271, 4544⟩
private def pk1_30_16_16_0_seedTab (i : ℕ) : Mass := ML130.getD i (fun _ => 0)
private theorem pk1_30_16_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_16_16_0.cutWeight 0) i k = pk1_30_16_16_0_seedTab i k := running_eq_table_fast 25 (pk1_30_16_16_0.cutWeight 0) pk1_30_16_16_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_16_16_0_seedLimit_eq : pk1_30_16_16_0.seedLimit = (715811030565 / 722 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_16_16_0.cutWeight 0) pk1_30_16_16_0.history pk1_30_16_16_0_seedTab pk1_30_16_16_0_seedRun]; decide +kernel
private def pk1_30_16_16_0_pointTab (i : ℕ) : Mass := ML131.getD i (fun _ => 0)
private theorem pk1_30_16_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_16_16_0.cutWeight 2) i k = pk1_30_16_16_0_pointTab i k := running_eq_table_fast 25 (pk1_30_16_16_0.cutWeight 2) pk1_30_16_16_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_16_16_0_pointLimit_eq : pk1_30_16_16_0.pointLimit = 331630612355 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_16_16_0.cutWeight 2) (fun _ => pk1_30_16_16_0.initialMass) pk1_30_16_16_0_pointTab pk1_30_16_16_0_pointRun]; decide +kernel
theorem pk1_30_16_16_0_valid : pk1_30_16_16_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_16_16_0 W36 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_16_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_16_16_0

section Prof_pk1_30_28_16_0
def pk1_30_28_16_0 : Profile := ⟨HS85, ML132, [], [], ![0, 0, 0, 0], 0, 0, 271, 4544⟩
private def pk1_30_28_16_0_seedTab (i : ℕ) : Mass := ML133.getD i (fun _ => 0)
private theorem pk1_30_28_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_28_16_0.cutWeight 0) i k = pk1_30_28_16_0_seedTab i k := running_eq_table_fast 25 (pk1_30_28_16_0.cutWeight 0) pk1_30_28_16_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_28_16_0_seedLimit_eq : pk1_30_28_16_0.seedLimit = (696482682635 / 722 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_28_16_0.cutWeight 0) pk1_30_28_16_0.history pk1_30_28_16_0_seedTab pk1_30_28_16_0_seedRun]; decide +kernel
private def pk1_30_28_16_0_pointTab (i : ℕ) : Mass := ML134.getD i (fun _ => 0)
private theorem pk1_30_28_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_28_16_0.cutWeight 2) i k = pk1_30_28_16_0_pointTab i k := running_eq_table_fast 25 (pk1_30_28_16_0.cutWeight 2) pk1_30_28_16_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_28_16_0_pointLimit_eq : pk1_30_28_16_0.pointLimit = 331630612355 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_28_16_0.cutWeight 2) (fun _ => pk1_30_28_16_0.initialMass) pk1_30_28_16_0_pointTab pk1_30_28_16_0_pointRun]; decide +kernel
theorem pk1_30_28_16_0_valid : pk1_30_28_16_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_28_16_0 W37 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_28_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_28_16_0

section Prof_pk1_30_28_28_0
def pk1_30_28_28_0 : Profile := ⟨HS86, ML135, [], [], ![0, 0, 0, 0], 0, 0, 271, 4544⟩
private def pk1_30_28_28_0_seedTab (i : ℕ) : Mass := ML136.getD i (fun _ => 0)
private theorem pk1_30_28_28_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_28_28_0.cutWeight 0) i k = pk1_30_28_28_0_seedTab i k := running_eq_table_fast 25 (pk1_30_28_28_0.cutWeight 0) pk1_30_28_28_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_28_28_0_seedLimit_eq : pk1_30_28_28_0.seedLimit = (677529297463 / 722 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_28_28_0.cutWeight 0) pk1_30_28_28_0.history pk1_30_28_28_0_seedTab pk1_30_28_28_0_seedRun]; decide +kernel
private def pk1_30_28_28_0_pointTab (i : ℕ) : Mass := ML137.getD i (fun _ => 0)
private theorem pk1_30_28_28_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_28_28_0.cutWeight 2) i k = pk1_30_28_28_0_pointTab i k := running_eq_table_fast 25 (pk1_30_28_28_0.cutWeight 2) pk1_30_28_28_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_28_28_0_pointLimit_eq : pk1_30_28_28_0.pointLimit = 331630612355 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_28_28_0.cutWeight 2) (fun _ => pk1_30_28_28_0.initialMass) pk1_30_28_28_0_pointTab pk1_30_28_28_0_pointRun]; decide +kernel
theorem pk1_30_28_28_0_valid : pk1_30_28_28_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_28_28_0 W38 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_28_28_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_28_28_0

section Prof_pk1_30_30_16_0
def pk1_30_30_16_0 : Profile := ⟨HS87, ML138, [], [], ![0, 0, 0, 0], 0, 0, 271, 4544⟩
private def pk1_30_30_16_0_seedTab (i : ℕ) : Mass := ML139.getD i (fun _ => 0)
private theorem pk1_30_30_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_16_0.cutWeight 0) i k = pk1_30_30_16_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_16_0.cutWeight 0) pk1_30_30_16_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_16_0_seedLimit_eq : pk1_30_30_16_0.seedLimit = (661839245435 / 722 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_16_0.cutWeight 0) pk1_30_30_16_0.history pk1_30_30_16_0_seedTab pk1_30_30_16_0_seedRun]; decide +kernel
private def pk1_30_30_16_0_pointTab (i : ℕ) : Mass := ML140.getD i (fun _ => 0)
private theorem pk1_30_30_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_16_0.cutWeight 2) i k = pk1_30_30_16_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_16_0.cutWeight 2) pk1_30_30_16_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_16_0_pointLimit_eq : pk1_30_30_16_0.pointLimit = 331630612355 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_16_0.cutWeight 2) (fun _ => pk1_30_30_16_0.initialMass) pk1_30_30_16_0_pointTab pk1_30_30_16_0_pointRun]; decide +kernel
theorem pk1_30_30_16_0_valid : pk1_30_30_16_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_16_0 W37 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_16_0

section Prof_pk1_30_30_30_0
def pk1_30_30_30_0 : Profile := ⟨HS88, ML141, [], [], ![0, 0, 0, 0], 0, 0, 271, 4544⟩
private def pk1_30_30_30_0_seedTab (i : ℕ) : Mass := ML111.getD i (fun _ => 0)
private theorem pk1_30_30_30_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_30_0.cutWeight 0) i k = pk1_30_30_30_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_30_0.cutWeight 0) pk1_30_30_30_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_30_0_seedLimit_eq : pk1_30_30_30_0.seedLimit = (619853164983 / 722 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_30_0.cutWeight 0) pk1_30_30_30_0.history pk1_30_30_30_0_seedTab pk1_30_30_30_0_seedRun]; decide +kernel
private def pk1_30_30_30_0_pointTab (i : ℕ) : Mass := ML112.getD i (fun _ => 0)
private theorem pk1_30_30_30_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_30_0.cutWeight 2) i k = pk1_30_30_30_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_30_0.cutWeight 2) pk1_30_30_30_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_30_0_pointLimit_eq : pk1_30_30_30_0.pointLimit = 331630612355 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_30_0.cutWeight 2) (fun _ => pk1_30_30_30_0.initialMass) pk1_30_30_30_0_pointTab pk1_30_30_30_0_pointRun]; decide +kernel
theorem pk1_30_30_30_0_valid : pk1_30_30_30_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_30_0 W34 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_30_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_30_0

section Prof_pk2_29_29_0_0
def pk2_29_29_0_0 : Profile := ⟨HS89, ML142, [], [], ![0, 0, 0, 0], 0, 0, 271, 4927⟩
private def pk2_29_29_0_0_seedTab (i : ℕ) : Mass := ML143.getD i (fun _ => 0)
private theorem pk2_29_29_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_0_0.cutWeight 0) i k = pk2_29_29_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_0_0.cutWeight 0) pk2_29_29_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_0_0_seedLimit_eq : pk2_29_29_0_0.seedLimit = (3366750191327 / 2888 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_0_0.cutWeight 0) pk2_29_29_0_0.history pk2_29_29_0_0_seedTab pk2_29_29_0_0_seedRun]; decide +kernel
private def pk2_29_29_0_0_pointTab (i : ℕ) : Mass := ML144.getD i (fun _ => 0)
private theorem pk2_29_29_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_0_0.cutWeight 2) i k = pk2_29_29_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_0_0.cutWeight 2) pk2_29_29_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_0_0_pointLimit_eq : pk2_29_29_0_0.pointLimit = 308382663001 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_0_0.cutWeight 2) (fun _ => pk2_29_29_0_0.initialMass) pk2_29_29_0_0_pointTab pk2_29_29_0_0_pointRun]; decide +kernel
theorem pk2_29_29_0_0_valid : pk2_29_29_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_0_0 W39 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_0_0

section Prof_pk2_29_29_16_0
def pk2_29_29_16_0 : Profile := ⟨HS90, ML145, [], [], ![0, 0, 0, 0], 0, 0, 271, 4544⟩
private def pk2_29_29_16_0_seedTab (i : ℕ) : Mass := ML146.getD i (fun _ => 0)
private theorem pk2_29_29_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_16_0.cutWeight 0) i k = pk2_29_29_16_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_16_0.cutWeight 0) pk2_29_29_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_16_0_seedLimit_eq : pk2_29_29_16_0.seedLimit = (840920807123 / 722 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_16_0.cutWeight 0) pk2_29_29_16_0.history pk2_29_29_16_0_seedTab pk2_29_29_16_0_seedRun]; decide +kernel
private def pk2_29_29_16_0_pointTab (i : ℕ) : Mass := ML147.getD i (fun _ => 0)
private theorem pk2_29_29_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_16_0.cutWeight 2) i k = pk2_29_29_16_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_16_0.cutWeight 2) pk2_29_29_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_16_0_pointLimit_eq : pk2_29_29_16_0.pointLimit = 308382663001 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_16_0.cutWeight 2) (fun _ => pk2_29_29_16_0.initialMass) pk2_29_29_16_0_pointTab pk2_29_29_16_0_pointRun]; decide +kernel
theorem pk2_29_29_16_0_valid : pk2_29_29_16_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_16_0 W40 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_16_0

section Prof_pk2_29_29_29_0
def pk2_29_29_29_0 : Profile := ⟨HS91, ML148, [], [], ![0, 0, 0, 0], 0, 0, 271, 4544⟩
private def pk2_29_29_29_0_seedTab (i : ℕ) : Mass := ML149.getD i (fun _ => 0)
private theorem pk2_29_29_29_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_29_0.cutWeight 0) i k = pk2_29_29_29_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_29_0.cutWeight 0) pk2_29_29_29_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_29_0_seedLimit_eq : pk2_29_29_29_0.seedLimit = (820571036407 / 722 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_29_0.cutWeight 0) pk2_29_29_29_0.history pk2_29_29_29_0_seedTab pk2_29_29_29_0_seedRun]; decide +kernel
private def pk2_29_29_29_0_pointTab (i : ℕ) : Mass := ML150.getD i (fun _ => 0)
private theorem pk2_29_29_29_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_29_0.cutWeight 2) i k = pk2_29_29_29_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_29_0.cutWeight 2) pk2_29_29_29_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_29_0_pointLimit_eq : pk2_29_29_29_0.pointLimit = 302607486279 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_29_0.cutWeight 2) (fun _ => pk2_29_29_29_0.initialMass) pk2_29_29_29_0_pointTab pk2_29_29_29_0_pointRun]; decide +kernel
theorem pk2_29_29_29_0_valid : pk2_29_29_29_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_29_0 W29 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_29_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_29_0

end
end Koala6978.Band78B.WideProfiles
