import ProximityPrize.SubmissionLower.MiddleWindow7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleWindow7000

open Koala7000.Protocol
open Koala7000.MiddleBanks (WindowCert MiddleBanksData middle_banks_7000 win win0 win1 win2 win3 win4 win5 win6 win7 win8 win9)
open Koala7000.Bezout3Cap
open Koala7000.StaticDiff (IsZFree zCoeff T7000 b7000 hasCap3_mono)
open Koala7000.StaticSurface
open Koala7000.FloorBeforeFrob
open Koala7000.Cascade26A
open Koala7000.IsolatedJet22J
open Koala7000.Closing
open Koala6971.Order2 (Source2 evalAt2 sourceHasse2)

noncomputable section

private theorem box_9_0 : boxCertOK win9 (42, 12, 5) (179, 57, 25) (42, 12, 5) (136, 31, 12) 86 1 179 19 false = true := by decide +kernel
private theorem box_9_1 : boxCertOK win9 (42, 12, 5) (166, 44, 12) (42, 12, 5) (136, 31, 25) 86 1 179 19 false = true := by decide +kernel
private theorem box_9_2 : boxCertOK win9 (42, 12, 5) (147, 25, 25) (42, 12, 5) (136, 43, 17) 86 1 179 19 false = true := by decide +kernel
private theorem box_9_3 : boxCertOK win9 (42, 12, 5) (147, 25, 7) (42, 12, 5) (136, 37, 25) 86 1 179 19 false = true := by decide +kernel
private theorem box_9_4 : boxCertOK win9 (42, 12, 5) (141, 19, 7) (42, 12, 5) (136, 43, 25) 86 1 179 19 false = true := by decide +kernel
private theorem box_9_5 : boxCertOK win9 (42, 12, 5) (42, 42, 25) (42, 12, 5) (179, 37, 8) 86 1 179 19 false = true := by decide +kernel
private theorem box_9_6 : boxCertOK win9 (42, 12, 5) (42, 42, 16) (42, 12, 5) (179, 37, 17) 86 1 179 19 false = true := by decide +kernel
private theorem box_9_7 : boxCertOK win9 (42, 12, 5) (42, 39, 7) (42, 12, 5) (157, 37, 25) 86 1 179 19 false = true := by decide +kernel
private theorem box_9_8 : boxCertOK win9 (42, 12, 5) (21, 21, 7) (42, 12, 5) (179, 37, 25) 86 1 179 19 false = true := by decide +kernel
private theorem box_9_9 : boxCertOK win9 (42, 12, 5) (42, 19, 19) (42, 12, 5) (179, 43, 16) 86 1 179 19 false = true := by decide +kernel
private theorem box_9_10 : boxCertOK win9 (42, 12, 5) (42, 19, 8) (42, 12, 5) (165, 43, 22) 86 1 179 19 false = true := by decide +kernel
private theorem box_9_11 : boxCertOK win9 (42, 12, 5) (42, 19, 2) (42, 12, 5) (155, 43, 25) 86 1 179 19 false = true := by decide +kernel
private theorem box_9_12 : boxCertOK win9 (42, 12, 5) (23, 19, 2) (42, 12, 5) (160, 40, 25) 86 1 179 19 false = true := by decide +kernel
private theorem box_9_13 : boxCertOK win9 (23, 16, 2) (23, 16, 2) (160, 43, 25) (160, 43, 25) 179 19 179 19 true = true := by decide +kernel
private theorem box_9_14 : boxCertOK win9 (18, 18, 2) (18, 18, 2) (165, 43, 25) (165, 43, 25) 179 19 179 19 true = true := by decide +kernel
private theorem box_9_15 : boxCertOK win9 (13, 13, 8) (13, 13, 8) (166, 43, 20) (166, 43, 20) 179 19 179 19 true = true := by decide +kernel
private theorem box_9_16 : boxCertOK win9 (13, 13, 4) (13, 13, 4) (166, 43, 25) (166, 43, 25) 179 19 179 19 true = true := by decide +kernel
private theorem box_9_17 : boxCertOK win9 (12, 12, 8) (12, 12, 8) (179, 43, 20) (179, 43, 20) 179 19 179 19 true = true := by decide +kernel
private theorem box_9_18 : boxCertOK win9 (12, 12, 4) (12, 12, 4) (179, 43, 25) (179, 43, 25) 179 19 179 19 true = true := by decide +kernel
private theorem box_9_19 : boxCertOK win9 (42, 12, 5) (135, 13, 13) (42, 12, 5) (108, 57, 25) 86 1 179 19 false = true := by decide +kernel
private theorem box_9_20 : boxCertOK win9 (42, 12, 5) (70, 13, 13) (42, 12, 5) (171, 50, 14) 86 1 179 19 false = true := by decide +kernel
private theorem box_9_21 : boxCertOK win9 (42, 12, 5) (70, 6, 6) (42, 12, 5) (171, 57, 14) 86 1 179 19 false = true := by decide +kernel
private theorem box_9_22 : boxCertOK win9 (42, 12, 5) (70, 13, 10) (42, 12, 5) (122, 57, 25) 86 1 179 19 false = true := by decide +kernel
private theorem box_9_23 : boxCertOK win9 (42, 12, 5) (56, 13, 10) (42, 12, 5) (127, 54, 25) 86 1 179 19 false = true := by decide +kernel
private theorem box_9_24 : boxCertOK win9 (42, 12, 5) (51, 13, 10) (42, 12, 5) (170, 53, 15) 86 1 179 19 false = true := by decide +kernel
private theorem box_9_25 : boxCertOK win9 (42, 12, 5) (51, 13, 9) (42, 12, 5) (129, 53, 25) 86 1 179 19 false = true := by decide +kernel
private theorem box_9_26 : boxCertOK win9 (42, 12, 5) (49, 13, 9) (42, 12, 5) (167, 52, 16) 86 1 179 19 false = true := by decide +kernel
private theorem box_9_27 : boxCertOK win9 (49, 4, 4) (49, 4, 4) (167, 53, 16) (167, 53, 16) 179 19 179 19 true = true := by decide +kernel
private theorem box_9_28 : boxCertOK win9 (42, 12, 5) (49, 13, 8) (42, 12, 5) (130, 52, 25) 86 1 179 19 false = true := by decide +kernel
private theorem box_9_29 : boxCertOK win9 (49, 4, 4) (49, 4, 4) (130, 53, 25) (130, 53, 25) 179 19 179 19 true = true := by decide +kernel
private theorem box_9_30 : boxCertOK win9 (42, 12, 5) (48, 13, 8) (42, 12, 5) (131, 52, 25) 86 1 179 19 false = true := by decide +kernel
private theorem box_9_31 : boxCertOK win9 (42, 12, 5) (47, 13, 8) (42, 12, 5) (132, 51, 25) 86 1 179 19 false = true := by decide +kernel
private theorem box_9_32 : boxCertOK win9 (42, 12, 5) (47, 5, 5) (42, 12, 5) (132, 52, 20) 86 1 179 19 false = true := by decide +kernel
private theorem box_9_33 : boxCertOK win9 (47, 5, 4) (47, 5, 4) (132, 52, 25) (132, 52, 25) 179 19 179 19 true = true := by decide +kernel
private theorem box_9_34 : boxCertOK win9 (42, 12, 5) (46, 13, 8) (42, 12, 5) (133, 51, 25) 86 1 179 19 false = true := by decide +kernel
private theorem box_9_35 : boxCertOK win9 (42, 12, 5) (46, 5, 5) (42, 12, 5) (133, 52, 20) 86 1 179 19 false = true := by decide +kernel
private theorem box_9_36 : boxCertOK win9 (46, 5, 4) (46, 5, 4) (133, 52, 25) (133, 52, 25) 179 19 179 19 true = true := by decide +kernel
private theorem box_9_37 : boxCertOK win9 (42, 12, 5) (45, 13, 8) (42, 12, 5) (134, 51, 24) 86 1 179 19 false = true := by decide +kernel
private theorem box_9_38 : boxCertOK win9 (42, 12, 5) (45, 13, 0) (42, 12, 5) (134, 47, 25) 86 1 179 19 false = true := by decide +kernel
private theorem box_9_39 : boxCertOK win9 (45, 9, 0) (45, 9, 0) (134, 51, 25) (134, 51, 25) 179 19 179 19 true = true := by decide +kernel
private theorem box_9_40 : boxCertOK win9 (45, 5, 5) (45, 5, 5) (134, 52, 20) (134, 52, 20) 179 19 179 19 true = true := by decide +kernel
private theorem box_9_41 : boxCertOK win9 (45, 5, 4) (45, 5, 4) (134, 52, 25) (134, 52, 25) 179 19 179 19 true = true := by decide +kernel
private theorem box_9_42 : boxCertOK win9 (42, 12, 5) (44, 13, 8) (42, 12, 5) (164, 51, 17) 86 1 179 19 false = true := by decide +kernel
private theorem box_9_43 : boxCertOK win9 (14, 13, 8) (14, 13, 8) (167, 51, 17) (167, 51, 17) 179 19 179 19 true = true := by decide +kernel
private theorem box_9_44 : boxCertOK win9 (42, 12, 5) (44, 13, 7) (42, 12, 5) (159, 51, 18) 86 1 179 19 false = true := by decide +kernel
private theorem box_9_45 : boxCertOK win9 (42, 12, 5) (19, 13, 7) (42, 12, 5) (160, 47, 18) 86 1 179 19 false = true := by decide +kernel
private theorem box_9_46 : boxCertOK win9 (19, 9, 7) (19, 9, 7) (160, 51, 18) (160, 51, 18) 179 19 179 19 true = true := by decide +kernel
private theorem box_9_47 : boxCertOK win9 (18, 13, 7) (18, 13, 7) (161, 51, 18) (161, 51, 18) 179 19 179 19 true = true := by decide +kernel
private theorem box_9_48 : boxCertOK win9 (17, 13, 7) (17, 13, 7) (162, 51, 18) (162, 51, 18) 179 19 179 19 true = true := by decide +kernel
private theorem box_9_49 : boxCertOK win9 (42, 12, 5) (44, 13, 6) (42, 12, 5) (135, 51, 24) 86 1 179 19 false = true := by decide +kernel
private theorem box_9_50 : boxCertOK win9 (42, 12, 5) (44, 13, 0) (42, 12, 5) (135, 47, 25) 86 1 179 19 false = true := by decide +kernel
private theorem box_9_51 : boxCertOK win9 (44, 9, 0) (44, 9, 0) (135, 51, 25) (135, 51, 25) 179 19 179 19 true = true := by decide +kernel
private theorem box_9_52 : boxCertOK win9 (42, 12, 5) (43, 13, 6) (42, 12, 5) (154, 51, 19) 86 1 179 19 false = true := by decide +kernel
private theorem box_9_53 : boxCertOK win9 (42, 12, 5) (24, 13, 6) (42, 12, 5) (156, 47, 19) 86 1 179 19 false = true := by decide +kernel
private theorem box_9_54 : boxCertOK win9 (24, 9, 6) (24, 9, 6) (156, 51, 19) (156, 51, 19) 179 19 179 19 true = true := by decide +kernel
private theorem box_9_55 : boxCertOK win9 (22, 13, 6) (22, 13, 6) (158, 47, 19) (158, 47, 19) 179 19 179 19 true = true := by decide +kernel
private theorem box_9_56 : boxCertOK win9 (22, 9, 6) (22, 9, 6) (158, 51, 19) (158, 51, 19) 179 19 179 19 true = true := by decide +kernel
private theorem box_9_57 : boxCertOK win9 (42, 12, 5) (43, 13, 5) (42, 12, 5) (152, 44, 25) 86 1 179 19 false = true := by decide +kernel
private theorem box_9_58 : boxCertOK win9 (26, 13, 5) (26, 13, 5) (153, 44, 25) (153, 44, 25) 179 19 179 19 true = true := by decide +kernel
private theorem box_9_59 : boxCertOK win9 (25, 13, 5) (25, 13, 5) (154, 44, 25) (154, 44, 25) 179 19 179 19 true = true := by decide +kernel
private theorem box_9_60 : boxCertOK win9 (42, 12, 5) (43, 12, 5) (42, 12, 5) (151, 45, 24) 86 1 179 19 false = true := by decide +kernel
private theorem box_9_61 : boxCertOK win9 (42, 12, 5) (43, 11, 5) (42, 12, 5) (147, 50, 21) 86 1 179 19 false = true := by decide +kernel
private theorem box_9_62 : boxCertOK win9 (42, 12, 5) (43, 11, 3) (42, 12, 5) (141, 48, 23) 86 1 179 19 false = true := by decide +kernel
private theorem box_9_63 : boxCertOK win9 (37, 11, 3) (37, 11, 3) (147, 48, 23) (147, 48, 23) 179 19 179 19 true = true := by decide +kernel
private theorem box_9_64 : boxCertOK win9 (43, 8, 3) (43, 8, 3) (147, 50, 23) (147, 50, 23) 179 19 179 19 true = true := by decide +kernel
private theorem box_9_65 : boxCertOK win9 (43, 6, 5) (43, 6, 5) (139, 51, 23) (139, 51, 23) 179 19 179 19 true = true := by decide +kernel
private theorem box_9_66 : boxCertOK win9 (39, 6, 5) (39, 6, 5) (147, 51, 23) (147, 51, 23) 179 19 179 19 true = true := by decide +kernel
private theorem box_9_67 : boxCertOK win9 (31, 11, 5) (31, 11, 5) (148, 47, 23) (148, 47, 23) 179 19 179 19 true = true := by decide +kernel
private theorem box_9_68 : boxCertOK win9 (31, 9, 5) (31, 9, 5) (148, 51, 23) (148, 51, 23) 179 19 179 19 true = true := by decide +kernel
private theorem box_9_69 : boxCertOK win9 (30, 11, 5) (30, 11, 5) (151, 47, 23) (151, 47, 23) 179 19 179 19 true = true := by decide +kernel
private theorem box_9_70 : boxCertOK win9 (30, 9, 5) (30, 9, 5) (151, 51, 23) (151, 51, 23) 179 19 179 19 true = true := by decide +kernel
private theorem box_9_71 : boxCertOK win9 (43, 11, 1) (43, 11, 1) (140, 51, 24) (140, 51, 24) 179 19 179 19 true = true := by decide +kernel
private theorem box_9_72 : boxCertOK win9 (38, 11, 1) (38, 11, 1) (151, 51, 24) (151, 51, 24) 179 19 179 19 true = true := by decide +kernel
private theorem box_9_73 : boxCertOK win9 (27, 12, 5) (27, 12, 5) (154, 46, 24) (154, 46, 24) 179 19 179 19 true = true := by decide +kernel
private theorem box_9_74 : boxCertOK win9 (27, 10, 5) (27, 10, 5) (154, 48, 24) (154, 48, 24) 179 19 179 19 true = true := by decide +kernel
private theorem box_9_75 : boxCertOK win9 (27, 8, 5) (27, 8, 5) (154, 51, 24) (154, 51, 24) 179 19 179 19 true = true := by decide +kernel
private theorem box_9_76 : boxCertOK win9 (43, 12, 0) (43, 12, 0) (138, 51, 25) (138, 51, 25) 179 19 179 19 true = true := by decide +kernel
private theorem box_9_77 : boxCertOK win9 (40, 12, 0) (40, 12, 0) (141, 51, 25) (141, 51, 25) 179 19 179 19 true = true := by decide +kernel
private theorem box_9_78 : boxCertOK win9 (37, 12, 0) (37, 12, 0) (147, 51, 25) (147, 51, 25) 179 19 179 19 true = true := by decide +kernel
private theorem box_9_79 : boxCertOK win9 (31, 12, 0) (31, 12, 0) (154, 51, 25) (154, 51, 25) 179 19 179 19 true = true := by decide +kernel
private theorem box_9_80 : boxCertOK win9 (24, 13, 5) (24, 13, 5) (158, 46, 22) (158, 46, 22) 179 19 179 19 true = true := by decide +kernel
private theorem box_9_81 : boxCertOK win9 (24, 13, 2) (24, 13, 2) (158, 46, 25) (158, 46, 25) 179 19 179 19 true = true := by decide +kernel
private theorem box_9_82 : boxCertOK win9 (24, 10, 5) (24, 10, 5) (158, 51, 22) (158, 51, 22) 179 19 179 19 true = true := by decide +kernel
private theorem box_9_83 : boxCertOK win9 (24, 10, 2) (24, 10, 2) (158, 51, 25) (158, 51, 25) 179 19 179 19 true = true := by decide +kernel
private theorem box_9_84 : boxCertOK win9 (20, 13, 6) (20, 13, 6) (162, 47, 20) (162, 47, 20) 179 19 179 19 true = true := by decide +kernel
private theorem box_9_85 : boxCertOK win9 (20, 9, 6) (20, 9, 6) (162, 51, 20) (162, 51, 20) 179 19 179 19 true = true := by decide +kernel
private theorem box_9_86 : boxCertOK win9 (20, 13, 4) (20, 13, 4) (162, 47, 25) (162, 47, 25) 179 19 179 19 true = true := by decide +kernel
private theorem box_9_87 : boxCertOK win9 (20, 9, 4) (20, 9, 4) (162, 51, 25) (162, 51, 25) 179 19 179 19 true = true := by decide +kernel
private theorem box_9_88 : boxCertOK win9 (16, 13, 7) (16, 13, 7) (167, 47, 20) (167, 47, 20) 179 19 179 19 true = true := by decide +kernel
private theorem box_9_89 : boxCertOK win9 (16, 9, 7) (16, 9, 7) (167, 51, 20) (167, 51, 20) 179 19 179 19 true = true := by decide +kernel
private theorem box_9_90 : boxCertOK win9 (16, 13, 4) (16, 13, 4) (167, 47, 25) (167, 47, 25) 179 19 179 19 true = true := by decide +kernel
private theorem box_9_91 : boxCertOK win9 (16, 9, 4) (16, 9, 4) (167, 51, 25) (167, 51, 25) 179 19 179 19 true = true := by decide +kernel
private theorem box_9_92 : boxCertOK win9 (44, 5, 5) (44, 5, 5) (144, 52, 21) (144, 52, 21) 179 19 179 19 true = true := by decide +kernel
private theorem box_9_93 : boxCertOK win9 (44, 5, 3) (44, 5, 3) (144, 52, 25) (144, 52, 25) 179 19 179 19 true = true := by decide +kernel
private theorem box_9_94 : boxCertOK win9 (34, 5, 5) (34, 5, 5) (155, 52, 25) (155, 52, 25) 179 19 179 19 true = true := by decide +kernel
private theorem box_9_95 : boxCertOK win9 (23, 5, 5) (23, 5, 5) (167, 52, 25) (167, 52, 25) 179 19 179 19 true = true := by decide +kernel
private theorem box_9_96 : boxCertOK win9 (48, 4, 4) (48, 4, 4) (136, 53, 25) (136, 53, 25) 179 19 179 19 true = true := by decide +kernel
private theorem box_9_97 : boxCertOK win9 (42, 4, 4) (42, 4, 4) (142, 53, 25) (142, 53, 25) 179 19 179 19 true = true := by decide +kernel
private theorem box_9_98 : boxCertOK win9 (36, 4, 4) (36, 4, 4) (154, 53, 25) (154, 53, 25) 179 19 179 19 true = true := by decide +kernel
private theorem box_9_99 : boxCertOK win9 (24, 4, 4) (24, 4, 4) (167, 53, 25) (167, 53, 25) 179 19 179 19 true = true := by decide +kernel
private theorem box_9_100 : boxCertOK win9 (11, 11, 9) (11, 11, 9) (170, 48, 19) (170, 48, 19) 179 19 179 19 true = true := by decide +kernel
private theorem box_9_101 : boxCertOK win9 (11, 8, 8) (11, 8, 8) (170, 53, 19) (170, 53, 19) 179 19 179 19 true = true := by decide +kernel
private theorem box_9_102 : boxCertOK win9 (11, 11, 5) (11, 11, 5) (170, 53, 25) (170, 53, 25) 179 19 179 19 true = true := by decide +kernel
private theorem box_9_103 : boxCertOK win9 (51, 3, 3) (51, 3, 3) (134, 54, 25) (134, 54, 25) 179 19 179 19 true = true := by decide +kernel
private theorem box_9_104 : boxCertOK win9 (44, 3, 3) (44, 3, 3) (141, 54, 25) (141, 54, 25) 179 19 179 19 true = true := by decide +kernel
private theorem box_9_105 : boxCertOK win9 (37, 3, 3) (37, 3, 3) (170, 54, 25) (170, 54, 25) 179 19 179 19 true = true := by decide +kernel
private theorem box_9_106 : boxCertOK win9 (8, 8, 8) (8, 8, 8) (171, 49, 25) (171, 49, 25) 179 19 179 19 true = true := by decide +kernel
private theorem box_9_107 : boxCertOK win9 (8, 7, 7) (8, 7, 7) (171, 54, 25) (171, 54, 25) 179 19 179 19 true = true := by decide +kernel
private theorem box_9_108 : boxCertOK win9 (56, 2, 2) (56, 2, 2) (130, 57, 25) (130, 57, 25) 179 19 179 19 true = true := by decide +kernel
private theorem box_9_109 : boxCertOK win9 (48, 2, 2) (48, 2, 2) (139, 57, 25) (139, 57, 25) 179 19 179 19 true = true := by decide +kernel
private theorem box_9_110 : boxCertOK win9 (39, 2, 2) (39, 2, 2) (155, 57, 25) (155, 57, 25) 179 19 179 19 true = true := by decide +kernel
private theorem box_9_111 : boxCertOK win9 (23, 2, 2) (23, 2, 2) (171, 57, 25) (171, 57, 25) 179 19 179 19 true = true := by decide +kernel
private theorem box_9_112 : boxCertOK win9 (7, 7, 7) (7, 7, 7) (179, 50, 25) (179, 50, 25) 179 19 179 19 true = true := by decide +kernel
private theorem box_9_113 : boxCertOK win9 (7, 6, 6) (7, 6, 6) (179, 57, 25) (179, 57, 25) 179 19 179 19 true = true := by decide +kernel

theorem cover_win9 (S H : Cap3) (hs : Chamber3 S) (hm : Chamber3 H)
    (hc : leCap3 (addCap3 S H) (179, 57, 25)) : CoverAt win9 S H := by
  obtain ⟨hsu, hst⟩ := hs
  obtain ⟨hmu, hmt⟩ := hm
  obtain ⟨hd, ht, hu⟩ : S.1 + H.1 ≤ 179 ∧ S.2.1 + H.2.1 ≤ 57 ∧ S.2.2 + H.2.2 ≤ 25 := hc
  by_cases hsplit0 : S.2.1 ≤ 43
  · by_cases hsplit0 : S.1 ≤ 136
    · by_cases hsplit0 : S.2.1 ≤ 31
      · by_cases hsplit0 : S.2.2 ≤ 12
        · exact ⟨(136, 31, 12), (179, 57, 25),
            ⟨by change S.1 ≤ 136; omega, by change S.2.1 ≤ 31; omega, by change S.2.2 ≤ 12; omega⟩,
            ⟨by change H.1 ≤ 179; omega, by change H.2.1 ≤ 57; omega, by change H.2.2 ≤ 25; omega⟩, Or.inl box_9_0⟩
        · exact ⟨(136, 31, 25), (166, 44, 12),
            ⟨by change S.1 ≤ 136; omega, by change S.2.1 ≤ 31; omega, by change S.2.2 ≤ 25; omega⟩,
            ⟨by change H.1 ≤ 166; omega, by change H.2.1 ≤ 44; omega, by change H.2.2 ≤ 12; omega⟩, Or.inl box_9_1⟩
      · by_cases hsplit2 : S.2.2 ≤ 17
        · exact ⟨(136, 43, 17), (147, 25, 25),
            ⟨by change S.1 ≤ 136; omega, by change S.2.1 ≤ 43; omega, by change S.2.2 ≤ 17; omega⟩,
            ⟨by change H.1 ≤ 147; omega, by change H.2.1 ≤ 25; omega, by change H.2.2 ≤ 25; omega⟩, Or.inl box_9_2⟩
        · by_cases hsplit3 : S.2.1 ≤ 37
          · exact ⟨(136, 37, 25), (147, 25, 7),
              ⟨by change S.1 ≤ 136; omega, by change S.2.1 ≤ 37; omega, by change S.2.2 ≤ 25; omega⟩,
              ⟨by change H.1 ≤ 147; omega, by change H.2.1 ≤ 25; omega, by change H.2.2 ≤ 7; omega⟩, Or.inl box_9_3⟩
          · exact ⟨(136, 43, 25), (141, 19, 7),
              ⟨by change S.1 ≤ 136; omega, by change S.2.1 ≤ 43; omega, by change S.2.2 ≤ 25; omega⟩,
              ⟨by change H.1 ≤ 141; omega, by change H.2.1 ≤ 19; omega, by change H.2.2 ≤ 7; omega⟩, Or.inl box_9_4⟩
    · by_cases hsplit5 : S.2.1 ≤ 37
      · by_cases hsplit5 : S.2.2 ≤ 17
        · by_cases hsplit5 : S.2.2 ≤ 8
          · exact ⟨(179, 37, 8), (42, 42, 25),
              ⟨by change S.1 ≤ 179; omega, by change S.2.1 ≤ 37; omega, by change S.2.2 ≤ 8; omega⟩,
              ⟨by change H.1 ≤ 42; omega, by change H.2.1 ≤ 42; omega, by change H.2.2 ≤ 25; omega⟩, Or.inl box_9_5⟩
          · exact ⟨(179, 37, 17), (42, 42, 16),
              ⟨by change S.1 ≤ 179; omega, by change S.2.1 ≤ 37; omega, by change S.2.2 ≤ 17; omega⟩,
              ⟨by change H.1 ≤ 42; omega, by change H.2.1 ≤ 42; omega, by change H.2.2 ≤ 16; omega⟩, Or.inl box_9_6⟩
        · by_cases hsplit7 : S.1 ≤ 157
          · exact ⟨(157, 37, 25), (42, 39, 7),
              ⟨by change S.1 ≤ 157; omega, by change S.2.1 ≤ 37; omega, by change S.2.2 ≤ 25; omega⟩,
              ⟨by change H.1 ≤ 42; omega, by change H.2.1 ≤ 39; omega, by change H.2.2 ≤ 7; omega⟩, Or.inl box_9_7⟩
          · exact ⟨(179, 37, 25), (21, 21, 7),
              ⟨by change S.1 ≤ 179; omega, by change S.2.1 ≤ 37; omega, by change S.2.2 ≤ 25; omega⟩,
              ⟨by change H.1 ≤ 21; omega, by change H.2.1 ≤ 21; omega, by change H.2.2 ≤ 7; omega⟩, Or.inl box_9_8⟩
      · by_cases hsplit9 : S.2.2 ≤ 16
        · exact ⟨(179, 43, 16), (42, 19, 19),
            ⟨by change S.1 ≤ 179; omega, by change S.2.1 ≤ 43; omega, by change S.2.2 ≤ 16; omega⟩,
            ⟨by change H.1 ≤ 42; omega, by change H.2.1 ≤ 19; omega, by change H.2.2 ≤ 19; omega⟩, Or.inl box_9_9⟩
        · by_cases hsplit10 : S.1 ≤ 166
          · by_cases hsplit10 : S.1 ≤ 165
            · by_cases hsplit10 : S.2.2 ≤ 22
              · exact ⟨(165, 43, 22), (42, 19, 8),
                  ⟨by change S.1 ≤ 165; omega, by change S.2.1 ≤ 43; omega, by change S.2.2 ≤ 22; omega⟩,
                  ⟨by change H.1 ≤ 42; omega, by change H.2.1 ≤ 19; omega, by change H.2.2 ≤ 8; omega⟩, Or.inl box_9_10⟩
              · by_cases hsplit11 : S.1 ≤ 160
                · by_cases hsplit11 : S.1 ≤ 155
                  · exact ⟨(155, 43, 25), (42, 19, 2),
                      ⟨by change S.1 ≤ 155; omega, by change S.2.1 ≤ 43; omega, by change S.2.2 ≤ 25; omega⟩,
                      ⟨by change H.1 ≤ 42; omega, by change H.2.1 ≤ 19; omega, by change H.2.2 ≤ 2; omega⟩, Or.inl box_9_11⟩
                  · by_cases hsplit12 : S.2.1 ≤ 40
                    · exact ⟨(160, 40, 25), (23, 19, 2),
                        ⟨by change S.1 ≤ 160; omega, by change S.2.1 ≤ 40; omega, by change S.2.2 ≤ 25; omega⟩,
                        ⟨by change H.1 ≤ 23; omega, by change H.2.1 ≤ 19; omega, by change H.2.2 ≤ 2; omega⟩, Or.inl box_9_12⟩
                    · exact ⟨(160, 43, 25), (23, 16, 2),
                        ⟨by change S.1 ≤ 160; omega, by change S.2.1 ≤ 43; omega, by change S.2.2 ≤ 25; omega⟩,
                        ⟨by change H.1 ≤ 23; omega, by change H.2.1 ≤ 16; omega, by change H.2.2 ≤ 2; omega⟩, Or.inr box_9_13⟩
                · exact ⟨(165, 43, 25), (18, 18, 2),
                    ⟨by change S.1 ≤ 165; omega, by change S.2.1 ≤ 43; omega, by change S.2.2 ≤ 25; omega⟩,
                    ⟨by change H.1 ≤ 18; omega, by change H.2.1 ≤ 18; omega, by change H.2.2 ≤ 2; omega⟩, Or.inr box_9_14⟩
            · by_cases hsplit15 : S.2.2 ≤ 20
              · exact ⟨(166, 43, 20), (13, 13, 8),
                  ⟨by change S.1 ≤ 166; omega, by change S.2.1 ≤ 43; omega, by change S.2.2 ≤ 20; omega⟩,
                  ⟨by change H.1 ≤ 13; omega, by change H.2.1 ≤ 13; omega, by change H.2.2 ≤ 8; omega⟩, Or.inr box_9_15⟩
              · exact ⟨(166, 43, 25), (13, 13, 4),
                  ⟨by change S.1 ≤ 166; omega, by change S.2.1 ≤ 43; omega, by change S.2.2 ≤ 25; omega⟩,
                  ⟨by change H.1 ≤ 13; omega, by change H.2.1 ≤ 13; omega, by change H.2.2 ≤ 4; omega⟩, Or.inr box_9_16⟩
          · by_cases hsplit17 : S.2.2 ≤ 20
            · exact ⟨(179, 43, 20), (12, 12, 8),
                ⟨by change S.1 ≤ 179; omega, by change S.2.1 ≤ 43; omega, by change S.2.2 ≤ 20; omega⟩,
                ⟨by change H.1 ≤ 12; omega, by change H.2.1 ≤ 12; omega, by change H.2.2 ≤ 8; omega⟩, Or.inr box_9_17⟩
            · exact ⟨(179, 43, 25), (12, 12, 4),
                ⟨by change S.1 ≤ 179; omega, by change S.2.1 ≤ 43; omega, by change S.2.2 ≤ 25; omega⟩,
                ⟨by change H.1 ≤ 12; omega, by change H.2.1 ≤ 12; omega, by change H.2.2 ≤ 4; omega⟩, Or.inr box_9_18⟩
  · by_cases hsplit19 : S.1 ≤ 108
    · exact ⟨(108, 57, 25), (135, 13, 13),
        ⟨by change S.1 ≤ 108; omega, by change S.2.1 ≤ 57; omega, by change S.2.2 ≤ 25; omega⟩,
        ⟨by change H.1 ≤ 135; omega, by change H.2.1 ≤ 13; omega, by change H.2.2 ≤ 13; omega⟩, Or.inl box_9_19⟩
    · by_cases hsplit20 : S.1 ≤ 171
      · by_cases hsplit20 : S.2.2 ≤ 14
        · by_cases hsplit20 : S.2.1 ≤ 50
          · exact ⟨(171, 50, 14), (70, 13, 13),
              ⟨by change S.1 ≤ 171; omega, by change S.2.1 ≤ 50; omega, by change S.2.2 ≤ 14; omega⟩,
              ⟨by change H.1 ≤ 70; omega, by change H.2.1 ≤ 13; omega, by change H.2.2 ≤ 13; omega⟩, Or.inl box_9_20⟩
          · exact ⟨(171, 57, 14), (70, 6, 6),
              ⟨by change S.1 ≤ 171; omega, by change S.2.1 ≤ 57; omega, by change S.2.2 ≤ 14; omega⟩,
              ⟨by change H.1 ≤ 70; omega, by change H.2.1 ≤ 6; omega, by change H.2.2 ≤ 6; omega⟩, Or.inl box_9_21⟩
        · by_cases hsplit22 : S.1 ≤ 122
          · exact ⟨(122, 57, 25), (70, 13, 10),
              ⟨by change S.1 ≤ 122; omega, by change S.2.1 ≤ 57; omega, by change S.2.2 ≤ 25; omega⟩,
              ⟨by change H.1 ≤ 70; omega, by change H.2.1 ≤ 13; omega, by change H.2.2 ≤ 10; omega⟩, Or.inl box_9_22⟩
          · by_cases hsplit23 : S.2.1 ≤ 54
            · by_cases hsplit23 : S.1 ≤ 170
              · by_cases hsplit23 : S.1 ≤ 127
                · exact ⟨(127, 54, 25), (56, 13, 10),
                    ⟨by change S.1 ≤ 127; omega, by change S.2.1 ≤ 54; omega, by change S.2.2 ≤ 25; omega⟩,
                    ⟨by change H.1 ≤ 56; omega, by change H.2.1 ≤ 13; omega, by change H.2.2 ≤ 10; omega⟩, Or.inl box_9_23⟩
                · by_cases hsplit24 : S.2.1 ≤ 53
                  · by_cases hsplit24 : S.2.2 ≤ 15
                    · exact ⟨(170, 53, 15), (51, 13, 10),
                        ⟨by change S.1 ≤ 170; omega, by change S.2.1 ≤ 53; omega, by change S.2.2 ≤ 15; omega⟩,
                        ⟨by change H.1 ≤ 51; omega, by change H.2.1 ≤ 13; omega, by change H.2.2 ≤ 10; omega⟩, Or.inl box_9_24⟩
                    · by_cases hsplit25 : S.1 ≤ 167
                      · by_cases hsplit25 : S.1 ≤ 129
                        · exact ⟨(129, 53, 25), (51, 13, 9),
                            ⟨by change S.1 ≤ 129; omega, by change S.2.1 ≤ 53; omega, by change S.2.2 ≤ 25; omega⟩,
                            ⟨by change H.1 ≤ 51; omega, by change H.2.1 ≤ 13; omega, by change H.2.2 ≤ 9; omega⟩, Or.inl box_9_25⟩
                        · by_cases hsplit26 : S.2.2 ≤ 16
                          · by_cases hsplit26 : S.2.1 ≤ 52
                            · exact ⟨(167, 52, 16), (49, 13, 9),
                                ⟨by change S.1 ≤ 167; omega, by change S.2.1 ≤ 52; omega, by change S.2.2 ≤ 16; omega⟩,
                                ⟨by change H.1 ≤ 49; omega, by change H.2.1 ≤ 13; omega, by change H.2.2 ≤ 9; omega⟩, Or.inl box_9_26⟩
                            · exact ⟨(167, 53, 16), (49, 4, 4),
                                ⟨by change S.1 ≤ 167; omega, by change S.2.1 ≤ 53; omega, by change S.2.2 ≤ 16; omega⟩,
                                ⟨by change H.1 ≤ 49; omega, by change H.2.1 ≤ 4; omega, by change H.2.2 ≤ 4; omega⟩, Or.inr box_9_27⟩
                          · by_cases hsplit28 : S.1 ≤ 130
                            · by_cases hsplit28 : S.2.1 ≤ 52
                              · exact ⟨(130, 52, 25), (49, 13, 8),
                                  ⟨by change S.1 ≤ 130; omega, by change S.2.1 ≤ 52; omega, by change S.2.2 ≤ 25; omega⟩,
                                  ⟨by change H.1 ≤ 49; omega, by change H.2.1 ≤ 13; omega, by change H.2.2 ≤ 8; omega⟩, Or.inl box_9_28⟩
                              · exact ⟨(130, 53, 25), (49, 4, 4),
                                  ⟨by change S.1 ≤ 130; omega, by change S.2.1 ≤ 53; omega, by change S.2.2 ≤ 25; omega⟩,
                                  ⟨by change H.1 ≤ 49; omega, by change H.2.1 ≤ 4; omega, by change H.2.2 ≤ 4; omega⟩, Or.inr box_9_29⟩
                            · by_cases hsplit30 : S.2.1 ≤ 52
                              · by_cases hsplit30 : S.1 ≤ 131
                                · exact ⟨(131, 52, 25), (48, 13, 8),
                                    ⟨by change S.1 ≤ 131; omega, by change S.2.1 ≤ 52; omega, by change S.2.2 ≤ 25; omega⟩,
                                    ⟨by change H.1 ≤ 48; omega, by change H.2.1 ≤ 13; omega, by change H.2.2 ≤ 8; omega⟩, Or.inl box_9_30⟩
                                · by_cases hsplit31 : S.1 ≤ 132
                                  · by_cases hsplit31 : S.2.1 ≤ 51
                                    · exact ⟨(132, 51, 25), (47, 13, 8),
                                        ⟨by change S.1 ≤ 132; omega, by change S.2.1 ≤ 51; omega, by change S.2.2 ≤ 25; omega⟩,
                                        ⟨by change H.1 ≤ 47; omega, by change H.2.1 ≤ 13; omega, by change H.2.2 ≤ 8; omega⟩, Or.inl box_9_31⟩
                                    · by_cases hsplit32 : S.2.2 ≤ 20
                                      · exact ⟨(132, 52, 20), (47, 5, 5),
                                          ⟨by change S.1 ≤ 132; omega, by change S.2.1 ≤ 52; omega, by change S.2.2 ≤ 20; omega⟩,
                                          ⟨by change H.1 ≤ 47; omega, by change H.2.1 ≤ 5; omega, by change H.2.2 ≤ 5; omega⟩, Or.inl box_9_32⟩
                                      · exact ⟨(132, 52, 25), (47, 5, 4),
                                          ⟨by change S.1 ≤ 132; omega, by change S.2.1 ≤ 52; omega, by change S.2.2 ≤ 25; omega⟩,
                                          ⟨by change H.1 ≤ 47; omega, by change H.2.1 ≤ 5; omega, by change H.2.2 ≤ 4; omega⟩, Or.inr box_9_33⟩
                                  · by_cases hsplit34 : S.1 ≤ 133
                                    · by_cases hsplit34 : S.2.1 ≤ 51
                                      · exact ⟨(133, 51, 25), (46, 13, 8),
                                          ⟨by change S.1 ≤ 133; omega, by change S.2.1 ≤ 51; omega, by change S.2.2 ≤ 25; omega⟩,
                                          ⟨by change H.1 ≤ 46; omega, by change H.2.1 ≤ 13; omega, by change H.2.2 ≤ 8; omega⟩, Or.inl box_9_34⟩
                                      · by_cases hsplit35 : S.2.2 ≤ 20
                                        · exact ⟨(133, 52, 20), (46, 5, 5),
                                            ⟨by change S.1 ≤ 133; omega, by change S.2.1 ≤ 52; omega, by change S.2.2 ≤ 20; omega⟩,
                                            ⟨by change H.1 ≤ 46; omega, by change H.2.1 ≤ 5; omega, by change H.2.2 ≤ 5; omega⟩, Or.inl box_9_35⟩
                                        · exact ⟨(133, 52, 25), (46, 5, 4),
                                            ⟨by change S.1 ≤ 133; omega, by change S.2.1 ≤ 52; omega, by change S.2.2 ≤ 25; omega⟩,
                                            ⟨by change H.1 ≤ 46; omega, by change H.2.1 ≤ 5; omega, by change H.2.2 ≤ 4; omega⟩, Or.inr box_9_36⟩
                                    · by_cases hsplit37 : S.1 ≤ 134
                                      · by_cases hsplit37 : S.2.1 ≤ 51
                                        · by_cases hsplit37 : S.2.2 ≤ 24
                                          · exact ⟨(134, 51, 24), (45, 13, 8),
                                              ⟨by change S.1 ≤ 134; omega, by change S.2.1 ≤ 51; omega, by change S.2.2 ≤ 24; omega⟩,
                                              ⟨by change H.1 ≤ 45; omega, by change H.2.1 ≤ 13; omega, by change H.2.2 ≤ 8; omega⟩, Or.inl box_9_37⟩
                                          · by_cases hsplit38 : S.2.1 ≤ 47
                                            · exact ⟨(134, 47, 25), (45, 13, 0),
                                                ⟨by change S.1 ≤ 134; omega, by change S.2.1 ≤ 47; omega, by change S.2.2 ≤ 25; omega⟩,
                                                ⟨by change H.1 ≤ 45; omega, by change H.2.1 ≤ 13; omega, by change H.2.2 ≤ 0; omega⟩, Or.inl box_9_38⟩
                                            · exact ⟨(134, 51, 25), (45, 9, 0),
                                                ⟨by change S.1 ≤ 134; omega, by change S.2.1 ≤ 51; omega, by change S.2.2 ≤ 25; omega⟩,
                                                ⟨by change H.1 ≤ 45; omega, by change H.2.1 ≤ 9; omega, by change H.2.2 ≤ 0; omega⟩, Or.inr box_9_39⟩
                                        · by_cases hsplit40 : S.2.2 ≤ 20
                                          · exact ⟨(134, 52, 20), (45, 5, 5),
                                              ⟨by change S.1 ≤ 134; omega, by change S.2.1 ≤ 52; omega, by change S.2.2 ≤ 20; omega⟩,
                                              ⟨by change H.1 ≤ 45; omega, by change H.2.1 ≤ 5; omega, by change H.2.2 ≤ 5; omega⟩, Or.inr box_9_40⟩
                                          · exact ⟨(134, 52, 25), (45, 5, 4),
                                              ⟨by change S.1 ≤ 134; omega, by change S.2.1 ≤ 52; omega, by change S.2.2 ≤ 25; omega⟩,
                                              ⟨by change H.1 ≤ 45; omega, by change H.2.1 ≤ 5; omega, by change H.2.2 ≤ 4; omega⟩, Or.inr box_9_41⟩
                                      · by_cases hsplit42 : S.2.1 ≤ 51
                                        · by_cases hsplit42 : S.2.2 ≤ 17
                                          · by_cases hsplit42 : S.1 ≤ 164
                                            · exact ⟨(164, 51, 17), (44, 13, 8),
                                                ⟨by change S.1 ≤ 164; omega, by change S.2.1 ≤ 51; omega, by change S.2.2 ≤ 17; omega⟩,
                                                ⟨by change H.1 ≤ 44; omega, by change H.2.1 ≤ 13; omega, by change H.2.2 ≤ 8; omega⟩, Or.inl box_9_42⟩
                                            · exact ⟨(167, 51, 17), (14, 13, 8),
                                                ⟨by change S.1 ≤ 167; omega, by change S.2.1 ≤ 51; omega, by change S.2.2 ≤ 17; omega⟩,
                                                ⟨by change H.1 ≤ 14; omega, by change H.2.1 ≤ 13; omega, by change H.2.2 ≤ 8; omega⟩, Or.inr box_9_43⟩
                                          · by_cases hsplit44 : S.1 ≤ 162
                                            · by_cases hsplit44 : S.2.2 ≤ 18
                                              · by_cases hsplit44 : S.1 ≤ 160
                                                · by_cases hsplit44 : S.1 ≤ 159
                                                  · exact ⟨(159, 51, 18), (44, 13, 7),
                                                      ⟨by change S.1 ≤ 159; omega, by change S.2.1 ≤ 51; omega, by change S.2.2 ≤ 18; omega⟩,
                                                      ⟨by change H.1 ≤ 44; omega, by change H.2.1 ≤ 13; omega, by change H.2.2 ≤ 7; omega⟩, Or.inl box_9_44⟩
                                                  · by_cases hsplit45 : S.2.1 ≤ 47
                                                    · exact ⟨(160, 47, 18), (19, 13, 7),
                                                        ⟨by change S.1 ≤ 160; omega, by change S.2.1 ≤ 47; omega, by change S.2.2 ≤ 18; omega⟩,
                                                        ⟨by change H.1 ≤ 19; omega, by change H.2.1 ≤ 13; omega, by change H.2.2 ≤ 7; omega⟩, Or.inl box_9_45⟩
                                                    · exact ⟨(160, 51, 18), (19, 9, 7),
                                                        ⟨by change S.1 ≤ 160; omega, by change S.2.1 ≤ 51; omega, by change S.2.2 ≤ 18; omega⟩,
                                                        ⟨by change H.1 ≤ 19; omega, by change H.2.1 ≤ 9; omega, by change H.2.2 ≤ 7; omega⟩, Or.inr box_9_46⟩
                                                · by_cases hsplit47 : S.1 ≤ 161
                                                  · exact ⟨(161, 51, 18), (18, 13, 7),
                                                      ⟨by change S.1 ≤ 161; omega, by change S.2.1 ≤ 51; omega, by change S.2.2 ≤ 18; omega⟩,
                                                      ⟨by change H.1 ≤ 18; omega, by change H.2.1 ≤ 13; omega, by change H.2.2 ≤ 7; omega⟩, Or.inr box_9_47⟩
                                                  · exact ⟨(162, 51, 18), (17, 13, 7),
                                                      ⟨by change S.1 ≤ 162; omega, by change S.2.1 ≤ 51; omega, by change S.2.2 ≤ 18; omega⟩,
                                                      ⟨by change H.1 ≤ 17; omega, by change H.2.1 ≤ 13; omega, by change H.2.2 ≤ 7; omega⟩, Or.inr box_9_48⟩
                                              · by_cases hsplit49 : S.1 ≤ 158
                                                · by_cases hsplit49 : S.1 ≤ 135
                                                  · by_cases hsplit49 : S.2.2 ≤ 24
                                                    · exact ⟨(135, 51, 24), (44, 13, 6),
                                                        ⟨by change S.1 ≤ 135; omega, by change S.2.1 ≤ 51; omega, by change S.2.2 ≤ 24; omega⟩,
                                                        ⟨by change H.1 ≤ 44; omega, by change H.2.1 ≤ 13; omega, by change H.2.2 ≤ 6; omega⟩, Or.inl box_9_49⟩
                                                    · by_cases hsplit50 : S.2.1 ≤ 47
                                                      · exact ⟨(135, 47, 25), (44, 13, 0),
                                                          ⟨by change S.1 ≤ 135; omega, by change S.2.1 ≤ 47; omega, by change S.2.2 ≤ 25; omega⟩,
                                                          ⟨by change H.1 ≤ 44; omega, by change H.2.1 ≤ 13; omega, by change H.2.2 ≤ 0; omega⟩, Or.inl box_9_50⟩
                                                      · exact ⟨(135, 51, 25), (44, 9, 0),
                                                          ⟨by change S.1 ≤ 135; omega, by change S.2.1 ≤ 51; omega, by change S.2.2 ≤ 25; omega⟩,
                                                          ⟨by change H.1 ≤ 44; omega, by change H.2.1 ≤ 9; omega, by change H.2.2 ≤ 0; omega⟩, Or.inr box_9_51⟩
                                                  · by_cases hsplit52 : S.2.2 ≤ 19
                                                    · by_cases hsplit52 : S.1 ≤ 156
                                                      · by_cases hsplit52 : S.1 ≤ 154
                                                        · exact ⟨(154, 51, 19), (43, 13, 6),
                                                            ⟨by change S.1 ≤ 154; omega, by change S.2.1 ≤ 51; omega, by change S.2.2 ≤ 19; omega⟩,
                                                            ⟨by change H.1 ≤ 43; omega, by change H.2.1 ≤ 13; omega, by change H.2.2 ≤ 6; omega⟩, Or.inl box_9_52⟩
                                                        · by_cases hsplit53 : S.2.1 ≤ 47
                                                          · exact ⟨(156, 47, 19), (24, 13, 6),
                                                              ⟨by change S.1 ≤ 156; omega, by change S.2.1 ≤ 47; omega, by change S.2.2 ≤ 19; omega⟩,
                                                              ⟨by change H.1 ≤ 24; omega, by change H.2.1 ≤ 13; omega, by change H.2.2 ≤ 6; omega⟩, Or.inl box_9_53⟩
                                                          · exact ⟨(156, 51, 19), (24, 9, 6),
                                                              ⟨by change S.1 ≤ 156; omega, by change S.2.1 ≤ 51; omega, by change S.2.2 ≤ 19; omega⟩,
                                                              ⟨by change H.1 ≤ 24; omega, by change H.2.1 ≤ 9; omega, by change H.2.2 ≤ 6; omega⟩, Or.inr box_9_54⟩
                                                      · by_cases hsplit55 : S.2.1 ≤ 47
                                                        · exact ⟨(158, 47, 19), (22, 13, 6),
                                                            ⟨by change S.1 ≤ 158; omega, by change S.2.1 ≤ 47; omega, by change S.2.2 ≤ 19; omega⟩,
                                                            ⟨by change H.1 ≤ 22; omega, by change H.2.1 ≤ 13; omega, by change H.2.2 ≤ 6; omega⟩, Or.inr box_9_55⟩
                                                        · exact ⟨(158, 51, 19), (22, 9, 6),
                                                            ⟨by change S.1 ≤ 158; omega, by change S.2.1 ≤ 51; omega, by change S.2.2 ≤ 19; omega⟩,
                                                            ⟨by change H.1 ≤ 22; omega, by change H.2.1 ≤ 9; omega, by change H.2.2 ≤ 6; omega⟩, Or.inr box_9_56⟩
                                                    · by_cases hsplit57 : S.1 ≤ 154
                                                      · by_cases hsplit57 : S.2.1 ≤ 44
                                                        · by_cases hsplit57 : S.1 ≤ 152
                                                          · exact ⟨(152, 44, 25), (43, 13, 5),
                                                              ⟨by change S.1 ≤ 152; omega, by change S.2.1 ≤ 44; omega, by change S.2.2 ≤ 25; omega⟩,
                                                              ⟨by change H.1 ≤ 43; omega, by change H.2.1 ≤ 13; omega, by change H.2.2 ≤ 5; omega⟩, Or.inl box_9_57⟩
                                                          · by_cases hsplit58 : S.1 ≤ 153
                                                            · exact ⟨(153, 44, 25), (26, 13, 5),
                                                                ⟨by change S.1 ≤ 153; omega, by change S.2.1 ≤ 44; omega, by change S.2.2 ≤ 25; omega⟩,
                                                                ⟨by change H.1 ≤ 26; omega, by change H.2.1 ≤ 13; omega, by change H.2.2 ≤ 5; omega⟩, Or.inr box_9_58⟩
                                                            · exact ⟨(154, 44, 25), (25, 13, 5),
                                                                ⟨by change S.1 ≤ 154; omega, by change S.2.1 ≤ 44; omega, by change S.2.2 ≤ 25; omega⟩,
                                                                ⟨by change H.1 ≤ 25; omega, by change H.2.1 ≤ 13; omega, by change H.2.2 ≤ 5; omega⟩, Or.inr box_9_59⟩
                                                        · by_cases hsplit60 : S.2.2 ≤ 24
                                                          · by_cases hsplit60 : S.1 ≤ 151
                                                            · by_cases hsplit60 : S.2.1 ≤ 45
                                                              · exact ⟨(151, 45, 24), (43, 12, 5),
                                                                  ⟨by change S.1 ≤ 151; omega, by change S.2.1 ≤ 45; omega, by change S.2.2 ≤ 24; omega⟩,
                                                                  ⟨by change H.1 ≤ 43; omega, by change H.2.1 ≤ 12; omega, by change H.2.2 ≤ 5; omega⟩, Or.inl box_9_60⟩
                                                              · by_cases hsplit61 : S.2.2 ≤ 23
                                                                · by_cases hsplit61 : S.1 ≤ 148
                                                                  · by_cases hsplit61 : S.1 ≤ 147
                                                                    · by_cases hsplit61 : S.2.1 ≤ 50
                                                                      · by_cases hsplit61 : S.2.2 ≤ 21
                                                                        · exact ⟨(147, 50, 21), (43, 11, 5),
                                                                            ⟨by change S.1 ≤ 147; omega, by change S.2.1 ≤ 50; omega, by change S.2.2 ≤ 21; omega⟩,
                                                                            ⟨by change H.1 ≤ 43; omega, by change H.2.1 ≤ 11; omega, by change H.2.2 ≤ 5; omega⟩, Or.inl box_9_61⟩
                                                                        · by_cases hsplit62 : S.2.1 ≤ 48
                                                                          · by_cases hsplit62 : S.1 ≤ 141
                                                                            · exact ⟨(141, 48, 23), (43, 11, 3),
                                                                                ⟨by change S.1 ≤ 141; omega, by change S.2.1 ≤ 48; omega, by change S.2.2 ≤ 23; omega⟩,
                                                                                ⟨by change H.1 ≤ 43; omega, by change H.2.1 ≤ 11; omega, by change H.2.2 ≤ 3; omega⟩, Or.inl box_9_62⟩
                                                                            · exact ⟨(147, 48, 23), (37, 11, 3),
                                                                                ⟨by change S.1 ≤ 147; omega, by change S.2.1 ≤ 48; omega, by change S.2.2 ≤ 23; omega⟩,
                                                                                ⟨by change H.1 ≤ 37; omega, by change H.2.1 ≤ 11; omega, by change H.2.2 ≤ 3; omega⟩, Or.inr box_9_63⟩
                                                                          · exact ⟨(147, 50, 23), (43, 8, 3),
                                                                              ⟨by change S.1 ≤ 147; omega, by change S.2.1 ≤ 50; omega, by change S.2.2 ≤ 23; omega⟩,
                                                                              ⟨by change H.1 ≤ 43; omega, by change H.2.1 ≤ 8; omega, by change H.2.2 ≤ 3; omega⟩, Or.inr box_9_64⟩
                                                                      · by_cases hsplit65 : S.1 ≤ 139
                                                                        · exact ⟨(139, 51, 23), (43, 6, 5),
                                                                            ⟨by change S.1 ≤ 139; omega, by change S.2.1 ≤ 51; omega, by change S.2.2 ≤ 23; omega⟩,
                                                                            ⟨by change H.1 ≤ 43; omega, by change H.2.1 ≤ 6; omega, by change H.2.2 ≤ 5; omega⟩, Or.inr box_9_65⟩
                                                                        · exact ⟨(147, 51, 23), (39, 6, 5),
                                                                            ⟨by change S.1 ≤ 147; omega, by change S.2.1 ≤ 51; omega, by change S.2.2 ≤ 23; omega⟩,
                                                                            ⟨by change H.1 ≤ 39; omega, by change H.2.1 ≤ 6; omega, by change H.2.2 ≤ 5; omega⟩, Or.inr box_9_66⟩
                                                                    · by_cases hsplit67 : S.2.1 ≤ 47
                                                                      · exact ⟨(148, 47, 23), (31, 11, 5),
                                                                          ⟨by change S.1 ≤ 148; omega, by change S.2.1 ≤ 47; omega, by change S.2.2 ≤ 23; omega⟩,
                                                                          ⟨by change H.1 ≤ 31; omega, by change H.2.1 ≤ 11; omega, by change H.2.2 ≤ 5; omega⟩, Or.inr box_9_67⟩
                                                                      · exact ⟨(148, 51, 23), (31, 9, 5),
                                                                          ⟨by change S.1 ≤ 148; omega, by change S.2.1 ≤ 51; omega, by change S.2.2 ≤ 23; omega⟩,
                                                                          ⟨by change H.1 ≤ 31; omega, by change H.2.1 ≤ 9; omega, by change H.2.2 ≤ 5; omega⟩, Or.inr box_9_68⟩
                                                                  · by_cases hsplit69 : S.2.1 ≤ 47
                                                                    · exact ⟨(151, 47, 23), (30, 11, 5),
                                                                        ⟨by change S.1 ≤ 151; omega, by change S.2.1 ≤ 47; omega, by change S.2.2 ≤ 23; omega⟩,
                                                                        ⟨by change H.1 ≤ 30; omega, by change H.2.1 ≤ 11; omega, by change H.2.2 ≤ 5; omega⟩, Or.inr box_9_69⟩
                                                                    · exact ⟨(151, 51, 23), (30, 9, 5),
                                                                        ⟨by change S.1 ≤ 151; omega, by change S.2.1 ≤ 51; omega, by change S.2.2 ≤ 23; omega⟩,
                                                                        ⟨by change H.1 ≤ 30; omega, by change H.2.1 ≤ 9; omega, by change H.2.2 ≤ 5; omega⟩, Or.inr box_9_70⟩
                                                                · by_cases hsplit71 : S.1 ≤ 140
                                                                  · exact ⟨(140, 51, 24), (43, 11, 1),
                                                                      ⟨by change S.1 ≤ 140; omega, by change S.2.1 ≤ 51; omega, by change S.2.2 ≤ 24; omega⟩,
                                                                      ⟨by change H.1 ≤ 43; omega, by change H.2.1 ≤ 11; omega, by change H.2.2 ≤ 1; omega⟩, Or.inr box_9_71⟩
                                                                  · exact ⟨(151, 51, 24), (38, 11, 1),
                                                                      ⟨by change S.1 ≤ 151; omega, by change S.2.1 ≤ 51; omega, by change S.2.2 ≤ 24; omega⟩,
                                                                      ⟨by change H.1 ≤ 38; omega, by change H.2.1 ≤ 11; omega, by change H.2.2 ≤ 1; omega⟩, Or.inr box_9_72⟩
                                                            · by_cases hsplit73 : S.2.1 ≤ 46
                                                              · exact ⟨(154, 46, 24), (27, 12, 5),
                                                                  ⟨by change S.1 ≤ 154; omega, by change S.2.1 ≤ 46; omega, by change S.2.2 ≤ 24; omega⟩,
                                                                  ⟨by change H.1 ≤ 27; omega, by change H.2.1 ≤ 12; omega, by change H.2.2 ≤ 5; omega⟩, Or.inr box_9_73⟩
                                                              · by_cases hsplit74 : S.2.1 ≤ 48
                                                                · exact ⟨(154, 48, 24), (27, 10, 5),
                                                                    ⟨by change S.1 ≤ 154; omega, by change S.2.1 ≤ 48; omega, by change S.2.2 ≤ 24; omega⟩,
                                                                    ⟨by change H.1 ≤ 27; omega, by change H.2.1 ≤ 10; omega, by change H.2.2 ≤ 5; omega⟩, Or.inr box_9_74⟩
                                                                · exact ⟨(154, 51, 24), (27, 8, 5),
                                                                    ⟨by change S.1 ≤ 154; omega, by change S.2.1 ≤ 51; omega, by change S.2.2 ≤ 24; omega⟩,
                                                                    ⟨by change H.1 ≤ 27; omega, by change H.2.1 ≤ 8; omega, by change H.2.2 ≤ 5; omega⟩, Or.inr box_9_75⟩
                                                          · by_cases hsplit76 : S.1 ≤ 141
                                                            · by_cases hsplit76 : S.1 ≤ 138
                                                              · exact ⟨(138, 51, 25), (43, 12, 0),
                                                                  ⟨by change S.1 ≤ 138; omega, by change S.2.1 ≤ 51; omega, by change S.2.2 ≤ 25; omega⟩,
                                                                  ⟨by change H.1 ≤ 43; omega, by change H.2.1 ≤ 12; omega, by change H.2.2 ≤ 0; omega⟩, Or.inr box_9_76⟩
                                                              · exact ⟨(141, 51, 25), (40, 12, 0),
                                                                  ⟨by change S.1 ≤ 141; omega, by change S.2.1 ≤ 51; omega, by change S.2.2 ≤ 25; omega⟩,
                                                                  ⟨by change H.1 ≤ 40; omega, by change H.2.1 ≤ 12; omega, by change H.2.2 ≤ 0; omega⟩, Or.inr box_9_77⟩
                                                            · by_cases hsplit78 : S.1 ≤ 147
                                                              · exact ⟨(147, 51, 25), (37, 12, 0),
                                                                  ⟨by change S.1 ≤ 147; omega, by change S.2.1 ≤ 51; omega, by change S.2.2 ≤ 25; omega⟩,
                                                                  ⟨by change H.1 ≤ 37; omega, by change H.2.1 ≤ 12; omega, by change H.2.2 ≤ 0; omega⟩, Or.inr box_9_78⟩
                                                              · exact ⟨(154, 51, 25), (31, 12, 0),
                                                                  ⟨by change S.1 ≤ 154; omega, by change S.2.1 ≤ 51; omega, by change S.2.2 ≤ 25; omega⟩,
                                                                  ⟨by change H.1 ≤ 31; omega, by change H.2.1 ≤ 12; omega, by change H.2.2 ≤ 0; omega⟩, Or.inr box_9_79⟩
                                                      · by_cases hsplit80 : S.2.1 ≤ 46
                                                        · by_cases hsplit80 : S.2.2 ≤ 22
                                                          · exact ⟨(158, 46, 22), (24, 13, 5),
                                                              ⟨by change S.1 ≤ 158; omega, by change S.2.1 ≤ 46; omega, by change S.2.2 ≤ 22; omega⟩,
                                                              ⟨by change H.1 ≤ 24; omega, by change H.2.1 ≤ 13; omega, by change H.2.2 ≤ 5; omega⟩, Or.inr box_9_80⟩
                                                          · exact ⟨(158, 46, 25), (24, 13, 2),
                                                              ⟨by change S.1 ≤ 158; omega, by change S.2.1 ≤ 46; omega, by change S.2.2 ≤ 25; omega⟩,
                                                              ⟨by change H.1 ≤ 24; omega, by change H.2.1 ≤ 13; omega, by change H.2.2 ≤ 2; omega⟩, Or.inr box_9_81⟩
                                                        · by_cases hsplit82 : S.2.2 ≤ 22
                                                          · exact ⟨(158, 51, 22), (24, 10, 5),
                                                              ⟨by change S.1 ≤ 158; omega, by change S.2.1 ≤ 51; omega, by change S.2.2 ≤ 22; omega⟩,
                                                              ⟨by change H.1 ≤ 24; omega, by change H.2.1 ≤ 10; omega, by change H.2.2 ≤ 5; omega⟩, Or.inr box_9_82⟩
                                                          · exact ⟨(158, 51, 25), (24, 10, 2),
                                                              ⟨by change S.1 ≤ 158; omega, by change S.2.1 ≤ 51; omega, by change S.2.2 ≤ 25; omega⟩,
                                                              ⟨by change H.1 ≤ 24; omega, by change H.2.1 ≤ 10; omega, by change H.2.2 ≤ 2; omega⟩, Or.inr box_9_83⟩
                                                · by_cases hsplit84 : S.2.2 ≤ 20
                                                  · by_cases hsplit84 : S.2.1 ≤ 47
                                                    · exact ⟨(162, 47, 20), (20, 13, 6),
                                                        ⟨by change S.1 ≤ 162; omega, by change S.2.1 ≤ 47; omega, by change S.2.2 ≤ 20; omega⟩,
                                                        ⟨by change H.1 ≤ 20; omega, by change H.2.1 ≤ 13; omega, by change H.2.2 ≤ 6; omega⟩, Or.inr box_9_84⟩
                                                    · exact ⟨(162, 51, 20), (20, 9, 6),
                                                        ⟨by change S.1 ≤ 162; omega, by change S.2.1 ≤ 51; omega, by change S.2.2 ≤ 20; omega⟩,
                                                        ⟨by change H.1 ≤ 20; omega, by change H.2.1 ≤ 9; omega, by change H.2.2 ≤ 6; omega⟩, Or.inr box_9_85⟩
                                                  · by_cases hsplit86 : S.2.1 ≤ 47
                                                    · exact ⟨(162, 47, 25), (20, 13, 4),
                                                        ⟨by change S.1 ≤ 162; omega, by change S.2.1 ≤ 47; omega, by change S.2.2 ≤ 25; omega⟩,
                                                        ⟨by change H.1 ≤ 20; omega, by change H.2.1 ≤ 13; omega, by change H.2.2 ≤ 4; omega⟩, Or.inr box_9_86⟩
                                                    · exact ⟨(162, 51, 25), (20, 9, 4),
                                                        ⟨by change S.1 ≤ 162; omega, by change S.2.1 ≤ 51; omega, by change S.2.2 ≤ 25; omega⟩,
                                                        ⟨by change H.1 ≤ 20; omega, by change H.2.1 ≤ 9; omega, by change H.2.2 ≤ 4; omega⟩, Or.inr box_9_87⟩
                                            · by_cases hsplit88 : S.2.2 ≤ 20
                                              · by_cases hsplit88 : S.2.1 ≤ 47
                                                · exact ⟨(167, 47, 20), (16, 13, 7),
                                                    ⟨by change S.1 ≤ 167; omega, by change S.2.1 ≤ 47; omega, by change S.2.2 ≤ 20; omega⟩,
                                                    ⟨by change H.1 ≤ 16; omega, by change H.2.1 ≤ 13; omega, by change H.2.2 ≤ 7; omega⟩, Or.inr box_9_88⟩
                                                · exact ⟨(167, 51, 20), (16, 9, 7),
                                                    ⟨by change S.1 ≤ 167; omega, by change S.2.1 ≤ 51; omega, by change S.2.2 ≤ 20; omega⟩,
                                                    ⟨by change H.1 ≤ 16; omega, by change H.2.1 ≤ 9; omega, by change H.2.2 ≤ 7; omega⟩, Or.inr box_9_89⟩
                                              · by_cases hsplit90 : S.2.1 ≤ 47
                                                · exact ⟨(167, 47, 25), (16, 13, 4),
                                                    ⟨by change S.1 ≤ 167; omega, by change S.2.1 ≤ 47; omega, by change S.2.2 ≤ 25; omega⟩,
                                                    ⟨by change H.1 ≤ 16; omega, by change H.2.1 ≤ 13; omega, by change H.2.2 ≤ 4; omega⟩, Or.inr box_9_90⟩
                                                · exact ⟨(167, 51, 25), (16, 9, 4),
                                                    ⟨by change S.1 ≤ 167; omega, by change S.2.1 ≤ 51; omega, by change S.2.2 ≤ 25; omega⟩,
                                                    ⟨by change H.1 ≤ 16; omega, by change H.2.1 ≤ 9; omega, by change H.2.2 ≤ 4; omega⟩, Or.inr box_9_91⟩
                                        · by_cases hsplit92 : S.1 ≤ 144
                                          · by_cases hsplit92 : S.2.2 ≤ 21
                                            · exact ⟨(144, 52, 21), (44, 5, 5),
                                                ⟨by change S.1 ≤ 144; omega, by change S.2.1 ≤ 52; omega, by change S.2.2 ≤ 21; omega⟩,
                                                ⟨by change H.1 ≤ 44; omega, by change H.2.1 ≤ 5; omega, by change H.2.2 ≤ 5; omega⟩, Or.inr box_9_92⟩
                                            · exact ⟨(144, 52, 25), (44, 5, 3),
                                                ⟨by change S.1 ≤ 144; omega, by change S.2.1 ≤ 52; omega, by change S.2.2 ≤ 25; omega⟩,
                                                ⟨by change H.1 ≤ 44; omega, by change H.2.1 ≤ 5; omega, by change H.2.2 ≤ 3; omega⟩, Or.inr box_9_93⟩
                                          · by_cases hsplit94 : S.1 ≤ 155
                                            · exact ⟨(155, 52, 25), (34, 5, 5),
                                                ⟨by change S.1 ≤ 155; omega, by change S.2.1 ≤ 52; omega, by change S.2.2 ≤ 25; omega⟩,
                                                ⟨by change H.1 ≤ 34; omega, by change H.2.1 ≤ 5; omega, by change H.2.2 ≤ 5; omega⟩, Or.inr box_9_94⟩
                                            · exact ⟨(167, 52, 25), (23, 5, 5),
                                                ⟨by change S.1 ≤ 167; omega, by change S.2.1 ≤ 52; omega, by change S.2.2 ≤ 25; omega⟩,
                                                ⟨by change H.1 ≤ 23; omega, by change H.2.1 ≤ 5; omega, by change H.2.2 ≤ 5; omega⟩, Or.inr box_9_95⟩
                              · by_cases hsplit96 : S.1 ≤ 142
                                · by_cases hsplit96 : S.1 ≤ 136
                                  · exact ⟨(136, 53, 25), (48, 4, 4),
                                      ⟨by change S.1 ≤ 136; omega, by change S.2.1 ≤ 53; omega, by change S.2.2 ≤ 25; omega⟩,
                                      ⟨by change H.1 ≤ 48; omega, by change H.2.1 ≤ 4; omega, by change H.2.2 ≤ 4; omega⟩, Or.inr box_9_96⟩
                                  · exact ⟨(142, 53, 25), (42, 4, 4),
                                      ⟨by change S.1 ≤ 142; omega, by change S.2.1 ≤ 53; omega, by change S.2.2 ≤ 25; omega⟩,
                                      ⟨by change H.1 ≤ 42; omega, by change H.2.1 ≤ 4; omega, by change H.2.2 ≤ 4; omega⟩, Or.inr box_9_97⟩
                                · by_cases hsplit98 : S.1 ≤ 154
                                  · exact ⟨(154, 53, 25), (36, 4, 4),
                                      ⟨by change S.1 ≤ 154; omega, by change S.2.1 ≤ 53; omega, by change S.2.2 ≤ 25; omega⟩,
                                      ⟨by change H.1 ≤ 36; omega, by change H.2.1 ≤ 4; omega, by change H.2.2 ≤ 4; omega⟩, Or.inr box_9_98⟩
                                  · exact ⟨(167, 53, 25), (24, 4, 4),
                                      ⟨by change S.1 ≤ 167; omega, by change S.2.1 ≤ 53; omega, by change S.2.2 ≤ 25; omega⟩,
                                      ⟨by change H.1 ≤ 24; omega, by change H.2.1 ≤ 4; omega, by change H.2.2 ≤ 4; omega⟩, Or.inr box_9_99⟩
                      · by_cases hsplit100 : S.2.2 ≤ 19
                        · by_cases hsplit100 : S.2.1 ≤ 48
                          · exact ⟨(170, 48, 19), (11, 11, 9),
                              ⟨by change S.1 ≤ 170; omega, by change S.2.1 ≤ 48; omega, by change S.2.2 ≤ 19; omega⟩,
                              ⟨by change H.1 ≤ 11; omega, by change H.2.1 ≤ 11; omega, by change H.2.2 ≤ 9; omega⟩, Or.inr box_9_100⟩
                          · exact ⟨(170, 53, 19), (11, 8, 8),
                              ⟨by change S.1 ≤ 170; omega, by change S.2.1 ≤ 53; omega, by change S.2.2 ≤ 19; omega⟩,
                              ⟨by change H.1 ≤ 11; omega, by change H.2.1 ≤ 8; omega, by change H.2.2 ≤ 8; omega⟩, Or.inr box_9_101⟩
                        · exact ⟨(170, 53, 25), (11, 11, 5),
                            ⟨by change S.1 ≤ 170; omega, by change S.2.1 ≤ 53; omega, by change S.2.2 ≤ 25; omega⟩,
                            ⟨by change H.1 ≤ 11; omega, by change H.2.1 ≤ 11; omega, by change H.2.2 ≤ 5; omega⟩, Or.inr box_9_102⟩
                  · by_cases hsplit103 : S.1 ≤ 141
                    · by_cases hsplit103 : S.1 ≤ 134
                      · exact ⟨(134, 54, 25), (51, 3, 3),
                          ⟨by change S.1 ≤ 134; omega, by change S.2.1 ≤ 54; omega, by change S.2.2 ≤ 25; omega⟩,
                          ⟨by change H.1 ≤ 51; omega, by change H.2.1 ≤ 3; omega, by change H.2.2 ≤ 3; omega⟩, Or.inr box_9_103⟩
                      · exact ⟨(141, 54, 25), (44, 3, 3),
                          ⟨by change S.1 ≤ 141; omega, by change S.2.1 ≤ 54; omega, by change S.2.2 ≤ 25; omega⟩,
                          ⟨by change H.1 ≤ 44; omega, by change H.2.1 ≤ 3; omega, by change H.2.2 ≤ 3; omega⟩, Or.inr box_9_104⟩
                    · exact ⟨(170, 54, 25), (37, 3, 3),
                        ⟨by change S.1 ≤ 170; omega, by change S.2.1 ≤ 54; omega, by change S.2.2 ≤ 25; omega⟩,
                        ⟨by change H.1 ≤ 37; omega, by change H.2.1 ≤ 3; omega, by change H.2.2 ≤ 3; omega⟩, Or.inr box_9_105⟩
              · by_cases hsplit106 : S.2.1 ≤ 49
                · exact ⟨(171, 49, 25), (8, 8, 8),
                    ⟨by change S.1 ≤ 171; omega, by change S.2.1 ≤ 49; omega, by change S.2.2 ≤ 25; omega⟩,
                    ⟨by change H.1 ≤ 8; omega, by change H.2.1 ≤ 8; omega, by change H.2.2 ≤ 8; omega⟩, Or.inr box_9_106⟩
                · exact ⟨(171, 54, 25), (8, 7, 7),
                    ⟨by change S.1 ≤ 171; omega, by change S.2.1 ≤ 54; omega, by change S.2.2 ≤ 25; omega⟩,
                    ⟨by change H.1 ≤ 8; omega, by change H.2.1 ≤ 7; omega, by change H.2.2 ≤ 7; omega⟩, Or.inr box_9_107⟩
            · by_cases hsplit108 : S.1 ≤ 139
              · by_cases hsplit108 : S.1 ≤ 130
                · exact ⟨(130, 57, 25), (56, 2, 2),
                    ⟨by change S.1 ≤ 130; omega, by change S.2.1 ≤ 57; omega, by change S.2.2 ≤ 25; omega⟩,
                    ⟨by change H.1 ≤ 56; omega, by change H.2.1 ≤ 2; omega, by change H.2.2 ≤ 2; omega⟩, Or.inr box_9_108⟩
                · exact ⟨(139, 57, 25), (48, 2, 2),
                    ⟨by change S.1 ≤ 139; omega, by change S.2.1 ≤ 57; omega, by change S.2.2 ≤ 25; omega⟩,
                    ⟨by change H.1 ≤ 48; omega, by change H.2.1 ≤ 2; omega, by change H.2.2 ≤ 2; omega⟩, Or.inr box_9_109⟩
              · by_cases hsplit110 : S.1 ≤ 155
                · exact ⟨(155, 57, 25), (39, 2, 2),
                    ⟨by change S.1 ≤ 155; omega, by change S.2.1 ≤ 57; omega, by change S.2.2 ≤ 25; omega⟩,
                    ⟨by change H.1 ≤ 39; omega, by change H.2.1 ≤ 2; omega, by change H.2.2 ≤ 2; omega⟩, Or.inr box_9_110⟩
                · exact ⟨(171, 57, 25), (23, 2, 2),
                    ⟨by change S.1 ≤ 171; omega, by change S.2.1 ≤ 57; omega, by change S.2.2 ≤ 25; omega⟩,
                    ⟨by change H.1 ≤ 23; omega, by change H.2.1 ≤ 2; omega, by change H.2.2 ≤ 2; omega⟩, Or.inr box_9_111⟩
      · by_cases hsplit112 : S.2.1 ≤ 50
        · exact ⟨(179, 50, 25), (7, 7, 7),
            ⟨by change S.1 ≤ 179; omega, by change S.2.1 ≤ 50; omega, by change S.2.2 ≤ 25; omega⟩,
            ⟨by change H.1 ≤ 7; omega, by change H.2.1 ≤ 7; omega, by change H.2.2 ≤ 7; omega⟩, Or.inr box_9_112⟩
        · exact ⟨(179, 57, 25), (7, 6, 6),
            ⟨by change S.1 ≤ 179; omega, by change S.2.1 ≤ 57; omega, by change S.2.2 ≤ 25; omega⟩,
            ⟨by change H.1 ≤ 7; omega, by change H.2.1 ≤ 6; omega, by change H.2.2 ≤ 6; omega⟩, Or.inr box_9_113⟩

end

end Koala7000.MiddleWindow7000
