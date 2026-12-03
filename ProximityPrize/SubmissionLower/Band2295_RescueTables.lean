import ProximityPrize.SubmissionLower.Band2295_RescuePlansA

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

/-!
# Profile Parameters, O(1) Light/Heavy/Solo Lookup Tables & Bounding-Box Engine (`Band2295_RescueTables`)

Zero `WideProfiles` and zero `RescuePlansB/C` import — ultra-low RSS (< 2 GB), pure computable tables!
1. `ProfId` (29 profiles), `profParams`, `profKilledSlot`, `profReq*`.
2. `fastFitsAnyBook`, `fitsAnyBook_of_fast`, `fitsAnyBook_mono`.
3. O(1) nested lookup tables `lightLookup`, `heavyLookup`, `soloHeavyIvls`, `soloLightIvls`,
   plus the 4 inline `extraEntry_*` specs.
4. Generic bounding-box recursion `checkBBox` + soundness `exists_prof_of_checkBBox`.
5. Canonical RGS partition enumeration `allPartitions` + `rgs_mem_allPartitions`.
6. Complete `decide +kernel` proofs for Branch 1, Case II arithmetic fits, Case I-1 (all 30 subsets),
   Case I-2 Solo (all 6 solo partitions), and the 2-interval special split.
-/

namespace Koala6971.Band2295.RescueTables

open Koala6971.Band2295.RescueSpecs (BookId allBooks bookParams checkBook fitsAnyBook)
open Koala6971.Band2295.RescuePlansA (StageId NormalEntry EarlyEntry stageAllowed forbidCutoff)
open Koala6971.Band2295.Order2Tail (seedCap28)

/-! ### 1. Profile Catalogue (`ProfId`) -/

inductive ProfId where
  | p0_raw
  | p1_killH0
  | p2_killH1
  | p4_killH3
  | p8_all5_mid
  | p9_all5_a3s1
  | p10_all5_a2s1
  | p10b_all5_a2s25
  | p9b_all5_a3s9
  | p9b2_all5_a3s12
  | p9c_all5_a3s15
  | pC_h0H
  | pC_h1H
  | pC_h4H
  | pC_h01H
  | pC_h04H
  | pC_h14H
  | pC_h0234H
  | pC_h234D
  | pC_h234_24
  | pC_t0_234_24
  | pC_h0H_234_24
  | pC_h0H_234_26
  | pC_h0_3700_234_26
  | pC_kH0_h14H
  | pC_kH1_h24H
  | pC_kH1_h0234H
  | pC_kH1_h234D
  | pC_kH1_h0H_234_24
  deriving DecidableEq

def profParams : ProfId → ℕ × ℕ × ℕ × ℕ × ℕ
  | .p0_raw => (166608631838420180, 292, 4681, 110267048035620, 1635117513244)
  | .p1_killH0 => (180557796242266173, 292, 4681, 110267048035620, 1635117513244)
  | .p2_killH1 => (182889181662384904, 292, 4681, 110267048035620, 1635117513244)
  | .p4_killH3 => (181295066815778344, 292, 4681, 110267048035620, 2202946865568)
  | .p8_all5_mid => (141276245746761598, 292, 3601, 105335351760960, 1654274577512)
  | .p9_all5_a3s1 => (155128577769975127, 292, 4275, 108377675991900, 1638957760080)
  | .p10_all5_a2s1 => (161613817022914789, 292, 4511, 109505251798200, 1636665564940)
  | .p10b_all5_a2s25 => (142429724132961262, 292, 3712, 105758597372220, 1651790810084)
  | .p9b_all5_a3s9 => (147469063225392445, 292, 3954, 106995268897380, 1644533589976)
  | .p9b2_all5_a3s12 => (145334776554428508, 292, 3870, 106488591121800, 1647507095320)
  | .p9c_all5_a3s15 => (143548127720893158, 292, 3789, 106248404626560, 1648916767532)
  | .pC_h0H => (159345089934019827, 292, 4681, 110267048035620, 1635117513244)
  | .pC_h1H => (159025845286674611, 292, 4681, 110267048035620, 1635117513244)
  | .pC_h4H => (162029941970665497, 292, 3885, 106562590614720, 1647072596204)
  | .pC_h01H => (152024332731427722, 292, 4681, 110267048035620, 1635117513244)
  | .pC_h04H => (154742840857440437, 292, 3885, 106562590614720, 1647072596204)
  | .pC_h14H => (154447155418919928, 292, 3885, 106562590614720, 1647072596204)
  | .pC_h0234H => (154080468756910929, 292, 3885, 106562590614720, 1647072596204)
  | .pC_h234D => (160148609251847713, 292, 3657, 105590492517240, 1652777474168)
  | .pC_h234_24 => (159967176900633546, 292, 3629, 105516550352880, 1653211266316)
  | .pC_t0_234_24 => (158143614292022148, 292, 3629, 105516550352880, 1653211266316)
  | .pC_h0H_234_24 => (152620793755648373, 292, 3629, 105516550352880, 1653211266316)
  | .pC_h0H_234_26 => (152412995136990137, 292, 3602, 105340120117020, 1654246749124)
  | .pC_h0_3700_234_26 => (151517213535360847, 292, 3602, 105340120117020, 1654246749124)
  | .pC_kH0_h14H => (159255255282109642, 292, 3885, 106562590614720, 1647072596204)
  | .pC_kH1_h24H => (163898637994502333, 292, 3885, 106562590614720, 1647072596204)
  | .pC_kH1_h0234H => (155962480954591618, 292, 3885, 106562590614720, 1647072596204)
  | .pC_kH1_h234D => (162014890625106019, 292, 3657, 105590492517240, 1652777474168)
  | .pC_kH1_h0H_234_24 => (154353380325977405, 292, 3629, 105516550352880, 1653211266316)

def profKilledSlot : ProfId → Option ℕ
  | .p1_killH0 | .pC_kH0_h14H => some 0
  | .p2_killH1 | .pC_kH1_h24H | .pC_kH1_h0234H | .pC_kH1_h234D | .pC_kH1_h0H_234_24 => some 1
  | .p4_killH3 => some 3
  | _ => none

def profReqT1 : ProfId → ℕ
  | .pC_t0_234_24 | .pC_kH0_h14H => 1
  | .pC_kH1_h24H | .pC_kH1_h0234H | .pC_kH1_h234D | .pC_kH1_h0H_234_24 => 2
  | _ => 0

def profReqHvy : ProfId → ℕ
  | .pC_h0H | .pC_h0H_234_24 | .pC_h0H_234_26 | .pC_kH1_h0H_234_24 => 1
  | .pC_h1H => 2
  | .pC_h4H => 16
  | .pC_h01H => 3
  | .pC_h04H => 17
  | .pC_h14H | .pC_kH0_h14H => 18
  | .pC_kH1_h24H => 20
  | .pC_h0234H | .pC_kH1_h0234H => 29
  | _ => 0

def profReqD : ProfId → ℕ
  | .pC_h234D | .pC_kH1_h234D => 28
  | _ => 0

def profReq24 : ProfId → ℕ
  | .pC_h234_24 | .pC_t0_234_24 | .pC_h0H_234_24 | .pC_kH1_h0H_234_24 => 28
  | _ => 0

def profReq26 : ProfId → ℕ
  | .pC_h0H_234_26 | .pC_h0_3700_234_26 => 28
  | _ => 0

/-! ### 2. Fast Binary-Search `fastFitsAnyBook` & Monotonicity -/

private def pickMergeBook (pw : ℕ) : Option BookId :=
  if pw ≤ 6780 then
    if pw ≤ 5500 then
      if pw ≤ 4682 then
        if pw ≤ 4200 then
          if pw ≤ 3660 then some .m3660 else some .m4200
        else some .m4682
      else
        if pw ≤ 5100 then some .m5100 else some .m5500
    else
      if pw ≤ 6420 then
        if pw ≤ 5800 then
          if pw ≤ 5640 then some .m5640 else some .m5800
        else
          if pw ≤ 6250 then some .m6250 else some .m6420
      else
        if pw ≤ 6650 then
          if pw ≤ 6530 then some .m6530 else some .m6650
        else some .m6780
  else
    if pw ≤ 7550 then
      if pw ≤ 7100 then
        if pw ≤ 7050 then
          if pw ≤ 6950 then some .m6950 else some .m7050
        else some .m7100
      else
        if pw ≤ 7400 then
          if pw ≤ 7200 then some .m7200 else some .m7400
        else
          if pw ≤ 7440 then some .m7440 else some .m7550
    else
      if pw ≤ 7800 then
        if pw ≤ 7680 then
          if pw ≤ 7580 then some .m7580 else some .m7680
        else
          if pw ≤ 7740 then some .m7740 else some .m7800
      else
        if pw ≤ 7950 then
          if pw ≤ 7880 then some .m7880 else some .m7950
        else
          if pw ≤ 8050 then some .m8050 else none

def fastFitsAnyBook (pc dc wc oC sC fP eP vP : ℕ) : Bool :=
  let pd := dc + eP
  let pw := wc + vP
  let okM :=
    if pd ≤ 620 then
      match pickMergeBook pw with
      | some bk => checkBook pc dc wc oC sC bk fP eP vP
      | none => false
    else false
  okM ||
    (pd ≤ 292 &&
      (checkBook pc dc wc oC sC .ord2242 fP eP vP ||
       checkBook pc dc wc oC sC .ord2295 fP eP vP ||
       checkBook pc dc wc oC sC .ord2320 fP eP vP))

private theorem mem_allBooks (bk : BookId) : bk ∈ allBooks := by
  cases bk <;> decide

theorem fitsAnyBook_of_checkBook {pc dc wc oC sC fP eP vP : ℕ} {bk : BookId}
    (h : checkBook pc dc wc oC sC bk fP eP vP = true) :
    fitsAnyBook pc dc wc oC sC fP eP vP = true :=
  List.any_eq_true.mpr ⟨bk, mem_allBooks bk, h⟩

theorem fitsAnyBook_of_fast {pc dc wc oC sC fP eP vP : ℕ}
    (h : fastFitsAnyBook pc dc wc oC sC fP eP vP = true) :
    fitsAnyBook pc dc wc oC sC fP eP vP = true := by
  unfold fastFitsAnyBook at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with hm | ⟨_, hord⟩
  · split at hm
    · split at hm
      · exact fitsAnyBook_of_checkBook hm
      · cases hm
    · cases hm
  · rcases hord with (h1 | h2) | h3
    · exact fitsAnyBook_of_checkBook h1
    · exact fitsAnyBook_of_checkBook h2
    · exact fitsAnyBook_of_checkBook h3

theorem checkBook_mono {pc dc wc oC sC f1 e1 v1 f2 e2 v2 : ℕ} {bk : BookId}
    (hf : f1 ≤ f2) (he : e1 ≤ e2) (hv : v1 ≤ v2)
    (h : checkBook pc dc wc oC sC bk f2 e2 v2 = true) :
    checkBook pc dc wc oC sC bk f1 e1 v1 = true := by
  unfold checkBook at h ⊢
  revert h
  rcases bookParams bk with ⟨bf, bg, bmw, boc, bsc⟩
  intro h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  obtain ⟨⟨hd, hw⟩, hb⟩ := h
  have h1 : oC * e1 ≤ oC * e2 := Nat.mul_le_mul_left _ he
  have h2 : sC * v1 ≤ sC * v2 := Nat.mul_le_mul_left _ hv
  have h3 : (boc - oC) * (dc + e1) ≤ (boc - oC) * (dc + e2) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_left he _)
  have h4 : (bsc - sC) * (wc + v1) ≤ (bsc - sC) * (wc + v2) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_left hv _)
  exact ⟨⟨by omega, by omega⟩, by omega⟩

theorem fitsAnyBook_mono {pc dc wc oC sC f1 e1 v1 f2 e2 v2 : ℕ}
    (hf : f1 ≤ f2) (he : e1 ≤ e2) (hv : v1 ≤ v2)
    (h : fitsAnyBook pc dc wc oC sC f2 e2 v2 = true) :
    fitsAnyBook pc dc wc oC sC f1 e1 v1 = true := by
  obtain ⟨bk, hmem, hbk⟩ := List.any_eq_true.mp h
  exact List.any_eq_true.mpr ⟨bk, hmem, checkBook_mono hf he hv hbk⟩

/-! ### 3. O(1) Light, Heavy & Solo Lookup Tables -/

structure LightRec where
  fee : ℕ
  e2 : ℕ
  e3a : ℕ
  e3b : ℕ
  e3c : ℕ
  e4 : ℕ
  e5 : ℕ
  e6 : ℕ
  deriving DecidableEq

def lightLookupRaw (amask : ℕ) (p4 pw pd : Bool) : LightRec :=
  match amask with
  | 1 => (if p4 then (if pw then (if pd then ⟨6987135389683830, 1233, 1234, 1234, 1234, 1235, 1236, 1237⟩ else ⟨7055302669193848, 1238, 1239, 1239, 1239, 1240, 1241, 1242⟩) else (if pd then ⟨12037290896225218, 1243, 1244, 1244, 1244, 1245, 1246, 1247⟩ else ⟨35209451813275986, 1248, 67, 68, 1249, 1250, 79, 82⟩)) else (if pw then (if pd then ⟨9390091919299760, 1251, 1252, 1252, 1252, 1253, 1254, 1255⟩ else ⟨9474805887400558, 1256, 1257, 1257, 1257, 1258, 1259, 1260⟩) else (if pd then ⟨18555532422724062, 1261, 1262, 1262, 1262, 1263, 1264, 1265⟩ else ⟨45589902855078722, 9999, 67, 68, 69, 77, 79, 82⟩)))
  | 2 => (if p4 then (if pw then (if pd then ⟨6841268953261810, 1187, 1188, 1188, 1188, 1189, 1190, 1191⟩ else ⟨6909433168451828, 1192, 1193, 1193, 1193, 1194, 1195, 1196⟩) else (if pd then ⟨11891424459803198, 1197, 1198, 1198, 1198, 1199, 1200, 1201⟩ else ⟨16649022805853436, 1202, 49, 50, 1203, 1204, 61, 64⟩)) else (if pw then (if pd then ⟨7287054026121483, 1205, 1206, 1206, 1206, 1207, 1208, 1209⟩ else ⟨7371764929902281, 1210, 1211, 1211, 1211, 1212, 1213, 1214⟩) else (if pd then ⟨13131562560139119, 1215, 1216, 1216, 1216, 1217, 1218, 1219⟩ else ⟨27652032298793638, 1220, 49, 50, 51, 59, 61, 64⟩)))
  | 3 => (if p4 then (if pw then (if pd then ⟨6749468474732158, 1141, 1142, 1142, 1142, 1143, 1144, 1145⟩ else ⟨6817635754242176, 1146, 1147, 1147, 1147, 1148, 1149, 1150⟩) else (if pd then ⟨11799623981273546, 1151, 1152, 1152, 1152, 1153, 1154, 1155⟩ else ⟨16579735249362399, 1156, 31, 32, 1157, 1158, 43, 46⟩)) else (if pw then (if pd then ⟨7195686992001651, 1159, 1160, 1160, 1160, 1161, 1162, 1163⟩ else ⟨7280400960102449, 1164, 1165, 1165, 1165, 1166, 1167, 1168⟩) else (if pd then ⟨13040195526019286, 1169, 1170, 1170, 1170, 1171, 1172, 1173⟩ else ⟨27600055487919212, 1174, 31, 32, 33, 41, 43, 46⟩)))
  | 4 => (if p4 then (if pw then (if pd then ⟨6778455522728110, 1088, 1089, 1089, 1089, 1090, 1091, 1092⟩ else ⟨6846614507598129, 1093, 1094, 1094, 1094, 1095, 1096, 1097⟩) else (if pd then ⟨11501495973079023, 1098, 1099, 1099, 1099, 1100, 1101, 1102⟩ else ⟨14133654834815542, 1103, 1104, 1104, 1104, 1105, 1106, 1107⟩)) else (if pw then (if pd then ⟨6841535023875607, 1108, 1109, 1109, 1109, 1110, 1111, 1112⟩ else ⟨6926240697336406, 1113, 1114, 1114, 1114, 1115, 1116, 1117⟩) else (if pd then ⟨11686944927171339, 1118, 1119, 1119, 1119, 1120, 1121, 1122⟩ else ⟨15707052727636031, 1123, 1124, 1124, 1124, 1125, 1126, 1127⟩)))
  | 5 => (if p4 then (if pw then (if pd then ⟨6476132576590043, 1035, 1036, 1036, 1036, 1037, 1038, 1039⟩ else ⟨6544299856100061, 1040, 1041, 1041, 1041, 1042, 1043, 1044⟩) else (if pd then ⟨11199173026940955, 1045, 1046, 1046, 1046, 1047, 1048, 1049⟩ else ⟨13828865037058287, 1050, 1051, 1051, 1051, 1052, 1053, 1054⟩)) else (if pw then (if pd then ⟨6539212077737540, 1055, 1056, 1056, 1056, 1057, 1058, 1059⟩ else ⟨6623926045838338, 1060, 1061, 1061, 1061, 1062, 1063, 1064⟩) else (if pd then ⟨11384621981033271, 1065, 1066, 1066, 1066, 1067, 1068, 1069⟩ else ⟨15526092934653235, 1070, 1071, 1071, 1071, 1072, 1073, 1074⟩)))
  | 6 => (if p4 then (if pw then (if pd then ⟨6574460277437814, 982, 983, 983, 983, 984, 985, 986⟩ else ⟨6642624492627832, 987, 988, 988, 988, 989, 990, 991⟩) else (if pd then ⟨11297500727788726, 992, 993, 993, 993, 994, 995, 996⟩ else ⟨13928114995255696, 997, 998, 998, 998, 999, 1000, 1001⟩)) else (if pw then (if pd then ⟨6637539778585311, 1002, 1003, 1003, 1003, 1004, 1005, 1006⟩ else ⟨6722250682366110, 1007, 1008, 1008, 1008, 1009, 1010, 1011⟩) else (if pd then ⟨11482949681881042, 1012, 1013, 1013, 1013, 1014, 1015, 1016⟩ else ⟨15583085123119064, 1017, 1018, 1018, 1018, 1019, 1020, 1021⟩)))
  | 7 => (if p4 then (if pw then (if pd then ⟨6471829158743860, 929, 930, 930, 930, 931, 932, 933⟩ else ⟨6539996438253878, 934, 935, 935, 935, 936, 937, 938⟩) else (if pd then ⟨11194869609094772, 939, 940, 940, 940, 941, 942, 943⟩ else ⟨13824561619212104, 944, 945, 945, 945, 946, 947, 948⟩)) else (if pw then (if pd then ⟨6534908659891357, 949, 950, 950, 950, 951, 952, 953⟩ else ⟨6619622627992155, 954, 955, 955, 955, 956, 957, 958⟩) else (if pd then ⟨11380318563187088, 959, 960, 960, 960, 961, 962, 963⟩ else ⟨15520227993621299, 964, 965, 965, 965, 966, 967, 968⟩)))
  | 8 => (if pw then (if pd then ⟨7997492291709128, 903, 904, 904, 904, 905, 906, 907⟩ else ⟨8082176886569926, 908, 909, 909, 909, 910, 911, 912⟩) else (if pd then ⟨11041639910936763, 913, 914, 914, 914, 915, 916, 917⟩ else ⟨12412566240820742, 918, 919, 919, 919, 920, 921, 922⟩))
  | 9 => (if pw then (if pd then ⟨6365843235169125, 877, 878, 878, 878, 879, 880, 881⟩ else ⟨6450557203269923, 882, 883, 883, 883, 884, 885, 886⟩) else (if pd then ⟨9409990854396761, 887, 888, 888, 888, 889, 890, 891⟩ else ⟨11286617833110613, 892, 893, 893, 893, 894, 895, 896⟩))
  | 10 => (if pw then (if pd then ⟨6454928080149653, 851, 852, 852, 852, 853, 854, 855⟩ else ⟨6539638983930452, 856, 857, 857, 857, 858, 859, 860⟩) else (if pd then ⟨9499075699377289, 861, 862, 862, 862, 863, 864, 865⟩ else ⟨11347358957644739, 866, 867, 867, 867, 868, 869, 870⟩))
  | 11 => (if pw then (if pd then ⟨6287774715969814, 825, 826, 826, 826, 827, 828, 829⟩ else ⟨6372488684070612, 830, 831, 831, 831, 832, 833, 834⟩) else (if pd then ⟨9331922335197450, 835, 836, 836, 836, 837, 838, 839⟩ else ⟨11215701099773442, 840, 841, 841, 841, 842, 843, 844⟩))
  | 12 => (if pw then (if pd then ⟨6622828283687154, 587, 588, 588, 588, 589, 590, 591⟩ else ⟨6707533957147952, 592, 593, 593, 593, 594, 595, 596⟩) else (if pd then ⟨9666975902914790, 597, 598, 598, 598, 599, 600, 601⟩ else ⟨11471049007707775, 602, 603, 603, 603, 604, 605, 606⟩))
  | 13 => (if pw then (if pd then ⟨6268304378515557, 561, 562, 562, 562, 563, 564, 565⟩ else ⟨6353018346616355, 566, 567, 567, 567, 568, 569, 570⟩) else (if pd then ⟨9312451997743193, 571, 572, 572, 572, 573, 574, 575⟩ else ⟨11200704765079939, 576, 577, 577, 577, 578, 579, 580⟩))
  | 14 => (if pw then (if pd then ⟨6366634322832986, 350, 351, 351, 351, 352, 353, 354⟩ else ⟨6451345226613784, 355, 356, 356, 356, 357, 358, 359⟩) else (if pd then ⟨9410781942060622, 360, 361, 361, 361, 362, 363, 364⟩ else ⟨11256551102346429, 365, 366, 366, 366, 367, 368, 369⟩))
  | 15 => (if pw then (if pd then ⟨6264000960669374, 117, 118, 118, 118, 119, 120, 121⟩ else ⟨6348714928770172, 142, 143, 143, 143, 144, 145, 146⟩) else (if pd then ⟨9308148579897010, 182, 183, 183, 183, 184, 185, 186⟩ else ⟨11194839824048004, 187, 188, 188, 188, 189, 190, 191⟩))
  | 16 => (if p4 then (if pw then (if pd then ⟨15053621581000559, 807, 808, 808, 808, 809, 810, 811⟩ else ⟨15121705341830578, 802, 803, 803, 803, 804, 805, 806⟩) else (if pd then ⟨16150568782798157, 797, 798, 798, 798, 799, 800, 801⟩ else ⟨16182122463398077, 792, 793, 793, 793, 794, 795, 796⟩)) else (if pw then (if pd then ⟨15348139533678238, 787, 788, 788, 788, 789, 790, 791⟩ else ⟨15432769983099037, 782, 783, 783, 783, 784, 785, 786⟩) else (if pd then ⟨16481742675570023, 777, 778, 778, 778, 779, 780, 781⟩ else ⟨16695711400769654, 772, 773, 773, 773, 774, 775, 776⟩)))
  | 17 => (if p4 then (if pw then (if pd then ⟨6478777025928746, 719, 720, 720, 720, 721, 722, 723⟩ else ⟨6546944305438764, 724, 725, 725, 725, 726, 727, 728⟩) else (if pd then ⟨7575724227726344, 729, 730, 730, 730, 731, 732, 733⟩ else ⟨7600252405679729, 734, 735, 735, 735, 736, 737, 738⟩)) else (if pw then (if pd then ⟨6594376643012641, 739, 740, 740, 740, 741, 742, 743⟩ else ⟨6679090611113439, 744, 745, 745, 745, 746, 747, 748⟩) else (if pd then ⟨7727979784904425, 749, 750, 750, 750, 751, 752, 753⟩ else ⟨8513116477571536, 754, 755, 755, 755, 756, 757, 758⟩)))
  | 18 => (if p4 then (if pw then (if pd then ⟨6625716283592792, 666, 667, 667, 667, 668, 669, 670⟩ else ⟨6693880498782811, 671, 672, 672, 672, 673, 674, 675⟩) else (if pd then ⟨7722663485390390, 676, 677, 677, 677, 678, 679, 680⟩ else ⟨7747187063918580, 681, 682, 682, 682, 683, 684, 685⟩)) else (if pw then (if pd then ⟨6770167427591757, 686, 687, 687, 687, 688, 689, 690⟩ else ⟨6854878331372556, 691, 692, 692, 692, 693, 694, 695⟩) else (if pd then ⟨7903770569483542, 696, 697, 697, 697, 698, 699, 700⟩ else ⟨8632407186216359, 701, 702, 702, 702, 703, 704, 705⟩)))
  | 19 => (if p4 then (if pw then (if pd then ⟨6241110110977074, 613, 614, 614, 614, 615, 616, 617⟩ else ⟨6309277390487093, 618, 619, 619, 619, 620, 621, 622⟩) else (if pd then ⟨7338057312774672, 623, 624, 624, 624, 625, 626, 627⟩ else ⟨7362585490728058, 628, 629, 629, 629, 630, 631, 632⟩)) else (if pw then (if pd then ⟨6276687800790423, 633, 634, 634, 634, 635, 636, 637⟩ else ⟨6361401768891221, 638, 639, 639, 639, 640, 641, 642⟩) else (if pd then ⟨7410290942682207, 643, 644, 644, 644, 645, 646, 647⟩ else ⟨8270896013560090, 648, 649, 649, 649, 650, 651, 652⟩)))
  | 20 => (if p4 then (if pw then (if pd then ⟨6876425624643330, 508, 509, 509, 509, 510, 511, 512⟩ else ⟨6944584609513349, 513, 514, 514, 514, 515, 516, 517⟩) else (if pd then ⟨7973372826440928, 518, 519, 519, 519, 520, 521, 522⟩ else ⟨7997888556630142, 523, 524, 524, 524, 525, 526, 527⟩)) else (if pw then (if pd then ⟨7069705903850487, 528, 529, 529, 529, 530, 531, 532⟩ else ⟨7154411577311285, 533, 534, 534, 534, 535, 536, 537⟩) else (if pd then ⟨8203309045742271, 538, 539, 539, 539, 540, 541, 542⟩ else ⟨8847711484369666, 543, 544, 544, 544, 545, 546, 547⟩)))
  | 21 => (if p4 then (if pw then (if pd then ⟨6162700099183285, 455, 456, 456, 456, 457, 458, 459⟩ else ⟨6230867378693303, 460, 461, 461, 461, 462, 463, 464⟩) else (if pd then ⟨7259647300980883, 465, 466, 466, 466, 467, 468, 469⟩ else ⟨7284175478934268, 470, 471, 471, 471, 472, 473, 474⟩)) else (if pw then (if pd then ⟨6185086207857440, 475, 476, 476, 476, 477, 478, 479⟩ else ⟨6269800175958239, 480, 481, 481, 481, 482, 483, 484⟩) else (if pd then ⟨7318689349749225, 485, 486, 486, 486, 487, 488, 489⟩ else ⟨8205330781653822, 490, 491, 491, 491, 492, 493, 494⟩)))
  | 22 => (if p4 then (if pw then (if pd then ⟨6261027800031056, 297, 298, 298, 298, 299, 300, 301⟩ else ⟨6329192015221074, 302, 303, 303, 303, 304, 305, 306⟩) else (if pd then ⟨7357975001828654, 307, 308, 308, 308, 309, 310, 311⟩ else ⟨7382498580356843, 312, 313, 313, 313, 314, 315, 316⟩)) else (if pw then (if pd then ⟨6283413908705212, 317, 318, 318, 318, 319, 320, 321⟩ else ⟨6368124812486010, 322, 323, 323, 323, 324, 325, 326⟩) else (if pd then ⟨7417017050596996, 327, 328, 328, 328, 329, 330, 331⟩ else ⟨8261177243803290, 332, 333, 333, 333, 334, 335, 336⟩)))
  | 23 => (if p4 then (if pw then (if pd then ⟨6158396681337102, 112, 113, 113, 113, 114, 115, 116⟩ else ⟨6226563960847120, 137, 138, 138, 138, 139, 140, 141⟩) else (if pd then ⟨7255343883134700, 172, 173, 173, 173, 174, 175, 176⟩ else ⟨7279872061088085, 177, 178, 178, 178, 179, 180, 181⟩)) else (if pw then (if pd then ⟨6180782790011257, 192, 193, 193, 193, 194, 195, 196⟩ else ⟨6265496758112056, 197, 198, 198, 198, 199, 200, 201⟩) else (if pd then ⟨7314385931903042, 202, 203, 203, 203, 204, 205, 206⟩ else ⟨8199465840621887, 207, 208, 208, 208, 209, 210, 211⟩)))
  | 24 => (if pw then (if pd then ⟨8336517438512425, 417, 418, 418, 418, 419, 420, 421⟩ else ⟨8421202033373224, 412, 413, 413, 413, 414, 415, 416⟩) else (if pd then ⟨9470120580404210, 407, 408, 408, 408, 409, 410, 411⟩ else ⟨9930117026490017, 402, 403, 403, 403, 404, 405, 406⟩))
  | 25 => (if pw then (if pd then ⟨6251878562946203, 376, 377, 377, 377, 378, 379, 380⟩ else ⟨6336592531047001, 381, 382, 382, 382, 383, 384, 385⟩) else (if pd then ⟨7385481704837987, 386, 387, 387, 387, 388, 389, 390⟩ else ⟨8272466427517850, 391, 392, 392, 392, 393, 394, 395⟩))
  | 26 => (if pw then (if pd then ⟨6340963407926732, 271, 272, 272, 272, 273, 274, 275⟩ else ⟨6425674311707530, 276, 277, 277, 277, 278, 279, 280⟩) else (if pd then ⟨7474566549818516, 281, 282, 282, 282, 283, 284, 285⟩ else ⟨8333207676934954, 286, 287, 287, 287, 288, 289, 290⟩))
  | 27 => (if pw then (if pd then ⟨6173810043746892, 107, 108, 108, 108, 109, 110, 111⟩ else ⟨6258524011847691, 132, 133, 133, 133, 134, 135, 136⟩) else (if pd then ⟨7307413185638677, 162, 163, 163, 163, 164, 165, 166⟩ else ⟨8201549694180679, 167, 168, 168, 168, 169, 170, 171⟩))
  | 28 => (if pw then (if pd then ⟨6508863611464232, 96, 97, 97, 97, 98, 99, 100⟩ else ⟨6593569284925031, 261, 262, 262, 262, 263, 264, 265⟩) else (if pd then ⟨7642466753356017, 256, 257, 257, 257, 258, 259, 260⟩ else ⟨8456897951218148, 251, 252, 252, 252, 253, 254, 255⟩))
  | 29 => (if pw then (if pd then ⟨6154339706292635, 89, 90, 90, 90, 91, 92, 93⟩ else ⟨6239053674393433, 127, 128, 128, 128, 129, 130, 131⟩) else (if pd then ⟨7287942848184419, 152, 153, 153, 153, 154, 155, 156⟩ else ⟨8186553359487177, 157, 158, 158, 158, 159, 160, 161⟩))
  | 30 => (if pw then (if pd then ⟨6252669650610064, 84, 85, 85, 85, 86, 87, 88⟩ else ⟨6337380554390863, 147, 148, 148, 148, 149, 150, 151⟩) else (if pd then ⟨7386272792501849, 122, 123, 123, 123, 124, 125, 126⟩ else ⟨8242399821636644, 102, 103, 103, 103, 104, 105, 106⟩))
  | _ => ⟨0, 0, 0, 0, 0, 0, 0, 0⟩

def lightLookup (amask : ℕ) (p4 pw pd : Bool) : LightRec :=
  lightLookupRaw amask (p4 && (((amask >>> 3) &&& 1) == 0)) pw pd

def soloAllowed (amask a slo : ℕ) : StageId → Bool
  | .h0 k => ((amask >>> k.val) &&& 1) == 1
  | .hR k => ((amask >>> k.val) &&& 1) == 1
  | .k3 => (a == 2 && 41 ≤ slo) || (a == 3 && 37 ≤ slo) || (a == 4 && 26 ≤ slo) ||
           (a == 5 && 12 ≤ slo) || (6 ≤ a && 1 ≤ slo)
  | .solo idx =>
      let n := idx.val
      if n < 6 then a == 2 && 29 ≤ slo
      else if n < 11 then a == 3 && 1 ≤ slo
      else if n < 16 then a == 3 && 6 ≤ slo
      else if n < 21 then a == 3 && 9 ≤ slo
      else if n < 26 then a == 3 && 12 ≤ slo
      else if n < 31 then a == 3 && 14 ≤ slo
      else if n < 36 then a == 3 && 15 ≤ slo
      else if n < 41 then a == 3 && 17 ≤ slo
      else if n < 46 then a == 3 && 18 ≤ slo
      else if n < 51 then a == 3 && 20 ≤ slo
      else if n < 57 then a == 3 && 22 ≤ slo
      else if n < 62 then a == 4 && 1 ≤ slo
      else if n < 68 then a == 4 && 10 ≤ slo
      else 5 ≤ a && 1 ≤ slo
  | .fin idx =>
      match idx.val with
      | 0 => a == 2 && 27 ≤ slo
      | 1 => a == 2 && 28 ≤ slo
      | 2 => a == 3 && 25 ≤ slo
      | 3 => a == 3 && 28 ≤ slo
      | 4 => a == 3 && 31 ≤ slo
      | _ => false
  | _ => false

structure HeavyRec where
  idx : ℕ
  fee : ℕ
  eStop : ℕ
  vStop : ℕ
  deriving DecidableEq

private def heavyLookupA2 (amask : ℕ) (p4 pw pd u5 : Bool) (smax : ℕ) : HeavyRec :=
  match amask with
  | 1 => (if p4 then (if pw then (if pd then (if u5 then (if smax == 46 then ⟨1602,2110047696790023,28,648⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨1572,2301958478854459,30,913⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 46 then ⟨1607,2032927051725898,37,648⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨1577,2116267459529493,40,913⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 46 then ⟨1612,2346184630944654,28,1082⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨1582,2491194536870579,30,1343⟩ else ⟨0,0,0,0⟩)) else ⟨0,0,0,0⟩)) else (if pw then (if pd then (if u5 then (if smax == 46 then ⟨1617,6611694343553109,28,648⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨1587,7724831223469786,30,913⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 46 then ⟨1622,6534573698488984,37,648⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨1592,7537059354149730,42,913⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 46 then ⟨1627,11252025831397455,28,1082⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨1597,12577480726126503,30,1343⟩ else ⟨0,0,0,0⟩)) else ⟨0,0,0,0⟩)))
  | 2 => (if p4 then (if pw then (if pd then (if u5 then (if smax == 46 then ⟨1542,1967641757604866,28,648⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨1512,2159552969004322,30,913⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 46 then ⟨1547,1890521112540741,37,648⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨1517,1973861523253836,40,913⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 46 then ⟨1552,2203778691759497,28,1082⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨1522,2348789027020442,30,1343⟩ else ⟨0,0,0,0⟩)) else ⟨0,0,0,0⟩)) else (if pw then (if pd then (if u5 then (if smax == 46 then ⟨1557,3202781701311280,28,648⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨1527,3694901612738344,30,913⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 46 then ⟨1562,3125661056247155,37,648⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨1532,3507129316992768,42,913⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 46 then ⟨1567,4850236165328959,28,1082⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨1537,5370754274461727,30,1343⟩ else ⟨0,0,0,0⟩)) else ⟨0,0,0,0⟩)))
  | 3 => (if p4 then (if pw then (if pd then (if u5 then (if smax == 46 then ⟨1482,1852306419442247,28,648⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨1452,2044217201506684,30,913⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 46 then ⟨1487,1775185774378122,37,648⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨1457,1858526182181718,40,913⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 46 then ⟨1492,2088443353596879,28,1082⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨1462,2233453259522803,30,1343⟩ else ⟨0,0,0,0⟩)) else ⟨0,0,0,0⟩)) else (if pw then (if pd then (if u5 then (if smax == 46 then ⟨1497,3088480842883992,28,648⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨1467,3580600324976037,30,913⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 46 then ⟨1502,3011360197819867,37,648⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨1472,3392828455655981,42,913⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 46 then ⟨1507,4735935306901672,28,1082⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨1477,5256452986699420,30,1343⟩ else ⟨0,0,0,0⟩)) else ⟨0,0,0,0⟩)))
  | 4 => (if p4 then (if pw then (if pd then (if u5 then (if smax == 46 then ⟨1422,2167248969687368,28,648⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨1387,2358208431314911,30,913⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 46 then ⟨1427,2090128324623243,37,648⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨1392,2172516153744105,40,913⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 46 then ⟨1432,2403385903842000,28,1082⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨1397,2547444489331031,30,1343⟩ else ⟨0,0,0,0⟩)) else (if smax == 46 then ⟨1402,1876915933472183,40,2193⟩ else ⟨0,0,0,0⟩))) else (if pw then (if pd then (if u5 then (if smax == 46 then ⟨1437,2468731257762430,28,648⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨1407,2781216807973005,30,913⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 46 then ⟨1442,2391610612698305,37,648⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨1412,2593443680407108,42,913⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 46 then ⟨1447,3250270013929633,28,1082⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨1417,3537941064715435,30,1343⟩ else ⟨0,0,0,0⟩)) else (if smax == 46 then ⟨115,2658713320388073,122,2348⟩ else ⟨0,0,0,0⟩))))
  | 5 => (if p4 then (if pw then (if pd then (if u5 then (if smax == 46 then ⟨1357,1776074754536262,28,648⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨1322,1967032950120965,30,913⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 46 then ⟨1362,1698954109472137,37,648⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨1327,1781341930795999,40,913⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 46 then ⟨1367,2012211688690894,28,1082⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨1332,2156269008137085,30,1343⟩ else ⟨0,0,0,0⟩)) else (if smax == 46 then ⟨1337,1485743225637117,40,2193⟩ else ⟨0,0,0,0⟩))) else (if pw then (if pd then (if u5 then (if smax == 46 then ⟨1372,2079621549985970,28,648⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨1342,2392105834153705,30,913⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 46 then ⟨1377,2002500904921845,37,648⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨1347,2204333964833649,42,913⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 46 then ⟨1382,2861160306153173,28,1082⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨1352,3148830090896135,30,1343⟩ else ⟨0,0,0,0⟩)) else (if smax == 46 then ⟨110,2269605119927653,122,2348⟩ else ⟨0,0,0,0⟩))))
  | 6 => (if p4 then (if pw then (if pd then (if u5 then (if smax == 46 then ⟨1292,1892901314429577,28,648⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨1257,2083859939349300,30,913⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 46 then ⟨1297,1815780669365452,37,648⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨1262,1898168493598814,40,913⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 46 then ⟨1302,2129038248584209,28,1082⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨1267,2273095997365419,30,1343⟩ else ⟨0,0,0,0⟩)) else (if smax == 46 then ⟨1272,1602569223065891,40,2193⟩ else ⟨0,0,0,0⟩))) else (if pw then (if pd then (if u5 then (if smax == 46 then ⟨1307,2196177017864368,28,648⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨1277,2508661731367123,30,913⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 46 then ⟨1312,2119056372800243,37,648⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨1282,2320889435621547,42,913⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 46 then ⟨1317,2977715774031571,28,1082⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨1287,3265385988109553,30,1343⟩ else ⟨0,0,0,0⟩)) else (if smax == 46 then ⟨105,2386160025341511,122,2348⟩ else ⟨0,0,0,0⟩))))
  | 7 => (if p4 then (if pw then (if pd then (if u5 then (if smax == 46 then ⟨1227,1753309144705136,28,648⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨1192,1944267340289839,30,913⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 46 then ⟨1232,1676188499641011,37,648⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨1197,1758576320964873,40,913⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 46 then ⟨1237,1989446078859768,28,1082⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨1202,2133503398305959,30,1343⟩ else ⟨0,0,0,0⟩)) else (if smax == 46 then ⟨1207,1462977615805991,40,2193⟩ else ⟨0,0,0,0⟩))) else (if pw then (if pd then (if u5 then (if smax == 46 then ⟨1242,2056855940154844,28,648⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨1212,2369340224322579,30,913⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 46 then ⟨1247,1979735295090719,37,648⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨1217,2181568355002523,42,913⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 46 then ⟨1252,2838394696322047,28,1082⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨1222,3126064481065010,30,1343⟩ else ⟨0,0,0,0⟩)) else (if smax == 46 then ⟨100,2246839510096527,122,2348⟩ else ⟨0,0,0,0⟩))))
  | 8 => (if pw then (if pd then (if u5 then (if smax == 46 then ⟨1177,4753470307373095,28,648⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨1162,5011169715036709,30,913⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 46 then ⟨1182,4676349662308969,37,648⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨1167,4823392349642373,42,913⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 46 then ⟨1187,5273465836282393,28,1082⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨1172,5490278255695330,30,1343⟩ else ⟨0,0,0,0⟩)) else (if smax == 46 then ⟨95,4854376145773649,97,1639⟩ else ⟨0,0,0,0⟩)))
  | 9 => (if pw then (if pd then (if u5 then (if smax == 46 then ⟨1147,2042927813874662,28,648⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨1132,2300621698639097,30,913⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 46 then ⟨1152,1965807168810537,37,648⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨1137,2112849829319041,42,913⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 46 then ⟨1157,2562923342783960,28,1082⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨1142,2779730239297718,30,1343⟩ else ⟨0,0,0,0⟩)) else (if smax == 46 then ⟨90,2143838838064885,97,1639⟩ else ⟨0,0,0,0⟩)))
  | 10 => (if pw then (if pd then (if u5 then (if smax == 46 then ⟨1117,2205338859731093,28,648⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨1102,2463033173830548,30,913⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 46 then ⟨1122,2128218214666968,37,648⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨1107,2275260878084972,42,913⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 46 then ⟨1127,2725334388640391,28,1082⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨1112,2942141714489169,30,1343⟩ else ⟨0,0,0,0⟩)) else (if smax == 46 then ⟨85,2306249321456775,97,1639⟩ else ⟨0,0,0,0⟩)))
  | 11 => (if pw then (if pd then (if u5 then (if smax == 46 then ⟨1087,1792882640678204,28,648⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨1072,2050576525442639,30,913⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 46 then ⟨1092,1715761995614079,37,648⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨1077,1862804656122583,42,913⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 46 then ⟨1097,2312878169587502,28,1082⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨1082,2529685066101260,30,1343⟩ else ⟨0,0,0,0⟩)) else (if smax == 46 then ⟨80,1893793664868426,97,1639⟩ else ⟨0,0,0,0⟩)))
  | 12 => (if pw then (if pd then (if u5 then (if smax == 46 then ⟨797,2504157740860715,28,648⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨782,2761852891667990,30,913⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 46 then ⟨802,2427037095796590,37,648⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨787,2574079764102094,42,913⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 46 then ⟨807,3024153269770013,28,1082⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨792,3240961432326611,30,1343⟩ else ⟨0,0,0,0⟩)) else (if smax == 46 then ⟨75,2605067257734898,97,1639⟩ else ⟨0,0,0,0⟩)))
  | 13 => (if pw then (if pd then (if u5 then (if smax == 46 then ⟨767,1745729886209195,28,648⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨752,2003423770973629,30,913⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 46 then ⟨772,1668609241145069,37,648⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨757,1815651901653573,42,913⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 46 then ⟨777,2265725415118493,28,1082⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨762,2482532311632250,30,1343⟩ else ⟨0,0,0,0⟩)) else (if smax == 46 then ⟨70,1846640910399417,97,1639⟩ else ⟨0,0,0,0⟩)))
  | 14 => (if pw then (if pd then (if u5 then (if smax == 46 then ⟨512,1862285354087592,28,648⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨497,2119979668187047,30,913⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 46 then ⟨517,1785164709023467,37,648⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨502,1932207372441471,42,913⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 46 then ⟨522,2382280882996891,28,1082⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨507,2599088208845668,30,1343⟩ else ⟨0,0,0,0⟩)) else (if smax == 46 then ⟨65,1963195815813275,97,1639⟩ else ⟨0,0,0,0⟩)))
  | 15 => (if pw then (if pd then (if u5 then (if smax == 46 then ⟨362,1722964276378069,28,648⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨347,1980658161142503,30,913⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 46 then ⟨367,1645843631313944,37,648⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨352,1792886291822447,42,913⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 46 then ⟨372,2242959805287367,28,1082⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨357,2459766701801125,30,1343⟩ else ⟨0,0,0,0⟩)) else (if smax == 46 then ⟨60,1823875300568291,97,1639⟩ else ⟨0,0,0,0⟩)))
  | 16 => (if p4 then (if pw then (if pd then (if u5 then (if smax == 46 then ⟨1067,15497487498290153,28,648⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨1037,15658864539442783,30,913⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 46 then ⟨1062,15420366853226028,37,648⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨1032,15473159718846177,40,913⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 46 then ⟨1057,15596991053196260,28,1082⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨1027,15703070753563821,30,1212⟩ else ⟨0,0,0,0⟩)) else (if smax == 46 then ⟨1022,15278181499570852,40,1212⟩ else ⟨0,0,0,0⟩))) else (if pw then (if pd then (if u5 then (if smax == 46 then ⟨1052,16002032429160226,28,648⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨1017,16207230682104343,30,913⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 46 then ⟨1047,15924911784096101,37,648⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨1012,16019445011512647,42,913⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 46 then ⟨1042,16267194221217687,28,1082⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨1007,16415845312138109,30,1212⟩ else ⟨0,0,0,0⟩)) else (if smax == 46 then ⟨55,15960683399223784,66,1212⟩ else ⟨0,0,0,0⟩))))
  | 17 => (if p4 then (if pw then (if pd then (if u5 then (if smax == 46 then ⟨977,1813577704149465,28,648⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨942,1974940866377855,30,913⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 46 then ⟨982,1736457059085340,37,648⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨947,1789249847052889,40,913⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 46 then ⟨987,1913081259055572,28,1082⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨952,2019147080498892,30,1212⟩ else ⟨0,0,0,0⟩)) else (if smax == 46 then ⟨957,1591625529837461,40,1212⟩ else ⟨0,0,0,0⟩))) else (if pw then (if pd then (if u5 then (if smax == 46 then ⟨992,2500112226747614,28,648⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨962,2705296600767492,30,913⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 46 then ⟨997,2422991581683489,37,648⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨967,2517524731447436,42,913⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 46 then ⟨1002,2765274018805075,28,1082⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨972,2913911230801257,30,1212⟩ else ⟨0,0,0,0⟩)) else (if smax == 46 then ⟨50,2454377845374098,66,1212⟩ else ⟨0,0,0,0⟩))))
  | 18 => (if p4 then (if pw then (if pd then (if u5 then (if smax == 46 then ⟨912,1974398943599031,28,648⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨877,2135762535162441,30,913⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 46 then ⟨917,1897278298534906,37,648⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨882,1950071089411955,40,913⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 46 then ⟨922,2073902498505138,28,1082⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨887,2179968749283479,30,1212⟩ else ⟨0,0,0,0⟩)) else (if smax == 46 then ⟨892,1752446206822487,40,1212⟩ else ⟨0,0,0,0⟩))) else (if pw then (if pd then (if u5 then (if smax == 46 then ⟨927,2824237219548230,28,648⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨897,3029422022903128,30,913⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 46 then ⟨932,2747116574484105,37,648⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨902,2841649727157551,42,913⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 46 then ⟨937,3089399011605691,28,1082⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨907,3238036652936893,30,1212⟩ else ⟨0,0,0,0⟩)) else (if smax == 46 then ⟨45,2778502275710174,66,1212⟩ else ⟨0,0,0,0⟩))))
  | 19 => (if p4 then (if pw then (if pd then (if u5 then (if smax == 46 then ⟨847,1555836426801689,28,648⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨812,1717199589030080,30,913⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 46 then ⟨852,1478715781737564,37,648⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨817,1531508569705113,40,913⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 46 then ⟨857,1655339981707797,28,1082⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨822,1761405803151117,30,1212⟩ else ⟨0,0,0,0⟩)) else (if smax == 46 then ⟨827,1333884252489686,40,1212⟩ else ⟨0,0,0,0⟩))) else (if pw then (if pd then (if u5 then (if smax == 46 then ⟨862,1769343927970607,28,648⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨832,1974528301990484,30,913⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 46 then ⟨867,1692223282906482,37,648⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨837,1786756432670428,42,913⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 46 then ⟨872,2034505720028067,28,1082⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨842,2183142932024250,30,1212⟩ else ⟨0,0,0,0⟩)) else (if smax == 46 then ⟨40,1723609546597090,66,1212⟩ else ⟨0,0,0,0⟩))))
  | 20 => (if p4 then (if pw then (if pd then (if u5 then (if smax == 46 then ⟨722,2308843337321960,28,648⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨687,2470207765593190,30,913⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 46 then ⟨727,2231722692257835,37,648⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨692,2284515488022384,40,913⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 46 then ⟨732,2408346892228067,28,1082⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨697,2514413979714227,30,1212⟩ else ⟨0,0,0,0⟩)) else (if smax == 46 then ⟨702,2086889655693916,40,1212⟩ else ⟨0,0,0,0⟩))) else (if pw then (if pd then (if u5 then (if smax == 46 then ⟨737,3420476250640410,28,648⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨707,3625661890703128,30,913⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 46 then ⟨742,3343355605576285,37,648⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨712,3437888763137232,42,913⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 46 then ⟨747,3685638042697871,28,1082⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨717,3834276520736893,30,1212⟩ else ⟨0,0,0,0⟩)) else (if smax == 46 then ⟨35,3374740361950854,66,1212⟩ else ⟨0,0,0,0⟩))))
  | 21 => (if p4 then (if pw then (if pd then (if u5 then (if smax == 46 then ⟨657,1502019121763830,28,648⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨622,1663382283992220,30,913⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 46 then ⟨662,1424898476699704,37,648⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨627,1477691264667253,40,913⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 46 then ⟨667,1601522676669937,28,1082⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨632,1707588498113257,30,1212⟩ else ⟨0,0,0,0⟩)) else (if smax == 46 then ⟨637,1280066947451826,40,1212⟩ else ⟨0,0,0,0⟩))) else (if pw then (if pd then (if u5 then (if smax == 46 then ⟨672,1581125514530009,28,648⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨642,1786309888549887,30,913⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 46 then ⟨677,1504004869465884,37,648⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨647,1598538019229831,42,913⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 46 then ⟨682,1846287306587470,28,1082⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨652,1994924518583652,30,1212⟩ else ⟨0,0,0,0⟩)) else (if smax == 46 then ⟨30,1535391133156493,66,1212⟩ else ⟨0,0,0,0⟩))))
  | 22 => (if p4 then (if pw then (if pd then (if u5 then (if smax == 46 then ⟨467,1618845681657144,28,648⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨432,1780209273220555,30,913⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 46 then ⟨472,1541725036593019,37,648⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨437,1594517827470068,40,913⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 46 then ⟨477,1718349236563251,28,1082⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨442,1824415487341592,30,1212⟩ else ⟨0,0,0,0⟩)) else (if smax == 46 then ⟨447,1396892944880601,40,1212⟩ else ⟨0,0,0,0⟩))) else (if pw then (if pd then (if u5 then (if smax == 46 then ⟨482,1697680982408407,28,648⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨452,1902865785763305,30,913⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 46 then ⟨487,1620560337344282,37,648⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨457,1715093490017729,42,913⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 46 then ⟨492,1962842774465868,28,1082⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨462,2111480415797070,30,1212⟩ else ⟨0,0,0,0⟩)) else (if smax == 46 then ⟨25,1651946038570351,66,1212⟩ else ⟨0,0,0,0⟩))))
  | 23 => (if p4 then (if pw then (if pd then (if u5 then (if smax == 46 then ⟨317,1479253511932704,28,648⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨277,1640616674161094,30,913⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 46 then ⟨322,1402132866868579,37,648⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨282,1454925654836128,40,913⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 46 then ⟨327,1578757066838811,28,1082⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨287,1684822888282131,30,1212⟩ else ⟨0,0,0,0⟩)) else (if smax == 46 then ⟨292,1257301337620700,40,1212⟩ else ⟨0,0,0,0⟩))) else (if pw then (if pd then (if u5 then (if smax == 46 then ⟨332,1558359904698883,28,648⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨297,1763544278718761,30,913⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 46 then ⟨337,1481239259634758,37,648⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨302,1575772409398705,42,913⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 46 then ⟨342,1823521696756344,28,1082⟩ else ⟨0,0,0,0⟩) else (if smax == 46 then ⟨307,1972158908752526,30,1212⟩ else ⟨0,0,0,0⟩)) else (if smax == 46 then ⟨312,1512625523325367,66,1212⟩ else ⟨0,0,0,0⟩))))
  | 24 => (if pw then (if pd then (if u5 then (if smax == 50 then ⟨602,7136348800099150,28,676⟩ else ⟨0,0,0,0⟩) else (if smax == 50 then ⟨567,7355211489632361,30,945⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 50 then ⟨597,7048270753281661,37,676⟩ else ⟨0,0,0,0⟩) else (if smax == 50 then ⟨562,7158143713230012,42,945⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 50 then ⟨592,7420734312370524,28,1103⟩ else ⟨0,0,0,0⟩) else (if smax == 50 then ⟨557,7580657759975964,30,1261⟩ else ⟨0,0,0,0⟩)) else (if smax == 50 then ⟨20,7065854984024666,66,1261⟩ else ⟨0,0,0,0⟩)))
  | 25 => (if pw then (if pd then (if u5 then (if smax == 50 then ⟨542,2021002277240984,28,676⟩ else ⟨0,0,0,0⟩) else (if smax == 50 then ⟨527,2239859103944015,30,945⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 50 then ⟨547,1932924230423495,37,676⟩ else ⟨0,0,0,0⟩) else (if smax == 50 then ⟨532,2042797161214346,42,945⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 50 then ⟨552,2305387789512358,28,1103⟩ else ⟨0,0,0,0⟩) else (if smax == 50 then ⟨537,2465305374287618,30,1261⟩ else ⟨0,0,0,0⟩)) else (if smax == 50 then ⟨15,1950514097894399,66,1261⟩ else ⟨0,0,0,0⟩)))
  | 26 => (if pw then (if pd then (if u5 then (if smax == 50 then ⟨417,2200814502105056,28,676⟩ else ⟨0,0,0,0⟩) else (if smax == 50 then ⟨402,2419671780256987,30,945⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 50 then ⟨422,2112736455287567,37,676⟩ else ⟨0,0,0,0⟩) else (if smax == 50 then ⟨407,2222609389240918,42,945⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 50 then ⟨427,2485200014376430,28,1103⟩ else ⟨0,0,0,0⟩) else (if smax == 50 then ⟨412,2645118050600591,30,1261⟩ else ⟨0,0,0,0⟩)) else (if smax == 50 then ⟨10,2130325711383972,66,1261⟩ else ⟨0,0,0,0⟩)))
  | 27 => (if pw then (if pd then (if u5 then (if smax == 50 then ⟨262,1739008725727994,28,676⟩ else ⟨0,0,0,0⟩) else (if smax == 50 then ⟨242,1957865552431025,30,945⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 50 then ⟨267,1650930678910505,37,676⟩ else ⟨0,0,0,0⟩) else (if smax == 50 then ⟨247,1760803609701356,42,945⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 50 then ⟨272,2023394237999368,28,1103⟩ else ⟨0,0,0,0⟩) else (if smax == 50 then ⟨252,2183311822774628,30,1261⟩ else ⟨0,0,0,0⟩)) else (if smax == 50 then ⟨257,1668520546381409,66,1261⟩ else ⟨0,0,0,0⟩)))
  | 28 => (if pw then (if pd then (if u5 then (if smax == 50 then ⟨177,2532171967393364,28,676⟩ else ⟨0,0,0,0⟩) else (if smax == 50 then ⟨387,2751030129443796,30,945⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 50 then ⟨397,2444093920575875,37,676⟩ else ⟨0,0,0,0⟩) else (if smax == 50 then ⟨382,2553966859841727,42,945⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 50 then ⟨392,2816557479664739,28,1103⟩ else ⟨0,0,0,0⟩) else (if smax == 50 then ⟨377,2976476399787399,30,1261⟩ else ⟨0,0,0,0⟩)) else (if smax == 50 then ⟨5,2461682149659780,66,1261⟩ else ⟨0,0,0,0⟩)))
  | 29 => (if pw then (if pd then (if u5 then (if smax == 50 then ⟨172,1688611887759144,28,676⟩ else ⟨0,0,0,0⟩) else (if smax == 50 then ⟨202,1907468714462175,30,945⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 50 then ⟨227,1600533840941655,37,676⟩ else ⟨0,0,0,0⟩) else (if smax == 50 then ⟨207,1710406771732507,42,945⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 50 then ⟨237,1972997400030518,28,1103⟩ else ⟨0,0,0,0⟩) else (if smax == 50 then ⟨212,2132914984805779,30,1261⟩ else ⟨0,0,0,0⟩)) else (if smax == 50 then ⟨217,1618123708412560,66,1261⟩ else ⟨0,0,0,0⟩)))
  | 30 => (if pw then (if pd then (if u5 then (if smax == 52 then ⟨167,1897537146243505,28,690⟩ else ⟨0,0,0,0⟩) else (if smax == 52 then ⟨197,2123253235422948,30,961⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 52 then ⟨232,1805729226199827,37,690⟩ else ⟨0,0,0,0⟩) else (if smax == 52 then ⟨192,1921545796771633,42,961⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 52 then ⟨222,2191534518621836,28,1113⟩ else ⟨0,0,0,0⟩) else (if smax == 52 then ⟨187,2357115325921471,30,1285⟩ else ⟨0,0,0,0⟩)) else (if smax == 52 then ⟨182,1813684921850066,66,1285⟩ else ⟨0,0,0,0⟩)))
  | _ => ⟨0,0,0,0⟩

private def heavyLookupA3 (amask : ℕ) (p4 pw pd u5 : Bool) (smax : ℕ) : HeavyRec :=
  match amask with
  | 1 => (if p4 then (if pw then (if pd then (if u5 then (if smax == 40 then ⟨1603,2485858835205415,33,607⟩ else ⟨0,0,0,0⟩) else (if smax == 40 then ⟨1573,2783431611536777,36,865⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 40 then ⟨1608,2429980983107250,44,607⟩ else ⟨0,0,0,0⟩) else (if smax == 40 then ⟨1578,2584824976987065,48,865⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 40 then ⟨1613,2936759075671957,33,1051⟩ else ⟨0,0,0,0⟩) else (if smax == 40 then ⟨1583,3162758793061894,36,1309⟩ else ⟨0,0,0,0⟩)) else ⟨0,0,0,0⟩)) else (if pw then (if pd then (if u5 then (if smax == 40 then ⟨1618,7071328477733517,33,607⟩ else ⟨0,0,0,0⟩) else (if smax == 40 then ⟨1588,8501577370253749,36,865⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 40 then ⟨1623,7015450625635352,44,607⟩ else ⟨0,0,0,0⟩) else (if smax == 40 then ⟨1593,8300640054983564,50,865⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 40 then ⟨1628,12987778870637202,33,1051⟩ else ⟨0,0,0,0⟩) else (if smax == 40 then ⟨1598,14669524265476734,36,1309⟩ else ⟨0,0,0,0⟩)) else ⟨0,0,0,0⟩)))
  | 2 => (if p4 then (if pw then (if pd then (if u5 then (if smax == 40 then ⟨1543,2285556812077880,33,607⟩ else ⟨0,0,0,0⟩) else (if smax == 40 then ⟨1513,2583130072086142,36,865⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 40 then ⟨1548,2229678959979715,44,607⟩ else ⟨0,0,0,0⟩) else (if smax == 40 then ⟨1518,2384522956389530,48,865⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 40 then ⟨1553,2736457052544423,33,1051⟩ else ⟨0,0,0,0⟩) else (if smax == 40 then ⟨1523,2962457253611260,36,1309⟩ else ⟨0,0,0,0⟩)) else ⟨0,0,0,0⟩)) else (if pw then (if pd then (if u5 then (if smax == 40 then ⟨1558,3474479436150863,33,607⟩ else ⟨0,0,0,0⟩) else (if smax == 40 then ⟨1528,4123139272944412,36,865⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 40 then ⟨1563,3418601584052698,44,607⟩ else ⟨0,0,0,0⟩) else (if smax == 40 then ⟨1533,3922201476527327,50,865⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 40 then ⟨1568,5596326941825882,33,1051⟩ else ⟨0,0,0,0⟩) else (if smax == 40 then ⟨1538,6263295394014064,36,1309⟩ else ⟨0,0,0,0⟩)) else ⟨0,0,0,0⟩)))
  | 3 => (if p4 then (if pw then (if pd then (if u5 then (if smax == 40 then ⟨1483,2160487059172056,33,607⟩ else ⟨0,0,0,0⟩) else (if smax == 40 then ⟨1453,2458059835503418,36,865⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 40 then ⟨1488,2104609207073891,44,607⟩ else ⟨0,0,0,0⟩) else (if smax == 40 then ⟨1458,2259453200953706,48,865⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 40 then ⟨1493,2611387299638598,33,1051⟩ else ⟨0,0,0,0⟩) else (if smax == 40 then ⟨1463,2837387017028535,36,1309⟩ else ⟨0,0,0,0⟩)) else ⟨0,0,0,0⟩)) else (if pw then (if pd then (if u5 then (if smax == 40 then ⟨1498,3349873751564980,33,607⟩ else ⟨0,0,0,0⟩) else (if smax == 40 then ⟨1468,3998533104681629,36,865⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 40 then ⟨1503,3293995899466815,44,607⟩ else ⟨0,0,0,0⟩) else (if smax == 40 then ⟨1473,3797595789411444,50,865⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 40 then ⟨1508,5471721257239999,33,1051⟩ else ⟨0,0,0,0⟩) else (if smax == 40 then ⟨1478,6138689225751281,36,1309⟩ else ⟨0,0,0,0⟩)) else ⟨0,0,0,0⟩)))
  | 4 => (if p4 then (if pw then (if pd then (if u5 then (if smax == 40 then ⟨1423,2468005607475883,33,607⟩ else ⟨0,0,0,0⟩) else (if smax == 40 then ⟨1388,2763923125301827,36,865⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 40 then ⟨1428,2412127755377718,44,607⟩ else ⟨0,0,0,0⟩) else (if smax == 40 then ⟨1393,2565315100925914,48,865⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 40 then ⟨1433,2918905847942426,33,1051⟩ else ⟨0,0,0,0⟩) else (if smax == 40 then ⟨1398,3143250306826944,36,1309⟩ else ⟨0,0,0,0⟩)) else (if smax == 40 then ⟨1403,2386790464738572,48,2148⟩ else ⟨0,0,0,0⟩))) else (if pw then (if pd then (if u5 then (if smax == 40 then ⟨1438,2699442863447083,33,607⟩ else ⟨0,0,0,0⟩) else (if smax == 40 then ⟨1408,3118717189989230,36,865⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 40 then ⟨1443,2643565011348918,44,607⟩ else ⟨0,0,0,0⟩) else (if smax == 40 then ⟨1413,2917778484892845,50,865⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 40 then ⟨1448,3707461355685626,33,1051⟩ else ⟨0,0,0,0⟩) else (if smax == 40 then ⟨1418,4076596704617930,36,1309⟩ else ⟨0,0,0,0⟩)) else (if smax == 40 then ⟨116,3166398987147034,145,2214⟩ else ⟨0,0,0,0⟩))))
  | 5 => (if p4 then (if pw then (if pd then (if u5 then (if smax == 40 then ⟨1358,2040347395733280,33,607⟩ else ⟨0,0,0,0⟩) else (if smax == 40 then ⟨1323,2336263516953023,36,865⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 40 then ⟨1363,1984469543635115,44,607⟩ else ⟨0,0,0,0⟩) else (if smax == 40 then ⟨1328,2137656882403311,48,865⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 40 then ⟨1368,2491247636199822,33,1051⟩ else ⟨0,0,0,0⟩) else (if smax == 40 then ⟨1333,2715590698478140,36,1309⟩ else ⟨0,0,0,0⟩)) else (if smax == 40 then ⟨1338,1959133563705568,48,2148⟩ else ⟨0,0,0,0⟩))) else (if pw then (if pd then (if u5 then (if smax == 40 then ⟨1373,2273047227348224,33,607⟩ else ⟨0,0,0,0⟩) else (if smax == 40 then ⟨1343,2692320157284171,36,865⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 40 then ⟨1378,2217169375250060,44,607⟩ else ⟨0,0,0,0⟩) else (if smax == 40 then ⟨1348,2491382842013986,50,865⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 40 then ⟨1383,3281065719586767,33,1051⟩ else ⟨0,0,0,0⟩) else (if smax == 40 then ⟨1353,3650199671912871,36,1309⟩ else ⟨0,0,0,0⟩)) else (if smax == 40 then ⟨111,2740004661757775,145,2214⟩ else ⟨0,0,0,0⟩))))
  | 6 => (if p4 then (if pw then (if pd then (if u5 then (if smax == 40 then ⟨1293,2174224974262981,33,607⟩ else ⟨0,0,0,0⟩) else (if smax == 40 then ⟨1258,2470141579159624,36,865⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 40 then ⟨1298,2118347122164816,44,607⟩ else ⟨0,0,0,0⟩) else (if smax == 40 then ⟨1263,2271534463463012,48,865⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 40 then ⟨1303,2625125214729523,33,1051⟩ else ⟨0,0,0,0⟩) else (if smax == 40 then ⟨1268,2849468760684742,36,1309⟩ else ⟨0,0,0,0⟩)) else (if smax == 40 then ⟨1273,2093010653135670,48,2148⟩ else ⟨0,0,0,0⟩))) else (if pw then (if pd then (if u5 then (if smax == 40 then ⟨1308,2406566490533234,33,607⟩ else ⟨0,0,0,0⟩) else (if smax == 40 then ⟨1278,2825839904146081,36,865⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 40 then ⟨1313,2350688638435069,44,607⟩ else ⟨0,0,0,0⟩) else (if smax == 40 then ⟨1283,2624902107728996,50,865⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 40 then ⟨1318,3414584982771776,33,1051⟩ else ⟨0,0,0,0⟩) else (if smax == 40 then ⟨1288,3783719418774780,36,1309⟩ else ⟨0,0,0,0⟩)) else (if smax == 40 then ⟨106,2873523435843185,145,2214⟩ else ⟨0,0,0,0⟩))))
  | 7 => (if p4 then (if pw then (if pd then (if u5 then (if smax == 40 then ⟨1228,2019601239053082,33,607⟩ else ⟨0,0,0,0⟩) else (if smax == 40 then ⟨1193,2315517360272825,36,865⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 40 then ⟨1233,1963723386954917,44,607⟩ else ⟨0,0,0,0⟩) else (if smax == 40 then ⟨1198,2116910725723113,48,865⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 40 then ⟨1238,2470501479519624,33,1051⟩ else ⟨0,0,0,0⟩) else (if smax == 40 then ⟨1203,2694844541797943,36,1309⟩ else ⟨0,0,0,0⟩)) else (if smax == 40 then ⟨1208,1938387407025371,48,2148⟩ else ⟨0,0,0,0⟩))) else (if pw then (if pd then (if u5 then (if smax == 40 then ⟨1243,2252301070668027,33,607⟩ else ⟨0,0,0,0⟩) else (if smax == 40 then ⟨1213,2671574000603973,36,865⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 40 then ⟨1248,2196423218569862,44,607⟩ else ⟨0,0,0,0⟩) else (if smax == 40 then ⟨1218,2470636685333788,50,865⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 40 then ⟨1253,3260319562906569,33,1051⟩ else ⟨0,0,0,0⟩) else (if smax == 40 then ⟨1223,3629453515232673,36,1309⟩ else ⟨0,0,0,0⟩)) else (if smax == 40 then ⟨101,2719258505077577,145,2214⟩ else ⟨0,0,0,0⟩))))
  | 8 => (if pw then (if pd then (if u5 then (if smax == 44 then ⟨1178,5562253953575945,33,635⟩ else ⟨0,0,0,0⟩) else (if smax == 44 then ⟨1163,5930451997493661,36,897⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 44 then ⟨1183,5496682479437919,44,635⟩ else ⟨0,0,0,0⟩) else (if smax == 44 then ⟨1168,5708318326652642,50,897⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 44 then ⟨1188,6262963374590785,33,1072⟩ else ⟨0,0,0,0⟩) else (if smax == 44 then ⟨1173,6557278559531685,36,1332⟩ else ⟨0,0,0,0⟩)) else (if smax == 44 then ⟨96,5829218386553407,114,1604⟩ else ⟨0,0,0,0⟩)))
  | 9 => (if pw then (if pd then (if u5 then (if smax == 44 then ⟨1148,2455091008659908,33,635⟩ else ⟨0,0,0,0⟩) else (if smax == 44 then ⟨1133,2823282892797605,36,897⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 44 then ⟨1153,2389519534521882,44,635⟩ else ⟨0,0,0,0⟩) else (if smax == 44 then ⟨1138,2601155356078006,50,897⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 44 then ⟨1158,3155800429674748,33,1072⟩ else ⟨0,0,0,0⟩) else (if smax == 44 then ⟨1143,3450109454835629,36,1332⟩ else ⟨0,0,0,0⟩)) else (if smax == 44 then ⟨91,2722060401957922,114,1604⟩ else ⟨0,0,0,0⟩)))
  | 10 => (if pw then (if pd then (if u5 then (if smax == 44 then ⟨1118,2649500539222646,33,635⟩ else ⟨0,0,0,0⟩) else (if smax == 44 then ⟨1103,3017692929151122,36,897⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 44 then ⟨1123,2583929065084620,44,635⟩ else ⟨0,0,0,0⟩) else (if smax == 44 then ⟨1108,2795564889423743,50,897⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 44 then ⟨1128,3350209960237486,33,1072⟩ else ⟨0,0,0,0⟩) else (if smax == 44 then ⟨1113,3644519491189147,36,1332⟩ else ⟨0,0,0,0⟩)) else (if smax == 44 then ⟨86,2916469394511100,114,1604⟩ else ⟨0,0,0,0⟩)))
  | 11 => (if pw then (if pd then (if u5 then (if smax == 44 then ⟨1088,2159911775139646,33,635⟩ else ⟨0,0,0,0⟩) else (if smax == 44 then ⟨1073,2528103659277342,36,897⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 44 then ⟨1093,2094340301001620,44,635⟩ else ⟨0,0,0,0⟩) else (if smax == 44 then ⟨1078,2305976122557743,50,897⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 44 then ⟨1098,2860621196154486,33,1072⟩ else ⟨0,0,0,0⟩) else (if smax == 44 then ⟨1083,3154930221315366,36,1332⟩ else ⟨0,0,0,0⟩)) else (if smax == 44 then ⟨81,2426881168437660,114,1604⟩ else ⟨0,0,0,0⟩)))
  | 12 => (if pw then (if pd then (if u5 then (if smax == 44 then ⟨798,3000509778766583,33,635⟩ else ⟨0,0,0,0⟩) else (if smax == 44 then ⟨783,3368703128815039,36,897⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 44 then ⟨803,2934938304628557,44,635⟩ else ⟨0,0,0,0⟩) else (if smax == 44 then ⟨788,3146574133642680,50,897⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 44 then ⟨808,3701219199781423,33,1072⟩ else ⟨0,0,0,0⟩) else (if smax == 44 then ⟨793,3995529690853063,36,1332⟩ else ⟨0,0,0,0⟩)) else (if smax == 44 then ⟨76,3267477730284037,114,1604⟩ else ⟨0,0,0,0⟩)))
  | 13 => (if pw then (if pd then (if u5 then (if smax == 44 then ⟨768,2103497158289951,33,635⟩ else ⟨0,0,0,0⟩) else (if smax == 44 then ⟨753,2471689042427647,36,897⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 44 then ⟨773,2037925684151925,44,635⟩ else ⟨0,0,0,0⟩) else (if smax == 44 then ⟨758,2249561505708048,50,897⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 44 then ⟨778,2804206579304791,33,1072⟩ else ⟨0,0,0,0⟩) else (if smax == 44 then ⟨763,3098515604465671,36,1332⟩ else ⟨0,0,0,0⟩)) else (if smax == 44 then ⟨71,2370466551587965,114,1604⟩ else ⟨0,0,0,0⟩)))
  | 14 => (if pw then (if pd then (if u5 then (if smax == 44 then ⟨513,2244439583442337,33,635⟩ else ⟨0,0,0,0⟩) else (if smax == 44 then ⟨498,2612631973370814,36,897⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 44 then ⟨518,2178868109304311,44,635⟩ else ⟨0,0,0,0⟩) else (if smax == 44 then ⟨503,2390503933643434,50,897⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 44 then ⟨523,2945149004457177,33,1072⟩ else ⟨0,0,0,0⟩) else (if smax == 44 then ⟨508,3239458535408838,36,1332⟩ else ⟨0,0,0,0⟩)) else (if smax == 44 then ⟨66,2511408438730791,114,1604⟩ else ⟨0,0,0,0⟩)))
  | 15 => (if pw then (if pd then (if u5 then (if smax == 44 then ⟨363,2077347174353152,33,635⟩ else ⟨0,0,0,0⟩) else (if smax == 44 then ⟨348,2445539058490849,36,897⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 44 then ⟨368,2011775700215127,44,635⟩ else ⟨0,0,0,0⟩) else (if smax == 44 then ⟨353,2223411521771250,50,897⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 44 then ⟨373,2778056595367992,33,1072⟩ else ⟨0,0,0,0⟩) else (if smax == 44 then ⟨358,3072365620528873,36,1332⟩ else ⟨0,0,0,0⟩)) else (if smax == 44 then ⟨61,2344316567651166,114,1604⟩ else ⟨0,0,0,0⟩)))
  | 16 => (if p4 then (if pw then (if pd then (if u5 then (if smax == 40 then ⟨1068,16326473524205676,33,607⟩ else ⟨0,0,0,0⟩) else (if smax == 40 then ⟨1038,16561827806434894,36,865⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 40 then ⟨1063,16270595672107511,44,607⟩ else ⟨0,0,0,0⟩) else (if smax == 40 then ⟨1033,16363206225822902,48,865⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 40 then ⟨1058,16496135211277558,33,1051⟩ else ⟨0,0,0,0⟩) else (if smax == 40 then ⟨1028,16642633618434953,36,1138⟩ else ⟨0,0,0,0⟩)) else (if smax == 40 then ⟨1023,16205802869296657,48,1138⟩ else ⟨0,0,0,0⟩))) else (if pw then (if pd then (if u5 then (if smax == 40 then ⟨1053,17128799904500907,33,607⟩ else ⟨0,0,0,0⟩) else (if smax == 40 then ⟨1018,17410320306289002,36,865⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 40 then ⟨1048,17072922052402742,44,607⟩ else ⟨0,0,0,0⟩) else (if smax == 40 then ⟨1013,17209368044956536,50,865⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 40 then ⟨1043,17469094025569936,33,1051⟩ else ⟨0,0,0,0⟩) else (if smax == 40 then ⟨1008,17659442108503134,36,1138⟩ else ⟨0,0,0,0⟩)) else (if smax == 40 then ⟨56,17196520637299607,78,1138⟩ else ⟨0,0,0,0⟩))))
  | 17 => (if p4 then (if pw then (if pd then (if u5 then (if smax == 40 then ⟨978,2081775786461242,33,607⟩ else ⟨0,0,0,0⟩) else (if smax == 40 then ⟨943,2317115055104180,36,865⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 40 then ⟨983,2025897934363077,44,607⟩ else ⟨0,0,0,0⟩) else (if smax == 40 then ⟨948,2118508420554467,48,865⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 40 then ⟨988,2251437473533124,33,1051⟩ else ⟨0,0,0,0⟩) else (if smax == 40 then ⟨953,2397920867104238,36,1138⟩ else ⟨0,0,0,0⟩)) else (if smax == 40 then ⟨958,1958874887637243,48,1138⟩ else ⟨0,0,0,0⟩))) else (if pw then (if pd then (if u5 then (if smax == 40 then ⟨993,2723240837263806,33,607⟩ else ⟨0,0,0,0⟩) else (if smax == 40 then ⟨963,3004746225465620,36,865⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 40 then ⟨998,2667362985165641,44,607⟩ else ⟨0,0,0,0⟩) else (if smax == 40 then ⟨968,2803808910195435,50,865⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 40 then ⟨1003,3063534958332835,33,1051⟩ else ⟨0,0,0,0⟩) else (if smax == 40 then ⟨973,3253868027679753,36,1138⟩ else ⟨0,0,0,0⟩)) else (if smax == 40 then ⟨51,2781848998536996,78,1138⟩ else ⟨0,0,0,0⟩))))
  | 18 => (if p4 then (if pw then (if pd then (if u5 then (if smax == 40 then ⟨913,2277136168793925,33,607⟩ else ⟨0,0,0,0⟩) else (if smax == 40 then ⟨878,2512475921113763,36,865⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 40 then ⟨918,2221258316695760,44,607⟩ else ⟨0,0,0,0⟩) else (if smax == 40 then ⟨883,2313868805417150,48,865⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 40 then ⟨923,2446797855865807,33,1051⟩ else ⟨0,0,0,0⟩) else (if smax == 40 then ⟨888,2593281733113821,36,1138⟩ else ⟨0,0,0,0⟩)) else (if smax == 40 then ⟨893,2154234780870326,48,1138⟩ else ⟨0,0,0,0⟩))) else (if pw then (if pd then (if u5 then (if smax == 40 then ⟨928,3076256898461144,33,607⟩ else ⟨0,0,0,0⟩) else (if smax == 40 then ⟨898,3357762770339859,36,865⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 40 then ⟨933,3020379046362979,44,607⟩ else ⟨0,0,0,0⟩) else (if smax == 40 then ⟨903,3156824973922773,50,865⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 40 then ⟨938,3416551019530173,33,1051⟩ else ⟨0,0,0,0⟩) else (if smax == 40 then ⟨908,3606884572553991,36,1138⟩ else ⟨0,0,0,0⟩)) else (if smax == 40 then ⟨46,3134864570634734,78,1138⟩ else ⟨0,0,0,0⟩))))
  | 19 => (if p4 then (if pw then (if pd then (if u5 then (if smax == 40 then ⟨848,1756404010427883,33,607⟩ else ⟨0,0,0,0⟩) else (if smax == 40 then ⟨813,1991743279070821,36,865⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 40 then ⟨853,1700526158329718,44,607⟩ else ⟨0,0,0,0⟩) else (if smax == 40 then ⟨818,1793136644521108,48,865⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 40 then ⟨858,1926065697499765,33,1051⟩ else ⟨0,0,0,0⟩) else (if smax == 40 then ⟨823,2072549091070879,36,1138⟩ else ⟨0,0,0,0⟩)) else (if smax == 40 then ⟨828,1633503111603884,48,1138⟩ else ⟨0,0,0,0⟩))) else (if pw then (if pd then (if u5 then (if smax == 40 then ⟨863,1946570589196165,33,607⟩ else ⟨0,0,0,0⟩) else (if smax == 40 then ⟨833,2228075977397979,36,865⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 40 then ⟨868,1890692737098000,44,607⟩ else ⟨0,0,0,0⟩) else (if smax == 40 then ⟨838,2027138662127794,50,865⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 40 then ⟨873,2286864710265194,33,1051⟩ else ⟨0,0,0,0⟩) else (if smax == 40 then ⟨843,2477197779612112,36,1138⟩ else ⟨0,0,0,0⟩)) else (if smax == 40 then ⟨41,2005178750469355,78,1138⟩ else ⟨0,0,0,0⟩))))
  | 20 => (if p4 then (if pw then (if pd then (if u5 then (if smax == 40 then ⟨723,2634009680763807,33,607⟩ else ⟨0,0,0,0⟩) else (if smax == 40 then ⟨688,2869350346012944,36,865⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 40 then ⟨728,2578131828665642,44,607⟩ else ⟨0,0,0,0⟩) else (if smax == 40 then ⟨693,2670742321637032,48,865⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 40 then ⟨733,2803671367835689,33,1051⟩ else ⟨0,0,0,0⟩) else (if smax == 40 then ⟨698,2950156158013003,36,1138⟩ else ⟨0,0,0,0⟩)) else (if smax == 40 then ⟨703,2511107471230207,48,1138⟩ else ⟨0,0,0,0⟩))) else (if pw then (if pd then (if u5 then (if smax == 40 then ⟨738,3711789877609371,33,607⟩ else ⟨0,0,0,0⟩) else (if smax == 40 then ⟨708,3993296662417386,36,865⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 40 then ⟨743,3655912025511206,44,607⟩ else ⟨0,0,0,0⟩) else (if smax == 40 then ⟨713,3792357957321000,50,865⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 40 then ⟨748,4052083998678400,33,1051⟩ else ⟨0,0,0,0⟩) else (if smax == 40 then ⟨718,4242418464631518,36,1138⟩ else ⟨0,0,0,0⟩)) else (if smax == 40 then ⟨36,3770396728172961,78,1138⟩ else ⟨0,0,0,0⟩))))
  | 21 => (if p4 then (if pw then (if pd then (if u5 then (if smax == 40 then ⟨658,1675245441765504,33,607⟩ else ⟨0,0,0,0⟩) else (if smax == 40 then ⟨623,1910584710408441,36,865⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 40 then ⟨663,1619367589667339,44,607⟩ else ⟨0,0,0,0⟩) else (if smax == 40 then ⟨628,1711978075858729,48,865⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 40 then ⟨668,1844907128837385,33,1051⟩ else ⟨0,0,0,0⟩) else (if smax == 40 then ⟨633,1991390522408500,36,1138⟩ else ⟨0,0,0,0⟩)) else (if smax == 40 then ⟨638,1552344542941504,48,1138⟩ else ⟨0,0,0,0⟩))) else (if pw then (if pd then (if u5 then (if smax == 40 then ⟨673,1741004793082091,33,607⟩ else ⟨0,0,0,0⟩) else (if smax == 40 then ⟨643,2022510181283905,36,865⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 40 then ⟨678,1685126940983926,44,607⟩ else ⟨0,0,0,0⟩) else (if smax == 40 then ⟨648,1821572866013720,50,865⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 40 then ⟨683,2081298914151120,33,1051⟩ else ⟨0,0,0,0⟩) else (if smax == 40 then ⟨653,2271631983498038,36,1138⟩ else ⟨0,0,0,0⟩)) else (if smax == 40 then ⟨31,1799612954355281,78,1138⟩ else ⟨0,0,0,0⟩))))
  | 22 => (if p4 then (if pw then (if pd then (if u5 then (if smax == 40 then ⟨468,1809123020295205,33,607⟩ else ⟨0,0,0,0⟩) else (if smax == 40 then ⟨433,2044462772615042,36,865⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 40 then ⟨473,1753245168197040,44,607⟩ else ⟨0,0,0,0⟩) else (if smax == 40 then ⟨438,1845855656918430,48,865⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 40 then ⟨478,1978784707367087,33,1051⟩ else ⟨0,0,0,0⟩) else (if smax == 40 then ⟨443,2125268584615101,36,1138⟩ else ⟨0,0,0,0⟩)) else (if smax == 40 then ⟨448,1686221632371605,48,1138⟩ else ⟨0,0,0,0⟩))) else (if pw then (if pd then (if u5 then (if smax == 40 then ⟨483,1874524056267100,33,607⟩ else ⟨0,0,0,0⟩) else (if smax == 40 then ⟨453,2156029928145815,36,865⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 40 then ⟨488,1818646204168935,44,607⟩ else ⟨0,0,0,0⟩) else (if smax == 40 then ⟨458,1955092131728729,50,865⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 40 then ⟨493,2214818177336130,33,1051⟩ else ⟨0,0,0,0⟩) else (if smax == 40 then ⟨463,2405151730359947,36,1138⟩ else ⟨0,0,0,0⟩)) else (if smax == 40 then ⟨26,1933131728440690,78,1138⟩ else ⟨0,0,0,0⟩))))
  | 23 => (if p4 then (if pw then (if pd then (if u5 then (if smax == 40 then ⟨318,1654499285085306,33,607⟩ else ⟨0,0,0,0⟩) else (if smax == 40 then ⟨278,1889838553728243,36,865⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 40 then ⟨323,1598621432987141,44,607⟩ else ⟨0,0,0,0⟩) else (if smax == 40 then ⟨283,1691231919178531,48,865⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 40 then ⟨328,1824160972157188,33,1051⟩ else ⟨0,0,0,0⟩) else (if smax == 40 then ⟨288,1970644365728302,36,1138⟩ else ⟨0,0,0,0⟩)) else (if smax == 40 then ⟨293,1531598386261306,48,1138⟩ else ⟨0,0,0,0⟩))) else (if pw then (if pd then (if u5 then (if smax == 40 then ⟨333,1720258636401893,33,607⟩ else ⟨0,0,0,0⟩) else (if smax == 40 then ⟨298,2001764024603707,36,865⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 40 then ⟨338,1664380784303728,44,607⟩ else ⟨0,0,0,0⟩) else (if smax == 40 then ⟨303,1800826709333522,50,865⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 40 then ⟨343,2060552757470922,33,1051⟩ else ⟨0,0,0,0⟩) else (if smax == 40 then ⟨308,2250885826817840,36,1138⟩ else ⟨0,0,0,0⟩)) else (if smax == 40 then ⟨313,1778866797675083,78,1138⟩ else ⟨0,0,0,0⟩))))
  | 24 => (if pw then (if pd then (if u5 then (if smax == 48 then ⟨603,8392458634928576,33,662⟩ else ⟨0,0,0,0⟩) else (if smax == 48 then ⟨568,8710083147672188,36,929⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 48 then ⟨598,8316554434132607,44,662⟩ else ⟨0,0,0,0⟩) else (if smax == 48 then ⟨563,8466023739847499,50,929⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 48 then ⟨593,8783176169531672,33,1092⟩ else ⟨0,0,0,0⟩) else (if smax == 48 then ⟨558,9003009076193683,36,1236⟩ else ⟨0,0,0,0⟩)) else (if smax == 48 then ⟨21,8411273631792506,78,1236⟩ else ⟨0,0,0,0⟩)))
  | 25 => (if pw then (if pd then (if u5 then (if smax == 48 then ⟨543,2430362786715378,33,662⟩ else ⟨0,0,0,0⟩) else (if smax == 48 then ⟨528,2747980799747970,36,929⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 48 then ⟨548,2354458585919408,44,662⟩ else ⟨0,0,0,0⟩) else (if smax == 48 then ⟨533,2503927863643101,50,929⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 48 then ⟨553,2821080321318473,33,1092⟩ else ⟨0,0,0,0⟩) else (if smax == 48 then ⟨538,3040906728269464,36,1236⟩ else ⟨0,0,0,0⟩)) else (if smax == 48 then ⟨16,2449183194838092,78,1236⟩ else ⟨0,0,0,0⟩)))
  | 26 => (if pw then (if pd then (if u5 then (if smax == 48 then ⟨418,2644463649482693,33,662⟩ else ⟨0,0,0,0⟩) else (if smax == 48 then ⟨403,2962082190419945,36,929⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 48 then ⟨423,2568559448686724,44,662⟩ else ⟨0,0,0,0⟩) else (if smax == 48 then ⟨408,2718028729446416,50,929⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 48 then ⟨428,3035181184085789,33,1092⟩ else ⟨0,0,0,0⟩) else (if smax == 48 then ⟨413,3255008118941440,36,1236⟩ else ⟨0,0,0,0⟩)) else (if smax == 48 then ⟨11,2663283470685887,78,1236⟩ else ⟨0,0,0,0⟩)))
  | 27 => (if pw then (if pd then (if u5 then (if smax == 48 then ⟨263,2099243661438133,33,662⟩ else ⟨0,0,0,0⟩) else (if smax == 48 then ⟨243,2416861674470726,36,929⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 48 then ⟨268,2023339460642164,44,662⟩ else ⟨0,0,0,0⟩) else (if smax == 48 then ⟨248,2172808738365856,50,929⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 48 then ⟨273,2489961196041229,33,1092⟩ else ⟨0,0,0,0⟩) else (if smax == 48 then ⟨253,2709787602992220,36,1236⟩ else ⟨0,0,0,0⟩)) else (if smax == 48 then ⟨258,2118064069560848,78,1236⟩ else ⟨0,0,0,0⟩)))
  | 28 => (if pw then (if pd then (if u5 then (if smax == 48 then ⟨178,3031772133306608,33,662⟩ else ⟨0,0,0,0⟩) else (if smax == 48 then ⟨388,3349391681554521,36,929⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 48 then ⟨398,2955867932510639,44,662⟩ else ⟨0,0,0,0⟩) else (if smax == 48 then ⟨383,3105337218370331,50,929⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 48 then ⟨393,3422489667909704,33,1092⟩ else ⟨0,0,0,0⟩) else (if smax == 48 then ⟨378,3642317610076015,36,1236⟩ else ⟨0,0,0,0⟩)) else (if smax == 48 then ⟨6,3050590968577803,78,1236⟩ else ⟨0,0,0,0⟩)))
  | 29 => (if pw then (if pd then (if u5 then (if smax == 48 then ⟨173,2039466871539368,33,662⟩ else ⟨0,0,0,0⟩) else (if smax == 48 then ⟨203,2357084884571961,36,929⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 48 then ⟨228,1963562670743399,44,662⟩ else ⟨0,0,0,0⟩) else (if smax == 48 then ⟨208,2113031948467091,50,929⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 48 then ⟨238,2430184406142464,33,1092⟩ else ⟨0,0,0,0⟩) else (if smax == 48 then ⟨213,2650010813093455,36,1236⟩ else ⟨0,0,0,0⟩)) else (if smax == 48 then ⟨218,2058287279662083,78,1236⟩ else ⟨0,0,0,0⟩)))
  | 30 => (if pw then (if pd then (if u5 then (if smax == 50 then ⟨168,2283222942534813,33,676⟩ else ⟨0,0,0,0⟩) else (if smax == 50 then ⟨198,2609907273451692,36,945⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 50 then ⟨233,2201912714178091,44,676⟩ else ⟨0,0,0,0⟩) else (if smax == 50 then ⟨193,2354615410129141,50,945⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 50 then ⟨223,2686546330521425,33,1103⟩ else ⟨0,0,0,0⟩) else (if smax == 50 then ⟨188,2913784233550026,36,1261⟩ else ⟨0,0,0,0⟩)) else (if smax == 50 then ⟨183,2290451617277341,78,1261⟩ else ⟨0,0,0,0⟩)))
  | _ => ⟨0,0,0,0⟩

private def heavyLookupA4 (amask : ℕ) (p4 pw pd u5 : Bool) (smax : ℕ) : HeavyRec :=
  match amask with
  | 1 => (if p4 then (if pw then (if pd then (if u5 then (if smax == 34 then ⟨1604,2743781754306034,38,566⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨1574,3136624259406658,42,817⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 34 then ⟨1609,2706793358282527,51,566⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨1579,2939209902830718,55,817⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 34 then ⟨1614,3407430943374705,38,1020⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨1584,3706901999432116,42,1274⟩ else ⟨0,0,0,0⟩)) else ⟨0,0,0,0⟩)) else (if pw then (if pd then (if u5 then (if smax == 34 then ⟨1619,7270169155963720,38,566⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨1589,8944424714114356,42,817⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 34 then ⟨1624,7233180759940214,51,566⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨1594,8744586219956247,58,817⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 34 then ⟨1629,14158031093759915,38,1020⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨1599,16108093137135450,42,1274⟩ else ⟨0,0,0,0⟩)) else ⟨0,0,0,0⟩)))
  | 2 => (if p4 then (if pw then (if pd then (if u5 then (if smax == 34 then ⟨1544,2501325015472621,38,566⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨1514,2894168058592026,42,817⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 34 then ⟨1549,2464336619449115,51,566⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨1519,2696753166147805,55,817⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 34 then ⟨1554,3164974204541293,38,1020⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨1524,3464445798617484,42,1274⟩ else ⟨0,0,0,0⟩)) else ⟨0,0,0,0⟩)) else (if pw then (if pd then (if u5 then (if smax == 34 then ⟨1559,3617151208961618,38,566⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨1529,4389711396660084,42,817⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 34 then ⟨1564,3580162812938112,51,566⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨1534,4189872366633695,58,817⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 34 then ⟨1569,6102624143292480,38,1020⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨1539,6880452944494512,42,1274⟩ else ⟨0,0,0,0⟩)) else ⟨0,0,0,0⟩)))
  | 3 => (if p4 then (if pw then (if pd then (if u5 then (if smax == 34 then ⟨1484,2369596612370371,38,566⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨1454,2762439117470996,42,817⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 34 then ⟨1489,2332608216346865,51,566⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨1459,2565024760895055,55,817⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 34 then ⟨1494,3033245801439043,38,1020⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨1464,3332716857496454,42,1274⟩ else ⟨0,0,0,0⟩)) else ⟨0,0,0,0⟩)) else (if pw then (if pd then (if u5 then (if smax == 34 then ⟨1499,3484993402292075,38,566⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨1469,4257553051971761,42,817⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 34 then ⟨1504,3448005006268569,51,566⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨1474,4057714557813652,58,817⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 34 then ⟨1509,5970466336622937,38,1020⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨1479,6748294599806188,42,1274⟩ else ⟨0,0,0,0⟩)) else ⟨0,0,0,0⟩)))
  | 4 => (if p4 then (if pw then (if pd then (if u5 then (if smax == 34 then ⟨1424,2664410703937906,38,566⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨1389,3053220074448504,42,817⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 34 then ⟨1429,2627422307914399,51,566⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨1394,2855804196466004,55,817⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 34 then ⟨1434,3318147786520291,38,1020⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨1399,3612976584125391,42,1274⟩ else ⟨0,0,0,0⟩)) else (if smax == 34 then ⟨1404,2809961681742068,55,2079⟩ else ⟨0,0,0,0⟩))) else (if pw then (if pd then (if u5 then (if smax == 34 then ⟨1439,2834086073455106,38,566⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨1409,3339784908601973,42,817⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 34 then ⟨1444,2797097677431600,51,566⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨1414,3139944893037305,58,817⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 34 then ⟨1449,4016571832247016,38,1020⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨1419,4447467443294496,42,1274⟩ else ⟨0,0,0,0⟩)) else (if smax == 34 then ⟨117,3537969925141935,167,2079⟩ else ⟨0,0,0,0⟩))))
  | 5 => (if p4 then (if pw then (if pd then (if u5 then (if smax == 34 then ⟨1359,2213451050839622,38,566⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨1324,2602258894180660,42,817⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 34 then ⟨1364,2176462654816115,51,566⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨1329,2404844537604720,55,817⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 34 then ⟨1369,2867188133422007,38,1020⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨1334,3162015403857547,42,1274⟩ else ⟨0,0,0,0⟩)) else (if smax == 34 then ⟨1339,2359003142746944,55,2079⟩ else ⟨0,0,0,0⟩))) else (if pw then (if pd then (if u5 then (if smax == 34 then ⟨1374,2383144730234402,38,566⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨1344,2888842038211710,42,817⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 34 then ⟨1379,2346156334210896,51,566⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨1349,2689003544053601,58,817⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 34 then ⟨1384,3565630489026312,38,1020⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨1354,3996524572904233,42,1274⟩ else ⟨0,0,0,0⟩)) else (if smax == 34 then ⟨112,3087029696024391,167,2079⟩ else ⟨0,0,0,0⟩))))
  | 6 => (if p4 then (if pw then (if pd then (if u5 then (if smax == 34 then ⟨1294,2357418121774624,38,566⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨1259,2746226503134442,42,817⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 34 then ⟨1299,2320429725751117,51,566⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨1264,2548811610690222,55,817⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 34 then ⟨1304,3011155204357009,38,1020⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨1269,3305983012811329,42,1274⟩ else ⟨0,0,0,0⟩)) else (if smax == 34 then ⟨1274,2502969797947285,55,2079⟩ else ⟨0,0,0,0⟩))) else (if pw then (if pd then (if u5 then (if smax == 34 then ⟨1309,2527045276831221,38,566⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨1279,3032743122827308,42,817⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 34 then ⟨1314,2490056880807714,51,566⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨1284,2832904092800919,58,817⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 34 then ⟨1319,3709531035623130,38,1020⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨1289,4140425657519831,42,1274⟩ else ⟨0,0,0,0⟩)) else (if smax == 34 then ⟨107,3230929826886549,167,2079⟩ else ⟨0,0,0,0⟩))))
  | 7 => (if p4 then (if pw then (if pd then (if u5 then (if smax == 34 then ⟨1229,2193376476180705,38,566⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨1194,2582184319521743,42,817⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 34 then ⟨1234,2156388080157198,51,566⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨1199,2384769962945803,55,817⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 34 then ⟨1239,2847113558763090,38,1020⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨1204,3141940829198630,42,1274⟩ else ⟨0,0,0,0⟩)) else (if smax == 34 then ⟨1209,2338928568088026,55,2079⟩ else ⟨0,0,0,0⟩))) else (if pw then (if pd then (if u5 then (if smax == 34 then ⟨1244,2363070155575485,38,566⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨1214,2868767463552792,42,817⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 34 then ⟨1249,2326081759551979,51,566⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨1219,2668928969394684,58,817⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 34 then ⟨1254,3545555914367395,38,1020⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨1224,3976449998245315,42,1274⟩ else ⟨0,0,0,0⟩)) else (if smax == 34 then ⟨102,3066955121365474,167,2079⟩ else ⟨0,0,0,0⟩))))
  | 8 => (if pw then (if pd then (if u5 then (if smax == 38 then ⟨1179,5741738068644528,38,593⟩ else ⟨0,0,0,0⟩) else (if smax == 38 then ⟨1164,6185700092391175,42,849⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 38 then ⟨1184,5696319826986466,51,593⟩ else ⟨0,0,0,0⟩) else (if smax == 38 then ⟨1169,5964053174928743,58,849⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 38 then ⟨1189,6548394488987500,38,1041⟩ else ⟨0,0,0,0⟩) else (if smax == 38 then ⟨1174,6888313119692582,42,1297⟩ else ⟨0,0,0,0⟩)) else (if smax == 38 then ⟨97,6166258923196178,132,1498⟩ else ⟨0,0,0,0⟩)))
  | 9 => (if pw then (if pd then (if u5 then (if smax == 38 then ⟨1149,2566647189933562,38,593⟩ else ⟨0,0,0,0⟩) else (if smax == 38 then ⟨1134,3010602756950349,42,849⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 38 then ⟨1154,2521228948275499,51,593⟩ else ⟨0,0,0,0⟩) else (if smax == 38 then ⟨1139,2788962274058077,58,849⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 38 then ⟨1159,3373303610276533,38,1041⟩ else ⟨0,0,0,0⟩) else (if smax == 38 then ⟨1144,3713215784251756,42,1297⟩ else ⟨0,0,0,0⟩)) else (if smax == 38 then ⟨92,2991172328398415,132,1498⟩ else ⟨0,0,0,0⟩)))
  | 10 => (if pw then (if pd then (if u5 then (if smax == 38 then ⟨1119,2769332563935541,38,593⟩ else ⟨0,0,0,0⟩) else (if smax == 38 then ⟨1104,3213288691084988,42,849⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 38 then ⟨1124,2723914322277479,51,593⟩ else ⟨0,0,0,0⟩) else (if smax == 38 then ⟨1109,2991647650463557,58,849⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 38 then ⟨1129,3575988984278513,38,1041⟩ else ⟨0,0,0,0⟩) else (if smax == 38 then ⟨1114,3915901718386396,42,1297⟩ else ⟨0,0,0,0⟩)) else (if smax == 38 then ⟨87,3193857237755775,132,1498⟩ else ⟨0,0,0,0⟩)))
  | 11 => (if pw then (if pd then (if u5 then (if smax == 38 then ⟨1089,2269071537475924,38,593⟩ else ⟨0,0,0,0⟩) else (if smax == 38 then ⟨1074,2713027104492711,42,849⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 38 then ⟨1094,2223653295817861,51,593⟩ else ⟨0,0,0,0⟩) else (if smax == 38 then ⟨1079,2491386621600439,58,849⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 38 then ⟨1099,3075727957818895,38,1041⟩ else ⟨0,0,0,0⟩) else (if smax == 38 then ⟨1084,3415640131794118,42,1297⟩ else ⟨0,0,0,0⟩)) else (if smax == 38 then ⟨82,2693596675940777,132,1498⟩ else ⟨0,0,0,0⟩)))
  | 12 => (if pw then (if pd then (if u5 then (if smax == 38 then ⟨799,3129741914392995,38,593⟩ else ⟨0,0,0,0⟩) else (if smax == 38 then ⟨784,3573699077883902,42,849⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 38 then ⟨804,3084323672734933,51,593⟩ else ⟨0,0,0,0⟩) else (if smax == 38 then ⟨789,3352057004958511,58,849⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 38 then ⟨809,3936398334735967,38,1041⟩ else ⟨0,0,0,0⟩) else (if smax == 38 then ⟨794,4276312105185310,42,1297⟩ else ⟨0,0,0,0⟩)) else (if smax == 38 then ⟨77,3554265807683729,132,1498⟩ else ⟨0,0,0,0⟩)))
  | 13 => (if pw then (if pd then (if u5 then (if smax == 38 then ⟨769,2209807031452378,38,593⟩ else ⟨0,0,0,0⟩) else (if smax == 38 then ⟨754,2653762598469165,42,849⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 38 then ⟨774,2164388789794316,51,593⟩ else ⟨0,0,0,0⟩) else (if smax == 38 then ⟨759,2432122115576893,58,849⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 38 then ⟨779,3016463451795350,38,1041⟩ else ⟨0,0,0,0⟩) else (if smax == 38 then ⟨764,3356375625770572,42,1297⟩ else ⟨0,0,0,0⟩)) else (if smax == 38 then ⟨72,2634332169917232,132,1498⟩ else ⟨0,0,0,0⟩)))
  | 14 => (if pw then (if pd then (if u5 then (if smax == 38 then ⟨514,2363647813593307,38,593⟩ else ⟨0,0,0,0⟩) else (if smax == 38 then ⟨499,2807603940742754,42,849⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 38 then ⟨519,2318229571935244,51,593⟩ else ⟨0,0,0,0⟩) else (if smax == 38 then ⟨504,2585962900121322,58,849⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 38 then ⟨524,3170304233936278,38,1041⟩ else ⟨0,0,0,0⟩) else (if smax == 38 then ⟨509,3510216968044161,42,1297⟩ else ⟨0,0,0,0⟩)) else (if smax == 38 then ⟨67,2788172487413540,132,1498⟩ else ⟨0,0,0,0⟩)))
  | 15 => (if pw then (if pd then (if u5 then (if smax == 38 then ⟨364,2185266363332553,38,593⟩ else ⟨0,0,0,0⟩) else (if smax == 38 then ⟨349,2629221930349340,42,849⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 38 then ⟨369,2139848121674491,51,593⟩ else ⟨0,0,0,0⟩) else (if smax == 38 then ⟨354,2407581447457068,58,849⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 38 then ⟨374,2991922783675525,38,1041⟩ else ⟨0,0,0,0⟩) else (if smax == 38 then ⟨359,3331834957650747,42,1297⟩ else ⟨0,0,0,0⟩)) else (if smax == 38 then ⟨62,2609791501797407,132,1498⟩ else ⟨0,0,0,0⟩)))
  | 16 => (if p4 then (if pw then (if pd then (if u5 then (if smax == 34 then ⟨1069,16791678188511840,38,566⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨1039,17090231377610740,42,817⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 34 then ⟨1064,16754689792488333,51,566⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨1034,16892800930181880,55,817⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 34 then ⟨1059,17021508756941354,38,1020⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨1029,17200031252153295,42,1065⟩ else ⟨0,0,0,0⟩)) else (if smax == 34 then ⟨1024,16763693928780129,55,1065⟩ else ⟨0,0,0,0⟩))) else (if pw then (if pd then (if u5 then (if smax == 34 then ⟨1054,17782709285231393,38,566⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨1019,18127355284530700,42,817⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 34 then ⟨1049,17745720889207887,51,566⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨1014,17927500699519671,58,817⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 34 then ⟨1044,18180171940056966,38,1020⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨1009,18401773071996385,42,1065⟩ else ⟨0,0,0,0⟩)) else (if smax == 34 then ⟨57,17933042486788361,91,1065⟩ else ⟨0,0,0,0⟩))))
  | 17 => (if p4 then (if pw then (if pd then (if u5 then (if smax == 34 then ⟨979,2258482997222703,38,566⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨944,2557020038073284,42,817⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 34 then ⟨984,2221494601199197,51,566⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨949,2359605681497343,55,817⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 34 then ⟨989,2488313565652217,38,1020⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨954,2666819912615838,42,1065⟩ else ⟨0,0,0,0⟩)) else (if smax == 34 then ⟨959,2230509652828219,55,1065⟩ else ⟨0,0,0,0⟩))) else (if pw then (if pd then (if u5 then (if smax == 34 then ⟨994,2841931753146670,38,566⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨964,3186561604197657,42,817⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 34 then ⟨999,2804943357123164,51,566⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨969,2986723110039548,58,817⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 34 then ⟨1004,3239394407972242,38,1020⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨974,3460979391663341,42,1065⟩ else ⟨0,0,0,0⟩)) else (if smax == 34 then ⟨52,2992275870040864,91,1065⟩ else ⟨0,0,0,0⟩))))
  | 18 => (if p4 then (if pw then (if pd then (if u5 then (if smax == 34 then ⟨914,2479229650780644,38,566⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨879,2777767229650005,42,817⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 34 then ⟨919,2442241254757138,51,566⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨884,2580352337205785,55,817⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 34 then ⟨924,2709060219210159,38,1020⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨889,2887567104192559,42,1065⟩ else ⟨0,0,0,0⟩)) else (if smax == 34 then ⟨894,2451255890651500,55,1065⟩ else ⟨0,0,0,0⟩))) else (if pw then (if pd then (if u5 then (if smax == 34 then ⟨929,3210118410444282,38,566⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨899,3554748799514048,42,817⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 34 then ⟨934,3173130014420776,51,566⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨904,3354909769487660,58,817⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 34 then ⟨939,3607581065269854,38,1020⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨909,3829166586979733,42,1065⟩ else ⟨0,0,0,0⟩)) else (if smax == 34 then ⟨47,3360462111603815,91,1065⟩ else ⟨0,0,0,0⟩))))
  | 19 => (if p4 then (if pw then (if pd then (if u5 then (if smax == 34 then ⟨849,1884297855287041,38,566⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨814,2182834896137621,42,817⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 34 then ⟨854,1847309459263534,51,566⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨819,1985420539561681,55,817⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 34 then ⟨859,2114128423716555,38,1020⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨824,2292634770680176,42,1065⟩ else ⟨0,0,0,0⟩)) else (if smax == 34 then ⟨829,1856324510892556,55,1065⟩ else ⟨0,0,0,0⟩))) else (if pw then (if pd then (if u5 then (if smax == 34 then ⟨864,2049391584762902,38,566⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨834,2394021435813889,42,817⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 34 then ⟨869,2012403188739396,51,566⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨839,2194182941655780,58,817⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 34 then ⟨874,2446854239588474,38,1020⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨844,2668439223279573,42,1065⟩ else ⟨0,0,0,0⟩)) else (if smax == 34 then ⟨42,2199735701657096,91,1065⟩ else ⟨0,0,0,0⟩))))
  | 20 => (if p4 then (if pw then (if pd then (if u5 then (if smax == 34 then ⟨724,2874037920835086,38,566⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨689,3172576488855226,42,817⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 34 then ⟨729,2837049524811579,51,566⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨694,2975160610872726,55,817⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 34 then ⟨734,3103868489264600,38,1020⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨699,3282376363397781,42,1065⟩ else ⟨0,0,0,0⟩)) else (if smax == 34 then ⟨704,2846063462337441,55,1065⟩ else ⟨0,0,0,0⟩))) else (if pw then (if pd then (if u5 then (if smax == 34 then ⟨739,3862644903072973,38,566⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨709,4207276281293520,42,817⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 34 then ⟨744,3825656507049467,51,566⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨714,4007436265728851,58,817⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 34 then ⟨749,4260107557898545,38,1020⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨719,4481694068759204,42,1065⟩ else ⟨0,0,0,0⟩)) else (if smax == 34 then ⟨37,4012987905864007,91,1065⟩ else ⟨0,0,0,0⟩))))
  | 21 => (if p4 then (if pw then (if pd then (if u5 then (if smax == 34 then ⟨659,1783475232136317,38,566⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨624,2082012272986897,42,817⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 34 then ⟨664,1746486836112811,51,566⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨629,1884597916410957,55,817⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 34 then ⟨669,2013305800565831,38,1020⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨634,2191812147529452,42,1065⟩ else ⟨0,0,0,0⟩)) else (if smax == 34 then ⟨639,1755501887741833,55,1065⟩ else ⟨0,0,0,0⟩))) else (if pw then (if pd then (if u5 then (if smax == 34 then ⟨674,1837392385496158,38,566⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨644,2182022236547145,42,817⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 34 then ⟨679,1800403989472652,51,566⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨649,1982183742389036,58,817⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 34 then ⟨684,2234855040321730,38,1020⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨654,2456440024012829,42,1065⟩ else ⟨0,0,0,0⟩)) else (if smax == 34 then ⟨32,1987736502390352,91,1065⟩ else ⟨0,0,0,0⟩))))
  | 22 => (if p4 then (if pw then (if pd then (if u5 then (if smax == 34 then ⟨469,1927442303071319,38,566⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨434,2225979881940679,42,817⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 34 then ⟨474,1890453907047812,51,566⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨439,2028564989496459,55,817⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 34 then ⟨479,2157272871500833,38,1020⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨444,2335779756483234,42,1065⟩ else ⟨0,0,0,0⟩)) else (if smax == 34 then ⟨449,1899468542942174,55,1065⟩ else ⟨0,0,0,0⟩))) else (if pw then (if pd then (if u5 then (if smax == 34 then ⟨484,1981292932092976,38,566⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨454,2325923321162743,42,817⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 34 then ⟨489,1944304536069470,51,566⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨459,2126084291136354,58,817⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 34 then ⟨494,2378755586918549,38,1020⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨464,2600341108628428,42,1065⟩ else ⟨0,0,0,0⟩)) else (if smax == 34 then ⟨27,2131636633252510,91,1065⟩ else ⟨0,0,0,0⟩))))
  | 23 => (if p4 then (if pw then (if pd then (if u5 then (if smax == 34 then ⟨319,1763400657477400,38,566⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨279,2061937698327980,42,817⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 34 then ⟨324,1726412261453893,51,566⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨284,1864523341752040,55,817⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 34 then ⟨329,1993231225906914,38,1020⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨289,2171737572870535,42,1065⟩ else ⟨0,0,0,0⟩)) else (if smax == 34 then ⟨294,1735427313082915,55,1065⟩ else ⟨0,0,0,0⟩))) else (if pw then (if pd then (if u5 then (if smax == 34 then ⟨334,1817317810837241,38,566⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨299,2161947661888227,42,817⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 34 then ⟨339,1780329414813735,51,566⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨304,1962109167730119,58,817⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 34 then ⟨344,2214780465662813,38,1020⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨309,2436365449353912,42,1065⟩ else ⟨0,0,0,0⟩)) else (if smax == 34 then ⟨314,1967661927731435,91,1065⟩ else ⟨0,0,0,0⟩))))
  | 24 => (if pw then (if pd then (if u5 then (if smax == 42 then ⟨604,8666595976040360,38,621⟩ else ⟨0,0,0,0⟩) else (if smax == 42 then ⟨569,9056052793327296,42,881⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 42 then ⟨599,8612108788065280,51,621⟩ else ⟨0,0,0,0⟩) else (if smax == 42 then ⟨564,8811868381706173,58,881⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 42 then ⟨594,9126458047164620,38,1061⟩ else ⟨0,0,0,0⟩) else (if smax == 42 then ⟨559,9384415578257388,42,1163⟩ else ⟨0,0,0,0⟩)) else (if smax == 42 then ⟨22,8789498145611080,91,1163⟩ else ⟨0,0,0,0⟩)))
  | 25 => (if pw then (if pd then (if u5 then (if smax == 42 then ⟨544,2564389090749922,38,621⟩ else ⟨0,0,0,0⟩) else (if smax == 42 then ⟨529,2953839111375999,42,881⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 42 then ⟨549,2509901902774843,51,621⟩ else ⟨0,0,0,0⟩) else (if smax == 42 then ⟨534,2709661471923436,58,881⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 42 then ⟨554,3024251161874182,38,1061⟩ else ⟨0,0,0,0⟩) else (if smax == 42 then ⟨539,3282201896306091,42,1163⟩ else ⟨0,0,0,0⟩)) else (if smax == 42 then ⟨17,2687295995172079,91,1163⟩ else ⟨0,0,0,0⟩)))
  | 26 => (if pw then (if pd then (if u5 then (if smax == 42 then ⟨419,2788330501012657,38,621⟩ else ⟨0,0,0,0⟩) else (if smax == 42 then ⟨404,3177781103885273,42,881⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 42 then ⟨424,2733843313037577,51,621⟩ else ⟨0,0,0,0⟩) else (if smax == 42 then ⟨409,2933602884842670,58,881⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 42 then ⟨429,3248192572136917,38,1061⟩ else ⟨0,0,0,0⟩) else (if smax == 42 then ⟨414,3506143888815365,42,1163⟩ else ⟨0,0,0,0⟩)) else (if smax == 42 then ⟨12,2911236891880233,91,1163⟩ else ⟨0,0,0,0⟩)))
  | 27 => (if pw then (if pd then (if u5 then (if smax == 42 then ⟨264,2228466194698090,38,621⟩ else ⟨0,0,0,0⟩) else (if smax == 42 then ⟨244,2617916215324167,42,881⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 42 then ⟨269,2173979006723011,51,621⟩ else ⟨0,0,0,0⟩) else (if smax == 42 then ⟨249,2373738575871604,58,881⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 42 then ⟨274,2688328265822350,38,1061⟩ else ⟨0,0,0,0⟩) else (if smax == 42 then ⟨254,2946279000254259,42,1163⟩ else ⟨0,0,0,0⟩)) else (if smax == 42 then ⟨259,2351373099120246,91,1163⟩ else ⟨0,0,0,0⟩)))
  | 28 => (if pw then (if pd then (if u5 then (if smax == 42 then ⟨179,3187427137736522,38,621⟩ else ⟨0,0,0,0⟩) else (if smax == 42 then ⟨389,3576878824141279,42,881⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 42 then ⟨399,3132939949761443,51,621⟩ else ⟨0,0,0,0⟩) else (if smax == 42 then ⟨384,3332699526029036,58,881⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 42 then ⟨394,3647289208860783,38,1061⟩ else ⟨0,0,0,0⟩) else (if smax == 42 then ⟨379,3905241609071371,42,1163⟩ else ⟨0,0,0,0⟩)) else (if smax == 42 then ⟨7,3310332665913599,91,1163⟩ else ⟨0,0,0,0⟩)))
  | 29 => (if pw then (if pd then (if u5 then (if smax == 42 then ⟨174,2165755131000913,38,621⟩ else ⟨0,0,0,0⟩) else (if smax == 42 then ⟨204,2555205151626990,42,881⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 42 then ⟨229,2111267943025834,51,621⟩ else ⟨0,0,0,0⟩) else (if smax == 42 then ⟨209,2311027512174427,58,881⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 42 then ⟨239,2625617202125174,38,1061⟩ else ⟨0,0,0,0⟩) else (if smax == 42 then ⟨214,2883567936557082,42,1163⟩ else ⟨0,0,0,0⟩)) else (if smax == 42 then ⟨219,2288662035423070,91,1163⟩ else ⟨0,0,0,0⟩)))
  | 30 => (if pw then (if pd then (if u5 then (if smax == 43 then ⟨169,2379788093925629,38,628⟩ else ⟨0,0,0,0⟩) else (if smax == 43 then ⟨199,2774858147639895,42,889⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 43 then ⟨234,2322933811473464,51,628⟩ else ⟨0,0,0,0⟩) else (if smax == 43 then ⟨194,2524930767760034,58,889⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 43 then ⟨224,2847450083167131,38,1067⟩ else ⟨0,0,0,0⟩) else (if smax == 43 then ⟨189,3109964049477524,42,1175⟩ else ⟨0,0,0,0⟩)) else (if smax == 43 then ⟨184,2498524940699774,91,1175⟩ else ⟨0,0,0,0⟩)))
  | _ => ⟨0,0,0,0⟩

private def heavyLookupA5 (amask : ℕ) (p4 pw pd u5 : Bool) (smax : ℕ) : HeavyRec :=
  match amask with
  | 1 => (if p4 then (if pw then (if pd then (if u5 then (if smax == 27 then ⟨1605,2810528814112106,43,518⟩ else ⟨0,0,0,0⟩) else (if smax == 27 then ⟨1575,3283294212226916,48,762⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 27 then ⟨1610,2791768155846561,58,518⟩ else ⟨0,0,0,0⟩) else (if smax == 27 then ⟨1580,3095809452840931,63,762⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 27 then ⟨1615,3683867661078107,43,984⟩ else ⟨0,0,0,0⟩) else (if smax == 27 then ⟨1585,4045667287133952,48,1234⟩ else ⟨0,0,0,0⟩)) else ⟨0,0,0,0⟩)) else (if pw then (if pd then (if u5 then (if smax == 27 then ⟨1620,6982400426428721,43,518⟩ else ⟨0,0,0,0⟩) else (if smax == 27 then ⟨1590,8788860453913835,48,762⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 27 then ⟨1625,6963639768163175,58,518⟩ else ⟨0,0,0,0⟩) else (if smax == 27 then ⟨1595,8599098802778304,66,762⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 27 then ⟨1630,14376554448981293,43,984⟩ else ⟨0,0,0,0⟩) else (if smax == 27 then ⟨1600,16460262412595924,48,1234⟩ else ⟨0,0,0,0⟩)) else ⟨0,0,0,0⟩)))
  | 2 => (if p4 then (if pw then (if pd then (if u5 then (if smax == 27 then ⟨1545,2548935444970194,43,518⟩ else ⟨0,0,0,0⟩) else (if smax == 27 then ⟨1515,3021701429917194,48,762⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 27 then ⟨1550,2530174786704649,58,518⟩ else ⟨0,0,0,0⟩) else (if smax == 27 then ⟨1520,2834216085406769,63,762⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 27 then ⟨1555,3422274291936195,43,984⟩ else ⟨0,0,0,0⟩) else (if smax == 27 then ⟨1525,3784074504824230,48,1234⟩ else ⟨0,0,0,0⟩)) else ⟨0,0,0,0⟩)) else (if pw then (if pd then (if u5 then (if smax == 27 then ⟨1560,3523410595686909,43,518⟩ else ⟨0,0,0,0⟩) else (if smax == 27 then ⟨1530,4370359823784479,48,762⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 27 then ⟨1565,3504649937421363,58,518⟩ else ⟨0,0,0,0⟩) else (if smax == 27 then ⟨1535,4180597587524509,66,762⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 27 then ⟨1570,6204387742232148,43,984⟩ else ⟨0,0,0,0⟩) else (if smax == 27 then ⟨1540,7038948338659902,48,1234⟩ else ⟨0,0,0,0⟩)) else ⟨0,0,0,0⟩)))
  | 3 => (if p4 then (if pw then (if pd then (if u5 then (if smax == 27 then ⟨1485,2414832014518360,43,518⟩ else ⟨0,0,0,0⟩) else (if smax == 27 then ⟨1455,2887597412633170,48,762⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 27 then ⟨1490,2396071356252814,58,518⟩ else ⟨0,0,0,0⟩) else (if smax == 27 then ⟨1460,2700112653247185,63,762⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 27 then ⟨1495,3288170861484361,43,984⟩ else ⟨0,0,0,0⟩) else (if smax == 27 then ⟨1465,3649970487540206,48,1234⟩ else ⟨0,0,0,0⟩)) else ⟨0,0,0,0⟩)) else (if pw then (if pd then (if u5 then (if smax == 27 then ⟨1500,3389309435391260,43,518⟩ else ⟨0,0,0,0⟩) else (if smax == 27 then ⟨1470,4236258076656640,48,762⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 27 then ⟨1505,3370548777125714,58,518⟩ else ⟨0,0,0,0⟩) else (if smax == 27 then ⟨1475,4046496425521110,66,762⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 27 then ⟨1510,6070286581936499,43,984⟩ else ⟨0,0,0,0⟩) else (if smax == 27 then ⟨1480,6904846591532063,48,1234⟩ else ⟨0,0,0,0⟩)) else ⟨0,0,0,0⟩)))
  | 4 => (if p4 then (if pw then (if pd then (if u5 then (if smax == 27 then ⟨1425,2645012698615210,43,518⟩ else ⟨0,0,0,0⟩) else (if smax == 27 then ⟨1390,3100719508911913,48,762⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 27 then ⟨1430,2626252040349664,58,518⟩ else ⟨0,0,0,0⟩) else (if smax == 27 then ⟨1395,2913233113695648,63,762⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 27 then ⟨1435,3446804055384639,43,984⟩ else ⟨0,0,0,0⟩) else (if smax == 27 then ⟨1400,3787148320481807,48,1234⟩ else ⟨0,0,0,0⟩)) else (if smax == 27 then ⟨1405,3032458714862838,63,1922⟩ else ⟨0,0,0,0⟩))) else (if pw then (if pd then (if u5 then (if smax == 27 then ⟨1440,2792866417845822,43,518⟩ else ⟨0,0,0,0⟩) else (if smax == 27 then ⟨1410,3354179343964615,48,762⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 27 then ⟨1445,2774105759580276,58,518⟩ else ⟨0,0,0,0⟩) else (if smax == 27 then ⟨1415,3164416056998804,66,762⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 27 then ⟨1450,4070794390799251,43,984⟩ else ⟨0,0,0,0⟩) else (if smax == 27 then ⟨1420,4533497786312419,48,1234⟩ else ⟨0,0,0,0⟩)) else (if smax == 27 then ⟨118,3686799434582810,189,1922⟩ else ⟨0,0,0,0⟩))))
  | 5 => (if p4 then (if pw then (if pd then (if u5 then (if smax == 27 then ⟨1360,2193847510264156,43,518⟩ else ⟨0,0,0,0⟩) else (if smax == 27 then ⟨1325,2649552680154080,48,762⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 27 then ⟨1365,2175086851998611,58,518⟩ else ⟨0,0,0,0⟩) else (if smax == 27 then ⟨1330,2462067920768095,63,762⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 27 then ⟨1370,2995638867033586,43,984⟩ else ⟨0,0,0,0⟩) else (if smax == 27 then ⟨1335,3335981491723974,48,1234⟩ else ⟨0,0,0,0⟩)) else (if smax == 27 then ⟨1340,2581294411240765,63,1922⟩ else ⟨0,0,0,0⟩))) else (if pw then (if pd then (if u5 then (if smax == 27 then ⟨1375,2341701229494768,43,518⟩ else ⟨0,0,0,0⟩) else (if smax == 27 then ⟨1345,2903012515206782,48,762⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 27 then ⟨1380,2322940571229223,58,518⟩ else ⟨0,0,0,0⟩) else (if smax == 27 then ⟨1350,2713250864071251,66,762⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 27 then ⟨1385,3619629202448198,43,984⟩ else ⟨0,0,0,0⟩) else (if smax == 27 then ⟨1355,4082330957554586,48,1234⟩ else ⟨0,0,0,0⟩)) else (if smax == 27 then ⟨113,3235635130960737,189,1922⟩ else ⟨0,0,0,0⟩))))
  | 6 => (if p4 then (if pw then (if pd then (if u5 then (if smax == 27 then ⟨1295,2336230046997898,43,518⟩ else ⟨0,0,0,0⟩) else (if smax == 27 then ⟨1260,2791935803720011,48,762⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 27 then ⟨1300,2317469388732352,58,518⟩ else ⟨0,0,0,0⟩) else (if smax == 27 then ⟨1265,2604450459209586,63,762⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 27 then ⟨1305,3138021403767327,43,984⟩ else ⟨0,0,0,0⟩) else (if smax == 27 then ⟨1270,3478364615289905,48,1234⟩ else ⟨0,0,0,0⟩)) else (if smax == 27 then ⟨1275,2723676617832276,63,1922⟩ else ⟨0,0,0,0⟩))) else (if pw then (if pd then (if u5 then (if smax == 27 then ⟨1310,2484083766228510,43,518⟩ else ⟨0,0,0,0⟩) else (if smax == 27 then ⟨1280,3045395638772713,48,762⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 27 then ⟨1315,2465323107962964,58,518⟩ else ⟨0,0,0,0⟩) else (if smax == 27 then ⟨1285,2855633402512742,66,762⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 27 then ⟨1320,3762011739181939,43,984⟩ else ⟨0,0,0,0⟩) else (if smax == 27 then ⟨1290,4224714081120517,48,1234⟩ else ⟨0,0,0,0⟩)) else (if smax == 27 then ⟨108,3378017337552248,189,1922⟩ else ⟨0,0,0,0⟩))))
  | 7 => (if p4 then (if pw then (if pd then (if u5 then (if smax == 27 then ⟨1230,2172991505189715,43,518⟩ else ⟨0,0,0,0⟩) else (if smax == 27 then ⟨1195,2628696675079639,48,762⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 27 then ⟨1235,2154230846924169,58,518⟩ else ⟨0,0,0,0⟩) else (if smax == 27 then ⟨1200,2441211915693654,63,762⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 27 then ⟨1240,2974782861959144,43,984⟩ else ⟨0,0,0,0⟩) else (if smax == 27 then ⟨1205,3315125486649532,48,1234⟩ else ⟨0,0,0,0⟩)) else (if smax == 27 then ⟨1210,2560438406166323,63,1922⟩ else ⟨0,0,0,0⟩))) else (if pw then (if pd then (if u5 then (if smax == 27 then ⟨1245,2320845224420327,43,518⟩ else ⟨0,0,0,0⟩) else (if smax == 27 then ⟨1215,2882156510132340,48,762⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 27 then ⟨1250,2302084566154781,58,518⟩ else ⟨0,0,0,0⟩) else (if smax == 27 then ⟨1220,2692394858996810,66,762⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 27 then ⟨1255,3598773197373756,43,984⟩ else ⟨0,0,0,0⟩) else (if smax == 27 then ⟨1225,4061474952480144,48,1234⟩ else ⟨0,0,0,0⟩)) else (if smax == 27 then ⟨103,3214779125886295,189,1922⟩ else ⟨0,0,0,0⟩))))
  | 8 => (if pw then (if pd then (if u5 then (if smax == 29 then ⟨1180,5333579514008230,43,531⟩ else ⟨0,0,0,0⟩) else (if smax == 29 then ⟨1165,5810638779504258,48,778⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 29 then ⟨1185,5311395600955808,58,531⟩ else ⟨0,0,0,0⟩) else (if smax == 29 then ⟨1170,5609847574293269,66,778⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 29 then ⟨1190,6154494815279594,43,994⟩ else ⟨0,0,0,0⟩) else (if smax == 29 then ⟨1175,6501144948030441,48,1246⟩ else ⟨0,0,0,0⟩)) else (if smax == 29 then ⟨98,5872945246637507,149,1341⟩ else ⟨0,0,0,0⟩)))
  | 9 => (if pw then (if pd then (if u5 then (if smax == 29 then ⟨1150,2382617421292870,43,531⟩ else ⟨0,0,0,0⟩) else (if smax == 29 then ⟨1135,2859670188057448,48,778⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 29 then ⟨1155,2360433508240448,58,531⟩ else ⟨0,0,0,0⟩) else (if smax == 29 then ⟨1140,2658885464666559,66,778⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 29 then ⟨1160,3203532722564234,43,994⟩ else ⟨0,0,0,0⟩) else (if smax == 29 then ⟨1145,3550176356583631,48,1246⟩ else ⟨0,0,0,0⟩)) else (if smax == 29 then ⟨93,2921986423224329,149,1341⟩ else ⟨0,0,0,0⟩)))
  | 10 => (if pw then (if pd then (if u5 then (if smax == 29 then ⟨1120,2570604337468366,43,531⟩ else ⟨0,0,0,0⟩) else (if smax == 29 then ⟨1105,3047657702122073,48,778⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 29 then ⟨1125,2548420424415943,58,531⟩ else ⟨0,0,0,0⟩) else (if smax == 29 then ⟨1110,2846872382676305,66,778⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 29 then ⟨1130,3391519638739729,43,994⟩ else ⟨0,0,0,0⟩) else (if smax == 29 then ⟨1115,3738163870648257,48,1246⟩ else ⟨0,0,0,0⟩)) else (if smax == 29 then ⟨88,3109972984802614,149,1341⟩ else ⟨0,0,0,0⟩)))
  | 11 => (if pw then (if pd then (if u5 then (if smax == 29 then ⟨1090,2122916215502666,43,531⟩ else ⟨0,0,0,0⟩) else (if smax == 29 then ⟨1075,2599968982267244,48,778⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 29 then ⟨1095,2100732302450244,58,531⟩ else ⟨0,0,0,0⟩) else (if smax == 29 then ⟨1080,2399184258876356,66,778⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 29 then ⟨1100,2943831516774030,43,994⟩ else ⟨0,0,0,0⟩) else (if smax == 29 then ⟨1085,3290475150793427,48,1246⟩ else ⟨0,0,0,0⟩)) else (if smax == 29 then ⟨83,2662285217434125,149,1341⟩ else ⟨0,0,0,0⟩)))
  | 12 => (if pw then (if pd then (if u5 then (if smax == 29 then ⟨800,2900262242936008,43,531⟩ else ⟨0,0,0,0⟩) else (if smax == 29 then ⟨785,3377316684759646,48,778⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 29 then ⟨805,2878078329883586,58,531⟩ else ⟨0,0,0,0⟩) else (if smax == 29 then ⟨790,3176530291225197,66,778⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 29 then ⟨810,3721177544207371,43,994⟩ else ⟨0,0,0,0⟩) else (if smax == 29 then ⟨795,4067822853285829,48,1246⟩ else ⟨0,0,0,0⟩)) else (if smax == 29 then ⟨78,3439630294603007,149,1341⟩ else ⟨0,0,0,0⟩)))
  | 13 => (if pw then (if pd then (if u5 then (if smax == 29 then ⟨770,2072084114319939,43,531⟩ else ⟨0,0,0,0⟩) else (if smax == 29 then ⟨755,2549136881084517,48,778⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 29 then ⟨775,2049900201267517,58,531⟩ else ⟨0,0,0,0⟩) else (if smax == 29 then ⟨760,2348352157693628,66,778⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 29 then ⟨780,2892999415591302,43,994⟩ else ⟨0,0,0,0⟩) else (if smax == 29 then ⟨765,3239643049610700,48,1246⟩ else ⟨0,0,0,0⟩)) else (if smax == 29 then ⟨73,2611453116251398,149,1341⟩ else ⟨0,0,0,0⟩)))
  | 14 => (if pw then (if pd then (if u5 then (if smax == 29 then ⟨515,2222106689642517,43,531⟩ else ⟨0,0,0,0⟩) else (if smax == 29 then ⟨500,2699160054296224,48,778⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 29 then ⟨520,2199922776590094,58,531⟩ else ⟨0,0,0,0⟩) else (if smax == 29 then ⟨505,2498374734850456,66,778⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 29 then ⟨525,3043021990913880,43,994⟩ else ⟨0,0,0,0⟩) else (if smax == 29 then ⟨510,3389666222822408,48,1246⟩ else ⟨0,0,0,0⟩)) else (if smax == 29 then ⟨68,2761475336976765,149,1341⟩ else ⟨0,0,0,0⟩)))
  | 15 => (if pw then (if pd then (if u5 then (if smax == 29 then ⟨365,2049862798820816,43,531⟩ else ⟨0,0,0,0⟩) else (if smax == 29 then ⟨350,2526915565585394,48,778⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 29 then ⟨370,2027678885768394,58,531⟩ else ⟨0,0,0,0⟩) else (if smax == 29 then ⟨355,2326130842194505,66,778⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 29 then ⟨375,2870778100092180,43,994⟩ else ⟨0,0,0,0⟩) else (if smax == 29 then ⟨360,3217421734111577,48,1246⟩ else ⟨0,0,0,0⟩)) else (if smax == 29 then ⟨63,2589231800752275,149,1341⟩ else ⟨0,0,0,0⟩)))
  | 16 => (if p4 then (if pw then (if pd then (if u5 then (if smax == 27 then ⟨1070,16461320934791015,43,518⟩ else ⟨0,0,0,0⟩) else (if smax == 27 then ⟨1040,16807177290904464,48,762⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 27 then ⟨1065,16442560276525469,58,518⟩ else ⟨0,0,0,0⟩) else (if smax == 27 then ⟨1035,16619675494352339,63,762⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 27 then ⟨1060,16737628744448210,43,979⟩ else ⟨0,0,0,0⟩) else (if smax == 27 then ⟨1030,16935830270344053,48,979⟩ else ⟨0,0,0,0⟩)) else (if smax == 27 then ⟨1025,16531239958701276,63,979⟩ else ⟨0,0,0,0⟩))) else (if pw then (if pd then (if u5 then (if smax == 27 then ⟨1055,17493740629511337,43,518⟩ else ⟨0,0,0,0⟩) else (if smax == 27 then ⟨1020,17881641089713433,48,762⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 27 then ⟨1050,17474979971245791,58,518⟩ else ⟨0,0,0,0⟩) else (if smax == 27 then ⟨1015,17691862401411762,66,762⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 27 then ⟨1045,17921110766772925,43,979⟩ else ⟨0,0,0,0⟩) else (if smax == 27 then ⟨1010,18158132779092244,48,979⟩ else ⟨0,0,0,0⟩)) else (if smax == 27 then ⟨58,17724351149506249,103,979⟩ else ⟨0,0,0,0⟩))))
  | 17 => (if p4 then (if pw then (if pd then (if u5 then (if smax == 27 then ⟨980,2281404589393845,43,518⟩ else ⟨0,0,0,0⟩) else (if smax == 27 then ⟨945,2627243862762454,48,762⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 27 then ⟨985,2262643931128299,58,518⟩ else ⟨0,0,0,0⟩) else (if smax == 27 then ⟨950,2439759103376469,63,762⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 27 then ⟨990,2557712399051040,43,979⟩ else ⟨0,0,0,0⟩) else (if smax == 27 then ⟨955,2755896842202043,48,979⟩ else ⟨0,0,0,0⟩)) else (if smax == 27 then ⟨960,2351332210046598,63,979⟩ else ⟨0,0,0,0⟩))) else (if pw then (if pd then (if u5 then (if smax == 27 then ⟨995,2771224222618548,43,518⟩ else ⟨0,0,0,0⟩) else (if smax == 27 then ⟨965,3159107600075804,48,762⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 27 then ⟨1000,2752463564353003,58,518⟩ else ⟨0,0,0,0⟩) else (if smax == 27 then ⟨970,2969345948940274,66,762⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 27 then ⟨1005,3198594359880137,43,979⟩ else ⟨0,0,0,0⟩) else (if smax == 27 then ⟨975,3435599289454615,48,979⟩ else ⟨0,0,0,0⟩)) else (if smax == 27 then ⟨53,3001843339355952,103,979⟩ else ⟨0,0,0,0⟩))))
  | 18 => (if p4 then (if pw then (if pd then (if u5 then (if smax == 27 then ⟨915,2512880160738543,43,518⟩ else ⟨0,0,0,0⟩) else (if smax == 27 then ⟨880,2858720020939342,48,762⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 27 then ⟨920,2494119502472997,58,518⟩ else ⟨0,0,0,0⟩) else (if smax == 27 then ⟨885,2671234676428917,63,762⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 27 then ⟨925,2789187970395738,43,979⟩ else ⟨0,0,0,0⟩) else (if smax == 27 then ⟨890,2987373000378931,48,979⟩ else ⟨0,0,0,0⟩)) else (if smax == 27 then ⟨895,2582807451249066,63,979⟩ else ⟨0,0,0,0⟩))) else (if pw then (if pd then (if u5 then (if smax == 27 then ⟨930,3129712364992765,43,518⟩ else ⟨0,0,0,0⟩) else (if smax == 27 then ⟨900,3517596329282211,48,762⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 27 then ⟨935,3110951706727219,58,518⟩ else ⟨0,0,0,0⟩) else (if smax == 27 then ⟨905,3327834093022240,66,762⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 27 then ⟨940,3557082502254353,43,979⟩ else ⟨0,0,0,0⟩) else (if smax == 27 then ⟨910,3794088018661022,48,979⟩ else ⟨0,0,0,0⟩)) else (if smax == 27 then ⟨48,3360331151587939,103,979⟩ else ⟨0,0,0,0⟩))))
  | 19 => (if p4 then (if pw then (if pd then (if u5 then (if smax == 27 then ⟨850,1885707789800098,43,518⟩ else ⟨0,0,0,0⟩) else (if smax == 27 then ⟨815,2231547063168708,48,762⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 27 then ⟨855,1866947131534553,58,518⟩ else ⟨0,0,0,0⟩) else (if smax == 27 then ⟨820,2044062303782723,63,762⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 27 then ⟨860,2162015599457293,43,979⟩ else ⟨0,0,0,0⟩) else (if smax == 27 then ⟨825,2360200042608297,48,979⟩ else ⟨0,0,0,0⟩)) else (if smax == 27 then ⟨830,1955635410452851,63,979⟩ else ⟨0,0,0,0⟩))) else (if pw then (if pd then (if u5 then (if smax == 27 then ⟨865,2018740723119923,43,518⟩ else ⟨0,0,0,0⟩) else (if smax == 27 then ⟨835,2406624100577179,48,762⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 27 then ⟨870,1999980064854377,58,518⟩ else ⟨0,0,0,0⟩) else (if smax == 27 then ⟨840,2216862449441648,66,762⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 27 then ⟨875,2446110860381511,43,979⟩ else ⟨0,0,0,0⟩) else (if smax == 27 then ⟨845,2683115789955990,48,979⟩ else ⟨0,0,0,0⟩)) else (if smax == 27 then ⟨43,2249359839857327,103,979⟩ else ⟨0,0,0,0⟩))))
  | 20 => (if p4 then (if pw then (if pd then (if u5 then (if smax == 27 then ⟨725,2920388094858210,43,518⟩ else ⟨0,0,0,0⟩) else (if smax == 27 then ⟨690,3266229008633600,48,762⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 27 then ⟨730,2901627436592665,58,518⟩ else ⟨0,0,0,0⟩) else (if smax == 27 then ⟨695,3078742613417334,63,762⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 27 then ⟨735,3196695904515405,43,979⟩ else ⟨0,0,0,0⟩) else (if smax == 27 then ⟨700,3394881988073188,48,979⟩ else ⟨0,0,0,0⟩)) else (if smax == 27 then ⟨705,2990314830781983,63,979⟩ else ⟨0,0,0,0⟩))) else (if pw then (if pd then (if u5 then (if smax == 27 then ⟨740,3756973225528651,43,518⟩ else ⟨0,0,0,0⟩) else (if smax == 27 then ⟨710,4144858243392687,48,762⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 27 then ⟨745,3738212567263105,58,518⟩ else ⟨0,0,0,0⟩) else (if smax == 27 then ⟨715,3955094956426876,66,762⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 27 then ⟨750,4184343362790239,43,979⟩ else ⟨0,0,0,0⟩) else (if smax == 27 then ⟨720,4421349932771498,48,979⟩ else ⟨0,0,0,0⟩)) else (if smax == 27 then ⟨38,3987591457537075,103,979⟩ else ⟨0,0,0,0⟩))))
  | 21 => (if p4 then (if pw then (if pd then (if u5 then (if smax == 27 then ⟨660,1771652868027793,43,518⟩ else ⟨0,0,0,0⟩) else (if smax == 27 then ⟨625,2117492141396403,48,762⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 27 then ⟨665,1752892209762248,58,518⟩ else ⟨0,0,0,0⟩) else (if smax == 27 then ⟨630,1930007382010417,63,762⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 27 then ⟨670,2047960677684988,43,979⟩ else ⟨0,0,0,0⟩) else (if smax == 27 then ⟨635,2246145120835991,48,979⟩ else ⟨0,0,0,0⟩)) else (if smax == 27 then ⟨640,1841580488680546,63,979⟩ else ⟨0,0,0,0⟩))) else (if pw then (if pd then (if u5 then (if smax == 27 then ⟨675,1819252042208724,43,518⟩ else ⟨0,0,0,0⟩) else (if smax == 27 then ⟨645,2207135419665981,48,762⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 27 then ⟨680,1800491383943179,58,518⟩ else ⟨0,0,0,0⟩) else (if smax == 27 then ⟨650,2017373768530450,66,762⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 27 then ⟨685,2246622179470313,43,979⟩ else ⟨0,0,0,0⟩) else (if smax == 27 then ⟨655,2483627109044791,48,979⟩ else ⟨0,0,0,0⟩)) else (if smax == 27 then ⟨33,2049871158946128,103,979⟩ else ⟨0,0,0,0⟩))))
  | 22 => (if p4 then (if pw then (if pd then (if u5 then (if smax == 27 then ⟨470,1914035404761534,43,518⟩ else ⟨0,0,0,0⟩) else (if smax == 27 then ⟨435,2259875264962334,48,762⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 27 then ⟨475,1895274746495989,58,518⟩ else ⟨0,0,0,0⟩) else (if smax == 27 then ⟨440,2072389920451909,63,762⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 27 then ⟨480,2190343214418729,43,979⟩ else ⟨0,0,0,0⟩) else (if smax == 27 then ⟨445,2388528244401923,48,979⟩ else ⟨0,0,0,0⟩)) else (if smax == 27 then ⟨450,1983962695272057,63,979⟩ else ⟨0,0,0,0⟩))) else (if pw then (if pd then (if u5 then (if smax == 27 then ⟨485,1961634578942465,43,518⟩ else ⟨0,0,0,0⟩) else (if smax == 27 then ⟨455,2349518543231912,48,762⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 27 then ⟨490,1942873920676920,58,518⟩ else ⟨0,0,0,0⟩) else (if smax == 27 then ⟨460,2159756306971941,66,762⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 27 then ⟨495,2389004716204054,43,979⟩ else ⟨0,0,0,0⟩) else (if smax == 27 then ⟨465,2626010232610722,48,979⟩ else ⟨0,0,0,0⟩)) else (if smax == 27 then ⟨28,2192253365537639,103,979⟩ else ⟨0,0,0,0⟩))))
  | 23 => (if p4 then (if pw then (if pd then (if u5 then (if smax == 27 then ⟨320,1750796862953352,43,518⟩ else ⟨0,0,0,0⟩) else (if smax == 27 then ⟨280,2096636136321961,48,762⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 27 then ⟨325,1732036204687806,58,518⟩ else ⟨0,0,0,0⟩) else (if smax == 27 then ⟨285,1909151376935976,63,762⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 27 then ⟨330,2027104672610547,43,979⟩ else ⟨0,0,0,0⟩) else (if smax == 27 then ⟨290,2225289115761550,48,979⟩ else ⟨0,0,0,0⟩)) else (if smax == 27 then ⟨295,1820724483606104,63,979⟩ else ⟨0,0,0,0⟩))) else (if pw then (if pd then (if u5 then (if smax == 27 then ⟨335,1798396037134283,43,518⟩ else ⟨0,0,0,0⟩) else (if smax == 27 then ⟨300,2186279414591539,48,762⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 27 then ⟨340,1779635378868737,58,518⟩ else ⟨0,0,0,0⟩) else (if smax == 27 then ⟨305,1996517763456008,66,762⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 27 then ⟨345,2225766174395871,43,979⟩ else ⟨0,0,0,0⟩) else (if smax == 27 then ⟨310,2462771103970350,48,979⟩ else ⟨0,0,0,0⟩)) else (if smax == 27 then ⟨315,2029015153871687,103,979⟩ else ⟨0,0,0,0⟩))))
  | 24 => (if pw then (if pd then (if u5 then (if smax == 32 then ⟨605,7786072647637679,43,552⟩ else ⟨0,0,0,0⟩) else (if smax == 32 then ⟨570,8207370546673449,48,801⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 32 then ⟨600,7758454274012133,58,552⟩ else ⟨0,0,0,0⟩) else (if smax == 32 then ⟨565,7989699870494366,66,801⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 32 then ⟨595,8259927386259537,43,1010⟩ else ⟨0,0,0,0⟩) else (if smax == 32 then ⟨560,8523915873212108,48,1040⟩ else ⟨0,0,0,0⟩)) else (if smax == 32 then ⟨23,8009314216723546,103,1040⟩ else ⟨0,0,0,0⟩)))
  | 25 => (if pw then (if pd then (if u5 then (if smax == 32 then ⟨545,2362228469881847,43,552⟩ else ⟨0,0,0,0⟩) else (if smax == 32 then ⟨530,2783519615237917,48,801⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 32 then ⟨550,2334610096256302,58,552⟩ else ⟨0,0,0,0⟩) else (if smax == 32 then ⟨535,2565855674077734,66,801⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 32 then ⟨555,2836083208503706,43,1010⟩ else ⟨0,0,0,0⟩) else (if smax == 32 then ⟨540,3100064941776577,48,1040⟩ else ⟨0,0,0,0⟩)) else (if smax == 32 then ⟨18,2585473646473571,103,1040⟩ else ⟨0,0,0,0⟩)))
  | 26 => (if pw then (if pd then (if u5 then (if smax == 32 then ⟨420,2566862717113110,43,552⟩ else ⟨0,0,0,0⟩) else (if smax == 32 then ⟨405,2988154476943720,48,801⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 32 then ⟨425,2539244343487564,58,552⟩ else ⟨0,0,0,0⟩) else (if smax == 32 then ⟨410,2770489923332997,66,801⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 32 then ⟨430,3040717455734968,43,1010⟩ else ⟨0,0,0,0⟩) else (if smax == 32 then ⟨415,3304699803482380,48,1040⟩ else ⟨0,0,0,0⟩)) else (if smax == 32 then ⟨13,2790107502425154,103,1040⟩ else ⟨0,0,0,0⟩)))
  | 27 => (if pw then (if pd then (if u5 then (if smax == 32 then ⟨265,2073042956815340,43,552⟩ else ⟨0,0,0,0⟩) else (if smax == 32 then ⟨245,2494334102171411,48,801⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 32 then ⟨270,2045424583189795,58,552⟩ else ⟨0,0,0,0⟩) else (if smax == 32 then ⟨250,2276670161011228,66,801⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 32 then ⟨275,2546897695437199,43,1010⟩ else ⟨0,0,0,0⟩) else (if smax == 32 then ⟨255,2810879428710070,48,1040⟩ else ⟨0,0,0,0⟩)) else (if smax == 32 then ⟨260,2296288133407064,103,1040⟩ else ⟨0,0,0,0⟩)))
  | 28 => (if pw then (if pd then (if u5 then (if smax == 32 then ⟨180,2926418068898821,43,552⟩ else ⟨0,0,0,0⟩) else (if smax == 32 then ⟨390,3347710941292372,48,801⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 32 then ⟨400,2898799695273276,58,552⟩ else ⟨0,0,0,0⟩) else (if smax == 32 then ⟨385,3130045278518709,66,801⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 32 then ⟨395,3400272807520680,43,1010⟩ else ⟨0,0,0,0⟩) else (if smax == 32 then ⟨380,3664256267831031,48,1040⟩ else ⟨0,0,0,0⟩)) else (if smax == 32 then ⟨8,3149662196922865,103,1040⟩ else ⟨0,0,0,0⟩)))
  | 29 => (if pw then (if pd then (if u5 then (if smax == 32 then ⟨175,2015927723471788,43,552⟩ else ⟨0,0,0,0⟩) else (if smax == 32 then ⟨205,2437218868827858,48,801⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 32 then ⟨230,1988309349846243,58,552⟩ else ⟨0,0,0,0⟩) else (if smax == 32 then ⟨210,2219554927667676,66,801⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 32 then ⟨240,2489782462093647,43,1010⟩ else ⟨0,0,0,0⟩) else (if smax == 32 then ⟨215,2753764195366518,48,1040⟩ else ⟨0,0,0,0⟩)) else (if smax == 32 then ⟨220,2239172900063512,103,1040⟩ else ⟨0,0,0,0⟩)))
  | 30 => (if pw then (if pd then (if u5 then (if smax == 34 then ⟨170,2287231827985509,43,566⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨200,2721913044146803,48,817⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 34 then ⟨235,2255790759238104,58,566⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨195,2492765921199405,66,817⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 34 then ⟨225,2779680410390562,43,1020⟩ else ⟨0,0,0,0⟩) else (if smax == 34 then ⟨190,3054479828363280,48,1065⟩ else ⟨0,0,0,0⟩)) else (if smax == 34 then ⟨185,2506376084155817,103,1065⟩ else ⟨0,0,0,0⟩)))
  | _ => ⟨0,0,0,0⟩

private def heavyLookupA6 (amask : ℕ) (p4 pw pd u5 : Bool) (smax : ℕ) : HeavyRec :=
  match amask with
  | 1 => (if p4 then (if pw then (if pd then (if u5 then (if smax == 17 then ⟨1606,2496235597533464,48,449⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨1576,3019396894825692,53,682⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 17 then ⟨1611,2496445139579317,65,449⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨1581,2861627491362045,70,682⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 17 then ⟨1616,3573278690121313,48,932⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨1586,3975941588642323,53,1176⟩ else ⟨0,0,0,0⟩)) else ⟨0,0,0,0⟩)) else (if pw then (if pd then (if u5 then (if smax == 17 then ⟨1621,5695562210403830,48,449⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨1591,7415360245619971,53,682⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 17 then ⟨1626,5695771752449683,65,449⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨1596,7255935713777537,74,682⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 17 then ⟨1631,12683118564631679,48,932⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨1601,14636542616981165,53,1176⟩ else ⟨0,0,0,0⟩)) else ⟨0,0,0,0⟩)))
  | 2 => (if p4 then (if pw then (if pd then (if u5 then (if smax == 17 then ⟨1546,2260617749347280,48,449⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨1516,2783779665699698,53,682⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 17 then ⟨1551,2260827291393133,65,449⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨1521,2626009644251110,70,682⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 17 then ⟨1556,3337660841935129,48,932⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨1526,3740324359516329,53,1176⟩ else ⟨0,0,0,0⟩)) else ⟨0,0,0,0⟩)) else (if pw then (if pd then (if u5 then (if smax == 17 then ⟨1561,2945332642524450,48,449⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨1531,3770124374882114,53,682⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 17 then ⟨1566,2945542184570303,65,449⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨1536,3610699225054740,74,682⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 17 then ⟨1571,5492838057005632,48,932⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨1541,6278403514109975,53,1176⟩ else ⟨0,0,0,0⟩)) else ⟨0,0,0,0⟩)))
  | 3 => (if p4 then (if pw then (if pd then (if u5 then (if smax == 17 then ⟨1486,2135651249444342,48,449⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨1456,2658812546736570,53,682⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 17 then ⟨1491,2135860791490195,65,449⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨1461,2501043143272923,70,682⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 17 then ⟨1496,3212694342032192,48,932⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨1466,3615357240553201,53,1176⟩ else ⟨0,0,0,0⟩)) else ⟨0,0,0,0⟩)) else (if pw then (if pd then (if u5 then (if smax == 17 then ⟨1501,2821782450856933,48,449⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨1471,3646573564154407,53,682⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 17 then ⟨1506,2821991992902786,65,449⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨1476,3487149032311973,74,682⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 17 then ⟨1511,5369287865338115,48,932⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨1481,6154852703382268,53,1176⟩ else ⟨0,0,0,0⟩)) else ⟨0,0,0,0⟩)))
  | 4 => (if p4 then (if pw then (if pd then (if u5 then (if smax == 17 then ⟨1426,2286139759673799,48,449⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨1391,2768418932746465,53,682⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 17 then ⟨1431,2286349301719653,65,449⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨1396,2610647830498738,70,682⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 17 then ⟨1436,3169585446585458,48,932⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨1401,3519469173610715,53,1176⟩ else ⟨0,0,0,0⟩)) else (if smax == 17 then ⟨1406,2928777981899650,70,1698⟩ else ⟨0,0,0,0⟩))) else (if pw then (if pd then (if u5 then (if smax == 17 then ⟨1441,2390230316476596,48,449⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨1411,2947143875338031,53,682⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 17 then ⟨1446,2390439858522449,65,449⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨1416,2787717644711517,74,682⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 17 then ⟨1451,3608881135533016,48,932⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨1421,4044906963556368,53,1176⟩ else ⟨0,0,0,0⟩)) else (if smax == 17 then ⟨119,3389440657203474,212,1698⟩ else ⟨0,0,0,0⟩))))
  | 5 => (if p4 then (if pw then (if pd then (if u5 then (if smax == 17 then ⟨1361,1870295700726695,48,449⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨1326,2352573172133780,53,682⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 17 then ⟨1366,1870505242772548,65,449⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨1331,2194803768670133,70,682⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 17 then ⟨1371,2753741387638353,48,932⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨1336,3103623412998030,53,1176⟩ else ⟨0,0,0,0⟩)) else (if smax == 17 then ⟨1341,2512934480004125,70,1698⟩ else ⟨0,0,0,0⟩))) else (if pw then (if pd then (if u5 then (if smax == 17 then ⟨1376,1974386257529491,48,449⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨1346,2531298114725346,53,682⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 17 then ⟨1381,1974595799575344,65,449⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨1351,2371873582882912,74,682⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 17 then ⟨1386,3193037076585911,48,932⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨1356,3629061202943683,53,1176⟩ else ⟨0,0,0,0⟩)) else (if smax == 17 then ⟨114,2973597155307950,212,1698⟩ else ⟨0,0,0,0⟩))))
  | 6 => (if p4 then (if pw then (if pd then (if u5 then (if smax == 17 then ⟨1296,2004541661732424,48,449⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨1261,2486819752199700,53,682⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 17 then ⟨1301,2004751203778278,65,449⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨1266,2329049730751112,70,682⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 17 then ⟨1306,2887987348644083,48,932⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨1271,3237869993063950,53,1176⟩ else ⟨0,0,0,0⟩)) else (if smax == 17 then ⟨1276,2647180233142525,70,1698⟩ else ⟨0,0,0,0⟩))) else (if pw then (if pd then (if u5 then (if smax == 17 then ⟨1311,2108632218535221,48,449⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨1281,2665544694791266,53,682⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 17 then ⟨1316,2108841760581074,65,449⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨1286,2506119544963892,74,682⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 17 then ⟨1321,3327283037591641,48,932⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨1291,3763307783009603,53,1176⟩ else ⟨0,0,0,0⟩)) else (if smax == 17 then ⟨109,3107842908446349,212,1698⟩ else ⟨0,0,0,0⟩))))
  | 7 => (if p4 then (if pw then (if pd then (if u5 then (if smax == 17 then ⟨1231,1858102699567674,48,449⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨1196,2340380170974759,53,682⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 17 then ⟨1236,1858312241613527,65,449⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨1201,2182610767511112,70,682⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 17 then ⟨1241,2741548386479333,48,932⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨1206,3091430411839010,53,1176⟩ else ⟨0,0,0,0⟩)) else (if smax == 17 then ⟨1211,2500741478845104,70,1698⟩ else ⟨0,0,0,0⟩))) else (if pw then (if pd then (if u5 then (if smax == 17 then ⟨1246,1962193256370470,48,449⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨1216,2519105113566326,53,682⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 17 then ⟨1251,1962402798416324,65,449⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨1221,2359680581723892,74,682⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 17 then ⟨1256,3180844075426891,48,932⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨1226,3616868201784663,53,1176⟩ else ⟨0,0,0,0⟩)) else (if smax == 17 then ⟨104,2961404154148929,212,1698⟩ else ⟨0,0,0,0⟩))))
  | 8 => (if pw then (if pd then (if u5 then (if smax == 17 then ⟨1181,4291354089946785,48,449⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨1166,4746575233140859,53,682⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 17 then ⟨1186,4291563631992638,65,449⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨1171,4587144425427185,74,682⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 17 then ⟨1191,5008131490546063,48,932⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨1176,5311623519644910,53,1130⟩ else ⟨0,0,0,0⟩)) else (if smax == 17 then ⟨99,4867294091392035,167,1130⟩ else ⟨0,0,0,0⟩)))
  | 9 => (if pw then (if pd then (if u5 then (if smax == 17 then ⟨1151,1868802587781818,48,449⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨1136,2324017445191102,53,682⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 17 then ⟨1156,1869012129827672,65,449⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨1141,2164592913348668,74,682⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 17 then ⟨1161,2585579988381096,48,932⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨1146,2889065731695154,53,1130⟩ else ⟨0,0,0,0⟩)) else (if smax == 17 then ⟨94,2444744187340574,167,1130⟩ else ⟨0,0,0,0⟩)))
  | 10 => (if pw then (if pd then (if u5 then (if smax == 17 then ⟨1121,2016809082004222,48,449⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨1106,2472024558473696,53,682⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 17 then ⟨1126,2017018624050075,65,449⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨1111,2312599408646322,74,682⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 17 then ⟨1131,2733586482603500,48,932⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨1116,3037072844977747,53,1130⟩ else ⟨0,0,0,0⟩)) else (if smax == 17 then ⟨89,2592750473695648,167,1130⟩ else ⟨0,0,0,0⟩)))
  | 11 => (if pw then (if pd then (if u5 then (if smax == 17 then ⟨1091,1690022112566087,48,449⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨1076,2145236969975371,53,682⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 17 then ⟨1096,1690231654611940,65,449⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨1081,1985812438132937,74,682⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 17 then ⟨1101,2406799513165365,48,932⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨1086,2710285256479422,53,1130⟩ else ⟨0,0,0,0⟩)) else (if smax == 17 then ⟨84,2265963712124843,167,1130⟩ else ⟨0,0,0,0⟩)))
  | 12 => (if pw then (if pd then (if u5 then (if smax == 17 then ⟨801,2272510496800082,48,449⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨786,2727727055874946,53,682⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 17 then ⟨806,2272720038845935,65,449⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨791,2568300825248432,74,682⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 17 then ⟨811,2989287897399359,48,932⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨796,3292775342378997,53,1130⟩ else ⟨0,0,0,0⟩)) else (if smax == 17 then ⟨79,2848451539307258,167,1130⟩ else ⟨0,0,0,0⟩)))
  | 13 => (if pw then (if pd then (if u5 then (if smax == 17 then ⟨771,1650635201131377,48,449⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨756,2105850058540661,53,682⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 17 then ⟨776,1650844743177230,65,449⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨761,1946425526698226,74,682⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 17 then ⟨781,2367412601730654,48,932⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨766,2670898345044712,53,1130⟩ else ⟨0,0,0,0⟩)) else (if smax == 17 then ⟨74,2226576800690132,167,1130⟩ else ⟨0,0,0,0⟩)))
  | 14 => (if pw then (if pd then (if u5 then (if smax == 17 then ⟨516,1784881162137106,48,449⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨501,2240096638606581,53,682⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 17 then ⟨521,1785090704182960,65,449⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨506,2080671488779206,74,682⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 17 then ⟨526,2501658562736384,48,932⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨511,2805144925110632,53,1130⟩ else ⟨0,0,0,0⟩)) else (if smax == 17 then ⟨69,2360822553828532,167,1130⟩ else ⟨0,0,0,0⟩)))
  | 15 => (if pw then (if pd then (if u5 then (if smax == 17 then ⟨366,1638442199972356,48,449⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨351,2093657057381640,53,682⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 17 then ⟨371,1638651742018209,65,449⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨356,1934232525539206,74,682⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 17 then ⟨376,2355219600571634,48,932⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨361,2658705343885692,53,1130⟩ else ⟨0,0,0,0⟩)) else (if smax == 17 then ⟨64,2214383799531112,167,1130⟩ else ⟨0,0,0,0⟩)))
  | 16 => (if p4 then (if pw then (if pd then (if u5 then (if smax == 17 then ⟨1071,14410603043405963,48,449⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨1041,14773236085395347,53,682⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 17 then ⟨1066,14410812585451816,65,449⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨1036,14615449293884600,70,682⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 17 then ⟨1061,14708130474946193,48,857⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨1031,14902361921116740,53,857⟩ else ⟨0,0,0,0⟩)) else (if smax == 17 then ⟨1026,14595731547231414,70,857⟩ else ⟨0,0,0,0⟩))) else (if pw then (if pd then (if u5 then (if smax == 17 then ⟨1056,15215171995618988,48,449⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨1021,15607703062433208,53,682⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 17 then ⟨1051,15215381537664841,65,449⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨1016,15448261142543674,74,682⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 17 then ⟨1046,15619110027517001,48,857⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨1011,15840687214561615,53,857⟩ else ⟨0,0,0,0⟩)) else (if smax == 17 then ⟨59,15518065899139241,115,857⟩ else ⟨0,0,0,0⟩))))
  | 17 => (if p4 then (if pw then (if pd then (if u5 then (if smax == 17 then ⟨981,1995383635982645,48,449⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨946,2357999261227229,53,682⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 17 then ⟨986,1995593178028499,65,449⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨951,2200229857763582,70,682⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 17 then ⟨991,2292911067522876,48,857⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨956,2487125096948623,53,857⟩ else ⟨0,0,0,0⟩)) else (if smax == 17 then ⟨961,2174552200581069,70,857⟩ else ⟨0,0,0,0⟩))) else (if pw then (if pd then (if u5 then (if smax == 17 then ⟨996,2313626028443611,48,449⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨966,2706139678513031,53,682⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 17 then ⟨1001,2313835570489464,65,449⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨971,2546715146670596,74,682⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 17 then ⟨1006,2717564060341624,48,857⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨976,2939123830641438,53,857⟩ else ⟨0,0,0,0⟩)) else (if smax == 17 then ⟨54,2605988126081842,115,857⟩ else ⟨0,0,0,0⟩))))
  | 18 => (if p4 then (if pw then (if pd then (if u5 then (if smax == 17 then ⟨916,2208576924675932,48,449⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨881,2571193168980706,53,682⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 17 then ⟨921,2208786466721785,65,449⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨886,2413423147532119,70,682⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 17 then ⟨926,2506104356216162,48,857⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨891,2700319004702099,53,857⟩ else ⟨0,0,0,0⟩)) else (if smax == 17 then ⟨896,2387745281407026,70,857⟩ else ⟨0,0,0,0⟩))) else (if pw then (if pd then (if u5 then (if smax == 17 then ⟨931,2611778300697097,48,449⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨901,3004292569826707,53,682⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 17 then ⟨936,2611987842742950,65,449⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨906,2844867419999332,74,682⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 17 then ⟨941,3015716332595110,48,857⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨911,3237276721955114,53,857⟩ else ⟨0,0,0,0⟩)) else (if smax == 17 then ⟨49,2904140190467998,115,857⟩ else ⟨0,0,0,0⟩))))
  | 19 => (if p4 then (if pw then (if pd then (if u5 then (if smax == 17 then ⟨851,1634799287893524,48,449⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨816,1997414913138108,53,682⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 17 then ⟨856,1635008829939377,65,449⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨821,1839645509674461,70,682⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 17 then ⟨861,1932326719433754,48,857⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨826,2126540748859501,53,857⟩ else ⟨0,0,0,0⟩)) else (if smax == 17 then ⟨831,1813967852491948,70,857⟩ else ⟨0,0,0,0⟩))) else (if pw then (if pd then (if u5 then (if smax == 17 then ⟨866,1716075499729955,48,449⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨836,2108589149799375,53,682⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 17 then ⟨871,1716285041775809,65,449⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨841,1949164617956941,74,682⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 17 then ⟨876,2120013531627969,48,857⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨846,2341573301927783,53,857⟩ else ⟨0,0,0,0⟩)) else (if smax == 17 then ⟨44,2008437597368186,115,857⟩ else ⟨0,0,0,0⟩))))
  | 20 => (if p4 then (if pw then (if pd then (if u5 then (if smax == 17 then ⟨726,2578102320754793,48,449⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨691,2940719647664957,53,682⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 17 then ⟨731,2578311862800646,65,449⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨696,2782948545417229,70,682⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 17 then ⟨736,2875629752295023,48,857⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨701,3069845483386350,53,857⟩ else ⟨0,0,0,0⟩)) else (if smax == 17 then ⟨706,2757270328301636,70,857⟩ else ⟨0,0,0,0⟩))) else (if pw then (if pd then (if u5 then (if smax == 17 then ⟨741,3126620192590094,48,449⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨711,3519135544325094,53,682⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 17 then ⟨746,3126829734635948,65,449⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨716,3359709313698580,74,682⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 17 then ⟨751,3530558224488108,48,857⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨721,3752119696453502,53,857⟩ else ⟨0,0,0,0⟩)) else (if smax == 17 then ⟨39,3418981733176745,115,857⟩ else ⟨0,0,0,0⟩))))
  | 21 => (if p4 then (if pw then (if pd then (if u5 then (if smax == 17 then ⟨661,1517630216274705,48,449⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨626,1880245841519289,53,682⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 17 then ⟨666,1517839758320558,65,449⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨631,1722476438055642,70,682⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 17 then ⟨671,1815157647814935,48,857⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨636,2009371677240682,53,857⟩ else ⟨0,0,0,0⟩)) else (if smax == 17 then ⟨641,1696798780873129,70,857⟩ else ⟨0,0,0,0⟩))) else (if pw then (if pd then (if u5 then (if smax == 17 then ⟨676,1551159389110829,48,449⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨646,1943673039180249,53,682⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 17 then ⟨681,1551368931156682,65,449⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨651,1784248507337815,74,682⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 17 then ⟨686,1955097421008842,48,857⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨656,2176657191308656,53,857⟩ else ⟨0,0,0,0⟩)) else (if smax == 17 then ⟨34,1843521486749060,115,857⟩ else ⟨0,0,0,0⟩))))
  | 22 => (if p4 then (if pw then (if pd then (if u5 then (if smax == 17 then ⟨471,1651876177280434,48,449⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨436,2014492421585208,53,682⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 17 then ⟨476,1652085719326288,65,449⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨441,1856722400136621,70,682⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 17 then ⟨481,1949403608820665,48,857⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨446,2143618257306601,53,857⟩ else ⟨0,0,0,0⟩)) else (if smax == 17 then ⟨451,1831044534011528,70,857⟩ else ⟨0,0,0,0⟩))) else (if pw then (if pd then (if u5 then (if smax == 17 then ⟨486,1685405350116559,48,449⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨456,2077919619246169,53,682⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 17 then ⟨491,1685614892162412,65,449⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨461,1918494469418794,74,682⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 17 then ⟨496,2089343382014572,48,857⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨466,2310903771374576,53,857⟩ else ⟨0,0,0,0⟩)) else (if smax == 17 then ⟨29,1977767239887460,115,857⟩ else ⟨0,0,0,0⟩))))
  | 23 => (if p4 then (if pw then (if pd then (if u5 then (if smax == 17 then ⟨321,1505437215115684,48,449⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨281,1868052840360268,53,682⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 17 then ⟨326,1505646757161537,65,449⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨286,1710283436896621,70,682⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 17 then ⟨331,1802964646655914,48,857⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨291,1997178676081661,53,857⟩ else ⟨0,0,0,0⟩)) else (if smax == 17 then ⟨296,1684605779714108,70,857⟩ else ⟨0,0,0,0⟩))) else (if pw then (if pd then (if u5 then (if smax == 17 then ⟨336,1538966387951809,48,449⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨301,1931480038021229,53,682⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 17 then ⟨341,1539175929997662,65,449⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨306,1772055506178794,74,682⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 17 then ⟨346,1942904419849822,48,857⟩ else ⟨0,0,0,0⟩) else (if smax == 17 then ⟨311,2164464190149636,53,857⟩ else ⟨0,0,0,0⟩)) else (if smax == 17 then ⟨316,1831328485590039,115,857⟩ else ⟨0,0,0,0⟩))))
  | 24 => (if pw then (if pd then (if u5 then (if smax == 18 then ⟨606,5668862227983350,48,456⟩ else ⟨0,0,0,0⟩) else (if smax == 18 then ⟨571,6069129677948645,53,690⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 18 then ⟨601,5667855834428035,65,456⟩ else ⟨0,0,0,0⟩) else (if smax == 18 then ⟨566,5904241074134141,74,690⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 18 then ⟨596,6083594189393873,48,869⟩ else ⟨0,0,0,0⟩) else (if smax == 18 then ⟨561,6311392174104467,53,869⟩ else ⟨0,0,0,0⟩)) else (if smax == 18 then ⟨24,5962277837776426,115,869⟩ else ⟨0,0,0,0⟩)))
  | 25 => (if pw then (if pd then (if u5 then (if smax == 18 then ⟨546,1784528200304601,48,456⟩ else ⟨0,0,0,0⟩) else (if smax == 18 then ⟨531,2184789279502356,53,690⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 18 then ⟨551,1783521806749287,65,456⟩ else ⟨0,0,0,0⟩) else (if smax == 18 then ⟨536,2019907035958692,74,690⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 18 then ⟨556,2199260161715125,48,869⟩ else ⟨0,0,0,0⟩) else (if smax == 18 then ⟨541,2427051775658179,53,869⟩ else ⟨0,0,0,0⟩)) else (if smax == 18 then ⟨19,2077945839319721,115,869⟩ else ⟨0,0,0,0⟩)))
  | 26 => (if pw then (if pd then (if u5 then (if smax == 19 then ⟨421,2009453422740526,48,463⟩ else ⟨0,0,0,0⟩) else (if smax == 19 then ⟨406,2417466323460079,53,698⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 19 then ⟨426,2007191149494095,65,463⟩ else ⟨0,0,0,0⟩) else (if smax == 19 then ⟨411,2247079790619782,74,698⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 19 then ⟨431,2434979313663560,48,881⟩ else ⟨0,0,0,0⟩) else (if smax == 19 then ⟨416,2669007163643317,53,881⟩ else ⟨0,0,0,0⟩)) else (if smax == 19 then ⟨14,2303761952227181,115,881⟩ else ⟨0,0,0,0⟩)))
  | 27 => (if pw then (if pd then (if u5 then (if smax == 19 then ⟨266,1651761482857177,48,463⟩ else ⟨0,0,0,0⟩) else (if smax == 19 then ⟨246,2059773753459600,53,698⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 19 then ⟨271,1649499209610746,65,463⟩ else ⟨0,0,0,0⟩) else (if smax == 19 then ⟨251,1889387849534683,74,698⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 19 then ⟨276,2077287373780211,48,881⟩ else ⟨0,0,0,0⟩) else (if smax == 19 then ⟨256,2311314593642838,53,881⟩ else ⟨0,0,0,0⟩)) else (if smax == 19 then ⟨261,1946070244666142,115,881⟩ else ⟨0,0,0,0⟩)))
  | 28 => (if pw then (if pd then (if u5 then (if smax == 18 then ⟨181,2203823831103573,48,456⟩ else ⟨0,0,0,0⟩) else (if smax == 18 then ⟨391,2604086629293048,53,690⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 18 then ⟨401,2202817437548259,65,456⟩ else ⟨0,0,0,0⟩) else (if smax == 18 then ⟨386,2439202669808665,74,690⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 18 then ⟨396,2618555792514097,48,869⟩ else ⟨0,0,0,0⟩) else (if smax == 18 then ⟨381,2846349125448871,53,869⟩ else ⟨0,0,0,0⟩)) else (if smax == 18 then ⟨9,2497240880299374,115,869⟩ else ⟨0,0,0,0⟩)))
  | 29 => (if pw then (if pd then (if u5 then (if smax == 18 then ⟨176,1554588327488817,48,456⟩ else ⟨0,0,0,0⟩) else (if smax == 18 then ⟨206,1954849406686572,53,690⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 18 then ⟨231,1553581933933503,65,456⟩ else ⟨0,0,0,0⟩) else (if smax == 18 then ⟨211,1789967163142908,74,690⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 18 then ⟨241,1969320288899341,48,869⟩ else ⟨0,0,0,0⟩) else (if smax == 18 then ⟨216,2197111902842395,53,869⟩ else ⟨0,0,0,0⟩)) else (if smax == 18 then ⟨221,1848005966503938,115,869⟩ else ⟨0,0,0,0⟩)))
  | 30 => (if pw then (if pd then (if u5 then (if smax == 22 then ⟨171,1923107808310951,48,483⟩ else ⟨0,0,0,0⟩) else (if smax == 22 then ⟨201,2354396848661952,53,722⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 22 then ⟨236,1916838237934488,65,483⟩ else ⟨0,0,0,0⟩) else (if smax == 22 then ⟨196,2167223647207506,74,722⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 22 then ⟨226,2381015451534098,48,918⟩ else ⟨0,0,0,0⟩) else (if smax == 22 then ⟨191,2633772689531520,53,918⟩ else ⟨0,0,0,0⟩)) else (if smax == 22 then ⟨186,2219103154830088,115,918⟩ else ⟨0,0,0,0⟩)))
  | _ => ⟨0,0,0,0⟩

private def heavyLookupA7 (amask : ℕ) (p4 pw pd u5 : Bool) (smax : ℕ) : HeavyRec :=
  match amask with
  | 1 => (if p4 then (if pw then (if pd then (if u5 then (if smax == 1 then ⟨1272,1673732245872029,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 1 then ⟨1266,2206910874371282,0,0⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 1 then ⟨1273,1669910666637314,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 1 then ⟨1267,2200261681060157,0,0⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 1 then ⟨1274,3263312494016016,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 1 then ⟨1268,3579759951523293,0,0⟩ else ⟨0,0,0,0⟩)) else ⟨0,0,0,0⟩)) else (if pw then (if pd then (if u5 then (if smax == 1 then ⟨1275,2847925381693378,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 1 then ⟨1269,4075223275079510,0,0⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 1 then ⟨1276,2844103802458663,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 1 then ⟨1270,4068231074153310,0,0⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 1 then ⟨1277,7974352215632222,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 1 then ⟨1271,9201660672032204,0,0⟩ else ⟨0,0,0,0⟩)) else ⟨0,0,0,0⟩)))
  | 2 => (if p4 then (if pw then (if pd then (if u5 then (if smax == 2 then ⟨1227,2266448682640446,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 2 then ⟨1221,3196200419680578,0,0⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 2 then ⟨1228,2269667899747823,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 2 then ⟨1222,3198585126932401,0,0⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 2 then ⟨1229,4779145871551494,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 2 then ⟨1223,5523437352020937,0,0⟩ else ⟨0,0,0,0⟩)) else ⟨0,0,0,0⟩)) else (if pw then (if pd then (if u5 then (if smax == 2 then ⟨1230,2465386111527243,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 2 then ⟨1224,3510253201706021,0,0⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 2 then ⟨1231,2468605328634620,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 2 then ⟨1225,3513163587390361,0,0⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 2 then ⟨1232,5557946622998576,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 2 then ⟨1226,6451774762915293,0,0⟩ else ⟨0,0,0,0⟩)) else ⟨0,0,0,0⟩)))
  | 3 => (if p4 then (if pw then (if pd then (if u5 then (if smax == 2 then ⟨1181,2172030008623646,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 2 then ⟨1175,3101780916341278,0,0⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 2 then ⟨1182,2175252452385024,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 2 then ⟨1176,3104169048533101,0,0⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 2 then ⟨1183,4684727197534694,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 2 then ⟨1177,5429017848681638,0,0⟩ else ⟨0,0,0,0⟩)) else ⟨0,0,0,0⟩)) else (if pw then (if pd then (if u5 then (if smax == 2 then ⟨1184,2371367322617390,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 2 then ⟨1178,3416233583473669,0,0⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 2 then ⟨1185,2374589766378768,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 2 then ⟨1179,3419147394098009,0,0⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 2 then ⟨1186,5463927834088724,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 2 then ⟨1180,6357755144682941,0,0⟩ else ⟨0,0,0,0⟩)) else ⟨0,0,0,0⟩)))
  | 4 => (if p4 then (if pw then (if pd then (if u5 then (if smax == 1 then ⟨1135,1539557457887051,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 1 then ⟨1128,1987951923928965,0,0⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 1 then ⟨1136,1535727294528336,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 1 then ⟨1129,1981293618977841,0,0⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 1 then ⟨1137,2696828036762466,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 1 then ⟨1130,2901924815823834,0,0⟩ else ⟨0,0,0,0⟩)) else (if smax == 1 then ⟨1131,2983037060076664,0,0⟩ else ⟨0,0,0,0⟩))) else (if pw then (if pd then (if u5 then (if smax == 1 then ⟨1138,1546327430952359,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 1 then ⟨1132,1999591139279305,0,0⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 1 then ⟨1139,1542497267593643,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 1 then ⟨1133,1992589826713104,0,0⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 1 then ⟨1140,2725399504465488,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 1 then ⟨1134,2936098902260570,0,0⟩ else ⟨0,0,0,0⟩)) else (if smax == 1 then ⟨30,3004277335023086,0,0⟩ else ⟨0,0,0,0⟩))))
  | 5 => (if p4 then (if pw then (if pd then (if u5 then (if smax == 1 then ⟨1082,1241231741733580,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 1 then ⟨1075,1689624001629994,0,0⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 1 then ⟨1083,1237410162498864,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 1 then ⟨1076,1682974808318869,0,0⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 1 then ⟨1084,2398502320608994,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 1 then ⟨1077,2603596893524862,0,0⟩ else ⟨0,0,0,0⟩)) else (if smax == 1 then ⟨1078,2683257932405832,0,0⟩ else ⟨0,0,0,0⟩))) else (if pw then (if pd then (if u5 then (if smax == 1 then ⟨1085,1248001714798887,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 1 then ⟨1079,1701263216980333,0,0⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 1 then ⟨1086,1244180135564171,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 1 then ⟨1080,1694271016054133,0,0⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 1 then ⟨1087,2427073788312016,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 1 then ⟨1081,2637770979961598,0,0⟩ else ⟨0,0,0,0⟩)) else (if smax == 1 then ⟨29,2704492069291883,0,0⟩ else ⟨0,0,0,0⟩))))
  | 6 => (if p4 then (if pw then (if pd then (if u5 then (if smax == 2 then ⟨1029,2051553379083834,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 2 then ⟨1022,2898710867105265,0,0⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 2 then ⟨1030,2054772596191211,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 2 then ⟨1023,2901095574357088,0,0⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 2 then ⟨1031,4144440460066120,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 2 then ⟨1024,4780339304996101,0,0⟩ else ⟨0,0,0,0⟩)) else (if smax == 2 then ⟨1025,5348079853601664,0,0⟩ else ⟨0,0,0,0⟩))) else (if pw then (if pd then (if u5 then (if smax == 2 then ⟨1032,2065093238237941,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 2 then ⟨1026,2921989148272364,0,0⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 2 then ⟨1033,2068312455345318,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 2 then ⟨1027,2924899533956705,0,0⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 2 then ⟨1034,4201583028403274,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 2 then ⟨1028,4848687038821637,0,0⟩ else ⟨0,0,0,0⟩)) else (if smax == 2 then ⟨28,5437806522823878,0,0⟩ else ⟨0,0,0,0⟩))))
  | 7 => (if p4 then (if pw then (if pd then (if u5 then (if smax == 2 then ⟨976,1949294760404207,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 2 then ⟨969,2796451419103139,0,0⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 2 then ⟨977,1952517204165585,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 2 then ⟨970,2798839551294962,0,0⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 2 then ⟨978,4042181841386493,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 2 then ⟨971,4678079856993975,0,0⟩ else ⟨0,0,0,0⟩)) else (if smax == 2 then ⟨972,5244824338305531,0,0⟩ else ⟨0,0,0,0⟩))) else (if pw then (if pd then (if u5 then (if smax == 2 then ⟨979,1962834619558314,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 2 then ⟨973,2819729700270238,0,0⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 2 then ⟨980,1966057063319691,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 2 then ⟨974,2822643510894578,0,0⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 2 then ⟨981,4099324409723647,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 2 then ⟨975,4746427590819510,0,0⟩ else ⟨0,0,0,0⟩)) else (if smax == 2 then ⟨27,5334549518714143,0,0⟩ else ⟨0,0,0,0⟩))))
  | 8 => (if pw then (if pd then (if u5 then (if smax == 1 then ⟨926,2667967234794902,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 1 then ⟨923,3039488675174046,0,0⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 1 then ⟨927,2664115991322187,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 1 then ⟨924,3032464987067845,0,0⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 1 then ⟨928,3431342566713365,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 1 then ⟨925,3438267868861146,0,0⟩ else ⟨0,0,0,0⟩)) else (if smax == 1 then ⟨26,3416772537114978,0,0⟩ else ⟨0,0,0,0⟩)))
  | 9 => (if pw then (if pd then (if u5 then (if smax == 1 then ⟨900,1144902153019454,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 1 then ⟨897,1516645989729215,0,0⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 1 then ⟨901,1141080573784739,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 1 then ⟨898,1509653788803014,0,0⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 1 then ⟨902,1908277484937917,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 1 then ⟨899,1915425183416314,0,0⟩ else ⟨0,0,0,0⟩)) else (if smax == 1 then ⟨25,1887448999742495,0,0⟩ else ⟨0,0,0,0⟩)))
  | 10 => (if pw then (if pd then (if u5 then (if smax == 2 then ⟨874,1941487969878078,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 2 then ⟨871,2714467391344651,0,0⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 2 then ⟨875,1944707186985455,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 2 then ⟨872,2717377777028992,0,0⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 2 then ⟨876,3651227808919792,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 2 then ⟨873,3694085808020702,0,0⟩ else ⟨0,0,0,0⟩)) else (if smax == 2 then ⟨24,3686822277772505,0,0⟩ else ⟨0,0,0,0⟩)))
  | 11 => (if pw then (if pd then (if u5 then (if smax == 2 then ⟨848,1807182640004827,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 2 then ⟨845,2580161232148901,0,0⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 2 then ⟨849,1810405083766204,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 2 then ⟨846,2583075042773241,0,0⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 2 then ⟨850,3516922479046541,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 2 then ⟨847,3559779648824951,0,0⟩ else ⟨0,0,0,0⟩)) else (if smax == 2 then ⟨23,3552836271424556,0,0⟩ else ⟨0,0,0,0⟩)))
  | 12 => (if pw then (if pd then (if u5 then (if smax == 1 then ⟨610,1398389468209074,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 1 then ⟨607,1770135511064334,0,0⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 1 then ⟨611,1394559304850358,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 1 then ⟨608,1763134198498134,0,0⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 1 then ⟨612,2161764800127536,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 1 then ⟨609,2168914704751434,0,0⟩ else ⟨0,0,0,0⟩)) else (if smax == 1 then ⟨22,2143961975001362,0,0⟩ else ⟨0,0,0,0⟩)))
  | 13 => (if pw then (if pd then (if u5 then (if smax == 1 then ⟨584,1086713296122759,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 1 then ⟨581,1458457132832520,0,0⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 1 then ⟨585,1082891716888044,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 1 then ⟨582,1451464931906319,0,0⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 1 then ⟨586,1850088628041222,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 1 then ⟨583,1857236326519619,0,0⟩ else ⟨0,0,0,0⟩)) else (if smax == 1 then ⟨21,1830124008578303,0,0⟩ else ⟨0,0,0,0⟩)))
  | 14 => (if pw then (if pd then (if u5 then (if smax == 2 then ⟨373,1891016314370660,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 2 then ⟨370,2663995735837234,0,0⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 2 then ⟨374,1894235531478038,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 2 then ⟨371,2666906121521574,0,0⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 2 then ⟨375,3600756153412374,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 2 then ⟨372,3643614152513284,0,0⟩ else ⟨0,0,0,0⟩)) else (if smax == 2 then ⟨20,3638055007326387,0,0⟩ else ⟨0,0,0,0⟩)))
  | 15 => (if pw then (if pd then (if u5 then (if smax == 2 then ⟨248,1788407360987322,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 2 then ⟨245,2561385953131396,0,0⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 2 then ⟨249,1791629804748700,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 2 then ⟨246,2564299763755736,0,0⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 2 then ⟨250,3498147200029037,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 2 then ⟨247,3541004369807446,0,0⟩ else ⟨0,0,0,0⟩)) else (if smax == 2 then ⟨19,3534840148950280,0,0⟩ else ⟨0,0,0,0⟩)))
  | 16 => (if p4 then (if pw then (if pd then (if u5 then (if smax == 1 then ⟨824,9544081879693236,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 1 then ⟨818,9881143381924926,0,0⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 1 then ⟨823,9540174665784520,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 1 then ⟨817,9874403291473801,0,0⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 1 then ⟨822,10015917855830073,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 1 then ⟨816,10018956388495058,0,0⟩ else ⟨0,0,0,0⟩)) else (if smax == 1 then ⟨815,10008283952037385,0,0⟩ else ⟨0,0,0,0⟩))) else (if pw then (if pd then (if u5 then (if smax == 1 then ⟨821,9600499534593899,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 1 then ⟨814,9939521288212260,0,0⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 1 then ⟨820,9596592320685183,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 1 then ⟨813,9932438190146060,0,0⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 1 then ⟨819,10079259594773977,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 1 then ⟨812,10084077500991974,0,0⟩ else ⟨0,0,0,0⟩)) else (if smax == 1 then ⟨18,10069232892508746,0,0⟩ else ⟨0,0,0,0⟩))))
  | 17 => (if p4 then (if pw then (if pd then (if u5 then (if smax == 1 then ⟨766,1347499503767606,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 1 then ⟨759,1684717931856502,0,0⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 1 then ⟨767,1343677924532890,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 1 then ⟨760,1678068738545378,0,0⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 1 then ⟨768,1819335479904443,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 1 then ⟨761,1822530938426635,0,0⟩ else ⟨0,0,0,0⟩)) else (if smax == 1 then ⟨762,1807583694342172,0,0⟩ else ⟨0,0,0,0⟩))) else (if pw then (if pd then (if u5 then (if smax == 1 then ⟨769,1372337186637014,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 1 then ⟨763,1711515866112582,0,0⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 1 then ⟨770,1368515607402299,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 1 then ⟨764,1704523665186382,0,0⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 1 then ⟨771,1851097246817093,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 1 then ⟨765,1856072078892296,0,0⟩ else ⟨0,0,0,0⟩)) else (if smax == 1 then ⟨17,1836952662782279,0,0⟩ else ⟨0,0,0,0⟩))))
  | 18 => (if p4 then (if pw then (if pd then (if u5 then (if smax == 2 then ⟨713,2208353884562763,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 2 then ⟨706,2942343439674476,0,0⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 2 then ⟨714,2211573101670141,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 2 then ⟨707,2944728146926299,0,0⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 2 then ⟨715,3281655653061110,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 2 then ⟨708,3285078481206742,0,0⟩ else ⟨0,0,0,0⟩)) else (if smax == 2 then ⟨709,3270576268635665,0,0⟩ else ⟨0,0,0,0⟩))) else (if pw then (if pd then (if u5 then (if smax == 2 then ⟨716,2263440957006651,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 2 then ⟨710,3001350989707586,0,0⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 2 then ⟨717,2266660174114029,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 2 then ⟨711,3004261375391926,0,0⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 2 then ⟨718,3350590804635048,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 2 then ⟨712,3357572357026391,0,0⟩ else ⟨0,0,0,0⟩)) else (if smax == 2 then ⟨16,3349569056230630,0,0⟩ else ⟨0,0,0,0⟩))))
  | 19 => (if p4 then (if pw then (if pd then (if u5 then (if smax == 2 then ⟨660,1829026079367825,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 2 then ⟨653,2563014805157038,0,0⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 2 then ⟨661,1832248523129203,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 2 then ⟨654,2565402937348861,0,0⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 2 then ⟨662,2902327847866172,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 2 then ⟨655,2905749846689304,0,0⟩ else ⟨0,0,0,0⟩)) else (if smax == 2 then ⟨656,2891252711846884,0,0⟩ else ⟨0,0,0,0⟩))) else (if pw then (if pd then (if u5 then (if smax == 2 then ⟨663,1837304213265146,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 2 then ⟨657,2575213416643581,0,0⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 2 then ⟨664,1840526657026524,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 2 then ⟨658,2578127227267921,0,0⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 2 then ⟨665,2924454060893543,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 2 then ⟨659,2931434783962387,0,0⟩ else ⟨0,0,0,0⟩)) else (if smax == 2 then ⟨15,2923436560895282,0,0⟩ else ⟨0,0,0,0⟩))))
  | 20 => (if p4 then (if pw then (if pd then (if u5 then (if smax == 1 then ⟨555,1723888853772959,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 1 then ⟨548,2061109488007356,0,0⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 1 then ⟨556,1720058690414244,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 1 then ⟨549,2054451183056231,0,0⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 1 then ⟨557,2195724829909797,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 1 then ⟨550,2198922494577488,0,0⟩ else ⟨0,0,0,0⟩)) else (if smax == 1 then ⟨551,2183961777146604,0,0⟩ else ⟨0,0,0,0⟩))) else (if pw then (if pd then (if u5 then (if smax == 1 then ⟨558,1767927781698344,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 1 then ⟨552,2107108667319412,0,0⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 1 then ⟨559,1764097618339628,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 1 then ⟨553,2100107354753211,0,0⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 1 then ⟨560,2246687841878423,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 1 then ⟨554,2251664880099126,0,0⟩ else ⟨0,0,0,0⟩)) else (if smax == 1 then ⟨14,2232531990642686,0,0⟩ else ⟨0,0,0,0⟩))))
  | 21 => (if p4 then (if pw then (if pd then (if u5 then (if smax == 1 then ⟨502,1057050198445542,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 1 then ⟨495,1394268626534439,0,0⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 1 then ⟨503,1053228619210827,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 1 then ⟨496,1387619433223314,0,0⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 1 then ⟨504,1528886174582380,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 1 then ⟨497,1532081633104572,0,0⟩ else ⟨0,0,0,0⟩)) else (if smax == 1 then ⟨498,1517919359825467,0,0⟩ else ⟨0,0,0,0⟩))) else (if pw then (if pd then (if u5 then (if smax == 1 then ⟨505,1059231903280891,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 1 then ⟨499,1398410582756459,0,0⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 1 then ⟨506,1055410324046176,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 1 then ⟨500,1391418381830259,0,0⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 1 then ⟨507,1537991963460970,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 1 then ⟨501,1542966795536173,0,0⟩ else ⟨0,0,0,0⟩)) else (if smax == 1 then ⟨13,1524632350231514,0,0⟩ else ⟨0,0,0,0⟩))))
  | 22 => (if p4 then (if pw then (if pd then (if u5 then (if smax == 4 then ⟨344,3384312513303755,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 4 then ⟨337,4932966356521541,0,0⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 4 then ⟨345,3413075780048215,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 4 then ⟨338,4961010606278770,0,0⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 4 then ⟨346,5721011749309731,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 4 then ⟨339,5734918033286106,0,0⟩ else ⟨0,0,0,0⟩)) else (if smax == 4 then ⟨340,5729905531078582,0,0⟩ else ⟨0,0,0,0⟩))) else (if pw then (if pd then (if u5 then (if smax == 4 then ⟨347,3393039242951645,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 4 then ⟨341,4949534011126928,0,0⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 4 then ⟨348,3421802509696105,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 4 then ⟨342,4983476348453171,0,0⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 4 then ⟨349,5757434530470001,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 4 then ⟨343,5778458235505425,0,0⟩ else ⟨0,0,0,0⟩)) else (if smax == 4 then ⟨12,5845816016354731,0,0⟩ else ⟨0,0,0,0⟩))))
  | 23 => (if p4 then (if pw then (if pd then (if u5 then (if smax == 4 then ⟨239,3273503311460914,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 4 then ⟨231,4822156310693699,0,0⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 4 then ⟨240,3302269861423374,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 4 then ⟨232,4850204045430929,0,0⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 4 then ⟨241,5610202547466889,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 4 then ⟨233,5624107987458265,0,0⟩ else ⟨0,0,0,0⟩)) else (if smax == 4 then ⟨234,5619100678286360,0,0⟩ else ⟨0,0,0,0⟩))) else (if pw then (if pd then (if u5 then (if smax == 4 then ⟨242,3282230041108804,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 4 then ⟨235,4838723965299087,0,0⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 4 then ⟨243,3310996591071264,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 4 then ⟨236,4872669787605329,0,0⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 4 then ⟨244,5646625328627160,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 4 then ⟨237,5667648189677583,0,0⟩ else ⟨0,0,0,0⟩)) else (if smax == 4 then ⟨238,5735011163562509,0,0⟩ else ⟨0,0,0,0⟩))))
  | 24 => (if pw then (if pd then (if u5 then (if smax == 1 then ⟨451,2783361865870529,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 1 then ⟨444,3122548169141247,0,0⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 1 then ⟨450,2779510622397813,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 1 then ⟨443,3115524481035046,0,0⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 1 then ⟨449,3262121926050607,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 1 then ⟨442,3267104381920961,0,0⟩ else ⟨0,0,0,0⟩)) else (if smax == 1 then ⟨11,3247938406389580,0,0⟩ else ⟨0,0,0,0⟩)))
  | 25 => (if pw then (if pd then (if u5 then (if smax == 1 then ⟨399,1090866032935697,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 1 then ⟨396,1430044712411265,0,0⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 1 then ⟨400,1087044453700981,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 1 then ⟨397,1423052511485064,0,0⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 1 then ⟨401,1569626093115775,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 1 then ⟨398,1574600925190979,0,0⟩ else ⟨0,0,0,0⟩)) else (if smax == 1 then ⟨10,1555481509080961,0,0⟩ else ⟨0,0,0,0⟩)))
  | 26 => (if pw then (if pd then (if u5 then (if smax == 2 then ⟨294,1880753010429039,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 2 then ⟨291,2618663043129974,0,0⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 2 then ⟨295,1883972227536417,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 2 then ⟨292,2621573428814314,0,0⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 2 then ⟨296,2967902858057436,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 2 then ⟨293,2974884410448779,0,0⟩ else ⟨0,0,0,0⟩)) else (if smax == 2 then ⟨9,2966881109653018,0,0⟩ else ⟨0,0,0,0⟩)))
  | 27 => (if pw then (if pd then (if u5 then (if smax == 2 then ⟨228,1746447680555789,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 2 then ⟨224,2484356883934223,0,0⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 2 then ⟨229,1749670124317166,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 2 then ⟨225,2487270694558563,0,0⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 2 then ⟨230,2833597528184185,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 2 then ⟨226,2840578251253029,0,0⟩ else ⟨0,0,0,0⟩)) else (if smax == 2 then ⟨227,2832580028185924,0,0⟩ else ⟨0,0,0,0⟩)))
  | 28 => (if pw then (if pd then (if u5 then (if smax == 1 then ⟨101,1344929876092365,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 1 then ⟨268,1684110761713433,0,0⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 1 then ⟨270,1341099712733650,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 1 then ⟨267,1677109449147233,0,0⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 1 then ⟨269,1823689936272444,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 1 then ⟨266,1828666974493147,0,0⟩ else ⟨0,0,0,0⟩)) else (if smax == 1 then ⟨8,1811553440158940,0,0⟩ else ⟨0,0,0,0⟩)))
  | 29 => (if pw then (if pd then (if u5 then (if smax == 1 then ⟨95,1032901286012341,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 1 then ⟨216,1372079965487909,0,0⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 1 then ⟨221,1029079706777626,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 1 then ⟨217,1365087764561709,0,0⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 1 then ⟨223,1511661346192420,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 1 then ⟨218,1516636178267623,0,0⟩ else ⟨0,0,0,0⟩)) else (if smax == 1 then ⟨219,1498156517916769,0,0⟩ else ⟨0,0,0,0⟩)))
  | 30 => (if pw then (if pd then (if u5 then (if smax == 6 then ⟨94,5049291648574581,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 6 then ⟨215,7455858094719422,0,0⟩ else ⟨0,0,0,0⟩)) else (if u5 then (if smax == 6 then ⟨222,5124573233332287,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 6 then ⟨214,7548701006182220,0,0⟩ else ⟨0,0,0,0⟩))) else (if pd then (if u5 then (if smax == 6 then ⟨220,8770719364053620,0,0⟩ else ⟨0,0,0,0⟩) else (if smax == 6 then ⟨213,8813287002567208,0,0⟩ else ⟨0,0,0,0⟩)) else (if smax == 6 then ⟨212,9036662993394886,0,0⟩ else ⟨0,0,0,0⟩)))
  | _ => ⟨0,0,0,0⟩

def heavyLookupRaw (amask : ℕ) (p4 pw pd u5 : Bool) (a smax : ℕ) : HeavyRec :=
  match a with
  | 2 => heavyLookupA2 amask p4 pw pd u5 smax
  | 3 => heavyLookupA3 amask p4 pw pd u5 smax
  | 4 => heavyLookupA4 amask p4 pw pd u5 smax
  | 5 => heavyLookupA5 amask p4 pw pd u5 smax
  | 6 => heavyLookupA6 amask p4 pw pd u5 smax
  | 7 => heavyLookupA7 amask p4 pw pd u5 smax
  | _ => ⟨0, 0, 0, 0⟩

def heavyLookup (amask : ℕ) (p4 pw pd u5 : Bool) (a smax : ℕ) : HeavyRec :=
  heavyLookupRaw amask (p4 && (((amask >>> 3) &&& 1) == 0)) pw pd (u5 && (pw || pd)) a smax

inductive SoloKind where
  | o2 | norm | early | low | extraEarly
  deriving DecidableEq

def extraEarly_a3s11_am1 : EarlyEntry :=
  ⟨[.h0 0, .solo 17, .solo 18, .solo 19, .solo 20], 3, 11, 3, 6012730857385059, 5964719198012216, 17496882225, 3163631071032, 621680125276, 219, 6907, 51069834597202503, 0, 10, 0, 1⟩
theorem extraEarly_a3s11_am1_ok : extraEarly_a3s11_am1.ok = true := by decide +kernel

def extraEarly_a3s11_am2 : EarlyEntry :=
  ⟨[.h0 1, .hR 1, .solo 17, .solo 18, .solo 19, .solo 20], 3, 11, 5, 5845714347207731, 5787737335908327, 45233986572, 6828482156472, 1325197904508, 193, 2804, 23035717879635851, 5, 10, 1, 2⟩
theorem extraEarly_a3s11_am2_ok : extraEarly_a3s11_am2.ok = true := by decide +kernel

def extraEarly_a3s11_am3 : EarlyEntry :=
  ⟨[.h0 0, .hR 1, .solo 17, .solo 18, .solo 19, .solo 20], 3, 11, 5, 5789146406258411, 5741114797508212, 37446259581, 6828482156472, 1325197904508, 193, 2804, 22979149938686531, 9, 10, 1, 2⟩
theorem extraEarly_a3s11_am3_ok : extraEarly_a3s11_am3.ok = true := by decide +kernel

structure SoloIvl where
  a : ℕ
  slo : ℕ
  shi : ℕ
  kind : SoloKind
  idx : ℕ
  fee : ℕ
  eStop : ℕ
  vStop : ℕ
  flags : ℕ
  deriving DecidableEq

def soloHeavyIvls (amask smask : ℕ) : List SoloIvl :=
  match amask, smask with
  | 1, 30 => [
      ⟨2, 19, 23, .o2, 0, 51309639828015895, 0, 0, 0⟩,
      ⟨2, 24, 24, .o2, 0, 55394152997389733, 0, 0, 1⟩,
      ⟨2, 25, 25, .o2, 0, 59633141395269305, 0, 0, 3⟩,
      ⟨2, 26, 26, .o2, 0, 64026605021654610, 0, 0, 7⟩,
      ⟨2, 27, 27, .norm, 152, 7673906669769335, 239, 3169, 7⟩,
      ⟨2, 28, 28, .norm, 153, 7769057057605724, 212, 2722, 7⟩,
      ⟨2, 29, 34, .norm, 154, 5164163049729642, 212, 2686, 7⟩,
      ⟨2, 35, 40, .norm, 155, 6341801149018136, 212, 2920, 7⟩,
      ⟨2, 41, 46, .norm, 156, 2690411396590826, 113, 2379, 7⟩,
      ⟨3, 11, 11, .extraEarly, 1, 51069834597202503, 0, 0, 0⟩,
      ⟨3, 12, 13, .early, 70, 62586025024878383, 0, 0, 0⟩,
      ⟨3, 14, 14, .early, 71, 60654439585284796, 0, 0, 0⟩,
      ⟨3, 15, 16, .early, 72, 66426187942002398, 0, 0, 0⟩,
      ⟨3, 17, 17, .early, 73, 62091143565162848, 0, 0, 0⟩,
      ⟨3, 18, 19, .early, 74, 66200434673942876, 0, 0, 0⟩,
      ⟨3, 20, 20, .early, 75, 60502314585150494, 0, 0, 1⟩,
      ⟨3, 21, 21, .early, 76, 64572277341255721, 0, 0, 3⟩,
      ⟨3, 22, 24, .norm, 157, 7584425655968322, 162, 3512, 3⟩,
      ⟨3, 25, 27, .norm, 158, 16640706614122201, 152, 2948, 7⟩,
      ⟨3, 28, 30, .norm, 159, 13021411967954431, 152, 1897, 7⟩,
      ⟨3, 31, 36, .norm, 160, 10608824670291198, 132, 1616, 7⟩,
      ⟨3, 37, 40, .norm, 161, 3220632644232592, 134, 2255, 7⟩,
      ⟨4, 10, 15, .early, 78, 39563348083297736, 0, 0, 0⟩,
      ⟨4, 16, 17, .norm, 162, 5690247743418234, 150, 2422, 1⟩,
      ⟨4, 18, 25, .norm, 163, 7390302265573725, 150, 2588, 7⟩,
      ⟨4, 26, 34, .norm, 164, 3608718525625452, 154, 2131, 7⟩,
      ⟨5, 8, 10, .early, 80, 23153922532627964, 0, 0, 0⟩,
      ⟨5, 11, 11, .early, 81, 25922022867097481, 0, 0, 1⟩,
      ⟨5, 12, 27, .norm, 165, 3764261502348379, 175, 1986, 3⟩,
      ⟨6, 7, 17, .norm, 166, 3455480550419317, 196, 1779, 3⟩,
      ⟨7, 1, 1, .early, 83, 3555775669270702, 0, 0, 3⟩,
      ⟨2, 27, 46, .low, 0, 21000000000000000, 0, 0, 7⟩
    ]
  | 2, 29 => [
      ⟨2, 19, 23, .o2, 0, 51309639828015895, 0, 0, 0⟩,
      ⟨2, 24, 24, .o2, 0, 55394152997389733, 0, 0, 1⟩,
      ⟨2, 25, 25, .o2, 0, 59633141395269305, 0, 0, 3⟩,
      ⟨2, 26, 26, .o2, 0, 64026605021654610, 0, 0, 7⟩,
      ⟨2, 27, 27, .norm, 137, 3576885173804894, 217, 3169, 7⟩,
      ⟨2, 28, 28, .norm, 138, 3678160128059452, 212, 2722, 7⟩,
      ⟨2, 29, 34, .norm, 139, 4219203116949374, 212, 2686, 7⟩,
      ⟨2, 35, 40, .norm, 140, 5142163657228571, 212, 2920, 7⟩,
      ⟨2, 41, 46, .norm, 141, 2400113028510061, 113, 2379, 7⟩,
      ⟨3, 11, 11, .extraEarly, 2, 23035717879635851, 0, 0, 0⟩,
      ⟨3, 12, 13, .early, 52, 28540842293246932, 0, 0, 0⟩,
      ⟨3, 14, 14, .early, 53, 31437307603351810, 0, 0, 0⟩,
      ⟨3, 15, 16, .early, 54, 37610849485505214, 0, 0, 0⟩,
      ⟨3, 17, 17, .early, 55, 40818432972779926, 0, 0, 0⟩,
      ⟨3, 18, 19, .early, 56, 47626272783799677, 0, 0, 0⟩,
      ⟨3, 20, 20, .early, 57, 51148547930799915, 0, 0, 1⟩,
      ⟨3, 21, 21, .early, 58, 54831564762666986, 0, 0, 3⟩,
      ⟨3, 22, 24, .norm, 142, 6218008622974507, 162, 3324, 3⟩,
      ⟨3, 25, 27, .norm, 143, 6967362597487546, 152, 2948, 7⟩,
      ⟨3, 28, 30, .norm, 144, 5666464040406771, 152, 1897, 7⟩,
      ⟨3, 31, 36, .norm, 145, 4933748258800269, 132, 1616, 7⟩,
      ⟨3, 37, 40, .norm, 146, 2904070866060565, 134, 2255, 7⟩,
      ⟨4, 10, 15, .early, 60, 39019542343727062, 0, 0, 0⟩,
      ⟨4, 16, 17, .norm, 147, 5096784277070247, 150, 2422, 1⟩,
      ⟨4, 18, 25, .norm, 148, 6589822543480235, 150, 2588, 7⟩,
      ⟨4, 26, 34, .norm, 149, 3281995199578962, 154, 2131, 7⟩,
      ⟨5, 8, 10, .early, 62, 22817987609802573, 0, 0, 0⟩,
      ⟨5, 11, 11, .early, 63, 25563725991857830, 0, 0, 1⟩,
      ⟨5, 12, 27, .norm, 150, 3455353505242990, 175, 1986, 3⟩,
      ⟨6, 7, 17, .norm, 151, 3220340778961646, 196, 1779, 3⟩,
      ⟨7, 1, 1, .early, 65, 3331774701226421, 0, 0, 3⟩,
      ⟨7, 2, 2, .early, 66, 6165855044081450, 0, 0, 3⟩,
      ⟨2, 27, 46, .low, 0, 21000000000000000, 0, 0, 7⟩
    ]
  | 3, 28 => [
      ⟨2, 19, 23, .o2, 0, 51309639828015895, 0, 0, 0⟩,
      ⟨2, 24, 24, .o2, 0, 55394152997389733, 0, 0, 1⟩,
      ⟨2, 25, 25, .norm, 120, 2181199669233328, 217, 3364, 3⟩,
      ⟨2, 26, 26, .norm, 121, 2250283105683282, 217, 3404, 7⟩,
      ⟨2, 27, 27, .norm, 122, 3506213593738741, 217, 3169, 7⟩,
      ⟨2, 28, 28, .norm, 123, 3605385269772755, 212, 2722, 7⟩,
      ⟨2, 29, 34, .norm, 124, 4133498700900161, 212, 2686, 7⟩,
      ⟨2, 35, 40, .norm, 125, 5042572584949432, 212, 2920, 7⟩,
      ⟨2, 41, 46, .norm, 126, 2285812732547313, 113, 2379, 7⟩,
      ⟨3, 11, 11, .extraEarly, 3, 22979149938686531, 0, 0, 0⟩,
      ⟨3, 12, 13, .early, 34, 28480228346446183, 0, 0, 0⟩,
      ⟨3, 14, 14, .early, 35, 31374615144670360, 0, 0, 0⟩,
      ⟨3, 15, 16, .early, 36, 37543929665916425, 0, 0, 0⟩,
      ⟨3, 17, 17, .early, 37, 40749365652206700, 0, 0, 0⟩,
      ⟨3, 18, 19, .early, 38, 47552840097436907, 0, 0, 0⟩,
      ⟨3, 20, 20, .early, 39, 51072898709696351, 0, 0, 1⟩,
      ⟨3, 21, 21, .early, 40, 54753675132673560, 0, 0, 3⟩,
      ⟨3, 22, 24, .norm, 127, 6133257940383239, 162, 3324, 3⟩,
      ⟨3, 25, 27, .norm, 128, 6875545927033914, 152, 2948, 7⟩,
      ⟨3, 28, 30, .norm, 129, 5567524588064302, 152, 1897, 7⟩,
      ⟨3, 31, 36, .norm, 130, 4819683598274277, 132, 1616, 7⟩,
      ⟨3, 37, 40, .norm, 131, 2779465670574282, 134, 2255, 7⟩,
      ⟨4, 10, 15, .early, 42, 38937183430542036, 0, 0, 0⟩,
      ⟨4, 16, 17, .norm, 132, 5009555194125567, 150, 2422, 1⟩,
      ⟨4, 18, 25, .norm, 133, 6482192493721708, 150, 2588, 7⟩,
      ⟨4, 26, 34, .norm, 134, 3149837808644078, 154, 2131, 7⟩,
      ⟨5, 8, 10, .early, 44, 22731287690961925, 0, 0, 0⟩,
      ⟨5, 11, 11, .early, 45, 25474414677100330, 0, 0, 1⟩,
      ⟨5, 12, 27, .norm, 135, 3321252675089571, 175, 1986, 3⟩,
      ⟨6, 7, 17, .norm, 136, 3096789930147319, 196, 1779, 3⟩,
      ⟨7, 1, 1, .early, 47, 3240706028085695, 0, 0, 3⟩,
      ⟨7, 2, 2, .early, 48, 6071832603395372, 0, 0, 3⟩,
      ⟨2, 27, 46, .low, 0, 21000000000000000, 0, 0, 7⟩
    ]
  | _, _ => []

def soloLightIvls (amask : ℕ) : List SoloIvl :=
  match amask with
  | 1 => [
      ⟨2, 1, 18, .o2, 0, 33203202408732700, 0, 0, 0⟩,
      ⟨3, 1, 5, .early, 67, 20718876691025614, 0, 0, 0⟩,
      ⟨3, 6, 8, .early, 68, 35209451813275986, 0, 0, 0⟩,
      ⟨3, 9, 10, .early, 69, 45589902855078722, 0, 0, 0⟩,
      ⟨4, 1, 9, .early, 77, 29149191433932876, 0, 0, 0⟩,
      ⟨5, 1, 7, .early, 79, 15393638699472942, 0, 0, 0⟩,
      ⟨6, 1, 6, .early, 82, 16086115894526756, 0, 0, 0⟩
    ]
  | 2 => [
      ⟨2, 1, 18, .o2, 0, 33203202408732700, 0, 0, 0⟩,
      ⟨3, 1, 5, .early, 49, 8977937923502920, 0, 0, 0⟩,
      ⟨3, 6, 8, .early, 50, 15607569604661650, 0, 0, 0⟩,
      ⟨3, 9, 10, .early, 51, 20413396386034542, 0, 0, 0⟩,
      ⟨4, 1, 9, .early, 59, 24894123608432219, 0, 0, 0⟩,
      ⟨5, 1, 7, .early, 61, 15123446940290082, 0, 0, 0⟩,
      ⟨6, 1, 6, .early, 64, 15780951085900962, 0, 0, 0⟩
    ]
  | 3 => [
      ⟨2, 1, 18, .o2, 0, 33203202408732700, 0, 0, 0⟩,
      ⟨3, 1, 5, .early, 31, 8933112394737768, 0, 0, 0⟩,
      ⟨3, 6, 8, .early, 32, 15556977075807561, 0, 0, 0⟩,
      ⟨3, 9, 10, .early, 33, 20358843315645545, 0, 0, 0⟩,
      ⟨4, 1, 9, .early, 41, 24825788942871597, 0, 0, 0⟩,
      ⟨5, 1, 7, .early, 43, 15044441870932407, 0, 0, 0⟩,
      ⟨6, 1, 6, .early, 46, 15689581573755717, 0, 0, 0⟩
    ]
  | _ => []

def extraEntry_a2s29 : NormalEntry :=
  ⟨[.h0 1, .hR 2, .hR 3, .hR 4, .w5, .d5], 2, 29, 1018856824253863, 955549880768163, 18570070220, 28, 531, 7, 10, 1, 2⟩
theorem extraEntry_a2s29_ok : extraEntry_a2s29.ok = true := by decide +kernel

def extraEntry_a3s24 : NormalEntry :=
  ⟨[.h0 1, .hR 2, .hR 3, .hR 4, .w5, .d5], 3, 24, 1147612704080097, 1074786032592689, 20432466600, 33, 497, 8, 10, 1, 1⟩
theorem extraEntry_a3s24_ok : extraEntry_a3s24.ok = true := by decide +kernel

def extraEntry_a4s20 : NormalEntry :=
  ⟨[.h0 1, .hR 2, .hR 3, .hR 4, .w5, .d5], 4, 20, 1265118798400266, 1181666181616670, 22675511120, 38, 470, 8, 10, 1, 1⟩
theorem extraEntry_a4s20_ok : extraEntry_a4s20.ok = true := by decide +kernel

def extraEntry_a5s11 : NormalEntry :=
  ⟨[.h0 1, .hR 2, .hR 3, .hR 4, .w5, .d5], 5, 11, 1092180726676289, 1003901720079589, 23015314940, 43, 408, 8, 10, 1, 1⟩
theorem extraEntry_a5s11_ok : extraEntry_a5s11.ok = true := by decide +kernel

theorem caseII_fits_all : (
  (let (pc,dc,wc,oC,sC) := profParams .p0_raw; fastFitsAnyBook pc dc wc oC sC (5 * 3616189873447977) 0 0) &&
  ((List.range 24).all (fun i => let (pc,dc,wc,oC,sC) := profParams .p10_all5_a2s1; fastFitsAnyBook pc dc wc oC sC (seedCap28 (i + 1)) 0 0)) &&
  ((List.range 4).all (fun i => let (pc,dc,wc,oC,sC) := profParams .p10b_all5_a2s25; fastFitsAnyBook pc dc wc oC sC (seedCap28 (i + 25)) 0 0)) &&
  (let (pc,dc,wc,oC,sC) := profParams .p10b_all5_a2s25; fastFitsAnyBook pc dc wc oC sC 21000000000000000 0 0) &&
  (let (pc,dc,wc,oC,sC) := profParams .p10b_all5_a2s25; fastFitsAnyBook pc dc wc oC sC 13549080366457484 212 3154) &&
  (let (pc,dc,wc,oC,sC) := profParams .p9_all5_a3s1; fastFitsAnyBook pc dc wc oC sC 59795170613939041 0 0) &&
  (let (pc,dc,wc,oC,sC) := profParams .p9_all5_a3s1; fastFitsAnyBook pc dc wc oC sC 65770637751612003 0 0) &&
  (let (pc,dc,wc,oC,sC) := profParams .p9b_all5_a3s9; fastFitsAnyBook pc dc wc oC sC 75139559625863173 0 0) &&
  (let (pc,dc,wc,oC,sC) := profParams .p9b2_all5_a3s12; fastFitsAnyBook pc dc wc oC sC 78719177396268015 0 0) &&
  (let (pc,dc,wc,oC,sC) := profParams .p9c_all5_a3s15; fastFitsAnyBook pc dc wc oC sC 78770425197381051 0 0) &&
  (let (pc,dc,wc,oC,sC) := profParams .p8_all5_mid; fastFitsAnyBook pc dc wc oC sC 80401854941202685 0 0) &&
  (let (pc,dc,wc,oC,sC) := profParams .p8_all5_mid; fastFitsAnyBook pc dc wc oC sC 16950768069890048 162 3933) &&
  (let (pc,dc,wc,oC,sC) := profParams .p8_all5_mid; fastFitsAnyBook pc dc wc oC sC 34063091324246119 0 0) &&
  (let (pc,dc,wc,oC,sC) := profParams .p8_all5_mid; fastFitsAnyBook pc dc wc oC sC 16039708450775917 150 2775) &&
  (let (pc,dc,wc,oC,sC) := profParams .p8_all5_mid; fastFitsAnyBook pc dc wc oC sC 11633769764610781 156 1904) &&
  (let (pc,dc,wc,oC,sC) := profParams .p8_all5_mid; fastFitsAnyBook pc dc wc oC sC 9757053669276352 174 1721) &&
  (let (pc,dc,wc,oC,sC) := profParams .p8_all5_mid; fastFitsAnyBook pc dc wc oC sC 5605273802212750 0 0)
) = true := by decide +kernel

/-! ### 4. Bounding-Box Verifier `checkBBox` & Soundness -/

structure Box where
  f : ℕ
  e : ℕ
  v : ℕ
  deriving DecidableEq

structure TagBox where
  tag : ℕ
  box : Box
  flags : ℕ := 0
  deriving DecidableEq

def maxBox : List TagBox → Box
  | [] => ⟨0, 0, 0⟩
  | x :: xs =>
    let b := maxBox xs
    ⟨max x.box.f b.f, max x.box.e b.e, max x.box.v b.v⟩

theorem le_maxBox {x : TagBox} {xs : List TagBox} (hx : x ∈ xs) :
    x.box.f ≤ (maxBox xs).f ∧ x.box.e ≤ (maxBox xs).e ∧ x.box.v ≤ (maxBox xs).v := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    simp only [maxBox]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact ⟨le_max_left _ _, le_max_left _ _, le_max_left _ _⟩
    · obtain ⟨hf, he, hv⟩ := ih hmem
      exact ⟨hf.trans (le_max_right _ _), he.trans (le_max_right _ _), hv.trans (le_max_right _ _)⟩

def isKilledSlot (kslot : Option ℕ) (sm : ℕ) : Bool :=
  match kslot with
  | none => false
  | some k => sm == (1 <<< k)

def sumBoxes (n_aff : ℕ) (kslot : Option ℕ) : List (ℕ × Box) → Box
  | [] => ⟨n_aff * 3616189873447977, 0, 0⟩
  | (sm, b) :: rest =>
    let r := sumBoxes n_aff kslot rest
    if isKilledSlot kslot sm then r else ⟨r.f + b.f, r.e + b.e, r.v + b.v⟩

theorem sumBoxes_mono (n_aff : ℕ) (kslot : Option ℕ)
    (l1 l2 : List (ℕ × Box))
    (hlen : l1.length = l2.length)
    (hsm : ∀ i (h1 : i < l1.length) (h2 : i < l2.length), (l1[i]'h1).1 = (l2[i]'h2).1)
    (hle : ∀ i (h1 : i < l1.length) (h2 : i < l2.length),
      (l1[i]'h1).2.f ≤ (l2[i]'h2).2.f ∧ (l1[i]'h1).2.e ≤ (l2[i]'h2).2.e ∧ (l1[i]'h1).2.v ≤ (l2[i]'h2).2.v) :
    (sumBoxes n_aff kslot l1).f ≤ (sumBoxes n_aff kslot l2).f ∧
    (sumBoxes n_aff kslot l1).e ≤ (sumBoxes n_aff kslot l2).e ∧
    (sumBoxes n_aff kslot l1).v ≤ (sumBoxes n_aff kslot l2).v := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => exact ⟨le_rfl, le_rfl, le_rfl⟩
    | cons _ _ => cases hlen
  | cons a1 t1 ih =>
    cases l2 with
    | nil => cases hlen
    | cons a2 t2 =>
      have hlen' : t1.length = t2.length := by simpa using hlen
      have hsm0 : a1.1 = a2.1 := hsm 0 (by simp) (by simp)
      have hle0 := hle 0 (by simp) (by simp)
      have hih := ih t2 hlen'
        (fun i h1 h2 => hsm (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))
        (fun i h1 h2 => hle (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))
      simp only [sumBoxes, hsm0]
      split_ifs
      · exact hih
      · exact ⟨Nat.add_le_add hih.1 hle0.1, Nat.add_le_add hih.2.1 hle0.2.1, Nat.add_le_add hih.2.2 hle0.2.2⟩

def profCoversBBoxes (n_aff : ℕ) (part : List ℕ) (sets : List (List TagBox))
    (bboxes : List Box) (pid : ProfId) : Bool :=
  let (pc, dc, wc, oC, sC) := profParams pid
  let kslot := profKilledSlot pid
  let okA6 := match pid with
    | .p4_killH3 => (part.zip sets).all (fun (sm, ts) =>
        if sm == 8 then ts.all (fun tb => tb.tag == 6 || tb.tag == 7) else true)
    | _ => true
  let okFlags :=
    let rD := profReqD pid; let r24 := profReq24 pid; let r26 := profReq26 pid
    if rD == 0 && r24 == 0 && r26 == 0 then true
    else (part.zip sets).all (fun (sm, ts) =>
      let needD  := (rD &&& sm) != 0
      let need24 := (r24 &&& sm) != 0
      let need26 := (r26 &&& sm) != 0
      if !needD && !need24 && !need26 then true
      else ts.all (fun tb =>
        (!needD || ((tb.flags &&& 1) != 0)) &&
        (!need24 || ((tb.flags &&& 2) != 0)) &&
        (!need26 || ((tb.flags &&& 4) != 0))))
  let tot := sumBoxes n_aff kslot (part.zip bboxes)
  okA6 && okFlags && fastFitsAnyBook pc dc wc oC sC tot.f tot.e tot.v

def findLongestIdxAux : ℕ → Option (ℕ × ℕ) → List (List TagBox) → Option ℕ
  | _, best, [] => best.map Prod.fst
  | i, best, s :: rest =>
    let n := s.length
    let best' :=
      if 1 < n then
        match best with
        | none => some (i, n)
        | some (_, bn) => if bn < n then some (i, n) else best
      else best
    findLongestIdxAux (i + 1) best' rest

def findLongestIdx (sets : List (List TagBox)) : Option ℕ :=
  findLongestIdxAux 0 none sets

def splitAtMid (l : List TagBox) : List TagBox × List TagBox :=
  let m := l.length / 2
  (l.take m, l.drop m)

def checkBBox : ℕ → List ProfId → ℕ → List ℕ → List (List TagBox) → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, bprofs, n_aff, part, sets =>
    let bboxes := sets.map maxBox
    if bprofs.any (profCoversBBoxes n_aff part sets bboxes) then true
    else
      match findLongestIdx sets with
      | none => false
      | some idx =>
        let (s1, s2) := splitAtMid (sets.getD idx [])
        checkBBox fuel bprofs n_aff part (sets.set idx s1) &&
        checkBBox fuel bprofs n_aff part (sets.set idx s2)

def profClosesConcrete (n_aff : ℕ) (part : List ℕ) (xs : List TagBox) (pid : ProfId) : Bool :=
  let (pc, dc, wc, oC, sC) := profParams pid
  let kslot := profKilledSlot pid
  let okA6 := match pid with
    | .p4_killH3 => (part.zip xs).all (fun (sm, tb) =>
        if sm == 8 then tb.tag == 6 || tb.tag == 7 else true)
    | _ => true
  let okFlags :=
    let rD := profReqD pid; let r24 := profReq24 pid; let r26 := profReq26 pid
    if rD == 0 && r24 == 0 && r26 == 0 then true
    else (part.zip xs).all (fun (sm, tb) =>
      let needD  := (rD &&& sm) != 0
      let need24 := (r24 &&& sm) != 0
      let need26 := (r26 &&& sm) != 0
      if !needD && !need24 && !need26 then true
      else
        (!needD || ((tb.flags &&& 1) != 0)) &&
        (!need24 || ((tb.flags &&& 2) != 0)) &&
        (!need26 || ((tb.flags &&& 4) != 0)))
  let tot := sumBoxes n_aff kslot (part.zip (xs.map TagBox.box))
  okA6 && okFlags && fitsAnyBook pc dc wc oC sC tot.f tot.e tot.v

theorem profClosesConcrete_of_covers {n_aff : ℕ} {part : List ℕ} {sets : List (List TagBox)}
    {xs : List TagBox} {pid : ProfId}
    (hlen : xs.length = sets.length)
    (hmem : ∀ i (h1 : i < xs.length) (h2 : i < sets.length), xs[i]'h1 ∈ sets[i]'h2)
    (hcov : profCoversBBoxes n_aff part sets (sets.map maxBox) pid = true) :
    profClosesConcrete n_aff part xs pid = true := by
  unfold profCoversBBoxes at hcov
  unfold profClosesConcrete
  simp only [Bool.and_eq_true] at hcov ⊢
  obtain ⟨⟨hA6, hFl⟩, hFit⟩ := hcov
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · by_cases hpid : pid = .p4_killH3
    · subst hpid
      dsimp only at hA6 ⊢
      rw [List.all_eq_true] at hA6 ⊢
      intro p hp
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
      have hi_p : i < part.length := by simp at hi; omega
      have hi_x : i < xs.length := by simp at hi; omega
      have hi_s : i < sets.length := by omega
      have hmem_z : (part[i]'hi_p, sets[i]'hi_s) ∈ part.zip sets := by
        have hi_z : i < (part.zip sets).length := by simp; omega
        have := List.getElem_mem hi_z
        simpa [List.getElem_zip] using this
      have h1 := hA6 _ hmem_z
      simp only [List.getElem_zip] at h1 ⊢
      split_ifs at h1 ⊢ with h8
      · exact List.all_eq_true.mp h1 _ (hmem i hi_x hi_s)
      · rfl
    · cases pid <;> first | exact (hpid rfl).elim | exact hA6
  · split_ifs at hFl ⊢ with h0
    · rfl
    · rw [List.all_eq_true] at hFl ⊢
      intro p hp
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
      have hi_p : i < part.length := by simp at hi; omega
      have hi_x : i < xs.length := by simp at hi; omega
      have hi_s : i < sets.length := by omega
      have hmem_z : (part[i]'hi_p, sets[i]'hi_s) ∈ part.zip sets := by
        have hi_z : i < (part.zip sets).length := by simp; omega
        have := List.getElem_mem hi_z
        simpa [List.getElem_zip] using this
      have h1 := hFl _ hmem_z
      simp only [List.getElem_zip] at h1 ⊢
      split_ifs at h1 ⊢ with hn
      · rfl
      · exact List.all_eq_true.mp h1 _ (hmem i hi_x hi_s)
  · have hfast := fitsAnyBook_of_fast hFit
    have hsum := sumBoxes_mono n_aff (profKilledSlot pid)
      (part.zip (xs.map TagBox.box)) (part.zip (sets.map maxBox))
      (by simp [hlen])
      (fun i h1 h2 => by simp [List.getElem_zip])
      (fun i h1 h2 => by
        have hi_x : i < xs.length := by simp at h1; omega
        have hi_s : i < sets.length := by omega
        simpa [List.getElem_zip] using le_maxBox (hmem i hi_x hi_s))
    exact fitsAnyBook_mono hsum.1 hsum.2.1 hsum.2.2 hfast

theorem exists_prof_of_checkBBox (fuel : ℕ) (bprofs : List ProfId) (n_aff : ℕ)
    (part : List ℕ) (sets : List (List TagBox))
    (hchk : checkBBox fuel bprofs n_aff part sets = true)
    (xs : List TagBox) (hlen : xs.length = sets.length)
    (hmem : ∀ i (h1 : i < xs.length) (h2 : i < sets.length), xs[i]'h1 ∈ sets[i]'h2) :
    ∃ pid ∈ bprofs, profClosesConcrete n_aff part xs pid = true := by
  induction fuel generalizing sets with
  | zero => simp [checkBBox] at hchk
  | succ f ih =>
    unfold checkBBox at hchk
    dsimp only at hchk
    split at hchk
    · rename_i hany
      obtain ⟨pid, hpid, hcov⟩ := List.any_eq_true.mp hany
      exact ⟨pid, hpid, profClosesConcrete_of_covers hlen hmem hcov⟩
    · split at hchk
      · cases hchk
      · rename_i idx _
        simp only [Bool.and_eq_true] at hchk
        obtain ⟨h1, h2⟩ := hchk
        by_cases hidx : idx < sets.length
        · have hx_in : xs[idx]'(by omega) ∈ (sets[idx]'hidx) := hmem idx (by omega) hidx
          have hgetD : sets.getD idx [] = sets[idx]'hidx := by simp [List.getD, hidx]
          have hsplit : (sets.getD idx []) = (splitAtMid (sets.getD idx [])).1 ++ (splitAtMid (sets.getD idx [])).2 := by
            simp [splitAtMid, List.take_append_drop]
          rw [← hgetD, hsplit, List.mem_append] at hx_in
          rcases hx_in with hin1 | hin2
          · apply ih (sets.set idx (splitAtMid (sets.getD idx [])).1) h1 (by simpa using hlen)
            intro i hi1 hi2
            by_cases heq : i = idx
            · subst heq; simpa [List.getElem_set_self] using hin1
            · rw [List.getElem_set_ne (Ne.symm heq)]; exact hmem i hi1 (by simpa using hi2)
          · apply ih (sets.set idx (splitAtMid (sets.getD idx [])).2) h2 (by simpa using hlen)
            intro i hi1 hi2
            by_cases heq : i = idx
            · subst heq; simpa [List.getElem_set_self] using hin2
            · rw [List.getElem_set_ne (Ne.symm heq)]; exact hmem i hi1 (by simpa using hi2)
        · have hset : sets.set idx (splitAtMid (sets.getD idx [])).1 = sets :=
            List.set_eq_of_length_le (Nat.le_of_not_lt hidx)
          rw [hset] at h1
          exact ih sets h1 hlen hmem

/-! ### 5. Canonical RGS Partition Enumeration & Case I-1 / Case I-2 Solo Verification -/

def max5 (r0 r1 r2 r3 r4 : Fin 6) : ℕ :=
  max r0.val (max r1.val (max r2.val (max r3.val r4.val)))

def isRGS (r0 r1 r2 r3 r4 : Fin 6) : Bool :=
  decide (r0.val ≤ 1) &&
  decide (r1.val ≤ r0.val + 1) &&
  decide (r2.val ≤ max r0.val r1.val + 1) &&
  decide (r3.val ≤ max r0.val (max r1.val r2.val) + 1) &&
  decide (r4.val ≤ max r0.val (max r1.val (max r2.val r3.val)) + 1)

def smaskForPrime (r0 r1 r2 r3 r4 : Fin 6) (lbl : ℕ) : ℕ :=
  (if r0.val == lbl then 1 else 0) +
  (if r1.val == lbl then 2 else 0) +
  (if r2.val == lbl then 4 else 0) +
  (if r3.val == lbl then 8 else 0) +
  (if r4.val == lbl then 16 else 0)

def partOfRGS (r0 r1 r2 r3 r4 : Fin 6) : List ℕ :=
  (List.range (max5 r0 r1 r2 r3 r4)).map (fun i => smaskForPrime r0 r1 r2 r3 r4 (i + 1))

def pop5 (mask : ℕ) : ℕ :=
  ((mask >>> 0) &&& 1) + ((mask >>> 1) &&& 1) + ((mask >>> 2) &&& 1) +
  ((mask >>> 3) &&& 1) + ((mask >>> 4) &&& 1)

def nonaffMask (part : List ℕ) : ℕ := part.foldl (· ||| ·) 0

def heavySlotsMask (part : List ℕ) (hmask : ℕ) : ℕ :=
  (part.zip (List.range part.length)).foldl
    (fun acc (sm, i) => if ((hmask >>> i) &&& 1) == 1 then acc ||| sm else acc) 0

def smaxMask (smask a : ℕ) : ℕ :=
  let f0 := if (smask &&& 1) != 0 then forbidCutoff 0 a - 1 else 99
  let f1 := if (smask &&& 2) != 0 then forbidCutoff 1 a - 1 else 99
  let f2 := if (smask &&& 4) != 0 then forbidCutoff 2 a - 1 else 99
  let f3 := if (smask &&& 8) != 0 then forbidCutoff 3 a - 1 else 99
  let f4 := if (smask &&& 16) != 0 then forbidCutoff 4 a - 1 else 99
  min f0 (min f1 (min f2 (min f3 f4)))

def heavyMinOf : ℕ → ℕ
  | 2 => 19 | 3 => 11 | 4 => 10 | 5 => 8 | 6 => 7 | 7 => 1 | _ => 99

def nonSoloCandidates (part : List ℕ) (hmask f_p4 f_pw4 f_pd4 f_pw5 f_pd5 : ℕ) : List (List TagBox) :=
  let use5 := decide (2 ≤ pop5 hmask)
  (part.zip (List.range part.length)).map (fun (sm, i) =>
    let amask := 31 - sm
    let ih := ((hmask >>> i) &&& 1) == 1
    let p4 := i != f_p4
    let pw4 := i != f_pw4
    let pd4 := i != f_pd4
    if !ih then
      let r := lightLookup amask p4 pw4 pd4
      [⟨0, ⟨r.fee, 0, 0⟩, 0⟩]
    else
      let (pw, pd, u5) :=
        if use5 && (i != f_pw5 || i != f_pd5) then (i != f_pw5, i != f_pd5, true)
        else (pw4, pd4, false)
      ([2, 3, 4, 5, 6, 7] : List ℕ).filterMap (fun a =>
        let smax := smaxMask sm a
        if heavyMinOf a ≤ smax then
          let r := heavyLookup amask p4 pw pd u5 a smax
          some ⟨a, ⟨r.fee, r.eStop, r.vStop⟩, 0⟩
        else none))

def soundNonSoloProfs : List ProfId :=
  [.p0_raw, .p1_killH0, .p2_killH1, .p4_killH3,
   .pC_h0H, .pC_h1H, .pC_h4H, .pC_h01H, .pC_h04H, .pC_h14H, .pC_h0234H,
   .pC_kH0_h14H, .pC_kH1_h24H, .pC_kH1_h0234H]

def soundSoloProfs : List ProfId :=
  [.p0_raw, .p1_killH0, .p2_killH1,
   .pC_h0H, .pC_h1H, .pC_h4H, .pC_h01H, .pC_h04H, .pC_h14H, .pC_h0234H,
   .pC_h234D, .pC_h234_24, .pC_t0_234_24, .pC_h0H_234_24, .pC_h0H_234_26,
   .pC_kH0_h14H, .pC_kH1_h24H, .pC_kH1_h0234H, .pC_kH1_h234D, .pC_kH1_h0H_234_24]

def profAllowedForPart (part : List ℕ) (hmask : ℕ) (pid : ProfId) : Bool :=
  let nonaff := nonaffMask part
  let hslots := heavySlotsMask part hmask
  let okKill := match profKilledSlot pid with
    | none => true
    | some k => part.contains (1 <<< k)
  let okT1  := (profReqT1 pid &&& nonaff) == profReqT1 pid
  let okHvy := (profReqHvy pid &&& hslots) == profReqHvy pid
  okKill && okT1 && okHvy

def hasSoloPrime (part : List ℕ) (hmask f_pw4 f_pd4 f_pw5 f_pd5 : ℕ) : Bool :=
  let use5 := decide (2 ≤ pop5 hmask)
  (part.zip (List.range part.length)).any (fun (sm, i) =>
    (((hmask >>> i) &&& 1) == 1) && (i == f_pw4) && (i == f_pd4) &&
    (!use5 || (i == f_pw5 && i == f_pd5)) && decide (31 - sm ≤ 3))

def checkOneNonSolo (part : List ℕ) (hmask f_p4 f_pw4 f_pd4 f_pw5 f_pd5 : ℕ) : Bool :=
  if hasSoloPrime part hmask f_pw4 f_pd4 f_pw5 f_pd5 then true
  else
    let n_aff := 5 - pop5 (nonaffMask part)
    let bprofs := soundNonSoloProfs.filter (profAllowedForPart part hmask)
    let sets := nonSoloCandidates part hmask f_p4 f_pw4 f_pd4 f_pw5 f_pd5
    checkBBox 20 bprofs n_aff part sets

def checkPartNonSolo (part : List ℕ) : Bool :=
  let m := part.length
  (List.range (1 <<< m)).all (fun hmask =>
    let use5 := decide (2 ≤ pop5 hmask)
    let hIdxs := (List.range m).filter (fun i => ((hmask >>> i) &&& 1) == 1)
    let lIdxs := (List.range m).filter (fun i => ((hmask >>> i) &&& 1) == 0)
    if !use5 then
      (List.range m).all (fun f_p4 =>
        (List.range m).all (fun f_pw4 =>
          (List.range m).all (fun f_pd4 =>
            checkOneNonSolo part hmask f_p4 f_pw4 f_pd4 0 0)))
    else
      (List.range m).all (fun f_p4 =>
        hIdxs.all (fun f_pw5 =>
          hIdxs.all (fun f_pd5 =>
            (f_pw5 :: m :: lIdxs).all (fun f_pw4 =>
              (f_pd5 :: m :: lIdxs).all (fun f_pd4 =>
                checkOneNonSolo part hmask f_p4 f_pw4 f_pd4 f_pw5 f_pd5))))))

def checkCaseI1One (smask : ℕ) : Bool :=
  let amask := 31 - smask
  let n_aff := pop5 amask
  if smask == 1 then
    let (pc,dc,wc,oC,sC) := profParams .p1_killH0
    fastFitsAnyBook pc dc wc oC sC (n_aff * 3616189873447977) 0 0
  else if smask == 2 then
    let (pc,dc,wc,oC,sC) := profParams .p2_killH1
    fastFitsAnyBook pc dc wc oC sC (n_aff * 3616189873447977) 0 0
  else if amask ≤ 3 then
    let ivls := soloLightIvls amask ++ soloHeavyIvls amask smask
    ivls.all (fun iv =>
      let ih := decide (heavyMinOf iv.a ≤ iv.slo)
      let bprofs := soundSoloProfs.filter (fun pid =>
        (profKilledSlot pid).isNone &&
        ((profReqT1 pid &&& smask) == profReqT1 pid) &&
        (if ih then (profReqHvy pid &&& smask) == profReqHvy pid else profReqHvy pid == 0) &&
        (if (iv.flags &&& 1) != 0 then (profReqD pid &&& smask) == profReqD pid else profReqD pid == 0) &&
        (if (iv.flags &&& 2) != 0 then (profReq24 pid &&& smask) == profReq24 pid else profReq24 pid == 0) &&
        (if (iv.flags &&& 4) != 0 then (profReq26 pid &&& smask) == profReq26 pid else profReq26 pid == 0))
      bprofs.any (fun pid =>
        let (pc,dc,wc,oC,sC) := profParams pid
        fastFitsAnyBook pc dc wc oC sC (n_aff * 3616189873447977 + iv.fee) iv.eStop iv.vStop))
  else
    let rL := lightLookup amask false false false
    let okL :=
      let (pc,dc,wc,oC,sC) := profParams .p0_raw
      fastFitsAnyBook pc dc wc oC sC (n_aff * 3616189873447977 + rL.fee) 0 0
    let okH := ([2, 3, 4, 5, 6, 7] : List ℕ).all (fun a =>
      let smax := smaxMask smask a
      if heavyMinOf a ≤ smax then
        let rH := heavyLookup amask false false false false a smax
        let bprofs := soundNonSoloProfs.filter (fun pid =>
          (profKilledSlot pid).isNone &&
          ((profReqT1 pid &&& smask) == profReqT1 pid) &&
          ((profReqHvy pid &&& smask) == profReqHvy pid))
        bprofs.any (fun pid =>
          let (pc,dc,wc,oC,sC) := profParams pid
          fastFitsAnyBook pc dc wc oC sC (n_aff * 3616189873447977 + rH.fee) rH.eStop rH.vStop)
      else true)
    okL && okH

theorem caseI1_all_ok : ((List.range 30).map (· + 1)).all checkCaseI1One = true := by decide +kernel

def soloPartitions : List (List ℕ) :=
  [[1, 30], [29, 2], [3, 28], [1, 28], [2, 28], [1, 2, 28]]

def soloCandidates (part : List ℕ) (hmask f_p4 f_pw f_pd : ℕ) (skipSpecial26 : Bool) : List (List TagBox) :=
  let use5 := decide (2 ≤ pop5 hmask)
  (part.zip (List.range part.length)).map (fun (sm, i) =>
    let amask := 31 - sm
    let ih := ((hmask >>> i) &&& 1) == 1
    let p4 := i != f_p4
    let pw := i != f_pw
    let pd := i != f_pd
    if !ih then
      let r := lightLookup amask p4 pw pd
      [⟨0, ⟨r.fee, 0, 0⟩, 0⟩]
    else if !pw && !pd && decide (amask ≤ 3) then
      (soloHeavyIvls amask sm).filterMap (fun iv =>
        if skipSpecial26 && iv.a == 2 && iv.slo == 26 && iv.shi == 26 && iv.kind == .norm then none
        else some ⟨iv.a, ⟨iv.fee, iv.eStop, iv.vStop⟩, iv.flags⟩)
    else
      ([2, 3, 4, 5, 6, 7] : List ℕ).filterMap (fun a =>
        let smax := smaxMask sm a
        if heavyMinOf a ≤ smax then
          let r := heavyLookup amask p4 pw pd use5 a smax
          some ⟨a, ⟨r.fee, r.eStop, r.vStop⟩, 0⟩
        else none))

def checkPartSolo (part : List ℕ) : Bool :=
  let m := part.length
  let isSpec := decide (part = [1, 28])
  (List.range (1 <<< m)).all (fun hmask =>
    (List.range m).all (fun f_p4 =>
      (List.range m).all (fun f_pw =>
        (List.range m).all (fun f_pd =>
          if !hasSoloPrime part hmask f_pw f_pd f_pw f_pd then true
          else
            let n_aff := 5 - pop5 (nonaffMask part)
            let bprofs := soundSoloProfs.filter (profAllowedForPart part hmask)
            let sets := soloCandidates part hmask f_p4 f_pw f_pd (isSpec && decide (hmask = 3))
            checkBBox 20 bprofs n_aff part sets))))

theorem caseI2_solo_ok : soloPartitions.all checkPartSolo = true := by decide +kernel

def specialSplit_ok : Bool :=
  let s1 := (2250283105683282, 217, 3404)
  let (pcA,dcA,wcA,oCA,sCA) := profParams .pC_h0H_234_26
  let (pcB,dcB,wcB,oCB,sCB) := profParams .pC_h0_3700_234_26
  let chk := fun (pc dc wc oC sC f e v : ℕ) =>
    fastFitsAnyBook pc dc wc oC sC (3616189873447977 + f + s1.1) (e + s1.2.1) (v + s1.2.2)
  chk pcA dcA wcA oCA sCA extraEntry_a2s29.fee extraEntry_a2s29.eStop extraEntry_a2s29.vStop &&
  chk pcB dcB wcB oCB sCB 1897537146243505 28 690 &&
  chk pcA dcA wcA oCA sCA extraEntry_a3s24.fee extraEntry_a3s24.eStop extraEntry_a3s24.vStop &&
  chk pcB dcB wcB oCB sCB 2283222942534813 33 676 &&
  chk pcA dcA wcA oCA sCA extraEntry_a4s20.fee extraEntry_a4s20.eStop extraEntry_a4s20.vStop &&
  chk pcB dcB wcB oCB sCB 2379788093925629 38 628 &&
  chk pcA dcA wcA oCA sCA extraEntry_a5s11.fee extraEntry_a5s11.eStop extraEntry_a5s11.vStop &&
  chk pcB dcB wcB oCB sCB 2287231827985509 43 566 &&
  chk pcB dcB wcB oCB sCB 1923107808310951 48 483 &&
  chk pcB dcB wcB oCB sCB 5049291648574581 0 0

theorem specialSplit_holds : specialSplit_ok = true := by decide +kernel

def allPartitions : List (List ℕ) := [
  [8, 16], [4, 16], [12, 16], [4, 8], [20, 8], [4, 24], [4, 8, 16], [2, 16],
  [10, 16], [2, 8], [18, 8], [2, 24], [2, 8, 16], [6, 16], [14, 16], [6, 8],
  [22, 8], [6, 24], [6, 8, 16], [2, 4], [18, 4], [2, 20], [2, 4, 16], [10, 4],
  [26, 4], [10, 20], [10, 4, 16], [2, 12], [18, 12], [2, 28], [2, 12, 16], [2, 4, 8],
  [18, 4, 8], [2, 20, 8], [2, 4, 24], [2, 4, 8, 16], [1, 16], [9, 16], [1, 8], [17, 8],
  [1, 24], [1, 8, 16], [5, 16], [13, 16], [5, 8], [21, 8], [5, 24], [5, 8, 16],
  [1, 4], [17, 4], [1, 20], [1, 4, 16], [9, 4], [25, 4], [9, 20], [9, 4, 16],
  [1, 12], [17, 12], [1, 28], [1, 12, 16], [1, 4, 8], [17, 4, 8], [1, 20, 8], [1, 4, 24],
  [1, 4, 8, 16], [3, 16], [11, 16], [3, 8], [19, 8], [3, 24], [3, 8, 16], [7, 16],
  [15, 16], [7, 8], [23, 8], [7, 24], [7, 8, 16], [3, 4], [19, 4], [3, 20],
  [3, 4, 16], [11, 4], [27, 4], [11, 20], [11, 4, 16], [3, 12], [19, 12], [3, 28],
  [3, 12, 16], [3, 4, 8], [19, 4, 8], [3, 20, 8], [3, 4, 24], [3, 4, 8, 16], [1, 2], [17, 2],
  [1, 18], [1, 2, 16], [9, 2], [25, 2], [9, 18], [9, 2, 16], [1, 10], [17, 10],
  [1, 26], [1, 10, 16], [1, 2, 8], [17, 2, 8], [1, 18, 8], [1, 2, 24], [1, 2, 8, 16], [5, 2],
  [21, 2], [5, 18], [5, 2, 16], [13, 2], [29, 2], [13, 18], [13, 2, 16], [5, 10],
  [21, 10], [5, 26], [5, 10, 16], [5, 2, 8], [21, 2, 8], [5, 18, 8], [5, 2, 24], [5, 2, 8, 16],
  [1, 6], [17, 6], [1, 22], [1, 6, 16], [9, 6], [25, 6], [9, 22], [9, 6, 16],
  [1, 14], [17, 14], [1, 30], [1, 14, 16], [1, 6, 8], [17, 6, 8], [1, 22, 8], [1, 6, 24],
  [1, 6, 8, 16], [1, 2, 4], [17, 2, 4], [1, 18, 4], [1, 2, 20], [1, 2, 4, 16], [9, 2, 4], [25, 2, 4],
  [9, 18, 4], [9, 2, 20], [9, 2, 4, 16], [1, 10, 4], [17, 10, 4], [1, 26, 4], [1, 10, 20], [1, 10, 4, 16],
  [1, 2, 12], [17, 2, 12], [1, 18, 12], [1, 2, 28], [1, 2, 12, 16], [1, 2, 4, 8], [17, 2, 4, 8], [1, 18, 4, 8],
  [1, 2, 20, 8], [1, 2, 4, 24], [1, 2, 4, 8, 16]
]

theorem rgs_mem_allPartitions (r0 r1 r2 r3 r4 : Fin 6)
    (hrgs : isRGS r0 r1 r2 r3 r4 = true) (hm : 2 ≤ max5 r0 r1 r2 r3 r4) :
    partOfRGS r0 r1 r2 r3 r4 ∈ allPartitions := by
  have hall : (List.finRange 6).all (fun a0 =>
      (List.finRange 6).all (fun a1 =>
      (List.finRange 6).all (fun a2 =>
      (List.finRange 6).all (fun a3 =>
      (List.finRange 6).all (fun a4 =>
        if isRGS a0 a1 a2 a3 a4 && decide (2 ≤ max5 a0 a1 a2 a3 a4) then
          allPartitions.contains (partOfRGS a0 a1 a2 a3 a4)
        else true))))) = true := by decide +kernel
  have h0 := List.all_eq_true.mp hall r0 (List.mem_finRange r0)
  have h1 := List.all_eq_true.mp h0 r1 (List.mem_finRange r1)
  have h2 := List.all_eq_true.mp h1 r2 (List.mem_finRange r2)
  have h3 := List.all_eq_true.mp h2 r3 (List.mem_finRange r3)
  have h4 := List.all_eq_true.mp h3 r4 (List.mem_finRange r4)
  simp only [hrgs, hm, decide_true, Bool.and_true, ite_true, List.contains_eq_mem, decide_eq_true_eq] at h4
  exact h4

theorem solo_part_mem_soloPartitions (part : List ℕ) (hmem : part ∈ allPartitions)
    (hmask f_pw4 f_pd4 f_pw5 f_pd5 : ℕ) (hs : hasSoloPrime part hmask f_pw4 f_pd4 f_pw5 f_pd5 = true) :
    part ∈ soloPartitions := by
  have h1 : part.any (fun sm => decide (31 - sm ≤ 3)) = true := by
    unfold hasSoloPrime at hs
    obtain ⟨⟨sm, i⟩, hmi, hi⟩ := List.any_eq_true.mp hs
    simp only [Bool.and_eq_true] at hi
    refine List.any_eq_true.mpr ⟨sm, ?_, hi.2⟩
    obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hmi
    simp [List.getElem_zip] at hj hj_eq
    rw [← hj_eq.1]
    exact List.getElem_mem hj
  have hall : allPartitions.all (fun p =>
      if p.any (fun sm => decide (31 - sm ≤ 3)) then soloPartitions.contains p else true) = true := by
    decide +kernel
  have hp := List.all_eq_true.mp hall part hmem
  simp only [h1, ite_true, List.contains_eq_mem, decide_eq_true_eq] at hp
  exact hp

end Koala6971.Band2295.RescueTables

