import ProximityPrize.SubmissionLower.Band74M_WideShrink

namespace Band74M

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

namespace Koala6974.Band74M.WideProfiles
noncomputable section

open _root_.Lower6960 _root_.Research6969 Research6966
open K1_14 (Shape)
open P1_7_4 (Mass)
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)
open Koala6974.Band74M.WideShrink
  (Profile running_eq_table weightedBill_eq_of_table pointwise_of_checked
   pairedCap_le_witness fixedLimit_eq_sumNat rate_spec_of_fast running_eq_table_fast history_step_of_fast)

section Prof_syn_31_29_12
def syn_31_29_12 : Profile where
  helperShape := ![⟨348, 484, 109, 5783⟩, ⟨406, 565, 127, 8401⟩, ⟨537, 748, 169, 7833⟩, ⟨992, 1382, 311, 14302⟩, ⟨2987, 4164, 936, 49238⟩]
  historyTable := [
    ![16714, 212975, 973837, 5325225],
    ![9859, 146172, 712448, 4250906],
    ![9859, 146172, 712448, 3618731],
    ![9859, 140338, 712448, 3618731],
    ![3187, 43636, 307785, 1622402],
    ![2580, 43636, 307785, 1622402],
    ![2244, 21015, 182675, 703717],
    ![1820, 18888, 164310, 703717],
    ![1820, 18888, 164310, 703717],
    ![1313, 18888, 164310, 703717],
    ![1265, 14568, 135286, 691625],
    ![1265, 14568, 135286, 691625],
    ![1265, 14568, 135286, 691625],
    ![1265, 14568, 135286, 618904],
    ![1265, 14568, 135286, 618904],
    ![1265, 14568, 135286, 618904],
    ![1265, 14568, 135286, 618904],
    ![784, 7717, 81005, 332765],
    ![772, 7717, 81005, 332765],
    ![772, 7717, 81005, 332765],
    ![549, 6252, 57871, 291550],
    ![404, 6252, 57871, 291550],
    ![298, 6252, 57871, 291550],
    ![298, (240805254 / 52441 : ℚ), 43125, 232875],
    ![(215629994 / 786615 : ℚ), (240805254 / 52441 : ℚ), 43125, 232875]
  ]
  degreeRates := [357374663, 237329691, 474659382, 469548798, 169950500, 97490049, 60617012, 51504474, 52960602, 97978542, 44592731, 75768304, 82413902, 34189371, 123620853, 123620853, 75768304, 44670230, 26305018, 88997212, 71295391, 94240864, 267064908, 219995009, 146915440]
  heightRates := [969170, 1555773, 648962, 661072, 2240073, 4069483, 6662527, 7876087, 7651720, 4048821, 9126521, 5289711, 4849245, 11960719, 3169218, 3169218, 5289711, 9110514, 15605875, 4475685, 5635478, 4210683, 1361791, 1698607, 2624058]
  retainedCredit := ![49951249600000, 2787412164846, 749918261664, 4769688456]
  lossCap := 337145557052698492
  prefixCap := 339287052801822038
  degCap := 274
  widCap := 4591

private def syn_31_29_12_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![8401, 438, 127, 0],
  ![8401, 438, 127, 0],
  ![16802, 876, 254, 0],
  ![16802, 876, 254, 0],
  ![16802, 876, 254, 0],
  ![16802, 876, 254, 0],
  ![16802, 876, 254, 0],
  ![16802, 876, 254, 0],
  ![16802, 876, 254, 0],
  ![16802, 1158, 338, 0],
  ![16802, 1158, 338, 0],
  ![16802, 1158, 338, 0],
  ![16802, 1158, 338, 0],
  ![16802, 1158, 338, 0],
  ![23499, 1737, 507, 0],
  ![23499, 1737, 507, 0],
  ![23499, 1737, 507, 0],
  ![23499, 1737, 507, 0],
  ![23499, 1737, 507, 0],
  ![28604, 2142, 622, 0],
  ![39905, 2142, 622, 0],
  ![49238, 3228, 936, 0],
  ![147714, 9684, 2808, 0],
  ![182657, 9684, 2808, 0],
  ![340000, 9684, 2808, 0]
]
private def syn_31_29_12_seedTab (i : ℕ) : Mass := syn_31_29_12_seedTabList.getD i (fun _ => 0)
private theorem syn_31_29_12_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (syn_31_29_12.cutWeight 0) i k = syn_31_29_12_seedTab i k :=
  running_eq_table_fast 25 (syn_31_29_12.cutWeight 0) syn_31_29_12_seedTab (by decide) (by decide +kernel)
theorem syn_31_29_12_seedLimit_eq : syn_31_29_12.seedLimit = (736671598548952 / 786615 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (syn_31_29_12.cutWeight 0) syn_31_29_12.history syn_31_29_12_seedTab syn_31_29_12_seedRun]
  decide +kernel

private def syn_31_29_12_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 8401, 565],
  ![0, 0, 8401, 565],
  ![0, 0, 16802, 1130],
  ![0, 0, 16802, 1130],
  ![0, 0, 16802, 1130],
  ![0, 0, 16802, 1130],
  ![0, 0, 16802, 1130],
  ![0, 0, 16802, 1130],
  ![0, 0, 16802, 1130],
  ![0, 0, 16802, 1496],
  ![0, 0, 16802, 1496],
  ![0, 0, 16802, 1496],
  ![0, 0, 16802, 1496],
  ![0, 0, 16802, 1496],
  ![0, 0, 23499, 2244],
  ![0, 0, 23499, 2244],
  ![0, 0, 23499, 2244],
  ![0, 0, 23499, 2244],
  ![0, 0, 23499, 2244],
  ![0, 0, 28604, 2764],
  ![0, 0, 39905, 2764],
  ![0, 0, 49238, 4164],
  ![0, 0, 147714, 12492],
  ![0, 0, 182657, 12492],
  ![0, 0, 340000, 12492]
]
private def syn_31_29_12_pointTab (i : ℕ) : Mass := syn_31_29_12_pointTabList.getD i (fun _ => 0)
private theorem syn_31_29_12_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (syn_31_29_12.cutWeight 2) i k = syn_31_29_12_pointTab i k :=
  running_eq_table_fast 25 (syn_31_29_12.cutWeight 2) syn_31_29_12_pointTab (by decide) (by decide +kernel)
private theorem syn_31_29_12_pointLimit_eq : syn_31_29_12.pointLimit = 397627290700 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (syn_31_29_12.cutWeight 2) (fun _ => syn_31_29_12.initialMass) syn_31_29_12_pointTab syn_31_29_12_pointRun]
  decide +kernel

private def syn_31_29_12_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![3002304543863, 164672099564, 45386582201, 123084590],
  ![3002304543863, 164672099564, 45386582201, 197583171],
  ![7975226936364, 426705478156, 120563483028, 197583171],
  ![7975226936364, 426705478156, 120563483028, 197583171],
  ![7975226936364, 426705478156, 120563483028, 568978542],
  ![7975226936364, 426705478156, 120563483028, 687742627],
  ![7975226936364, 426705478156, 120563483028, 1125967063],
  ![7975226936364, 426705478156, 120563483028, 1125967063],
  ![7975226936364, 426705478156, 120563483028, 1293140680],
  ![7975226936364, 426705478156, 120563483028, 1368501498],
  ![7975226936364, 426705478156, 120563483028, 1368501498],
  ![7975226936364, 426705478156, 120563483028, 1645100121],
  ![7975226936364, 426705478156, 120563483028, 1645100121],
  ![7975226936364, 426705478156, 120563483028, 1645100121],
  ![7975226936364, 426705478156, 120563483028, 1645100121],
  ![7975226936364, 426705478156, 120563483028, 1645100121],
  ![7975226936364, 426705478156, 120563483028, 1645100121],
  ![7975226936364, 426705478156, 120563483028, 2833369854],
  ![7975226936364, 426705478156, 120563483028, 2833369854],
  ![7975226936364, 426705478156, 120563483028, 2833369854],
  ![7975226936364, 426705478156, 120563483028, 3505267316],
  ![7975226936364, 511535118546, 120563483028, 3941199288],
  ![39449225820312, 2787412164846, 749918261664, 3941199288],
  ![40183628358913, 2787412164846, 749918261664, 4769688456],
  ![49951249600000, 2787412164846, 749918261664, 4769688456]
]
private def syn_31_29_12_chTab (i : ℕ) : Mass := syn_31_29_12_chTabList.getD i (fun _ => 0)
private theorem syn_31_29_12_chRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running syn_31_29_12.chargedWeight i k = syn_31_29_12_chTab i k :=
  running_eq_table_fast 25 syn_31_29_12.chargedWeight syn_31_29_12_chTab (by decide) (by decide +kernel)

private def syn_31_29_12_frame : Koala6974.Band74M.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 212975, 973837, [(212975, 164672099564), (146172, 0), (146172, 262033378592), (140338, 0), (43636, 0), (43636, 0), (21015, 0), (18888, 0), (18888, 0), (18888, 0), (14568, 0), (14568, 0), (14568, 0), (14568, 0), (14568, 0), (14568, 0), (14568, 0), (7717, 0), (7717, 0), (7717, 0), (6252, 0), (6252, 84829640390), (6252, 2275877046300), ((240805254 / 52441 : ℚ), 0), ((240805254 / 52441 : ℚ), 0)], [(973837, 45386582201), (712448, 0), (712448, 75176900827), (712448, 0), (307785, 0), (307785, 0), (182675, 0), (164310, 0), (164310, 0), (164310, 0), (135286, 0), (135286, 0), (135286, 0), (135286, 0), (135286, 0), (135286, 0), (135286, 0), (81005, 0), (81005, 0), (81005, 0), (57871, 0), (57871, 0), (57871, 629354778636), (43125, 0), (43125, 0)]⟩
private def syn_31_29_12_v0 : Koala6974.Band74M.ExactRank.Vertex := ⟨0, 0, (2148747219927116 / 2753764575 : ℚ)⟩
private def syn_31_29_12_rest : List Koala6974.Band74M.ExactRank.Vertex := [
  ⟨261389, (13523853853027354327 / 268592440934400 : ℚ), 164672099564⟩,
  ⟨915966, 206723, (1523980617432313200716 / 2753764575 : ℚ)⟩,
  ⟨973837, 206723, (1648330322626830499916 / 2753764575 : ℚ)⟩
]
private theorem syn_31_29_12_pointwise : syn_31_29_12.Pointwise :=
  pointwise_of_checked syn_31_29_12 syn_31_29_12_chTab syn_31_29_12_chRun syn_31_29_12_frame syn_31_29_12_v0 syn_31_29_12_rest 222312277712262739
    (by decide +kernel) (by decide +kernel) (by rw [syn_31_29_12_seedLimit_eq]; decide +kernel)

private theorem syn_31_29_12_history_step (i : Fin 24) (k : Fin 4) :
    let j : Fin 25 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (syn_31_29_12.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (syn_31_29_12.movingShape j) (WideData.reserve j) true k) ≤
      syn_31_29_12.history (i.val + 1) k :=
  history_step_of_fast syn_31_29_12 [some 0, some 0, some 0, some 0, none, none, none, some 0, none, some 0, none, none, some 0, some 0, some 1, some 1, some 0, none, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, none, none, none, some 0, some 0, some 4, some 4, none, none, none, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 7, some 6, some 0, none, none, none, none, none, none, none, some 1, some 1, some 14, some 14, some 2, none, none, none, some 4, none, none, none, none, some 14, some 85, some 83, some 14, none, none, none] (by decide +kernel) i k

theorem syn_31_29_12_valid : syn_31_29_12.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := syn_31_29_12_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [syn_31_29_12_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast syn_31_29_12 _ syn_31_29_12_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := syn_31_29_12_pointwise
  fee_bound := by unfold Profile.totalFee; rw [syn_31_29_12_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_syn_31_29_12

section Prof_syn_31_29_13
def syn_31_29_13 : Profile where
  helperShape := ![⟨348, 484, 109, 4943⟩, ⟨406, 565, 127, 8401⟩, ⟨537, 748, 169, 7833⟩, ⟨992, 1382, 311, 14302⟩, ⟨2987, 4164, 936, 49238⟩]
  historyTable := [
    ![16714, 212975, 973837, 5325225],
    ![9859, 146172, 712448, 4250906],
    ![9859, 146172, 712448, 3618731],
    ![9859, 140338, 712448, 3618731],
    ![3187, 43636, 307785, 1622402],
    ![2580, 43636, 307785, 1622402],
    ![2244, 21015, 182675, 703717],
    ![1820, 18888, 164310, 703717],
    ![1820, 18888, 164310, 703717],
    ![1313, 18888, 164310, 703717],
    ![1265, 14568, 135286, 691625],
    ![1265, 14568, 135286, 691625],
    ![1265, 14568, 135286, 691625],
    ![1265, 14568, 135286, 618904],
    ![1265, 14568, 135286, 618904],
    ![1265, 14568, 135286, 618904],
    ![1265, 14568, 135286, 618904],
    ![784, 7717, 81005, 332765],
    ![772, 7717, 81005, 332765],
    ![772, 7717, 81005, 332765],
    ![549, 6252, 57871, 291550],
    ![404, 6252, 57871, 291550],
    ![298, 6252, 57871, 291550],
    ![298, (240805254 / 52441 : ℚ), 43125, 232875],
    ![(215629994 / 786615 : ℚ), (240805254 / 52441 : ℚ), 43125, 232875]
  ]
  degreeRates := [357374663, 237329691, 474659382, 469548798, 169950500, 97490049, 60617012, 51504474, 52960602, 97978542, 44592731, 75768304, 82413902, 34189371, 123620853, 123620853, 75768304, 44670230, 26305018, 88997212, 71295391, 94240864, 267064908, 219995009, 146915440]
  heightRates := [969170, 1555773, 648962, 661072, 2240073, 4069483, 6662527, 7876087, 7651720, 4048821, 9126521, 5289711, 4849245, 11960719, 3169218, 3169218, 5289711, 9110514, 15605875, 4475685, 5635478, 4210683, 1361791, 1698607, 2624058]
  retainedCredit := ![49951249600000, 2787412164846, 749918261664, 4769688456]
  lossCap := 337145557052698492
  prefixCap := 339287052801822038
  degCap := 274
  widCap := 4591

private def syn_31_29_13_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![8401, 438, 127, 0],
  ![8401, 438, 127, 0],
  ![16802, 876, 254, 0],
  ![16802, 876, 254, 0],
  ![16802, 876, 254, 0],
  ![16802, 876, 254, 0],
  ![16802, 876, 254, 0],
  ![16802, 876, 254, 0],
  ![16802, 876, 254, 0],
  ![16802, 1158, 338, 0],
  ![16802, 1158, 338, 0],
  ![16802, 1158, 338, 0],
  ![16802, 1158, 338, 0],
  ![16802, 1158, 338, 0],
  ![23499, 1737, 507, 0],
  ![23499, 1737, 507, 0],
  ![23499, 1737, 507, 0],
  ![23499, 1737, 507, 0],
  ![23499, 1737, 507, 0],
  ![28604, 2142, 622, 0],
  ![39905, 2142, 622, 0],
  ![49238, 3228, 936, 0],
  ![147714, 9684, 2808, 0],
  ![182657, 9684, 2808, 0],
  ![340000, 9684, 2808, 0]
]
private def syn_31_29_13_seedTab (i : ℕ) : Mass := syn_31_29_13_seedTabList.getD i (fun _ => 0)
private theorem syn_31_29_13_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (syn_31_29_13.cutWeight 0) i k = syn_31_29_13_seedTab i k :=
  running_eq_table_fast 25 (syn_31_29_13.cutWeight 0) syn_31_29_13_seedTab (by decide) (by decide +kernel)
theorem syn_31_29_13_seedLimit_eq : syn_31_29_13.seedLimit = (736671598548952 / 786615 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (syn_31_29_13.cutWeight 0) syn_31_29_13.history syn_31_29_13_seedTab syn_31_29_13_seedRun]
  decide +kernel

private def syn_31_29_13_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 8401, 565],
  ![0, 0, 8401, 565],
  ![0, 0, 16802, 1130],
  ![0, 0, 16802, 1130],
  ![0, 0, 16802, 1130],
  ![0, 0, 16802, 1130],
  ![0, 0, 16802, 1130],
  ![0, 0, 16802, 1130],
  ![0, 0, 16802, 1130],
  ![0, 0, 16802, 1496],
  ![0, 0, 16802, 1496],
  ![0, 0, 16802, 1496],
  ![0, 0, 16802, 1496],
  ![0, 0, 16802, 1496],
  ![0, 0, 23499, 2244],
  ![0, 0, 23499, 2244],
  ![0, 0, 23499, 2244],
  ![0, 0, 23499, 2244],
  ![0, 0, 23499, 2244],
  ![0, 0, 28604, 2764],
  ![0, 0, 39905, 2764],
  ![0, 0, 49238, 4164],
  ![0, 0, 147714, 12492],
  ![0, 0, 182657, 12492],
  ![0, 0, 340000, 12492]
]
private def syn_31_29_13_pointTab (i : ℕ) : Mass := syn_31_29_13_pointTabList.getD i (fun _ => 0)
private theorem syn_31_29_13_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (syn_31_29_13.cutWeight 2) i k = syn_31_29_13_pointTab i k :=
  running_eq_table_fast 25 (syn_31_29_13.cutWeight 2) syn_31_29_13_pointTab (by decide) (by decide +kernel)
private theorem syn_31_29_13_pointLimit_eq : syn_31_29_13.pointLimit = 397627290700 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (syn_31_29_13.cutWeight 2) (fun _ => syn_31_29_13.initialMass) syn_31_29_13_pointTab syn_31_29_13_pointRun]
  decide +kernel

private def syn_31_29_13_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![3002304543863, 164672099564, 45386582201, 123084590],
  ![3002304543863, 164672099564, 45386582201, 197583171],
  ![7975226936364, 426705478156, 120563483028, 197583171],
  ![7975226936364, 426705478156, 120563483028, 197583171],
  ![7975226936364, 426705478156, 120563483028, 568978542],
  ![7975226936364, 426705478156, 120563483028, 687742627],
  ![7975226936364, 426705478156, 120563483028, 1125967063],
  ![7975226936364, 426705478156, 120563483028, 1125967063],
  ![7975226936364, 426705478156, 120563483028, 1293140680],
  ![7975226936364, 426705478156, 120563483028, 1368501498],
  ![7975226936364, 426705478156, 120563483028, 1368501498],
  ![7975226936364, 426705478156, 120563483028, 1645100121],
  ![7975226936364, 426705478156, 120563483028, 1645100121],
  ![7975226936364, 426705478156, 120563483028, 1645100121],
  ![7975226936364, 426705478156, 120563483028, 1645100121],
  ![7975226936364, 426705478156, 120563483028, 1645100121],
  ![7975226936364, 426705478156, 120563483028, 1645100121],
  ![7975226936364, 426705478156, 120563483028, 2833369854],
  ![7975226936364, 426705478156, 120563483028, 2833369854],
  ![7975226936364, 426705478156, 120563483028, 2833369854],
  ![7975226936364, 426705478156, 120563483028, 3505267316],
  ![7975226936364, 511535118546, 120563483028, 3941199288],
  ![39449225820312, 2787412164846, 749918261664, 3941199288],
  ![40183628358913, 2787412164846, 749918261664, 4769688456],
  ![49951249600000, 2787412164846, 749918261664, 4769688456]
]
private def syn_31_29_13_chTab (i : ℕ) : Mass := syn_31_29_13_chTabList.getD i (fun _ => 0)
private theorem syn_31_29_13_chRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running syn_31_29_13.chargedWeight i k = syn_31_29_13_chTab i k :=
  running_eq_table_fast 25 syn_31_29_13.chargedWeight syn_31_29_13_chTab (by decide) (by decide +kernel)

private def syn_31_29_13_frame : Koala6974.Band74M.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 212975, 973837, [(212975, 164672099564), (146172, 0), (146172, 262033378592), (140338, 0), (43636, 0), (43636, 0), (21015, 0), (18888, 0), (18888, 0), (18888, 0), (14568, 0), (14568, 0), (14568, 0), (14568, 0), (14568, 0), (14568, 0), (14568, 0), (7717, 0), (7717, 0), (7717, 0), (6252, 0), (6252, 84829640390), (6252, 2275877046300), ((240805254 / 52441 : ℚ), 0), ((240805254 / 52441 : ℚ), 0)], [(973837, 45386582201), (712448, 0), (712448, 75176900827), (712448, 0), (307785, 0), (307785, 0), (182675, 0), (164310, 0), (164310, 0), (164310, 0), (135286, 0), (135286, 0), (135286, 0), (135286, 0), (135286, 0), (135286, 0), (135286, 0), (81005, 0), (81005, 0), (81005, 0), (57871, 0), (57871, 0), (57871, 629354778636), (43125, 0), (43125, 0)]⟩
private def syn_31_29_13_v0 : Koala6974.Band74M.ExactRank.Vertex := ⟨0, 0, (2148747219927116 / 2753764575 : ℚ)⟩
private def syn_31_29_13_rest : List Koala6974.Band74M.ExactRank.Vertex := [
  ⟨261389, (13523853853027354327 / 268592440934400 : ℚ), 164672099564⟩,
  ⟨915966, 206723, (1523980617432313200716 / 2753764575 : ℚ)⟩,
  ⟨973837, 206723, (1648330322626830499916 / 2753764575 : ℚ)⟩
]
private theorem syn_31_29_13_pointwise : syn_31_29_13.Pointwise :=
  pointwise_of_checked syn_31_29_13 syn_31_29_13_chTab syn_31_29_13_chRun syn_31_29_13_frame syn_31_29_13_v0 syn_31_29_13_rest 222312277712262739
    (by decide +kernel) (by decide +kernel) (by rw [syn_31_29_13_seedLimit_eq]; decide +kernel)

private theorem syn_31_29_13_history_step (i : Fin 24) (k : Fin 4) :
    let j : Fin 25 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (syn_31_29_13.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (syn_31_29_13.movingShape j) (WideData.reserve j) true k) ≤
      syn_31_29_13.history (i.val + 1) k :=
  history_step_of_fast syn_31_29_13 [some 0, some 0, some 0, some 0, none, none, none, some 0, none, some 0, none, none, some 0, some 0, some 1, some 1, some 0, none, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, none, none, none, some 0, some 0, some 4, some 4, none, none, none, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 7, some 6, some 0, none, none, none, none, none, none, none, some 1, some 1, some 14, some 14, some 2, none, none, none, some 4, none, none, none, none, some 14, some 85, some 83, some 14, none, none, none] (by decide +kernel) i k

theorem syn_31_29_13_valid : syn_31_29_13.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := syn_31_29_13_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [syn_31_29_13_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast syn_31_29_13 _ syn_31_29_13_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := syn_31_29_13_pointwise
  fee_bound := by unfold Profile.totalFee; rw [syn_31_29_13_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_syn_31_29_13

section Prof_syn_31_31_11
def syn_31_31_11 : Profile where
  helperShape := ![⟨348, 484, 109, 4943⟩, ⟨406, 565, 127, 5885⟩, ⟨537, 748, 169, 9171⟩, ⟨992, 1382, 311, 14302⟩, ⟨2987, 4164, 936, 49238⟩]
  historyTable := [
    ![16714, 212975, 973837, 5325225],
    ![9859, 121641, 712448, 4096576],
    ![9859, 121641, 712448, 2968729],
    ![9859, 115737, 712448, 2968729],
    ![3187, 35668, 307785, 1456849],
    ![2580, 35668, 307785, 1456849],
    ![2244, 23281, 201464, 823923],
    ![1820, 20718, 180259, 823923],
    ![1820, 20718, 180259, 823923],
    ![1313, 20718, 180259, 823923],
    ![1265, 15835, 147113, 799236],
    ![1265, 15835, 147113, 799236],
    ![1265, 15835, 147113, 799236],
    ![1265, 15835, 147113, 640000],
    ![1265, 15835, 147113, 640000],
    ![1265, 15835, 147113, 640000],
    ![1265, 15835, 147113, 640000],
    ![784, 7717, 81005, 332765],
    ![772, 7717, 81005, 332765],
    ![772, 7717, 81005, 332765],
    ![549, 6252, 57871, 291550],
    ![404, 6252, 57871, 291550],
    ![298, 6252, 57871, 291550],
    ![298, (240805254 / 52441 : ℚ), 43125, 232875],
    ![(215629994 / 786615 : ℚ), (240805254 / 52441 : ℚ), 43125, 232875]
  ]
  degreeRates := [315322239, 201779869, 403559738, 398387834, 146933548, 96328617, 68106839, 54331537, 59150713, 109002032, 46649706, 80803458, 91263754, 33063606, 136895631, 136895631, 80803458, 44670230, 26305018, 88997212, 71295391, 94240864, 267064908, 219995009, 146915440]
  heightRates := [1114375, 1853097, 842318, 856523, 2623660, 4118609, 5909024, 7455919, 6831675, 3620579, 8715765, 4945082, 4361139, 12374043, 2844222, 2844222, 4945082, 9110514, 15605875, 4475685, 5635478, 4210683, 1361791, 1698607, 2624058]
  retainedCredit := ![49951249600000, 2787412164846, 749918261664, 4769688456]
  lossCap := 269778210731817432
  prefixCap := 271919706480940978
  degCap := 274
  widCap := 4591

private def syn_31_31_11_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![5885, 438, 127, 0],
  ![5885, 438, 127, 0],
  ![11770, 876, 254, 0],
  ![11770, 876, 254, 0],
  ![11770, 876, 254, 0],
  ![11770, 876, 254, 0],
  ![11770, 876, 254, 0],
  ![12288, 876, 254, 0],
  ![12288, 876, 254, 0],
  ![18342, 1158, 338, 0],
  ![18342, 1158, 338, 0],
  ![18342, 1158, 338, 0],
  ![18342, 1158, 338, 0],
  ![18342, 1158, 338, 0],
  ![27513, 1737, 507, 0],
  ![27513, 1737, 507, 0],
  ![27513, 1737, 507, 0],
  ![27513, 1737, 507, 0],
  ![27513, 1737, 507, 0],
  ![28604, 2142, 622, 0],
  ![39905, 2142, 622, 0],
  ![49238, 3228, 936, 0],
  ![147714, 9684, 2808, 0],
  ![182657, 9684, 2808, 0],
  ![340000, 9684, 2808, 0]
]
private def syn_31_31_11_seedTab (i : ℕ) : Mass := syn_31_31_11_seedTabList.getD i (fun _ => 0)
private theorem syn_31_31_11_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (syn_31_31_11.cutWeight 0) i k = syn_31_31_11_seedTab i k :=
  running_eq_table_fast 25 (syn_31_31_11.cutWeight 0) syn_31_31_11_seedTab (by decide) (by decide +kernel)
theorem syn_31_31_11_seedLimit_eq : syn_31_31_11.seedLimit = (686256145284202 / 786615 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (syn_31_31_11.cutWeight 0) syn_31_31_11.history syn_31_31_11_seedTab syn_31_31_11_seedRun]
  decide +kernel

private def syn_31_31_11_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 5885, 565],
  ![0, 0, 5885, 565],
  ![0, 0, 11770, 1130],
  ![0, 0, 11770, 1130],
  ![0, 0, 11770, 1130],
  ![0, 0, 11770, 1130],
  ![0, 0, 11770, 1130],
  ![0, 0, 12288, 1130],
  ![0, 0, 12288, 1130],
  ![0, 0, 18342, 1496],
  ![0, 0, 18342, 1496],
  ![0, 0, 18342, 1496],
  ![0, 0, 18342, 1496],
  ![0, 0, 18342, 1496],
  ![0, 0, 27513, 2244],
  ![0, 0, 27513, 2244],
  ![0, 0, 27513, 2244],
  ![0, 0, 27513, 2244],
  ![0, 0, 27513, 2244],
  ![0, 0, 28604, 2764],
  ![0, 0, 39905, 2764],
  ![0, 0, 49238, 4164],
  ![0, 0, 147714, 12492],
  ![0, 0, 182657, 12492],
  ![0, 0, 340000, 12492]
]
private def syn_31_31_11_pointTab (i : ℕ) : Mass := syn_31_31_11_pointTabList.getD i (fun _ => 0)
private theorem syn_31_31_11_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (syn_31_31_11.cutWeight 2) i k = syn_31_31_11_pointTab i k :=
  running_eq_table_fast 25 (syn_31_31_11.cutWeight 2) syn_31_31_11_pointTab (by decide) (by decide +kernel)
private theorem syn_31_31_11_pointLimit_eq : syn_31_31_11.pointLimit = 397627290700 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (syn_31_31_11.cutWeight 2) (fun _ => syn_31_31_11.initialMass) syn_31_31_11_pointTab syn_31_31_11_pointRun]
  decide +kernel

private def syn_31_31_11_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1855671376515, 144669237557, 40045924353, 141525625],
  ![1855671376515, 144669237557, 40045924353, 235343319],
  ![4749898116260, 363432413348, 102504173452, 235343319],
  ![4749898116260, 363432413348, 102504173452, 235343319],
  ![4749898116260, 363432413348, 102504173452, 666409640],
  ![4749898116260, 363432413348, 102504173452, 696044921],
  ![4749898116260, 363432413348, 102504173452, 998625056],
  ![4749898116260, 363432413348, 102504173452, 998625056],
  ![4749898116260, 363432413348, 102504173452, 1154553075],
  ![4749898116260, 363432413348, 102504173452, 1223755702],
  ![4749898116260, 363432413348, 102504173452, 1223755702],
  ![4749898116260, 363432413348, 102504173452, 1537920502],
  ![4749898116260, 363432413348, 102504173452, 1537920502],
  ![4749898116260, 363432413348, 102504173452, 1571503461],
  ![4749898116260, 363432413348, 102504173452, 1571503461],
  ![4749898116260, 363432413348, 102504173452, 1571503461],
  ![4749898116260, 363432413348, 102504173452, 1571503461],
  ![4749898116260, 363432413348, 102504173452, 2833369854],
  ![4749898116260, 363432413348, 102504173452, 2833369854],
  ![4749898116260, 363432413348, 102504173452, 2833369854],
  ![4749898116260, 377598477112, 102504173452, 3505267316],
  ![4749898116260, 511535118546, 102504173452, 3941199288],
  ![39449225820312, 2787412164846, 749918261664, 3941199288],
  ![40183628358913, 2787412164846, 749918261664, 4769688456],
  ![49951249600000, 2787412164846, 749918261664, 4769688456]
]
private def syn_31_31_11_chTab (i : ℕ) : Mass := syn_31_31_11_chTabList.getD i (fun _ => 0)
private theorem syn_31_31_11_chRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running syn_31_31_11.chargedWeight i k = syn_31_31_11_chTab i k :=
  running_eq_table_fast 25 syn_31_31_11.chargedWeight syn_31_31_11_chTab (by decide) (by decide +kernel)

private def syn_31_31_11_frame : Koala6974.Band74M.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 212975, 973837, [(212975, 144669237557), (121641, 0), (121641, 218763175791), (115737, 0), (35668, 0), (35668, 0), (23281, 0), (20718, 0), (20718, 0), (20718, 0), (15835, 0), (15835, 0), (15835, 0), (15835, 0), (15835, 0), (15835, 0), (15835, 0), (7717, 0), (7717, 0), (7717, 0), (6252, 14166063764), (6252, 133936641434), (6252, 2275877046300), ((240805254 / 52441 : ℚ), 0), ((240805254 / 52441 : ℚ), 0)], [(973837, 40045924353), (712448, 0), (712448, 62458249099), (712448, 0), (307785, 0), (307785, 0), (201464, 0), (180259, 0), (180259, 0), (180259, 0), (147113, 0), (147113, 0), (147113, 0), (147113, 0), (147113, 0), (147113, 0), (147113, 0), (81005, 0), (81005, 0), (81005, 0), (57871, 0), (57871, 0), (57871, 647414088212), (43125, 0), (43125, 0)]⟩
private def syn_31_31_11_v0 : Koala6974.Band74M.ExactRank.Vertex := ⟨0, 0, (2148747219927116 / 2753764575 : ℚ)⟩
private def syn_31_31_11_rest : List Koala6974.Band74M.ExactRank.Vertex := [
  ⟨261389, (163274003617708836641 / 2148739527475200 : ℚ), 144669237557⟩,
  ⟨915966, 206723, (1523980617432313200716 / 2753764575 : ℚ)⟩,
  ⟨973837, 206723, (1648330322626830499916 / 2753764575 : ℚ)⟩
]
private theorem syn_31_31_11_pointwise : syn_31_31_11.Pointwise :=
  pointwise_of_checked syn_31_31_11 syn_31_31_11_chTab syn_31_31_11_chRun syn_31_31_11_frame syn_31_31_11_v0 syn_31_31_11_rest 193539181929784513
    (by decide +kernel) (by decide +kernel) (by rw [syn_31_31_11_seedLimit_eq]; decide +kernel)

private theorem syn_31_31_11_history_step (i : Fin 24) (k : Fin 4) :
    let j : Fin 25 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (syn_31_31_11.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (syn_31_31_11.movingShape j) (WideData.reserve j) true k) ≤
      syn_31_31_11.history (i.val + 1) k :=
  history_step_of_fast syn_31_31_11 [some 0, some 0, some 0, some 0, none, none, none, some 0, none, some 0, none, none, some 0, some 0, some 1, some 1, some 0, none, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, none, none, none, some 0, some 0, some 4, some 3, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 7, some 6, some 0, none, none, none, none, none, none, none, some 1, some 1, some 14, some 14, some 2, none, none, none, some 4, none, none, none, none, some 14, some 85, some 83, some 14, none, none, none] (by decide +kernel) i k

theorem syn_31_31_11_valid : syn_31_31_11.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := syn_31_31_11_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [syn_31_31_11_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast syn_31_31_11 _ syn_31_31_11_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := syn_31_31_11_pointwise
  fee_bound := by unfold Profile.totalFee; rw [syn_31_31_11_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_syn_31_31_11

section Prof_syn_31_31_12
def syn_31_31_12 : Profile where
  helperShape := ![⟨348, 484, 109, 5783⟩, ⟨406, 565, 127, 6880⟩, ⟨537, 748, 169, 7833⟩, ⟨992, 1382, 311, 14302⟩, ⟨2987, 4164, 936, 49238⟩]
  historyTable := [
    ![16714, 212975, 973837, 5325225],
    ![9859, 131342, 712448, 4096576],
    ![9859, 131342, 712448, 2968729],
    ![9859, 125466, 712448, 2968729],
    ![3187, 38819, 307785, 1456849],
    ![2580, 38819, 307785, 1456849],
    ![2244, 21015, 182675, 703717],
    ![1820, 18888, 164310, 703717],
    ![1820, 18888, 164310, 703717],
    ![1313, 18888, 164310, 703717],
    ![1265, 14568, 135286, 691625],
    ![1265, 14568, 135286, 691625],
    ![1265, 14568, 135286, 691625],
    ![1265, 14568, 135286, 618904],
    ![1265, 14568, 135286, 618904],
    ![1265, 14568, 135286, 618904],
    ![1265, 14568, 135286, 618904],
    ![784, 7717, 81005, 332765],
    ![772, 7717, 81005, 332765],
    ![772, 7717, 81005, 332765],
    ![549, 6252, 57871, 291550],
    ![404, 6252, 57871, 291550],
    ![298, 6252, 57871, 291550],
    ![298, (240805254 / 52441 : ℚ), 43125, 232875],
    ![(215629994 / 786615 : ℚ), (240805254 / 52441 : ℚ), 43125, 232875]
  ]
  degreeRates := [331952669, 215838612, 431677224, 426529848, 156035954, 94701006, 60617012, 51504474, 52960602, 97978542, 44592731, 75768304, 82413902, 32265306, 123620853, 123620853, 75768304, 44670230, 26305018, 88997212, 71295391, 94240864, 267064908, 219995009, 146915440]
  heightRates := [1038994, 1732855, 765090, 779228, 2471927, 4187453, 6662527, 7876087, 7651720, 4048821, 9126521, 5289711, 4849245, 12686893, 3169218, 3169218, 5289711, 9110514, 15605875, 4475685, 5635478, 4210683, 1361791, 1698607, 2624058]
  retainedCredit := ![49951249600000, 2787412164846, 749918261664, 4769688456]
  lossCap := 295129826155697288
  prefixCap := 297271321904820834
  degCap := 274
  widCap := 4591

private def syn_31_31_12_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![6880, 438, 127, 0],
  ![6880, 438, 127, 0],
  ![13760, 876, 254, 0],
  ![13760, 876, 254, 0],
  ![13760, 876, 254, 0],
  ![13760, 876, 254, 0],
  ![13760, 876, 254, 0],
  ![13760, 876, 254, 0],
  ![13760, 876, 254, 0],
  ![15666, 1158, 338, 0],
  ![16625, 1158, 338, 0],
  ![16625, 1158, 338, 0],
  ![16625, 1158, 338, 0],
  ![16625, 1158, 338, 0],
  ![23499, 1737, 507, 0],
  ![23499, 1737, 507, 0],
  ![23499, 1737, 507, 0],
  ![23499, 1737, 507, 0],
  ![23499, 1737, 507, 0],
  ![28604, 2142, 622, 0],
  ![39905, 2142, 622, 0],
  ![49238, 3228, 936, 0],
  ![147714, 9684, 2808, 0],
  ![182657, 9684, 2808, 0],
  ![340000, 9684, 2808, 0]
]
private def syn_31_31_12_seedTab (i : ℕ) : Mass := syn_31_31_12_seedTabList.getD i (fun _ => 0)
private theorem syn_31_31_12_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (syn_31_31_12.cutWeight 0) i k = syn_31_31_12_seedTab i k :=
  running_eq_table_fast 25 (syn_31_31_12.cutWeight 0) syn_31_31_12_seedTab (by decide) (by decide +kernel)
theorem syn_31_31_12_seedLimit_eq : syn_31_31_12.seedLimit = (702868034244127 / 786615 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (syn_31_31_12.cutWeight 0) syn_31_31_12.history syn_31_31_12_seedTab syn_31_31_12_seedRun]
  decide +kernel

private def syn_31_31_12_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 6880, 565],
  ![0, 0, 6880, 565],
  ![0, 0, 13760, 1130],
  ![0, 0, 13760, 1130],
  ![0, 0, 13760, 1130],
  ![0, 0, 13760, 1130],
  ![0, 0, 13760, 1130],
  ![0, 0, 13760, 1130],
  ![0, 0, 13760, 1130],
  ![0, 0, 15666, 1496],
  ![0, 0, 16625, 1496],
  ![0, 0, 16625, 1496],
  ![0, 0, 16625, 1496],
  ![0, 0, 16625, 1496],
  ![0, 0, 23499, 2244],
  ![0, 0, 23499, 2244],
  ![0, 0, 23499, 2244],
  ![0, 0, 23499, 2244],
  ![0, 0, 23499, 2244],
  ![0, 0, 28604, 2764],
  ![0, 0, 39905, 2764],
  ![0, 0, 49238, 4164],
  ![0, 0, 147714, 12492],
  ![0, 0, 182657, 12492],
  ![0, 0, 340000, 12492]
]
private def syn_31_31_12_pointTab (i : ℕ) : Mass := syn_31_31_12_pointTabList.getD i (fun _ => 0)
private theorem syn_31_31_12_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (syn_31_31_12.cutWeight 2) i k = syn_31_31_12_pointTab i k :=
  running_eq_table_fast 25 (syn_31_31_12.cutWeight 2) syn_31_31_12_pointTab (by decide) (by decide +kernel)
private theorem syn_31_31_12_pointLimit_eq : syn_31_31_12.pointLimit = 397627290700 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (syn_31_31_12.cutWeight 2) (fun _ => syn_31_31_12.initialMass) syn_31_31_12_pointTab syn_31_31_12_pointRun]
  decide +kernel

private def syn_31_31_12_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![2283834362720, 152543547742, 42157988963, 131952238],
  ![2283834362720, 152543547742, 42157988963, 220072585],
  ![5939878602240, 388676886624, 109646014896, 220072585],
  ![5939878602240, 388676886624, 109646014896, 220072585],
  ![5939878602240, 388676886624, 109646014896, 627869458],
  ![5939878602240, 388676886624, 109646014896, 707679557],
  ![5939878602240, 388676886624, 109646014896, 1125967063],
  ![5939878602240, 388676886624, 109646014896, 1125967063],
  ![5939878602240, 388676886624, 109646014896, 1293140680],
  ![5939878602240, 388676886624, 109646014896, 1368501498],
  ![5939878602240, 388676886624, 109646014896, 1368501498],
  ![5939878602240, 388676886624, 109646014896, 1645100121],
  ![5939878602240, 388676886624, 109646014896, 1645100121],
  ![5939878602240, 388676886624, 109646014896, 1645100121],
  ![5939878602240, 388676886624, 109646014896, 1645100121],
  ![5939878602240, 388676886624, 109646014896, 1645100121],
  ![5939878602240, 388676886624, 109646014896, 1645100121],
  ![5939878602240, 388676886624, 109646014896, 2833369854],
  ![5939878602240, 388676886624, 109646014896, 2833369854],
  ![5939878602240, 388676886624, 109646014896, 2833369854],
  ![5939878602240, 388676886624, 109646014896, 3505267316],
  ![5939878602240, 511535118546, 109646014896, 3941199288],
  ![39449225820312, 2787412164846, 749918261664, 3941199288],
  ![40183628358913, 2787412164846, 749918261664, 4769688456],
  ![49951249600000, 2787412164846, 749918261664, 4769688456]
]
private def syn_31_31_12_chTab (i : ℕ) : Mass := syn_31_31_12_chTabList.getD i (fun _ => 0)
private theorem syn_31_31_12_chRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running syn_31_31_12.chargedWeight i k = syn_31_31_12_chTab i k :=
  running_eq_table_fast 25 syn_31_31_12.chargedWeight syn_31_31_12_chTab (by decide) (by decide +kernel)

private def syn_31_31_12_frame : Koala6974.Band74M.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 212975, 973837, [(212975, 152543547742), (131342, 0), (131342, 236133338882), (125466, 0), (38819, 0), (38819, 0), (21015, 0), (18888, 0), (18888, 0), (18888, 0), (14568, 0), (14568, 0), (14568, 0), (14568, 0), (14568, 0), (14568, 0), (14568, 0), (7717, 0), (7717, 0), (7717, 0), (6252, 0), (6252, 122858231922), (6252, 2275877046300), ((240805254 / 52441 : ℚ), 0), ((240805254 / 52441 : ℚ), 0)], [(973837, 42157988963), (712448, 0), (712448, 67488025933), (712448, 0), (307785, 0), (307785, 0), (182675, 0), (164310, 0), (164310, 0), (164310, 0), (135286, 0), (135286, 0), (135286, 0), (135286, 0), (135286, 0), (135286, 0), (135286, 0), (81005, 0), (81005, 0), (81005, 0), (57871, 0), (57871, 0), (57871, 640272246768), (43125, 0), (43125, 0)]⟩
private def syn_31_31_12_v0 : Koala6974.Band74M.ExactRank.Vertex := ⟨0, 0, (2148747219927116 / 2753764575 : ℚ)⟩
private def syn_31_31_12_rest : List Koala6974.Band74M.ExactRank.Vertex := [
  ⟨261389, (70795003588847070133 / 1074369763737600 : ℚ), 152543547742⟩,
  ⟨915966, 206723, (1523980617432313200716 / 2753764575 : ℚ)⟩,
  ⟨973837, 206723, (1648330322626830499916 / 2753764575 : ℚ)⟩
]
private theorem syn_31_31_12_pointwise : syn_31_31_12.Pointwise :=
  pointwise_of_checked syn_31_31_12 syn_31_31_12_chTab syn_31_31_12_chRun syn_31_31_12_frame syn_31_31_12_v0 syn_31_31_12_rest 204688993826792427
    (by decide +kernel) (by decide +kernel) (by rw [syn_31_31_12_seedLimit_eq]; decide +kernel)

private theorem syn_31_31_12_history_step (i : Fin 24) (k : Fin 4) :
    let j : Fin 25 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (syn_31_31_12.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (syn_31_31_12.movingShape j) (WideData.reserve j) true k) ≤
      syn_31_31_12.history (i.val + 1) k :=
  history_step_of_fast syn_31_31_12 [some 0, some 0, some 0, some 0, none, none, none, some 0, none, some 0, none, none, some 0, some 0, some 1, some 1, some 0, none, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, none, none, none, some 0, some 0, some 4, some 4, none, none, none, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 7, some 6, some 0, none, none, none, none, none, none, none, some 1, some 1, some 14, some 14, some 2, none, none, none, some 4, none, none, none, none, some 14, some 85, some 83, some 14, none, none, none] (by decide +kernel) i k

theorem syn_31_31_12_valid : syn_31_31_12.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := syn_31_31_12_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [syn_31_31_12_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast syn_31_31_12 _ syn_31_31_12_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := syn_31_31_12_pointwise
  fee_bound := by unfold Profile.totalFee; rw [syn_31_31_12_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_syn_31_31_12

section Prof_syn_31_31_13
def syn_31_31_13 : Profile where
  helperShape := ![⟨348, 484, 109, 4943⟩, ⟨406, 565, 127, 6880⟩, ⟨537, 748, 169, 7833⟩, ⟨992, 1382, 311, 14302⟩, ⟨2987, 4164, 936, 49238⟩]
  historyTable := [
    ![16714, 212975, 973837, 5325225],
    ![9859, 131342, 712448, 4096576],
    ![9859, 131342, 712448, 2968729],
    ![9859, 125466, 712448, 2968729],
    ![3187, 38819, 307785, 1456849],
    ![2580, 38819, 307785, 1456849],
    ![2244, 21015, 182675, 703717],
    ![1820, 18888, 164310, 703717],
    ![1820, 18888, 164310, 703717],
    ![1313, 18888, 164310, 703717],
    ![1265, 14568, 135286, 691625],
    ![1265, 14568, 135286, 691625],
    ![1265, 14568, 135286, 691625],
    ![1265, 14568, 135286, 618904],
    ![1265, 14568, 135286, 618904],
    ![1265, 14568, 135286, 618904],
    ![1265, 14568, 135286, 618904],
    ![784, 7717, 81005, 332765],
    ![772, 7717, 81005, 332765],
    ![772, 7717, 81005, 332765],
    ![549, 6252, 57871, 291550],
    ![404, 6252, 57871, 291550],
    ![298, 6252, 57871, 291550],
    ![298, (240805254 / 52441 : ℚ), 43125, 232875],
    ![(215629994 / 786615 : ℚ), (240805254 / 52441 : ℚ), 43125, 232875]
  ]
  degreeRates := [331952669, 215838612, 431677224, 426529848, 156035954, 94701006, 60617012, 51504474, 52960602, 97978542, 44592731, 75768304, 82413902, 32265306, 123620853, 123620853, 75768304, 44670230, 26305018, 88997212, 71295391, 94240864, 267064908, 219995009, 146915440]
  heightRates := [1038994, 1732855, 765090, 779228, 2471927, 4187453, 6662527, 7876087, 7651720, 4048821, 9126521, 5289711, 4849245, 12686893, 3169218, 3169218, 5289711, 9110514, 15605875, 4475685, 5635478, 4210683, 1361791, 1698607, 2624058]
  retainedCredit := ![49951249600000, 2787412164846, 749918261664, 4769688456]
  lossCap := 295129826155697288
  prefixCap := 297271321904820834
  degCap := 274
  widCap := 4591

private def syn_31_31_13_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![6880, 438, 127, 0],
  ![6880, 438, 127, 0],
  ![13760, 876, 254, 0],
  ![13760, 876, 254, 0],
  ![13760, 876, 254, 0],
  ![13760, 876, 254, 0],
  ![13760, 876, 254, 0],
  ![13760, 876, 254, 0],
  ![13760, 876, 254, 0],
  ![15666, 1158, 338, 0],
  ![16625, 1158, 338, 0],
  ![16625, 1158, 338, 0],
  ![16625, 1158, 338, 0],
  ![16625, 1158, 338, 0],
  ![23499, 1737, 507, 0],
  ![23499, 1737, 507, 0],
  ![23499, 1737, 507, 0],
  ![23499, 1737, 507, 0],
  ![23499, 1737, 507, 0],
  ![28604, 2142, 622, 0],
  ![39905, 2142, 622, 0],
  ![49238, 3228, 936, 0],
  ![147714, 9684, 2808, 0],
  ![182657, 9684, 2808, 0],
  ![340000, 9684, 2808, 0]
]
private def syn_31_31_13_seedTab (i : ℕ) : Mass := syn_31_31_13_seedTabList.getD i (fun _ => 0)
private theorem syn_31_31_13_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (syn_31_31_13.cutWeight 0) i k = syn_31_31_13_seedTab i k :=
  running_eq_table_fast 25 (syn_31_31_13.cutWeight 0) syn_31_31_13_seedTab (by decide) (by decide +kernel)
theorem syn_31_31_13_seedLimit_eq : syn_31_31_13.seedLimit = (702868034244127 / 786615 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (syn_31_31_13.cutWeight 0) syn_31_31_13.history syn_31_31_13_seedTab syn_31_31_13_seedRun]
  decide +kernel

private def syn_31_31_13_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 6880, 565],
  ![0, 0, 6880, 565],
  ![0, 0, 13760, 1130],
  ![0, 0, 13760, 1130],
  ![0, 0, 13760, 1130],
  ![0, 0, 13760, 1130],
  ![0, 0, 13760, 1130],
  ![0, 0, 13760, 1130],
  ![0, 0, 13760, 1130],
  ![0, 0, 15666, 1496],
  ![0, 0, 16625, 1496],
  ![0, 0, 16625, 1496],
  ![0, 0, 16625, 1496],
  ![0, 0, 16625, 1496],
  ![0, 0, 23499, 2244],
  ![0, 0, 23499, 2244],
  ![0, 0, 23499, 2244],
  ![0, 0, 23499, 2244],
  ![0, 0, 23499, 2244],
  ![0, 0, 28604, 2764],
  ![0, 0, 39905, 2764],
  ![0, 0, 49238, 4164],
  ![0, 0, 147714, 12492],
  ![0, 0, 182657, 12492],
  ![0, 0, 340000, 12492]
]
private def syn_31_31_13_pointTab (i : ℕ) : Mass := syn_31_31_13_pointTabList.getD i (fun _ => 0)
private theorem syn_31_31_13_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (syn_31_31_13.cutWeight 2) i k = syn_31_31_13_pointTab i k :=
  running_eq_table_fast 25 (syn_31_31_13.cutWeight 2) syn_31_31_13_pointTab (by decide) (by decide +kernel)
private theorem syn_31_31_13_pointLimit_eq : syn_31_31_13.pointLimit = 397627290700 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (syn_31_31_13.cutWeight 2) (fun _ => syn_31_31_13.initialMass) syn_31_31_13_pointTab syn_31_31_13_pointRun]
  decide +kernel

private def syn_31_31_13_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![2283834362720, 152543547742, 42157988963, 131952238],
  ![2283834362720, 152543547742, 42157988963, 220072585],
  ![5939878602240, 388676886624, 109646014896, 220072585],
  ![5939878602240, 388676886624, 109646014896, 220072585],
  ![5939878602240, 388676886624, 109646014896, 627869458],
  ![5939878602240, 388676886624, 109646014896, 707679557],
  ![5939878602240, 388676886624, 109646014896, 1125967063],
  ![5939878602240, 388676886624, 109646014896, 1125967063],
  ![5939878602240, 388676886624, 109646014896, 1293140680],
  ![5939878602240, 388676886624, 109646014896, 1368501498],
  ![5939878602240, 388676886624, 109646014896, 1368501498],
  ![5939878602240, 388676886624, 109646014896, 1645100121],
  ![5939878602240, 388676886624, 109646014896, 1645100121],
  ![5939878602240, 388676886624, 109646014896, 1645100121],
  ![5939878602240, 388676886624, 109646014896, 1645100121],
  ![5939878602240, 388676886624, 109646014896, 1645100121],
  ![5939878602240, 388676886624, 109646014896, 1645100121],
  ![5939878602240, 388676886624, 109646014896, 2833369854],
  ![5939878602240, 388676886624, 109646014896, 2833369854],
  ![5939878602240, 388676886624, 109646014896, 2833369854],
  ![5939878602240, 388676886624, 109646014896, 3505267316],
  ![5939878602240, 511535118546, 109646014896, 3941199288],
  ![39449225820312, 2787412164846, 749918261664, 3941199288],
  ![40183628358913, 2787412164846, 749918261664, 4769688456],
  ![49951249600000, 2787412164846, 749918261664, 4769688456]
]
private def syn_31_31_13_chTab (i : ℕ) : Mass := syn_31_31_13_chTabList.getD i (fun _ => 0)
private theorem syn_31_31_13_chRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running syn_31_31_13.chargedWeight i k = syn_31_31_13_chTab i k :=
  running_eq_table_fast 25 syn_31_31_13.chargedWeight syn_31_31_13_chTab (by decide) (by decide +kernel)

private def syn_31_31_13_frame : Koala6974.Band74M.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 212975, 973837, [(212975, 152543547742), (131342, 0), (131342, 236133338882), (125466, 0), (38819, 0), (38819, 0), (21015, 0), (18888, 0), (18888, 0), (18888, 0), (14568, 0), (14568, 0), (14568, 0), (14568, 0), (14568, 0), (14568, 0), (14568, 0), (7717, 0), (7717, 0), (7717, 0), (6252, 0), (6252, 122858231922), (6252, 2275877046300), ((240805254 / 52441 : ℚ), 0), ((240805254 / 52441 : ℚ), 0)], [(973837, 42157988963), (712448, 0), (712448, 67488025933), (712448, 0), (307785, 0), (307785, 0), (182675, 0), (164310, 0), (164310, 0), (164310, 0), (135286, 0), (135286, 0), (135286, 0), (135286, 0), (135286, 0), (135286, 0), (135286, 0), (81005, 0), (81005, 0), (81005, 0), (57871, 0), (57871, 0), (57871, 640272246768), (43125, 0), (43125, 0)]⟩
private def syn_31_31_13_v0 : Koala6974.Band74M.ExactRank.Vertex := ⟨0, 0, (2148747219927116 / 2753764575 : ℚ)⟩
private def syn_31_31_13_rest : List Koala6974.Band74M.ExactRank.Vertex := [
  ⟨261389, (70795003588847070133 / 1074369763737600 : ℚ), 152543547742⟩,
  ⟨915966, 206723, (1523980617432313200716 / 2753764575 : ℚ)⟩,
  ⟨973837, 206723, (1648330322626830499916 / 2753764575 : ℚ)⟩
]
private theorem syn_31_31_13_pointwise : syn_31_31_13.Pointwise :=
  pointwise_of_checked syn_31_31_13 syn_31_31_13_chTab syn_31_31_13_chRun syn_31_31_13_frame syn_31_31_13_v0 syn_31_31_13_rest 204688993826792427
    (by decide +kernel) (by decide +kernel) (by rw [syn_31_31_13_seedLimit_eq]; decide +kernel)

private theorem syn_31_31_13_history_step (i : Fin 24) (k : Fin 4) :
    let j : Fin 25 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (syn_31_31_13.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (syn_31_31_13.movingShape j) (WideData.reserve j) true k) ≤
      syn_31_31_13.history (i.val + 1) k :=
  history_step_of_fast syn_31_31_13 [some 0, some 0, some 0, some 0, none, none, none, some 0, none, some 0, none, none, some 0, some 0, some 1, some 1, some 0, none, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, none, none, none, some 0, some 0, some 4, some 4, none, none, none, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 7, some 6, some 0, none, none, none, none, none, none, none, some 1, some 1, some 14, some 14, some 2, none, none, none, some 4, none, none, none, none, some 14, some 85, some 83, some 14, none, none, none] (by decide +kernel) i k

theorem syn_31_31_13_valid : syn_31_31_13.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := syn_31_31_13_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [syn_31_31_13_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast syn_31_31_13 _ syn_31_31_13_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := syn_31_31_13_pointwise
  fee_bound := by unfold Profile.totalFee; rw [syn_31_31_13_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_syn_31_31_13

section Prof_syn_31_31_14
def syn_31_31_14 : Profile where
  helperShape := ![⟨348, 484, 109, 5783⟩, ⟨406, 565, 127, 5885⟩, ⟨537, 748, 169, 7833⟩, ⟨992, 1382, 311, 14302⟩, ⟨2987, 4164, 936, 49238⟩]
  historyTable := [
    ![16714, 212975, 973837, 5325225],
    ![9859, 121641, 712448, 4096576],
    ![9859, 121641, 712448, 2968729],
    ![9859, 115737, 712448, 2968729],
    ![3187, 35668, 307785, 1456849],
    ![2580, 35668, 307785, 1456849],
    ![2244, 21015, 182675, 703717],
    ![1820, 18888, 164310, 703717],
    ![1820, 18888, 164310, 703717],
    ![1313, 18888, 164310, 703717],
    ![1265, 14568, 135286, 691625],
    ![1265, 14568, 135286, 691625],
    ![1265, 14568, 135286, 691625],
    ![1265, 14568, 135286, 618904],
    ![1265, 14568, 135286, 618904],
    ![1265, 14568, 135286, 618904],
    ![1265, 14568, 135286, 618904],
    ![784, 7717, 81005, 332765],
    ![772, 7717, 81005, 332765],
    ![772, 7717, 81005, 332765],
    ![549, 6252, 57871, 291550],
    ![404, 6252, 57871, 291550],
    ![298, 6252, 57871, 291550],
    ![298, (240805254 / 52441 : ℚ), 43125, 232875],
    ![(215629994 / 786615 : ℚ), (240805254 / 52441 : ℚ), 43125, 232875]
  ]
  degreeRates := [315322239, 201779869, 403559738, 398387834, 146933548, 92876577, 60617012, 51504474, 52960602, 97978542, 44592731, 75768304, 82413902, 31006631, 123620853, 123620853, 75768304, 44670230, 26305018, 88997212, 71295391, 94240864, 267064908, 219995009, 146915440]
  heightRates := [1114375, 1853097, 842318, 856523, 2623660, 4279631, 6662527, 7876087, 7651720, 4048821, 9126521, 5289711, 4849245, 13208911, 3169218, 3169218, 5289711, 9110514, 15605875, 4475685, 5635478, 4210683, 1361791, 1698607, 2624058]
  retainedCredit := ![49951249600000, 2787412164846, 749918261664, 4769688456]
  lossCap := 269740638725977311
  prefixCap := 271882134475100857
  degCap := 274
  widCap := 4591

private def syn_31_31_14_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![5885, 438, 127, 0],
  ![5885, 438, 127, 0],
  ![11770, 876, 254, 0],
  ![11770, 876, 254, 0],
  ![11770, 876, 254, 0],
  ![11770, 876, 254, 0],
  ![11770, 876, 254, 0],
  ![12288, 876, 254, 0],
  ![12288, 876, 254, 0],
  ![15666, 1158, 338, 0],
  ![16625, 1158, 338, 0],
  ![16625, 1158, 338, 0],
  ![16625, 1158, 338, 0],
  ![16625, 1158, 338, 0],
  ![23499, 1737, 507, 0],
  ![23499, 1737, 507, 0],
  ![23499, 1737, 507, 0],
  ![23499, 1737, 507, 0],
  ![23499, 1737, 507, 0],
  ![28604, 2142, 622, 0],
  ![39905, 2142, 622, 0],
  ![49238, 3228, 936, 0],
  ![147714, 9684, 2808, 0],
  ![182657, 9684, 2808, 0],
  ![340000, 9684, 2808, 0]
]
private def syn_31_31_14_seedTab (i : ℕ) : Mass := syn_31_31_14_seedTabList.getD i (fun _ => 0)
private theorem syn_31_31_14_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (syn_31_31_14.cutWeight 0) i k = syn_31_31_14_seedTab i k :=
  running_eq_table_fast 25 (syn_31_31_14.cutWeight 0) syn_31_31_14_seedTab (by decide) (by decide +kernel)
theorem syn_31_31_14_seedLimit_eq : syn_31_31_14.seedLimit = (680989378710772 / 786615 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (syn_31_31_14.cutWeight 0) syn_31_31_14.history syn_31_31_14_seedTab syn_31_31_14_seedRun]
  decide +kernel

private def syn_31_31_14_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 5885, 565],
  ![0, 0, 5885, 565],
  ![0, 0, 11770, 1130],
  ![0, 0, 11770, 1130],
  ![0, 0, 11770, 1130],
  ![0, 0, 11770, 1130],
  ![0, 0, 11770, 1130],
  ![0, 0, 12288, 1130],
  ![0, 0, 12288, 1130],
  ![0, 0, 15666, 1496],
  ![0, 0, 16625, 1496],
  ![0, 0, 16625, 1496],
  ![0, 0, 16625, 1496],
  ![0, 0, 16625, 1496],
  ![0, 0, 23499, 2244],
  ![0, 0, 23499, 2244],
  ![0, 0, 23499, 2244],
  ![0, 0, 23499, 2244],
  ![0, 0, 23499, 2244],
  ![0, 0, 28604, 2764],
  ![0, 0, 39905, 2764],
  ![0, 0, 49238, 4164],
  ![0, 0, 147714, 12492],
  ![0, 0, 182657, 12492],
  ![0, 0, 340000, 12492]
]
private def syn_31_31_14_pointTab (i : ℕ) : Mass := syn_31_31_14_pointTabList.getD i (fun _ => 0)
private theorem syn_31_31_14_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (syn_31_31_14.cutWeight 2) i k = syn_31_31_14_pointTab i k :=
  running_eq_table_fast 25 (syn_31_31_14.cutWeight 2) syn_31_31_14_pointTab (by decide) (by decide +kernel)
private theorem syn_31_31_14_pointLimit_eq : syn_31_31_14.pointLimit = 397627290700 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (syn_31_31_14.cutWeight 2) (fun _ => syn_31_31_14.initialMass) syn_31_31_14_pointTab syn_31_31_14_pointRun]
  decide +kernel

private def syn_31_31_14_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1855671376515, 144669237557, 40045924353, 141525625],
  ![1855671376515, 144669237557, 40045924353, 235343319],
  ![4749898116260, 363432413348, 102504173452, 235343319],
  ![4749898116260, 363432413348, 102504173452, 235343319],
  ![4749898116260, 363432413348, 102504173452, 666409640],
  ![4749898116260, 363432413348, 102504173452, 723257639],
  ![4749898116260, 363432413348, 102504173452, 1125967063],
  ![4749898116260, 363432413348, 102504173452, 1125967063],
  ![4749898116260, 363432413348, 102504173452, 1293140680],
  ![4749898116260, 363432413348, 102504173452, 1368501498],
  ![4749898116260, 363432413348, 102504173452, 1368501498],
  ![4749898116260, 363432413348, 102504173452, 1645100121],
  ![4749898116260, 363432413348, 102504173452, 1645100121],
  ![4749898116260, 363432413348, 102504173452, 1677531697],
  ![4749898116260, 363432413348, 102504173452, 1677531697],
  ![4749898116260, 363432413348, 102504173452, 1677531697],
  ![4749898116260, 363432413348, 102504173452, 1677531697],
  ![4749898116260, 363432413348, 102504173452, 2833369854],
  ![4749898116260, 363432413348, 102504173452, 2833369854],
  ![4749898116260, 363432413348, 102504173452, 2833369854],
  ![4749898116260, 377598477112, 102504173452, 3505267316],
  ![4749898116260, 511535118546, 102504173452, 3941199288],
  ![39449225820312, 2787412164846, 749918261664, 3941199288],
  ![40183628358913, 2787412164846, 749918261664, 4769688456],
  ![49951249600000, 2787412164846, 749918261664, 4769688456]
]
private def syn_31_31_14_chTab (i : ℕ) : Mass := syn_31_31_14_chTabList.getD i (fun _ => 0)
private theorem syn_31_31_14_chRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running syn_31_31_14.chargedWeight i k = syn_31_31_14_chTab i k :=
  running_eq_table_fast 25 syn_31_31_14.chargedWeight syn_31_31_14_chTab (by decide) (by decide +kernel)

private def syn_31_31_14_frame : Koala6974.Band74M.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 212975, 973837, [(212975, 144669237557), (121641, 0), (121641, 218763175791), (115737, 0), (35668, 0), (35668, 0), (21015, 0), (18888, 0), (18888, 0), (18888, 0), (14568, 0), (14568, 0), (14568, 0), (14568, 0), (14568, 0), (14568, 0), (14568, 0), (7717, 0), (7717, 0), (7717, 0), (6252, 14166063764), (6252, 133936641434), (6252, 2275877046300), ((240805254 / 52441 : ℚ), 0), ((240805254 / 52441 : ℚ), 0)], [(973837, 40045924353), (712448, 0), (712448, 62458249099), (712448, 0), (307785, 0), (307785, 0), (182675, 0), (164310, 0), (164310, 0), (164310, 0), (135286, 0), (135286, 0), (135286, 0), (135286, 0), (135286, 0), (135286, 0), (135286, 0), (81005, 0), (81005, 0), (81005, 0), (57871, 0), (57871, 0), (57871, 647414088212), (43125, 0), (43125, 0)]⟩
private def syn_31_31_14_v0 : Koala6974.Band74M.ExactRank.Vertex := ⟨0, 0, (2148747219927116 / 2753764575 : ℚ)⟩
private def syn_31_31_14_rest : List Koala6974.Band74M.ExactRank.Vertex := [
  ⟨261389, (163274003617708836641 / 2148739527475200 : ℚ), 144669237557⟩,
  ⟨915966, 206723, (1523980617432313200716 / 2753764575 : ℚ)⟩,
  ⟨973837, 206723, (1648330322626830499916 / 2753764575 : ℚ)⟩
]
private theorem syn_31_31_14_pointwise : syn_31_31_14.Pointwise :=
  pointwise_of_checked syn_31_31_14 syn_31_31_14_chTab syn_31_31_14_chRun syn_31_31_14_frame syn_31_31_14_v0 syn_31_31_14_rest 193539181929784513
    (by decide +kernel) (by decide +kernel) (by rw [syn_31_31_14_seedLimit_eq]; decide +kernel)

private theorem syn_31_31_14_history_step (i : Fin 24) (k : Fin 4) :
    let j : Fin 25 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (syn_31_31_14.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (syn_31_31_14.movingShape j) (WideData.reserve j) true k) ≤
      syn_31_31_14.history (i.val + 1) k :=
  history_step_of_fast syn_31_31_14 [some 0, some 0, some 0, some 0, none, none, none, some 0, none, some 0, none, none, some 0, some 0, some 1, some 1, some 0, none, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, none, none, none, some 0, some 0, some 4, some 4, none, none, none, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 7, some 6, some 0, none, none, none, none, none, none, none, some 1, some 1, some 14, some 14, some 2, none, none, none, some 4, none, none, none, none, some 14, some 85, some 83, some 14, none, none, none] (by decide +kernel) i k

theorem syn_31_31_14_valid : syn_31_31_14.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := syn_31_31_14_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [syn_31_31_14_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast syn_31_31_14 _ syn_31_31_14_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := syn_31_31_14_pointwise
  fee_bound := by unfold Profile.totalFee; rw [syn_31_31_14_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_syn_31_31_14

section Prof_syn_31_31_15
def syn_31_31_15 : Profile where
  helperShape := ![⟨348, 484, 109, 4943⟩, ⟨406, 565, 127, 5885⟩, ⟨537, 748, 169, 7833⟩, ⟨992, 1382, 311, 14302⟩, ⟨2987, 4164, 936, 49238⟩]
  historyTable := [
    ![16714, 212975, 973837, 5325225],
    ![9859, 121641, 712448, 4096576],
    ![9859, 121641, 712448, 2968729],
    ![9859, 115737, 712448, 2968729],
    ![3187, 35668, 307785, 1456849],
    ![2580, 35668, 307785, 1456849],
    ![2244, 21015, 182675, 703717],
    ![1820, 18888, 164310, 703717],
    ![1820, 18888, 164310, 703717],
    ![1313, 18888, 164310, 703717],
    ![1265, 14568, 135286, 691625],
    ![1265, 14568, 135286, 691625],
    ![1265, 14568, 135286, 691625],
    ![1265, 14568, 135286, 618904],
    ![1265, 14568, 135286, 618904],
    ![1265, 14568, 135286, 618904],
    ![1265, 14568, 135286, 618904],
    ![784, 7717, 81005, 332765],
    ![772, 7717, 81005, 332765],
    ![772, 7717, 81005, 332765],
    ![549, 6252, 57871, 291550],
    ![404, 6252, 57871, 291550],
    ![298, 6252, 57871, 291550],
    ![298, (240805254 / 52441 : ℚ), 43125, 232875],
    ![(215629994 / 786615 : ℚ), (240805254 / 52441 : ℚ), 43125, 232875]
  ]
  degreeRates := [315322239, 201779869, 403559738, 398387834, 146933548, 92876577, 60617012, 51504474, 52960602, 97978542, 44592731, 75768304, 82413902, 31006631, 123620853, 123620853, 75768304, 44670230, 26305018, 88997212, 71295391, 94240864, 267064908, 219995009, 146915440]
  heightRates := [1114375, 1853097, 842318, 856523, 2623660, 4279631, 6662527, 7876087, 7651720, 4048821, 9126521, 5289711, 4849245, 13208911, 3169218, 3169218, 5289711, 9110514, 15605875, 4475685, 5635478, 4210683, 1361791, 1698607, 2624058]
  retainedCredit := ![49951249600000, 2787412164846, 749918261664, 4769688456]
  lossCap := 269740638725977311
  prefixCap := 271882134475100857
  degCap := 274
  widCap := 4591

private def syn_31_31_15_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![5885, 438, 127, 0],
  ![5885, 438, 127, 0],
  ![11770, 876, 254, 0],
  ![11770, 876, 254, 0],
  ![11770, 876, 254, 0],
  ![11770, 876, 254, 0],
  ![11770, 876, 254, 0],
  ![12288, 876, 254, 0],
  ![12288, 876, 254, 0],
  ![15666, 1158, 338, 0],
  ![16625, 1158, 338, 0],
  ![16625, 1158, 338, 0],
  ![16625, 1158, 338, 0],
  ![16625, 1158, 338, 0],
  ![23499, 1737, 507, 0],
  ![23499, 1737, 507, 0],
  ![23499, 1737, 507, 0],
  ![23499, 1737, 507, 0],
  ![23499, 1737, 507, 0],
  ![28604, 2142, 622, 0],
  ![39905, 2142, 622, 0],
  ![49238, 3228, 936, 0],
  ![147714, 9684, 2808, 0],
  ![182657, 9684, 2808, 0],
  ![340000, 9684, 2808, 0]
]
private def syn_31_31_15_seedTab (i : ℕ) : Mass := syn_31_31_15_seedTabList.getD i (fun _ => 0)
private theorem syn_31_31_15_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (syn_31_31_15.cutWeight 0) i k = syn_31_31_15_seedTab i k :=
  running_eq_table_fast 25 (syn_31_31_15.cutWeight 0) syn_31_31_15_seedTab (by decide) (by decide +kernel)
theorem syn_31_31_15_seedLimit_eq : syn_31_31_15.seedLimit = (680989378710772 / 786615 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (syn_31_31_15.cutWeight 0) syn_31_31_15.history syn_31_31_15_seedTab syn_31_31_15_seedRun]
  decide +kernel

private def syn_31_31_15_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 5885, 565],
  ![0, 0, 5885, 565],
  ![0, 0, 11770, 1130],
  ![0, 0, 11770, 1130],
  ![0, 0, 11770, 1130],
  ![0, 0, 11770, 1130],
  ![0, 0, 11770, 1130],
  ![0, 0, 12288, 1130],
  ![0, 0, 12288, 1130],
  ![0, 0, 15666, 1496],
  ![0, 0, 16625, 1496],
  ![0, 0, 16625, 1496],
  ![0, 0, 16625, 1496],
  ![0, 0, 16625, 1496],
  ![0, 0, 23499, 2244],
  ![0, 0, 23499, 2244],
  ![0, 0, 23499, 2244],
  ![0, 0, 23499, 2244],
  ![0, 0, 23499, 2244],
  ![0, 0, 28604, 2764],
  ![0, 0, 39905, 2764],
  ![0, 0, 49238, 4164],
  ![0, 0, 147714, 12492],
  ![0, 0, 182657, 12492],
  ![0, 0, 340000, 12492]
]
private def syn_31_31_15_pointTab (i : ℕ) : Mass := syn_31_31_15_pointTabList.getD i (fun _ => 0)
private theorem syn_31_31_15_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (syn_31_31_15.cutWeight 2) i k = syn_31_31_15_pointTab i k :=
  running_eq_table_fast 25 (syn_31_31_15.cutWeight 2) syn_31_31_15_pointTab (by decide) (by decide +kernel)
private theorem syn_31_31_15_pointLimit_eq : syn_31_31_15.pointLimit = 397627290700 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (syn_31_31_15.cutWeight 2) (fun _ => syn_31_31_15.initialMass) syn_31_31_15_pointTab syn_31_31_15_pointRun]
  decide +kernel

private def syn_31_31_15_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1855671376515, 144669237557, 40045924353, 141525625],
  ![1855671376515, 144669237557, 40045924353, 235343319],
  ![4749898116260, 363432413348, 102504173452, 235343319],
  ![4749898116260, 363432413348, 102504173452, 235343319],
  ![4749898116260, 363432413348, 102504173452, 666409640],
  ![4749898116260, 363432413348, 102504173452, 723257639],
  ![4749898116260, 363432413348, 102504173452, 1125967063],
  ![4749898116260, 363432413348, 102504173452, 1125967063],
  ![4749898116260, 363432413348, 102504173452, 1293140680],
  ![4749898116260, 363432413348, 102504173452, 1368501498],
  ![4749898116260, 363432413348, 102504173452, 1368501498],
  ![4749898116260, 363432413348, 102504173452, 1645100121],
  ![4749898116260, 363432413348, 102504173452, 1645100121],
  ![4749898116260, 363432413348, 102504173452, 1677531697],
  ![4749898116260, 363432413348, 102504173452, 1677531697],
  ![4749898116260, 363432413348, 102504173452, 1677531697],
  ![4749898116260, 363432413348, 102504173452, 1677531697],
  ![4749898116260, 363432413348, 102504173452, 2833369854],
  ![4749898116260, 363432413348, 102504173452, 2833369854],
  ![4749898116260, 363432413348, 102504173452, 2833369854],
  ![4749898116260, 377598477112, 102504173452, 3505267316],
  ![4749898116260, 511535118546, 102504173452, 3941199288],
  ![39449225820312, 2787412164846, 749918261664, 3941199288],
  ![40183628358913, 2787412164846, 749918261664, 4769688456],
  ![49951249600000, 2787412164846, 749918261664, 4769688456]
]
private def syn_31_31_15_chTab (i : ℕ) : Mass := syn_31_31_15_chTabList.getD i (fun _ => 0)
private theorem syn_31_31_15_chRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running syn_31_31_15.chargedWeight i k = syn_31_31_15_chTab i k :=
  running_eq_table_fast 25 syn_31_31_15.chargedWeight syn_31_31_15_chTab (by decide) (by decide +kernel)

private def syn_31_31_15_frame : Koala6974.Band74M.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 212975, 973837, [(212975, 144669237557), (121641, 0), (121641, 218763175791), (115737, 0), (35668, 0), (35668, 0), (21015, 0), (18888, 0), (18888, 0), (18888, 0), (14568, 0), (14568, 0), (14568, 0), (14568, 0), (14568, 0), (14568, 0), (14568, 0), (7717, 0), (7717, 0), (7717, 0), (6252, 14166063764), (6252, 133936641434), (6252, 2275877046300), ((240805254 / 52441 : ℚ), 0), ((240805254 / 52441 : ℚ), 0)], [(973837, 40045924353), (712448, 0), (712448, 62458249099), (712448, 0), (307785, 0), (307785, 0), (182675, 0), (164310, 0), (164310, 0), (164310, 0), (135286, 0), (135286, 0), (135286, 0), (135286, 0), (135286, 0), (135286, 0), (135286, 0), (81005, 0), (81005, 0), (81005, 0), (57871, 0), (57871, 0), (57871, 647414088212), (43125, 0), (43125, 0)]⟩
private def syn_31_31_15_v0 : Koala6974.Band74M.ExactRank.Vertex := ⟨0, 0, (2148747219927116 / 2753764575 : ℚ)⟩
private def syn_31_31_15_rest : List Koala6974.Band74M.ExactRank.Vertex := [
  ⟨261389, (163274003617708836641 / 2148739527475200 : ℚ), 144669237557⟩,
  ⟨915966, 206723, (1523980617432313200716 / 2753764575 : ℚ)⟩,
  ⟨973837, 206723, (1648330322626830499916 / 2753764575 : ℚ)⟩
]
private theorem syn_31_31_15_pointwise : syn_31_31_15.Pointwise :=
  pointwise_of_checked syn_31_31_15 syn_31_31_15_chTab syn_31_31_15_chRun syn_31_31_15_frame syn_31_31_15_v0 syn_31_31_15_rest 193539181929784513
    (by decide +kernel) (by decide +kernel) (by rw [syn_31_31_15_seedLimit_eq]; decide +kernel)

private theorem syn_31_31_15_history_step (i : Fin 24) (k : Fin 4) :
    let j : Fin 25 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (syn_31_31_15.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (syn_31_31_15.movingShape j) (WideData.reserve j) true k) ≤
      syn_31_31_15.history (i.val + 1) k :=
  history_step_of_fast syn_31_31_15 [some 0, some 0, some 0, some 0, none, none, none, some 0, none, some 0, none, none, some 0, some 0, some 1, some 1, some 0, none, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, none, none, none, some 0, some 0, some 4, some 4, none, none, none, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 7, some 6, some 0, none, none, none, none, none, none, none, some 1, some 1, some 14, some 14, some 2, none, none, none, some 4, none, none, none, none, some 14, some 85, some 83, some 14, none, none, none] (by decide +kernel) i k

theorem syn_31_31_15_valid : syn_31_31_15.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := syn_31_31_15_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [syn_31_31_15_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast syn_31_31_15 _ syn_31_31_15_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := syn_31_31_15_pointwise
  fee_bound := by unfold Profile.totalFee; rw [syn_31_31_15_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_syn_31_31_15

section Prof_syn_31_31_5
def syn_31_31_5 : Profile where
  helperShape := ![⟨348, 484, 109, 4943⟩, ⟨406, 565, 127, 6880⟩, ⟨537, 748, 169, 7833⟩, ⟨992, 1382, 311, 16705⟩, ⟨2987, 4164, 936, 49238⟩]
  historyTable := [
    ![16714, 212975, 973837, 5325225],
    ![9859, 131342, 712448, 4096576],
    ![9859, 131342, 712448, 2968729],
    ![9859, 125466, 712448, 2968729],
    ![3187, 38819, 307785, 1456849],
    ![2580, 38819, 307785, 1456849],
    ![2244, 21015, 182675, 703717],
    ![1820, 18888, 164310, 703717],
    ![1820, 18888, 164310, 703717],
    ![1313, 18888, 164310, 703717],
    ![1265, 14568, 135286, 691625],
    ![1265, 14568, 135286, 691625],
    ![1265, 14568, 135286, 691625],
    ![1265, 14568, 135286, 618904],
    ![1265, 14568, 135286, 618904],
    ![1265, 14568, 135286, 618904],
    ![1265, 14568, 135286, 618904],
    ![784, 8486, 89067, 344158],
    ![772, 8486, 89067, 344158],
    ![772, 8486, 89067, 344158],
    ![549, 6778, 62861, 325797],
    ![404, 6778, 62861, 325797],
    ![298, 6778, 62861, 325797],
    ![298, (240805254 / 52441 : ℚ), 43125, 232875],
    ![(215629994 / 786615 : ℚ), (240805254 / 52441 : ℚ), 43125, 232875]
  ]
  degreeRates := [331952669, 215838612, 431677224, 426529848, 156035954, 94701006, 60617012, 51504474, 52960602, 97978542, 44592731, 78808099, 82413902, 32265306, 123620853, 123620853, 78808099, 49885063, 26305018, 99369206, 75525863, 100609432, 286170612, 219995009, 146915440]
  heightRates := [1038994, 1732855, 765090, 779228, 2471927, 4187453, 6662527, 7876087, 7651720, 4048821, 9126521, 5079313, 4849245, 12686893, 3169218, 3169218, 5079313, 8135273, 15605875, 3989999, 5306491, 3937541, 1263836, 1698607, 2624058]
  retainedCredit := ![49951249600000, 2957962477512, 803567078496, 4769688456]
  lossCap := 304184824015058544
  prefixCap := 306326319764182090
  degCap := 274
  widCap := 4591

private def syn_31_31_5_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![6880, 438, 127, 0],
  ![6880, 438, 127, 0],
  ![13760, 876, 254, 0],
  ![13760, 876, 254, 0],
  ![13760, 876, 254, 0],
  ![13760, 876, 254, 0],
  ![13760, 876, 254, 0],
  ![13760, 876, 254, 0],
  ![13760, 876, 254, 0],
  ![15666, 1158, 338, 0],
  ![16625, 1158, 338, 0],
  ![16705, 1158, 338, 0],
  ![16705, 1158, 338, 0],
  ![16705, 1158, 338, 0],
  ![23499, 1737, 507, 0],
  ![23499, 1737, 507, 0],
  ![23499, 1737, 507, 0],
  ![23499, 1737, 507, 0],
  ![23499, 1737, 507, 0],
  ![33410, 2142, 622, 0],
  ![39905, 2142, 622, 0],
  ![49238, 3228, 936, 0],
  ![147714, 9684, 2808, 0],
  ![182657, 9684, 2808, 0],
  ![340000, 9684, 2808, 0]
]
private def syn_31_31_5_seedTab (i : ℕ) : Mass := syn_31_31_5_seedTabList.getD i (fun _ => 0)
private theorem syn_31_31_5_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (syn_31_31_5.cutWeight 0) i k = syn_31_31_5_seedTab i k :=
  running_eq_table_fast 25 (syn_31_31_5.cutWeight 0) syn_31_31_5_seedTab (by decide) (by decide +kernel)
theorem syn_31_31_5_seedLimit_eq : syn_31_31_5.seedLimit = (716386441724302 / 786615 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (syn_31_31_5.cutWeight 0) syn_31_31_5.history syn_31_31_5_seedTab syn_31_31_5_seedRun]
  decide +kernel

private def syn_31_31_5_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 6880, 565],
  ![0, 0, 6880, 565],
  ![0, 0, 13760, 1130],
  ![0, 0, 13760, 1130],
  ![0, 0, 13760, 1130],
  ![0, 0, 13760, 1130],
  ![0, 0, 13760, 1130],
  ![0, 0, 13760, 1130],
  ![0, 0, 13760, 1130],
  ![0, 0, 15666, 1496],
  ![0, 0, 16625, 1496],
  ![0, 0, 16705, 1496],
  ![0, 0, 16705, 1496],
  ![0, 0, 16705, 1496],
  ![0, 0, 23499, 2244],
  ![0, 0, 23499, 2244],
  ![0, 0, 23499, 2244],
  ![0, 0, 23499, 2244],
  ![0, 0, 23499, 2244],
  ![0, 0, 33410, 2764],
  ![0, 0, 39905, 2764],
  ![0, 0, 49238, 4164],
  ![0, 0, 147714, 12492],
  ![0, 0, 182657, 12492],
  ![0, 0, 340000, 12492]
]
private def syn_31_31_5_pointTab (i : ℕ) : Mass := syn_31_31_5_pointTabList.getD i (fun _ => 0)
private theorem syn_31_31_5_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (syn_31_31_5.cutWeight 2) i k = syn_31_31_5_pointTab i k :=
  running_eq_table_fast 25 (syn_31_31_5.cutWeight 2) syn_31_31_5_pointTab (by decide) (by decide +kernel)
private theorem syn_31_31_5_pointLimit_eq : syn_31_31_5.pointLimit = 397627290700 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (syn_31_31_5.cutWeight 2) (fun _ => syn_31_31_5.initialMass) syn_31_31_5_pointTab syn_31_31_5_pointRun]
  decide +kernel

private def syn_31_31_5_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![2283834362720, 152543547742, 42157988963, 131952238],
  ![2283834362720, 152543547742, 42157988963, 220072585],
  ![5939878602240, 388676886624, 109646014896, 220072585],
  ![5939878602240, 388676886624, 109646014896, 220072585],
  ![5939878602240, 388676886624, 109646014896, 627869458],
  ![5939878602240, 388676886624, 109646014896, 707679557],
  ![5939878602240, 388676886624, 109646014896, 1125967063],
  ![5939878602240, 388676886624, 109646014896, 1125967063],
  ![5939878602240, 388676886624, 109646014896, 1293140680],
  ![5939878602240, 388676886624, 109646014896, 1368501498],
  ![5939878602240, 388676886624, 109646014896, 1368501498],
  ![5939878602240, 388676886624, 109646014896, 1579666343],
  ![5939878602240, 388676886624, 109646014896, 1639044810],
  ![5939878602240, 388676886624, 109646014896, 1639044810],
  ![5939878602240, 388676886624, 109646014896, 1639044810],
  ![5939878602240, 388676886624, 109646014896, 1639044810],
  ![5939878602240, 388676886624, 109646014896, 1639044810],
  ![5939878602240, 388676886624, 109646014896, 2530069903],
  ![5939878602240, 388676886624, 109646014896, 2530069903],
  ![5939878602240, 388676886624, 109646014896, 2530069903],
  ![5939878602240, 388676886624, 109646014896, 3300637402],
  ![5939878602240, 518643890254, 109646014896, 3685538376],
  ![42271405780968, 2957962477512, 803567078496, 3685538376],
  ![42271405780968, 2957962477512, 803567078496, 4769688456],
  ![49951249600000, 2957962477512, 803567078496, 4769688456]
]
private def syn_31_31_5_chTab (i : ℕ) : Mass := syn_31_31_5_chTabList.getD i (fun _ => 0)
private theorem syn_31_31_5_chRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running syn_31_31_5.chargedWeight i k = syn_31_31_5_chTab i k :=
  running_eq_table_fast 25 syn_31_31_5.chargedWeight syn_31_31_5_chTab (by decide) (by decide +kernel)

private def syn_31_31_5_frame : Koala6974.Band74M.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 212975, 973837, [(212975, 152543547742), (131342, 0), (131342, 236133338882), (125466, 0), (38819, 0), (38819, 0), (21015, 0), (18888, 0), (18888, 0), (18888, 0), (14568, 0), (14568, 0), (14568, 0), (14568, 0), (14568, 0), (14568, 0), (14568, 0), (8486, 0), (8486, 0), (8486, 0), (6778, 0), (6778, 129967003630), (6778, 2439318587258), ((240805254 / 52441 : ℚ), 0), ((240805254 / 52441 : ℚ), 0)], [(973837, 42157988963), (712448, 0), (712448, 67488025933), (712448, 0), (307785, 0), (307785, 0), (182675, 0), (164310, 0), (164310, 0), (164310, 0), (135286, 0), (135286, 0), (135286, 0), (135286, 0), (135286, 0), (135286, 0), (135286, 0), (89067, 0), (89067, 0), (89067, 0), (62861, 0), (62861, 0), (62861, 693921063600), (43125, 0), (43125, 0)]⟩
private def syn_31_31_5_v0 : Koala6974.Band74M.ExactRank.Vertex := ⟨0, 0, (2148747219927116 / 2753764575 : ℚ)⟩
private def syn_31_31_5_rest : List Koala6974.Band74M.ExactRank.Vertex := [
  ⟨261389, (70795003588847070133 / 1074369763737600 : ℚ), 152543547742⟩,
  ⟨910976, 206197, (1514388644181663907916 / 2753764575 : ℚ)⟩,
  ⟨973837, 206197, (1649460559618282455116 / 2753764575 : ℚ)⟩
]
private theorem syn_31_31_5_pointwise : syn_31_31_5.Pointwise :=
  pointwise_of_checked syn_31_31_5 syn_31_31_5_chTab syn_31_31_5_chRun syn_31_31_5_frame syn_31_31_5_v0 syn_31_31_5_rest 213674095388636019
    (by decide +kernel) (by decide +kernel) (by rw [syn_31_31_5_seedLimit_eq]; decide +kernel)

private theorem syn_31_31_5_history_step (i : Fin 24) (k : Fin 4) :
    let j : Fin 25 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (syn_31_31_5.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (syn_31_31_5.movingShape j) (WideData.reserve j) true k) ≤
      syn_31_31_5.history (i.val + 1) k :=
  history_step_of_fast syn_31_31_5 [some 0, some 0, some 0, some 0, none, none, none, some 0, none, some 0, none, none, some 0, some 0, some 1, some 1, some 0, none, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, none, none, none, some 0, some 0, some 4, some 4, none, none, none, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 7, some 6, some 0, none, none, none, none, none, none, none, some 1, some 1, some 14, some 13, some 2, none, none, none, some 4, none, none, none, none, some 14, some 85, some 83, some 14, none, none, none] (by decide +kernel) i k

theorem syn_31_31_5_valid : syn_31_31_5.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := syn_31_31_5_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [syn_31_31_5_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast syn_31_31_5 _ syn_31_31_5_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := syn_31_31_5_pointwise
  fee_bound := by unfold Profile.totalFee; rw [syn_31_31_5_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_syn_31_31_5

section Prof_syn_31_31_7
def syn_31_31_7 : Profile where
  helperShape := ![⟨348, 484, 109, 4943⟩, ⟨406, 565, 127, 5885⟩, ⟨537, 748, 169, 7833⟩, ⟨992, 1382, 311, 16705⟩, ⟨2987, 4164, 936, 49238⟩]
  historyTable := [
    ![16714, 212975, 973837, 5325225],
    ![9859, 121641, 712448, 4096576],
    ![9859, 121641, 712448, 2968729],
    ![9859, 115737, 712448, 2968729],
    ![3187, 35668, 307785, 1456849],
    ![2580, 35668, 307785, 1456849],
    ![2244, 21015, 182675, 703717],
    ![1820, 18888, 164310, 703717],
    ![1820, 18888, 164310, 703717],
    ![1313, 18888, 164310, 703717],
    ![1265, 14568, 135286, 691625],
    ![1265, 14568, 135286, 691625],
    ![1265, 14568, 135286, 691625],
    ![1265, 14568, 135286, 618904],
    ![1265, 14568, 135286, 618904],
    ![1265, 14568, 135286, 618904],
    ![1265, 14568, 135286, 618904],
    ![784, 8486, 89067, 344158],
    ![772, 8486, 89067, 344158],
    ![772, 8486, 89067, 344158],
    ![549, 6778, 62861, 325797],
    ![404, 6778, 62861, 325797],
    ![298, 6778, 62861, 325797],
    ![298, (240805254 / 52441 : ℚ), 43125, 232875],
    ![(215629994 / 786615 : ℚ), (240805254 / 52441 : ℚ), 43125, 232875]
  ]
  degreeRates := [315322239, 201779869, 403559738, 398387834, 146933548, 92876577, 60617012, 51504474, 52960602, 97978542, 44592731, 78808099, 82413902, 31006631, 123620853, 123620853, 78808099, 49885063, 26305018, 99369206, 75525863, 100609432, 286170612, 219995009, 146915440]
  heightRates := [1114375, 1853097, 842318, 856523, 2623660, 4279631, 6662527, 7876087, 7651720, 4048821, 9126521, 5079313, 4849245, 13208911, 3169218, 3169218, 5079313, 8135273, 15605875, 3989999, 5306491, 3937541, 1263836, 1698607, 2624058]
  retainedCredit := ![49951249600000, 2957962477512, 803567078496, 4769688456]
  lossCap := 278867461510852877
  prefixCap := 281008957259976423
  degCap := 274
  widCap := 4591

private def syn_31_31_7_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![5885, 438, 127, 0],
  ![5885, 438, 127, 0],
  ![11770, 876, 254, 0],
  ![11770, 876, 254, 0],
  ![11770, 876, 254, 0],
  ![11770, 876, 254, 0],
  ![11770, 876, 254, 0],
  ![12288, 876, 254, 0],
  ![12288, 876, 254, 0],
  ![15666, 1158, 338, 0],
  ![16625, 1158, 338, 0],
  ![16705, 1158, 338, 0],
  ![16705, 1158, 338, 0],
  ![16705, 1158, 338, 0],
  ![23499, 1737, 507, 0],
  ![23499, 1737, 507, 0],
  ![23499, 1737, 507, 0],
  ![23499, 1737, 507, 0],
  ![23499, 1737, 507, 0],
  ![33410, 2142, 622, 0],
  ![39905, 2142, 622, 0],
  ![49238, 3228, 936, 0],
  ![147714, 9684, 2808, 0],
  ![182657, 9684, 2808, 0],
  ![340000, 9684, 2808, 0]
]
private def syn_31_31_7_seedTab (i : ℕ) : Mass := syn_31_31_7_seedTabList.getD i (fun _ => 0)
private theorem syn_31_31_7_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (syn_31_31_7.cutWeight 0) i k = syn_31_31_7_seedTab i k :=
  running_eq_table_fast 25 (syn_31_31_7.cutWeight 0) syn_31_31_7_seedTab (by decide) (by decide +kernel)
theorem syn_31_31_7_seedLimit_eq : syn_31_31_7.seedLimit = (694507786190947 / 786615 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (syn_31_31_7.cutWeight 0) syn_31_31_7.history syn_31_31_7_seedTab syn_31_31_7_seedRun]
  decide +kernel

private def syn_31_31_7_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 5885, 565],
  ![0, 0, 5885, 565],
  ![0, 0, 11770, 1130],
  ![0, 0, 11770, 1130],
  ![0, 0, 11770, 1130],
  ![0, 0, 11770, 1130],
  ![0, 0, 11770, 1130],
  ![0, 0, 12288, 1130],
  ![0, 0, 12288, 1130],
  ![0, 0, 15666, 1496],
  ![0, 0, 16625, 1496],
  ![0, 0, 16705, 1496],
  ![0, 0, 16705, 1496],
  ![0, 0, 16705, 1496],
  ![0, 0, 23499, 2244],
  ![0, 0, 23499, 2244],
  ![0, 0, 23499, 2244],
  ![0, 0, 23499, 2244],
  ![0, 0, 23499, 2244],
  ![0, 0, 33410, 2764],
  ![0, 0, 39905, 2764],
  ![0, 0, 49238, 4164],
  ![0, 0, 147714, 12492],
  ![0, 0, 182657, 12492],
  ![0, 0, 340000, 12492]
]
private def syn_31_31_7_pointTab (i : ℕ) : Mass := syn_31_31_7_pointTabList.getD i (fun _ => 0)
private theorem syn_31_31_7_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (syn_31_31_7.cutWeight 2) i k = syn_31_31_7_pointTab i k :=
  running_eq_table_fast 25 (syn_31_31_7.cutWeight 2) syn_31_31_7_pointTab (by decide) (by decide +kernel)
private theorem syn_31_31_7_pointLimit_eq : syn_31_31_7.pointLimit = 397627290700 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (syn_31_31_7.cutWeight 2) (fun _ => syn_31_31_7.initialMass) syn_31_31_7_pointTab syn_31_31_7_pointRun]
  decide +kernel

private def syn_31_31_7_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1855671376515, 144669237557, 40045924353, 141525625],
  ![1855671376515, 144669237557, 40045924353, 235343319],
  ![4749898116260, 363432413348, 102504173452, 235343319],
  ![4749898116260, 363432413348, 102504173452, 235343319],
  ![4749898116260, 363432413348, 102504173452, 666409640],
  ![4749898116260, 363432413348, 102504173452, 723257639],
  ![4749898116260, 363432413348, 102504173452, 1125967063],
  ![4749898116260, 363432413348, 102504173452, 1125967063],
  ![4749898116260, 363432413348, 102504173452, 1293140680],
  ![4749898116260, 363432413348, 102504173452, 1368501498],
  ![4749898116260, 363432413348, 102504173452, 1368501498],
  ![4749898116260, 363432413348, 102504173452, 1579666343],
  ![4749898116260, 363432413348, 102504173452, 1639044810],
  ![4749898116260, 363432413348, 102504173452, 1677531697],
  ![4749898116260, 363432413348, 102504173452, 1677531697],
  ![4749898116260, 363432413348, 102504173452, 1677531697],
  ![4749898116260, 363432413348, 102504173452, 1677531697],
  ![4749898116260, 363432413348, 102504173452, 2530069903],
  ![4749898116260, 363432413348, 102504173452, 2530069903],
  ![4749898116260, 363432413348, 102504173452, 2530069903],
  ![4749898116260, 373531921901, 102504173452, 3300637402],
  ![4953807212816, 518643890254, 102504173452, 3685538376],
  ![42271405780968, 2957962477512, 803567078496, 3685538376],
  ![42271405780968, 2957962477512, 803567078496, 4769688456],
  ![49951249600000, 2957962477512, 803567078496, 4769688456]
]
private def syn_31_31_7_chTab (i : ℕ) : Mass := syn_31_31_7_chTabList.getD i (fun _ => 0)
private theorem syn_31_31_7_chRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running syn_31_31_7.chargedWeight i k = syn_31_31_7_chTab i k :=
  running_eq_table_fast 25 syn_31_31_7.chargedWeight syn_31_31_7_chTab (by decide) (by decide +kernel)

private def syn_31_31_7_frame : Koala6974.Band74M.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 212975, 973837, [(212975, 144669237557), (121641, 0), (121641, 218763175791), (115737, 0), (35668, 0), (35668, 0), (21015, 0), (18888, 0), (18888, 0), (18888, 0), (14568, 0), (14568, 0), (14568, 0), (14568, 0), (14568, 0), (14568, 0), (14568, 0), (8486, 0), (8486, 0), (8486, 0), (6778, 10099508553), (6778, 145111968353), (6778, 2439318587258), ((240805254 / 52441 : ℚ), 0), ((240805254 / 52441 : ℚ), 0)], [(973837, 40045924353), (712448, 0), (712448, 62458249099), (712448, 0), (307785, 0), (307785, 0), (182675, 0), (164310, 0), (164310, 0), (164310, 0), (135286, 0), (135286, 0), (135286, 0), (135286, 0), (135286, 0), (135286, 0), (135286, 0), (89067, 0), (89067, 0), (89067, 0), (62861, 0), (62861, 0), (62861, 701062905044), (43125, 0), (43125, 0)]⟩
private def syn_31_31_7_v0 : Koala6974.Band74M.ExactRank.Vertex := ⟨0, 0, (2148747219927116 / 2753764575 : ℚ)⟩
private def syn_31_31_7_rest : List Koala6974.Band74M.ExactRank.Vertex := [
  ⟨261389, (163274003617708836641 / 2148739527475200 : ℚ), 144669237557⟩,
  ⟨910976, 206197, (1514388644181663907916 / 2753764575 : ℚ)⟩,
  ⟨973837, 206197, (1649460559618282455116 / 2753764575 : ℚ)⟩
]
private theorem syn_31_31_7_pointwise : syn_31_31_7.Pointwise :=
  pointwise_of_checked syn_31_31_7 syn_31_31_7_chTab syn_31_31_7_chRun syn_31_31_7_frame syn_31_31_7_v0 syn_31_31_7_rest 202573199873376841
    (by decide +kernel) (by decide +kernel) (by rw [syn_31_31_7_seedLimit_eq]; decide +kernel)

private theorem syn_31_31_7_history_step (i : Fin 24) (k : Fin 4) :
    let j : Fin 25 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (syn_31_31_7.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (syn_31_31_7.movingShape j) (WideData.reserve j) true k) ≤
      syn_31_31_7.history (i.val + 1) k :=
  history_step_of_fast syn_31_31_7 [some 0, some 0, some 0, some 0, none, none, none, some 0, none, some 0, none, none, some 0, some 0, some 1, some 1, some 0, none, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, none, none, none, some 0, some 0, some 4, some 4, none, none, none, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 7, some 6, some 0, none, none, none, none, none, none, none, some 1, some 1, some 14, some 13, some 2, none, none, none, some 4, none, none, none, none, some 14, some 85, some 83, some 14, none, none, none] (by decide +kernel) i k

theorem syn_31_31_7_valid : syn_31_31_7.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := syn_31_31_7_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [syn_31_31_7_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast syn_31_31_7 _ syn_31_31_7_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := syn_31_31_7_pointwise
  fee_bound := by unfold Profile.totalFee; rw [syn_31_31_7_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_syn_31_31_7

section Prof_syn_31_31_9
def syn_31_31_9 : Profile where
  helperShape := ![⟨348, 484, 109, 4943⟩, ⟨406, 565, 127, 6880⟩, ⟨537, 748, 169, 9171⟩, ⟨992, 1382, 311, 14302⟩, ⟨2987, 4164, 936, 49238⟩]
  historyTable := [
    ![16714, 212975, 973837, 5325225],
    ![9859, 131342, 712448, 4096576],
    ![9859, 131342, 712448, 2968729],
    ![9859, 125466, 712448, 2968729],
    ![3187, 38819, 307785, 1456849],
    ![2580, 38819, 307785, 1456849],
    ![2244, 23281, 201464, 823923],
    ![1820, 20718, 180259, 823923],
    ![1820, 20718, 180259, 823923],
    ![1313, 20718, 180259, 823923],
    ![1265, 15835, 147113, 799236],
    ![1265, 15835, 147113, 799236],
    ![1265, 15835, 147113, 799236],
    ![1265, 15835, 147113, 640000],
    ![1265, 15835, 147113, 640000],
    ![1265, 15835, 147113, 640000],
    ![1265, 15835, 147113, 640000],
    ![784, 7717, 81005, 332765],
    ![772, 7717, 81005, 332765],
    ![772, 7717, 81005, 332765],
    ![549, 6252, 57871, 291550],
    ![404, 6252, 57871, 291550],
    ![298, 6252, 57871, 291550],
    ![298, (240805254 / 52441 : ℚ), 43125, 232875],
    ![(215629994 / 786615 : ℚ), (240805254 / 52441 : ℚ), 43125, 232875]
  ]
  degreeRates := [331952669, 215838612, 431677224, 426529848, 156035954, 98153046, 68106839, 54331537, 59150713, 109002032, 46649706, 80803458, 91263754, 34322281, 136895631, 136895631, 80803458, 44670230, 26305018, 88997212, 71295391, 94240864, 267064908, 219995009, 146915440]
  heightRates := [1038994, 1732855, 765090, 779228, 2471927, 4041440, 5909024, 7455919, 6831675, 3620579, 8715765, 4945082, 4361139, 11914699, 2844222, 2844222, 4945082, 9110514, 15605875, 4475685, 5635478, 4210683, 1361791, 1698607, 2624058]
  retainedCredit := ![49951249600000, 2787412164846, 749918261664, 4769688456]
  lossCap := 295169838248869446
  prefixCap := 297311333997992992
  degCap := 274
  widCap := 4591

private def syn_31_31_9_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![6880, 438, 127, 0],
  ![6880, 438, 127, 0],
  ![13760, 876, 254, 0],
  ![13760, 876, 254, 0],
  ![13760, 876, 254, 0],
  ![13760, 876, 254, 0],
  ![13760, 876, 254, 0],
  ![13760, 876, 254, 0],
  ![13760, 876, 254, 0],
  ![18342, 1158, 338, 0],
  ![18342, 1158, 338, 0],
  ![18342, 1158, 338, 0],
  ![18342, 1158, 338, 0],
  ![18342, 1158, 338, 0],
  ![27513, 1737, 507, 0],
  ![27513, 1737, 507, 0],
  ![27513, 1737, 507, 0],
  ![27513, 1737, 507, 0],
  ![27513, 1737, 507, 0],
  ![28604, 2142, 622, 0],
  ![39905, 2142, 622, 0],
  ![49238, 3228, 936, 0],
  ![147714, 9684, 2808, 0],
  ![182657, 9684, 2808, 0],
  ![340000, 9684, 2808, 0]
]
private def syn_31_31_9_seedTab (i : ℕ) : Mass := syn_31_31_9_seedTabList.getD i (fun _ => 0)
private theorem syn_31_31_9_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (syn_31_31_9.cutWeight 0) i k = syn_31_31_9_seedTab i k :=
  running_eq_table_fast 25 (syn_31_31_9.cutWeight 0) syn_31_31_9_seedTab (by decide) (by decide +kernel)
theorem syn_31_31_9_seedLimit_eq : syn_31_31_9.seedLimit = (708134800817557 / 786615 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (syn_31_31_9.cutWeight 0) syn_31_31_9.history syn_31_31_9_seedTab syn_31_31_9_seedRun]
  decide +kernel

private def syn_31_31_9_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 6880, 565],
  ![0, 0, 6880, 565],
  ![0, 0, 13760, 1130],
  ![0, 0, 13760, 1130],
  ![0, 0, 13760, 1130],
  ![0, 0, 13760, 1130],
  ![0, 0, 13760, 1130],
  ![0, 0, 13760, 1130],
  ![0, 0, 13760, 1130],
  ![0, 0, 18342, 1496],
  ![0, 0, 18342, 1496],
  ![0, 0, 18342, 1496],
  ![0, 0, 18342, 1496],
  ![0, 0, 18342, 1496],
  ![0, 0, 27513, 2244],
  ![0, 0, 27513, 2244],
  ![0, 0, 27513, 2244],
  ![0, 0, 27513, 2244],
  ![0, 0, 27513, 2244],
  ![0, 0, 28604, 2764],
  ![0, 0, 39905, 2764],
  ![0, 0, 49238, 4164],
  ![0, 0, 147714, 12492],
  ![0, 0, 182657, 12492],
  ![0, 0, 340000, 12492]
]
private def syn_31_31_9_pointTab (i : ℕ) : Mass := syn_31_31_9_pointTabList.getD i (fun _ => 0)
private theorem syn_31_31_9_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (syn_31_31_9.cutWeight 2) i k = syn_31_31_9_pointTab i k :=
  running_eq_table_fast 25 (syn_31_31_9.cutWeight 2) syn_31_31_9_pointTab (by decide) (by decide +kernel)
private theorem syn_31_31_9_pointLimit_eq : syn_31_31_9.pointLimit = 397627290700 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (syn_31_31_9.cutWeight 2) (fun _ => syn_31_31_9.initialMass) syn_31_31_9_pointTab syn_31_31_9_pointRun]
  decide +kernel

private def syn_31_31_9_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![2283834362720, 152543547742, 42157988963, 131952238],
  ![2283834362720, 152543547742, 42157988963, 220072585],
  ![5939878602240, 388676886624, 109646014896, 220072585],
  ![5939878602240, 388676886624, 109646014896, 220072585],
  ![5939878602240, 388676886624, 109646014896, 627869458],
  ![5939878602240, 388676886624, 109646014896, 683003360],
  ![5939878602240, 388676886624, 109646014896, 998625056],
  ![5939878602240, 388676886624, 109646014896, 998625056],
  ![5939878602240, 388676886624, 109646014896, 1154553075],
  ![5939878602240, 388676886624, 109646014896, 1223755702],
  ![5939878602240, 388676886624, 109646014896, 1223755702],
  ![5939878602240, 388676886624, 109646014896, 1537920502],
  ![5939878602240, 388676886624, 109646014896, 1537920502],
  ![5939878602240, 388676886624, 109646014896, 1537920502],
  ![5939878602240, 388676886624, 109646014896, 1537920502],
  ![5939878602240, 388676886624, 109646014896, 1537920502],
  ![5939878602240, 388676886624, 109646014896, 1537920502],
  ![5939878602240, 388676886624, 109646014896, 2833369854],
  ![5939878602240, 388676886624, 109646014896, 2833369854],
  ![5939878602240, 388676886624, 109646014896, 2833369854],
  ![5939878602240, 388676886624, 109646014896, 3505267316],
  ![5939878602240, 511535118546, 109646014896, 3941199288],
  ![39449225820312, 2787412164846, 749918261664, 3941199288],
  ![40183628358913, 2787412164846, 749918261664, 4769688456],
  ![49951249600000, 2787412164846, 749918261664, 4769688456]
]
private def syn_31_31_9_chTab (i : ℕ) : Mass := syn_31_31_9_chTabList.getD i (fun _ => 0)
private theorem syn_31_31_9_chRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running syn_31_31_9.chargedWeight i k = syn_31_31_9_chTab i k :=
  running_eq_table_fast 25 syn_31_31_9.chargedWeight syn_31_31_9_chTab (by decide) (by decide +kernel)

private def syn_31_31_9_frame : Koala6974.Band74M.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 212975, 973837, [(212975, 152543547742), (131342, 0), (131342, 236133338882), (125466, 0), (38819, 0), (38819, 0), (23281, 0), (20718, 0), (20718, 0), (20718, 0), (15835, 0), (15835, 0), (15835, 0), (15835, 0), (15835, 0), (15835, 0), (15835, 0), (7717, 0), (7717, 0), (7717, 0), (6252, 0), (6252, 122858231922), (6252, 2275877046300), ((240805254 / 52441 : ℚ), 0), ((240805254 / 52441 : ℚ), 0)], [(973837, 42157988963), (712448, 0), (712448, 67488025933), (712448, 0), (307785, 0), (307785, 0), (201464, 0), (180259, 0), (180259, 0), (180259, 0), (147113, 0), (147113, 0), (147113, 0), (147113, 0), (147113, 0), (147113, 0), (147113, 0), (81005, 0), (81005, 0), (81005, 0), (57871, 0), (57871, 0), (57871, 640272246768), (43125, 0), (43125, 0)]⟩
private def syn_31_31_9_v0 : Koala6974.Band74M.ExactRank.Vertex := ⟨0, 0, (2148747219927116 / 2753764575 : ℚ)⟩
private def syn_31_31_9_rest : List Koala6974.Band74M.ExactRank.Vertex := [
  ⟨261389, (70795003588847070133 / 1074369763737600 : ℚ), 152543547742⟩,
  ⟨915966, 206723, (1523980617432313200716 / 2753764575 : ℚ)⟩,
  ⟨973837, 206723, (1648330322626830499916 / 2753764575 : ℚ)⟩
]
private theorem syn_31_31_9_pointwise : syn_31_31_9.Pointwise :=
  pointwise_of_checked syn_31_31_9 syn_31_31_9_chTab syn_31_31_9_chRun syn_31_31_9_frame syn_31_31_9_v0 syn_31_31_9_rest 204688993826792427
    (by decide +kernel) (by decide +kernel) (by rw [syn_31_31_9_seedLimit_eq]; decide +kernel)

private theorem syn_31_31_9_history_step (i : Fin 24) (k : Fin 4) :
    let j : Fin 25 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (syn_31_31_9.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (syn_31_31_9.movingShape j) (WideData.reserve j) true k) ≤
      syn_31_31_9.history (i.val + 1) k :=
  history_step_of_fast syn_31_31_9 [some 0, some 0, some 0, some 0, none, none, none, some 0, none, some 0, none, none, some 0, some 0, some 1, some 1, some 0, none, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, none, none, none, some 0, some 0, some 4, some 3, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 7, some 6, some 0, none, none, none, none, none, none, none, some 1, some 1, some 14, some 14, some 2, none, none, none, some 4, none, none, none, none, some 14, some 85, some 83, some 14, none, none, none] (by decide +kernel) i k

theorem syn_31_31_9_valid : syn_31_31_9.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := syn_31_31_9_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [syn_31_31_9_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast syn_31_31_9 _ syn_31_31_9_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := syn_31_31_9_pointwise
  fee_bound := by unfold Profile.totalFee; rw [syn_31_31_9_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_syn_31_31_9

end
end Koala6974.Band74M.WideProfiles
end Band74M
