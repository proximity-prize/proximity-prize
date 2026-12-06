import ProximityPrize.SubmissionLower.Z6969PoleFast_73
import ProximityPrize.SubmissionLower.Z6969Pack0642_73
set_option Elab.async false

-- merged module Z6969Pack0643
section Merged_Z6969Pack0643

set_option Elab.async false

-- Source: Research6969.TerminalRanks20To23
section Z6969Source0884
set_option autoImplicit true
namespace Research6969.PackedRanks.TerminalRanks20To23
open Research6966.HelperWindowMoments (Block packedBlock Checked grouped_from_blocks)
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem moment2789_610 : P1_7_1.groupedPoleMoment 2789 610 ≤ 1675899178680 :=
  _root_.ZPoleFast.certified_of_fast 2789 610 1675899178680 (by decide) (by decide +kernel)

theorem moment2789_630 : P1_7_1.groupedPoleMoment 2789 630 ≤ 1718433691636 :=
  _root_.ZPoleFast.certified_of_fast 2789 630 1718433691636 (by decide) (by decide +kernel)

theorem moment2790_630 : P1_7_1.groupedPoleMoment 2790 630 ≤ 1720419448636 :=
  _root_.ZPoleFast.certified_of_fast 2790 630 1720419448636 (by decide) (by decide +kernel)

theorem moment3201_702 : P1_7_1.groupedPoleMoment 3201 702 ≤ 2912992731804 :=
  _root_.ZPoleFast.certified_of_fast 3201 702 2912992731804 (by decide) (by decide +kernel)

end Research6969.PackedRanks.TerminalRanks20To23

namespace Research6969.PackedRanks.TerminalRanks20To23
open Research6969.TerminalAuxBanks
theorem rank20 (u:ℕ) : P3_7_1.BankOK (bank20 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank20 u).shape (by change 2*610≤2000;decide) (by change 2000+610≤2789+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (2000-2*610) 610=6*242679148707840:=by decide
  change 6*P1_7_1.nodeRows (bank20 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank20 u).shape=262144*P1_7_1_2.sixPerNode (2000-2*610) 610 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank20 u).shape=242679148707840; omega, moment2789_610,by change 2789<K1.p;decide⟩
theorem rank21 (u:ℕ) : P3_7_1.BankOK (bank21 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank21 u).shape (by change 2*630≤2000;decide) (by change 2000+630≤2789+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (2000-2*630) 630=6*248682526801920:=by decide
  change 6*P1_7_1.nodeRows (bank21 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank21 u).shape=262144*P1_7_1_2.sixPerNode (2000-2*630) 630 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank21 u).shape=248682526801920; omega, moment2789_630,by change 2789<K1.p;decide⟩
theorem rank22 (u:ℕ) : P3_7_1.BankOK (bank22 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank22 u).shape (by change 2*630≤2000;decide) (by change 2000+630≤2790+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (2000-2*630) 630=6*248682526801920:=by decide
  change 6*P1_7_1.nodeRows (bank22 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank22 u).shape=262144*P1_7_1_2.sixPerNode (2000-2*630) 630 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank22 u).shape=248682526801920; omega, moment2790_630,by change 2790<K1.p;decide⟩
theorem rank23 (u:ℕ) : P3_7_1.BankOK (bank23 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank23 u).shape (by change 2*702≤2300;decide) (by change 2300+702≤3201+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (2300-2*702) 702=6*369170633195520:=by decide
  change 6*P1_7_1.nodeRows (bank23 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank23 u).shape=262144*P1_7_1_2.sixPerNode (2300-2*702) 702 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank23 u).shape=369170633195520; omega, moment3201_702,by change 3201<K1.p;decide⟩
end Research6969.PackedRanks.TerminalRanks20To23
end Z6969Source0884

-- Source: Research6969.TerminalRanks24To27
section Z6969Source0885
set_option autoImplicit true
namespace Research6969.PackedRanks.TerminalRanks24To27
open Research6966.HelperWindowMoments (Block packedBlock Checked grouped_from_blocks)
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem moment3203_702 : P1_7_1.groupedPoleMoment 3203 702 ≤ 2918855628076 :=
  _root_.ZPoleFast.certified_of_fast 3203 702 2918855628076 (by decide) (by decide +kernel)

theorem moment3203_724 : P1_7_1.groupedPoleMoment 3203 724 ≤ 2989680899568 :=
  _root_.ZPoleFast.certified_of_fast 3203 724 2989680899568 (by decide) (by decide +kernel)

theorem moment3204_702 : P1_7_1.groupedPoleMoment 3204 702 ≤ 2921790084349 :=
  _root_.ZPoleFast.certified_of_fast 3204 702 2921790084349 (by decide) (by decide +kernel)

theorem moment3204_724 : P1_7_1.groupedPoleMoment 3204 724 ≤ 2992689220368 :=
  _root_.ZPoleFast.certified_of_fast 3204 724 2992689220368 (by decide) (by decide +kernel)

end Research6969.PackedRanks.TerminalRanks24To27

namespace Research6969.PackedRanks.TerminalRanks24To27
open Research6969.TerminalAuxBanks
theorem rank24 (u:ℕ) : P3_7_1.BankOK (bank24 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank24 u).shape (by change 2*702≤2300;decide) (by change 2300+702≤3203+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (2300-2*702) 702=6*369170633195520:=by decide
  change 6*P1_7_1.nodeRows (bank24 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank24 u).shape=262144*P1_7_1_2.sixPerNode (2300-2*702) 702 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank24 u).shape=369170633195520; omega, moment3203_702,by change 3203<K1.p;decide⟩
theorem rank25 (u:ℕ) : P3_7_1.BankOK (bank25 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank25 u).shape (by change 2*724≤2300;decide) (by change 2300+724≤3203+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (2300-2*724) 724=6*377903408742400:=by decide
  change 6*P1_7_1.nodeRows (bank25 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank25 u).shape=262144*P1_7_1_2.sixPerNode (2300-2*724) 724 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank25 u).shape=377903408742400; omega, moment3203_724,by change 3203<K1.p;decide⟩
theorem rank26 (u:ℕ) : P3_7_1.BankOK (bank26 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank26 u).shape (by change 2*702≤2300;decide) (by change 2300+702≤3204+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (2300-2*702) 702=6*369170633195520:=by decide
  change 6*P1_7_1.nodeRows (bank26 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank26 u).shape=262144*P1_7_1_2.sixPerNode (2300-2*702) 702 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank26 u).shape=369170633195520; omega, moment3204_702,by change 3204<K1.p;decide⟩
theorem rank27 (u:ℕ) : P3_7_1.BankOK (bank27 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank27 u).shape (by change 2*724≤2300;decide) (by change 2300+724≤3204+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (2300-2*724) 724=6*377903408742400:=by decide
  change 6*P1_7_1.nodeRows (bank27 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank27 u).shape=262144*P1_7_1_2.sixPerNode (2300-2*724) 724 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank27 u).shape=377903408742400; omega, moment3204_724,by change 3204<K1.p;decide⟩
end Research6969.PackedRanks.TerminalRanks24To27
end Z6969Source0885

end Merged_Z6969Pack0643

-- merged module Z6969Pack0644
section Merged_Z6969Pack0644

set_option Elab.async false

-- Source: Research6969.TerminalRanks28To31
section Z6969Source0886
set_option autoImplicit true
namespace Research6969.PackedRanks.TerminalRanks28To31
open Research6966.HelperWindowMoments (Block packedBlock Checked grouped_from_blocks)
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem moment3206_702 : P1_7_1.groupedPoleMoment 3206 702 ≤ 2927665016684 :=
  _root_.ZPoleFast.certified_of_fast 3206 702 2927665016684 (by decide) (by decide +kernel)

theorem moment3206_724 : P1_7_1.groupedPoleMoment 3206 724 ≤ 2998712046218 :=
  _root_.ZPoleFast.certified_of_fast 3206 724 2998712046218 (by decide) (by decide +kernel)

theorem moment3207_685 : P1_7_1.groupedPoleMoment 3207 685 ≤ 2875125099115 :=
  _root_.ZPoleFast.certified_of_fast 3207 685 2875125099115 (by decide) (by decide +kernel)

theorem moment3207_702 : P1_7_1.groupedPoleMoment 3207 702 ≤ 2930605494152 :=
  _root_.ZPoleFast.certified_of_fast 3207 702 2930605494152 (by decide) (by decide +kernel)

end Research6969.PackedRanks.TerminalRanks28To31

namespace Research6969.PackedRanks.TerminalRanks28To31
open Research6969.TerminalAuxBanks
theorem rank28 (u:ℕ) : P3_7_1.BankOK (bank28 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank28 u).shape (by change 2*702≤2300;decide) (by change 2300+702≤3206+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (2300-2*702) 702=6*369170633195520:=by decide
  change 6*P1_7_1.nodeRows (bank28 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank28 u).shape=262144*P1_7_1_2.sixPerNode (2300-2*702) 702 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank28 u).shape=369170633195520; omega, moment3206_702,by change 3206<K1.p;decide⟩
theorem rank29 (u:ℕ) : P3_7_1.BankOK (bank29 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank29 u).shape (by change 2*724≤2300;decide) (by change 2300+724≤3206+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (2300-2*724) 724=6*377903408742400:=by decide
  change 6*P1_7_1.nodeRows (bank29 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank29 u).shape=262144*P1_7_1_2.sixPerNode (2300-2*724) 724 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank29 u).shape=377903408742400; omega, moment3206_724,by change 3206<K1.p;decide⟩
theorem rank30 (u:ℕ) : P3_7_1.BankOK (bank30 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank30 u).shape (by change 2*685≤2300;decide) (by change 2300+685≤3207+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (2300-2*685) 685=6*362345092874240:=by decide
  change 6*P1_7_1.nodeRows (bank30 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank30 u).shape=262144*P1_7_1_2.sixPerNode (2300-2*685) 685 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank30 u).shape=362345092874240; omega, moment3207_685,by change 3207<K1.p;decide⟩
theorem rank31 (u:ℕ) : P3_7_1.BankOK (bank31 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank31 u).shape (by change 2*702≤2300;decide) (by change 2300+702≤3207+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (2300-2*702) 702=6*369170633195520:=by decide
  change 6*P1_7_1.nodeRows (bank31 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank31 u).shape=262144*P1_7_1_2.sixPerNode (2300-2*702) 702 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank31 u).shape=369170633195520; omega, moment3207_702,by change 3207<K1.p;decide⟩
end Research6969.PackedRanks.TerminalRanks28To31
end Z6969Source0886

-- Source: Research6969.TerminalRanks36To39
section Z6969Source0887
set_option autoImplicit true
namespace Research6969.PackedRanks.TerminalRanks36To39
open Research6966.HelperWindowMoments (Block packedBlock Checked grouped_from_blocks)
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem moment3209_702 : P1_7_1.groupedPoleMoment 3209 702 ≤ 2936492475204 :=
  _root_.ZPoleFast.certified_of_fast 3209 702 2936492475204 (by decide) (by decide +kernel)

theorem moment3209_724 : P1_7_1.groupedPoleMoment 3209 724 ≤ 3007761756493 :=
  _root_.ZPoleFast.certified_of_fast 3209 724 3007761756493 (by decide) (by decide +kernel)

theorem moment3620_775 : P1_7_1.groupedPoleMoment 3620 775 ≤ 4674619806217 :=
  _root_.ZPoleFast.certified_of_fast 3620 775 4674619806217 (by decide) (by decide +kernel)

theorem moment3623_775 : P1_7_1.groupedPoleMoment 3623 775 ≤ 4687093383477 :=
  _root_.ZPoleFast.certified_of_fast 3623 775 4687093383477 (by decide) (by decide +kernel)

end Research6969.PackedRanks.TerminalRanks36To39

namespace Research6969.PackedRanks.TerminalRanks36To39
open Research6969.TerminalAuxBanks
theorem rank36 (u:ℕ) : P3_7_1.BankOK (bank36 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank36 u).shape (by change 2*702≤2300;decide) (by change 2300+702≤3209+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (2300-2*702) 702=6*369170633195520:=by decide
  change 6*P1_7_1.nodeRows (bank36 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank36 u).shape=262144*P1_7_1_2.sixPerNode (2300-2*702) 702 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank36 u).shape=369170633195520; omega, moment3209_702,by change 3209<K1.p;decide⟩
theorem rank37 (u:ℕ) : P3_7_1.BankOK (bank37 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank37 u).shape (by change 2*724≤2300;decide) (by change 2300+724≤3209+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (2300-2*724) 724=6*377903408742400:=by decide
  change 6*P1_7_1.nodeRows (bank37 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank37 u).shape=262144*P1_7_1_2.sixPerNode (2300-2*724) 724 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank37 u).shape=377903408742400; omega, moment3209_724,by change 3209<K1.p;decide⟩
theorem rank38 (u:ℕ) : P3_7_1.BankOK (bank38 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank38 u).shape (by change 2*775≤2600;decide) (by change 2600+775≤3620+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (2600-2*775) 775=6*523640687820800:=by decide
  change 6*P1_7_1.nodeRows (bank38 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank38 u).shape=262144*P1_7_1_2.sixPerNode (2600-2*775) 775 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank38 u).shape=523640687820800; omega, moment3620_775,by change 3620<K1.p;decide⟩
theorem rank39 (u:ℕ) : P3_7_1.BankOK (bank39 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank39 u).shape (by change 2*775≤2600;decide) (by change 2600+775≤3623+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (2600-2*775) 775=6*523640687820800:=by decide
  change 6*P1_7_1.nodeRows (bank39 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank39 u).shape=262144*P1_7_1_2.sixPerNode (2600-2*775) 775 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank39 u).shape=523640687820800; omega, moment3623_775,by change 3623<K1.p;decide⟩
end Research6969.PackedRanks.TerminalRanks36To39
end Z6969Source0887

end Merged_Z6969Pack0644

-- merged module Z6969Pack0645
section Merged_Z6969Pack0645

set_option Elab.async false

-- Source: Research6969.TerminalRanks48To51
set_option autoImplicit true
namespace Research6969.PackedRanks.TerminalRanks48To51
open Research6966.HelperWindowMoments (Block packedBlock Checked grouped_from_blocks)
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem moment3626_793 : P1_7_1.groupedPoleMoment 3626 793 ≤ 4784491173220 :=
  _root_.ZPoleFast.certified_of_fast 3626 793 4784491173220 (by decide) (by decide +kernel)

theorem moment3627_754 : P1_7_1.groupedPoleMoment 3627 754 ≤ 4603752129931 :=
  _root_.ZPoleFast.certified_of_fast 3627 754 4603752129931 (by decide) (by decide +kernel)

theorem moment3627_775 : P1_7_1.groupedPoleMoment 3627 775 ≤ 4703759984781 :=
  _root_.ZPoleFast.certified_of_fast 3627 775 4703759984781 (by decide) (by decide +kernel)

theorem moment3627_793 : P1_7_1.groupedPoleMoment 3627 793 ≤ 4788739883894 :=
  _root_.ZPoleFast.certified_of_fast 3627 793 4788739883894 (by decide) (by decide +kernel)

end Research6969.PackedRanks.TerminalRanks48To51

namespace Research6969.PackedRanks.TerminalRanks48To51
open Research6969.TerminalAuxBanks
theorem rank48 (u:ℕ) : P3_7_1.BankOK (bank48 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank48 u).shape (by change 2*793≤2600;decide) (by change 2600+793≤3626+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (2600-2*793) 793=6*532875289296896:=by decide
  change 6*P1_7_1.nodeRows (bank48 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank48 u).shape=262144*P1_7_1_2.sixPerNode (2600-2*793) 793 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank48 u).shape=532875289296896; omega, moment3626_793,by change 3626<K1.p;decide⟩
theorem rank49 (u:ℕ) : P3_7_1.BankOK (bank49 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank49 u).shape (by change 2*754≤2600;decide) (by change 2600+754≤3627+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (2600-2*754) 754=6*512754163384320:=by decide
  change 6*P1_7_1.nodeRows (bank49 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank49 u).shape=262144*P1_7_1_2.sixPerNode (2600-2*754) 754 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank49 u).shape=512754163384320; omega, moment3627_754,by change 3627<K1.p;decide⟩
theorem rank50 (u:ℕ) : P3_7_1.BankOK (bank50 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank50 u).shape (by change 2*775≤2600;decide) (by change 2600+775≤3627+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (2600-2*775) 775=6*523640687820800:=by decide
  change 6*P1_7_1.nodeRows (bank50 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank50 u).shape=262144*P1_7_1_2.sixPerNode (2600-2*775) 775 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank50 u).shape=523640687820800; omega, moment3627_775,by change 3627<K1.p;decide⟩
theorem rank51 (u:ℕ) : P3_7_1.BankOK (bank51 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank51 u).shape (by change 2*793≤2600;decide) (by change 2600+793≤3627+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (2600-2*793) 793=6*532875289296896:=by decide
  change 6*P1_7_1.nodeRows (bank51 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank51 u).shape=262144*P1_7_1_2.sixPerNode (2600-2*793) 793 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank51 u).shape=532875289296896; omega, moment3627_793,by change 3627<K1.p;decide⟩
end Research6969.PackedRanks.TerminalRanks48To51

end Merged_Z6969Pack0645

-- merged module Z6969Pack0646
section Merged_Z6969Pack0646

set_option Elab.async false

-- Source: Research6969.TerminalRanks56To59
set_option autoImplicit true
namespace Research6969.PackedRanks.TerminalRanks56To59
open Research6966.HelperWindowMoments (Block packedBlock Checked grouped_from_blocks)
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem moment3896_812 : P1_7_1.groupedPoleMoment 3896 812 ≤ 6140432144913 :=
  _root_.ZPoleFast.certified_of_fast 3896 812 6140432144913 (by decide) (by decide +kernel)

theorem moment3896_854 : P1_7_1.groupedPoleMoment 3896 854 ≤ 6387110095257 :=
  _root_.ZPoleFast.certified_of_fast 3896 854 6387110095257 (by decide) (by decide +kernel)

theorem moment3896_882 : P1_7_1.groupedPoleMoment 3896 882 ≤ 6549254417644 :=
  _root_.ZPoleFast.certified_of_fast 3896 882 6549254417644 (by decide) (by decide +kernel)

theorem moment3901_854 : P1_7_1.groupedPoleMoment 3901 854 ≤ 6413535689982 :=
  _root_.ZPoleFast.certified_of_fast 3901 854 6413535689982 (by decide) (by decide +kernel)

end Research6969.PackedRanks.TerminalRanks56To59

namespace Research6969.PackedRanks.TerminalRanks56To59
open Research6969.TerminalAuxBanks
theorem rank56 (u:ℕ) : P3_7_1.BankOK (bank56 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank56 u).shape (by change 2*812≤2800;decide) (by change 2800+812≤3896+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (2800-2*812) 812=6*640331821875200:=by decide
  change 6*P1_7_1.nodeRows (bank56 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank56 u).shape=262144*P1_7_1_2.sixPerNode (2800-2*812) 812 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank56 u).shape=640331821875200; omega, moment3896_812,by change 3896<K1.p;decide⟩
theorem rank57 (u:ℕ) : P3_7_1.BankOK (bank57 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank57 u).shape (by change 2*854≤2800;decide) (by change 2800+854≤3896+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (2800-2*854) 854=6*665461916958720:=by decide
  change 6*P1_7_1.nodeRows (bank57 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank57 u).shape=262144*P1_7_1_2.sixPerNode (2800-2*854) 854 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank57 u).shape=665461916958720; omega, moment3896_854,by change 3896<K1.p;decide⟩
theorem rank58 (u:ℕ) : P3_7_1.BankOK (bank58 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank58 u).shape (by change 2*882≤2800;decide) (by change 2800+882≤3896+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (2800-2*882) 882=6*681932636815360:=by decide
  change 6*P1_7_1.nodeRows (bank58 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank58 u).shape=262144*P1_7_1_2.sixPerNode (2800-2*882) 882 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank58 u).shape=681932636815360; omega, moment3896_882,by change 3896<K1.p;decide⟩
theorem rank59 (u:ℕ) : P3_7_1.BankOK (bank59 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank59 u).shape (by change 2*854≤2800;decide) (by change 2800+854≤3901+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (2800-2*854) 854=6*665461916958720:=by decide
  change 6*P1_7_1.nodeRows (bank59 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank59 u).shape=262144*P1_7_1_2.sixPerNode (2800-2*854) 854 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank59 u).shape=665461916958720; omega, moment3901_854,by change 3901<K1.p;decide⟩
end Research6969.PackedRanks.TerminalRanks56To59

end Merged_Z6969Pack0646

-- merged module Z6969Pack0647
section Merged_Z6969Pack0647

set_option Elab.async false

-- Source: Research6969.TerminalRanks60To63
set_option autoImplicit true
namespace Research6969.PackedRanks.TerminalRanks60To63
open Research6966.HelperWindowMoments (Block packedBlock Checked grouped_from_blocks)
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem moment3901_882 : P1_7_1.groupedPoleMoment 3901 882 ≤ 6576375970149 :=
  _root_.ZPoleFast.certified_of_fast 3901 882 6576375970149 (by decide) (by decide +kernel)

theorem moment3902_834 : P1_7_1.groupedPoleMoment 3902 834 ≤ 6301295063987 :=
  _root_.ZPoleFast.certified_of_fast 3902 834 6301295063987 (by decide) (by decide +kernel)

theorem moment3902_854 : P1_7_1.groupedPoleMoment 3902 854 ≤ 6418829718882 :=
  _root_.ZPoleFast.certified_of_fast 3902 854 6418829718882 (by decide) (by decide +kernel)

theorem moment3902_882 : P1_7_1.groupedPoleMoment 3902 882 ≤ 6581809445307 :=
  _root_.ZPoleFast.certified_of_fast 3902 882 6581809445307 (by decide) (by decide +kernel)

end Research6969.PackedRanks.TerminalRanks60To63

namespace Research6969.PackedRanks.TerminalRanks60To63
open Research6969.TerminalAuxBanks
theorem rank60 (u:ℕ) : P3_7_1.BankOK (bank60 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank60 u).shape (by change 2*882≤2800;decide) (by change 2800+882≤3901+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (2800-2*882) 882=6*681932636815360:=by decide
  change 6*P1_7_1.nodeRows (bank60 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank60 u).shape=262144*P1_7_1_2.sixPerNode (2800-2*882) 882 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank60 u).shape=681932636815360; omega, moment3901_882,by change 3901<K1.p;decide⟩
theorem rank61 (u:ℕ) : P3_7_1.BankOK (bank61 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank61 u).shape (by change 2*834≤2800;decide) (by change 2800+834≤3902+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (2800-2*834) 834=6*653560508579840:=by decide
  change 6*P1_7_1.nodeRows (bank61 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank61 u).shape=262144*P1_7_1_2.sixPerNode (2800-2*834) 834 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank61 u).shape=653560508579840; omega, moment3902_834,by change 3902<K1.p;decide⟩
theorem rank62 (u:ℕ) : P3_7_1.BankOK (bank62 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank62 u).shape (by change 2*854≤2800;decide) (by change 2800+854≤3902+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (2800-2*854) 854=6*665461916958720:=by decide
  change 6*P1_7_1.nodeRows (bank62 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank62 u).shape=262144*P1_7_1_2.sixPerNode (2800-2*854) 854 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank62 u).shape=665461916958720; omega, moment3902_854,by change 3902<K1.p;decide⟩
theorem rank63 (u:ℕ) : P3_7_1.BankOK (bank63 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank63 u).shape (by change 2*882≤2800;decide) (by change 2800+882≤3902+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (2800-2*882) 882=6*681932636815360:=by decide
  change 6*P1_7_1.nodeRows (bank63 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank63 u).shape=262144*P1_7_1_2.sixPerNode (2800-2*882) 882 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank63 u).shape=681932636815360; omega, moment3902_882,by change 3902<K1.p;decide⟩
end Research6969.PackedRanks.TerminalRanks60To63

end Merged_Z6969Pack0647

-- merged module Z6969Pack0648
section Merged_Z6969Pack0648

set_option Elab.async false

-- Source: Research6969.TerminalRanks68To71
set_option autoImplicit true
namespace Research6969.PackedRanks.TerminalRanks68To71
open Research6966.HelperWindowMoments (Block packedBlock Checked grouped_from_blocks)
set_option maxRecDepth 12000
set_option maxHeartbeats 0


theorem moment3906_854 : P1_7_1.groupedPoleMoment 3906 854 ≤ 6440035562832 :=
  _root_.ZPoleFast.certified_of_fast 3906 854 6440035562832 (by decide) (by decide +kernel)

theorem moment3906_882 : P1_7_1.groupedPoleMoment 3906 882 ≤ 6603573924229 :=
  _root_.ZPoleFast.certified_of_fast 3906 882 6603573924229 (by decide) (by decide +kernel)

theorem moment3907_834 : P1_7_1.groupedPoleMoment 3907 834 ≤ 6327305614587 :=
  _root_.ZPoleFast.certified_of_fast 3907 834 6327305614587 (by decide) (by decide +kernel)

end Research6969.PackedRanks.TerminalRanks68To71

namespace Research6969.PackedRanks.TerminalRanks68To71
open Research6969.TerminalAuxBanks
theorem rank69 (u:ℕ) : P3_7_1.BankOK (bank69 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank69 u).shape (by change 2*854≤2800;decide) (by change 2800+854≤3906+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (2800-2*854) 854=6*665461916958720:=by decide
  change 6*P1_7_1.nodeRows (bank69 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank69 u).shape=262144*P1_7_1_2.sixPerNode (2800-2*854) 854 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank69 u).shape=665461916958720; omega, moment3906_854,by change 3906<K1.p;decide⟩
theorem rank70 (u:ℕ) : P3_7_1.BankOK (bank70 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank70 u).shape (by change 2*882≤2800;decide) (by change 2800+882≤3906+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (2800-2*882) 882=6*681932636815360:=by decide
  change 6*P1_7_1.nodeRows (bank70 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank70 u).shape=262144*P1_7_1_2.sixPerNode (2800-2*882) 882 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank70 u).shape=681932636815360; omega, moment3906_882,by change 3906<K1.p;decide⟩
theorem rank71 (u:ℕ) : P3_7_1.BankOK (bank71 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank71 u).shape (by change 2*834≤2800;decide) (by change 2800+834≤3907+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (2800-2*834) 834=6*653560508579840:=by decide
  change 6*P1_7_1.nodeRows (bank71 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank71 u).shape=262144*P1_7_1_2.sixPerNode (2800-2*834) 834 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank71 u).shape=653560508579840; omega, moment3907_834,by change 3907<K1.p;decide⟩
end Research6969.PackedRanks.TerminalRanks68To71

end Merged_Z6969Pack0648
