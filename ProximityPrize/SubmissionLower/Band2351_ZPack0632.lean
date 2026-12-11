import ProximityPrize.SubmissionLower.Band2351_LowWeight
import ProximityPrize.SubmissionLower.Band2351_ZCoverFast
import ProximityPrize.SubmissionLower.Band2351_ZFastHist
import ProximityPrize.SubmissionLower.Band2351_ZFastPrice
import ProximityPrize.SubmissionLower.Band2351_ZNearTerminalFacts
import ProximityPrize.SubmissionLower.Band2351_ZOdeSurfaceBridge
import ProximityPrize.SubmissionLower.Band2351_ZOpt6972FastCover
import ProximityPrize.SubmissionLower.Band2351_ZPack0534
import ProximityPrize.SubmissionLower.Band2351_ZPack0558
import ProximityPrize.SubmissionLower.Band2351_ZPack0559
import ProximityPrize.SubmissionLower.Band2351_ZPack0589
import ProximityPrize.SubmissionLower.R6966ProofHelperWeightCap
import ProximityPrize.SubmissionLower.Z6969MomFast

set_option Elab.async true
-- merged module: Band2351_ZFastCeil
section
set_option Elab.async true

namespace B2351

set_option Elab.async true

-- merged module Z6969Pack0591
section Merged_Z6969Pack0591

set_option Elab.async true








end Merged_Z6969Pack0591

-- merged module Z6969Pack0592
section Merged_Z6969Pack0592

set_option Elab.async true



end Merged_Z6969Pack0592

-- merged module Z6969Pack0593
section Merged_Z6969Pack0593

set_option Elab.async true




end Merged_Z6969Pack0593

-- merged module Z6969Pack0594
section Merged_Z6969Pack0594

set_option Elab.async true



end Merged_Z6969Pack0594

-- merged module Z6969Pack0595
section Merged_Z6969Pack0595

set_option Elab.async true



end Merged_Z6969Pack0595

-- merged module Z6969Pack0596
section Merged_Z6969Pack0596

set_option Elab.async true




end Merged_Z6969Pack0596

-- merged module Z6969Pack0597
section Merged_Z6969Pack0597

set_option Elab.async true



end Merged_Z6969Pack0597

-- merged module Z6969Pack0598
section Merged_Z6969Pack0598

set_option Elab.async true



end Merged_Z6969Pack0598

-- merged module Z6969Pack0599
section Merged_Z6969Pack0599

set_option Elab.async true




end Merged_Z6969Pack0599

-- merged module Z6969Pack0600
section Merged_Z6969Pack0600

set_option Elab.async true

-- Source: Research6969.PackedRanks306To308
set_option autoImplicit true
namespace Research6969.PackedRanks.PackedRanks306To308
open _root_.Research6969
open Research6966.HelperWindowMoments (Block packedBlock Checked grouped_from_blocks)
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem moment5507_1213 : P1_7_1.groupedPoleMoment 5507 1213 ≤ 25577387039299 :=
  _root_.B2351.ZPoleFast.certified_of_fast 5507 1213 25577387039299 (by decide) (by decide +kernel)

theorem moment5507_1244 : P1_7_1.groupedPoleMoment 5507 1244 ≤ 26084011577468 :=
  _root_.B2351.ZPoleFast.certified_of_fast 5507 1244 26084011577468 (by decide) (by decide +kernel)

theorem moment5509_1213 : P1_7_1.groupedPoleMoment 5509 1213 ≤ 25607310424524 :=
  _root_.B2351.ZPoleFast.certified_of_fast 5509 1213 25607310424524 (by decide) (by decide +kernel)

end Research6969.PackedRanks.PackedRanks306To308

namespace Research6969.PackedRanks.PackedRanks306To308
open _root_.Research6969
open Research6969.TransitionBanks
theorem rank306 (u:ℕ) : P3_7_1.BankOK (bank306 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank306 u).shape (by change 2*1213≤3950;decide) (by change 3950+1213≤5507+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (3950-2*1213) 1213=6*1877062482395136:=by decide
  change 6*P1_7_1.nodeRows (bank306 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank306 u).shape=262144*P1_7_1_2.sixPerNode (3950-2*1213) 1213 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank306 u).shape=1877062482395136; omega, moment5507_1213,by change 5507<K1.p;decide⟩
theorem rank307 (u:ℕ) : P3_7_1.BankOK (bank307 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank307 u).shape (by change 2*1244≤3950;decide) (by change 3950+1244≤5507+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (3950-2*1244) 1244=6*1913299978158080:=by decide
  change 6*P1_7_1.nodeRows (bank307 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank307 u).shape=262144*P1_7_1_2.sixPerNode (3950-2*1244) 1244 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank307 u).shape=1913299978158080; omega, moment5507_1244,by change 5507<K1.p;decide⟩
theorem rank308 (u:ℕ) : P3_7_1.BankOK (bank308 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank308 u).shape (by change 2*1213≤3950;decide) (by change 3950+1213≤5509+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (3950-2*1213) 1213=6*1877062482395136:=by decide
  change 6*P1_7_1.nodeRows (bank308 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank308 u).shape=262144*P1_7_1_2.sixPerNode (3950-2*1213) 1213 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank308 u).shape=1877062482395136; omega, moment5509_1213,by change 5509<K1.p;decide⟩
end Research6969.PackedRanks.PackedRanks306To308

end Merged_Z6969Pack0600

-- merged module Z6969Pack0601
section Merged_Z6969Pack0601

set_option Elab.async true

-- Source: Research6969.PackedRanks309To311
set_option autoImplicit true
namespace Research6969.PackedRanks.PackedRanks309To311
open _root_.Research6969
open Research6966.HelperWindowMoments (Block packedBlock Checked grouped_from_blocks)
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem moment5510_1189 : P1_7_1.groupedPoleMoment 5510 1189 ≤ 25226292539926 :=
  _root_.B2351.ZPoleFast.certified_of_fast 5510 1189 25226292539926 (by decide) (by decide +kernel)

theorem moment5510_1213 : P1_7_1.groupedPoleMoment 5510 1213 ≤ 25622281045803 :=
  _root_.B2351.ZPoleFast.certified_of_fast 5510 1213 25622281045803 (by decide) (by decide +kernel)

theorem moment5510_1244 : P1_7_1.groupedPoleMoment 5510 1244 ≤ 26129827888718 :=
  _root_.B2351.ZPoleFast.certified_of_fast 5510 1244 26129827888718 (by decide) (by decide +kernel)

end Research6969.PackedRanks.PackedRanks309To311

namespace Research6969.PackedRanks.PackedRanks309To311
open _root_.Research6969
open Research6969.TransitionBanks
theorem rank309 (u:ℕ) : P3_7_1.BankOK (bank309 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank309 u).shape (by change 2*1189≤3950;decide) (by change 3950+1189≤5510+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (3950-2*1189) 1189=6*1848744952463360:=by decide
  change 6*P1_7_1.nodeRows (bank309 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank309 u).shape=262144*P1_7_1_2.sixPerNode (3950-2*1189) 1189 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank309 u).shape=1848744952463360; omega, moment5510_1189,by change 5510<K1.p;decide⟩
theorem rank310 (u:ℕ) : P3_7_1.BankOK (bank310 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank310 u).shape (by change 2*1213≤3950;decide) (by change 3950+1213≤5510+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (3950-2*1213) 1213=6*1877062482395136:=by decide
  change 6*P1_7_1.nodeRows (bank310 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank310 u).shape=262144*P1_7_1_2.sixPerNode (3950-2*1213) 1213 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank310 u).shape=1877062482395136; omega, moment5510_1213,by change 5510<K1.p;decide⟩
theorem rank311 (u:ℕ) : P3_7_1.BankOK (bank311 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank311 u).shape (by change 2*1244≤3950;decide) (by change 3950+1244≤5510+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (3950-2*1244) 1244=6*1913299978158080:=by decide
  change 6*P1_7_1.nodeRows (bank311 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank311 u).shape=262144*P1_7_1_2.sixPerNode (3950-2*1244) 1244 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank311 u).shape=1913299978158080; omega, moment5510_1244,by change 5510<K1.p;decide⟩
end Research6969.PackedRanks.PackedRanks309To311

end Merged_Z6969Pack0601

-- merged module Z6969Pack0602
section Merged_Z6969Pack0602

set_option Elab.async true

-- Source: Research6969.PackedRanks312To314
set_option autoImplicit true
namespace Research6969.PackedRanks.PackedRanks312To314
open _root_.Research6969
open Research6966.HelperWindowMoments (Block packedBlock Checked grouped_from_blocks)
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem moment5511_1189 : P1_7_1.groupedPoleMoment 5511 1189 ≤ 25241028863276 :=
  _root_.B2351.ZPoleFast.certified_of_fast 5511 1189 25241028863276 (by decide) (by decide +kernel)

theorem moment5511_1213 : P1_7_1.groupedPoleMoment 5511 1213 ≤ 25637257621145 :=
  _root_.B2351.ZPoleFast.certified_of_fast 5511 1213 25637257621145 (by decide) (by decide +kernel)

theorem moment5512_1169 : P1_7_1.groupedPoleMoment 5512 1169 ≤ 24923274283249 :=
  _root_.B2351.ZPoleFast.certified_of_fast 5512 1169 24923274283249 (by decide) (by decide +kernel)

end Research6969.PackedRanks.PackedRanks312To314

namespace Research6969.PackedRanks.PackedRanks312To314
open _root_.Research6969
open Research6969.TransitionBanks
theorem rank312 (u:ℕ) : P3_7_1.BankOK (bank312 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank312 u).shape (by change 2*1189≤3950;decide) (by change 3950+1189≤5511+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (3950-2*1189) 1189=6*1848744952463360:=by decide
  change 6*P1_7_1.nodeRows (bank312 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank312 u).shape=262144*P1_7_1_2.sixPerNode (3950-2*1189) 1189 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank312 u).shape=1848744952463360; omega, moment5511_1189,by change 5511<K1.p;decide⟩
theorem rank313 (u:ℕ) : P3_7_1.BankOK (bank313 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank313 u).shape (by change 2*1213≤3950;decide) (by change 3950+1213≤5511+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (3950-2*1213) 1213=6*1877062482395136:=by decide
  change 6*P1_7_1.nodeRows (bank313 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank313 u).shape=262144*P1_7_1_2.sixPerNode (3950-2*1213) 1213 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank313 u).shape=1877062482395136; omega, moment5511_1213,by change 5511<K1.p;decide⟩
theorem rank314 (u:ℕ) : P3_7_1.BankOK (bank314 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank314 u).shape (by change 2*1169≤3950;decide) (by change 3950+1169≤5512+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (3950-2*1169) 1169=6*1824966114017280:=by decide
  change 6*P1_7_1.nodeRows (bank314 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank314 u).shape=262144*P1_7_1_2.sixPerNode (3950-2*1169) 1169 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank314 u).shape=1824966114017280; omega, moment5512_1169,by change 5512<K1.p;decide⟩
end Research6969.PackedRanks.PackedRanks312To314

end Merged_Z6969Pack0602

-- merged module Z6969Pack0603
section Merged_Z6969Pack0603

set_option Elab.async true

-- Source: Research6969.PackedRanks315To317
set_option autoImplicit true
namespace Research6969.PackedRanks.PackedRanks315To317
open _root_.Research6969
open Research6966.HelperWindowMoments (Block packedBlock Checked grouped_from_blocks)
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem moment5512_1189 : P1_7_1.groupedPoleMoment 5512 1189 ≤ 25255771038451 :=
  _root_.B2351.ZPoleFast.certified_of_fast 5512 1189 25255771038451 (by decide) (by decide +kernel)

theorem moment5512_1213 : P1_7_1.groupedPoleMoment 5512 1213 ≤ 25652240151764 :=
  _root_.B2351.ZPoleFast.certified_of_fast 5512 1213 25652240151764 (by decide) (by decide +kernel)

theorem moment6690_1474 : P1_7_1.groupedPoleMoment 6690 1474 ≤ 55703383755931 :=
  _root_.B2351.ZPoleFast.certified_of_fast 6690 1474 55703383755931 (by decide) (by decide +kernel)

end Research6969.PackedRanks.PackedRanks315To317

namespace Research6969.PackedRanks.PackedRanks315To317
open _root_.Research6969
open Research6969.TransitionBanks
theorem rank315 (u:ℕ) : P3_7_1.BankOK (bank315 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank315 u).shape (by change 2*1189≤3950;decide) (by change 3950+1189≤5512+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (3950-2*1189) 1189=6*1848744952463360:=by decide
  change 6*P1_7_1.nodeRows (bank315 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank315 u).shape=262144*P1_7_1_2.sixPerNode (3950-2*1189) 1189 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank315 u).shape=1848744952463360; omega, moment5512_1189,by change 5512<K1.p;decide⟩
theorem rank316 (u:ℕ) : P3_7_1.BankOK (bank316 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank316 u).shape (by change 2*1213≤3950;decide) (by change 3950+1213≤5512+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (3950-2*1213) 1213=6*1877062482395136:=by decide
  change 6*P1_7_1.nodeRows (bank316 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank316 u).shape=262144*P1_7_1_2.sixPerNode (3950-2*1213) 1213 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank316 u).shape=1877062482395136; omega, moment5512_1213,by change 5512<K1.p;decide⟩
theorem rank317 (u:ℕ) : P3_7_1.BankOK (bank317 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank317 u).shape (by change 2*1474≤4800;decide) (by change 4800+1474≤6690+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (4800-2*1474) 1474=6*3367547627110400:=by decide
  change 6*P1_7_1.nodeRows (bank317 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank317 u).shape=262144*P1_7_1_2.sixPerNode (4800-2*1474) 1474 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank317 u).shape=3367547627110400; omega, moment6690_1474,by change 6690<K1.p;decide⟩
end Research6969.PackedRanks.PackedRanks315To317

end Merged_Z6969Pack0603

-- merged module Z6969Pack0604
section Merged_Z6969Pack0604

set_option Elab.async true

-- Source: Research6969.PackedRanks318To320
set_option autoImplicit true
namespace Research6969.PackedRanks.PackedRanks318To320
open _root_.Research6969
open Research6966.HelperWindowMoments (Block packedBlock Checked grouped_from_blocks)
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem moment6690_1512 : P1_7_1.groupedPoleMoment 6690 1512 ≤ 56816483122989 :=
  _root_.B2351.ZPoleFast.certified_of_fast 6690 1512 56816483122989 (by decide) (by decide +kernel)

theorem moment6692_1474 : P1_7_1.groupedPoleMoment 6692 1474 ≤ 55757027345056 :=
  _root_.B2351.ZPoleFast.certified_of_fast 6692 1474 55757027345056 (by decide) (by decide +kernel)

theorem moment6692_1512 : P1_7_1.groupedPoleMoment 6692 1512 ≤ 56871238465897 :=
  _root_.B2351.ZPoleFast.certified_of_fast 6692 1512 56871238465897 (by decide) (by decide +kernel)

end Research6969.PackedRanks.PackedRanks318To320

namespace Research6969.PackedRanks.PackedRanks318To320
open _root_.Research6969
open Research6969.TransitionBanks
theorem rank318 (u:ℕ) : P3_7_1.BankOK (bank318 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank318 u).shape (by change 2*1512≤4800;decide) (by change 4800+1512≤6690+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (4800-2*1512) 1512=6*3433136573644800:=by decide
  change 6*P1_7_1.nodeRows (bank318 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank318 u).shape=262144*P1_7_1_2.sixPerNode (4800-2*1512) 1512 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank318 u).shape=3433136573644800; omega, moment6690_1512,by change 6690<K1.p;decide⟩
theorem rank319 (u:ℕ) : P3_7_1.BankOK (bank319 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank319 u).shape (by change 2*1474≤4800;decide) (by change 4800+1474≤6692+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (4800-2*1474) 1474=6*3367547627110400:=by decide
  change 6*P1_7_1.nodeRows (bank319 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank319 u).shape=262144*P1_7_1_2.sixPerNode (4800-2*1474) 1474 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank319 u).shape=3367547627110400; omega, moment6692_1474,by change 6692<K1.p;decide⟩
theorem rank320 (u:ℕ) : P3_7_1.BankOK (bank320 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank320 u).shape (by change 2*1512≤4800;decide) (by change 4800+1512≤6692+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (4800-2*1512) 1512=6*3433136573644800:=by decide
  change 6*P1_7_1.nodeRows (bank320 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank320 u).shape=262144*P1_7_1_2.sixPerNode (4800-2*1512) 1512 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank320 u).shape=3433136573644800; omega, moment6692_1512,by change 6692<K1.p;decide⟩
end Research6969.PackedRanks.PackedRanks318To320

end Merged_Z6969Pack0604

-- merged module Z6969Pack0605
section Merged_Z6969Pack0605

set_option Elab.async true



end Merged_Z6969Pack0605

-- merged module Z6969Pack0606
section Merged_Z6969Pack0606

set_option Elab.async true

-- Source: Research6969.PackedRanks324To326
set_option autoImplicit true
namespace Research6969.PackedRanks.PackedRanks324To326
open _root_.Research6969
open Research6966.HelperWindowMoments (Block packedBlock Checked grouped_from_blocks)
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem moment6695_1474 : P1_7_1.groupedPoleMoment 6695 1474 ≤ 55837558620681 :=
  _root_.B2351.ZPoleFast.certified_of_fast 6695 1474 55837558620681 (by decide) (by decide +kernel)

theorem moment6695_1512 : P1_7_1.groupedPoleMoment 6695 1512 ≤ 56953438854149 :=
  _root_.B2351.ZPoleFast.certified_of_fast 6695 1512 56953438854149 (by decide) (by decide +kernel)

theorem moment6696_1474 : P1_7_1.groupedPoleMoment 6696 1474 ≤ 55864419956306 :=
  _root_.B2351.ZPoleFast.certified_of_fast 6696 1474 55864419956306 (by decide) (by decide +kernel)

end Research6969.PackedRanks.PackedRanks324To326

namespace Research6969.PackedRanks.PackedRanks324To326
open _root_.Research6969
open Research6969.TransitionBanks
theorem rank324 (u:ℕ) : P3_7_1.BankOK (bank324 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank324 u).shape (by change 2*1474≤4800;decide) (by change 4800+1474≤6695+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (4800-2*1474) 1474=6*3367547627110400:=by decide
  change 6*P1_7_1.nodeRows (bank324 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank324 u).shape=262144*P1_7_1_2.sixPerNode (4800-2*1474) 1474 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank324 u).shape=3367547627110400; omega, moment6695_1474,by change 6695<K1.p;decide⟩
theorem rank325 (u:ℕ) : P3_7_1.BankOK (bank325 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank325 u).shape (by change 2*1512≤4800;decide) (by change 4800+1512≤6695+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (4800-2*1512) 1512=6*3433136573644800:=by decide
  change 6*P1_7_1.nodeRows (bank325 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank325 u).shape=262144*P1_7_1_2.sixPerNode (4800-2*1512) 1512 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank325 u).shape=3433136573644800; omega, moment6695_1512,by change 6695<K1.p;decide⟩
theorem rank326 (u:ℕ) : P3_7_1.BankOK (bank326 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank326 u).shape (by change 2*1474≤4800;decide) (by change 4800+1474≤6696+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (4800-2*1474) 1474=6*3367547627110400:=by decide
  change 6*P1_7_1.nodeRows (bank326 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank326 u).shape=262144*P1_7_1_2.sixPerNode (4800-2*1474) 1474 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank326 u).shape=3367547627110400; omega, moment6696_1474,by change 6696<K1.p;decide⟩
end Research6969.PackedRanks.PackedRanks324To326

end Merged_Z6969Pack0606

-- merged module Z6969Pack0607
section Merged_Z6969Pack0607

set_option Elab.async true

-- Source: Research6969.PackedRanks327To329
set_option autoImplicit true
namespace Research6969.PackedRanks.PackedRanks327To329
open _root_.Research6969
open Research6966.HelperWindowMoments (Block packedBlock Checked grouped_from_blocks)
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem moment6696_1512 : P1_7_1.groupedPoleMoment 6696 1512 ≤ 56980856955989 :=
  _root_.B2351.ZPoleFast.certified_of_fast 6696 1512 56980856955989 (by decide) (by decide +kernel)

theorem moment6697_1445 : P1_7_1.groupedPoleMoment 6697 1445 ≤ 55032215749682 :=
  _root_.B2351.ZPoleFast.certified_of_fast 6697 1445 55032215749682 (by decide) (by decide +kernel)

theorem moment6697_1474 : P1_7_1.groupedPoleMoment 6697 1474 ≤ 55891290082931 :=
  _root_.B2351.ZPoleFast.certified_of_fast 6697 1474 55891290082931 (by decide) (by decide +kernel)

end Research6969.PackedRanks.PackedRanks327To329

namespace Research6969.PackedRanks.PackedRanks327To329
open _root_.Research6969
open Research6969.TransitionBanks
theorem rank327 (u:ℕ) : P3_7_1.BankOK (bank327 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank327 u).shape (by change 2*1512≤4800;decide) (by change 4800+1512≤6696+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (4800-2*1512) 1512=6*3433136573644800:=by decide
  change 6*P1_7_1.nodeRows (bank327 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank327 u).shape=262144*P1_7_1_2.sixPerNode (4800-2*1512) 1512 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank327 u).shape=3433136573644800; omega, moment6696_1512,by change 6696<K1.p;decide⟩
theorem rank328 (u:ℕ) : P3_7_1.BankOK (bank328 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank328 u).shape (by change 2*1445≤4800;decide) (by change 4800+1445≤6697+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (4800-2*1445) 1445=6*3317023033262080:=by decide
  change 6*P1_7_1.nodeRows (bank328 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank328 u).shape=262144*P1_7_1_2.sixPerNode (4800-2*1445) 1445 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank328 u).shape=3317023033262080; omega, moment6697_1445,by change 6697<K1.p;decide⟩
theorem rank329 (u:ℕ) : P3_7_1.BankOK (bank329 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank329 u).shape (by change 2*1474≤4800;decide) (by change 4800+1474≤6697+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (4800-2*1474) 1474=6*3367547627110400:=by decide
  change 6*P1_7_1.nodeRows (bank329 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank329 u).shape=262144*P1_7_1_2.sixPerNode (4800-2*1474) 1474 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank329 u).shape=3367547627110400; omega, moment6697_1474,by change 6697<K1.p;decide⟩
end Research6969.PackedRanks.PackedRanks327To329

end Merged_Z6969Pack0607

-- merged module Z6969Pack0608
section Merged_Z6969Pack0608

set_option Elab.async true

-- Source: Research6969.PackedRanks330To332
set_option autoImplicit true
namespace Research6969.PackedRanks.PackedRanks330To332
open _root_.Research6969
open Research6966.HelperWindowMoments (Block packedBlock Checked grouped_from_blocks)
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem moment6697_1512 : P1_7_1.groupedPoleMoment 6697 1512 ≤ 57008284046562 :=
  _root_.B2351.ZPoleFast.certified_of_fast 6697 1512 57008284046562 (by decide) (by decide +kernel)

theorem moment6698_1421 : P1_7_1.groupedPoleMoment 6698 1421 ≤ 54342858960622 :=
  _root_.B2351.ZPoleFast.certified_of_fast 6698 1421 54342858960622 (by decide) (by decide +kernel)

theorem moment6698_1445 : P1_7_1.groupedPoleMoment 6698 1445 ≤ 55058665830093 :=
  _root_.B2351.ZPoleFast.certified_of_fast 6698 1445 55058665830093 (by decide) (by decide +kernel)

end Research6969.PackedRanks.PackedRanks330To332

namespace Research6969.PackedRanks.PackedRanks330To332
open _root_.Research6969
open Research6969.TransitionBanks
theorem rank330 (u:ℕ) : P3_7_1.BankOK (bank330 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank330 u).shape (by change 2*1512≤4800;decide) (by change 4800+1512≤6697+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (4800-2*1512) 1512=6*3433136573644800:=by decide
  change 6*P1_7_1.nodeRows (bank330 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank330 u).shape=262144*P1_7_1_2.sixPerNode (4800-2*1512) 1512 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank330 u).shape=3433136573644800; omega, moment6697_1512,by change 6697<K1.p;decide⟩
theorem rank331 (u:ℕ) : P3_7_1.BankOK (bank331 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank331 u).shape (by change 2*1421≤4800;decide) (by change 4800+1421≤6698+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (4800-2*1421) 1421=6*3274891856707584:=by decide
  change 6*P1_7_1.nodeRows (bank331 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank331 u).shape=262144*P1_7_1_2.sixPerNode (4800-2*1421) 1421 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank331 u).shape=3274891856707584; omega, moment6698_1421,by change 6698<K1.p;decide⟩
theorem rank332 (u:ℕ) : P3_7_1.BankOK (bank332 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank332 u).shape (by change 2*1445≤4800;decide) (by change 4800+1445≤6698+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (4800-2*1445) 1445=6*3317023033262080:=by decide
  change 6*P1_7_1.nodeRows (bank332 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank332 u).shape=262144*P1_7_1_2.sixPerNode (4800-2*1445) 1445 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank332 u).shape=3317023033262080; omega, moment6698_1445,by change 6698<K1.p;decide⟩
end Research6969.PackedRanks.PackedRanks330To332

end Merged_Z6969Pack0608

-- merged module Z6969Pack0609
section Merged_Z6969Pack0609

set_option Elab.async true

-- Source: Research6969.PackedRanks333To335
set_option autoImplicit true
namespace Research6969.PackedRanks.PackedRanks333To335
open _root_.Research6969
open Research6966.HelperWindowMoments (Block packedBlock Checked grouped_from_blocks)
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem moment6698_1474 : P1_7_1.groupedPoleMoment 6698 1474 ≤ 55918169002031 :=
  _root_.B2351.ZPoleFast.certified_of_fast 6698 1474 55918169002031 (by decide) (by decide +kernel)

theorem moment7835_1720 : P1_7_1.groupedPoleMoment 7835 1720 ≤ 104477286568219 :=
  _root_.B2351.ZPoleFast.certified_of_fast 7835 1720 104477286568219 (by decide) (by decide +kernel)

theorem moment7946_1796 : P1_7_1.groupedPoleMoment 7946 1796 ≤ 113058766636997 :=
  _root_.B2351.ZPoleFast.certified_of_fast 7946 1796 113058766636997 (by decide) (by decide +kernel)

end Research6969.PackedRanks.PackedRanks333To335

namespace Research6969.PackedRanks.PackedRanks333To335
open _root_.Research6969
open Research6969.TransitionBanks
theorem rank333 (u:ℕ) : P3_7_1.BankOK (bank333 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank333 u).shape (by change 2*1474≤4800;decide) (by change 4800+1474≤6698+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (4800-2*1474) 1474=6*3367547627110400:=by decide
  change 6*P1_7_1.nodeRows (bank333 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank333 u).shape=262144*P1_7_1_2.sixPerNode (4800-2*1474) 1474 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank333 u).shape=3367547627110400; omega, moment6698_1474,by change 6698<K1.p;decide⟩
theorem rank334 (u:ℕ) : P3_7_1.BankOK (bank334 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank334 u).shape (by change 2*1720≤5620;decide) (by change 5620+1720≤7835+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (5620-2*1720) 1720=6*5390441861611520:=by decide
  change 6*P1_7_1.nodeRows (bank334 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank334 u).shape=262144*P1_7_1_2.sixPerNode (5620-2*1720) 1720 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank334 u).shape=5390441861611520; omega, moment7835_1720,by change 7835<K1.p;decide⟩
theorem rank335 (u:ℕ) : P3_7_1.BankOK (bank335 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank335 u).shape (by change 2*1796≤5700;decide) (by change 5700+1796≤7946+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (5700-2*1796) 1796=6*5749327563587584:=by decide
  change 6*P1_7_1.nodeRows (bank335 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank335 u).shape=262144*P1_7_1_2.sixPerNode (5700-2*1796) 1796 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank335 u).shape=5749327563587584; omega, moment7946_1796,by change 7946<K1.p;decide⟩
end Research6969.PackedRanks.PackedRanks333To335

end Merged_Z6969Pack0609

-- merged module Z6969Pack0610
section Merged_Z6969Pack0610

set_option Elab.async true

-- Source: Research6969.PackedRanks336To338
set_option autoImplicit true
namespace Research6969.PackedRanks.PackedRanks336To338
open _root_.Research6969
open Research6966.HelperWindowMoments (Block packedBlock Checked grouped_from_blocks)
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem moment7948_1750 : P1_7_1.groupedPoleMoment 7948 1750 ≤ 110890906752819 :=
  _root_.B2351.ZPoleFast.certified_of_fast 7948 1750 110890906752819 (by decide) (by decide +kernel)

theorem moment7948_1796 : P1_7_1.groupedPoleMoment 7948 1796 ≤ 113150499898987 :=
  _root_.B2351.ZPoleFast.certified_of_fast 7948 1796 113150499898987 (by decide) (by decide +kernel)

theorem moment7950_1750 : P1_7_1.groupedPoleMoment 7950 1750 ≤ 110980791054694 :=
  _root_.B2351.ZPoleFast.certified_of_fast 7950 1750 110980791054694 (by decide) (by decide +kernel)

end Research6969.PackedRanks.PackedRanks336To338

namespace Research6969.PackedRanks.PackedRanks336To338
open _root_.Research6969
open Research6969.TransitionBanks
theorem rank336 (u:ℕ) : P3_7_1.BankOK (bank336 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank336 u).shape (by change 2*1750≤5700;decide) (by change 5700+1750≤7948+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (5700-2*1750) 1750=6*5637370734182400:=by decide
  change 6*P1_7_1.nodeRows (bank336 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank336 u).shape=262144*P1_7_1_2.sixPerNode (5700-2*1750) 1750 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank336 u).shape=5637370734182400; omega, moment7948_1750,by change 7948<K1.p;decide⟩
theorem rank337 (u:ℕ) : P3_7_1.BankOK (bank337 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank337 u).shape (by change 2*1796≤5700;decide) (by change 5700+1796≤7948+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (5700-2*1796) 1796=6*5749327563587584:=by decide
  change 6*P1_7_1.nodeRows (bank337 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank337 u).shape=262144*P1_7_1_2.sixPerNode (5700-2*1796) 1796 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank337 u).shape=5749327563587584; omega, moment7948_1796,by change 7948<K1.p;decide⟩
theorem rank338 (u:ℕ) : P3_7_1.BankOK (bank338 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank338 u).shape (by change 2*1750≤5700;decide) (by change 5700+1750≤7950+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (5700-2*1750) 1750=6*5637370734182400:=by decide
  change 6*P1_7_1.nodeRows (bank338 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank338 u).shape=262144*P1_7_1_2.sixPerNode (5700-2*1750) 1750 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank338 u).shape=5637370734182400; omega, moment7950_1750,by change 7950<K1.p;decide⟩
end Research6969.PackedRanks.PackedRanks336To338

end Merged_Z6969Pack0610

-- merged module Z6969Pack0611
section Merged_Z6969Pack0611

set_option Elab.async true



end Merged_Z6969Pack0611

-- merged module Z6969Pack0612
section Merged_Z6969Pack0612

set_option Elab.async true

-- Source: Research6969.PackedRanks342To344
set_option autoImplicit true
namespace Research6969.PackedRanks.PackedRanks342To344
open _root_.Research6969
open Research6966.HelperWindowMoments (Block packedBlock Checked grouped_from_blocks)
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem moment7952_1716 : P1_7_1.groupedPoleMoment 7952 1716 ≤ 109384694947514 :=
  _root_.B2351.ZPoleFast.certified_of_fast 7952 1716 109384694947514 (by decide) (by decide +kernel)

theorem moment7952_1750 : P1_7_1.groupedPoleMoment 7952 1750 ≤ 111070724916873 :=
  _root_.B2351.ZPoleFast.certified_of_fast 7952 1750 111070724916873 (by decide) (by decide +kernel)

theorem moment7952_1796 : P1_7_1.groupedPoleMoment 7952 1796 ≤ 113334118485107 :=
  _root_.B2351.ZPoleFast.certified_of_fast 7952 1796 113334118485107 (by decide) (by decide +kernel)

end Research6969.PackedRanks.PackedRanks342To344

namespace Research6969.PackedRanks.PackedRanks342To344
open _root_.Research6969
open Research6969.TransitionBanks
theorem rank342 (u:ℕ) : P3_7_1.BankOK (bank342 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank342 u).shape (by change 2*1716≤5700;decide) (by change 5700+1716≤7952+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (5700-2*1716) 1716=6*5553838907981824:=by decide
  change 6*P1_7_1.nodeRows (bank342 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank342 u).shape=262144*P1_7_1_2.sixPerNode (5700-2*1716) 1716 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank342 u).shape=5553838907981824; omega, moment7952_1716,by change 7952<K1.p;decide⟩
theorem rank343 (u:ℕ) : P3_7_1.BankOK (bank343 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank343 u).shape (by change 2*1750≤5700;decide) (by change 5700+1750≤7952+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (5700-2*1750) 1750=6*5637370734182400:=by decide
  change 6*P1_7_1.nodeRows (bank343 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank343 u).shape=262144*P1_7_1_2.sixPerNode (5700-2*1750) 1750 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank343 u).shape=5637370734182400; omega, moment7952_1750,by change 7952<K1.p;decide⟩
theorem rank344 (u:ℕ) : P3_7_1.BankOK (bank344 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank344 u).shape (by change 2*1796≤5700;decide) (by change 5700+1796≤7952+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (5700-2*1796) 1796=6*5749327563587584:=by decide
  change 6*P1_7_1.nodeRows (bank344 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank344 u).shape=262144*P1_7_1_2.sixPerNode (5700-2*1796) 1796 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank344 u).shape=5749327563587584; omega, moment7952_1796,by change 7952<K1.p;decide⟩
end Research6969.PackedRanks.PackedRanks342To344

end Merged_Z6969Pack0612

-- merged module Z6969Pack0613
section Merged_Z6969Pack0613

set_option Elab.async true

-- Source: Research6969.PackedRanks345To347
set_option autoImplicit true
namespace Research6969.PackedRanks.PackedRanks345To347
open _root_.Research6969
open Research6966.HelperWindowMoments (Block packedBlock Checked grouped_from_blocks)
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem moment7953_1716 : P1_7_1.groupedPoleMoment 7953 1716 ≤ 109428971647179 :=
  _root_.B2351.ZPoleFast.certified_of_fast 7953 1716 109428971647179 (by decide) (by decide +kernel)

theorem moment7953_1750 : P1_7_1.groupedPoleMoment 7953 1750 ≤ 111115710437454 :=
  _root_.B2351.ZPoleFast.certified_of_fast 7953 1750 111115710437454 (by decide) (by decide +kernel)

theorem moment7954_1716 : P1_7_1.groupedPoleMoment 7954 1716 ≤ 109473260530676 :=
  _root_.B2351.ZPoleFast.certified_of_fast 7954 1716 109473260530676 (by decide) (by decide +kernel)

end Research6969.PackedRanks.PackedRanks345To347

namespace Research6969.PackedRanks.PackedRanks345To347
open _root_.Research6969
open Research6969.TransitionBanks
theorem rank345 (u:ℕ) : P3_7_1.BankOK (bank345 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank345 u).shape (by change 2*1716≤5700;decide) (by change 5700+1716≤7953+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (5700-2*1716) 1716=6*5553838907981824:=by decide
  change 6*P1_7_1.nodeRows (bank345 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank345 u).shape=262144*P1_7_1_2.sixPerNode (5700-2*1716) 1716 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank345 u).shape=5553838907981824; omega, moment7953_1716,by change 7953<K1.p;decide⟩
theorem rank346 (u:ℕ) : P3_7_1.BankOK (bank346 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank346 u).shape (by change 2*1750≤5700;decide) (by change 5700+1750≤7953+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (5700-2*1750) 1750=6*5637370734182400:=by decide
  change 6*P1_7_1.nodeRows (bank346 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank346 u).shape=262144*P1_7_1_2.sixPerNode (5700-2*1750) 1750 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank346 u).shape=5637370734182400; omega, moment7953_1750,by change 7953<K1.p;decide⟩
theorem rank347 (u:ℕ) : P3_7_1.BankOK (bank347 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank347 u).shape (by change 2*1716≤5700;decide) (by change 5700+1716≤7954+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (5700-2*1716) 1716=6*5553838907981824:=by decide
  change 6*P1_7_1.nodeRows (bank347 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank347 u).shape=262144*P1_7_1_2.sixPerNode (5700-2*1716) 1716 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank347 u).shape=5553838907981824; omega, moment7954_1716,by change 7954<K1.p;decide⟩
end Research6969.PackedRanks.PackedRanks345To347

end Merged_Z6969Pack0613

-- merged module Z6969Pack0614
section Merged_Z6969Pack0614

set_option Elab.async true

-- Source: Research6969.PackedRanks348To350
set_option autoImplicit true
namespace Research6969.PackedRanks.PackedRanks348To350
open _root_.Research6969
open Research6966.HelperWindowMoments (Block packedBlock Checked grouped_from_blocks)
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem moment7954_1750 : P1_7_1.groupedPoleMoment 7954 1750 ≤ 111160708353364 :=
  _root_.B2351.ZPoleFast.certified_of_fast 7954 1750 111160708353364 (by decide) (by decide +kernel)

theorem moment9621_2118 : P1_7_1.groupedPoleMoment 9621 2118 ≤ 238016971510476 :=
  _root_.B2351.ZPoleFast.certified_of_fast 9621 2118 238016971510476 (by decide) (by decide +kernel)

theorem moment9621_2174 : P1_7_1.groupedPoleMoment 9621 2174 ≤ 242895948111878 :=
  _root_.B2351.ZPoleFast.certified_of_fast 9621 2174 242895948111878 (by decide) (by decide +kernel)

end Research6969.PackedRanks.PackedRanks348To350

namespace Research6969.PackedRanks.PackedRanks348To350
open _root_.Research6969
open Research6969.TransitionBanks
theorem rank348 (u:ℕ) : P3_7_1.BankOK (bank348 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank348 u).shape (by change 2*1750≤5700;decide) (by change 5700+1750≤7954+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (5700-2*1750) 1750=6*5637370734182400:=by decide
  change 6*P1_7_1.nodeRows (bank348 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank348 u).shape=262144*P1_7_1_2.sixPerNode (5700-2*1750) 1750 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank348 u).shape=5637370734182400; omega, moment7954_1750,by change 7954<K1.p;decide⟩
theorem rank349 (u:ℕ) : P3_7_1.BankOK (bank349 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank349 u).shape (by change 2*2118≤6900;decide) (by change 6900+2118≤9621+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (6900-2*2118) 2118=6*9997036108906496:=by decide
  change 6*P1_7_1.nodeRows (bank349 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank349 u).shape=262144*P1_7_1_2.sixPerNode (6900-2*2118) 2118 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank349 u).shape=9997036108906496; omega, moment9621_2118,by change 9621<K1.p;decide⟩
theorem rank350 (u:ℕ) : P3_7_1.BankOK (bank350 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank350 u).shape (by change 2*2174≤6900;decide) (by change 6900+2174≤9621+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (6900-2*2174) 2174=6*10196763128627200:=by decide
  change 6*P1_7_1.nodeRows (bank350 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank350 u).shape=262144*P1_7_1_2.sixPerNode (6900-2*2174) 2174 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank350 u).shape=10196763128627200; omega, moment9621_2174,by change 9621<K1.p;decide⟩
end Research6969.PackedRanks.PackedRanks348To350

end Merged_Z6969Pack0614

-- merged module Z6969Pack0615
section Merged_Z6969Pack0615

set_option Elab.async true

-- Source: Research6969.PackedRanks351To353
set_option autoImplicit true
namespace Research6969.PackedRanks.PackedRanks351To353
open _root_.Research6969
open Research6966.HelperWindowMoments (Block packedBlock Checked grouped_from_blocks)
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem moment9623_2118 : P1_7_1.groupedPoleMoment 9623 2118 ≤ 238176347849000 :=
  _root_.B2351.ZPoleFast.certified_of_fast 9623 2118 238176347849000 (by decide) (by decide +kernel)

theorem moment9623_2174 : P1_7_1.groupedPoleMoment 9623 2174 ≤ 243058712908678 :=
  _root_.B2351.ZPoleFast.certified_of_fast 9623 2174 243058712908678 (by decide) (by decide +kernel)

theorem moment9625_2118 : P1_7_1.groupedPoleMoment 9625 2118 ≤ 238335796784464 :=
  _root_.B2351.ZPoleFast.certified_of_fast 9625 2118 238335796784464 (by decide) (by decide +kernel)

end Research6969.PackedRanks.PackedRanks351To353

namespace Research6969.PackedRanks.PackedRanks351To353
open _root_.Research6969
open Research6969.TransitionBanks
theorem rank351 (u:ℕ) : P3_7_1.BankOK (bank351 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank351 u).shape (by change 2*2118≤6900;decide) (by change 6900+2118≤9623+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (6900-2*2118) 2118=6*9997036108906496:=by decide
  change 6*P1_7_1.nodeRows (bank351 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank351 u).shape=262144*P1_7_1_2.sixPerNode (6900-2*2118) 2118 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank351 u).shape=9997036108906496; omega, moment9623_2118,by change 9623<K1.p;decide⟩
theorem rank352 (u:ℕ) : P3_7_1.BankOK (bank352 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank352 u).shape (by change 2*2174≤6900;decide) (by change 6900+2174≤9623+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (6900-2*2174) 2174=6*10196763128627200:=by decide
  change 6*P1_7_1.nodeRows (bank352 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank352 u).shape=262144*P1_7_1_2.sixPerNode (6900-2*2174) 2174 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank352 u).shape=10196763128627200; omega, moment9623_2174,by change 9623<K1.p;decide⟩
theorem rank353 (u:ℕ) : P3_7_1.BankOK (bank353 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank353 u).shape (by change 2*2118≤6900;decide) (by change 6900+2118≤9625+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (6900-2*2118) 2118=6*9997036108906496:=by decide
  change 6*P1_7_1.nodeRows (bank353 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank353 u).shape=262144*P1_7_1_2.sixPerNode (6900-2*2118) 2118 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank353 u).shape=9997036108906496; omega, moment9625_2118,by change 9625<K1.p;decide⟩
end Research6969.PackedRanks.PackedRanks351To353

end Merged_Z6969Pack0615

-- merged module Z6969Pack0616
section Merged_Z6969Pack0616

set_option Elab.async true

-- Source: Research6969.PackedRanks354To356
set_option autoImplicit true
namespace Research6969.PackedRanks.PackedRanks354To356
open _root_.Research6969
open Research6966.HelperWindowMoments (Block packedBlock Checked grouped_from_blocks)
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem moment9625_2174 : P1_7_1.groupedPoleMoment 9625 2174 ≤ 243221551977378 :=
  _root_.B2351.ZPoleFast.certified_of_fast 9625 2174 243221551977378 (by decide) (by decide +kernel)

theorem moment9626_2077 : P1_7_1.groupedPoleMoment 9626 2077 ≤ 234809190715807 :=
  _root_.B2351.ZPoleFast.certified_of_fast 9626 2077 234809190715807 (by decide) (by decide +kernel)

theorem moment9626_2118 : P1_7_1.groupedPoleMoment 9626 2118 ≤ 238415548481346 :=
  _root_.B2351.ZPoleFast.certified_of_fast 9626 2118 238415548481346 (by decide) (by decide +kernel)

end Research6969.PackedRanks.PackedRanks354To356

namespace Research6969.PackedRanks.PackedRanks354To356
open _root_.Research6969
open Research6969.TransitionBanks
theorem rank354 (u:ℕ) : P3_7_1.BankOK (bank354 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank354 u).shape (by change 2*2174≤6900;decide) (by change 6900+2174≤9625+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (6900-2*2174) 2174=6*10196763128627200:=by decide
  change 6*P1_7_1.nodeRows (bank354 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank354 u).shape=262144*P1_7_1_2.sixPerNode (6900-2*2174) 2174 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank354 u).shape=10196763128627200; omega, moment9625_2174,by change 9625<K1.p;decide⟩
theorem rank355 (u:ℕ) : P3_7_1.BankOK (bank355 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank355 u).shape (by change 2*2077≤6900;decide) (by change 6900+2077≤9626+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (6900-2*2077) 2077=6*9849424459857920:=by decide
  change 6*P1_7_1.nodeRows (bank355 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank355 u).shape=262144*P1_7_1_2.sixPerNode (6900-2*2077) 2077 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank355 u).shape=9849424459857920; omega, moment9626_2077,by change 9626<K1.p;decide⟩
theorem rank356 (u:ℕ) : P3_7_1.BankOK (bank356 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank356 u).shape (by change 2*2118≤6900;decide) (by change 6900+2118≤9626+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (6900-2*2118) 2118=6*9997036108906496:=by decide
  change 6*P1_7_1.nodeRows (bank356 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank356 u).shape=262144*P1_7_1_2.sixPerNode (6900-2*2118) 2118 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank356 u).shape=9997036108906496; omega, moment9626_2118,by change 9626<K1.p;decide⟩
end Research6969.PackedRanks.PackedRanks354To356

end Merged_Z6969Pack0616

-- merged module Z6969FastCeil
section Merged_Z6969FastCeil
set_option Elab.async true
set_option autoImplicit false

namespace Research6969.JointRouted
open _root_.Research6969

theorem ordWeight_eq (d r : ℕ) (hd : d < 179672) :
    ordWeight d r =
      (((2 * 262144 * d * r * (179672 - d) + (262144 - d) * 179672 : ℕ)) + 179672 * (179672 - d) - 1) /
        (179672 * (179672 - d)) + 4 := by
  unfold ordWeight
  rw [show Fintype.card K1.I = 262144 from Fintype.card_fin (2^18)]
  unfold Research6969.MarkedAdaptive.price
  have hy : ((179672 - d : ℕ) : ℚ) ≠ 0 := by
    have : 0 < 179672 - d := by omega
    exact_mod_cast this.ne'
  have : (2 * ((262144 : ℕ) : ℚ) * d / (179672 : ℕ) * r + ((262144 - d : ℕ) : ℚ) / ((179672 - d : ℕ) : ℚ)) =
      ((2 * 262144 * d * r * (179672 - d) + (262144 - d) * 179672 : ℕ) : ℚ) / ((179672 * (179672 - d) : ℕ) : ℚ) := by
    push_cast
    field_simp
    ring
  have hpos : 0 < 179672 * (179672 - d) := Nat.mul_pos (by norm_num) (by omega)
  rw [this, natCeil_div _ _ hpos]

end Research6969.JointRouted

namespace Lower6960.Prefix6969Early
open _root_.Lower6960
open _root_.Research6969 B2351.Research6969

/-- `Exit.extra` with the two ceiling weights in closed Nat form.  Rewriting by this
lemma (instead of unfolding `Exit.extra` and letting the kernel evaluate `Nat.ceil` over
`Fintype.card K1.I`) avoids a 14 s kernel evaluation per use. -/
theorem extra_eq (x : Exit) (band : Prefix6969Main.Band) (rp : Prefix6969Rescue.EarlyPrice)
    (hd : 131071 + band.last < 179672) :
    x.extra band rp =
      if x.marked then
        (JointLedger.coefficient x.rDegree - rp.credit 1) * x.rWidth + 2 * x.rDegree ^ 2
      else
        (((2 * 262144 * (131071 + band.last) * rp.seed + 179672 - 1) / 179672 + 4) ^ 2 - rp.credit 0) * x.rDegree +
          (2 * ((2 * 262144 * (131071 + band.last) * rp.seed + 179672 - 1) / 179672 + 4) *
              ((((2 * 262144 * (131071 + band.last) * (rp.degree - 1) * (179672 - (131071 + band.last)) +
                  (262144 - (131071 + band.last)) * 179672 : ℕ)) + 179672 * (179672 - (131071 + band.last)) - 1) /
                (179672 * (179672 - (131071 + band.last))) + 4) - rp.credit 1) * x.rWidth := by
  unfold Exit.extra
  dsimp only
  rw [JointRouted.seedWeight_eq, JointRouted.ordWeight_eq _ _ hd]

end Lower6960.Prefix6969Early

end Merged_Z6969FastCeil

end B2351

end

-- merged module: Band2351_ZPack0632
section
set_option Elab.async true

namespace B2351

set_option Elab.async true

-- merged module Z6969Pack0617
section Merged_Z6969Pack0617



end Merged_Z6969Pack0617

-- merged module Z6969Pack0629
section Merged_Z6969Pack0629









-- Source: Research6969.TransitionClassification
section Z6969Source0632TC
namespace Research6969.TransitionClassification
open _root_.Research6969
abbrev agreement : ℕ := 179672
end Research6969.TransitionClassification
end Z6969Source0632TC





end Merged_Z6969Pack0629

-- merged module Z6969Pack0630
section Merged_Z6969Pack0630













end Merged_Z6969Pack0630

-- merged module Z6969Pack0631
section Merged_Z6969Pack0631













end Merged_Z6969Pack0631

-- merged module Z6969Pack0632
section Merged_Z6969Pack0632













end Merged_Z6969Pack0632

end B2351

end
