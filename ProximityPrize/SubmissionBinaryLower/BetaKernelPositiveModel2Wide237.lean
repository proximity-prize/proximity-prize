import ProximityPrize.SubmissionBinaryLower.BetaKernelPositiveModel2Wide122
set_option Elab.async false

-- merged module BetaKernelPositiveModel2Wide124
section Merged_BetaKernelPositiveModel2Wide124
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint2
open BetaKernelPositiveModel2Rows
open scoped Classical BigOperators
set_option maxHeartbeats 8500000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

private theorem semanticWide124 (x : ℕ→ℚ) (one : x 0=1) (h : (((x 111) + (x 113) + (x 114) + (x 117) + (x 119) + (x 122) + (x 124) + (x 126) + (x 127) + (x 129) + (x 131) + (x 132) + (x 135) + (x 137) + (x 140) + (x 145) + (x 146) + (x 147) + (x 148) + (x 149) + (x 150) + (x 151) + (x 152) + (x 153) + (x 154) + (x 155) + (x 156) + (x 157) + (x 158) + (x 159) + (x 160) + (x 161) + (x 162) + (x 163) + (x 164) + (x 165) + (x 166) + (x 167) + (x 168) + (x 169) + (x 170) + (x 171) + (x 172) + (x 173) + (x 174) + (x 175) + (x 176) + (x 177) + (x 178) + (x 179) + (x 180) + (x 181) + (x 187) + (x 193) + (x 199) + (x 205) + (x 211) + (x 217) + (x 223) + (x 229) + (x 235) + (x 241) + (x 247) + (x 253) + (x 259) + (x 265) + (x 271) + (x 277) + (x 283) + (x 289) + (x 295) + (x 301) + (x 333) + (x 334) + (x 335) + (x 336) + (x 337) + (x 338) + (x 339) + (x 340) + (x 341) + (x 342) + (x 343) + (x 344) + (x 345) + (x 346) + (x 347) + (x 348) + (x 349) + (x 350) + (x 351) + (x 352) + (x 353) + (x 354) + (x 355) + (x 356) + (x 357) + (x 358) + (x 359) + (x 360) + (x 361) + (x 362) + (x 363) + (x 364) + (x 365) + (x 366) + (x 367) + (x 368) + (x 369) + (x 370) + (x 371) + (x 372) + (x 378) + (x 384) + (x 390) + (x 396) + (x 402) + (x 408) + (x 414) + (x 420) + (x 426) + (x 432) + (x 438) + (x 444) + (x 450) + (x 456) + (x 462) + (x 468) + (x 474) + (x 480) + (x 486) + (x 492) + (x 526) + (x 527) + (x 528) + (x 529) + (x 530) + (x 531) + (x 532) + (x 533) + (x 534) + (x 535) + (x 536) + (x 537) + (x 538) + (x 539) + (x 540) + (x 541) + (x 542) + (x 543) + (x 544) + (x 545) + (x 546) + (x 547) + (x 548) + (x 549) + (x 550) + (x 551) + (x 552) + (x 553) + (x 554) + (x 555) + (x 556) + (x 557) + (x 558) + (x 559) + (x 560) + (x 561) + (x 562) + (x 563) + (x 564) + (x 570) + (x 576) + (x 582) + (x 588) + (x 594) + (x 600) + (x 606) + (x 612) + (x 618) + (x 624) + (x 630) + (x 636) + (x 642) + (x 648) + (x 654) + (x 660) + (x 666) + (x 672) + (x 678) + (x 684)) ≤ (((8 : ℚ) * (x 4)) + (x 5)))) :
    positiveBeta2.Holds x 124 := by
  change r124.Holds x
  norm_num [r124,Row.Holds,Form.eval,one]
  linarith only [h]

theorem packedWide124 {v : Fin 4} (P : PackedInput v) (hm : v=2) (table : Fin 49→ℚ)
    (budget : ((∑ i,(exteriorPalette i).sourceOrder*P.extPole i : ℤ):ℚ)+((∑ k,packedOriginalCount P k:ℤ):ℚ)≤8*P.scalar 4+P.scalar 5) : positiveBeta2.Holds (packedPoint P hm table) 124 := by
  subst v
  apply semanticWide124 (packedPoint P rfl table) (Table.overlay_zero Table.positiveBeta2.tableSlot table (packedBase P rfl))
  change (((packedPoint P rfl table 111) + (packedPoint P rfl table 113) + (packedPoint P rfl table 114) + (packedPoint P rfl table 117) + (packedPoint P rfl table 119) + (packedPoint P rfl table 122) + (packedPoint P rfl table 124) + (packedPoint P rfl table 126) + (packedPoint P rfl table 127) + (packedPoint P rfl table 129) + (packedPoint P rfl table 131) + (packedPoint P rfl table 132) + (packedPoint P rfl table 135) + (packedPoint P rfl table 137) + (packedPoint P rfl table 140) + (packedPoint P rfl table 145) + (packedPoint P rfl table 146) + (packedPoint P rfl table 147) + (packedPoint P rfl table 148) + (packedPoint P rfl table 149) + (packedPoint P rfl table 150) + (packedPoint P rfl table 151) + (packedPoint P rfl table 152) + (packedPoint P rfl table 153) + (packedPoint P rfl table 154) + (packedPoint P rfl table 155) + (packedPoint P rfl table 156) + (packedPoint P rfl table 157) + (packedPoint P rfl table 158) + (packedPoint P rfl table 159) + (packedPoint P rfl table 160) + (packedPoint P rfl table 161) + (packedPoint P rfl table 162) + (packedPoint P rfl table 163) + (packedPoint P rfl table 164) + (packedPoint P rfl table 165) + (packedPoint P rfl table 166) + (packedPoint P rfl table 167) + (packedPoint P rfl table 168) + (packedPoint P rfl table 169) + (packedPoint P rfl table 170) + (packedPoint P rfl table 171) + (packedPoint P rfl table 172) + (packedPoint P rfl table 173) + (packedPoint P rfl table 174) + (packedPoint P rfl table 175) + (packedPoint P rfl table 176) + (packedPoint P rfl table 177) + (packedPoint P rfl table 178) + (packedPoint P rfl table 179) + (packedPoint P rfl table 180) + (packedPoint P rfl table 181) + (packedPoint P rfl table 187) + (packedPoint P rfl table 193) + (packedPoint P rfl table 199) + (packedPoint P rfl table 205) + (packedPoint P rfl table 211) + (packedPoint P rfl table 217) + (packedPoint P rfl table 223) + (packedPoint P rfl table 229) + (packedPoint P rfl table 235) + (packedPoint P rfl table 241) + (packedPoint P rfl table 247) + (packedPoint P rfl table 253) + (packedPoint P rfl table 259) + (packedPoint P rfl table 265) + (packedPoint P rfl table 271) + (packedPoint P rfl table 277) + (packedPoint P rfl table 283) + (packedPoint P rfl table 289) + (packedPoint P rfl table 295) + (packedPoint P rfl table 301) + (packedPoint P rfl table 333) + (packedPoint P rfl table 334) + (packedPoint P rfl table 335) + (packedPoint P rfl table 336) + (packedPoint P rfl table 337) + (packedPoint P rfl table 338) + (packedPoint P rfl table 339) + (packedPoint P rfl table 340) + (packedPoint P rfl table 341) + (packedPoint P rfl table 342) + (packedPoint P rfl table 343) + (packedPoint P rfl table 344) + (packedPoint P rfl table 345) + (packedPoint P rfl table 346) + (packedPoint P rfl table 347) + (packedPoint P rfl table 348) + (packedPoint P rfl table 349) + (packedPoint P rfl table 350) + (packedPoint P rfl table 351) + (packedPoint P rfl table 352) + (packedPoint P rfl table 353) + (packedPoint P rfl table 354) + (packedPoint P rfl table 355) + (packedPoint P rfl table 356) + (packedPoint P rfl table 357) + (packedPoint P rfl table 358) + (packedPoint P rfl table 359) + (packedPoint P rfl table 360) + (packedPoint P rfl table 361) + (packedPoint P rfl table 362) + (packedPoint P rfl table 363) + (packedPoint P rfl table 364) + (packedPoint P rfl table 365) + (packedPoint P rfl table 366) + (packedPoint P rfl table 367) + (packedPoint P rfl table 368) + (packedPoint P rfl table 369) + (packedPoint P rfl table 370) + (packedPoint P rfl table 371) + (packedPoint P rfl table 372) + (packedPoint P rfl table 378) + (packedPoint P rfl table 384) + (packedPoint P rfl table 390) + (packedPoint P rfl table 396) + (packedPoint P rfl table 402) + (packedPoint P rfl table 408) + (packedPoint P rfl table 414) + (packedPoint P rfl table 420) + (packedPoint P rfl table 426) + (packedPoint P rfl table 432) + (packedPoint P rfl table 438) + (packedPoint P rfl table 444) + (packedPoint P rfl table 450) + (packedPoint P rfl table 456) + (packedPoint P rfl table 462) + (packedPoint P rfl table 468) + (packedPoint P rfl table 474) + (packedPoint P rfl table 480) + (packedPoint P rfl table 486) + (packedPoint P rfl table 492) + (packedPoint P rfl table 526) + (packedPoint P rfl table 527) + (packedPoint P rfl table 528) + (packedPoint P rfl table 529) + (packedPoint P rfl table 530) + (packedPoint P rfl table 531) + (packedPoint P rfl table 532) + (packedPoint P rfl table 533) + (packedPoint P rfl table 534) + (packedPoint P rfl table 535) + (packedPoint P rfl table 536) + (packedPoint P rfl table 537) + (packedPoint P rfl table 538) + (packedPoint P rfl table 539) + (packedPoint P rfl table 540) + (packedPoint P rfl table 541) + (packedPoint P rfl table 542) + (packedPoint P rfl table 543) + (packedPoint P rfl table 544) + (packedPoint P rfl table 545) + (packedPoint P rfl table 546) + (packedPoint P rfl table 547) + (packedPoint P rfl table 548) + (packedPoint P rfl table 549) + (packedPoint P rfl table 550) + (packedPoint P rfl table 551) + (packedPoint P rfl table 552) + (packedPoint P rfl table 553) + (packedPoint P rfl table 554) + (packedPoint P rfl table 555) + (packedPoint P rfl table 556) + (packedPoint P rfl table 557) + (packedPoint P rfl table 558) + (packedPoint P rfl table 559) + (packedPoint P rfl table 560) + (packedPoint P rfl table 561) + (packedPoint P rfl table 562) + (packedPoint P rfl table 563) + (packedPoint P rfl table 564) + (packedPoint P rfl table 570) + (packedPoint P rfl table 576) + (packedPoint P rfl table 582) + (packedPoint P rfl table 588) + (packedPoint P rfl table 594) + (packedPoint P rfl table 600) + (packedPoint P rfl table 606) + (packedPoint P rfl table 612) + (packedPoint P rfl table 618) + (packedPoint P rfl table 624) + (packedPoint P rfl table 630) + (packedPoint P rfl table 636) + (packedPoint P rfl table 642) + (packedPoint P rfl table 648) + (packedPoint P rfl table 654) + (packedPoint P rfl table 660) + (packedPoint P rfl table 666) + (packedPoint P rfl table 672) + (packedPoint P rfl table 678) + (packedPoint P rfl table 684)) ≤ (((8 : ℚ) * (packedPoint P rfl table 4)) + (packedPoint P rfl table 5)))
  have at526 : packedPoint P rfl table 526=(P.nodeColumn .B ⟨0,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=526 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (526:ℕ)≠0),dite_eq_right none]
    rfl
  have at527 : packedPoint P rfl table 527=(P.nodeColumn .B ⟨1,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=527 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (527:ℕ)≠0),dite_eq_right none]
    rfl
  have at536 : packedPoint P rfl table 536=(P.nodeColumn .B ⟨10,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=536 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (536:ℕ)≠0),dite_eq_right none]
    rfl
  have at537 : packedPoint P rfl table 537=(P.nodeColumn .B ⟨11,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=537 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (537:ℕ)≠0),dite_eq_right none]
    rfl
  have at538 : packedPoint P rfl table 538=(P.nodeColumn .B ⟨12,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=538 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (538:ℕ)≠0),dite_eq_right none]
    rfl
  have at539 : packedPoint P rfl table 539=(P.nodeColumn .B ⟨13,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=539 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (539:ℕ)≠0),dite_eq_right none]
    rfl
  have at540 : packedPoint P rfl table 540=(P.nodeColumn .B ⟨14,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=540 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (540:ℕ)≠0),dite_eq_right none]
    rfl
  have at541 : packedPoint P rfl table 541=(P.nodeColumn .B ⟨15,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=541 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (541:ℕ)≠0),dite_eq_right none]
    rfl
  have at542 : packedPoint P rfl table 542=(P.nodeColumn .B ⟨16,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=542 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (542:ℕ)≠0),dite_eq_right none]
    rfl
  have at543 : packedPoint P rfl table 543=(P.nodeColumn .B ⟨17,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=543 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (543:ℕ)≠0),dite_eq_right none]
    rfl
  have at544 : packedPoint P rfl table 544=(P.nodeColumn .B ⟨18,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=544 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (544:ℕ)≠0),dite_eq_right none]
    rfl
  have at545 : packedPoint P rfl table 545=(P.nodeColumn .B ⟨19,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=545 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (545:ℕ)≠0),dite_eq_right none]
    rfl
  have at528 : packedPoint P rfl table 528=(P.nodeColumn .B ⟨2,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=528 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (528:ℕ)≠0),dite_eq_right none]
    rfl
  have at546 : packedPoint P rfl table 546=(P.nodeColumn .B ⟨20,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=546 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (546:ℕ)≠0),dite_eq_right none]
    rfl
  have at547 : packedPoint P rfl table 547=(P.nodeColumn .B ⟨21,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=547 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (547:ℕ)≠0),dite_eq_right none]
    rfl
  have at548 : packedPoint P rfl table 548=(P.nodeColumn .B ⟨22,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=548 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (548:ℕ)≠0),dite_eq_right none]
    rfl
  have at549 : packedPoint P rfl table 549=(P.nodeColumn .B ⟨23,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=549 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (549:ℕ)≠0),dite_eq_right none]
    rfl
  have at550 : packedPoint P rfl table 550=(P.nodeColumn .B ⟨24,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=550 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (550:ℕ)≠0),dite_eq_right none]
    rfl
  have at551 : packedPoint P rfl table 551=(P.nodeColumn .B ⟨25,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=551 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (551:ℕ)≠0),dite_eq_right none]
    rfl
  have at552 : packedPoint P rfl table 552=(P.nodeColumn .B ⟨26,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=552 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (552:ℕ)≠0),dite_eq_right none]
    rfl
  have at553 : packedPoint P rfl table 553=(P.nodeColumn .B ⟨27,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=553 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (553:ℕ)≠0),dite_eq_right none]
    rfl
  have at554 : packedPoint P rfl table 554=(P.nodeColumn .B ⟨28,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=554 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (554:ℕ)≠0),dite_eq_right none]
    rfl
  have at555 : packedPoint P rfl table 555=(P.nodeColumn .B ⟨29,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=555 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (555:ℕ)≠0),dite_eq_right none]
    rfl
  have at529 : packedPoint P rfl table 529=(P.nodeColumn .B ⟨3,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=529 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (529:ℕ)≠0),dite_eq_right none]
    rfl
  have at556 : packedPoint P rfl table 556=(P.nodeColumn .B ⟨30,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=556 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (556:ℕ)≠0),dite_eq_right none]
    rfl
  have at557 : packedPoint P rfl table 557=(P.nodeColumn .B ⟨31,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=557 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (557:ℕ)≠0),dite_eq_right none]
    rfl
  have at558 : packedPoint P rfl table 558=(P.nodeColumn .B ⟨32,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=558 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (558:ℕ)≠0),dite_eq_right none]
    rfl
  have at559 : packedPoint P rfl table 559=(P.nodeColumn .B ⟨33,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=559 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (559:ℕ)≠0),dite_eq_right none]
    rfl
  have at560 : packedPoint P rfl table 560=(P.nodeColumn .B ⟨34,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=560 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (560:ℕ)≠0),dite_eq_right none]
    rfl
  have at561 : packedPoint P rfl table 561=(P.nodeColumn .B ⟨35,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=561 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (561:ℕ)≠0),dite_eq_right none]
    rfl
  have at562 : packedPoint P rfl table 562=(P.nodeColumn .B ⟨36,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=562 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (562:ℕ)≠0),dite_eq_right none]
    rfl
  have at563 : packedPoint P rfl table 563=(P.nodeColumn .B ⟨37,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=563 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (563:ℕ)≠0),dite_eq_right none]
    rfl
  have at530 : packedPoint P rfl table 530=(P.nodeColumn .B ⟨4,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=530 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (530:ℕ)≠0),dite_eq_right none]
    rfl
  have at531 : packedPoint P rfl table 531=(P.nodeColumn .B ⟨5,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=531 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (531:ℕ)≠0),dite_eq_right none]
    rfl
  have at532 : packedPoint P rfl table 532=(P.nodeColumn .B ⟨6,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=532 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (532:ℕ)≠0),dite_eq_right none]
    rfl
  have at533 : packedPoint P rfl table 533=(P.nodeColumn .B ⟨7,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=533 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (533:ℕ)≠0),dite_eq_right none]
    rfl
  have at534 : packedPoint P rfl table 534=(P.nodeColumn .B ⟨8,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=534 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (534:ℕ)≠0),dite_eq_right none]
    rfl
  have at535 : packedPoint P rfl table 535=(P.nodeColumn .B ⟨9,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=535 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (535:ℕ)≠0),dite_eq_right none]
    rfl
  have at145 : packedPoint P rfl table 145=(P.nodeColumn .H ⟨0,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=145 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (145:ℕ)≠0),dite_eq_right none]
    rfl
  have at146 : packedPoint P rfl table 146=(P.nodeColumn .H ⟨1,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=146 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (146:ℕ)≠0),dite_eq_right none]
    rfl
  have at155 : packedPoint P rfl table 155=(P.nodeColumn .H ⟨10,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=155 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (155:ℕ)≠0),dite_eq_right none]
    rfl
  have at156 : packedPoint P rfl table 156=(P.nodeColumn .H ⟨11,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=156 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (156:ℕ)≠0),dite_eq_right none]
    rfl
  have at157 : packedPoint P rfl table 157=(P.nodeColumn .H ⟨12,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=157 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (157:ℕ)≠0),dite_eq_right none]
    rfl
  have at158 : packedPoint P rfl table 158=(P.nodeColumn .H ⟨13,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=158 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (158:ℕ)≠0),dite_eq_right none]
    rfl
  have at159 : packedPoint P rfl table 159=(P.nodeColumn .H ⟨14,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=159 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (159:ℕ)≠0),dite_eq_right none]
    rfl
  have at160 : packedPoint P rfl table 160=(P.nodeColumn .H ⟨15,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=160 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (160:ℕ)≠0),dite_eq_right none]
    rfl
  have at161 : packedPoint P rfl table 161=(P.nodeColumn .H ⟨16,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=161 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (161:ℕ)≠0),dite_eq_right none]
    rfl
  have at162 : packedPoint P rfl table 162=(P.nodeColumn .H ⟨17,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=162 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (162:ℕ)≠0),dite_eq_right none]
    rfl
  have at163 : packedPoint P rfl table 163=(P.nodeColumn .H ⟨18,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=163 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (163:ℕ)≠0),dite_eq_right none]
    rfl
  have at164 : packedPoint P rfl table 164=(P.nodeColumn .H ⟨19,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=164 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (164:ℕ)≠0),dite_eq_right none]
    rfl
  have at147 : packedPoint P rfl table 147=(P.nodeColumn .H ⟨2,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=147 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (147:ℕ)≠0),dite_eq_right none]
    rfl
  have at165 : packedPoint P rfl table 165=(P.nodeColumn .H ⟨20,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=165 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (165:ℕ)≠0),dite_eq_right none]
    rfl
  have at166 : packedPoint P rfl table 166=(P.nodeColumn .H ⟨21,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=166 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (166:ℕ)≠0),dite_eq_right none]
    rfl
  have at167 : packedPoint P rfl table 167=(P.nodeColumn .H ⟨22,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=167 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (167:ℕ)≠0),dite_eq_right none]
    rfl
  have at168 : packedPoint P rfl table 168=(P.nodeColumn .H ⟨23,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=168 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (168:ℕ)≠0),dite_eq_right none]
    rfl
  have at169 : packedPoint P rfl table 169=(P.nodeColumn .H ⟨24,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=169 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (169:ℕ)≠0),dite_eq_right none]
    rfl
  have at170 : packedPoint P rfl table 170=(P.nodeColumn .H ⟨25,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=170 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (170:ℕ)≠0),dite_eq_right none]
    rfl
  have at171 : packedPoint P rfl table 171=(P.nodeColumn .H ⟨26,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=171 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (171:ℕ)≠0),dite_eq_right none]
    rfl
  have at172 : packedPoint P rfl table 172=(P.nodeColumn .H ⟨27,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=172 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (172:ℕ)≠0),dite_eq_right none]
    rfl
  have at173 : packedPoint P rfl table 173=(P.nodeColumn .H ⟨28,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=173 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (173:ℕ)≠0),dite_eq_right none]
    rfl
  have at174 : packedPoint P rfl table 174=(P.nodeColumn .H ⟨29,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=174 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (174:ℕ)≠0),dite_eq_right none]
    rfl
  have at148 : packedPoint P rfl table 148=(P.nodeColumn .H ⟨3,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=148 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (148:ℕ)≠0),dite_eq_right none]
    rfl
  have at175 : packedPoint P rfl table 175=(P.nodeColumn .H ⟨30,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=175 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (175:ℕ)≠0),dite_eq_right none]
    rfl
  have at176 : packedPoint P rfl table 176=(P.nodeColumn .H ⟨31,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=176 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (176:ℕ)≠0),dite_eq_right none]
    rfl
  have at177 : packedPoint P rfl table 177=(P.nodeColumn .H ⟨32,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=177 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (177:ℕ)≠0),dite_eq_right none]
    rfl
  have at178 : packedPoint P rfl table 178=(P.nodeColumn .H ⟨33,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=178 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (178:ℕ)≠0),dite_eq_right none]
    rfl
  have at179 : packedPoint P rfl table 179=(P.nodeColumn .H ⟨34,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=179 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (179:ℕ)≠0),dite_eq_right none]
    rfl
  have at180 : packedPoint P rfl table 180=(P.nodeColumn .H ⟨35,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=180 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (180:ℕ)≠0),dite_eq_right none]
    rfl
  have at149 : packedPoint P rfl table 149=(P.nodeColumn .H ⟨4,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=149 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (149:ℕ)≠0),dite_eq_right none]
    rfl
  have at150 : packedPoint P rfl table 150=(P.nodeColumn .H ⟨5,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=150 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (150:ℕ)≠0),dite_eq_right none]
    rfl
  have at151 : packedPoint P rfl table 151=(P.nodeColumn .H ⟨6,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=151 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (151:ℕ)≠0),dite_eq_right none]
    rfl
  have at152 : packedPoint P rfl table 152=(P.nodeColumn .H ⟨7,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=152 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (152:ℕ)≠0),dite_eq_right none]
    rfl
  have at153 : packedPoint P rfl table 153=(P.nodeColumn .H ⟨8,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=153 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (153:ℕ)≠0),dite_eq_right none]
    rfl
  have at154 : packedPoint P rfl table 154=(P.nodeColumn .H ⟨9,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=154 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (154:ℕ)≠0),dite_eq_right none]
    rfl
  have at333 : packedPoint P rfl table 333=(P.nodeColumn .T ⟨0,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=333 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (333:ℕ)≠0),dite_eq_right none]
    rfl
  have at334 : packedPoint P rfl table 334=(P.nodeColumn .T ⟨1,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=334 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (334:ℕ)≠0),dite_eq_right none]
    rfl
  have at343 : packedPoint P rfl table 343=(P.nodeColumn .T ⟨10,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=343 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (343:ℕ)≠0),dite_eq_right none]
    rfl
  have at344 : packedPoint P rfl table 344=(P.nodeColumn .T ⟨11,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=344 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (344:ℕ)≠0),dite_eq_right none]
    rfl
  have at345 : packedPoint P rfl table 345=(P.nodeColumn .T ⟨12,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=345 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (345:ℕ)≠0),dite_eq_right none]
    rfl
  have at346 : packedPoint P rfl table 346=(P.nodeColumn .T ⟨13,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=346 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (346:ℕ)≠0),dite_eq_right none]
    rfl
  have at347 : packedPoint P rfl table 347=(P.nodeColumn .T ⟨14,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=347 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (347:ℕ)≠0),dite_eq_right none]
    rfl
  have at348 : packedPoint P rfl table 348=(P.nodeColumn .T ⟨15,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=348 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (348:ℕ)≠0),dite_eq_right none]
    rfl
  have at349 : packedPoint P rfl table 349=(P.nodeColumn .T ⟨16,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=349 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (349:ℕ)≠0),dite_eq_right none]
    rfl
  have at350 : packedPoint P rfl table 350=(P.nodeColumn .T ⟨17,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=350 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (350:ℕ)≠0),dite_eq_right none]
    rfl
  have at351 : packedPoint P rfl table 351=(P.nodeColumn .T ⟨18,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=351 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (351:ℕ)≠0),dite_eq_right none]
    rfl
  have at352 : packedPoint P rfl table 352=(P.nodeColumn .T ⟨19,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=352 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (352:ℕ)≠0),dite_eq_right none]
    rfl
  have at335 : packedPoint P rfl table 335=(P.nodeColumn .T ⟨2,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=335 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (335:ℕ)≠0),dite_eq_right none]
    rfl
  have at353 : packedPoint P rfl table 353=(P.nodeColumn .T ⟨20,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=353 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (353:ℕ)≠0),dite_eq_right none]
    rfl
  have at354 : packedPoint P rfl table 354=(P.nodeColumn .T ⟨21,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=354 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (354:ℕ)≠0),dite_eq_right none]
    rfl
  have at355 : packedPoint P rfl table 355=(P.nodeColumn .T ⟨22,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=355 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (355:ℕ)≠0),dite_eq_right none]
    rfl
  have at356 : packedPoint P rfl table 356=(P.nodeColumn .T ⟨23,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=356 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (356:ℕ)≠0),dite_eq_right none]
    rfl
  have at357 : packedPoint P rfl table 357=(P.nodeColumn .T ⟨24,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=357 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (357:ℕ)≠0),dite_eq_right none]
    rfl
  have at358 : packedPoint P rfl table 358=(P.nodeColumn .T ⟨25,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=358 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (358:ℕ)≠0),dite_eq_right none]
    rfl
  have at359 : packedPoint P rfl table 359=(P.nodeColumn .T ⟨26,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=359 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (359:ℕ)≠0),dite_eq_right none]
    rfl
  have at360 : packedPoint P rfl table 360=(P.nodeColumn .T ⟨27,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=360 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (360:ℕ)≠0),dite_eq_right none]
    rfl
  have at361 : packedPoint P rfl table 361=(P.nodeColumn .T ⟨28,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=361 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (361:ℕ)≠0),dite_eq_right none]
    rfl
  have at362 : packedPoint P rfl table 362=(P.nodeColumn .T ⟨29,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=362 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (362:ℕ)≠0),dite_eq_right none]
    rfl
  have at336 : packedPoint P rfl table 336=(P.nodeColumn .T ⟨3,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=336 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (336:ℕ)≠0),dite_eq_right none]
    rfl
  have at363 : packedPoint P rfl table 363=(P.nodeColumn .T ⟨30,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=363 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (363:ℕ)≠0),dite_eq_right none]
    rfl
  have at364 : packedPoint P rfl table 364=(P.nodeColumn .T ⟨31,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=364 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (364:ℕ)≠0),dite_eq_right none]
    rfl
  have at365 : packedPoint P rfl table 365=(P.nodeColumn .T ⟨32,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=365 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (365:ℕ)≠0),dite_eq_right none]
    rfl
  have at366 : packedPoint P rfl table 366=(P.nodeColumn .T ⟨33,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=366 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (366:ℕ)≠0),dite_eq_right none]
    rfl
  have at367 : packedPoint P rfl table 367=(P.nodeColumn .T ⟨34,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=367 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (367:ℕ)≠0),dite_eq_right none]
    rfl
  have at368 : packedPoint P rfl table 368=(P.nodeColumn .T ⟨35,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=368 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (368:ℕ)≠0),dite_eq_right none]
    rfl
  have at369 : packedPoint P rfl table 369=(P.nodeColumn .T ⟨36,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=369 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (369:ℕ)≠0),dite_eq_right none]
    rfl
  have at370 : packedPoint P rfl table 370=(P.nodeColumn .T ⟨37,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=370 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (370:ℕ)≠0),dite_eq_right none]
    rfl
  have at371 : packedPoint P rfl table 371=(P.nodeColumn .T ⟨38,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=371 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (371:ℕ)≠0),dite_eq_right none]
    rfl
  have at337 : packedPoint P rfl table 337=(P.nodeColumn .T ⟨4,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=337 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (337:ℕ)≠0),dite_eq_right none]
    rfl
  have at338 : packedPoint P rfl table 338=(P.nodeColumn .T ⟨5,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=338 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (338:ℕ)≠0),dite_eq_right none]
    rfl
  have at339 : packedPoint P rfl table 339=(P.nodeColumn .T ⟨6,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=339 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (339:ℕ)≠0),dite_eq_right none]
    rfl
  have at340 : packedPoint P rfl table 340=(P.nodeColumn .T ⟨7,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=340 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (340:ℕ)≠0),dite_eq_right none]
    rfl
  have at341 : packedPoint P rfl table 341=(P.nodeColumn .T ⟨8,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=341 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (341:ℕ)≠0),dite_eq_right none]
    rfl
  have at342 : packedPoint P rfl table 342=(P.nodeColumn .T ⟨9,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=342 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (342:ℕ)≠0),dite_eq_right none]
    rfl
  have at4 : packedPoint P rfl table 4=P.scalar 4 := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=4 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (4:ℕ)≠0),dite_eq_right none]
    rfl
  have at5 : packedPoint P rfl table 5=P.scalar 5 := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=5 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (5:ℕ)≠0),dite_eq_right none]
    rfl
  have at594 : packedPoint P rfl table 594=((P.originalBucket .largeOrder 2 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=594 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (594:ℕ)≠0),dite_eq_right none]
    rfl
  have at588 : packedPoint P rfl table 588=((P.originalBucket .highPole 2 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=588 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (588:ℕ)≠0),dite_eq_right none]
    rfl
  have at582 : packedPoint P rfl table 582=((P.originalBucket .remainder 2 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=582 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (582:ℕ)≠0),dite_eq_right none]
    rfl
  have at612 : packedPoint P rfl table 612=((P.originalBucket .largeOrder 2 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=612 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (612:ℕ)≠0),dite_eq_right none]
    rfl
  have at606 : packedPoint P rfl table 606=((P.originalBucket .highPole 2 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=606 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (606:ℕ)≠0),dite_eq_right none]
    rfl
  have at600 : packedPoint P rfl table 600=((P.originalBucket .remainder 2 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=600 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (600:ℕ)≠0),dite_eq_right none]
    rfl
  have at630 : packedPoint P rfl table 630=((P.originalBucket .largeOrder 2 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=630 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (630:ℕ)≠0),dite_eq_right none]
    rfl
  have at624 : packedPoint P rfl table 624=((P.originalBucket .highPole 2 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=624 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (624:ℕ)≠0),dite_eq_right none]
    rfl
  have at618 : packedPoint P rfl table 618=((P.originalBucket .remainder 2 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=618 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (618:ℕ)≠0),dite_eq_right none]
    rfl
  have at648 : packedPoint P rfl table 648=((P.originalBucket .largeOrder 2 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=648 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (648:ℕ)≠0),dite_eq_right none]
    rfl
  have at642 : packedPoint P rfl table 642=((P.originalBucket .highPole 2 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=642 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (642:ℕ)≠0),dite_eq_right none]
    rfl
  have at636 : packedPoint P rfl table 636=((P.originalBucket .remainder 2 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=636 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (636:ℕ)≠0),dite_eq_right none]
    rfl
  have at666 : packedPoint P rfl table 666=((P.originalBucket .largeOrder 2 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=666 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (666:ℕ)≠0),dite_eq_right none]
    rfl
  have at660 : packedPoint P rfl table 660=((P.originalBucket .highPole 2 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=660 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (660:ℕ)≠0),dite_eq_right none]
    rfl
  have at654 : packedPoint P rfl table 654=((P.originalBucket .remainder 2 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=654 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (654:ℕ)≠0),dite_eq_right none]
    rfl
  have at684 : packedPoint P rfl table 684=((P.originalBucket .largeOrder 2 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=684 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (684:ℕ)≠0),dite_eq_right none]
    rfl
  have at678 : packedPoint P rfl table 678=((P.originalBucket .highPole 2 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=678 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (678:ℕ)≠0),dite_eq_right none]
    rfl
  have at672 : packedPoint P rfl table 672=((P.originalBucket .remainder 2 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=672 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (672:ℕ)≠0),dite_eq_right none]
    rfl
  have at576 : packedPoint P rfl table 576=((P.originalBucket .largeOrder 2 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=576 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (576:ℕ)≠0),dite_eq_right none]
    rfl
  have at570 : packedPoint P rfl table 570=((P.originalBucket .highPole 2 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=570 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (570:ℕ)≠0),dite_eq_right none]
    rfl
  have at564 : packedPoint P rfl table 564=((P.originalBucket .remainder 2 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=564 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (564:ℕ)≠0),dite_eq_right none]
    rfl
  have at211 : packedPoint P rfl table 211=((P.originalBucket .largeOrder 0 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=211 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (211:ℕ)≠0),dite_eq_right none]
    rfl
  have at205 : packedPoint P rfl table 205=((P.originalBucket .highPole 0 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=205 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (205:ℕ)≠0),dite_eq_right none]
    rfl
  have at199 : packedPoint P rfl table 199=((P.originalBucket .remainder 0 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=199 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (199:ℕ)≠0),dite_eq_right none]
    rfl
  have at229 : packedPoint P rfl table 229=((P.originalBucket .largeOrder 0 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=229 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (229:ℕ)≠0),dite_eq_right none]
    rfl
  have at223 : packedPoint P rfl table 223=((P.originalBucket .highPole 0 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=223 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (223:ℕ)≠0),dite_eq_right none]
    rfl
  have at217 : packedPoint P rfl table 217=((P.originalBucket .remainder 0 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=217 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (217:ℕ)≠0),dite_eq_right none]
    rfl
  have at193 : packedPoint P rfl table 193=((P.originalBucket .largeOrder 0 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=193 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (193:ℕ)≠0),dite_eq_right none]
    rfl
  have at187 : packedPoint P rfl table 187=((P.originalBucket .highPole 0 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=187 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (187:ℕ)≠0),dite_eq_right none]
    rfl
  have at181 : packedPoint P rfl table 181=((P.originalBucket .remainder 0 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=181 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (181:ℕ)≠0),dite_eq_right none]
    rfl
  have at247 : packedPoint P rfl table 247=((P.originalBucket .largeOrder 0 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=247 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (247:ℕ)≠0),dite_eq_right none]
    rfl
  have at241 : packedPoint P rfl table 241=((P.originalBucket .highPole 0 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=241 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (241:ℕ)≠0),dite_eq_right none]
    rfl
  have at235 : packedPoint P rfl table 235=((P.originalBucket .remainder 0 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=235 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (235:ℕ)≠0),dite_eq_right none]
    rfl
  have at265 : packedPoint P rfl table 265=((P.originalBucket .largeOrder 0 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=265 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (265:ℕ)≠0),dite_eq_right none]
    rfl
  have at259 : packedPoint P rfl table 259=((P.originalBucket .highPole 0 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=259 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (259:ℕ)≠0),dite_eq_right none]
    rfl
  have at253 : packedPoint P rfl table 253=((P.originalBucket .remainder 0 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=253 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (253:ℕ)≠0),dite_eq_right none]
    rfl
  have at283 : packedPoint P rfl table 283=((P.originalBucket .largeOrder 0 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=283 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (283:ℕ)≠0),dite_eq_right none]
    rfl
  have at277 : packedPoint P rfl table 277=((P.originalBucket .highPole 0 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=277 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (277:ℕ)≠0),dite_eq_right none]
    rfl
  have at271 : packedPoint P rfl table 271=((P.originalBucket .remainder 0 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=271 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (271:ℕ)≠0),dite_eq_right none]
    rfl
  have at301 : packedPoint P rfl table 301=((P.originalBucket .largeOrder 0 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=301 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (301:ℕ)≠0),dite_eq_right none]
    rfl
  have at295 : packedPoint P rfl table 295=((P.originalBucket .highPole 0 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=295 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (295:ℕ)≠0),dite_eq_right none]
    rfl
  have at289 : packedPoint P rfl table 289=((P.originalBucket .remainder 0 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=289 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (289:ℕ)≠0),dite_eq_right none]
    rfl
  have at402 : packedPoint P rfl table 402=((P.originalBucket .largeOrder 1 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=402 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (402:ℕ)≠0),dite_eq_right none]
    rfl
  have at396 : packedPoint P rfl table 396=((P.originalBucket .highPole 1 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=396 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (396:ℕ)≠0),dite_eq_right none]
    rfl
  have at390 : packedPoint P rfl table 390=((P.originalBucket .remainder 1 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=390 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (390:ℕ)≠0),dite_eq_right none]
    rfl
  have at420 : packedPoint P rfl table 420=((P.originalBucket .largeOrder 1 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=420 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (420:ℕ)≠0),dite_eq_right none]
    rfl
  have at414 : packedPoint P rfl table 414=((P.originalBucket .highPole 1 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=414 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (414:ℕ)≠0),dite_eq_right none]
    rfl
  have at408 : packedPoint P rfl table 408=((P.originalBucket .remainder 1 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=408 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (408:ℕ)≠0),dite_eq_right none]
    rfl
  have at384 : packedPoint P rfl table 384=((P.originalBucket .largeOrder 1 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=384 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (384:ℕ)≠0),dite_eq_right none]
    rfl
  have at378 : packedPoint P rfl table 378=((P.originalBucket .highPole 1 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=378 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (378:ℕ)≠0),dite_eq_right none]
    rfl
  have at372 : packedPoint P rfl table 372=((P.originalBucket .remainder 1 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=372 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (372:ℕ)≠0),dite_eq_right none]
    rfl
  have at438 : packedPoint P rfl table 438=((P.originalBucket .largeOrder 1 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=438 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (438:ℕ)≠0),dite_eq_right none]
    rfl
  have at432 : packedPoint P rfl table 432=((P.originalBucket .highPole 1 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=432 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (432:ℕ)≠0),dite_eq_right none]
    rfl
  have at426 : packedPoint P rfl table 426=((P.originalBucket .remainder 1 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=426 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (426:ℕ)≠0),dite_eq_right none]
    rfl
  have at456 : packedPoint P rfl table 456=((P.originalBucket .largeOrder 1 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=456 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (456:ℕ)≠0),dite_eq_right none]
    rfl
  have at450 : packedPoint P rfl table 450=((P.originalBucket .highPole 1 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=450 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (450:ℕ)≠0),dite_eq_right none]
    rfl
  have at444 : packedPoint P rfl table 444=((P.originalBucket .remainder 1 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=444 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (444:ℕ)≠0),dite_eq_right none]
    rfl
  have at474 : packedPoint P rfl table 474=((P.originalBucket .largeOrder 1 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=474 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (474:ℕ)≠0),dite_eq_right none]
    rfl
  have at468 : packedPoint P rfl table 468=((P.originalBucket .highPole 1 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=468 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (468:ℕ)≠0),dite_eq_right none]
    rfl
  have at462 : packedPoint P rfl table 462=((P.originalBucket .remainder 1 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=462 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (462:ℕ)≠0),dite_eq_right none]
    rfl
  have at492 : packedPoint P rfl table 492=((P.originalBucket .largeOrder 1 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=492 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (492:ℕ)≠0),dite_eq_right none]
    rfl
  have at486 : packedPoint P rfl table 486=((P.originalBucket .highPole 1 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=486 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (486:ℕ)≠0),dite_eq_right none]
    rfl
  have at480 : packedPoint P rfl table 480=((P.originalBucket .remainder 1 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=480 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (480:ℕ)≠0),dite_eq_right none]
    rfl
  have at119 : packedPoint P rfl table 119=(P.extPole 10 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=119 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (119:ℕ)≠0),dite_eq_right none]
    rfl
  have at122 : packedPoint P rfl table 122=(P.extPole 13 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=122 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (122:ℕ)≠0),dite_eq_right none]
    rfl
  have at124 : packedPoint P rfl table 124=(P.extPole 15 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=124 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (124:ℕ)≠0),dite_eq_right none]
    rfl
  have at126 : packedPoint P rfl table 126=(P.extPole 17 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=126 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (126:ℕ)≠0),dite_eq_right none]
    rfl
  have at127 : packedPoint P rfl table 127=(P.extPole 18 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=127 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (127:ℕ)≠0),dite_eq_right none]
    rfl
  have at111 : packedPoint P rfl table 111=(P.extPole 2 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=111 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (111:ℕ)≠0),dite_eq_right none]
    rfl
  have at129 : packedPoint P rfl table 129=(P.extPole 20 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=129 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (129:ℕ)≠0),dite_eq_right none]
    rfl
  have at131 : packedPoint P rfl table 131=(P.extPole 22 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=131 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (131:ℕ)≠0),dite_eq_right none]
    rfl
  have at132 : packedPoint P rfl table 132=(P.extPole 23 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=132 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (132:ℕ)≠0),dite_eq_right none]
    rfl
  have at135 : packedPoint P rfl table 135=(P.extPole 26 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=135 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (135:ℕ)≠0),dite_eq_right none]
    rfl
  have at137 : packedPoint P rfl table 137=(P.extPole 28 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=137 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (137:ℕ)≠0),dite_eq_right none]
    rfl
  have at140 : packedPoint P rfl table 140=(P.extPole 31 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=140 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (140:ℕ)≠0),dite_eq_right none]
    rfl
  have at113 : packedPoint P rfl table 113=(P.extPole 4 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=113 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (113:ℕ)≠0),dite_eq_right none]
    rfl
  have at114 : packedPoint P rfl table 114=(P.extPole 5 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=114 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (114:ℕ)≠0),dite_eq_right none]
    rfl
  have at117 : packedPoint P rfl table 117=(P.extPole 8 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=117 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (117:ℕ)≠0),dite_eq_right none]
    rfl
  simp only [at526,at527,at536,at537,at538,at539,at540,at541,at542,at543,at544,at545,at528,at546,at547,at548,at549,at550,at551,at552,at553,at554,at555,at529,at556,at557,at558,at559,at560,at561,at562,at563,at530,at531,at532,at533,at534,at535,at145,at146,at155,at156,at157,at158,at159,at160,at161,at162,at163,at164,at147,at165,at166,at167,at168,at169,at170,at171,at172,at173,at174,at148,at175,at176,at177,at178,at179,at180,at149,at150,at151,at152,at153,at154,at333,at334,at343,at344,at345,at346,at347,at348,at349,at350,at351,at352,at335,at353,at354,at355,at356,at357,at358,at359,at360,at361,at362,at336,at363,at364,at365,at366,at367,at368,at369,at370,at371,at337,at338,at339,at340,at341,at342,at4,at5,at594,at588,at582,at612,at606,at600,at630,at624,at618,at648,at642,at636,at666,at660,at654,at684,at678,at672,at576,at570,at564,at211,at205,at199,at229,at223,at217,at193,at187,at181,at247,at241,at235,at265,at259,at253,at283,at277,at271,at301,at295,at289,at402,at396,at390,at420,at414,at408,at384,at378,at372,at438,at432,at426,at456,at450,at444,at474,at468,at462,at492,at486,at480,at119,at122,at124,at126,at127,at111,at129,at131,at132,at135,at137,at140,at113,at114,at117]
  simp only [packedExcess,packedOriginalCost,packedOriginalCount,packedExteriorFold,packedOriginalFold,
    packedPoleLeading,packedPoleR,packedPoleEven,packedEligibleHigh] at budget
  try simp only [Fin.sum_univ_three,
    show nodeKindOfIndex (0 : Fin 3) = .H by rfl,
    show nodeKindOfIndex (1 : Fin 3) = .T by rfl,
    show nodeKindOfIndex (2 : Fin 3) = .B by rfl,
    Fin.val_zero,Fin.val_one,Fin.val_two] at budget
  simp only [sumOriginalAtH,sumOriginalAtT,sumOriginalAtB] at budget
  try rw [sum_nodePalette] at budget
  try simp only [sumOrdinalExt] at budget
  try simp only [sumOrdinalH] at budget
  try simp only [sumOrdinalT] at budget
  try simp only [sumOrdinalB] at budget
  try simp only [sum_fin3,sum_fin7,sum_fin32,sum_fin66,finiteSum36,finiteSum38,finiteSum39,finiteSum41] at budget
  try simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at budget
  try rw [asNumeral66_65] at budget
  try rw [asNumeral66_64] at budget
  try rw [asNumeral66_63] at budget
  try rw [asNumeral66_62] at budget
  try rw [asNumeral66_61] at budget
  try rw [asNumeral66_60] at budget
  try rw [asNumeral66_59] at budget
  try rw [asNumeral66_58] at budget
  try rw [asNumeral66_57] at budget
  try rw [asNumeral66_56] at budget
  try rw [asNumeral66_55] at budget
  try rw [asNumeral66_54] at budget
  try rw [asNumeral66_53] at budget
  try rw [asNumeral66_52] at budget
  try rw [asNumeral66_51] at budget
  try rw [asNumeral66_50] at budget
  try rw [asNumeral66_49] at budget
  try rw [asNumeral66_48] at budget
  try rw [asNumeral66_47] at budget
  try rw [asNumeral66_46] at budget
  try rw [asNumeral66_45] at budget
  try rw [asNumeral66_44] at budget
  try rw [asNumeral66_43] at budget
  try rw [asNumeral66_42] at budget
  try rw [asNumeral66_41] at budget
  try rw [asNumeral41_40] at budget
  try rw [asNumeral66_40] at budget
  try rw [asNumeral41_39] at budget
  try rw [asNumeral66_39] at budget
  try rw [asNumeral39_38] at budget
  try rw [asNumeral41_38] at budget
  try rw [asNumeral66_38] at budget
  try rw [asNumeral38_37] at budget
  try rw [asNumeral39_37] at budget
  try rw [asNumeral41_37] at budget
  try rw [asNumeral66_37] at budget
  try rw [asNumeral38_36] at budget
  try rw [asNumeral39_36] at budget
  try rw [asNumeral41_36] at budget
  try rw [asNumeral66_36] at budget
  try rw [asNumeral36_35] at budget
  try rw [asNumeral38_35] at budget
  try rw [asNumeral39_35] at budget
  try rw [asNumeral41_35] at budget
  try rw [asNumeral66_35] at budget
  try rw [asNumeral36_34] at budget
  try rw [asNumeral38_34] at budget
  try rw [asNumeral39_34] at budget
  try rw [asNumeral41_34] at budget
  try rw [asNumeral66_34] at budget
  try rw [asNumeral36_33] at budget
  try rw [asNumeral38_33] at budget
  try rw [asNumeral39_33] at budget
  try rw [asNumeral41_33] at budget
  try rw [asNumeral66_33] at budget
  try rw [asNumeral36_32] at budget
  try rw [asNumeral38_32] at budget
  try rw [asNumeral39_32] at budget
  try rw [asNumeral41_32] at budget
  try rw [asNumeral66_32] at budget
  try rw [asNumeral32_31] at budget
  try rw [asNumeral36_31] at budget
  try rw [asNumeral38_31] at budget
  try rw [asNumeral39_31] at budget
  try rw [asNumeral41_31] at budget
  try rw [asNumeral66_31] at budget
  try rw [asNumeral32_30] at budget
  try rw [asNumeral36_30] at budget
  try rw [asNumeral38_30] at budget
  try rw [asNumeral39_30] at budget
  try rw [asNumeral41_30] at budget
  try rw [asNumeral66_30] at budget
  try rw [asNumeral32_29] at budget
  try rw [asNumeral36_29] at budget
  try rw [asNumeral38_29] at budget
  try rw [asNumeral39_29] at budget
  try rw [asNumeral41_29] at budget
  try rw [asNumeral66_29] at budget
  try rw [asNumeral32_28] at budget
  try rw [asNumeral36_28] at budget
  try rw [asNumeral38_28] at budget
  try rw [asNumeral39_28] at budget
  try rw [asNumeral41_28] at budget
  try rw [asNumeral66_28] at budget
  try rw [asNumeral32_27] at budget
  try rw [asNumeral36_27] at budget
  try rw [asNumeral38_27] at budget
  try rw [asNumeral39_27] at budget
  try rw [asNumeral41_27] at budget
  try rw [asNumeral66_27] at budget
  try rw [asNumeral32_26] at budget
  try rw [asNumeral36_26] at budget
  try rw [asNumeral38_26] at budget
  try rw [asNumeral39_26] at budget
  try rw [asNumeral41_26] at budget
  try rw [asNumeral66_26] at budget
  try rw [asNumeral32_25] at budget
  try rw [asNumeral36_25] at budget
  try rw [asNumeral38_25] at budget
  try rw [asNumeral39_25] at budget
  try rw [asNumeral41_25] at budget
  try rw [asNumeral66_25] at budget
  try rw [asNumeral32_24] at budget
  try rw [asNumeral36_24] at budget
  try rw [asNumeral38_24] at budget
  try rw [asNumeral39_24] at budget
  try rw [asNumeral41_24] at budget
  try rw [asNumeral66_24] at budget
  try rw [asNumeral32_23] at budget
  try rw [asNumeral36_23] at budget
  try rw [asNumeral38_23] at budget
  try rw [asNumeral39_23] at budget
  try rw [asNumeral41_23] at budget
  try rw [asNumeral66_23] at budget
  try rw [asNumeral32_22] at budget
  try rw [asNumeral36_22] at budget
  try rw [asNumeral38_22] at budget
  try rw [asNumeral39_22] at budget
  try rw [asNumeral41_22] at budget
  try rw [asNumeral66_22] at budget
  try rw [asNumeral32_21] at budget
  try rw [asNumeral36_21] at budget
  try rw [asNumeral38_21] at budget
  try rw [asNumeral39_21] at budget
  try rw [asNumeral41_21] at budget
  try rw [asNumeral66_21] at budget
  try rw [asNumeral32_20] at budget
  try rw [asNumeral36_20] at budget
  try rw [asNumeral38_20] at budget
  try rw [asNumeral39_20] at budget
  try rw [asNumeral41_20] at budget
  try rw [asNumeral66_20] at budget
  try rw [asNumeral32_19] at budget
  try rw [asNumeral36_19] at budget
  try rw [asNumeral38_19] at budget
  try rw [asNumeral39_19] at budget
  try rw [asNumeral41_19] at budget
  try rw [asNumeral66_19] at budget
  try rw [asNumeral32_18] at budget
  try rw [asNumeral36_18] at budget
  try rw [asNumeral38_18] at budget
  try rw [asNumeral39_18] at budget
  try rw [asNumeral41_18] at budget
  try rw [asNumeral66_18] at budget
  try rw [asNumeral32_17] at budget
  try rw [asNumeral36_17] at budget
  try rw [asNumeral38_17] at budget
  try rw [asNumeral39_17] at budget
  try rw [asNumeral41_17] at budget
  try rw [asNumeral66_17] at budget
  try rw [asNumeral32_16] at budget
  try rw [asNumeral36_16] at budget
  try rw [asNumeral38_16] at budget
  try rw [asNumeral39_16] at budget
  try rw [asNumeral41_16] at budget
  try rw [asNumeral66_16] at budget
  try rw [asNumeral32_15] at budget
  try rw [asNumeral36_15] at budget
  try rw [asNumeral38_15] at budget
  try rw [asNumeral39_15] at budget
  try rw [asNumeral41_15] at budget
  try rw [asNumeral66_15] at budget
  try rw [asNumeral32_14] at budget
  try rw [asNumeral36_14] at budget
  try rw [asNumeral38_14] at budget
  try rw [asNumeral39_14] at budget
  try rw [asNumeral41_14] at budget
  try rw [asNumeral66_14] at budget
  try rw [asNumeral32_13] at budget
  try rw [asNumeral36_13] at budget
  try rw [asNumeral38_13] at budget
  try rw [asNumeral39_13] at budget
  try rw [asNumeral41_13] at budget
  try rw [asNumeral66_13] at budget
  try rw [asNumeral32_12] at budget
  try rw [asNumeral36_12] at budget
  try rw [asNumeral38_12] at budget
  try rw [asNumeral39_12] at budget
  try rw [asNumeral41_12] at budget
  try rw [asNumeral66_12] at budget
  try rw [asNumeral32_11] at budget
  try rw [asNumeral36_11] at budget
  try rw [asNumeral38_11] at budget
  try rw [asNumeral39_11] at budget
  try rw [asNumeral41_11] at budget
  try rw [asNumeral66_11] at budget
  try rw [asNumeral32_10] at budget
  try rw [asNumeral36_10] at budget
  try rw [asNumeral38_10] at budget
  try rw [asNumeral39_10] at budget
  try rw [asNumeral41_10] at budget
  try rw [asNumeral66_10] at budget
  try rw [asNumeral32_9] at budget
  try rw [asNumeral36_9] at budget
  try rw [asNumeral38_9] at budget
  try rw [asNumeral39_9] at budget
  try rw [asNumeral41_9] at budget
  try rw [asNumeral66_9] at budget
  try rw [asNumeral32_8] at budget
  try rw [asNumeral36_8] at budget
  try rw [asNumeral38_8] at budget
  try rw [asNumeral39_8] at budget
  try rw [asNumeral41_8] at budget
  try rw [asNumeral66_8] at budget
  try rw [asNumeral32_7] at budget
  try rw [asNumeral36_7] at budget
  try rw [asNumeral38_7] at budget
  try rw [asNumeral39_7] at budget
  try rw [asNumeral41_7] at budget
  try rw [asNumeral66_7] at budget
  try rw [asNumeral7_6] at budget
  try rw [asNumeral32_6] at budget
  try rw [asNumeral36_6] at budget
  try rw [asNumeral38_6] at budget
  try rw [asNumeral39_6] at budget
  try rw [asNumeral41_6] at budget
  try rw [asNumeral66_6] at budget
  try rw [asNumeral7_5] at budget
  try rw [asNumeral32_5] at budget
  try rw [asNumeral36_5] at budget
  try rw [asNumeral38_5] at budget
  try rw [asNumeral39_5] at budget
  try rw [asNumeral41_5] at budget
  try rw [asNumeral66_5] at budget
  try rw [asNumeral7_4] at budget
  try rw [asNumeral32_4] at budget
  try rw [asNumeral36_4] at budget
  try rw [asNumeral38_4] at budget
  try rw [asNumeral39_4] at budget
  try rw [asNumeral41_4] at budget
  try rw [asNumeral66_4] at budget
  try rw [asNumeral7_3] at budget
  try rw [asNumeral32_3] at budget
  try rw [asNumeral36_3] at budget
  try rw [asNumeral38_3] at budget
  try rw [asNumeral39_3] at budget
  try rw [asNumeral41_3] at budget
  try rw [asNumeral66_3] at budget
  try rw [asNumeral3_2] at budget
  try rw [asNumeral7_2] at budget
  try rw [asNumeral32_2] at budget
  try rw [asNumeral36_2] at budget
  try rw [asNumeral38_2] at budget
  try rw [asNumeral39_2] at budget
  try rw [asNumeral41_2] at budget
  try rw [asNumeral66_2] at budget
  try rw [asNumeral3_1] at budget
  try rw [asNumeral7_1] at budget
  try rw [asNumeral32_1] at budget
  try rw [asNumeral36_1] at budget
  try rw [asNumeral38_1] at budget
  try rw [asNumeral39_1] at budget
  try rw [asNumeral41_1] at budget
  try rw [asNumeral66_1] at budget
  try simp only [knownExt0leading,knownExt0middle,knownExt0order,knownExt1leading,knownExt1middle,knownExt1order,knownExt2leading,knownExt2middle,knownExt2order,knownExt3leading,knownExt3middle,knownExt3order,knownExt4leading,knownExt4middle,knownExt4order,knownExt5leading,knownExt5middle,knownExt5order,knownExt6leading,knownExt6middle,knownExt6order,knownExt7leading,knownExt7middle,knownExt7order,knownExt8leading,knownExt8middle,knownExt8order,knownExt9leading,knownExt9middle,knownExt9order,knownExt10leading,knownExt10middle,knownExt10order,knownExt11leading,knownExt11middle,knownExt11order,knownExt12leading,knownExt12middle,knownExt12order,knownExt13leading,knownExt13middle,knownExt13order,knownExt14leading,knownExt14middle,knownExt14order,knownExt15leading,knownExt15middle,knownExt15order,knownExt16leading,knownExt16middle,knownExt16order,knownExt17leading,knownExt17middle,knownExt17order,knownExt18leading,knownExt18middle,knownExt18order,knownExt19leading,knownExt19middle,knownExt19order,knownExt20leading,knownExt20middle,knownExt20order,knownExt21leading,knownExt21middle,knownExt21order,knownExt22leading,knownExt22middle,knownExt22order,knownExt23leading,knownExt23middle,knownExt23order,knownExt24leading,knownExt24middle,knownExt24order,knownExt25leading,knownExt25middle,knownExt25order,knownExt26leading,knownExt26middle,knownExt26order,knownExt27leading,knownExt27middle,knownExt27order,knownExt28leading,knownExt28middle,knownExt28order,knownExt29leading,knownExt29middle,knownExt29order,knownExt30leading,knownExt30middle,knownExt30order,knownExt31leading,knownExt31middle,knownExt31order,knownExt32leading,knownExt32middle,knownExt32order,knownExt33leading,knownExt33middle,knownExt33order,knownExt34leading,knownExt34middle,knownExt34order,knownExt35leading,knownExt35middle,knownExt35order,knownExt36leading,knownExt36middle,knownExt36order,knownExt37leading,knownExt37middle,knownExt37order,knownExt38leading,knownExt38middle,knownExt38order,knownExt39leading,knownExt39middle,knownExt39order,knownExt40leading,knownExt40middle,knownExt40order,knownH0leading,knownH0middle,knownH0order,knownH1leading,knownH1middle,knownH1order,knownH2leading,knownH2middle,knownH2order,knownH3leading,knownH3middle,knownH3order,knownH4leading,knownH4middle,knownH4order,knownH5leading,knownH5middle,knownH5order,knownH6leading,knownH6middle,knownH6order,knownH7leading,knownH7middle,knownH7order,knownH8leading,knownH8middle,knownH8order,knownH9leading,knownH9middle,knownH9order,knownH10leading,knownH10middle,knownH10order,knownH11leading,knownH11middle,knownH11order,knownH12leading,knownH12middle,knownH12order,knownH13leading,knownH13middle,knownH13order,knownH14leading,knownH14middle,knownH14order,knownH15leading,knownH15middle,knownH15order,knownH16leading,knownH16middle,knownH16order,knownH17leading,knownH17middle,knownH17order,knownH18leading,knownH18middle,knownH18order,knownH19leading,knownH19middle,knownH19order,knownH20leading,knownH20middle,knownH20order,knownH21leading,knownH21middle,knownH21order,knownH22leading,knownH22middle,knownH22order,knownH23leading,knownH23middle,knownH23order,knownH24leading,knownH24middle,knownH24order,knownH25leading,knownH25middle,knownH25order,knownH26leading,knownH26middle,knownH26order,knownH27leading,knownH27middle,knownH27order,knownH28leading,knownH28middle,knownH28order,knownH29leading,knownH29middle,knownH29order,knownH30leading,knownH30middle,knownH30order,knownH31leading,knownH31middle,knownH31order,knownH32leading,knownH32middle,knownH32order,knownH33leading,knownH33middle,knownH33order,knownH34leading,knownH34middle,knownH34order,knownH35leading,knownH35middle,knownH35order,knownT0leading,knownT0middle,knownT0order,knownT1leading,knownT1middle,knownT1order,knownT2leading,knownT2middle,knownT2order,knownT3leading,knownT3middle,knownT3order,knownT4leading,knownT4middle,knownT4order,knownT5leading,knownT5middle,knownT5order,knownT6leading,knownT6middle,knownT6order,knownT7leading,knownT7middle,knownT7order,knownT8leading,knownT8middle,knownT8order,knownT9leading,knownT9middle,knownT9order,knownT10leading,knownT10middle,knownT10order,knownT11leading,knownT11middle,knownT11order,knownT12leading,knownT12middle,knownT12order,knownT13leading,knownT13middle,knownT13order,knownT14leading,knownT14middle,knownT14order,knownT15leading,knownT15middle,knownT15order,knownT16leading,knownT16middle,knownT16order,knownT17leading,knownT17middle,knownT17order,knownT18leading,knownT18middle,knownT18order,knownT19leading,knownT19middle,knownT19order,knownT20leading,knownT20middle,knownT20order,knownT21leading,knownT21middle,knownT21order,knownT22leading,knownT22middle,knownT22order,knownT23leading,knownT23middle,knownT23order,knownT24leading,knownT24middle,knownT24order,knownT25leading,knownT25middle,knownT25order,knownT26leading,knownT26middle,knownT26order,knownT27leading,knownT27middle,knownT27order,knownT28leading,knownT28middle,knownT28order,knownT29leading,knownT29middle,knownT29order,knownT30leading,knownT30middle,knownT30order,knownT31leading,knownT31middle,knownT31order,knownT32leading,knownT32middle,knownT32order,knownT33leading,knownT33middle,knownT33order,knownT34leading,knownT34middle,knownT34order,knownT35leading,knownT35middle,knownT35order,knownT36leading,knownT36middle,knownT36order,knownT37leading,knownT37middle,knownT37order,knownT38leading,knownT38middle,knownT38order,knownB0leading,knownB0middle,knownB0order,knownB1leading,knownB1middle,knownB1order,knownB2leading,knownB2middle,knownB2order,knownB3leading,knownB3middle,knownB3order,knownB4leading,knownB4middle,knownB4order,knownB5leading,knownB5middle,knownB5order,knownB6leading,knownB6middle,knownB6order,knownB7leading,knownB7middle,knownB7order,knownB8leading,knownB8middle,knownB8order,knownB9leading,knownB9middle,knownB9order,knownB10leading,knownB10middle,knownB10order,knownB11leading,knownB11middle,knownB11order,knownB12leading,knownB12middle,knownB12order,knownB13leading,knownB13middle,knownB13order,knownB14leading,knownB14middle,knownB14order,knownB15leading,knownB15middle,knownB15order,knownB16leading,knownB16middle,knownB16order,knownB17leading,knownB17middle,knownB17order,knownB18leading,knownB18middle,knownB18order,knownB19leading,knownB19middle,knownB19order,knownB20leading,knownB20middle,knownB20order,knownB21leading,knownB21middle,knownB21order,knownB22leading,knownB22middle,knownB22order,knownB23leading,knownB23middle,knownB23order,knownB24leading,knownB24middle,knownB24order,knownB25leading,knownB25middle,knownB25order,knownB26leading,knownB26middle,knownB26order,knownB27leading,knownB27middle,knownB27order,knownB28leading,knownB28middle,knownB28order,knownB29leading,knownB29middle,knownB29order,knownB30leading,knownB30middle,knownB30order,knownB31leading,knownB31middle,knownB31order,knownB32leading,knownB32middle,knownB32order,knownB33leading,knownB33middle,knownB33order,knownB34leading,knownB34middle,knownB34order,knownB35leading,knownB35middle,knownB35order,knownB36leading,knownB36middle,knownB36order,knownB37leading,knownB37middle,knownB37order,j0PaletteSourceorder0,j0PaletteSourceorder1,j0PaletteSourceorder2,j0PaletteSourceorder3,j0PaletteSourceorder4,j0PaletteSourceorder5,j0PaletteSourceorder6,j0PaletteSourceorder7,j0PaletteSourceorder8,j0PaletteSourceorder9,j0PaletteSourceorder10,j0PaletteSourceorder11,j0PaletteSourceorder12,j0PaletteSourceorder13,j0PaletteSourceorder14,j0PaletteSourceorder15,j0PaletteSourceorder16,j0PaletteSourceorder17,j0PaletteSourceorder18,j0PaletteSourceorder19,j0PaletteSourceorder20,j0PaletteSourceorder21,j0PaletteSourceorder22,j0PaletteSourceorder23,j0PaletteSourceorder24,j0PaletteSourceorder25,j0PaletteSourceorder26,j0PaletteSourceorder27,j0PaletteSourceorder28,j0PaletteSourceorder29,j0PaletteSourceorder30,j0PaletteSourceorder31] at budget
  try simp only [ordinalExt,ordinalH,ordinalT,ordinalB] at budget
  norm_num [AggregateWeights.measure,nodeShift,PositiveLedger.evenOrder,positiveRootBucketAt] at budget
  push_cast at budget
  linarith only [budget]
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint2

end Merged_BetaKernelPositiveModel2Wide124

-- merged module BetaKernelPositiveModel2Wide237
section Merged_BetaKernelPositiveModel2Wide237
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint2
open BetaKernelPositiveModel2Rows
open scoped Classical BigOperators
set_option maxHeartbeats 8500000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

private theorem semanticWide237 (x : ℕ→ℚ) (one : x 0=1) (h : ((((8 : ℚ) * (x 14)) + ((8 : ℚ) * (x 15)) + ((8 : ℚ) * (x 16)) + ((8 : ℚ) * (x 17)) + ((8 : ℚ) * (x 18)) + ((8 : ℚ) * (x 19)) + ((8 : ℚ) * (x 20)) + ((8 : ℚ) * (x 21)) + ((8 : ℚ) * (x 22)) + ((8 : ℚ) * (x 23)) + ((8 : ℚ) * (x 24)) + ((8 : ℚ) * (x 25)) + ((8 : ℚ) * (x 26)) + ((8 : ℚ) * (x 27)) + ((8 : ℚ) * (x 28)) + ((8 : ℚ) * (x 29)) + ((8 : ℚ) * (x 30)) + ((8 : ℚ) * (x 31)) + ((8 : ℚ) * (x 32)) + ((8 : ℚ) * (x 33)) + ((8 : ℚ) * (x 34)) + ((8 : ℚ) * (x 35)) + ((8 : ℚ) * (x 36)) + ((8 : ℚ) * (x 37)) + ((8 : ℚ) * (x 38)) + ((8 : ℚ) * (x 39)) + ((8 : ℚ) * (x 40)) + ((8 : ℚ) * (x 41)) + ((8 : ℚ) * (x 42)) + ((8 : ℚ) * (x 43)) + ((8 : ℚ) * (x 44)) + ((8 : ℚ) * (x 45)) + ((8 : ℚ) * (x 46)) + ((8 : ℚ) * (x 47)) + ((8 : ℚ) * (x 48)) + ((8 : ℚ) * (x 49)) + ((8 : ℚ) * (x 50)) + ((8 : ℚ) * (x 51)) + ((8 : ℚ) * (x 52)) + ((8 : ℚ) * (x 53)) + ((8 : ℚ) * (x 54)) + (x 55) + (x 61) + (x 67) + (x 73) + (x 79) + (x 85) + (x 91) + (x 97) + (x 103) + ((8 : ℚ) * (x 145)) + ((8 : ℚ) * (x 146)) + ((8 : ℚ) * (x 147)) + ((8 : ℚ) * (x 148)) + ((8 : ℚ) * (x 149)) + ((8 : ℚ) * (x 150)) + ((8 : ℚ) * (x 151)) + ((8 : ℚ) * (x 152)) + ((8 : ℚ) * (x 153)) + ((8 : ℚ) * (x 154)) + ((8 : ℚ) * (x 155)) + ((8 : ℚ) * (x 156)) + ((8 : ℚ) * (x 157)) + ((8 : ℚ) * (x 158)) + ((8 : ℚ) * (x 159)) + ((8 : ℚ) * (x 160)) + ((8 : ℚ) * (x 161)) + ((8 : ℚ) * (x 162)) + ((8 : ℚ) * (x 163)) + ((8 : ℚ) * (x 164)) + ((8 : ℚ) * (x 165)) + ((8 : ℚ) * (x 166)) + ((8 : ℚ) * (x 167)) + ((8 : ℚ) * (x 168)) + ((8 : ℚ) * (x 169)) + ((8 : ℚ) * (x 170)) + ((8 : ℚ) * (x 171)) + ((8 : ℚ) * (x 172)) + ((8 : ℚ) * (x 173)) + ((8 : ℚ) * (x 174)) + ((8 : ℚ) * (x 175)) + ((8 : ℚ) * (x 176)) + ((8 : ℚ) * (x 177)) + ((8 : ℚ) * (x 178)) + ((8 : ℚ) * (x 179)) + ((8 : ℚ) * (x 180)) + (x 182) + (x 188) + (x 194) + (x 200) + (x 206) + (x 212) + (x 218) + (x 224) + (x 230) + (x 236) + (x 242) + (x 248) + (x 254) + (x 260) + (x 266) + (x 272) + (x 278) + (x 284) + (x 290) + (x 296) + (x 302) + ((8 : ℚ) * (x 333)) + ((8 : ℚ) * (x 334)) + ((8 : ℚ) * (x 335)) + ((8 : ℚ) * (x 336)) + ((8 : ℚ) * (x 337)) + ((8 : ℚ) * (x 338)) + ((8 : ℚ) * (x 339)) + ((8 : ℚ) * (x 340)) + ((8 : ℚ) * (x 341)) + ((8 : ℚ) * (x 342)) + ((8 : ℚ) * (x 343)) + ((8 : ℚ) * (x 344)) + ((8 : ℚ) * (x 345)) + ((8 : ℚ) * (x 346)) + ((8 : ℚ) * (x 347)) + ((8 : ℚ) * (x 348)) + ((8 : ℚ) * (x 349)) + ((8 : ℚ) * (x 350)) + ((8 : ℚ) * (x 351)) + ((8 : ℚ) * (x 352)) + ((8 : ℚ) * (x 353)) + ((8 : ℚ) * (x 354)) + ((8 : ℚ) * (x 355)) + ((8 : ℚ) * (x 356)) + ((8 : ℚ) * (x 357)) + ((8 : ℚ) * (x 358)) + ((8 : ℚ) * (x 359)) + ((8 : ℚ) * (x 360)) + ((8 : ℚ) * (x 361)) + ((8 : ℚ) * (x 362)) + ((8 : ℚ) * (x 363)) + ((8 : ℚ) * (x 364)) + ((8 : ℚ) * (x 365)) + ((8 : ℚ) * (x 366)) + ((8 : ℚ) * (x 367)) + ((8 : ℚ) * (x 368)) + ((8 : ℚ) * (x 369)) + ((8 : ℚ) * (x 370)) + ((8 : ℚ) * (x 371)) + (x 373) + (x 379) + (x 385) + (x 391) + (x 397) + (x 403) + (x 409) + (x 415) + (x 421) + (x 427) + (x 433) + (x 439) + (x 445) + (x 451) + (x 457) + (x 463) + (x 469) + (x 475) + (x 481) + (x 487) + (x 493) + ((8 : ℚ) * (x 526)) + ((8 : ℚ) * (x 527)) + ((8 : ℚ) * (x 528)) + ((8 : ℚ) * (x 529)) + ((8 : ℚ) * (x 530)) + ((8 : ℚ) * (x 531)) + ((8 : ℚ) * (x 532)) + ((8 : ℚ) * (x 533)) + ((8 : ℚ) * (x 534)) + ((8 : ℚ) * (x 535)) + ((8 : ℚ) * (x 536)) + ((8 : ℚ) * (x 537)) + ((8 : ℚ) * (x 538)) + ((8 : ℚ) * (x 539)) + ((8 : ℚ) * (x 540)) + ((8 : ℚ) * (x 541)) + ((8 : ℚ) * (x 542)) + ((8 : ℚ) * (x 543)) + ((8 : ℚ) * (x 544)) + ((8 : ℚ) * (x 545)) + ((8 : ℚ) * (x 546)) + ((8 : ℚ) * (x 547)) + ((8 : ℚ) * (x 548)) + ((8 : ℚ) * (x 549)) + ((8 : ℚ) * (x 550)) + ((8 : ℚ) * (x 551)) + ((8 : ℚ) * (x 552)) + ((8 : ℚ) * (x 553)) + ((8 : ℚ) * (x 554)) + ((8 : ℚ) * (x 555)) + ((8 : ℚ) * (x 556)) + ((8 : ℚ) * (x 557)) + ((8 : ℚ) * (x 558)) + ((8 : ℚ) * (x 559)) + ((8 : ℚ) * (x 560)) + ((8 : ℚ) * (x 561)) + ((8 : ℚ) * (x 562)) + ((8 : ℚ) * (x 563)) + (x 565) + (x 571) + (x 577) + (x 583) + (x 589) + (x 595) + (x 601) + (x 607) + (x 613) + (x 619) + (x 625) + (x 631) + (x 637) + (x 643) + (x 649) + (x 655) + (x 661) + (x 667) + (x 673) + (x 679) + (x 685)) = ((262144 : ℚ) + (x 4)))) :
    positiveBeta2.Holds x 237 := by
  change r237.Holds x
  norm_num [r237,Row.Holds,Form.eval,one]
  linarith only [h]

theorem packedWide237 {v : Fin 4} (P : PackedInput v) (hm : v=2) (table : Fin 49→ℚ)
    (budget : ((packedExteriorFold P (fun _ => 8) ⟨0,1,0,0,0⟩+packedOriginalFold P (fun _ => 8) ⟨0,1,0,0,0⟩ : ℤ):ℚ)=262144+P.scalar 4) : positiveBeta2.Holds (packedPoint P hm table) 237 := by
  subst v
  apply semanticWide237 (packedPoint P rfl table) (Table.overlay_zero Table.positiveBeta2.tableSlot table (packedBase P rfl))
  change ((((8 : ℚ) * (packedPoint P rfl table 14)) + ((8 : ℚ) * (packedPoint P rfl table 15)) + ((8 : ℚ) * (packedPoint P rfl table 16)) + ((8 : ℚ) * (packedPoint P rfl table 17)) + ((8 : ℚ) * (packedPoint P rfl table 18)) + ((8 : ℚ) * (packedPoint P rfl table 19)) + ((8 : ℚ) * (packedPoint P rfl table 20)) + ((8 : ℚ) * (packedPoint P rfl table 21)) + ((8 : ℚ) * (packedPoint P rfl table 22)) + ((8 : ℚ) * (packedPoint P rfl table 23)) + ((8 : ℚ) * (packedPoint P rfl table 24)) + ((8 : ℚ) * (packedPoint P rfl table 25)) + ((8 : ℚ) * (packedPoint P rfl table 26)) + ((8 : ℚ) * (packedPoint P rfl table 27)) + ((8 : ℚ) * (packedPoint P rfl table 28)) + ((8 : ℚ) * (packedPoint P rfl table 29)) + ((8 : ℚ) * (packedPoint P rfl table 30)) + ((8 : ℚ) * (packedPoint P rfl table 31)) + ((8 : ℚ) * (packedPoint P rfl table 32)) + ((8 : ℚ) * (packedPoint P rfl table 33)) + ((8 : ℚ) * (packedPoint P rfl table 34)) + ((8 : ℚ) * (packedPoint P rfl table 35)) + ((8 : ℚ) * (packedPoint P rfl table 36)) + ((8 : ℚ) * (packedPoint P rfl table 37)) + ((8 : ℚ) * (packedPoint P rfl table 38)) + ((8 : ℚ) * (packedPoint P rfl table 39)) + ((8 : ℚ) * (packedPoint P rfl table 40)) + ((8 : ℚ) * (packedPoint P rfl table 41)) + ((8 : ℚ) * (packedPoint P rfl table 42)) + ((8 : ℚ) * (packedPoint P rfl table 43)) + ((8 : ℚ) * (packedPoint P rfl table 44)) + ((8 : ℚ) * (packedPoint P rfl table 45)) + ((8 : ℚ) * (packedPoint P rfl table 46)) + ((8 : ℚ) * (packedPoint P rfl table 47)) + ((8 : ℚ) * (packedPoint P rfl table 48)) + ((8 : ℚ) * (packedPoint P rfl table 49)) + ((8 : ℚ) * (packedPoint P rfl table 50)) + ((8 : ℚ) * (packedPoint P rfl table 51)) + ((8 : ℚ) * (packedPoint P rfl table 52)) + ((8 : ℚ) * (packedPoint P rfl table 53)) + ((8 : ℚ) * (packedPoint P rfl table 54)) + (packedPoint P rfl table 55) + (packedPoint P rfl table 61) + (packedPoint P rfl table 67) + (packedPoint P rfl table 73) + (packedPoint P rfl table 79) + (packedPoint P rfl table 85) + (packedPoint P rfl table 91) + (packedPoint P rfl table 97) + (packedPoint P rfl table 103) + ((8 : ℚ) * (packedPoint P rfl table 145)) + ((8 : ℚ) * (packedPoint P rfl table 146)) + ((8 : ℚ) * (packedPoint P rfl table 147)) + ((8 : ℚ) * (packedPoint P rfl table 148)) + ((8 : ℚ) * (packedPoint P rfl table 149)) + ((8 : ℚ) * (packedPoint P rfl table 150)) + ((8 : ℚ) * (packedPoint P rfl table 151)) + ((8 : ℚ) * (packedPoint P rfl table 152)) + ((8 : ℚ) * (packedPoint P rfl table 153)) + ((8 : ℚ) * (packedPoint P rfl table 154)) + ((8 : ℚ) * (packedPoint P rfl table 155)) + ((8 : ℚ) * (packedPoint P rfl table 156)) + ((8 : ℚ) * (packedPoint P rfl table 157)) + ((8 : ℚ) * (packedPoint P rfl table 158)) + ((8 : ℚ) * (packedPoint P rfl table 159)) + ((8 : ℚ) * (packedPoint P rfl table 160)) + ((8 : ℚ) * (packedPoint P rfl table 161)) + ((8 : ℚ) * (packedPoint P rfl table 162)) + ((8 : ℚ) * (packedPoint P rfl table 163)) + ((8 : ℚ) * (packedPoint P rfl table 164)) + ((8 : ℚ) * (packedPoint P rfl table 165)) + ((8 : ℚ) * (packedPoint P rfl table 166)) + ((8 : ℚ) * (packedPoint P rfl table 167)) + ((8 : ℚ) * (packedPoint P rfl table 168)) + ((8 : ℚ) * (packedPoint P rfl table 169)) + ((8 : ℚ) * (packedPoint P rfl table 170)) + ((8 : ℚ) * (packedPoint P rfl table 171)) + ((8 : ℚ) * (packedPoint P rfl table 172)) + ((8 : ℚ) * (packedPoint P rfl table 173)) + ((8 : ℚ) * (packedPoint P rfl table 174)) + ((8 : ℚ) * (packedPoint P rfl table 175)) + ((8 : ℚ) * (packedPoint P rfl table 176)) + ((8 : ℚ) * (packedPoint P rfl table 177)) + ((8 : ℚ) * (packedPoint P rfl table 178)) + ((8 : ℚ) * (packedPoint P rfl table 179)) + ((8 : ℚ) * (packedPoint P rfl table 180)) + (packedPoint P rfl table 182) + (packedPoint P rfl table 188) + (packedPoint P rfl table 194) + (packedPoint P rfl table 200) + (packedPoint P rfl table 206) + (packedPoint P rfl table 212) + (packedPoint P rfl table 218) + (packedPoint P rfl table 224) + (packedPoint P rfl table 230) + (packedPoint P rfl table 236) + (packedPoint P rfl table 242) + (packedPoint P rfl table 248) + (packedPoint P rfl table 254) + (packedPoint P rfl table 260) + (packedPoint P rfl table 266) + (packedPoint P rfl table 272) + (packedPoint P rfl table 278) + (packedPoint P rfl table 284) + (packedPoint P rfl table 290) + (packedPoint P rfl table 296) + (packedPoint P rfl table 302) + ((8 : ℚ) * (packedPoint P rfl table 333)) + ((8 : ℚ) * (packedPoint P rfl table 334)) + ((8 : ℚ) * (packedPoint P rfl table 335)) + ((8 : ℚ) * (packedPoint P rfl table 336)) + ((8 : ℚ) * (packedPoint P rfl table 337)) + ((8 : ℚ) * (packedPoint P rfl table 338)) + ((8 : ℚ) * (packedPoint P rfl table 339)) + ((8 : ℚ) * (packedPoint P rfl table 340)) + ((8 : ℚ) * (packedPoint P rfl table 341)) + ((8 : ℚ) * (packedPoint P rfl table 342)) + ((8 : ℚ) * (packedPoint P rfl table 343)) + ((8 : ℚ) * (packedPoint P rfl table 344)) + ((8 : ℚ) * (packedPoint P rfl table 345)) + ((8 : ℚ) * (packedPoint P rfl table 346)) + ((8 : ℚ) * (packedPoint P rfl table 347)) + ((8 : ℚ) * (packedPoint P rfl table 348)) + ((8 : ℚ) * (packedPoint P rfl table 349)) + ((8 : ℚ) * (packedPoint P rfl table 350)) + ((8 : ℚ) * (packedPoint P rfl table 351)) + ((8 : ℚ) * (packedPoint P rfl table 352)) + ((8 : ℚ) * (packedPoint P rfl table 353)) + ((8 : ℚ) * (packedPoint P rfl table 354)) + ((8 : ℚ) * (packedPoint P rfl table 355)) + ((8 : ℚ) * (packedPoint P rfl table 356)) + ((8 : ℚ) * (packedPoint P rfl table 357)) + ((8 : ℚ) * (packedPoint P rfl table 358)) + ((8 : ℚ) * (packedPoint P rfl table 359)) + ((8 : ℚ) * (packedPoint P rfl table 360)) + ((8 : ℚ) * (packedPoint P rfl table 361)) + ((8 : ℚ) * (packedPoint P rfl table 362)) + ((8 : ℚ) * (packedPoint P rfl table 363)) + ((8 : ℚ) * (packedPoint P rfl table 364)) + ((8 : ℚ) * (packedPoint P rfl table 365)) + ((8 : ℚ) * (packedPoint P rfl table 366)) + ((8 : ℚ) * (packedPoint P rfl table 367)) + ((8 : ℚ) * (packedPoint P rfl table 368)) + ((8 : ℚ) * (packedPoint P rfl table 369)) + ((8 : ℚ) * (packedPoint P rfl table 370)) + ((8 : ℚ) * (packedPoint P rfl table 371)) + (packedPoint P rfl table 373) + (packedPoint P rfl table 379) + (packedPoint P rfl table 385) + (packedPoint P rfl table 391) + (packedPoint P rfl table 397) + (packedPoint P rfl table 403) + (packedPoint P rfl table 409) + (packedPoint P rfl table 415) + (packedPoint P rfl table 421) + (packedPoint P rfl table 427) + (packedPoint P rfl table 433) + (packedPoint P rfl table 439) + (packedPoint P rfl table 445) + (packedPoint P rfl table 451) + (packedPoint P rfl table 457) + (packedPoint P rfl table 463) + (packedPoint P rfl table 469) + (packedPoint P rfl table 475) + (packedPoint P rfl table 481) + (packedPoint P rfl table 487) + (packedPoint P rfl table 493) + ((8 : ℚ) * (packedPoint P rfl table 526)) + ((8 : ℚ) * (packedPoint P rfl table 527)) + ((8 : ℚ) * (packedPoint P rfl table 528)) + ((8 : ℚ) * (packedPoint P rfl table 529)) + ((8 : ℚ) * (packedPoint P rfl table 530)) + ((8 : ℚ) * (packedPoint P rfl table 531)) + ((8 : ℚ) * (packedPoint P rfl table 532)) + ((8 : ℚ) * (packedPoint P rfl table 533)) + ((8 : ℚ) * (packedPoint P rfl table 534)) + ((8 : ℚ) * (packedPoint P rfl table 535)) + ((8 : ℚ) * (packedPoint P rfl table 536)) + ((8 : ℚ) * (packedPoint P rfl table 537)) + ((8 : ℚ) * (packedPoint P rfl table 538)) + ((8 : ℚ) * (packedPoint P rfl table 539)) + ((8 : ℚ) * (packedPoint P rfl table 540)) + ((8 : ℚ) * (packedPoint P rfl table 541)) + ((8 : ℚ) * (packedPoint P rfl table 542)) + ((8 : ℚ) * (packedPoint P rfl table 543)) + ((8 : ℚ) * (packedPoint P rfl table 544)) + ((8 : ℚ) * (packedPoint P rfl table 545)) + ((8 : ℚ) * (packedPoint P rfl table 546)) + ((8 : ℚ) * (packedPoint P rfl table 547)) + ((8 : ℚ) * (packedPoint P rfl table 548)) + ((8 : ℚ) * (packedPoint P rfl table 549)) + ((8 : ℚ) * (packedPoint P rfl table 550)) + ((8 : ℚ) * (packedPoint P rfl table 551)) + ((8 : ℚ) * (packedPoint P rfl table 552)) + ((8 : ℚ) * (packedPoint P rfl table 553)) + ((8 : ℚ) * (packedPoint P rfl table 554)) + ((8 : ℚ) * (packedPoint P rfl table 555)) + ((8 : ℚ) * (packedPoint P rfl table 556)) + ((8 : ℚ) * (packedPoint P rfl table 557)) + ((8 : ℚ) * (packedPoint P rfl table 558)) + ((8 : ℚ) * (packedPoint P rfl table 559)) + ((8 : ℚ) * (packedPoint P rfl table 560)) + ((8 : ℚ) * (packedPoint P rfl table 561)) + ((8 : ℚ) * (packedPoint P rfl table 562)) + ((8 : ℚ) * (packedPoint P rfl table 563)) + (packedPoint P rfl table 565) + (packedPoint P rfl table 571) + (packedPoint P rfl table 577) + (packedPoint P rfl table 583) + (packedPoint P rfl table 589) + (packedPoint P rfl table 595) + (packedPoint P rfl table 601) + (packedPoint P rfl table 607) + (packedPoint P rfl table 613) + (packedPoint P rfl table 619) + (packedPoint P rfl table 625) + (packedPoint P rfl table 631) + (packedPoint P rfl table 637) + (packedPoint P rfl table 643) + (packedPoint P rfl table 649) + (packedPoint P rfl table 655) + (packedPoint P rfl table 661) + (packedPoint P rfl table 667) + (packedPoint P rfl table 673) + (packedPoint P rfl table 679) + (packedPoint P rfl table 685)) = ((262144 : ℚ) + (packedPoint P rfl table 4)))
  have at526 : packedPoint P rfl table 526=(P.nodeColumn .B ⟨0,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=526 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (526:ℕ)≠0),dite_eq_right none]
    rfl
  have at527 : packedPoint P rfl table 527=(P.nodeColumn .B ⟨1,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=527 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (527:ℕ)≠0),dite_eq_right none]
    rfl
  have at536 : packedPoint P rfl table 536=(P.nodeColumn .B ⟨10,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=536 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (536:ℕ)≠0),dite_eq_right none]
    rfl
  have at537 : packedPoint P rfl table 537=(P.nodeColumn .B ⟨11,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=537 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (537:ℕ)≠0),dite_eq_right none]
    rfl
  have at538 : packedPoint P rfl table 538=(P.nodeColumn .B ⟨12,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=538 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (538:ℕ)≠0),dite_eq_right none]
    rfl
  have at539 : packedPoint P rfl table 539=(P.nodeColumn .B ⟨13,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=539 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (539:ℕ)≠0),dite_eq_right none]
    rfl
  have at540 : packedPoint P rfl table 540=(P.nodeColumn .B ⟨14,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=540 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (540:ℕ)≠0),dite_eq_right none]
    rfl
  have at541 : packedPoint P rfl table 541=(P.nodeColumn .B ⟨15,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=541 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (541:ℕ)≠0),dite_eq_right none]
    rfl
  have at542 : packedPoint P rfl table 542=(P.nodeColumn .B ⟨16,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=542 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (542:ℕ)≠0),dite_eq_right none]
    rfl
  have at543 : packedPoint P rfl table 543=(P.nodeColumn .B ⟨17,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=543 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (543:ℕ)≠0),dite_eq_right none]
    rfl
  have at544 : packedPoint P rfl table 544=(P.nodeColumn .B ⟨18,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=544 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (544:ℕ)≠0),dite_eq_right none]
    rfl
  have at545 : packedPoint P rfl table 545=(P.nodeColumn .B ⟨19,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=545 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (545:ℕ)≠0),dite_eq_right none]
    rfl
  have at528 : packedPoint P rfl table 528=(P.nodeColumn .B ⟨2,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=528 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (528:ℕ)≠0),dite_eq_right none]
    rfl
  have at546 : packedPoint P rfl table 546=(P.nodeColumn .B ⟨20,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=546 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (546:ℕ)≠0),dite_eq_right none]
    rfl
  have at547 : packedPoint P rfl table 547=(P.nodeColumn .B ⟨21,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=547 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (547:ℕ)≠0),dite_eq_right none]
    rfl
  have at548 : packedPoint P rfl table 548=(P.nodeColumn .B ⟨22,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=548 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (548:ℕ)≠0),dite_eq_right none]
    rfl
  have at549 : packedPoint P rfl table 549=(P.nodeColumn .B ⟨23,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=549 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (549:ℕ)≠0),dite_eq_right none]
    rfl
  have at550 : packedPoint P rfl table 550=(P.nodeColumn .B ⟨24,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=550 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (550:ℕ)≠0),dite_eq_right none]
    rfl
  have at551 : packedPoint P rfl table 551=(P.nodeColumn .B ⟨25,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=551 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (551:ℕ)≠0),dite_eq_right none]
    rfl
  have at552 : packedPoint P rfl table 552=(P.nodeColumn .B ⟨26,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=552 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (552:ℕ)≠0),dite_eq_right none]
    rfl
  have at553 : packedPoint P rfl table 553=(P.nodeColumn .B ⟨27,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=553 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (553:ℕ)≠0),dite_eq_right none]
    rfl
  have at554 : packedPoint P rfl table 554=(P.nodeColumn .B ⟨28,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=554 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (554:ℕ)≠0),dite_eq_right none]
    rfl
  have at555 : packedPoint P rfl table 555=(P.nodeColumn .B ⟨29,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=555 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (555:ℕ)≠0),dite_eq_right none]
    rfl
  have at529 : packedPoint P rfl table 529=(P.nodeColumn .B ⟨3,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=529 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (529:ℕ)≠0),dite_eq_right none]
    rfl
  have at556 : packedPoint P rfl table 556=(P.nodeColumn .B ⟨30,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=556 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (556:ℕ)≠0),dite_eq_right none]
    rfl
  have at557 : packedPoint P rfl table 557=(P.nodeColumn .B ⟨31,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=557 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (557:ℕ)≠0),dite_eq_right none]
    rfl
  have at558 : packedPoint P rfl table 558=(P.nodeColumn .B ⟨32,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=558 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (558:ℕ)≠0),dite_eq_right none]
    rfl
  have at559 : packedPoint P rfl table 559=(P.nodeColumn .B ⟨33,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=559 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (559:ℕ)≠0),dite_eq_right none]
    rfl
  have at560 : packedPoint P rfl table 560=(P.nodeColumn .B ⟨34,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=560 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (560:ℕ)≠0),dite_eq_right none]
    rfl
  have at561 : packedPoint P rfl table 561=(P.nodeColumn .B ⟨35,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=561 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (561:ℕ)≠0),dite_eq_right none]
    rfl
  have at562 : packedPoint P rfl table 562=(P.nodeColumn .B ⟨36,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=562 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (562:ℕ)≠0),dite_eq_right none]
    rfl
  have at563 : packedPoint P rfl table 563=(P.nodeColumn .B ⟨37,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=563 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (563:ℕ)≠0),dite_eq_right none]
    rfl
  have at530 : packedPoint P rfl table 530=(P.nodeColumn .B ⟨4,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=530 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (530:ℕ)≠0),dite_eq_right none]
    rfl
  have at531 : packedPoint P rfl table 531=(P.nodeColumn .B ⟨5,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=531 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (531:ℕ)≠0),dite_eq_right none]
    rfl
  have at532 : packedPoint P rfl table 532=(P.nodeColumn .B ⟨6,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=532 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (532:ℕ)≠0),dite_eq_right none]
    rfl
  have at533 : packedPoint P rfl table 533=(P.nodeColumn .B ⟨7,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=533 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (533:ℕ)≠0),dite_eq_right none]
    rfl
  have at534 : packedPoint P rfl table 534=(P.nodeColumn .B ⟨8,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=534 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (534:ℕ)≠0),dite_eq_right none]
    rfl
  have at535 : packedPoint P rfl table 535=(P.nodeColumn .B ⟨9,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=535 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (535:ℕ)≠0),dite_eq_right none]
    rfl
  have at145 : packedPoint P rfl table 145=(P.nodeColumn .H ⟨0,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=145 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (145:ℕ)≠0),dite_eq_right none]
    rfl
  have at146 : packedPoint P rfl table 146=(P.nodeColumn .H ⟨1,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=146 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (146:ℕ)≠0),dite_eq_right none]
    rfl
  have at155 : packedPoint P rfl table 155=(P.nodeColumn .H ⟨10,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=155 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (155:ℕ)≠0),dite_eq_right none]
    rfl
  have at156 : packedPoint P rfl table 156=(P.nodeColumn .H ⟨11,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=156 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (156:ℕ)≠0),dite_eq_right none]
    rfl
  have at157 : packedPoint P rfl table 157=(P.nodeColumn .H ⟨12,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=157 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (157:ℕ)≠0),dite_eq_right none]
    rfl
  have at158 : packedPoint P rfl table 158=(P.nodeColumn .H ⟨13,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=158 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (158:ℕ)≠0),dite_eq_right none]
    rfl
  have at159 : packedPoint P rfl table 159=(P.nodeColumn .H ⟨14,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=159 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (159:ℕ)≠0),dite_eq_right none]
    rfl
  have at160 : packedPoint P rfl table 160=(P.nodeColumn .H ⟨15,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=160 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (160:ℕ)≠0),dite_eq_right none]
    rfl
  have at161 : packedPoint P rfl table 161=(P.nodeColumn .H ⟨16,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=161 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (161:ℕ)≠0),dite_eq_right none]
    rfl
  have at162 : packedPoint P rfl table 162=(P.nodeColumn .H ⟨17,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=162 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (162:ℕ)≠0),dite_eq_right none]
    rfl
  have at163 : packedPoint P rfl table 163=(P.nodeColumn .H ⟨18,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=163 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (163:ℕ)≠0),dite_eq_right none]
    rfl
  have at164 : packedPoint P rfl table 164=(P.nodeColumn .H ⟨19,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=164 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (164:ℕ)≠0),dite_eq_right none]
    rfl
  have at147 : packedPoint P rfl table 147=(P.nodeColumn .H ⟨2,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=147 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (147:ℕ)≠0),dite_eq_right none]
    rfl
  have at165 : packedPoint P rfl table 165=(P.nodeColumn .H ⟨20,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=165 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (165:ℕ)≠0),dite_eq_right none]
    rfl
  have at166 : packedPoint P rfl table 166=(P.nodeColumn .H ⟨21,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=166 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (166:ℕ)≠0),dite_eq_right none]
    rfl
  have at167 : packedPoint P rfl table 167=(P.nodeColumn .H ⟨22,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=167 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (167:ℕ)≠0),dite_eq_right none]
    rfl
  have at168 : packedPoint P rfl table 168=(P.nodeColumn .H ⟨23,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=168 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (168:ℕ)≠0),dite_eq_right none]
    rfl
  have at169 : packedPoint P rfl table 169=(P.nodeColumn .H ⟨24,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=169 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (169:ℕ)≠0),dite_eq_right none]
    rfl
  have at170 : packedPoint P rfl table 170=(P.nodeColumn .H ⟨25,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=170 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (170:ℕ)≠0),dite_eq_right none]
    rfl
  have at171 : packedPoint P rfl table 171=(P.nodeColumn .H ⟨26,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=171 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (171:ℕ)≠0),dite_eq_right none]
    rfl
  have at172 : packedPoint P rfl table 172=(P.nodeColumn .H ⟨27,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=172 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (172:ℕ)≠0),dite_eq_right none]
    rfl
  have at173 : packedPoint P rfl table 173=(P.nodeColumn .H ⟨28,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=173 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (173:ℕ)≠0),dite_eq_right none]
    rfl
  have at174 : packedPoint P rfl table 174=(P.nodeColumn .H ⟨29,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=174 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (174:ℕ)≠0),dite_eq_right none]
    rfl
  have at148 : packedPoint P rfl table 148=(P.nodeColumn .H ⟨3,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=148 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (148:ℕ)≠0),dite_eq_right none]
    rfl
  have at175 : packedPoint P rfl table 175=(P.nodeColumn .H ⟨30,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=175 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (175:ℕ)≠0),dite_eq_right none]
    rfl
  have at176 : packedPoint P rfl table 176=(P.nodeColumn .H ⟨31,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=176 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (176:ℕ)≠0),dite_eq_right none]
    rfl
  have at177 : packedPoint P rfl table 177=(P.nodeColumn .H ⟨32,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=177 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (177:ℕ)≠0),dite_eq_right none]
    rfl
  have at178 : packedPoint P rfl table 178=(P.nodeColumn .H ⟨33,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=178 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (178:ℕ)≠0),dite_eq_right none]
    rfl
  have at179 : packedPoint P rfl table 179=(P.nodeColumn .H ⟨34,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=179 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (179:ℕ)≠0),dite_eq_right none]
    rfl
  have at180 : packedPoint P rfl table 180=(P.nodeColumn .H ⟨35,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=180 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (180:ℕ)≠0),dite_eq_right none]
    rfl
  have at149 : packedPoint P rfl table 149=(P.nodeColumn .H ⟨4,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=149 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (149:ℕ)≠0),dite_eq_right none]
    rfl
  have at150 : packedPoint P rfl table 150=(P.nodeColumn .H ⟨5,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=150 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (150:ℕ)≠0),dite_eq_right none]
    rfl
  have at151 : packedPoint P rfl table 151=(P.nodeColumn .H ⟨6,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=151 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (151:ℕ)≠0),dite_eq_right none]
    rfl
  have at152 : packedPoint P rfl table 152=(P.nodeColumn .H ⟨7,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=152 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (152:ℕ)≠0),dite_eq_right none]
    rfl
  have at153 : packedPoint P rfl table 153=(P.nodeColumn .H ⟨8,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=153 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (153:ℕ)≠0),dite_eq_right none]
    rfl
  have at154 : packedPoint P rfl table 154=(P.nodeColumn .H ⟨9,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=154 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (154:ℕ)≠0),dite_eq_right none]
    rfl
  have at333 : packedPoint P rfl table 333=(P.nodeColumn .T ⟨0,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=333 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (333:ℕ)≠0),dite_eq_right none]
    rfl
  have at334 : packedPoint P rfl table 334=(P.nodeColumn .T ⟨1,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=334 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (334:ℕ)≠0),dite_eq_right none]
    rfl
  have at343 : packedPoint P rfl table 343=(P.nodeColumn .T ⟨10,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=343 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (343:ℕ)≠0),dite_eq_right none]
    rfl
  have at344 : packedPoint P rfl table 344=(P.nodeColumn .T ⟨11,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=344 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (344:ℕ)≠0),dite_eq_right none]
    rfl
  have at345 : packedPoint P rfl table 345=(P.nodeColumn .T ⟨12,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=345 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (345:ℕ)≠0),dite_eq_right none]
    rfl
  have at346 : packedPoint P rfl table 346=(P.nodeColumn .T ⟨13,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=346 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (346:ℕ)≠0),dite_eq_right none]
    rfl
  have at347 : packedPoint P rfl table 347=(P.nodeColumn .T ⟨14,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=347 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (347:ℕ)≠0),dite_eq_right none]
    rfl
  have at348 : packedPoint P rfl table 348=(P.nodeColumn .T ⟨15,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=348 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (348:ℕ)≠0),dite_eq_right none]
    rfl
  have at349 : packedPoint P rfl table 349=(P.nodeColumn .T ⟨16,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=349 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (349:ℕ)≠0),dite_eq_right none]
    rfl
  have at350 : packedPoint P rfl table 350=(P.nodeColumn .T ⟨17,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=350 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (350:ℕ)≠0),dite_eq_right none]
    rfl
  have at351 : packedPoint P rfl table 351=(P.nodeColumn .T ⟨18,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=351 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (351:ℕ)≠0),dite_eq_right none]
    rfl
  have at352 : packedPoint P rfl table 352=(P.nodeColumn .T ⟨19,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=352 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (352:ℕ)≠0),dite_eq_right none]
    rfl
  have at335 : packedPoint P rfl table 335=(P.nodeColumn .T ⟨2,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=335 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (335:ℕ)≠0),dite_eq_right none]
    rfl
  have at353 : packedPoint P rfl table 353=(P.nodeColumn .T ⟨20,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=353 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (353:ℕ)≠0),dite_eq_right none]
    rfl
  have at354 : packedPoint P rfl table 354=(P.nodeColumn .T ⟨21,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=354 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (354:ℕ)≠0),dite_eq_right none]
    rfl
  have at355 : packedPoint P rfl table 355=(P.nodeColumn .T ⟨22,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=355 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (355:ℕ)≠0),dite_eq_right none]
    rfl
  have at356 : packedPoint P rfl table 356=(P.nodeColumn .T ⟨23,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=356 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (356:ℕ)≠0),dite_eq_right none]
    rfl
  have at357 : packedPoint P rfl table 357=(P.nodeColumn .T ⟨24,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=357 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (357:ℕ)≠0),dite_eq_right none]
    rfl
  have at358 : packedPoint P rfl table 358=(P.nodeColumn .T ⟨25,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=358 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (358:ℕ)≠0),dite_eq_right none]
    rfl
  have at359 : packedPoint P rfl table 359=(P.nodeColumn .T ⟨26,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=359 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (359:ℕ)≠0),dite_eq_right none]
    rfl
  have at360 : packedPoint P rfl table 360=(P.nodeColumn .T ⟨27,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=360 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (360:ℕ)≠0),dite_eq_right none]
    rfl
  have at361 : packedPoint P rfl table 361=(P.nodeColumn .T ⟨28,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=361 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (361:ℕ)≠0),dite_eq_right none]
    rfl
  have at362 : packedPoint P rfl table 362=(P.nodeColumn .T ⟨29,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=362 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (362:ℕ)≠0),dite_eq_right none]
    rfl
  have at336 : packedPoint P rfl table 336=(P.nodeColumn .T ⟨3,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=336 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (336:ℕ)≠0),dite_eq_right none]
    rfl
  have at363 : packedPoint P rfl table 363=(P.nodeColumn .T ⟨30,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=363 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (363:ℕ)≠0),dite_eq_right none]
    rfl
  have at364 : packedPoint P rfl table 364=(P.nodeColumn .T ⟨31,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=364 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (364:ℕ)≠0),dite_eq_right none]
    rfl
  have at365 : packedPoint P rfl table 365=(P.nodeColumn .T ⟨32,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=365 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (365:ℕ)≠0),dite_eq_right none]
    rfl
  have at366 : packedPoint P rfl table 366=(P.nodeColumn .T ⟨33,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=366 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (366:ℕ)≠0),dite_eq_right none]
    rfl
  have at367 : packedPoint P rfl table 367=(P.nodeColumn .T ⟨34,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=367 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (367:ℕ)≠0),dite_eq_right none]
    rfl
  have at368 : packedPoint P rfl table 368=(P.nodeColumn .T ⟨35,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=368 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (368:ℕ)≠0),dite_eq_right none]
    rfl
  have at369 : packedPoint P rfl table 369=(P.nodeColumn .T ⟨36,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=369 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (369:ℕ)≠0),dite_eq_right none]
    rfl
  have at370 : packedPoint P rfl table 370=(P.nodeColumn .T ⟨37,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=370 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (370:ℕ)≠0),dite_eq_right none]
    rfl
  have at371 : packedPoint P rfl table 371=(P.nodeColumn .T ⟨38,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=371 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (371:ℕ)≠0),dite_eq_right none]
    rfl
  have at337 : packedPoint P rfl table 337=(P.nodeColumn .T ⟨4,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=337 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (337:ℕ)≠0),dite_eq_right none]
    rfl
  have at338 : packedPoint P rfl table 338=(P.nodeColumn .T ⟨5,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=338 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (338:ℕ)≠0),dite_eq_right none]
    rfl
  have at339 : packedPoint P rfl table 339=(P.nodeColumn .T ⟨6,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=339 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (339:ℕ)≠0),dite_eq_right none]
    rfl
  have at340 : packedPoint P rfl table 340=(P.nodeColumn .T ⟨7,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=340 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (340:ℕ)≠0),dite_eq_right none]
    rfl
  have at341 : packedPoint P rfl table 341=(P.nodeColumn .T ⟨8,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=341 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (341:ℕ)≠0),dite_eq_right none]
    rfl
  have at342 : packedPoint P rfl table 342=(P.nodeColumn .T ⟨9,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=342 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (342:ℕ)≠0),dite_eq_right none]
    rfl
  have at14 : packedPoint P rfl table 14=(P.extColumn ⟨0,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=14 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (14:ℕ)≠0),dite_eq_right none]
    rfl
  have at15 : packedPoint P rfl table 15=(P.extColumn ⟨1,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=15 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (15:ℕ)≠0),dite_eq_right none]
    rfl
  have at24 : packedPoint P rfl table 24=(P.extColumn ⟨10,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=24 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (24:ℕ)≠0),dite_eq_right none]
    rfl
  have at25 : packedPoint P rfl table 25=(P.extColumn ⟨11,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=25 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (25:ℕ)≠0),dite_eq_right none]
    rfl
  have at26 : packedPoint P rfl table 26=(P.extColumn ⟨12,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=26 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (26:ℕ)≠0),dite_eq_right none]
    rfl
  have at27 : packedPoint P rfl table 27=(P.extColumn ⟨13,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=27 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (27:ℕ)≠0),dite_eq_right none]
    rfl
  have at28 : packedPoint P rfl table 28=(P.extColumn ⟨14,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=28 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (28:ℕ)≠0),dite_eq_right none]
    rfl
  have at29 : packedPoint P rfl table 29=(P.extColumn ⟨15,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=29 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (29:ℕ)≠0),dite_eq_right none]
    rfl
  have at30 : packedPoint P rfl table 30=(P.extColumn ⟨16,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=30 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (30:ℕ)≠0),dite_eq_right none]
    rfl
  have at31 : packedPoint P rfl table 31=(P.extColumn ⟨17,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=31 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (31:ℕ)≠0),dite_eq_right none]
    rfl
  have at32 : packedPoint P rfl table 32=(P.extColumn ⟨18,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=32 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (32:ℕ)≠0),dite_eq_right none]
    rfl
  have at33 : packedPoint P rfl table 33=(P.extColumn ⟨19,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=33 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (33:ℕ)≠0),dite_eq_right none]
    rfl
  have at16 : packedPoint P rfl table 16=(P.extColumn ⟨2,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=16 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (16:ℕ)≠0),dite_eq_right none]
    rfl
  have at34 : packedPoint P rfl table 34=(P.extColumn ⟨20,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=34 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (34:ℕ)≠0),dite_eq_right none]
    rfl
  have at35 : packedPoint P rfl table 35=(P.extColumn ⟨21,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=35 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (35:ℕ)≠0),dite_eq_right none]
    rfl
  have at36 : packedPoint P rfl table 36=(P.extColumn ⟨22,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=36 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (36:ℕ)≠0),dite_eq_right none]
    rfl
  have at37 : packedPoint P rfl table 37=(P.extColumn ⟨23,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=37 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (37:ℕ)≠0),dite_eq_right none]
    rfl
  have at38 : packedPoint P rfl table 38=(P.extColumn ⟨24,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=38 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (38:ℕ)≠0),dite_eq_right none]
    rfl
  have at39 : packedPoint P rfl table 39=(P.extColumn ⟨25,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=39 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (39:ℕ)≠0),dite_eq_right none]
    rfl
  have at40 : packedPoint P rfl table 40=(P.extColumn ⟨26,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=40 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (40:ℕ)≠0),dite_eq_right none]
    rfl
  have at41 : packedPoint P rfl table 41=(P.extColumn ⟨27,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=41 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (41:ℕ)≠0),dite_eq_right none]
    rfl
  have at42 : packedPoint P rfl table 42=(P.extColumn ⟨28,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=42 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (42:ℕ)≠0),dite_eq_right none]
    rfl
  have at43 : packedPoint P rfl table 43=(P.extColumn ⟨29,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=43 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (43:ℕ)≠0),dite_eq_right none]
    rfl
  have at17 : packedPoint P rfl table 17=(P.extColumn ⟨3,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=17 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (17:ℕ)≠0),dite_eq_right none]
    rfl
  have at44 : packedPoint P rfl table 44=(P.extColumn ⟨30,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=44 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (44:ℕ)≠0),dite_eq_right none]
    rfl
  have at45 : packedPoint P rfl table 45=(P.extColumn ⟨31,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=45 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (45:ℕ)≠0),dite_eq_right none]
    rfl
  have at46 : packedPoint P rfl table 46=(P.extColumn ⟨32,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=46 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (46:ℕ)≠0),dite_eq_right none]
    rfl
  have at47 : packedPoint P rfl table 47=(P.extColumn ⟨33,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=47 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (47:ℕ)≠0),dite_eq_right none]
    rfl
  have at48 : packedPoint P rfl table 48=(P.extColumn ⟨34,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=48 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (48:ℕ)≠0),dite_eq_right none]
    rfl
  have at49 : packedPoint P rfl table 49=(P.extColumn ⟨35,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=49 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (49:ℕ)≠0),dite_eq_right none]
    rfl
  have at50 : packedPoint P rfl table 50=(P.extColumn ⟨36,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=50 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (50:ℕ)≠0),dite_eq_right none]
    rfl
  have at51 : packedPoint P rfl table 51=(P.extColumn ⟨37,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=51 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (51:ℕ)≠0),dite_eq_right none]
    rfl
  have at52 : packedPoint P rfl table 52=(P.extColumn ⟨38,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=52 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (52:ℕ)≠0),dite_eq_right none]
    rfl
  have at53 : packedPoint P rfl table 53=(P.extColumn ⟨39,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=53 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (53:ℕ)≠0),dite_eq_right none]
    rfl
  have at18 : packedPoint P rfl table 18=(P.extColumn ⟨4,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=18 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (18:ℕ)≠0),dite_eq_right none]
    rfl
  have at54 : packedPoint P rfl table 54=(P.extColumn ⟨40,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=54 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (54:ℕ)≠0),dite_eq_right none]
    rfl
  have at19 : packedPoint P rfl table 19=(P.extColumn ⟨5,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=19 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (19:ℕ)≠0),dite_eq_right none]
    rfl
  have at20 : packedPoint P rfl table 20=(P.extColumn ⟨6,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=20 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (20:ℕ)≠0),dite_eq_right none]
    rfl
  have at21 : packedPoint P rfl table 21=(P.extColumn ⟨7,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=21 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (21:ℕ)≠0),dite_eq_right none]
    rfl
  have at22 : packedPoint P rfl table 22=(P.extColumn ⟨8,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=22 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (22:ℕ)≠0),dite_eq_right none]
    rfl
  have at23 : packedPoint P rfl table 23=(P.extColumn ⟨9,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=23 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (23:ℕ)≠0),dite_eq_right none]
    rfl
  have at4 : packedPoint P rfl table 4=P.scalar 4 := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=4 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (4:ℕ)≠0),dite_eq_right none]
    rfl
  have at595 : packedPoint P rfl table 595=((P.originalBucket .largeOrder 2 1).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=595 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (595:ℕ)≠0),dite_eq_right none]
    rfl
  have at589 : packedPoint P rfl table 589=((P.originalBucket .highPole 2 1).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=589 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (589:ℕ)≠0),dite_eq_right none]
    rfl
  have at583 : packedPoint P rfl table 583=((P.originalBucket .remainder 2 1).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=583 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (583:ℕ)≠0),dite_eq_right none]
    rfl
  have at613 : packedPoint P rfl table 613=((P.originalBucket .largeOrder 2 2).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=613 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (613:ℕ)≠0),dite_eq_right none]
    rfl
  have at607 : packedPoint P rfl table 607=((P.originalBucket .highPole 2 2).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=607 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (607:ℕ)≠0),dite_eq_right none]
    rfl
  have at601 : packedPoint P rfl table 601=((P.originalBucket .remainder 2 2).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=601 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (601:ℕ)≠0),dite_eq_right none]
    rfl
  have at631 : packedPoint P rfl table 631=((P.originalBucket .largeOrder 2 3).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=631 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (631:ℕ)≠0),dite_eq_right none]
    rfl
  have at625 : packedPoint P rfl table 625=((P.originalBucket .highPole 2 3).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=625 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (625:ℕ)≠0),dite_eq_right none]
    rfl
  have at619 : packedPoint P rfl table 619=((P.originalBucket .remainder 2 3).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=619 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (619:ℕ)≠0),dite_eq_right none]
    rfl
  have at649 : packedPoint P rfl table 649=((P.originalBucket .largeOrder 2 4).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=649 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (649:ℕ)≠0),dite_eq_right none]
    rfl
  have at643 : packedPoint P rfl table 643=((P.originalBucket .highPole 2 4).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=643 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (643:ℕ)≠0),dite_eq_right none]
    rfl
  have at637 : packedPoint P rfl table 637=((P.originalBucket .remainder 2 4).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=637 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (637:ℕ)≠0),dite_eq_right none]
    rfl
  have at667 : packedPoint P rfl table 667=((P.originalBucket .largeOrder 2 5).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=667 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (667:ℕ)≠0),dite_eq_right none]
    rfl
  have at661 : packedPoint P rfl table 661=((P.originalBucket .highPole 2 5).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=661 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (661:ℕ)≠0),dite_eq_right none]
    rfl
  have at655 : packedPoint P rfl table 655=((P.originalBucket .remainder 2 5).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=655 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (655:ℕ)≠0),dite_eq_right none]
    rfl
  have at685 : packedPoint P rfl table 685=((P.originalBucket .largeOrder 2 6).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=685 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (685:ℕ)≠0),dite_eq_right none]
    rfl
  have at679 : packedPoint P rfl table 679=((P.originalBucket .highPole 2 6).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=679 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (679:ℕ)≠0),dite_eq_right none]
    rfl
  have at673 : packedPoint P rfl table 673=((P.originalBucket .remainder 2 6).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=673 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (673:ℕ)≠0),dite_eq_right none]
    rfl
  have at577 : packedPoint P rfl table 577=((P.originalBucket .largeOrder 2 0).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=577 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (577:ℕ)≠0),dite_eq_right none]
    rfl
  have at571 : packedPoint P rfl table 571=((P.originalBucket .highPole 2 0).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=571 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (571:ℕ)≠0),dite_eq_right none]
    rfl
  have at565 : packedPoint P rfl table 565=((P.originalBucket .remainder 2 0).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=565 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (565:ℕ)≠0),dite_eq_right none]
    rfl
  have at212 : packedPoint P rfl table 212=((P.originalBucket .largeOrder 0 1).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=212 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (212:ℕ)≠0),dite_eq_right none]
    rfl
  have at206 : packedPoint P rfl table 206=((P.originalBucket .highPole 0 1).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=206 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (206:ℕ)≠0),dite_eq_right none]
    rfl
  have at200 : packedPoint P rfl table 200=((P.originalBucket .remainder 0 1).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=200 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (200:ℕ)≠0),dite_eq_right none]
    rfl
  have at230 : packedPoint P rfl table 230=((P.originalBucket .largeOrder 0 2).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=230 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (230:ℕ)≠0),dite_eq_right none]
    rfl
  have at224 : packedPoint P rfl table 224=((P.originalBucket .highPole 0 2).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=224 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (224:ℕ)≠0),dite_eq_right none]
    rfl
  have at218 : packedPoint P rfl table 218=((P.originalBucket .remainder 0 2).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=218 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (218:ℕ)≠0),dite_eq_right none]
    rfl
  have at194 : packedPoint P rfl table 194=((P.originalBucket .largeOrder 0 0).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=194 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (194:ℕ)≠0),dite_eq_right none]
    rfl
  have at188 : packedPoint P rfl table 188=((P.originalBucket .highPole 0 0).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=188 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (188:ℕ)≠0),dite_eq_right none]
    rfl
  have at182 : packedPoint P rfl table 182=((P.originalBucket .remainder 0 0).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=182 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (182:ℕ)≠0),dite_eq_right none]
    rfl
  have at248 : packedPoint P rfl table 248=((P.originalBucket .largeOrder 0 3).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=248 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (248:ℕ)≠0),dite_eq_right none]
    rfl
  have at242 : packedPoint P rfl table 242=((P.originalBucket .highPole 0 3).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=242 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (242:ℕ)≠0),dite_eq_right none]
    rfl
  have at236 : packedPoint P rfl table 236=((P.originalBucket .remainder 0 3).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=236 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (236:ℕ)≠0),dite_eq_right none]
    rfl
  have at266 : packedPoint P rfl table 266=((P.originalBucket .largeOrder 0 4).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=266 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (266:ℕ)≠0),dite_eq_right none]
    rfl
  have at260 : packedPoint P rfl table 260=((P.originalBucket .highPole 0 4).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=260 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (260:ℕ)≠0),dite_eq_right none]
    rfl
  have at254 : packedPoint P rfl table 254=((P.originalBucket .remainder 0 4).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=254 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (254:ℕ)≠0),dite_eq_right none]
    rfl
  have at284 : packedPoint P rfl table 284=((P.originalBucket .largeOrder 0 5).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=284 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (284:ℕ)≠0),dite_eq_right none]
    rfl
  have at278 : packedPoint P rfl table 278=((P.originalBucket .highPole 0 5).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=278 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (278:ℕ)≠0),dite_eq_right none]
    rfl
  have at272 : packedPoint P rfl table 272=((P.originalBucket .remainder 0 5).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=272 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (272:ℕ)≠0),dite_eq_right none]
    rfl
  have at302 : packedPoint P rfl table 302=((P.originalBucket .largeOrder 0 6).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=302 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (302:ℕ)≠0),dite_eq_right none]
    rfl
  have at296 : packedPoint P rfl table 296=((P.originalBucket .highPole 0 6).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=296 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (296:ℕ)≠0),dite_eq_right none]
    rfl
  have at290 : packedPoint P rfl table 290=((P.originalBucket .remainder 0 6).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=290 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (290:ℕ)≠0),dite_eq_right none]
    rfl
  have at403 : packedPoint P rfl table 403=((P.originalBucket .largeOrder 1 1).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=403 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (403:ℕ)≠0),dite_eq_right none]
    rfl
  have at397 : packedPoint P rfl table 397=((P.originalBucket .highPole 1 1).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=397 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (397:ℕ)≠0),dite_eq_right none]
    rfl
  have at391 : packedPoint P rfl table 391=((P.originalBucket .remainder 1 1).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=391 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (391:ℕ)≠0),dite_eq_right none]
    rfl
  have at421 : packedPoint P rfl table 421=((P.originalBucket .largeOrder 1 2).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=421 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (421:ℕ)≠0),dite_eq_right none]
    rfl
  have at415 : packedPoint P rfl table 415=((P.originalBucket .highPole 1 2).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=415 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (415:ℕ)≠0),dite_eq_right none]
    rfl
  have at409 : packedPoint P rfl table 409=((P.originalBucket .remainder 1 2).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=409 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (409:ℕ)≠0),dite_eq_right none]
    rfl
  have at385 : packedPoint P rfl table 385=((P.originalBucket .largeOrder 1 0).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=385 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (385:ℕ)≠0),dite_eq_right none]
    rfl
  have at379 : packedPoint P rfl table 379=((P.originalBucket .highPole 1 0).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=379 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (379:ℕ)≠0),dite_eq_right none]
    rfl
  have at373 : packedPoint P rfl table 373=((P.originalBucket .remainder 1 0).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=373 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (373:ℕ)≠0),dite_eq_right none]
    rfl
  have at439 : packedPoint P rfl table 439=((P.originalBucket .largeOrder 1 3).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=439 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (439:ℕ)≠0),dite_eq_right none]
    rfl
  have at433 : packedPoint P rfl table 433=((P.originalBucket .highPole 1 3).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=433 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (433:ℕ)≠0),dite_eq_right none]
    rfl
  have at427 : packedPoint P rfl table 427=((P.originalBucket .remainder 1 3).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=427 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (427:ℕ)≠0),dite_eq_right none]
    rfl
  have at457 : packedPoint P rfl table 457=((P.originalBucket .largeOrder 1 4).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=457 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (457:ℕ)≠0),dite_eq_right none]
    rfl
  have at451 : packedPoint P rfl table 451=((P.originalBucket .highPole 1 4).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=451 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (451:ℕ)≠0),dite_eq_right none]
    rfl
  have at445 : packedPoint P rfl table 445=((P.originalBucket .remainder 1 4).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=445 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (445:ℕ)≠0),dite_eq_right none]
    rfl
  have at475 : packedPoint P rfl table 475=((P.originalBucket .largeOrder 1 5).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=475 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (475:ℕ)≠0),dite_eq_right none]
    rfl
  have at469 : packedPoint P rfl table 469=((P.originalBucket .highPole 1 5).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=469 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (469:ℕ)≠0),dite_eq_right none]
    rfl
  have at463 : packedPoint P rfl table 463=((P.originalBucket .remainder 1 5).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=463 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (463:ℕ)≠0),dite_eq_right none]
    rfl
  have at493 : packedPoint P rfl table 493=((P.originalBucket .largeOrder 1 6).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=493 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (493:ℕ)≠0),dite_eq_right none]
    rfl
  have at487 : packedPoint P rfl table 487=((P.originalBucket .highPole 1 6).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=487 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (487:ℕ)≠0),dite_eq_right none]
    rfl
  have at481 : packedPoint P rfl table 481=((P.originalBucket .remainder 1 6).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=481 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (481:ℕ)≠0),dite_eq_right none]
    rfl
  have at67 : packedPoint P rfl table 67=((P.exteriorBucket .largeOrder 0).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=67 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (67:ℕ)≠0),dite_eq_right none]
    rfl
  have at85 : packedPoint P rfl table 85=((P.exteriorBucket .largeOrder 1).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=85 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (85:ℕ)≠0),dite_eq_right none]
    rfl
  have at103 : packedPoint P rfl table 103=((P.exteriorBucket .largeOrder 2).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=103 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (103:ℕ)≠0),dite_eq_right none]
    rfl
  have at61 : packedPoint P rfl table 61=((P.exteriorBucket .highPole 0).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=61 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (61:ℕ)≠0),dite_eq_right none]
    rfl
  have at79 : packedPoint P rfl table 79=((P.exteriorBucket .highPole 1).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=79 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (79:ℕ)≠0),dite_eq_right none]
    rfl
  have at97 : packedPoint P rfl table 97=((P.exteriorBucket .highPole 2).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=97 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (97:ℕ)≠0),dite_eq_right none]
    rfl
  have at55 : packedPoint P rfl table 55=((P.exteriorBucket .remainder 0).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=55 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (55:ℕ)≠0),dite_eq_right none]
    rfl
  have at73 : packedPoint P rfl table 73=((P.exteriorBucket .remainder 1).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=73 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (73:ℕ)≠0),dite_eq_right none]
    rfl
  have at91 : packedPoint P rfl table 91=((P.exteriorBucket .remainder 2).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=91 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (91:ℕ)≠0),dite_eq_right none]
    rfl
  simp only [at526,at527,at536,at537,at538,at539,at540,at541,at542,at543,at544,at545,at528,at546,at547,at548,at549,at550,at551,at552,at553,at554,at555,at529,at556,at557,at558,at559,at560,at561,at562,at563,at530,at531,at532,at533,at534,at535,at145,at146,at155,at156,at157,at158,at159,at160,at161,at162,at163,at164,at147,at165,at166,at167,at168,at169,at170,at171,at172,at173,at174,at148,at175,at176,at177,at178,at179,at180,at149,at150,at151,at152,at153,at154,at333,at334,at343,at344,at345,at346,at347,at348,at349,at350,at351,at352,at335,at353,at354,at355,at356,at357,at358,at359,at360,at361,at362,at336,at363,at364,at365,at366,at367,at368,at369,at370,at371,at337,at338,at339,at340,at341,at342,at14,at15,at24,at25,at26,at27,at28,at29,at30,at31,at32,at33,at16,at34,at35,at36,at37,at38,at39,at40,at41,at42,at43,at17,at44,at45,at46,at47,at48,at49,at50,at51,at52,at53,at18,at54,at19,at20,at21,at22,at23,at4,at595,at589,at583,at613,at607,at601,at631,at625,at619,at649,at643,at637,at667,at661,at655,at685,at679,at673,at577,at571,at565,at212,at206,at200,at230,at224,at218,at194,at188,at182,at248,at242,at236,at266,at260,at254,at284,at278,at272,at302,at296,at290,at403,at397,at391,at421,at415,at409,at385,at379,at373,at439,at433,at427,at457,at451,at445,at475,at469,at463,at493,at487,at481,at67,at85,at103,at61,at79,at97,at55,at73,at91]
  simp only [packedExcess,packedOriginalCost,packedOriginalCount,packedExteriorFold,packedOriginalFold,
    packedPoleLeading,packedPoleR,packedPoleEven,packedEligibleHigh] at budget
  rw [sumOriginalKinds P (fun _ => 8)] at budget
  try simp only [Fin.sum_univ_three,
    show nodeKindOfIndex (0 : Fin 3) = .H by rfl,
    show nodeKindOfIndex (1 : Fin 3) = .T by rfl,
    show nodeKindOfIndex (2 : Fin 3) = .B by rfl,
    Fin.val_zero,Fin.val_one,Fin.val_two] at budget
  try rw [sum_nodePalette] at budget
  try simp only [sumOrdinalExt] at budget
  try simp only [sumOrdinalH] at budget
  try simp only [sumOrdinalT] at budget
  try simp only [sumOrdinalB] at budget
  try simp only [sum_fin3,sum_fin7,sum_fin32,sum_fin66,finiteSum36,finiteSum38,finiteSum39,finiteSum41] at budget
  try simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at budget
  try rw [asNumeral66_65] at budget
  try rw [asNumeral66_64] at budget
  try rw [asNumeral66_63] at budget
  try rw [asNumeral66_62] at budget
  try rw [asNumeral66_61] at budget
  try rw [asNumeral66_60] at budget
  try rw [asNumeral66_59] at budget
  try rw [asNumeral66_58] at budget
  try rw [asNumeral66_57] at budget
  try rw [asNumeral66_56] at budget
  try rw [asNumeral66_55] at budget
  try rw [asNumeral66_54] at budget
  try rw [asNumeral66_53] at budget
  try rw [asNumeral66_52] at budget
  try rw [asNumeral66_51] at budget
  try rw [asNumeral66_50] at budget
  try rw [asNumeral66_49] at budget
  try rw [asNumeral66_48] at budget
  try rw [asNumeral66_47] at budget
  try rw [asNumeral66_46] at budget
  try rw [asNumeral66_45] at budget
  try rw [asNumeral66_44] at budget
  try rw [asNumeral66_43] at budget
  try rw [asNumeral66_42] at budget
  try rw [asNumeral66_41] at budget
  try rw [asNumeral41_40] at budget
  try rw [asNumeral66_40] at budget
  try rw [asNumeral41_39] at budget
  try rw [asNumeral66_39] at budget
  try rw [asNumeral39_38] at budget
  try rw [asNumeral41_38] at budget
  try rw [asNumeral66_38] at budget
  try rw [asNumeral38_37] at budget
  try rw [asNumeral39_37] at budget
  try rw [asNumeral41_37] at budget
  try rw [asNumeral66_37] at budget
  try rw [asNumeral38_36] at budget
  try rw [asNumeral39_36] at budget
  try rw [asNumeral41_36] at budget
  try rw [asNumeral66_36] at budget
  try rw [asNumeral36_35] at budget
  try rw [asNumeral38_35] at budget
  try rw [asNumeral39_35] at budget
  try rw [asNumeral41_35] at budget
  try rw [asNumeral66_35] at budget
  try rw [asNumeral36_34] at budget
  try rw [asNumeral38_34] at budget
  try rw [asNumeral39_34] at budget
  try rw [asNumeral41_34] at budget
  try rw [asNumeral66_34] at budget
  try rw [asNumeral36_33] at budget
  try rw [asNumeral38_33] at budget
  try rw [asNumeral39_33] at budget
  try rw [asNumeral41_33] at budget
  try rw [asNumeral66_33] at budget
  try rw [asNumeral36_32] at budget
  try rw [asNumeral38_32] at budget
  try rw [asNumeral39_32] at budget
  try rw [asNumeral41_32] at budget
  try rw [asNumeral66_32] at budget
  try rw [asNumeral32_31] at budget
  try rw [asNumeral36_31] at budget
  try rw [asNumeral38_31] at budget
  try rw [asNumeral39_31] at budget
  try rw [asNumeral41_31] at budget
  try rw [asNumeral66_31] at budget
  try rw [asNumeral32_30] at budget
  try rw [asNumeral36_30] at budget
  try rw [asNumeral38_30] at budget
  try rw [asNumeral39_30] at budget
  try rw [asNumeral41_30] at budget
  try rw [asNumeral66_30] at budget
  try rw [asNumeral32_29] at budget
  try rw [asNumeral36_29] at budget
  try rw [asNumeral38_29] at budget
  try rw [asNumeral39_29] at budget
  try rw [asNumeral41_29] at budget
  try rw [asNumeral66_29] at budget
  try rw [asNumeral32_28] at budget
  try rw [asNumeral36_28] at budget
  try rw [asNumeral38_28] at budget
  try rw [asNumeral39_28] at budget
  try rw [asNumeral41_28] at budget
  try rw [asNumeral66_28] at budget
  try rw [asNumeral32_27] at budget
  try rw [asNumeral36_27] at budget
  try rw [asNumeral38_27] at budget
  try rw [asNumeral39_27] at budget
  try rw [asNumeral41_27] at budget
  try rw [asNumeral66_27] at budget
  try rw [asNumeral32_26] at budget
  try rw [asNumeral36_26] at budget
  try rw [asNumeral38_26] at budget
  try rw [asNumeral39_26] at budget
  try rw [asNumeral41_26] at budget
  try rw [asNumeral66_26] at budget
  try rw [asNumeral32_25] at budget
  try rw [asNumeral36_25] at budget
  try rw [asNumeral38_25] at budget
  try rw [asNumeral39_25] at budget
  try rw [asNumeral41_25] at budget
  try rw [asNumeral66_25] at budget
  try rw [asNumeral32_24] at budget
  try rw [asNumeral36_24] at budget
  try rw [asNumeral38_24] at budget
  try rw [asNumeral39_24] at budget
  try rw [asNumeral41_24] at budget
  try rw [asNumeral66_24] at budget
  try rw [asNumeral32_23] at budget
  try rw [asNumeral36_23] at budget
  try rw [asNumeral38_23] at budget
  try rw [asNumeral39_23] at budget
  try rw [asNumeral41_23] at budget
  try rw [asNumeral66_23] at budget
  try rw [asNumeral32_22] at budget
  try rw [asNumeral36_22] at budget
  try rw [asNumeral38_22] at budget
  try rw [asNumeral39_22] at budget
  try rw [asNumeral41_22] at budget
  try rw [asNumeral66_22] at budget
  try rw [asNumeral32_21] at budget
  try rw [asNumeral36_21] at budget
  try rw [asNumeral38_21] at budget
  try rw [asNumeral39_21] at budget
  try rw [asNumeral41_21] at budget
  try rw [asNumeral66_21] at budget
  try rw [asNumeral32_20] at budget
  try rw [asNumeral36_20] at budget
  try rw [asNumeral38_20] at budget
  try rw [asNumeral39_20] at budget
  try rw [asNumeral41_20] at budget
  try rw [asNumeral66_20] at budget
  try rw [asNumeral32_19] at budget
  try rw [asNumeral36_19] at budget
  try rw [asNumeral38_19] at budget
  try rw [asNumeral39_19] at budget
  try rw [asNumeral41_19] at budget
  try rw [asNumeral66_19] at budget
  try rw [asNumeral32_18] at budget
  try rw [asNumeral36_18] at budget
  try rw [asNumeral38_18] at budget
  try rw [asNumeral39_18] at budget
  try rw [asNumeral41_18] at budget
  try rw [asNumeral66_18] at budget
  try rw [asNumeral32_17] at budget
  try rw [asNumeral36_17] at budget
  try rw [asNumeral38_17] at budget
  try rw [asNumeral39_17] at budget
  try rw [asNumeral41_17] at budget
  try rw [asNumeral66_17] at budget
  try rw [asNumeral32_16] at budget
  try rw [asNumeral36_16] at budget
  try rw [asNumeral38_16] at budget
  try rw [asNumeral39_16] at budget
  try rw [asNumeral41_16] at budget
  try rw [asNumeral66_16] at budget
  try rw [asNumeral32_15] at budget
  try rw [asNumeral36_15] at budget
  try rw [asNumeral38_15] at budget
  try rw [asNumeral39_15] at budget
  try rw [asNumeral41_15] at budget
  try rw [asNumeral66_15] at budget
  try rw [asNumeral32_14] at budget
  try rw [asNumeral36_14] at budget
  try rw [asNumeral38_14] at budget
  try rw [asNumeral39_14] at budget
  try rw [asNumeral41_14] at budget
  try rw [asNumeral66_14] at budget
  try rw [asNumeral32_13] at budget
  try rw [asNumeral36_13] at budget
  try rw [asNumeral38_13] at budget
  try rw [asNumeral39_13] at budget
  try rw [asNumeral41_13] at budget
  try rw [asNumeral66_13] at budget
  try rw [asNumeral32_12] at budget
  try rw [asNumeral36_12] at budget
  try rw [asNumeral38_12] at budget
  try rw [asNumeral39_12] at budget
  try rw [asNumeral41_12] at budget
  try rw [asNumeral66_12] at budget
  try rw [asNumeral32_11] at budget
  try rw [asNumeral36_11] at budget
  try rw [asNumeral38_11] at budget
  try rw [asNumeral39_11] at budget
  try rw [asNumeral41_11] at budget
  try rw [asNumeral66_11] at budget
  try rw [asNumeral32_10] at budget
  try rw [asNumeral36_10] at budget
  try rw [asNumeral38_10] at budget
  try rw [asNumeral39_10] at budget
  try rw [asNumeral41_10] at budget
  try rw [asNumeral66_10] at budget
  try rw [asNumeral32_9] at budget
  try rw [asNumeral36_9] at budget
  try rw [asNumeral38_9] at budget
  try rw [asNumeral39_9] at budget
  try rw [asNumeral41_9] at budget
  try rw [asNumeral66_9] at budget
  try rw [asNumeral32_8] at budget
  try rw [asNumeral36_8] at budget
  try rw [asNumeral38_8] at budget
  try rw [asNumeral39_8] at budget
  try rw [asNumeral41_8] at budget
  try rw [asNumeral66_8] at budget
  try rw [asNumeral32_7] at budget
  try rw [asNumeral36_7] at budget
  try rw [asNumeral38_7] at budget
  try rw [asNumeral39_7] at budget
  try rw [asNumeral41_7] at budget
  try rw [asNumeral66_7] at budget
  try rw [asNumeral7_6] at budget
  try rw [asNumeral32_6] at budget
  try rw [asNumeral36_6] at budget
  try rw [asNumeral38_6] at budget
  try rw [asNumeral39_6] at budget
  try rw [asNumeral41_6] at budget
  try rw [asNumeral66_6] at budget
  try rw [asNumeral7_5] at budget
  try rw [asNumeral32_5] at budget
  try rw [asNumeral36_5] at budget
  try rw [asNumeral38_5] at budget
  try rw [asNumeral39_5] at budget
  try rw [asNumeral41_5] at budget
  try rw [asNumeral66_5] at budget
  try rw [asNumeral7_4] at budget
  try rw [asNumeral32_4] at budget
  try rw [asNumeral36_4] at budget
  try rw [asNumeral38_4] at budget
  try rw [asNumeral39_4] at budget
  try rw [asNumeral41_4] at budget
  try rw [asNumeral66_4] at budget
  try rw [asNumeral7_3] at budget
  try rw [asNumeral32_3] at budget
  try rw [asNumeral36_3] at budget
  try rw [asNumeral38_3] at budget
  try rw [asNumeral39_3] at budget
  try rw [asNumeral41_3] at budget
  try rw [asNumeral66_3] at budget
  try rw [asNumeral3_2] at budget
  try rw [asNumeral7_2] at budget
  try rw [asNumeral32_2] at budget
  try rw [asNumeral36_2] at budget
  try rw [asNumeral38_2] at budget
  try rw [asNumeral39_2] at budget
  try rw [asNumeral41_2] at budget
  try rw [asNumeral66_2] at budget
  try rw [asNumeral3_1] at budget
  try rw [asNumeral7_1] at budget
  try rw [asNumeral32_1] at budget
  try rw [asNumeral36_1] at budget
  try rw [asNumeral38_1] at budget
  try rw [asNumeral39_1] at budget
  try rw [asNumeral41_1] at budget
  try rw [asNumeral66_1] at budget
  try simp only [knownExt0leading,knownExt0middle,knownExt0order,knownExt1leading,knownExt1middle,knownExt1order,knownExt2leading,knownExt2middle,knownExt2order,knownExt3leading,knownExt3middle,knownExt3order,knownExt4leading,knownExt4middle,knownExt4order,knownExt5leading,knownExt5middle,knownExt5order,knownExt6leading,knownExt6middle,knownExt6order,knownExt7leading,knownExt7middle,knownExt7order,knownExt8leading,knownExt8middle,knownExt8order,knownExt9leading,knownExt9middle,knownExt9order,knownExt10leading,knownExt10middle,knownExt10order,knownExt11leading,knownExt11middle,knownExt11order,knownExt12leading,knownExt12middle,knownExt12order,knownExt13leading,knownExt13middle,knownExt13order,knownExt14leading,knownExt14middle,knownExt14order,knownExt15leading,knownExt15middle,knownExt15order,knownExt16leading,knownExt16middle,knownExt16order,knownExt17leading,knownExt17middle,knownExt17order,knownExt18leading,knownExt18middle,knownExt18order,knownExt19leading,knownExt19middle,knownExt19order,knownExt20leading,knownExt20middle,knownExt20order,knownExt21leading,knownExt21middle,knownExt21order,knownExt22leading,knownExt22middle,knownExt22order,knownExt23leading,knownExt23middle,knownExt23order,knownExt24leading,knownExt24middle,knownExt24order,knownExt25leading,knownExt25middle,knownExt25order,knownExt26leading,knownExt26middle,knownExt26order,knownExt27leading,knownExt27middle,knownExt27order,knownExt28leading,knownExt28middle,knownExt28order,knownExt29leading,knownExt29middle,knownExt29order,knownExt30leading,knownExt30middle,knownExt30order,knownExt31leading,knownExt31middle,knownExt31order,knownExt32leading,knownExt32middle,knownExt32order,knownExt33leading,knownExt33middle,knownExt33order,knownExt34leading,knownExt34middle,knownExt34order,knownExt35leading,knownExt35middle,knownExt35order,knownExt36leading,knownExt36middle,knownExt36order,knownExt37leading,knownExt37middle,knownExt37order,knownExt38leading,knownExt38middle,knownExt38order,knownExt39leading,knownExt39middle,knownExt39order,knownExt40leading,knownExt40middle,knownExt40order,knownH0leading,knownH0middle,knownH0order,knownH1leading,knownH1middle,knownH1order,knownH2leading,knownH2middle,knownH2order,knownH3leading,knownH3middle,knownH3order,knownH4leading,knownH4middle,knownH4order,knownH5leading,knownH5middle,knownH5order,knownH6leading,knownH6middle,knownH6order,knownH7leading,knownH7middle,knownH7order,knownH8leading,knownH8middle,knownH8order,knownH9leading,knownH9middle,knownH9order,knownH10leading,knownH10middle,knownH10order,knownH11leading,knownH11middle,knownH11order,knownH12leading,knownH12middle,knownH12order,knownH13leading,knownH13middle,knownH13order,knownH14leading,knownH14middle,knownH14order,knownH15leading,knownH15middle,knownH15order,knownH16leading,knownH16middle,knownH16order,knownH17leading,knownH17middle,knownH17order,knownH18leading,knownH18middle,knownH18order,knownH19leading,knownH19middle,knownH19order,knownH20leading,knownH20middle,knownH20order,knownH21leading,knownH21middle,knownH21order,knownH22leading,knownH22middle,knownH22order,knownH23leading,knownH23middle,knownH23order,knownH24leading,knownH24middle,knownH24order,knownH25leading,knownH25middle,knownH25order,knownH26leading,knownH26middle,knownH26order,knownH27leading,knownH27middle,knownH27order,knownH28leading,knownH28middle,knownH28order,knownH29leading,knownH29middle,knownH29order,knownH30leading,knownH30middle,knownH30order,knownH31leading,knownH31middle,knownH31order,knownH32leading,knownH32middle,knownH32order,knownH33leading,knownH33middle,knownH33order,knownH34leading,knownH34middle,knownH34order,knownH35leading,knownH35middle,knownH35order,knownT0leading,knownT0middle,knownT0order,knownT1leading,knownT1middle,knownT1order,knownT2leading,knownT2middle,knownT2order,knownT3leading,knownT3middle,knownT3order,knownT4leading,knownT4middle,knownT4order,knownT5leading,knownT5middle,knownT5order,knownT6leading,knownT6middle,knownT6order,knownT7leading,knownT7middle,knownT7order,knownT8leading,knownT8middle,knownT8order,knownT9leading,knownT9middle,knownT9order,knownT10leading,knownT10middle,knownT10order,knownT11leading,knownT11middle,knownT11order,knownT12leading,knownT12middle,knownT12order,knownT13leading,knownT13middle,knownT13order,knownT14leading,knownT14middle,knownT14order,knownT15leading,knownT15middle,knownT15order,knownT16leading,knownT16middle,knownT16order,knownT17leading,knownT17middle,knownT17order,knownT18leading,knownT18middle,knownT18order,knownT19leading,knownT19middle,knownT19order,knownT20leading,knownT20middle,knownT20order,knownT21leading,knownT21middle,knownT21order,knownT22leading,knownT22middle,knownT22order,knownT23leading,knownT23middle,knownT23order,knownT24leading,knownT24middle,knownT24order,knownT25leading,knownT25middle,knownT25order,knownT26leading,knownT26middle,knownT26order,knownT27leading,knownT27middle,knownT27order,knownT28leading,knownT28middle,knownT28order,knownT29leading,knownT29middle,knownT29order,knownT30leading,knownT30middle,knownT30order,knownT31leading,knownT31middle,knownT31order,knownT32leading,knownT32middle,knownT32order,knownT33leading,knownT33middle,knownT33order,knownT34leading,knownT34middle,knownT34order,knownT35leading,knownT35middle,knownT35order,knownT36leading,knownT36middle,knownT36order,knownT37leading,knownT37middle,knownT37order,knownT38leading,knownT38middle,knownT38order,knownB0leading,knownB0middle,knownB0order,knownB1leading,knownB1middle,knownB1order,knownB2leading,knownB2middle,knownB2order,knownB3leading,knownB3middle,knownB3order,knownB4leading,knownB4middle,knownB4order,knownB5leading,knownB5middle,knownB5order,knownB6leading,knownB6middle,knownB6order,knownB7leading,knownB7middle,knownB7order,knownB8leading,knownB8middle,knownB8order,knownB9leading,knownB9middle,knownB9order,knownB10leading,knownB10middle,knownB10order,knownB11leading,knownB11middle,knownB11order,knownB12leading,knownB12middle,knownB12order,knownB13leading,knownB13middle,knownB13order,knownB14leading,knownB14middle,knownB14order,knownB15leading,knownB15middle,knownB15order,knownB16leading,knownB16middle,knownB16order,knownB17leading,knownB17middle,knownB17order,knownB18leading,knownB18middle,knownB18order,knownB19leading,knownB19middle,knownB19order,knownB20leading,knownB20middle,knownB20order,knownB21leading,knownB21middle,knownB21order,knownB22leading,knownB22middle,knownB22order,knownB23leading,knownB23middle,knownB23order,knownB24leading,knownB24middle,knownB24order,knownB25leading,knownB25middle,knownB25order,knownB26leading,knownB26middle,knownB26order,knownB27leading,knownB27middle,knownB27order,knownB28leading,knownB28middle,knownB28order,knownB29leading,knownB29middle,knownB29order,knownB30leading,knownB30middle,knownB30order,knownB31leading,knownB31middle,knownB31order,knownB32leading,knownB32middle,knownB32order,knownB33leading,knownB33middle,knownB33order,knownB34leading,knownB34middle,knownB34order,knownB35leading,knownB35middle,knownB35order,knownB36leading,knownB36middle,knownB36order,knownB37leading,knownB37middle,knownB37order] at budget
  try simp only [ordinalExt,ordinalH,ordinalT,ordinalB] at budget
  norm_num [AggregateWeights.measure,nodeShift,PositiveLedger.evenOrder,positiveRootBucketAt] at budget
  push_cast at budget
  linarith only [budget]
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint2

end Merged_BetaKernelPositiveModel2Wide237
