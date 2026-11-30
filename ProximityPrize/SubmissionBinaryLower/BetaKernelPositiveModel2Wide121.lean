import ProximityPrize.SubmissionBinaryLower.BetaKernelPositiveModel2Wide98
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint2
open BetaKernelPositiveModel2Rows
open scoped Classical BigOperators
set_option maxHeartbeats 8500000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

private theorem semanticWide121 (x : ℕ→ℚ) (one : x 0=1) (h : (((x 526) + (x 527) + (x 528) + (x 529) + (x 530) + (x 531) + (x 532) + (x 533) + (x 534) + (x 535) + (x 536) + (x 537) + (x 538) + (x 539) + (x 540) + (x 541) + (x 542) + (x 543) + (x 544) + (x 545) + (x 546) + (x 547) + (x 548) + (x 549) + (x 550) + (x 551) + (x 552) + (x 553) + (x 554) + (x 555) + (x 556) + (x 557) + (x 558) + (x 559) + (x 560) + (x 561) + (x 562) + (x 563) + (x 564) + (x 570) + (x 576) + (x 582) + (x 588) + (x 594) + (x 600) + (x 606) + (x 612) + (x 618) + (x 624) + (x 630) + (x 636) + (x 642) + (x 648) + (x 654) + (x 660) + (x 666) + (x 672) + (x 678) + (x 684) + (x 690) + (x 691) + (x 692) + (x 693) + (x 694) + (x 695) + (x 696) + (x 697) + (x 698) + (x 699) + (x 700) + (x 701) + (x 702) + (x 703) + (x 704) + (x 705) + (x 706) + (x 707) + (x 708) + (x 709) + (x 710) + (x 711) + (x 715)) ≤ (x 716))) :
    positiveBeta2.Holds x 121 := by
  change r121.Holds x
  norm_num [r121,Row.Holds,Form.eval,one]
  linarith only [h]

theorem packedWide121 {v : Fin 4} (P : PackedInput v) (hm : v=2) (table : Fin 49→ℚ)
    (empty715 : P.scalar 715=0)
    (budget : (packedOriginalCost P 2:ℚ)≤P.scalar 716) : positiveBeta2.Holds (packedPoint P hm table) 121 := by
  subst v
  apply semanticWide121 (packedPoint P rfl table) (Table.overlay_zero Table.positiveBeta2.tableSlot table (packedBase P rfl))
  change (((packedPoint P rfl table 526) + (packedPoint P rfl table 527) + (packedPoint P rfl table 528) + (packedPoint P rfl table 529) + (packedPoint P rfl table 530) + (packedPoint P rfl table 531) + (packedPoint P rfl table 532) + (packedPoint P rfl table 533) + (packedPoint P rfl table 534) + (packedPoint P rfl table 535) + (packedPoint P rfl table 536) + (packedPoint P rfl table 537) + (packedPoint P rfl table 538) + (packedPoint P rfl table 539) + (packedPoint P rfl table 540) + (packedPoint P rfl table 541) + (packedPoint P rfl table 542) + (packedPoint P rfl table 543) + (packedPoint P rfl table 544) + (packedPoint P rfl table 545) + (packedPoint P rfl table 546) + (packedPoint P rfl table 547) + (packedPoint P rfl table 548) + (packedPoint P rfl table 549) + (packedPoint P rfl table 550) + (packedPoint P rfl table 551) + (packedPoint P rfl table 552) + (packedPoint P rfl table 553) + (packedPoint P rfl table 554) + (packedPoint P rfl table 555) + (packedPoint P rfl table 556) + (packedPoint P rfl table 557) + (packedPoint P rfl table 558) + (packedPoint P rfl table 559) + (packedPoint P rfl table 560) + (packedPoint P rfl table 561) + (packedPoint P rfl table 562) + (packedPoint P rfl table 563) + (packedPoint P rfl table 564) + (packedPoint P rfl table 570) + (packedPoint P rfl table 576) + (packedPoint P rfl table 582) + (packedPoint P rfl table 588) + (packedPoint P rfl table 594) + (packedPoint P rfl table 600) + (packedPoint P rfl table 606) + (packedPoint P rfl table 612) + (packedPoint P rfl table 618) + (packedPoint P rfl table 624) + (packedPoint P rfl table 630) + (packedPoint P rfl table 636) + (packedPoint P rfl table 642) + (packedPoint P rfl table 648) + (packedPoint P rfl table 654) + (packedPoint P rfl table 660) + (packedPoint P rfl table 666) + (packedPoint P rfl table 672) + (packedPoint P rfl table 678) + (packedPoint P rfl table 684) + (packedPoint P rfl table 690) + (packedPoint P rfl table 691) + (packedPoint P rfl table 692) + (packedPoint P rfl table 693) + (packedPoint P rfl table 694) + (packedPoint P rfl table 695) + (packedPoint P rfl table 696) + (packedPoint P rfl table 697) + (packedPoint P rfl table 698) + (packedPoint P rfl table 699) + (packedPoint P rfl table 700) + (packedPoint P rfl table 701) + (packedPoint P rfl table 702) + (packedPoint P rfl table 703) + (packedPoint P rfl table 704) + (packedPoint P rfl table 705) + (packedPoint P rfl table 706) + (packedPoint P rfl table 707) + (packedPoint P rfl table 708) + (packedPoint P rfl table 709) + (packedPoint P rfl table 710) + (packedPoint P rfl table 711) + (packedPoint P rfl table 715)) ≤ (packedPoint P rfl table 716))
  have at715 : packedPoint P rfl table 715=P.scalar 715 := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=715 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (715:ℕ)≠0),dite_eq_right none]
    rfl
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
  have at690 : packedPoint P rfl table 690=(P.nodePole (nodePaletteIndex 45) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=690 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (690:ℕ)≠0),dite_eq_right none]
    rfl
  have at691 : packedPoint P rfl table 691=(P.nodePole (nodePaletteIndex 46) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=691 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (691:ℕ)≠0),dite_eq_right none]
    rfl
  have at700 : packedPoint P rfl table 700=(P.nodePole (nodePaletteIndex 55) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=700 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (700:ℕ)≠0),dite_eq_right none]
    rfl
  have at701 : packedPoint P rfl table 701=(P.nodePole (nodePaletteIndex 56) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=701 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (701:ℕ)≠0),dite_eq_right none]
    rfl
  have at702 : packedPoint P rfl table 702=(P.nodePole (nodePaletteIndex 57) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=702 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (702:ℕ)≠0),dite_eq_right none]
    rfl
  have at703 : packedPoint P rfl table 703=(P.nodePole (nodePaletteIndex 58) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=703 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (703:ℕ)≠0),dite_eq_right none]
    rfl
  have at704 : packedPoint P rfl table 704=(P.nodePole (nodePaletteIndex 59) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=704 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (704:ℕ)≠0),dite_eq_right none]
    rfl
  have at705 : packedPoint P rfl table 705=(P.nodePole (nodePaletteIndex 60) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=705 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (705:ℕ)≠0),dite_eq_right none]
    rfl
  have at706 : packedPoint P rfl table 706=(P.nodePole (nodePaletteIndex 61) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=706 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (706:ℕ)≠0),dite_eq_right none]
    rfl
  have at707 : packedPoint P rfl table 707=(P.nodePole (nodePaletteIndex 62) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=707 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (707:ℕ)≠0),dite_eq_right none]
    rfl
  have at708 : packedPoint P rfl table 708=(P.nodePole (nodePaletteIndex 63) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=708 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (708:ℕ)≠0),dite_eq_right none]
    rfl
  have at709 : packedPoint P rfl table 709=(P.nodePole (nodePaletteIndex 64) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=709 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (709:ℕ)≠0),dite_eq_right none]
    rfl
  have at692 : packedPoint P rfl table 692=(P.nodePole (nodePaletteIndex 47) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=692 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (692:ℕ)≠0),dite_eq_right none]
    rfl
  have at710 : packedPoint P rfl table 710=(P.nodePole (nodePaletteIndex 65) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=710 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (710:ℕ)≠0),dite_eq_right none]
    rfl
  have at693 : packedPoint P rfl table 693=(P.nodePole (nodePaletteIndex 48) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=693 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (693:ℕ)≠0),dite_eq_right none]
    rfl
  have at694 : packedPoint P rfl table 694=(P.nodePole (nodePaletteIndex 49) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=694 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (694:ℕ)≠0),dite_eq_right none]
    rfl
  have at695 : packedPoint P rfl table 695=(P.nodePole (nodePaletteIndex 50) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=695 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (695:ℕ)≠0),dite_eq_right none]
    rfl
  have at696 : packedPoint P rfl table 696=(P.nodePole (nodePaletteIndex 51) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=696 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (696:ℕ)≠0),dite_eq_right none]
    rfl
  have at697 : packedPoint P rfl table 697=(P.nodePole (nodePaletteIndex 52) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=697 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (697:ℕ)≠0),dite_eq_right none]
    rfl
  have at698 : packedPoint P rfl table 698=(P.nodePole (nodePaletteIndex 53) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=698 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (698:ℕ)≠0),dite_eq_right none]
    rfl
  have at699 : packedPoint P rfl table 699=(P.nodePole (nodePaletteIndex 54) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=699 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (699:ℕ)≠0),dite_eq_right none]
    rfl
  have at711 : packedPoint P rfl table 711=((P.originalBig 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=711 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (711:ℕ)≠0),dite_eq_right none]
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
  have at716 : packedPoint P rfl table 716=P.scalar 716 := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=716 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (716:ℕ)≠0),dite_eq_right none]
    rfl
  simp only [at715,at526,at527,at536,at537,at538,at539,at540,at541,at542,at543,at544,at545,at528,at546,at547,at548,at549,at550,at551,at552,at553,at554,at555,at529,at556,at557,at558,at559,at560,at561,at562,at563,at530,at531,at532,at533,at534,at535,at690,at691,at700,at701,at702,at703,at704,at705,at706,at707,at708,at709,at692,at710,at693,at694,at695,at696,at697,at698,at699,at711,at594,at588,at582,at612,at606,at600,at630,at624,at618,at648,at642,at636,at666,at660,at654,at684,at678,at672,at576,at570,at564,at716,empty715]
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
  try simp only [knownExt0leading,knownExt0middle,knownExt0order,knownExt1leading,knownExt1middle,knownExt1order,knownExt2leading,knownExt2middle,knownExt2order,knownExt3leading,knownExt3middle,knownExt3order,knownExt4leading,knownExt4middle,knownExt4order,knownExt5leading,knownExt5middle,knownExt5order,knownExt6leading,knownExt6middle,knownExt6order,knownExt7leading,knownExt7middle,knownExt7order,knownExt8leading,knownExt8middle,knownExt8order,knownExt9leading,knownExt9middle,knownExt9order,knownExt10leading,knownExt10middle,knownExt10order,knownExt11leading,knownExt11middle,knownExt11order,knownExt12leading,knownExt12middle,knownExt12order,knownExt13leading,knownExt13middle,knownExt13order,knownExt14leading,knownExt14middle,knownExt14order,knownExt15leading,knownExt15middle,knownExt15order,knownExt16leading,knownExt16middle,knownExt16order,knownExt17leading,knownExt17middle,knownExt17order,knownExt18leading,knownExt18middle,knownExt18order,knownExt19leading,knownExt19middle,knownExt19order,knownExt20leading,knownExt20middle,knownExt20order,knownExt21leading,knownExt21middle,knownExt21order,knownExt22leading,knownExt22middle,knownExt22order,knownExt23leading,knownExt23middle,knownExt23order,knownExt24leading,knownExt24middle,knownExt24order,knownExt25leading,knownExt25middle,knownExt25order,knownExt26leading,knownExt26middle,knownExt26order,knownExt27leading,knownExt27middle,knownExt27order,knownExt28leading,knownExt28middle,knownExt28order,knownExt29leading,knownExt29middle,knownExt29order,knownExt30leading,knownExt30middle,knownExt30order,knownExt31leading,knownExt31middle,knownExt31order,knownExt32leading,knownExt32middle,knownExt32order,knownExt33leading,knownExt33middle,knownExt33order,knownExt34leading,knownExt34middle,knownExt34order,knownExt35leading,knownExt35middle,knownExt35order,knownExt36leading,knownExt36middle,knownExt36order,knownExt37leading,knownExt37middle,knownExt37order,knownExt38leading,knownExt38middle,knownExt38order,knownExt39leading,knownExt39middle,knownExt39order,knownExt40leading,knownExt40middle,knownExt40order,knownH0leading,knownH0middle,knownH0order,knownH1leading,knownH1middle,knownH1order,knownH2leading,knownH2middle,knownH2order,knownH3leading,knownH3middle,knownH3order,knownH4leading,knownH4middle,knownH4order,knownH5leading,knownH5middle,knownH5order,knownH6leading,knownH6middle,knownH6order,knownH7leading,knownH7middle,knownH7order,knownH8leading,knownH8middle,knownH8order,knownH9leading,knownH9middle,knownH9order,knownH10leading,knownH10middle,knownH10order,knownH11leading,knownH11middle,knownH11order,knownH12leading,knownH12middle,knownH12order,knownH13leading,knownH13middle,knownH13order,knownH14leading,knownH14middle,knownH14order,knownH15leading,knownH15middle,knownH15order,knownH16leading,knownH16middle,knownH16order,knownH17leading,knownH17middle,knownH17order,knownH18leading,knownH18middle,knownH18order,knownH19leading,knownH19middle,knownH19order,knownH20leading,knownH20middle,knownH20order,knownH21leading,knownH21middle,knownH21order,knownH22leading,knownH22middle,knownH22order,knownH23leading,knownH23middle,knownH23order,knownH24leading,knownH24middle,knownH24order,knownH25leading,knownH25middle,knownH25order,knownH26leading,knownH26middle,knownH26order,knownH27leading,knownH27middle,knownH27order,knownH28leading,knownH28middle,knownH28order,knownH29leading,knownH29middle,knownH29order,knownH30leading,knownH30middle,knownH30order,knownH31leading,knownH31middle,knownH31order,knownH32leading,knownH32middle,knownH32order,knownH33leading,knownH33middle,knownH33order,knownH34leading,knownH34middle,knownH34order,knownH35leading,knownH35middle,knownH35order,knownT0leading,knownT0middle,knownT0order,knownT1leading,knownT1middle,knownT1order,knownT2leading,knownT2middle,knownT2order,knownT3leading,knownT3middle,knownT3order,knownT4leading,knownT4middle,knownT4order,knownT5leading,knownT5middle,knownT5order,knownT6leading,knownT6middle,knownT6order,knownT7leading,knownT7middle,knownT7order,knownT8leading,knownT8middle,knownT8order,knownT9leading,knownT9middle,knownT9order,knownT10leading,knownT10middle,knownT10order,knownT11leading,knownT11middle,knownT11order,knownT12leading,knownT12middle,knownT12order,knownT13leading,knownT13middle,knownT13order,knownT14leading,knownT14middle,knownT14order,knownT15leading,knownT15middle,knownT15order,knownT16leading,knownT16middle,knownT16order,knownT17leading,knownT17middle,knownT17order,knownT18leading,knownT18middle,knownT18order,knownT19leading,knownT19middle,knownT19order,knownT20leading,knownT20middle,knownT20order,knownT21leading,knownT21middle,knownT21order,knownT22leading,knownT22middle,knownT22order,knownT23leading,knownT23middle,knownT23order,knownT24leading,knownT24middle,knownT24order,knownT25leading,knownT25middle,knownT25order,knownT26leading,knownT26middle,knownT26order,knownT27leading,knownT27middle,knownT27order,knownT28leading,knownT28middle,knownT28order,knownT29leading,knownT29middle,knownT29order,knownT30leading,knownT30middle,knownT30order,knownT31leading,knownT31middle,knownT31order,knownT32leading,knownT32middle,knownT32order,knownT33leading,knownT33middle,knownT33order,knownT34leading,knownT34middle,knownT34order,knownT35leading,knownT35middle,knownT35order,knownT36leading,knownT36middle,knownT36order,knownT37leading,knownT37middle,knownT37order,knownT38leading,knownT38middle,knownT38order,knownB0leading,knownB0middle,knownB0order,knownB1leading,knownB1middle,knownB1order,knownB2leading,knownB2middle,knownB2order,knownB3leading,knownB3middle,knownB3order,knownB4leading,knownB4middle,knownB4order,knownB5leading,knownB5middle,knownB5order,knownB6leading,knownB6middle,knownB6order,knownB7leading,knownB7middle,knownB7order,knownB8leading,knownB8middle,knownB8order,knownB9leading,knownB9middle,knownB9order,knownB10leading,knownB10middle,knownB10order,knownB11leading,knownB11middle,knownB11order,knownB12leading,knownB12middle,knownB12order,knownB13leading,knownB13middle,knownB13order,knownB14leading,knownB14middle,knownB14order,knownB15leading,knownB15middle,knownB15order,knownB16leading,knownB16middle,knownB16order,knownB17leading,knownB17middle,knownB17order,knownB18leading,knownB18middle,knownB18order,knownB19leading,knownB19middle,knownB19order,knownB20leading,knownB20middle,knownB20order,knownB21leading,knownB21middle,knownB21order,knownB22leading,knownB22middle,knownB22order,knownB23leading,knownB23middle,knownB23order,knownB24leading,knownB24middle,knownB24order,knownB25leading,knownB25middle,knownB25order,knownB26leading,knownB26middle,knownB26order,knownB27leading,knownB27middle,knownB27order,knownB28leading,knownB28middle,knownB28order,knownB29leading,knownB29middle,knownB29order,knownB30leading,knownB30middle,knownB30order,knownB31leading,knownB31middle,knownB31order,knownB32leading,knownB32middle,knownB32order,knownB33leading,knownB33middle,knownB33order,knownB34leading,knownB34middle,knownB34order,knownB35leading,knownB35middle,knownB35order,knownB36leading,knownB36middle,knownB36order,knownB37leading,knownB37middle,knownB37order,j0PaletteKind32,j0PaletteKind33,j0PaletteKind34,j0PaletteKind35,j0PaletteKind36,j0PaletteKind37,j0PaletteKind38,j0PaletteKind39,j0PaletteKind40,j0PaletteKind41,j0PaletteKind42,j0PaletteKind43,j0PaletteKind44,j0PaletteKind45,j0PaletteKind46,j0PaletteKind47,j0PaletteKind48,j0PaletteKind49,j0PaletteKind50,j0PaletteKind51,j0PaletteKind52,j0PaletteKind53,j0PaletteKind54,j0PaletteKind55,j0PaletteKind56,j0PaletteKind57,j0PaletteKind58,j0PaletteKind59,j0PaletteKind60,j0PaletteKind61,j0PaletteKind62,j0PaletteKind63,j0PaletteKind64,j0PaletteKind65,j0PaletteKind66,j0PaletteKind67,j0PaletteKind68,j0PaletteKind69,j0PaletteKind70,j0PaletteKind71,j0PaletteKind72,j0PaletteKind73,j0PaletteKind74,j0PaletteKind75,j0PaletteKind76,j0PaletteKind77,j0PaletteKind78,j0PaletteKind79,j0PaletteKind80,j0PaletteKind81,j0PaletteKind82,j0PaletteKind83,j0PaletteKind84,j0PaletteKind85,j0PaletteKind86,j0PaletteKind87,j0PaletteKind88,j0PaletteKind89,j0PaletteKind90,j0PaletteKind91,j0PaletteKind92,j0PaletteKind93,j0PaletteKind94,j0PaletteKind95,j0PaletteKind96,j0PaletteKind97] at budget
  try simp only [ordinalExt,ordinalH,ordinalT,ordinalB] at budget
  norm_num [AggregateWeights.measure,nodeShift,PositiveLedger.evenOrder,positiveRootBucketAt] at budget
  push_cast at budget
  linarith only [budget]
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint2
