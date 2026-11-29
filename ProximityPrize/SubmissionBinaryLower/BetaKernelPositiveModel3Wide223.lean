import ProximityPrize.SubmissionBinaryLower.BetaKernelPositiveModel3WideDefinitions
set_option Elab.async false

-- merged module BetaKernelPositiveModel3Wide120
section Merged_BetaKernelPositiveModel3Wide120
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint3
open BetaKernelPositiveModel3Rows
open scoped Classical BigOperators
set_option maxHeartbeats 8500000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

private theorem semanticWide120 (x : ℕ→ℚ) (one : x 0=1) (h : (((x 630) + (x 631) + (x 632) + (x 633) + (x 634) + (x 635) + (x 636) + (x 637) + (x 638) + (x 639) + (x 640) + (x 641) + (x 642) + (x 643) + (x 644) + (x 645) + (x 646) + (x 647) + (x 648) + (x 649) + (x 650) + (x 651) + (x 652) + (x 653) + (x 654) + (x 655) + (x 656) + (x 657) + (x 658) + (x 659) + (x 660) + (x 661) + (x 662) + (x 663) + (x 664) + (x 665) + (x 666) + (x 667) + (x 668) + (x 669) + (x 670) + (x 671) + (x 672) + (x 673) + (x 674) + (x 675) + (x 676) + (x 677) + (x 678) + (x 679) + (x 680) + (x 681) + (x 682) + (x 683) + (x 684) + (x 685) + (x 686) + (x 687) + (x 688) + (x 689) + (x 690) + (x 691) + (x 692) + (x 693) + (x 694) + (x 695) + (x 696) + (x 697) + (x 698) + (x 699) + (x 700) + (x 706) + (x 712) + (x 718) + (x 724) + (x 730) + (x 736) + (x 742) + (x 748) + (x 754) + (x 760) + (x 766) + (x 772) + (x 778) + (x 784) + (x 790) + (x 796) + (x 802) + (x 808) + (x 814) + (x 820) + (x 826) + (x 827) + (x 828) + (x 829) + (x 830) + (x 831) + (x 832) + (x 833) + (x 834) + (x 835) + (x 836) + (x 837) + (x 838) + (x 839) + (x 840) + (x 841) + (x 842) + (x 843) + (x 844) + (x 845) + (x 846) + (x 847) + (x 851)) ≤ (x 852))) :
    positiveBeta3.Holds x 120 := by
  change r120.Holds x
  norm_num [r120,Row.Holds,Form.eval,one]
  linarith only [h]

theorem packedWide120 {v : Fin 4} (P : PackedInput v) (hm : v=3) (table : Fin 49→ℚ)
    (empty851 : P.scalar 851=0)
    (budget : (packedOriginalCost P 2:ℚ)≤P.scalar 852) : positiveBeta3.Holds (packedPoint P hm table) 120 := by
  subst v
  apply semanticWide120 (packedPoint P rfl table) (Table.overlay_zero Table.positiveBeta3.tableSlot table (packedBase P rfl))
  change (((packedPoint P rfl table 630) + (packedPoint P rfl table 631) + (packedPoint P rfl table 632) + (packedPoint P rfl table 633) + (packedPoint P rfl table 634) + (packedPoint P rfl table 635) + (packedPoint P rfl table 636) + (packedPoint P rfl table 637) + (packedPoint P rfl table 638) + (packedPoint P rfl table 639) + (packedPoint P rfl table 640) + (packedPoint P rfl table 641) + (packedPoint P rfl table 642) + (packedPoint P rfl table 643) + (packedPoint P rfl table 644) + (packedPoint P rfl table 645) + (packedPoint P rfl table 646) + (packedPoint P rfl table 647) + (packedPoint P rfl table 648) + (packedPoint P rfl table 649) + (packedPoint P rfl table 650) + (packedPoint P rfl table 651) + (packedPoint P rfl table 652) + (packedPoint P rfl table 653) + (packedPoint P rfl table 654) + (packedPoint P rfl table 655) + (packedPoint P rfl table 656) + (packedPoint P rfl table 657) + (packedPoint P rfl table 658) + (packedPoint P rfl table 659) + (packedPoint P rfl table 660) + (packedPoint P rfl table 661) + (packedPoint P rfl table 662) + (packedPoint P rfl table 663) + (packedPoint P rfl table 664) + (packedPoint P rfl table 665) + (packedPoint P rfl table 666) + (packedPoint P rfl table 667) + (packedPoint P rfl table 668) + (packedPoint P rfl table 669) + (packedPoint P rfl table 670) + (packedPoint P rfl table 671) + (packedPoint P rfl table 672) + (packedPoint P rfl table 673) + (packedPoint P rfl table 674) + (packedPoint P rfl table 675) + (packedPoint P rfl table 676) + (packedPoint P rfl table 677) + (packedPoint P rfl table 678) + (packedPoint P rfl table 679) + (packedPoint P rfl table 680) + (packedPoint P rfl table 681) + (packedPoint P rfl table 682) + (packedPoint P rfl table 683) + (packedPoint P rfl table 684) + (packedPoint P rfl table 685) + (packedPoint P rfl table 686) + (packedPoint P rfl table 687) + (packedPoint P rfl table 688) + (packedPoint P rfl table 689) + (packedPoint P rfl table 690) + (packedPoint P rfl table 691) + (packedPoint P rfl table 692) + (packedPoint P rfl table 693) + (packedPoint P rfl table 694) + (packedPoint P rfl table 695) + (packedPoint P rfl table 696) + (packedPoint P rfl table 697) + (packedPoint P rfl table 698) + (packedPoint P rfl table 699) + (packedPoint P rfl table 700) + (packedPoint P rfl table 706) + (packedPoint P rfl table 712) + (packedPoint P rfl table 718) + (packedPoint P rfl table 724) + (packedPoint P rfl table 730) + (packedPoint P rfl table 736) + (packedPoint P rfl table 742) + (packedPoint P rfl table 748) + (packedPoint P rfl table 754) + (packedPoint P rfl table 760) + (packedPoint P rfl table 766) + (packedPoint P rfl table 772) + (packedPoint P rfl table 778) + (packedPoint P rfl table 784) + (packedPoint P rfl table 790) + (packedPoint P rfl table 796) + (packedPoint P rfl table 802) + (packedPoint P rfl table 808) + (packedPoint P rfl table 814) + (packedPoint P rfl table 820) + (packedPoint P rfl table 826) + (packedPoint P rfl table 827) + (packedPoint P rfl table 828) + (packedPoint P rfl table 829) + (packedPoint P rfl table 830) + (packedPoint P rfl table 831) + (packedPoint P rfl table 832) + (packedPoint P rfl table 833) + (packedPoint P rfl table 834) + (packedPoint P rfl table 835) + (packedPoint P rfl table 836) + (packedPoint P rfl table 837) + (packedPoint P rfl table 838) + (packedPoint P rfl table 839) + (packedPoint P rfl table 840) + (packedPoint P rfl table 841) + (packedPoint P rfl table 842) + (packedPoint P rfl table 843) + (packedPoint P rfl table 844) + (packedPoint P rfl table 845) + (packedPoint P rfl table 846) + (packedPoint P rfl table 847) + (packedPoint P rfl table 851)) ≤ (packedPoint P rfl table 852))
  have at851 : packedPoint P rfl table 851=P.scalar 851 := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=851 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (851:ℕ)≠0),dite_eq_right none]
    rfl
  have at630 : packedPoint P rfl table 630=(P.nodeColumn .B ⟨0,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=630 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (630:ℕ)≠0),dite_eq_right none]
    rfl
  have at631 : packedPoint P rfl table 631=(P.nodeColumn .B ⟨1,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=631 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (631:ℕ)≠0),dite_eq_right none]
    rfl
  have at640 : packedPoint P rfl table 640=(P.nodeColumn .B ⟨10,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=640 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (640:ℕ)≠0),dite_eq_right none]
    rfl
  have at641 : packedPoint P rfl table 641=(P.nodeColumn .B ⟨11,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=641 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (641:ℕ)≠0),dite_eq_right none]
    rfl
  have at642 : packedPoint P rfl table 642=(P.nodeColumn .B ⟨12,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=642 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (642:ℕ)≠0),dite_eq_right none]
    rfl
  have at643 : packedPoint P rfl table 643=(P.nodeColumn .B ⟨13,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=643 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (643:ℕ)≠0),dite_eq_right none]
    rfl
  have at644 : packedPoint P rfl table 644=(P.nodeColumn .B ⟨14,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=644 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (644:ℕ)≠0),dite_eq_right none]
    rfl
  have at645 : packedPoint P rfl table 645=(P.nodeColumn .B ⟨15,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=645 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (645:ℕ)≠0),dite_eq_right none]
    rfl
  have at646 : packedPoint P rfl table 646=(P.nodeColumn .B ⟨16,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=646 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (646:ℕ)≠0),dite_eq_right none]
    rfl
  have at647 : packedPoint P rfl table 647=(P.nodeColumn .B ⟨17,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=647 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (647:ℕ)≠0),dite_eq_right none]
    rfl
  have at648 : packedPoint P rfl table 648=(P.nodeColumn .B ⟨18,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=648 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (648:ℕ)≠0),dite_eq_right none]
    rfl
  have at649 : packedPoint P rfl table 649=(P.nodeColumn .B ⟨19,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=649 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (649:ℕ)≠0),dite_eq_right none]
    rfl
  have at632 : packedPoint P rfl table 632=(P.nodeColumn .B ⟨2,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=632 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (632:ℕ)≠0),dite_eq_right none]
    rfl
  have at650 : packedPoint P rfl table 650=(P.nodeColumn .B ⟨20,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=650 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (650:ℕ)≠0),dite_eq_right none]
    rfl
  have at651 : packedPoint P rfl table 651=(P.nodeColumn .B ⟨21,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=651 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (651:ℕ)≠0),dite_eq_right none]
    rfl
  have at652 : packedPoint P rfl table 652=(P.nodeColumn .B ⟨22,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=652 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (652:ℕ)≠0),dite_eq_right none]
    rfl
  have at653 : packedPoint P rfl table 653=(P.nodeColumn .B ⟨23,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=653 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (653:ℕ)≠0),dite_eq_right none]
    rfl
  have at654 : packedPoint P rfl table 654=(P.nodeColumn .B ⟨24,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=654 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (654:ℕ)≠0),dite_eq_right none]
    rfl
  have at655 : packedPoint P rfl table 655=(P.nodeColumn .B ⟨25,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=655 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (655:ℕ)≠0),dite_eq_right none]
    rfl
  have at656 : packedPoint P rfl table 656=(P.nodeColumn .B ⟨26,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=656 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (656:ℕ)≠0),dite_eq_right none]
    rfl
  have at657 : packedPoint P rfl table 657=(P.nodeColumn .B ⟨27,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=657 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (657:ℕ)≠0),dite_eq_right none]
    rfl
  have at658 : packedPoint P rfl table 658=(P.nodeColumn .B ⟨28,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=658 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (658:ℕ)≠0),dite_eq_right none]
    rfl
  have at659 : packedPoint P rfl table 659=(P.nodeColumn .B ⟨29,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=659 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (659:ℕ)≠0),dite_eq_right none]
    rfl
  have at633 : packedPoint P rfl table 633=(P.nodeColumn .B ⟨3,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=633 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (633:ℕ)≠0),dite_eq_right none]
    rfl
  have at660 : packedPoint P rfl table 660=(P.nodeColumn .B ⟨30,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=660 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (660:ℕ)≠0),dite_eq_right none]
    rfl
  have at661 : packedPoint P rfl table 661=(P.nodeColumn .B ⟨31,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=661 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (661:ℕ)≠0),dite_eq_right none]
    rfl
  have at662 : packedPoint P rfl table 662=(P.nodeColumn .B ⟨32,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=662 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (662:ℕ)≠0),dite_eq_right none]
    rfl
  have at663 : packedPoint P rfl table 663=(P.nodeColumn .B ⟨33,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=663 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (663:ℕ)≠0),dite_eq_right none]
    rfl
  have at664 : packedPoint P rfl table 664=(P.nodeColumn .B ⟨34,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=664 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (664:ℕ)≠0),dite_eq_right none]
    rfl
  have at665 : packedPoint P rfl table 665=(P.nodeColumn .B ⟨35,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=665 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (665:ℕ)≠0),dite_eq_right none]
    rfl
  have at666 : packedPoint P rfl table 666=(P.nodeColumn .B ⟨36,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=666 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (666:ℕ)≠0),dite_eq_right none]
    rfl
  have at667 : packedPoint P rfl table 667=(P.nodeColumn .B ⟨37,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=667 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (667:ℕ)≠0),dite_eq_right none]
    rfl
  have at668 : packedPoint P rfl table 668=(P.nodeColumn .B ⟨38,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=668 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (668:ℕ)≠0),dite_eq_right none]
    rfl
  have at669 : packedPoint P rfl table 669=(P.nodeColumn .B ⟨39,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=669 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (669:ℕ)≠0),dite_eq_right none]
    rfl
  have at634 : packedPoint P rfl table 634=(P.nodeColumn .B ⟨4,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=634 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (634:ℕ)≠0),dite_eq_right none]
    rfl
  have at670 : packedPoint P rfl table 670=(P.nodeColumn .B ⟨40,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=670 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (670:ℕ)≠0),dite_eq_right none]
    rfl
  have at671 : packedPoint P rfl table 671=(P.nodeColumn .B ⟨41,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=671 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (671:ℕ)≠0),dite_eq_right none]
    rfl
  have at672 : packedPoint P rfl table 672=(P.nodeColumn .B ⟨42,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=672 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (672:ℕ)≠0),dite_eq_right none]
    rfl
  have at673 : packedPoint P rfl table 673=(P.nodeColumn .B ⟨43,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=673 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (673:ℕ)≠0),dite_eq_right none]
    rfl
  have at674 : packedPoint P rfl table 674=(P.nodeColumn .B ⟨44,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=674 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (674:ℕ)≠0),dite_eq_right none]
    rfl
  have at675 : packedPoint P rfl table 675=(P.nodeColumn .B ⟨45,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=675 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (675:ℕ)≠0),dite_eq_right none]
    rfl
  have at676 : packedPoint P rfl table 676=(P.nodeColumn .B ⟨46,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=676 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (676:ℕ)≠0),dite_eq_right none]
    rfl
  have at677 : packedPoint P rfl table 677=(P.nodeColumn .B ⟨47,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=677 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (677:ℕ)≠0),dite_eq_right none]
    rfl
  have at678 : packedPoint P rfl table 678=(P.nodeColumn .B ⟨48,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=678 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (678:ℕ)≠0),dite_eq_right none]
    rfl
  have at679 : packedPoint P rfl table 679=(P.nodeColumn .B ⟨49,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=679 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (679:ℕ)≠0),dite_eq_right none]
    rfl
  have at635 : packedPoint P rfl table 635=(P.nodeColumn .B ⟨5,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=635 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (635:ℕ)≠0),dite_eq_right none]
    rfl
  have at680 : packedPoint P rfl table 680=(P.nodeColumn .B ⟨50,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=680 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (680:ℕ)≠0),dite_eq_right none]
    rfl
  have at681 : packedPoint P rfl table 681=(P.nodeColumn .B ⟨51,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=681 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (681:ℕ)≠0),dite_eq_right none]
    rfl
  have at682 : packedPoint P rfl table 682=(P.nodeColumn .B ⟨52,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=682 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (682:ℕ)≠0),dite_eq_right none]
    rfl
  have at683 : packedPoint P rfl table 683=(P.nodeColumn .B ⟨53,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=683 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (683:ℕ)≠0),dite_eq_right none]
    rfl
  have at684 : packedPoint P rfl table 684=(P.nodeColumn .B ⟨54,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=684 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (684:ℕ)≠0),dite_eq_right none]
    rfl
  have at685 : packedPoint P rfl table 685=(P.nodeColumn .B ⟨55,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=685 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (685:ℕ)≠0),dite_eq_right none]
    rfl
  have at686 : packedPoint P rfl table 686=(P.nodeColumn .B ⟨56,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=686 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (686:ℕ)≠0),dite_eq_right none]
    rfl
  have at687 : packedPoint P rfl table 687=(P.nodeColumn .B ⟨57,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=687 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (687:ℕ)≠0),dite_eq_right none]
    rfl
  have at688 : packedPoint P rfl table 688=(P.nodeColumn .B ⟨58,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=688 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (688:ℕ)≠0),dite_eq_right none]
    rfl
  have at689 : packedPoint P rfl table 689=(P.nodeColumn .B ⟨59,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=689 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (689:ℕ)≠0),dite_eq_right none]
    rfl
  have at636 : packedPoint P rfl table 636=(P.nodeColumn .B ⟨6,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=636 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (636:ℕ)≠0),dite_eq_right none]
    rfl
  have at690 : packedPoint P rfl table 690=(P.nodeColumn .B ⟨60,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=690 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (690:ℕ)≠0),dite_eq_right none]
    rfl
  have at691 : packedPoint P rfl table 691=(P.nodeColumn .B ⟨61,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=691 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (691:ℕ)≠0),dite_eq_right none]
    rfl
  have at692 : packedPoint P rfl table 692=(P.nodeColumn .B ⟨62,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=692 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (692:ℕ)≠0),dite_eq_right none]
    rfl
  have at693 : packedPoint P rfl table 693=(P.nodeColumn .B ⟨63,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=693 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (693:ℕ)≠0),dite_eq_right none]
    rfl
  have at694 : packedPoint P rfl table 694=(P.nodeColumn .B ⟨64,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=694 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (694:ℕ)≠0),dite_eq_right none]
    rfl
  have at695 : packedPoint P rfl table 695=(P.nodeColumn .B ⟨65,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=695 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (695:ℕ)≠0),dite_eq_right none]
    rfl
  have at696 : packedPoint P rfl table 696=(P.nodeColumn .B ⟨66,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=696 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (696:ℕ)≠0),dite_eq_right none]
    rfl
  have at697 : packedPoint P rfl table 697=(P.nodeColumn .B ⟨67,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=697 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (697:ℕ)≠0),dite_eq_right none]
    rfl
  have at698 : packedPoint P rfl table 698=(P.nodeColumn .B ⟨68,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=698 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (698:ℕ)≠0),dite_eq_right none]
    rfl
  have at699 : packedPoint P rfl table 699=(P.nodeColumn .B ⟨69,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=699 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (699:ℕ)≠0),dite_eq_right none]
    rfl
  have at637 : packedPoint P rfl table 637=(P.nodeColumn .B ⟨7,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=637 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (637:ℕ)≠0),dite_eq_right none]
    rfl
  have at638 : packedPoint P rfl table 638=(P.nodeColumn .B ⟨8,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=638 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (638:ℕ)≠0),dite_eq_right none]
    rfl
  have at639 : packedPoint P rfl table 639=(P.nodeColumn .B ⟨9,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=639 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (639:ℕ)≠0),dite_eq_right none]
    rfl
  have at826 : packedPoint P rfl table 826=(P.nodePole (nodePaletteIndex 45) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=826 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (826:ℕ)≠0),dite_eq_right none]
    rfl
  have at827 : packedPoint P rfl table 827=(P.nodePole (nodePaletteIndex 46) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=827 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (827:ℕ)≠0),dite_eq_right none]
    rfl
  have at836 : packedPoint P rfl table 836=(P.nodePole (nodePaletteIndex 55) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=836 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (836:ℕ)≠0),dite_eq_right none]
    rfl
  have at837 : packedPoint P rfl table 837=(P.nodePole (nodePaletteIndex 56) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=837 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (837:ℕ)≠0),dite_eq_right none]
    rfl
  have at838 : packedPoint P rfl table 838=(P.nodePole (nodePaletteIndex 57) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=838 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (838:ℕ)≠0),dite_eq_right none]
    rfl
  have at839 : packedPoint P rfl table 839=(P.nodePole (nodePaletteIndex 58) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=839 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (839:ℕ)≠0),dite_eq_right none]
    rfl
  have at840 : packedPoint P rfl table 840=(P.nodePole (nodePaletteIndex 59) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=840 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (840:ℕ)≠0),dite_eq_right none]
    rfl
  have at841 : packedPoint P rfl table 841=(P.nodePole (nodePaletteIndex 60) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=841 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (841:ℕ)≠0),dite_eq_right none]
    rfl
  have at842 : packedPoint P rfl table 842=(P.nodePole (nodePaletteIndex 61) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=842 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (842:ℕ)≠0),dite_eq_right none]
    rfl
  have at843 : packedPoint P rfl table 843=(P.nodePole (nodePaletteIndex 62) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=843 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (843:ℕ)≠0),dite_eq_right none]
    rfl
  have at844 : packedPoint P rfl table 844=(P.nodePole (nodePaletteIndex 63) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=844 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (844:ℕ)≠0),dite_eq_right none]
    rfl
  have at845 : packedPoint P rfl table 845=(P.nodePole (nodePaletteIndex 64) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=845 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (845:ℕ)≠0),dite_eq_right none]
    rfl
  have at828 : packedPoint P rfl table 828=(P.nodePole (nodePaletteIndex 47) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=828 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (828:ℕ)≠0),dite_eq_right none]
    rfl
  have at846 : packedPoint P rfl table 846=(P.nodePole (nodePaletteIndex 65) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=846 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (846:ℕ)≠0),dite_eq_right none]
    rfl
  have at829 : packedPoint P rfl table 829=(P.nodePole (nodePaletteIndex 48) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=829 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (829:ℕ)≠0),dite_eq_right none]
    rfl
  have at830 : packedPoint P rfl table 830=(P.nodePole (nodePaletteIndex 49) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=830 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (830:ℕ)≠0),dite_eq_right none]
    rfl
  have at831 : packedPoint P rfl table 831=(P.nodePole (nodePaletteIndex 50) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=831 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (831:ℕ)≠0),dite_eq_right none]
    rfl
  have at832 : packedPoint P rfl table 832=(P.nodePole (nodePaletteIndex 51) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=832 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (832:ℕ)≠0),dite_eq_right none]
    rfl
  have at833 : packedPoint P rfl table 833=(P.nodePole (nodePaletteIndex 52) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=833 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (833:ℕ)≠0),dite_eq_right none]
    rfl
  have at834 : packedPoint P rfl table 834=(P.nodePole (nodePaletteIndex 53) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=834 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (834:ℕ)≠0),dite_eq_right none]
    rfl
  have at835 : packedPoint P rfl table 835=(P.nodePole (nodePaletteIndex 54) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=835 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (835:ℕ)≠0),dite_eq_right none]
    rfl
  have at847 : packedPoint P rfl table 847=((P.originalBig 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=847 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (847:ℕ)≠0),dite_eq_right none]
    rfl
  have at730 : packedPoint P rfl table 730=((P.originalBucket .largeOrder 2 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=730 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (730:ℕ)≠0),dite_eq_right none]
    rfl
  have at724 : packedPoint P rfl table 724=((P.originalBucket .highPole 2 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=724 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (724:ℕ)≠0),dite_eq_right none]
    rfl
  have at718 : packedPoint P rfl table 718=((P.originalBucket .remainder 2 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=718 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (718:ℕ)≠0),dite_eq_right none]
    rfl
  have at748 : packedPoint P rfl table 748=((P.originalBucket .largeOrder 2 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=748 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (748:ℕ)≠0),dite_eq_right none]
    rfl
  have at742 : packedPoint P rfl table 742=((P.originalBucket .highPole 2 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=742 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (742:ℕ)≠0),dite_eq_right none]
    rfl
  have at736 : packedPoint P rfl table 736=((P.originalBucket .remainder 2 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=736 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (736:ℕ)≠0),dite_eq_right none]
    rfl
  have at766 : packedPoint P rfl table 766=((P.originalBucket .largeOrder 2 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=766 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (766:ℕ)≠0),dite_eq_right none]
    rfl
  have at760 : packedPoint P rfl table 760=((P.originalBucket .highPole 2 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=760 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (760:ℕ)≠0),dite_eq_right none]
    rfl
  have at754 : packedPoint P rfl table 754=((P.originalBucket .remainder 2 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=754 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (754:ℕ)≠0),dite_eq_right none]
    rfl
  have at784 : packedPoint P rfl table 784=((P.originalBucket .largeOrder 2 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=784 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (784:ℕ)≠0),dite_eq_right none]
    rfl
  have at778 : packedPoint P rfl table 778=((P.originalBucket .highPole 2 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=778 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (778:ℕ)≠0),dite_eq_right none]
    rfl
  have at772 : packedPoint P rfl table 772=((P.originalBucket .remainder 2 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=772 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (772:ℕ)≠0),dite_eq_right none]
    rfl
  have at802 : packedPoint P rfl table 802=((P.originalBucket .largeOrder 2 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=802 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (802:ℕ)≠0),dite_eq_right none]
    rfl
  have at796 : packedPoint P rfl table 796=((P.originalBucket .highPole 2 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=796 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (796:ℕ)≠0),dite_eq_right none]
    rfl
  have at790 : packedPoint P rfl table 790=((P.originalBucket .remainder 2 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=790 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (790:ℕ)≠0),dite_eq_right none]
    rfl
  have at820 : packedPoint P rfl table 820=((P.originalBucket .largeOrder 2 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=820 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (820:ℕ)≠0),dite_eq_right none]
    rfl
  have at814 : packedPoint P rfl table 814=((P.originalBucket .highPole 2 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=814 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (814:ℕ)≠0),dite_eq_right none]
    rfl
  have at808 : packedPoint P rfl table 808=((P.originalBucket .remainder 2 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=808 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (808:ℕ)≠0),dite_eq_right none]
    rfl
  have at712 : packedPoint P rfl table 712=((P.originalBucket .largeOrder 2 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=712 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (712:ℕ)≠0),dite_eq_right none]
    rfl
  have at706 : packedPoint P rfl table 706=((P.originalBucket .highPole 2 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=706 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (706:ℕ)≠0),dite_eq_right none]
    rfl
  have at700 : packedPoint P rfl table 700=((P.originalBucket .remainder 2 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=700 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (700:ℕ)≠0),dite_eq_right none]
    rfl
  have at852 : packedPoint P rfl table 852=P.scalar 852 := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=852 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (852:ℕ)≠0),dite_eq_right none]
    rfl
  simp only [at851,at630,at631,at640,at641,at642,at643,at644,at645,at646,at647,at648,at649,at632,at650,at651,at652,at653,at654,at655,at656,at657,at658,at659,at633,at660,at661,at662,at663,at664,at665,at666,at667,at668,at669,at634,at670,at671,at672,at673,at674,at675,at676,at677,at678,at679,at635,at680,at681,at682,at683,at684,at685,at686,at687,at688,at689,at636,at690,at691,at692,at693,at694,at695,at696,at697,at698,at699,at637,at638,at639,at826,at827,at836,at837,at838,at839,at840,at841,at842,at843,at844,at845,at828,at846,at829,at830,at831,at832,at833,at834,at835,at847,at730,at724,at718,at748,at742,at736,at766,at760,at754,at784,at778,at772,at802,at796,at790,at820,at814,at808,at712,at706,at700,at852,empty851]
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
  try simp only [sum_fin3,sum_fin7,sum_fin32,sum_fin66,finiteSum68,finiteSum70,finiteSum72,finiteSum81] at budget
  try simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at budget
  try rw [asNumeral81_80] at budget
  try rw [asNumeral81_79] at budget
  try rw [asNumeral81_78] at budget
  try rw [asNumeral81_77] at budget
  try rw [asNumeral81_76] at budget
  try rw [asNumeral81_75] at budget
  try rw [asNumeral81_74] at budget
  try rw [asNumeral81_73] at budget
  try rw [asNumeral81_72] at budget
  try rw [asNumeral72_71] at budget
  try rw [asNumeral81_71] at budget
  try rw [asNumeral72_70] at budget
  try rw [asNumeral81_70] at budget
  try rw [asNumeral70_69] at budget
  try rw [asNumeral72_69] at budget
  try rw [asNumeral81_69] at budget
  try rw [asNumeral70_68] at budget
  try rw [asNumeral72_68] at budget
  try rw [asNumeral81_68] at budget
  try rw [asNumeral68_67] at budget
  try rw [asNumeral70_67] at budget
  try rw [asNumeral72_67] at budget
  try rw [asNumeral81_67] at budget
  try rw [asNumeral68_66] at budget
  try rw [asNumeral70_66] at budget
  try rw [asNumeral72_66] at budget
  try rw [asNumeral81_66] at budget
  try rw [asNumeral66_65] at budget
  try rw [asNumeral68_65] at budget
  try rw [asNumeral70_65] at budget
  try rw [asNumeral72_65] at budget
  try rw [asNumeral81_65] at budget
  try rw [asNumeral66_64] at budget
  try rw [asNumeral68_64] at budget
  try rw [asNumeral70_64] at budget
  try rw [asNumeral72_64] at budget
  try rw [asNumeral81_64] at budget
  try rw [asNumeral66_63] at budget
  try rw [asNumeral68_63] at budget
  try rw [asNumeral70_63] at budget
  try rw [asNumeral72_63] at budget
  try rw [asNumeral81_63] at budget
  try rw [asNumeral66_62] at budget
  try rw [asNumeral68_62] at budget
  try rw [asNumeral70_62] at budget
  try rw [asNumeral72_62] at budget
  try rw [asNumeral81_62] at budget
  try rw [asNumeral66_61] at budget
  try rw [asNumeral68_61] at budget
  try rw [asNumeral70_61] at budget
  try rw [asNumeral72_61] at budget
  try rw [asNumeral81_61] at budget
  try rw [asNumeral66_60] at budget
  try rw [asNumeral68_60] at budget
  try rw [asNumeral70_60] at budget
  try rw [asNumeral72_60] at budget
  try rw [asNumeral81_60] at budget
  try rw [asNumeral66_59] at budget
  try rw [asNumeral68_59] at budget
  try rw [asNumeral70_59] at budget
  try rw [asNumeral72_59] at budget
  try rw [asNumeral81_59] at budget
  try rw [asNumeral66_58] at budget
  try rw [asNumeral68_58] at budget
  try rw [asNumeral70_58] at budget
  try rw [asNumeral72_58] at budget
  try rw [asNumeral81_58] at budget
  try rw [asNumeral66_57] at budget
  try rw [asNumeral68_57] at budget
  try rw [asNumeral70_57] at budget
  try rw [asNumeral72_57] at budget
  try rw [asNumeral81_57] at budget
  try rw [asNumeral66_56] at budget
  try rw [asNumeral68_56] at budget
  try rw [asNumeral70_56] at budget
  try rw [asNumeral72_56] at budget
  try rw [asNumeral81_56] at budget
  try rw [asNumeral66_55] at budget
  try rw [asNumeral68_55] at budget
  try rw [asNumeral70_55] at budget
  try rw [asNumeral72_55] at budget
  try rw [asNumeral81_55] at budget
  try rw [asNumeral66_54] at budget
  try rw [asNumeral68_54] at budget
  try rw [asNumeral70_54] at budget
  try rw [asNumeral72_54] at budget
  try rw [asNumeral81_54] at budget
  try rw [asNumeral66_53] at budget
  try rw [asNumeral68_53] at budget
  try rw [asNumeral70_53] at budget
  try rw [asNumeral72_53] at budget
  try rw [asNumeral81_53] at budget
  try rw [asNumeral66_52] at budget
  try rw [asNumeral68_52] at budget
  try rw [asNumeral70_52] at budget
  try rw [asNumeral72_52] at budget
  try rw [asNumeral81_52] at budget
  try rw [asNumeral66_51] at budget
  try rw [asNumeral68_51] at budget
  try rw [asNumeral70_51] at budget
  try rw [asNumeral72_51] at budget
  try rw [asNumeral81_51] at budget
  try rw [asNumeral66_50] at budget
  try rw [asNumeral68_50] at budget
  try rw [asNumeral70_50] at budget
  try rw [asNumeral72_50] at budget
  try rw [asNumeral81_50] at budget
  try rw [asNumeral66_49] at budget
  try rw [asNumeral68_49] at budget
  try rw [asNumeral70_49] at budget
  try rw [asNumeral72_49] at budget
  try rw [asNumeral81_49] at budget
  try rw [asNumeral66_48] at budget
  try rw [asNumeral68_48] at budget
  try rw [asNumeral70_48] at budget
  try rw [asNumeral72_48] at budget
  try rw [asNumeral81_48] at budget
  try rw [asNumeral66_47] at budget
  try rw [asNumeral68_47] at budget
  try rw [asNumeral70_47] at budget
  try rw [asNumeral72_47] at budget
  try rw [asNumeral81_47] at budget
  try rw [asNumeral66_46] at budget
  try rw [asNumeral68_46] at budget
  try rw [asNumeral70_46] at budget
  try rw [asNumeral72_46] at budget
  try rw [asNumeral81_46] at budget
  try rw [asNumeral66_45] at budget
  try rw [asNumeral68_45] at budget
  try rw [asNumeral70_45] at budget
  try rw [asNumeral72_45] at budget
  try rw [asNumeral81_45] at budget
  try rw [asNumeral66_44] at budget
  try rw [asNumeral68_44] at budget
  try rw [asNumeral70_44] at budget
  try rw [asNumeral72_44] at budget
  try rw [asNumeral81_44] at budget
  try rw [asNumeral66_43] at budget
  try rw [asNumeral68_43] at budget
  try rw [asNumeral70_43] at budget
  try rw [asNumeral72_43] at budget
  try rw [asNumeral81_43] at budget
  try rw [asNumeral66_42] at budget
  try rw [asNumeral68_42] at budget
  try rw [asNumeral70_42] at budget
  try rw [asNumeral72_42] at budget
  try rw [asNumeral81_42] at budget
  try rw [asNumeral66_41] at budget
  try rw [asNumeral68_41] at budget
  try rw [asNumeral70_41] at budget
  try rw [asNumeral72_41] at budget
  try rw [asNumeral81_41] at budget
  try rw [asNumeral66_40] at budget
  try rw [asNumeral68_40] at budget
  try rw [asNumeral70_40] at budget
  try rw [asNumeral72_40] at budget
  try rw [asNumeral81_40] at budget
  try rw [asNumeral66_39] at budget
  try rw [asNumeral68_39] at budget
  try rw [asNumeral70_39] at budget
  try rw [asNumeral72_39] at budget
  try rw [asNumeral81_39] at budget
  try rw [asNumeral66_38] at budget
  try rw [asNumeral68_38] at budget
  try rw [asNumeral70_38] at budget
  try rw [asNumeral72_38] at budget
  try rw [asNumeral81_38] at budget
  try rw [asNumeral66_37] at budget
  try rw [asNumeral68_37] at budget
  try rw [asNumeral70_37] at budget
  try rw [asNumeral72_37] at budget
  try rw [asNumeral81_37] at budget
  try rw [asNumeral66_36] at budget
  try rw [asNumeral68_36] at budget
  try rw [asNumeral70_36] at budget
  try rw [asNumeral72_36] at budget
  try rw [asNumeral81_36] at budget
  try rw [asNumeral66_35] at budget
  try rw [asNumeral68_35] at budget
  try rw [asNumeral70_35] at budget
  try rw [asNumeral72_35] at budget
  try rw [asNumeral81_35] at budget
  try rw [asNumeral66_34] at budget
  try rw [asNumeral68_34] at budget
  try rw [asNumeral70_34] at budget
  try rw [asNumeral72_34] at budget
  try rw [asNumeral81_34] at budget
  try rw [asNumeral66_33] at budget
  try rw [asNumeral68_33] at budget
  try rw [asNumeral70_33] at budget
  try rw [asNumeral72_33] at budget
  try rw [asNumeral81_33] at budget
  try rw [asNumeral66_32] at budget
  try rw [asNumeral68_32] at budget
  try rw [asNumeral70_32] at budget
  try rw [asNumeral72_32] at budget
  try rw [asNumeral81_32] at budget
  try rw [asNumeral32_31] at budget
  try rw [asNumeral66_31] at budget
  try rw [asNumeral68_31] at budget
  try rw [asNumeral70_31] at budget
  try rw [asNumeral72_31] at budget
  try rw [asNumeral81_31] at budget
  try rw [asNumeral32_30] at budget
  try rw [asNumeral66_30] at budget
  try rw [asNumeral68_30] at budget
  try rw [asNumeral70_30] at budget
  try rw [asNumeral72_30] at budget
  try rw [asNumeral81_30] at budget
  try rw [asNumeral32_29] at budget
  try rw [asNumeral66_29] at budget
  try rw [asNumeral68_29] at budget
  try rw [asNumeral70_29] at budget
  try rw [asNumeral72_29] at budget
  try rw [asNumeral81_29] at budget
  try rw [asNumeral32_28] at budget
  try rw [asNumeral66_28] at budget
  try rw [asNumeral68_28] at budget
  try rw [asNumeral70_28] at budget
  try rw [asNumeral72_28] at budget
  try rw [asNumeral81_28] at budget
  try rw [asNumeral32_27] at budget
  try rw [asNumeral66_27] at budget
  try rw [asNumeral68_27] at budget
  try rw [asNumeral70_27] at budget
  try rw [asNumeral72_27] at budget
  try rw [asNumeral81_27] at budget
  try rw [asNumeral32_26] at budget
  try rw [asNumeral66_26] at budget
  try rw [asNumeral68_26] at budget
  try rw [asNumeral70_26] at budget
  try rw [asNumeral72_26] at budget
  try rw [asNumeral81_26] at budget
  try rw [asNumeral32_25] at budget
  try rw [asNumeral66_25] at budget
  try rw [asNumeral68_25] at budget
  try rw [asNumeral70_25] at budget
  try rw [asNumeral72_25] at budget
  try rw [asNumeral81_25] at budget
  try rw [asNumeral32_24] at budget
  try rw [asNumeral66_24] at budget
  try rw [asNumeral68_24] at budget
  try rw [asNumeral70_24] at budget
  try rw [asNumeral72_24] at budget
  try rw [asNumeral81_24] at budget
  try rw [asNumeral32_23] at budget
  try rw [asNumeral66_23] at budget
  try rw [asNumeral68_23] at budget
  try rw [asNumeral70_23] at budget
  try rw [asNumeral72_23] at budget
  try rw [asNumeral81_23] at budget
  try rw [asNumeral32_22] at budget
  try rw [asNumeral66_22] at budget
  try rw [asNumeral68_22] at budget
  try rw [asNumeral70_22] at budget
  try rw [asNumeral72_22] at budget
  try rw [asNumeral81_22] at budget
  try rw [asNumeral32_21] at budget
  try rw [asNumeral66_21] at budget
  try rw [asNumeral68_21] at budget
  try rw [asNumeral70_21] at budget
  try rw [asNumeral72_21] at budget
  try rw [asNumeral81_21] at budget
  try rw [asNumeral32_20] at budget
  try rw [asNumeral66_20] at budget
  try rw [asNumeral68_20] at budget
  try rw [asNumeral70_20] at budget
  try rw [asNumeral72_20] at budget
  try rw [asNumeral81_20] at budget
  try rw [asNumeral32_19] at budget
  try rw [asNumeral66_19] at budget
  try rw [asNumeral68_19] at budget
  try rw [asNumeral70_19] at budget
  try rw [asNumeral72_19] at budget
  try rw [asNumeral81_19] at budget
  try rw [asNumeral32_18] at budget
  try rw [asNumeral66_18] at budget
  try rw [asNumeral68_18] at budget
  try rw [asNumeral70_18] at budget
  try rw [asNumeral72_18] at budget
  try rw [asNumeral81_18] at budget
  try rw [asNumeral32_17] at budget
  try rw [asNumeral66_17] at budget
  try rw [asNumeral68_17] at budget
  try rw [asNumeral70_17] at budget
  try rw [asNumeral72_17] at budget
  try rw [asNumeral81_17] at budget
  try rw [asNumeral32_16] at budget
  try rw [asNumeral66_16] at budget
  try rw [asNumeral68_16] at budget
  try rw [asNumeral70_16] at budget
  try rw [asNumeral72_16] at budget
  try rw [asNumeral81_16] at budget
  try rw [asNumeral32_15] at budget
  try rw [asNumeral66_15] at budget
  try rw [asNumeral68_15] at budget
  try rw [asNumeral70_15] at budget
  try rw [asNumeral72_15] at budget
  try rw [asNumeral81_15] at budget
  try rw [asNumeral32_14] at budget
  try rw [asNumeral66_14] at budget
  try rw [asNumeral68_14] at budget
  try rw [asNumeral70_14] at budget
  try rw [asNumeral72_14] at budget
  try rw [asNumeral81_14] at budget
  try rw [asNumeral32_13] at budget
  try rw [asNumeral66_13] at budget
  try rw [asNumeral68_13] at budget
  try rw [asNumeral70_13] at budget
  try rw [asNumeral72_13] at budget
  try rw [asNumeral81_13] at budget
  try rw [asNumeral32_12] at budget
  try rw [asNumeral66_12] at budget
  try rw [asNumeral68_12] at budget
  try rw [asNumeral70_12] at budget
  try rw [asNumeral72_12] at budget
  try rw [asNumeral81_12] at budget
  try rw [asNumeral32_11] at budget
  try rw [asNumeral66_11] at budget
  try rw [asNumeral68_11] at budget
  try rw [asNumeral70_11] at budget
  try rw [asNumeral72_11] at budget
  try rw [asNumeral81_11] at budget
  try rw [asNumeral32_10] at budget
  try rw [asNumeral66_10] at budget
  try rw [asNumeral68_10] at budget
  try rw [asNumeral70_10] at budget
  try rw [asNumeral72_10] at budget
  try rw [asNumeral81_10] at budget
  try rw [asNumeral32_9] at budget
  try rw [asNumeral66_9] at budget
  try rw [asNumeral68_9] at budget
  try rw [asNumeral70_9] at budget
  try rw [asNumeral72_9] at budget
  try rw [asNumeral81_9] at budget
  try rw [asNumeral32_8] at budget
  try rw [asNumeral66_8] at budget
  try rw [asNumeral68_8] at budget
  try rw [asNumeral70_8] at budget
  try rw [asNumeral72_8] at budget
  try rw [asNumeral81_8] at budget
  try rw [asNumeral32_7] at budget
  try rw [asNumeral66_7] at budget
  try rw [asNumeral68_7] at budget
  try rw [asNumeral70_7] at budget
  try rw [asNumeral72_7] at budget
  try rw [asNumeral81_7] at budget
  try rw [asNumeral7_6] at budget
  try rw [asNumeral32_6] at budget
  try rw [asNumeral66_6] at budget
  try rw [asNumeral68_6] at budget
  try rw [asNumeral70_6] at budget
  try rw [asNumeral72_6] at budget
  try rw [asNumeral81_6] at budget
  try rw [asNumeral7_5] at budget
  try rw [asNumeral32_5] at budget
  try rw [asNumeral66_5] at budget
  try rw [asNumeral68_5] at budget
  try rw [asNumeral70_5] at budget
  try rw [asNumeral72_5] at budget
  try rw [asNumeral81_5] at budget
  try rw [asNumeral7_4] at budget
  try rw [asNumeral32_4] at budget
  try rw [asNumeral66_4] at budget
  try rw [asNumeral68_4] at budget
  try rw [asNumeral70_4] at budget
  try rw [asNumeral72_4] at budget
  try rw [asNumeral81_4] at budget
  try rw [asNumeral7_3] at budget
  try rw [asNumeral32_3] at budget
  try rw [asNumeral66_3] at budget
  try rw [asNumeral68_3] at budget
  try rw [asNumeral70_3] at budget
  try rw [asNumeral72_3] at budget
  try rw [asNumeral81_3] at budget
  try rw [asNumeral3_2] at budget
  try rw [asNumeral7_2] at budget
  try rw [asNumeral32_2] at budget
  try rw [asNumeral66_2] at budget
  try rw [asNumeral68_2] at budget
  try rw [asNumeral70_2] at budget
  try rw [asNumeral72_2] at budget
  try rw [asNumeral81_2] at budget
  try rw [asNumeral3_1] at budget
  try rw [asNumeral7_1] at budget
  try rw [asNumeral32_1] at budget
  try rw [asNumeral66_1] at budget
  try rw [asNumeral68_1] at budget
  try rw [asNumeral70_1] at budget
  try rw [asNumeral72_1] at budget
  try rw [asNumeral81_1] at budget
  try simp only [knownExt0leading,knownExt0middle,knownExt0order,knownExt1leading,knownExt1middle,knownExt1order,knownExt2leading,knownExt2middle,knownExt2order,knownExt3leading,knownExt3middle,knownExt3order,knownExt4leading,knownExt4middle,knownExt4order,knownExt5leading,knownExt5middle,knownExt5order,knownExt6leading,knownExt6middle,knownExt6order,knownExt7leading,knownExt7middle,knownExt7order,knownExt8leading,knownExt8middle,knownExt8order,knownExt9leading,knownExt9middle,knownExt9order,knownExt10leading,knownExt10middle,knownExt10order,knownExt11leading,knownExt11middle,knownExt11order,knownExt12leading,knownExt12middle,knownExt12order,knownExt13leading,knownExt13middle,knownExt13order,knownExt14leading,knownExt14middle,knownExt14order,knownExt15leading,knownExt15middle,knownExt15order,knownExt16leading,knownExt16middle,knownExt16order,knownExt17leading,knownExt17middle,knownExt17order,knownExt18leading,knownExt18middle,knownExt18order,knownExt19leading,knownExt19middle,knownExt19order,knownExt20leading,knownExt20middle,knownExt20order,knownExt21leading,knownExt21middle,knownExt21order,knownExt22leading,knownExt22middle,knownExt22order,knownExt23leading,knownExt23middle,knownExt23order,knownExt24leading,knownExt24middle,knownExt24order,knownExt25leading,knownExt25middle,knownExt25order,knownExt26leading,knownExt26middle,knownExt26order,knownExt27leading,knownExt27middle,knownExt27order,knownExt28leading,knownExt28middle,knownExt28order,knownExt29leading,knownExt29middle,knownExt29order,knownExt30leading,knownExt30middle,knownExt30order,knownExt31leading,knownExt31middle,knownExt31order,knownExt32leading,knownExt32middle,knownExt32order,knownExt33leading,knownExt33middle,knownExt33order,knownExt34leading,knownExt34middle,knownExt34order,knownExt35leading,knownExt35middle,knownExt35order,knownExt36leading,knownExt36middle,knownExt36order,knownExt37leading,knownExt37middle,knownExt37order,knownExt38leading,knownExt38middle,knownExt38order,knownExt39leading,knownExt39middle,knownExt39order,knownExt40leading,knownExt40middle,knownExt40order,knownExt41leading,knownExt41middle,knownExt41order,knownExt42leading,knownExt42middle,knownExt42order,knownExt43leading,knownExt43middle,knownExt43order,knownExt44leading,knownExt44middle,knownExt44order,knownExt45leading,knownExt45middle,knownExt45order,knownExt46leading,knownExt46middle,knownExt46order,knownExt47leading,knownExt47middle,knownExt47order,knownExt48leading,knownExt48middle,knownExt48order,knownExt49leading,knownExt49middle,knownExt49order,knownExt50leading,knownExt50middle,knownExt50order,knownExt51leading,knownExt51middle,knownExt51order,knownExt52leading,knownExt52middle,knownExt52order,knownExt53leading,knownExt53middle,knownExt53order,knownExt54leading,knownExt54middle,knownExt54order,knownExt55leading,knownExt55middle,knownExt55order,knownExt56leading,knownExt56middle,knownExt56order,knownExt57leading,knownExt57middle,knownExt57order,knownExt58leading,knownExt58middle,knownExt58order,knownExt59leading,knownExt59middle,knownExt59order,knownExt60leading,knownExt60middle,knownExt60order,knownExt61leading,knownExt61middle,knownExt61order,knownExt62leading,knownExt62middle,knownExt62order,knownExt63leading,knownExt63middle,knownExt63order,knownExt64leading,knownExt64middle,knownExt64order,knownExt65leading,knownExt65middle,knownExt65order,knownExt66leading,knownExt66middle,knownExt66order,knownExt67leading,knownExt67middle,knownExt67order,knownExt68leading,knownExt68middle,knownExt68order,knownExt69leading,knownExt69middle,knownExt69order,knownExt70leading,knownExt70middle,knownExt70order,knownExt71leading,knownExt71middle,knownExt71order,knownExt72leading,knownExt72middle,knownExt72order,knownExt73leading,knownExt73middle,knownExt73order,knownExt74leading,knownExt74middle,knownExt74order,knownExt75leading,knownExt75middle,knownExt75order,knownExt76leading,knownExt76middle,knownExt76order,knownExt77leading,knownExt77middle,knownExt77order,knownExt78leading,knownExt78middle,knownExt78order,knownExt79leading,knownExt79middle,knownExt79order,knownExt80leading,knownExt80middle,knownExt80order,knownH0leading,knownH0middle,knownH0order,knownH1leading,knownH1middle,knownH1order,knownH2leading,knownH2middle,knownH2order,knownH3leading,knownH3middle,knownH3order,knownH4leading,knownH4middle,knownH4order,knownH5leading,knownH5middle,knownH5order,knownH6leading,knownH6middle,knownH6order,knownH7leading,knownH7middle,knownH7order,knownH8leading,knownH8middle,knownH8order,knownH9leading,knownH9middle,knownH9order,knownH10leading,knownH10middle,knownH10order,knownH11leading,knownH11middle,knownH11order,knownH12leading,knownH12middle,knownH12order,knownH13leading,knownH13middle,knownH13order,knownH14leading,knownH14middle,knownH14order,knownH15leading,knownH15middle,knownH15order,knownH16leading,knownH16middle,knownH16order,knownH17leading,knownH17middle,knownH17order,knownH18leading,knownH18middle,knownH18order,knownH19leading,knownH19middle,knownH19order,knownH20leading,knownH20middle,knownH20order,knownH21leading,knownH21middle,knownH21order,knownH22leading,knownH22middle,knownH22order,knownH23leading,knownH23middle,knownH23order,knownH24leading,knownH24middle,knownH24order,knownH25leading,knownH25middle,knownH25order,knownH26leading,knownH26middle,knownH26order,knownH27leading,knownH27middle,knownH27order,knownH28leading,knownH28middle,knownH28order,knownH29leading,knownH29middle,knownH29order,knownH30leading,knownH30middle,knownH30order,knownH31leading,knownH31middle,knownH31order,knownH32leading,knownH32middle,knownH32order,knownH33leading,knownH33middle,knownH33order,knownH34leading,knownH34middle,knownH34order,knownH35leading,knownH35middle,knownH35order,knownH36leading,knownH36middle,knownH36order,knownH37leading,knownH37middle,knownH37order,knownH38leading,knownH38middle,knownH38order,knownH39leading,knownH39middle,knownH39order,knownH40leading,knownH40middle,knownH40order,knownH41leading,knownH41middle,knownH41order,knownH42leading,knownH42middle,knownH42order,knownH43leading,knownH43middle,knownH43order,knownH44leading,knownH44middle,knownH44order,knownH45leading,knownH45middle,knownH45order,knownH46leading,knownH46middle,knownH46order,knownH47leading,knownH47middle,knownH47order,knownH48leading,knownH48middle,knownH48order,knownH49leading,knownH49middle,knownH49order,knownH50leading,knownH50middle,knownH50order,knownH51leading,knownH51middle,knownH51order,knownH52leading,knownH52middle,knownH52order,knownH53leading,knownH53middle,knownH53order,knownH54leading,knownH54middle,knownH54order,knownH55leading,knownH55middle,knownH55order,knownH56leading,knownH56middle,knownH56order,knownH57leading,knownH57middle,knownH57order,knownH58leading,knownH58middle,knownH58order,knownH59leading,knownH59middle,knownH59order,knownH60leading,knownH60middle,knownH60order,knownH61leading,knownH61middle,knownH61order,knownH62leading,knownH62middle,knownH62order,knownH63leading,knownH63middle,knownH63order,knownH64leading,knownH64middle,knownH64order,knownH65leading,knownH65middle,knownH65order,knownH66leading,knownH66middle,knownH66order,knownH67leading,knownH67middle,knownH67order,knownT0leading,knownT0middle,knownT0order,knownT1leading,knownT1middle,knownT1order,knownT2leading,knownT2middle,knownT2order,knownT3leading,knownT3middle,knownT3order,knownT4leading,knownT4middle,knownT4order,knownT5leading,knownT5middle,knownT5order,knownT6leading,knownT6middle,knownT6order,knownT7leading,knownT7middle,knownT7order,knownT8leading,knownT8middle,knownT8order,knownT9leading,knownT9middle,knownT9order,knownT10leading,knownT10middle,knownT10order,knownT11leading,knownT11middle,knownT11order,knownT12leading,knownT12middle,knownT12order,knownT13leading,knownT13middle,knownT13order,knownT14leading,knownT14middle,knownT14order,knownT15leading,knownT15middle,knownT15order,knownT16leading,knownT16middle,knownT16order,knownT17leading,knownT17middle,knownT17order,knownT18leading,knownT18middle,knownT18order,knownT19leading,knownT19middle,knownT19order,knownT20leading,knownT20middle,knownT20order,knownT21leading,knownT21middle,knownT21order,knownT22leading,knownT22middle,knownT22order,knownT23leading,knownT23middle,knownT23order,knownT24leading,knownT24middle,knownT24order,knownT25leading,knownT25middle,knownT25order,knownT26leading,knownT26middle,knownT26order,knownT27leading,knownT27middle,knownT27order,knownT28leading,knownT28middle,knownT28order,knownT29leading,knownT29middle,knownT29order,knownT30leading,knownT30middle,knownT30order,knownT31leading,knownT31middle,knownT31order,knownT32leading,knownT32middle,knownT32order,knownT33leading,knownT33middle,knownT33order,knownT34leading,knownT34middle,knownT34order,knownT35leading,knownT35middle,knownT35order,knownT36leading,knownT36middle,knownT36order,knownT37leading,knownT37middle,knownT37order,knownT38leading,knownT38middle,knownT38order,knownT39leading,knownT39middle,knownT39order,knownT40leading,knownT40middle,knownT40order,knownT41leading,knownT41middle,knownT41order,knownT42leading,knownT42middle,knownT42order,knownT43leading,knownT43middle,knownT43order,knownT44leading,knownT44middle,knownT44order,knownT45leading,knownT45middle,knownT45order,knownT46leading,knownT46middle,knownT46order,knownT47leading,knownT47middle,knownT47order,knownT48leading,knownT48middle,knownT48order,knownT49leading,knownT49middle,knownT49order,knownT50leading,knownT50middle,knownT50order,knownT51leading,knownT51middle,knownT51order,knownT52leading,knownT52middle,knownT52order,knownT53leading,knownT53middle,knownT53order,knownT54leading,knownT54middle,knownT54order,knownT55leading,knownT55middle,knownT55order,knownT56leading,knownT56middle,knownT56order,knownT57leading,knownT57middle,knownT57order,knownT58leading,knownT58middle,knownT58order,knownT59leading,knownT59middle,knownT59order,knownT60leading,knownT60middle,knownT60order,knownT61leading,knownT61middle,knownT61order,knownT62leading,knownT62middle,knownT62order,knownT63leading,knownT63middle,knownT63order,knownT64leading,knownT64middle,knownT64order,knownT65leading,knownT65middle,knownT65order,knownT66leading,knownT66middle,knownT66order,knownT67leading,knownT67middle,knownT67order,knownT68leading,knownT68middle,knownT68order,knownT69leading,knownT69middle,knownT69order,knownT70leading,knownT70middle,knownT70order,knownT71leading,knownT71middle,knownT71order,knownB0leading,knownB0middle,knownB0order,knownB1leading,knownB1middle,knownB1order,knownB2leading,knownB2middle,knownB2order,knownB3leading,knownB3middle,knownB3order,knownB4leading,knownB4middle,knownB4order,knownB5leading,knownB5middle,knownB5order,knownB6leading,knownB6middle,knownB6order,knownB7leading,knownB7middle,knownB7order,knownB8leading,knownB8middle,knownB8order,knownB9leading,knownB9middle,knownB9order,knownB10leading,knownB10middle,knownB10order,knownB11leading,knownB11middle,knownB11order,knownB12leading,knownB12middle,knownB12order,knownB13leading,knownB13middle,knownB13order,knownB14leading,knownB14middle,knownB14order,knownB15leading,knownB15middle,knownB15order,knownB16leading,knownB16middle,knownB16order,knownB17leading,knownB17middle,knownB17order,knownB18leading,knownB18middle,knownB18order,knownB19leading,knownB19middle,knownB19order,knownB20leading,knownB20middle,knownB20order,knownB21leading,knownB21middle,knownB21order,knownB22leading,knownB22middle,knownB22order,knownB23leading,knownB23middle,knownB23order,knownB24leading,knownB24middle,knownB24order,knownB25leading,knownB25middle,knownB25order,knownB26leading,knownB26middle,knownB26order,knownB27leading,knownB27middle,knownB27order,knownB28leading,knownB28middle,knownB28order,knownB29leading,knownB29middle,knownB29order,knownB30leading,knownB30middle,knownB30order,knownB31leading,knownB31middle,knownB31order,knownB32leading,knownB32middle,knownB32order,knownB33leading,knownB33middle,knownB33order,knownB34leading,knownB34middle,knownB34order,knownB35leading,knownB35middle,knownB35order,knownB36leading,knownB36middle,knownB36order,knownB37leading,knownB37middle,knownB37order,knownB38leading,knownB38middle,knownB38order,knownB39leading,knownB39middle,knownB39order,knownB40leading,knownB40middle,knownB40order,knownB41leading,knownB41middle,knownB41order,knownB42leading,knownB42middle,knownB42order,knownB43leading,knownB43middle,knownB43order,knownB44leading,knownB44middle,knownB44order,knownB45leading,knownB45middle,knownB45order,knownB46leading,knownB46middle,knownB46order,knownB47leading,knownB47middle,knownB47order,knownB48leading,knownB48middle,knownB48order,knownB49leading,knownB49middle,knownB49order,knownB50leading,knownB50middle,knownB50order,knownB51leading,knownB51middle,knownB51order,knownB52leading,knownB52middle,knownB52order,knownB53leading,knownB53middle,knownB53order,knownB54leading,knownB54middle,knownB54order,knownB55leading,knownB55middle,knownB55order,knownB56leading,knownB56middle,knownB56order,knownB57leading,knownB57middle,knownB57order,knownB58leading,knownB58middle,knownB58order,knownB59leading,knownB59middle,knownB59order,knownB60leading,knownB60middle,knownB60order,knownB61leading,knownB61middle,knownB61order,knownB62leading,knownB62middle,knownB62order,knownB63leading,knownB63middle,knownB63order,knownB64leading,knownB64middle,knownB64order,knownB65leading,knownB65middle,knownB65order,knownB66leading,knownB66middle,knownB66order,knownB67leading,knownB67middle,knownB67order,knownB68leading,knownB68middle,knownB68order,knownB69leading,knownB69middle,knownB69order,j0PaletteKind32,j0PaletteKind33,j0PaletteKind34,j0PaletteKind35,j0PaletteKind36,j0PaletteKind37,j0PaletteKind38,j0PaletteKind39,j0PaletteKind40,j0PaletteKind41,j0PaletteKind42,j0PaletteKind43,j0PaletteKind44,j0PaletteKind45,j0PaletteKind46,j0PaletteKind47,j0PaletteKind48,j0PaletteKind49,j0PaletteKind50,j0PaletteKind51,j0PaletteKind52,j0PaletteKind53,j0PaletteKind54,j0PaletteKind55,j0PaletteKind56,j0PaletteKind57,j0PaletteKind58,j0PaletteKind59,j0PaletteKind60,j0PaletteKind61,j0PaletteKind62,j0PaletteKind63,j0PaletteKind64,j0PaletteKind65,j0PaletteKind66,j0PaletteKind67,j0PaletteKind68,j0PaletteKind69,j0PaletteKind70,j0PaletteKind71,j0PaletteKind72,j0PaletteKind73,j0PaletteKind74,j0PaletteKind75,j0PaletteKind76,j0PaletteKind77,j0PaletteKind78,j0PaletteKind79,j0PaletteKind80,j0PaletteKind81,j0PaletteKind82,j0PaletteKind83,j0PaletteKind84,j0PaletteKind85,j0PaletteKind86,j0PaletteKind87,j0PaletteKind88,j0PaletteKind89,j0PaletteKind90,j0PaletteKind91,j0PaletteKind92,j0PaletteKind93,j0PaletteKind94,j0PaletteKind95,j0PaletteKind96,j0PaletteKind97] at budget
  try simp only [ordinalExt,ordinalH,ordinalT,ordinalB] at budget
  norm_num [AggregateWeights.measure,nodeShift,PositiveLedger.evenOrder,positiveRootBucketAt] at budget
  push_cast at budget
  linarith only [budget]
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint3

end Merged_BetaKernelPositiveModel3Wide120

-- merged module BetaKernelPositiveModel3Wide121
section Merged_BetaKernelPositiveModel3Wide121
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint3
open BetaKernelPositiveModel3Rows
open scoped Classical BigOperators
set_option maxHeartbeats 8500000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

private def poleIndexKind (i : Fin 66) : NodePole.Kind :=
  if i.val<22 then .H else if i.val<45 then .T else .B

private theorem poleIndexKindGet (i : Fin 66) :
    (nodePalette.get (nodePaletteIndex i)).kind = poleIndexKind i := by
  fin_cases i <;> rfl

private theorem poleIndexKindElem (i : Fin 66) :
    (nodePalette[(nodePaletteIndex i).val]'(nodePaletteIndex i).isLt).kind = poleIndexKind i :=
  poleIndexKindGet i

private theorem packedPoleCountT (P : PackedInput 3) :
    (∑ i,(if (nodePalette.get i).kind=NodePole.Kind.T then (1:ℤ) else 0)*P.nodePole i) =
    P.nodePole (nodePaletteIndex 22) + P.nodePole (nodePaletteIndex 23) + P.nodePole (nodePaletteIndex 24) + P.nodePole (nodePaletteIndex 25) + P.nodePole (nodePaletteIndex 26) + P.nodePole (nodePaletteIndex 27) + P.nodePole (nodePaletteIndex 28) + P.nodePole (nodePaletteIndex 29) + P.nodePole (nodePaletteIndex 30) + P.nodePole (nodePaletteIndex 31) + P.nodePole (nodePaletteIndex 32) + P.nodePole (nodePaletteIndex 33) + P.nodePole (nodePaletteIndex 34) + P.nodePole (nodePaletteIndex 35) + P.nodePole (nodePaletteIndex 36) + P.nodePole (nodePaletteIndex 37) + P.nodePole (nodePaletteIndex 38) + P.nodePole (nodePaletteIndex 39) + P.nodePole (nodePaletteIndex 40) + P.nodePole (nodePaletteIndex 41) + P.nodePole (nodePaletteIndex 42) + P.nodePole (nodePaletteIndex 43) + P.nodePole (nodePaletteIndex 44) := by
  rw [sum_nodePalette]
  simp only [poleIndexKindGet,poleIndexKindElem]
  rw [sum_fin66]
  norm_num [poleIndexKind] <;> ring

private theorem packedPoleCountB (P : PackedInput 3) :
    (∑ i,(if (nodePalette.get i).kind=NodePole.Kind.B then (1:ℤ) else 0)*P.nodePole i) =
    P.nodePole (nodePaletteIndex 45) + P.nodePole (nodePaletteIndex 46) + P.nodePole (nodePaletteIndex 47) + P.nodePole (nodePaletteIndex 48) + P.nodePole (nodePaletteIndex 49) + P.nodePole (nodePaletteIndex 50) + P.nodePole (nodePaletteIndex 51) + P.nodePole (nodePaletteIndex 52) + P.nodePole (nodePaletteIndex 53) + P.nodePole (nodePaletteIndex 54) + P.nodePole (nodePaletteIndex 55) + P.nodePole (nodePaletteIndex 56) + P.nodePole (nodePaletteIndex 57) + P.nodePole (nodePaletteIndex 58) + P.nodePole (nodePaletteIndex 59) + P.nodePole (nodePaletteIndex 60) + P.nodePole (nodePaletteIndex 61) + P.nodePole (nodePaletteIndex 62) + P.nodePole (nodePaletteIndex 63) + P.nodePole (nodePaletteIndex 64) + P.nodePole (nodePaletteIndex 65) := by
  rw [sum_nodePalette]
  simp only [poleIndexKindGet,poleIndexKindElem]
  rw [sum_fin66]
  norm_num [poleIndexKind] <;> ring

private theorem semanticWide121 (x : ℕ→ℚ) (one : x 0=1) (h : (((x 404) + (x 405) + (x 406) + (x 407) + (x 408) + (x 409) + (x 410) + (x 411) + (x 412) + (x 413) + (x 414) + (x 415) + (x 416) + (x 417) + (x 418) + (x 419) + (x 420) + (x 421) + (x 422) + (x 423) + (x 424) + (x 425) + (x 426) + (x 427) + (x 428) + (x 429) + (x 430) + (x 431) + (x 432) + (x 433) + (x 434) + (x 435) + (x 436) + (x 437) + (x 438) + (x 439) + (x 440) + (x 441) + (x 442) + (x 443) + (x 444) + (x 445) + (x 446) + (x 447) + (x 448) + (x 449) + (x 450) + (x 451) + (x 452) + (x 453) + (x 454) + (x 455) + (x 456) + (x 457) + (x 458) + (x 459) + (x 460) + (x 461) + (x 462) + (x 463) + (x 464) + (x 465) + (x 466) + (x 467) + (x 468) + (x 469) + (x 470) + (x 471) + (x 472) + (x 473) + (x 474) + (x 475) + (x 476) + (x 482) + (x 488) + (x 494) + (x 500) + (x 506) + (x 512) + (x 518) + (x 524) + (x 530) + (x 536) + (x 542) + (x 548) + (x 554) + (x 560) + (x 566) + (x 572) + (x 578) + (x 584) + (x 590) + (x 596) + (x 602) + (x 603) + (x 604) + (x 605) + (x 606) + (x 607) + (x 608) + (x 609) + (x 610) + (x 611) + (x 612) + (x 613) + (x 614) + (x 615) + (x 616) + (x 617) + (x 618) + (x 619) + (x 620) + (x 621) + (x 622) + (x 623) + (x 624) + (x 625) + (x 629) + (x 630) + (x 631) + (x 632) + (x 633) + (x 634) + (x 635) + (x 636) + (x 637) + (x 638) + (x 639) + (x 640) + (x 641) + (x 642) + (x 643) + (x 644) + (x 645) + (x 646) + (x 647) + (x 648) + (x 649) + (x 650) + (x 651) + (x 652) + (x 653) + (x 654) + (x 655) + (x 656) + (x 657) + (x 658) + (x 659) + (x 660) + (x 661) + (x 662) + (x 663) + (x 664) + (x 665) + (x 666) + (x 667) + (x 668) + (x 669) + (x 670) + (x 671) + (x 672) + (x 673) + (x 674) + (x 675) + (x 676) + (x 677) + (x 678) + (x 679) + (x 680) + (x 681) + (x 682) + (x 683) + (x 684) + (x 685) + (x 686) + (x 687) + (x 688) + (x 689) + (x 690) + (x 691) + (x 692) + (x 693) + (x 694) + (x 695) + (x 696) + (x 697) + (x 698) + (x 699) + (x 700) + (x 706) + (x 712) + (x 718) + (x 724) + (x 730) + (x 736) + (x 742) + (x 748) + (x 754) + (x 760) + (x 766) + (x 772) + (x 778) + (x 784) + (x 790) + (x 796) + (x 802) + (x 808) + (x 814) + (x 820) + (x 826) + (x 827) + (x 828) + (x 829) + (x 830) + (x 831) + (x 832) + (x 833) + (x 834) + (x 835) + (x 836) + (x 837) + (x 838) + (x 839) + (x 840) + (x 841) + (x 842) + (x 843) + (x 844) + (x 845) + (x 846) + (x 847) + (x 851)) ≤ (x 10))) :
    positiveBeta3.Holds x 121 := by
  change r121.Holds x
  norm_num [r121,Row.Holds,Form.eval,one]
  linarith only [h]

theorem packedWide121 {v : Fin 4} (P : PackedInput v) (hm : v=3) (table : Fin 49→ℚ)
    (empty629 : P.scalar 629=0)
    (empty851 : P.scalar 851=0)
    (budget : ((packedOriginalCost P 1+packedOriginalCost P 2:ℤ):ℚ)≤P.scalar 10) : positiveBeta3.Holds (packedPoint P hm table) 121 := by
  subst v
  apply semanticWide121 (packedPoint P rfl table) (Table.overlay_zero Table.positiveBeta3.tableSlot table (packedBase P rfl))
  change (((packedPoint P rfl table 404) + (packedPoint P rfl table 405) + (packedPoint P rfl table 406) + (packedPoint P rfl table 407) + (packedPoint P rfl table 408) + (packedPoint P rfl table 409) + (packedPoint P rfl table 410) + (packedPoint P rfl table 411) + (packedPoint P rfl table 412) + (packedPoint P rfl table 413) + (packedPoint P rfl table 414) + (packedPoint P rfl table 415) + (packedPoint P rfl table 416) + (packedPoint P rfl table 417) + (packedPoint P rfl table 418) + (packedPoint P rfl table 419) + (packedPoint P rfl table 420) + (packedPoint P rfl table 421) + (packedPoint P rfl table 422) + (packedPoint P rfl table 423) + (packedPoint P rfl table 424) + (packedPoint P rfl table 425) + (packedPoint P rfl table 426) + (packedPoint P rfl table 427) + (packedPoint P rfl table 428) + (packedPoint P rfl table 429) + (packedPoint P rfl table 430) + (packedPoint P rfl table 431) + (packedPoint P rfl table 432) + (packedPoint P rfl table 433) + (packedPoint P rfl table 434) + (packedPoint P rfl table 435) + (packedPoint P rfl table 436) + (packedPoint P rfl table 437) + (packedPoint P rfl table 438) + (packedPoint P rfl table 439) + (packedPoint P rfl table 440) + (packedPoint P rfl table 441) + (packedPoint P rfl table 442) + (packedPoint P rfl table 443) + (packedPoint P rfl table 444) + (packedPoint P rfl table 445) + (packedPoint P rfl table 446) + (packedPoint P rfl table 447) + (packedPoint P rfl table 448) + (packedPoint P rfl table 449) + (packedPoint P rfl table 450) + (packedPoint P rfl table 451) + (packedPoint P rfl table 452) + (packedPoint P rfl table 453) + (packedPoint P rfl table 454) + (packedPoint P rfl table 455) + (packedPoint P rfl table 456) + (packedPoint P rfl table 457) + (packedPoint P rfl table 458) + (packedPoint P rfl table 459) + (packedPoint P rfl table 460) + (packedPoint P rfl table 461) + (packedPoint P rfl table 462) + (packedPoint P rfl table 463) + (packedPoint P rfl table 464) + (packedPoint P rfl table 465) + (packedPoint P rfl table 466) + (packedPoint P rfl table 467) + (packedPoint P rfl table 468) + (packedPoint P rfl table 469) + (packedPoint P rfl table 470) + (packedPoint P rfl table 471) + (packedPoint P rfl table 472) + (packedPoint P rfl table 473) + (packedPoint P rfl table 474) + (packedPoint P rfl table 475) + (packedPoint P rfl table 476) + (packedPoint P rfl table 482) + (packedPoint P rfl table 488) + (packedPoint P rfl table 494) + (packedPoint P rfl table 500) + (packedPoint P rfl table 506) + (packedPoint P rfl table 512) + (packedPoint P rfl table 518) + (packedPoint P rfl table 524) + (packedPoint P rfl table 530) + (packedPoint P rfl table 536) + (packedPoint P rfl table 542) + (packedPoint P rfl table 548) + (packedPoint P rfl table 554) + (packedPoint P rfl table 560) + (packedPoint P rfl table 566) + (packedPoint P rfl table 572) + (packedPoint P rfl table 578) + (packedPoint P rfl table 584) + (packedPoint P rfl table 590) + (packedPoint P rfl table 596) + (packedPoint P rfl table 602) + (packedPoint P rfl table 603) + (packedPoint P rfl table 604) + (packedPoint P rfl table 605) + (packedPoint P rfl table 606) + (packedPoint P rfl table 607) + (packedPoint P rfl table 608) + (packedPoint P rfl table 609) + (packedPoint P rfl table 610) + (packedPoint P rfl table 611) + (packedPoint P rfl table 612) + (packedPoint P rfl table 613) + (packedPoint P rfl table 614) + (packedPoint P rfl table 615) + (packedPoint P rfl table 616) + (packedPoint P rfl table 617) + (packedPoint P rfl table 618) + (packedPoint P rfl table 619) + (packedPoint P rfl table 620) + (packedPoint P rfl table 621) + (packedPoint P rfl table 622) + (packedPoint P rfl table 623) + (packedPoint P rfl table 624) + (packedPoint P rfl table 625) + (packedPoint P rfl table 629) + (packedPoint P rfl table 630) + (packedPoint P rfl table 631) + (packedPoint P rfl table 632) + (packedPoint P rfl table 633) + (packedPoint P rfl table 634) + (packedPoint P rfl table 635) + (packedPoint P rfl table 636) + (packedPoint P rfl table 637) + (packedPoint P rfl table 638) + (packedPoint P rfl table 639) + (packedPoint P rfl table 640) + (packedPoint P rfl table 641) + (packedPoint P rfl table 642) + (packedPoint P rfl table 643) + (packedPoint P rfl table 644) + (packedPoint P rfl table 645) + (packedPoint P rfl table 646) + (packedPoint P rfl table 647) + (packedPoint P rfl table 648) + (packedPoint P rfl table 649) + (packedPoint P rfl table 650) + (packedPoint P rfl table 651) + (packedPoint P rfl table 652) + (packedPoint P rfl table 653) + (packedPoint P rfl table 654) + (packedPoint P rfl table 655) + (packedPoint P rfl table 656) + (packedPoint P rfl table 657) + (packedPoint P rfl table 658) + (packedPoint P rfl table 659) + (packedPoint P rfl table 660) + (packedPoint P rfl table 661) + (packedPoint P rfl table 662) + (packedPoint P rfl table 663) + (packedPoint P rfl table 664) + (packedPoint P rfl table 665) + (packedPoint P rfl table 666) + (packedPoint P rfl table 667) + (packedPoint P rfl table 668) + (packedPoint P rfl table 669) + (packedPoint P rfl table 670) + (packedPoint P rfl table 671) + (packedPoint P rfl table 672) + (packedPoint P rfl table 673) + (packedPoint P rfl table 674) + (packedPoint P rfl table 675) + (packedPoint P rfl table 676) + (packedPoint P rfl table 677) + (packedPoint P rfl table 678) + (packedPoint P rfl table 679) + (packedPoint P rfl table 680) + (packedPoint P rfl table 681) + (packedPoint P rfl table 682) + (packedPoint P rfl table 683) + (packedPoint P rfl table 684) + (packedPoint P rfl table 685) + (packedPoint P rfl table 686) + (packedPoint P rfl table 687) + (packedPoint P rfl table 688) + (packedPoint P rfl table 689) + (packedPoint P rfl table 690) + (packedPoint P rfl table 691) + (packedPoint P rfl table 692) + (packedPoint P rfl table 693) + (packedPoint P rfl table 694) + (packedPoint P rfl table 695) + (packedPoint P rfl table 696) + (packedPoint P rfl table 697) + (packedPoint P rfl table 698) + (packedPoint P rfl table 699) + (packedPoint P rfl table 700) + (packedPoint P rfl table 706) + (packedPoint P rfl table 712) + (packedPoint P rfl table 718) + (packedPoint P rfl table 724) + (packedPoint P rfl table 730) + (packedPoint P rfl table 736) + (packedPoint P rfl table 742) + (packedPoint P rfl table 748) + (packedPoint P rfl table 754) + (packedPoint P rfl table 760) + (packedPoint P rfl table 766) + (packedPoint P rfl table 772) + (packedPoint P rfl table 778) + (packedPoint P rfl table 784) + (packedPoint P rfl table 790) + (packedPoint P rfl table 796) + (packedPoint P rfl table 802) + (packedPoint P rfl table 808) + (packedPoint P rfl table 814) + (packedPoint P rfl table 820) + (packedPoint P rfl table 826) + (packedPoint P rfl table 827) + (packedPoint P rfl table 828) + (packedPoint P rfl table 829) + (packedPoint P rfl table 830) + (packedPoint P rfl table 831) + (packedPoint P rfl table 832) + (packedPoint P rfl table 833) + (packedPoint P rfl table 834) + (packedPoint P rfl table 835) + (packedPoint P rfl table 836) + (packedPoint P rfl table 837) + (packedPoint P rfl table 838) + (packedPoint P rfl table 839) + (packedPoint P rfl table 840) + (packedPoint P rfl table 841) + (packedPoint P rfl table 842) + (packedPoint P rfl table 843) + (packedPoint P rfl table 844) + (packedPoint P rfl table 845) + (packedPoint P rfl table 846) + (packedPoint P rfl table 847) + (packedPoint P rfl table 851)) ≤ (packedPoint P rfl table 10))
  have at851 : packedPoint P rfl table 851=P.scalar 851 := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=851 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (851:ℕ)≠0),dite_eq_right none]
    rfl
  have at629 : packedPoint P rfl table 629=P.scalar 629 := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=629 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (629:ℕ)≠0),dite_eq_right none]
    rfl
  have at630 : packedPoint P rfl table 630=(P.nodeColumn .B ⟨0,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=630 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (630:ℕ)≠0),dite_eq_right none]
    rfl
  have at631 : packedPoint P rfl table 631=(P.nodeColumn .B ⟨1,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=631 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (631:ℕ)≠0),dite_eq_right none]
    rfl
  have at640 : packedPoint P rfl table 640=(P.nodeColumn .B ⟨10,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=640 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (640:ℕ)≠0),dite_eq_right none]
    rfl
  have at641 : packedPoint P rfl table 641=(P.nodeColumn .B ⟨11,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=641 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (641:ℕ)≠0),dite_eq_right none]
    rfl
  have at642 : packedPoint P rfl table 642=(P.nodeColumn .B ⟨12,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=642 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (642:ℕ)≠0),dite_eq_right none]
    rfl
  have at643 : packedPoint P rfl table 643=(P.nodeColumn .B ⟨13,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=643 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (643:ℕ)≠0),dite_eq_right none]
    rfl
  have at644 : packedPoint P rfl table 644=(P.nodeColumn .B ⟨14,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=644 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (644:ℕ)≠0),dite_eq_right none]
    rfl
  have at645 : packedPoint P rfl table 645=(P.nodeColumn .B ⟨15,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=645 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (645:ℕ)≠0),dite_eq_right none]
    rfl
  have at646 : packedPoint P rfl table 646=(P.nodeColumn .B ⟨16,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=646 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (646:ℕ)≠0),dite_eq_right none]
    rfl
  have at647 : packedPoint P rfl table 647=(P.nodeColumn .B ⟨17,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=647 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (647:ℕ)≠0),dite_eq_right none]
    rfl
  have at648 : packedPoint P rfl table 648=(P.nodeColumn .B ⟨18,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=648 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (648:ℕ)≠0),dite_eq_right none]
    rfl
  have at649 : packedPoint P rfl table 649=(P.nodeColumn .B ⟨19,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=649 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (649:ℕ)≠0),dite_eq_right none]
    rfl
  have at632 : packedPoint P rfl table 632=(P.nodeColumn .B ⟨2,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=632 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (632:ℕ)≠0),dite_eq_right none]
    rfl
  have at650 : packedPoint P rfl table 650=(P.nodeColumn .B ⟨20,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=650 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (650:ℕ)≠0),dite_eq_right none]
    rfl
  have at651 : packedPoint P rfl table 651=(P.nodeColumn .B ⟨21,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=651 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (651:ℕ)≠0),dite_eq_right none]
    rfl
  have at652 : packedPoint P rfl table 652=(P.nodeColumn .B ⟨22,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=652 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (652:ℕ)≠0),dite_eq_right none]
    rfl
  have at653 : packedPoint P rfl table 653=(P.nodeColumn .B ⟨23,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=653 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (653:ℕ)≠0),dite_eq_right none]
    rfl
  have at654 : packedPoint P rfl table 654=(P.nodeColumn .B ⟨24,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=654 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (654:ℕ)≠0),dite_eq_right none]
    rfl
  have at655 : packedPoint P rfl table 655=(P.nodeColumn .B ⟨25,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=655 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (655:ℕ)≠0),dite_eq_right none]
    rfl
  have at656 : packedPoint P rfl table 656=(P.nodeColumn .B ⟨26,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=656 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (656:ℕ)≠0),dite_eq_right none]
    rfl
  have at657 : packedPoint P rfl table 657=(P.nodeColumn .B ⟨27,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=657 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (657:ℕ)≠0),dite_eq_right none]
    rfl
  have at658 : packedPoint P rfl table 658=(P.nodeColumn .B ⟨28,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=658 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (658:ℕ)≠0),dite_eq_right none]
    rfl
  have at659 : packedPoint P rfl table 659=(P.nodeColumn .B ⟨29,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=659 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (659:ℕ)≠0),dite_eq_right none]
    rfl
  have at633 : packedPoint P rfl table 633=(P.nodeColumn .B ⟨3,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=633 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (633:ℕ)≠0),dite_eq_right none]
    rfl
  have at660 : packedPoint P rfl table 660=(P.nodeColumn .B ⟨30,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=660 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (660:ℕ)≠0),dite_eq_right none]
    rfl
  have at661 : packedPoint P rfl table 661=(P.nodeColumn .B ⟨31,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=661 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (661:ℕ)≠0),dite_eq_right none]
    rfl
  have at662 : packedPoint P rfl table 662=(P.nodeColumn .B ⟨32,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=662 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (662:ℕ)≠0),dite_eq_right none]
    rfl
  have at663 : packedPoint P rfl table 663=(P.nodeColumn .B ⟨33,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=663 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (663:ℕ)≠0),dite_eq_right none]
    rfl
  have at664 : packedPoint P rfl table 664=(P.nodeColumn .B ⟨34,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=664 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (664:ℕ)≠0),dite_eq_right none]
    rfl
  have at665 : packedPoint P rfl table 665=(P.nodeColumn .B ⟨35,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=665 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (665:ℕ)≠0),dite_eq_right none]
    rfl
  have at666 : packedPoint P rfl table 666=(P.nodeColumn .B ⟨36,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=666 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (666:ℕ)≠0),dite_eq_right none]
    rfl
  have at667 : packedPoint P rfl table 667=(P.nodeColumn .B ⟨37,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=667 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (667:ℕ)≠0),dite_eq_right none]
    rfl
  have at668 : packedPoint P rfl table 668=(P.nodeColumn .B ⟨38,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=668 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (668:ℕ)≠0),dite_eq_right none]
    rfl
  have at669 : packedPoint P rfl table 669=(P.nodeColumn .B ⟨39,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=669 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (669:ℕ)≠0),dite_eq_right none]
    rfl
  have at634 : packedPoint P rfl table 634=(P.nodeColumn .B ⟨4,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=634 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (634:ℕ)≠0),dite_eq_right none]
    rfl
  have at670 : packedPoint P rfl table 670=(P.nodeColumn .B ⟨40,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=670 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (670:ℕ)≠0),dite_eq_right none]
    rfl
  have at671 : packedPoint P rfl table 671=(P.nodeColumn .B ⟨41,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=671 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (671:ℕ)≠0),dite_eq_right none]
    rfl
  have at672 : packedPoint P rfl table 672=(P.nodeColumn .B ⟨42,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=672 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (672:ℕ)≠0),dite_eq_right none]
    rfl
  have at673 : packedPoint P rfl table 673=(P.nodeColumn .B ⟨43,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=673 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (673:ℕ)≠0),dite_eq_right none]
    rfl
  have at674 : packedPoint P rfl table 674=(P.nodeColumn .B ⟨44,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=674 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (674:ℕ)≠0),dite_eq_right none]
    rfl
  have at675 : packedPoint P rfl table 675=(P.nodeColumn .B ⟨45,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=675 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (675:ℕ)≠0),dite_eq_right none]
    rfl
  have at676 : packedPoint P rfl table 676=(P.nodeColumn .B ⟨46,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=676 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (676:ℕ)≠0),dite_eq_right none]
    rfl
  have at677 : packedPoint P rfl table 677=(P.nodeColumn .B ⟨47,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=677 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (677:ℕ)≠0),dite_eq_right none]
    rfl
  have at678 : packedPoint P rfl table 678=(P.nodeColumn .B ⟨48,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=678 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (678:ℕ)≠0),dite_eq_right none]
    rfl
  have at679 : packedPoint P rfl table 679=(P.nodeColumn .B ⟨49,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=679 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (679:ℕ)≠0),dite_eq_right none]
    rfl
  have at635 : packedPoint P rfl table 635=(P.nodeColumn .B ⟨5,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=635 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (635:ℕ)≠0),dite_eq_right none]
    rfl
  have at680 : packedPoint P rfl table 680=(P.nodeColumn .B ⟨50,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=680 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (680:ℕ)≠0),dite_eq_right none]
    rfl
  have at681 : packedPoint P rfl table 681=(P.nodeColumn .B ⟨51,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=681 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (681:ℕ)≠0),dite_eq_right none]
    rfl
  have at682 : packedPoint P rfl table 682=(P.nodeColumn .B ⟨52,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=682 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (682:ℕ)≠0),dite_eq_right none]
    rfl
  have at683 : packedPoint P rfl table 683=(P.nodeColumn .B ⟨53,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=683 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (683:ℕ)≠0),dite_eq_right none]
    rfl
  have at684 : packedPoint P rfl table 684=(P.nodeColumn .B ⟨54,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=684 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (684:ℕ)≠0),dite_eq_right none]
    rfl
  have at685 : packedPoint P rfl table 685=(P.nodeColumn .B ⟨55,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=685 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (685:ℕ)≠0),dite_eq_right none]
    rfl
  have at686 : packedPoint P rfl table 686=(P.nodeColumn .B ⟨56,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=686 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (686:ℕ)≠0),dite_eq_right none]
    rfl
  have at687 : packedPoint P rfl table 687=(P.nodeColumn .B ⟨57,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=687 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (687:ℕ)≠0),dite_eq_right none]
    rfl
  have at688 : packedPoint P rfl table 688=(P.nodeColumn .B ⟨58,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=688 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (688:ℕ)≠0),dite_eq_right none]
    rfl
  have at689 : packedPoint P rfl table 689=(P.nodeColumn .B ⟨59,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=689 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (689:ℕ)≠0),dite_eq_right none]
    rfl
  have at636 : packedPoint P rfl table 636=(P.nodeColumn .B ⟨6,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=636 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (636:ℕ)≠0),dite_eq_right none]
    rfl
  have at690 : packedPoint P rfl table 690=(P.nodeColumn .B ⟨60,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=690 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (690:ℕ)≠0),dite_eq_right none]
    rfl
  have at691 : packedPoint P rfl table 691=(P.nodeColumn .B ⟨61,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=691 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (691:ℕ)≠0),dite_eq_right none]
    rfl
  have at692 : packedPoint P rfl table 692=(P.nodeColumn .B ⟨62,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=692 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (692:ℕ)≠0),dite_eq_right none]
    rfl
  have at693 : packedPoint P rfl table 693=(P.nodeColumn .B ⟨63,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=693 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (693:ℕ)≠0),dite_eq_right none]
    rfl
  have at694 : packedPoint P rfl table 694=(P.nodeColumn .B ⟨64,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=694 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (694:ℕ)≠0),dite_eq_right none]
    rfl
  have at695 : packedPoint P rfl table 695=(P.nodeColumn .B ⟨65,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=695 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (695:ℕ)≠0),dite_eq_right none]
    rfl
  have at696 : packedPoint P rfl table 696=(P.nodeColumn .B ⟨66,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=696 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (696:ℕ)≠0),dite_eq_right none]
    rfl
  have at697 : packedPoint P rfl table 697=(P.nodeColumn .B ⟨67,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=697 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (697:ℕ)≠0),dite_eq_right none]
    rfl
  have at698 : packedPoint P rfl table 698=(P.nodeColumn .B ⟨68,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=698 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (698:ℕ)≠0),dite_eq_right none]
    rfl
  have at699 : packedPoint P rfl table 699=(P.nodeColumn .B ⟨69,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=699 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (699:ℕ)≠0),dite_eq_right none]
    rfl
  have at637 : packedPoint P rfl table 637=(P.nodeColumn .B ⟨7,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=637 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (637:ℕ)≠0),dite_eq_right none]
    rfl
  have at638 : packedPoint P rfl table 638=(P.nodeColumn .B ⟨8,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=638 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (638:ℕ)≠0),dite_eq_right none]
    rfl
  have at639 : packedPoint P rfl table 639=(P.nodeColumn .B ⟨9,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=639 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (639:ℕ)≠0),dite_eq_right none]
    rfl
  have at404 : packedPoint P rfl table 404=(P.nodeColumn .T ⟨0,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=404 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (404:ℕ)≠0),dite_eq_right none]
    rfl
  have at405 : packedPoint P rfl table 405=(P.nodeColumn .T ⟨1,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=405 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (405:ℕ)≠0),dite_eq_right none]
    rfl
  have at414 : packedPoint P rfl table 414=(P.nodeColumn .T ⟨10,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=414 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (414:ℕ)≠0),dite_eq_right none]
    rfl
  have at415 : packedPoint P rfl table 415=(P.nodeColumn .T ⟨11,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=415 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (415:ℕ)≠0),dite_eq_right none]
    rfl
  have at416 : packedPoint P rfl table 416=(P.nodeColumn .T ⟨12,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=416 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (416:ℕ)≠0),dite_eq_right none]
    rfl
  have at417 : packedPoint P rfl table 417=(P.nodeColumn .T ⟨13,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=417 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (417:ℕ)≠0),dite_eq_right none]
    rfl
  have at418 : packedPoint P rfl table 418=(P.nodeColumn .T ⟨14,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=418 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (418:ℕ)≠0),dite_eq_right none]
    rfl
  have at419 : packedPoint P rfl table 419=(P.nodeColumn .T ⟨15,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=419 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (419:ℕ)≠0),dite_eq_right none]
    rfl
  have at420 : packedPoint P rfl table 420=(P.nodeColumn .T ⟨16,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=420 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (420:ℕ)≠0),dite_eq_right none]
    rfl
  have at421 : packedPoint P rfl table 421=(P.nodeColumn .T ⟨17,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=421 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (421:ℕ)≠0),dite_eq_right none]
    rfl
  have at422 : packedPoint P rfl table 422=(P.nodeColumn .T ⟨18,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=422 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (422:ℕ)≠0),dite_eq_right none]
    rfl
  have at423 : packedPoint P rfl table 423=(P.nodeColumn .T ⟨19,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=423 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (423:ℕ)≠0),dite_eq_right none]
    rfl
  have at406 : packedPoint P rfl table 406=(P.nodeColumn .T ⟨2,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=406 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (406:ℕ)≠0),dite_eq_right none]
    rfl
  have at424 : packedPoint P rfl table 424=(P.nodeColumn .T ⟨20,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=424 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (424:ℕ)≠0),dite_eq_right none]
    rfl
  have at425 : packedPoint P rfl table 425=(P.nodeColumn .T ⟨21,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=425 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (425:ℕ)≠0),dite_eq_right none]
    rfl
  have at426 : packedPoint P rfl table 426=(P.nodeColumn .T ⟨22,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=426 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (426:ℕ)≠0),dite_eq_right none]
    rfl
  have at427 : packedPoint P rfl table 427=(P.nodeColumn .T ⟨23,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=427 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (427:ℕ)≠0),dite_eq_right none]
    rfl
  have at428 : packedPoint P rfl table 428=(P.nodeColumn .T ⟨24,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=428 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (428:ℕ)≠0),dite_eq_right none]
    rfl
  have at429 : packedPoint P rfl table 429=(P.nodeColumn .T ⟨25,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=429 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (429:ℕ)≠0),dite_eq_right none]
    rfl
  have at430 : packedPoint P rfl table 430=(P.nodeColumn .T ⟨26,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=430 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (430:ℕ)≠0),dite_eq_right none]
    rfl
  have at431 : packedPoint P rfl table 431=(P.nodeColumn .T ⟨27,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=431 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (431:ℕ)≠0),dite_eq_right none]
    rfl
  have at432 : packedPoint P rfl table 432=(P.nodeColumn .T ⟨28,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=432 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (432:ℕ)≠0),dite_eq_right none]
    rfl
  have at433 : packedPoint P rfl table 433=(P.nodeColumn .T ⟨29,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=433 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (433:ℕ)≠0),dite_eq_right none]
    rfl
  have at407 : packedPoint P rfl table 407=(P.nodeColumn .T ⟨3,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=407 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (407:ℕ)≠0),dite_eq_right none]
    rfl
  have at434 : packedPoint P rfl table 434=(P.nodeColumn .T ⟨30,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=434 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (434:ℕ)≠0),dite_eq_right none]
    rfl
  have at435 : packedPoint P rfl table 435=(P.nodeColumn .T ⟨31,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=435 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (435:ℕ)≠0),dite_eq_right none]
    rfl
  have at436 : packedPoint P rfl table 436=(P.nodeColumn .T ⟨32,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=436 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (436:ℕ)≠0),dite_eq_right none]
    rfl
  have at437 : packedPoint P rfl table 437=(P.nodeColumn .T ⟨33,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=437 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (437:ℕ)≠0),dite_eq_right none]
    rfl
  have at438 : packedPoint P rfl table 438=(P.nodeColumn .T ⟨34,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=438 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (438:ℕ)≠0),dite_eq_right none]
    rfl
  have at439 : packedPoint P rfl table 439=(P.nodeColumn .T ⟨35,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=439 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (439:ℕ)≠0),dite_eq_right none]
    rfl
  have at440 : packedPoint P rfl table 440=(P.nodeColumn .T ⟨36,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=440 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (440:ℕ)≠0),dite_eq_right none]
    rfl
  have at441 : packedPoint P rfl table 441=(P.nodeColumn .T ⟨37,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=441 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (441:ℕ)≠0),dite_eq_right none]
    rfl
  have at442 : packedPoint P rfl table 442=(P.nodeColumn .T ⟨38,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=442 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (442:ℕ)≠0),dite_eq_right none]
    rfl
  have at443 : packedPoint P rfl table 443=(P.nodeColumn .T ⟨39,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=443 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (443:ℕ)≠0),dite_eq_right none]
    rfl
  have at408 : packedPoint P rfl table 408=(P.nodeColumn .T ⟨4,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=408 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (408:ℕ)≠0),dite_eq_right none]
    rfl
  have at444 : packedPoint P rfl table 444=(P.nodeColumn .T ⟨40,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=444 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (444:ℕ)≠0),dite_eq_right none]
    rfl
  have at445 : packedPoint P rfl table 445=(P.nodeColumn .T ⟨41,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=445 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (445:ℕ)≠0),dite_eq_right none]
    rfl
  have at446 : packedPoint P rfl table 446=(P.nodeColumn .T ⟨42,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=446 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (446:ℕ)≠0),dite_eq_right none]
    rfl
  have at447 : packedPoint P rfl table 447=(P.nodeColumn .T ⟨43,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=447 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (447:ℕ)≠0),dite_eq_right none]
    rfl
  have at448 : packedPoint P rfl table 448=(P.nodeColumn .T ⟨44,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=448 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (448:ℕ)≠0),dite_eq_right none]
    rfl
  have at449 : packedPoint P rfl table 449=(P.nodeColumn .T ⟨45,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=449 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (449:ℕ)≠0),dite_eq_right none]
    rfl
  have at450 : packedPoint P rfl table 450=(P.nodeColumn .T ⟨46,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=450 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (450:ℕ)≠0),dite_eq_right none]
    rfl
  have at451 : packedPoint P rfl table 451=(P.nodeColumn .T ⟨47,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=451 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (451:ℕ)≠0),dite_eq_right none]
    rfl
  have at452 : packedPoint P rfl table 452=(P.nodeColumn .T ⟨48,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=452 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (452:ℕ)≠0),dite_eq_right none]
    rfl
  have at453 : packedPoint P rfl table 453=(P.nodeColumn .T ⟨49,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=453 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (453:ℕ)≠0),dite_eq_right none]
    rfl
  have at409 : packedPoint P rfl table 409=(P.nodeColumn .T ⟨5,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=409 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (409:ℕ)≠0),dite_eq_right none]
    rfl
  have at454 : packedPoint P rfl table 454=(P.nodeColumn .T ⟨50,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=454 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (454:ℕ)≠0),dite_eq_right none]
    rfl
  have at455 : packedPoint P rfl table 455=(P.nodeColumn .T ⟨51,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=455 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (455:ℕ)≠0),dite_eq_right none]
    rfl
  have at456 : packedPoint P rfl table 456=(P.nodeColumn .T ⟨52,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=456 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (456:ℕ)≠0),dite_eq_right none]
    rfl
  have at457 : packedPoint P rfl table 457=(P.nodeColumn .T ⟨53,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=457 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (457:ℕ)≠0),dite_eq_right none]
    rfl
  have at458 : packedPoint P rfl table 458=(P.nodeColumn .T ⟨54,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=458 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (458:ℕ)≠0),dite_eq_right none]
    rfl
  have at459 : packedPoint P rfl table 459=(P.nodeColumn .T ⟨55,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=459 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (459:ℕ)≠0),dite_eq_right none]
    rfl
  have at460 : packedPoint P rfl table 460=(P.nodeColumn .T ⟨56,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=460 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (460:ℕ)≠0),dite_eq_right none]
    rfl
  have at461 : packedPoint P rfl table 461=(P.nodeColumn .T ⟨57,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=461 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (461:ℕ)≠0),dite_eq_right none]
    rfl
  have at462 : packedPoint P rfl table 462=(P.nodeColumn .T ⟨58,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=462 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (462:ℕ)≠0),dite_eq_right none]
    rfl
  have at463 : packedPoint P rfl table 463=(P.nodeColumn .T ⟨59,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=463 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (463:ℕ)≠0),dite_eq_right none]
    rfl
  have at410 : packedPoint P rfl table 410=(P.nodeColumn .T ⟨6,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=410 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (410:ℕ)≠0),dite_eq_right none]
    rfl
  have at464 : packedPoint P rfl table 464=(P.nodeColumn .T ⟨60,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=464 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (464:ℕ)≠0),dite_eq_right none]
    rfl
  have at465 : packedPoint P rfl table 465=(P.nodeColumn .T ⟨61,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=465 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (465:ℕ)≠0),dite_eq_right none]
    rfl
  have at466 : packedPoint P rfl table 466=(P.nodeColumn .T ⟨62,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=466 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (466:ℕ)≠0),dite_eq_right none]
    rfl
  have at467 : packedPoint P rfl table 467=(P.nodeColumn .T ⟨63,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=467 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (467:ℕ)≠0),dite_eq_right none]
    rfl
  have at468 : packedPoint P rfl table 468=(P.nodeColumn .T ⟨64,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=468 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (468:ℕ)≠0),dite_eq_right none]
    rfl
  have at469 : packedPoint P rfl table 469=(P.nodeColumn .T ⟨65,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=469 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (469:ℕ)≠0),dite_eq_right none]
    rfl
  have at470 : packedPoint P rfl table 470=(P.nodeColumn .T ⟨66,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=470 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (470:ℕ)≠0),dite_eq_right none]
    rfl
  have at471 : packedPoint P rfl table 471=(P.nodeColumn .T ⟨67,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=471 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (471:ℕ)≠0),dite_eq_right none]
    rfl
  have at472 : packedPoint P rfl table 472=(P.nodeColumn .T ⟨68,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=472 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (472:ℕ)≠0),dite_eq_right none]
    rfl
  have at473 : packedPoint P rfl table 473=(P.nodeColumn .T ⟨69,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=473 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (473:ℕ)≠0),dite_eq_right none]
    rfl
  have at411 : packedPoint P rfl table 411=(P.nodeColumn .T ⟨7,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=411 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (411:ℕ)≠0),dite_eq_right none]
    rfl
  have at474 : packedPoint P rfl table 474=(P.nodeColumn .T ⟨70,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=474 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (474:ℕ)≠0),dite_eq_right none]
    rfl
  have at475 : packedPoint P rfl table 475=(P.nodeColumn .T ⟨71,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=475 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (475:ℕ)≠0),dite_eq_right none]
    rfl
  have at412 : packedPoint P rfl table 412=(P.nodeColumn .T ⟨8,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=412 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (412:ℕ)≠0),dite_eq_right none]
    rfl
  have at413 : packedPoint P rfl table 413=(P.nodeColumn .T ⟨9,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=413 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (413:ℕ)≠0),dite_eq_right none]
    rfl
  have at826 : packedPoint P rfl table 826=(P.nodePole (nodePaletteIndex 45) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=826 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (826:ℕ)≠0),dite_eq_right none]
    rfl
  have at827 : packedPoint P rfl table 827=(P.nodePole (nodePaletteIndex 46) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=827 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (827:ℕ)≠0),dite_eq_right none]
    rfl
  have at836 : packedPoint P rfl table 836=(P.nodePole (nodePaletteIndex 55) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=836 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (836:ℕ)≠0),dite_eq_right none]
    rfl
  have at837 : packedPoint P rfl table 837=(P.nodePole (nodePaletteIndex 56) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=837 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (837:ℕ)≠0),dite_eq_right none]
    rfl
  have at838 : packedPoint P rfl table 838=(P.nodePole (nodePaletteIndex 57) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=838 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (838:ℕ)≠0),dite_eq_right none]
    rfl
  have at839 : packedPoint P rfl table 839=(P.nodePole (nodePaletteIndex 58) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=839 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (839:ℕ)≠0),dite_eq_right none]
    rfl
  have at840 : packedPoint P rfl table 840=(P.nodePole (nodePaletteIndex 59) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=840 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (840:ℕ)≠0),dite_eq_right none]
    rfl
  have at841 : packedPoint P rfl table 841=(P.nodePole (nodePaletteIndex 60) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=841 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (841:ℕ)≠0),dite_eq_right none]
    rfl
  have at842 : packedPoint P rfl table 842=(P.nodePole (nodePaletteIndex 61) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=842 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (842:ℕ)≠0),dite_eq_right none]
    rfl
  have at843 : packedPoint P rfl table 843=(P.nodePole (nodePaletteIndex 62) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=843 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (843:ℕ)≠0),dite_eq_right none]
    rfl
  have at844 : packedPoint P rfl table 844=(P.nodePole (nodePaletteIndex 63) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=844 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (844:ℕ)≠0),dite_eq_right none]
    rfl
  have at845 : packedPoint P rfl table 845=(P.nodePole (nodePaletteIndex 64) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=845 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (845:ℕ)≠0),dite_eq_right none]
    rfl
  have at828 : packedPoint P rfl table 828=(P.nodePole (nodePaletteIndex 47) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=828 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (828:ℕ)≠0),dite_eq_right none]
    rfl
  have at846 : packedPoint P rfl table 846=(P.nodePole (nodePaletteIndex 65) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=846 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (846:ℕ)≠0),dite_eq_right none]
    rfl
  have at829 : packedPoint P rfl table 829=(P.nodePole (nodePaletteIndex 48) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=829 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (829:ℕ)≠0),dite_eq_right none]
    rfl
  have at830 : packedPoint P rfl table 830=(P.nodePole (nodePaletteIndex 49) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=830 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (830:ℕ)≠0),dite_eq_right none]
    rfl
  have at831 : packedPoint P rfl table 831=(P.nodePole (nodePaletteIndex 50) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=831 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (831:ℕ)≠0),dite_eq_right none]
    rfl
  have at832 : packedPoint P rfl table 832=(P.nodePole (nodePaletteIndex 51) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=832 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (832:ℕ)≠0),dite_eq_right none]
    rfl
  have at833 : packedPoint P rfl table 833=(P.nodePole (nodePaletteIndex 52) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=833 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (833:ℕ)≠0),dite_eq_right none]
    rfl
  have at834 : packedPoint P rfl table 834=(P.nodePole (nodePaletteIndex 53) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=834 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (834:ℕ)≠0),dite_eq_right none]
    rfl
  have at835 : packedPoint P rfl table 835=(P.nodePole (nodePaletteIndex 54) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=835 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (835:ℕ)≠0),dite_eq_right none]
    rfl
  have at602 : packedPoint P rfl table 602=(P.nodePole (nodePaletteIndex 22) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=602 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (602:ℕ)≠0),dite_eq_right none]
    rfl
  have at603 : packedPoint P rfl table 603=(P.nodePole (nodePaletteIndex 23) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=603 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (603:ℕ)≠0),dite_eq_right none]
    rfl
  have at612 : packedPoint P rfl table 612=(P.nodePole (nodePaletteIndex 32) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=612 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (612:ℕ)≠0),dite_eq_right none]
    rfl
  have at613 : packedPoint P rfl table 613=(P.nodePole (nodePaletteIndex 33) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=613 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (613:ℕ)≠0),dite_eq_right none]
    rfl
  have at614 : packedPoint P rfl table 614=(P.nodePole (nodePaletteIndex 34) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=614 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (614:ℕ)≠0),dite_eq_right none]
    rfl
  have at615 : packedPoint P rfl table 615=(P.nodePole (nodePaletteIndex 35) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=615 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (615:ℕ)≠0),dite_eq_right none]
    rfl
  have at616 : packedPoint P rfl table 616=(P.nodePole (nodePaletteIndex 36) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=616 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (616:ℕ)≠0),dite_eq_right none]
    rfl
  have at617 : packedPoint P rfl table 617=(P.nodePole (nodePaletteIndex 37) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=617 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (617:ℕ)≠0),dite_eq_right none]
    rfl
  have at618 : packedPoint P rfl table 618=(P.nodePole (nodePaletteIndex 38) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=618 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (618:ℕ)≠0),dite_eq_right none]
    rfl
  have at619 : packedPoint P rfl table 619=(P.nodePole (nodePaletteIndex 39) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=619 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (619:ℕ)≠0),dite_eq_right none]
    rfl
  have at620 : packedPoint P rfl table 620=(P.nodePole (nodePaletteIndex 40) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=620 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (620:ℕ)≠0),dite_eq_right none]
    rfl
  have at621 : packedPoint P rfl table 621=(P.nodePole (nodePaletteIndex 41) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=621 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (621:ℕ)≠0),dite_eq_right none]
    rfl
  have at604 : packedPoint P rfl table 604=(P.nodePole (nodePaletteIndex 24) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=604 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (604:ℕ)≠0),dite_eq_right none]
    rfl
  have at622 : packedPoint P rfl table 622=(P.nodePole (nodePaletteIndex 42) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=622 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (622:ℕ)≠0),dite_eq_right none]
    rfl
  have at623 : packedPoint P rfl table 623=(P.nodePole (nodePaletteIndex 43) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=623 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (623:ℕ)≠0),dite_eq_right none]
    rfl
  have at624 : packedPoint P rfl table 624=(P.nodePole (nodePaletteIndex 44) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=624 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (624:ℕ)≠0),dite_eq_right none]
    rfl
  have at605 : packedPoint P rfl table 605=(P.nodePole (nodePaletteIndex 25) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=605 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (605:ℕ)≠0),dite_eq_right none]
    rfl
  have at606 : packedPoint P rfl table 606=(P.nodePole (nodePaletteIndex 26) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=606 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (606:ℕ)≠0),dite_eq_right none]
    rfl
  have at607 : packedPoint P rfl table 607=(P.nodePole (nodePaletteIndex 27) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=607 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (607:ℕ)≠0),dite_eq_right none]
    rfl
  have at608 : packedPoint P rfl table 608=(P.nodePole (nodePaletteIndex 28) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=608 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (608:ℕ)≠0),dite_eq_right none]
    rfl
  have at609 : packedPoint P rfl table 609=(P.nodePole (nodePaletteIndex 29) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=609 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (609:ℕ)≠0),dite_eq_right none]
    rfl
  have at610 : packedPoint P rfl table 610=(P.nodePole (nodePaletteIndex 30) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=610 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (610:ℕ)≠0),dite_eq_right none]
    rfl
  have at611 : packedPoint P rfl table 611=(P.nodePole (nodePaletteIndex 31) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=611 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (611:ℕ)≠0),dite_eq_right none]
    rfl
  have at10 : packedPoint P rfl table 10=P.scalar 10 := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=10 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (10:ℕ)≠0),dite_eq_right none]
    rfl
  have at847 : packedPoint P rfl table 847=((P.originalBig 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=847 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (847:ℕ)≠0),dite_eq_right none]
    rfl
  have at625 : packedPoint P rfl table 625=((P.originalBig 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=625 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (625:ℕ)≠0),dite_eq_right none]
    rfl
  have at730 : packedPoint P rfl table 730=((P.originalBucket .largeOrder 2 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=730 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (730:ℕ)≠0),dite_eq_right none]
    rfl
  have at724 : packedPoint P rfl table 724=((P.originalBucket .highPole 2 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=724 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (724:ℕ)≠0),dite_eq_right none]
    rfl
  have at718 : packedPoint P rfl table 718=((P.originalBucket .remainder 2 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=718 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (718:ℕ)≠0),dite_eq_right none]
    rfl
  have at748 : packedPoint P rfl table 748=((P.originalBucket .largeOrder 2 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=748 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (748:ℕ)≠0),dite_eq_right none]
    rfl
  have at742 : packedPoint P rfl table 742=((P.originalBucket .highPole 2 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=742 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (742:ℕ)≠0),dite_eq_right none]
    rfl
  have at736 : packedPoint P rfl table 736=((P.originalBucket .remainder 2 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=736 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (736:ℕ)≠0),dite_eq_right none]
    rfl
  have at766 : packedPoint P rfl table 766=((P.originalBucket .largeOrder 2 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=766 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (766:ℕ)≠0),dite_eq_right none]
    rfl
  have at760 : packedPoint P rfl table 760=((P.originalBucket .highPole 2 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=760 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (760:ℕ)≠0),dite_eq_right none]
    rfl
  have at754 : packedPoint P rfl table 754=((P.originalBucket .remainder 2 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=754 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (754:ℕ)≠0),dite_eq_right none]
    rfl
  have at784 : packedPoint P rfl table 784=((P.originalBucket .largeOrder 2 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=784 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (784:ℕ)≠0),dite_eq_right none]
    rfl
  have at778 : packedPoint P rfl table 778=((P.originalBucket .highPole 2 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=778 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (778:ℕ)≠0),dite_eq_right none]
    rfl
  have at772 : packedPoint P rfl table 772=((P.originalBucket .remainder 2 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=772 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (772:ℕ)≠0),dite_eq_right none]
    rfl
  have at802 : packedPoint P rfl table 802=((P.originalBucket .largeOrder 2 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=802 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (802:ℕ)≠0),dite_eq_right none]
    rfl
  have at796 : packedPoint P rfl table 796=((P.originalBucket .highPole 2 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=796 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (796:ℕ)≠0),dite_eq_right none]
    rfl
  have at790 : packedPoint P rfl table 790=((P.originalBucket .remainder 2 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=790 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (790:ℕ)≠0),dite_eq_right none]
    rfl
  have at820 : packedPoint P rfl table 820=((P.originalBucket .largeOrder 2 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=820 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (820:ℕ)≠0),dite_eq_right none]
    rfl
  have at814 : packedPoint P rfl table 814=((P.originalBucket .highPole 2 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=814 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (814:ℕ)≠0),dite_eq_right none]
    rfl
  have at808 : packedPoint P rfl table 808=((P.originalBucket .remainder 2 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=808 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (808:ℕ)≠0),dite_eq_right none]
    rfl
  have at712 : packedPoint P rfl table 712=((P.originalBucket .largeOrder 2 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=712 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (712:ℕ)≠0),dite_eq_right none]
    rfl
  have at706 : packedPoint P rfl table 706=((P.originalBucket .highPole 2 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=706 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (706:ℕ)≠0),dite_eq_right none]
    rfl
  have at700 : packedPoint P rfl table 700=((P.originalBucket .remainder 2 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=700 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (700:ℕ)≠0),dite_eq_right none]
    rfl
  have at506 : packedPoint P rfl table 506=((P.originalBucket .largeOrder 1 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=506 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (506:ℕ)≠0),dite_eq_right none]
    rfl
  have at500 : packedPoint P rfl table 500=((P.originalBucket .highPole 1 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=500 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (500:ℕ)≠0),dite_eq_right none]
    rfl
  have at494 : packedPoint P rfl table 494=((P.originalBucket .remainder 1 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=494 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (494:ℕ)≠0),dite_eq_right none]
    rfl
  have at524 : packedPoint P rfl table 524=((P.originalBucket .largeOrder 1 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=524 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (524:ℕ)≠0),dite_eq_right none]
    rfl
  have at518 : packedPoint P rfl table 518=((P.originalBucket .highPole 1 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=518 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (518:ℕ)≠0),dite_eq_right none]
    rfl
  have at512 : packedPoint P rfl table 512=((P.originalBucket .remainder 1 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=512 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (512:ℕ)≠0),dite_eq_right none]
    rfl
  have at488 : packedPoint P rfl table 488=((P.originalBucket .largeOrder 1 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=488 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (488:ℕ)≠0),dite_eq_right none]
    rfl
  have at482 : packedPoint P rfl table 482=((P.originalBucket .highPole 1 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=482 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (482:ℕ)≠0),dite_eq_right none]
    rfl
  have at476 : packedPoint P rfl table 476=((P.originalBucket .remainder 1 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=476 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (476:ℕ)≠0),dite_eq_right none]
    rfl
  have at542 : packedPoint P rfl table 542=((P.originalBucket .largeOrder 1 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=542 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (542:ℕ)≠0),dite_eq_right none]
    rfl
  have at536 : packedPoint P rfl table 536=((P.originalBucket .highPole 1 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=536 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (536:ℕ)≠0),dite_eq_right none]
    rfl
  have at530 : packedPoint P rfl table 530=((P.originalBucket .remainder 1 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=530 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (530:ℕ)≠0),dite_eq_right none]
    rfl
  have at560 : packedPoint P rfl table 560=((P.originalBucket .largeOrder 1 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=560 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (560:ℕ)≠0),dite_eq_right none]
    rfl
  have at554 : packedPoint P rfl table 554=((P.originalBucket .highPole 1 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=554 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (554:ℕ)≠0),dite_eq_right none]
    rfl
  have at548 : packedPoint P rfl table 548=((P.originalBucket .remainder 1 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=548 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (548:ℕ)≠0),dite_eq_right none]
    rfl
  have at578 : packedPoint P rfl table 578=((P.originalBucket .largeOrder 1 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=578 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (578:ℕ)≠0),dite_eq_right none]
    rfl
  have at572 : packedPoint P rfl table 572=((P.originalBucket .highPole 1 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=572 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (572:ℕ)≠0),dite_eq_right none]
    rfl
  have at566 : packedPoint P rfl table 566=((P.originalBucket .remainder 1 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=566 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (566:ℕ)≠0),dite_eq_right none]
    rfl
  have at596 : packedPoint P rfl table 596=((P.originalBucket .largeOrder 1 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=596 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (596:ℕ)≠0),dite_eq_right none]
    rfl
  have at590 : packedPoint P rfl table 590=((P.originalBucket .highPole 1 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=590 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (590:ℕ)≠0),dite_eq_right none]
    rfl
  have at584 : packedPoint P rfl table 584=((P.originalBucket .remainder 1 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=584 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (584:ℕ)≠0),dite_eq_right none]
    rfl
  simp only [at851,at629,at630,at631,at640,at641,at642,at643,at644,at645,at646,at647,at648,at649,at632,at650,at651,at652,at653,at654,at655,at656,at657,at658,at659,at633,at660,at661,at662,at663,at664,at665,at666,at667,at668,at669,at634,at670,at671,at672,at673,at674,at675,at676,at677,at678,at679,at635,at680,at681,at682,at683,at684,at685,at686,at687,at688,at689,at636,at690,at691,at692,at693,at694,at695,at696,at697,at698,at699,at637,at638,at639,at404,at405,at414,at415,at416,at417,at418,at419,at420,at421,at422,at423,at406,at424,at425,at426,at427,at428,at429,at430,at431,at432,at433,at407,at434,at435,at436,at437,at438,at439,at440,at441,at442,at443,at408,at444,at445,at446,at447,at448,at449,at450,at451,at452,at453,at409,at454,at455,at456,at457,at458,at459,at460,at461,at462,at463,at410,at464,at465,at466,at467,at468,at469,at470,at471,at472,at473,at411,at474,at475,at412,at413,at826,at827,at836,at837,at838,at839,at840,at841,at842,at843,at844,at845,at828,at846,at829,at830,at831,at832,at833,at834,at835,at602,at603,at612,at613,at614,at615,at616,at617,at618,at619,at620,at621,at604,at622,at623,at624,at605,at606,at607,at608,at609,at610,at611,at10,at847,at625,at730,at724,at718,at748,at742,at736,at766,at760,at754,at784,at778,at772,at802,at796,at790,at820,at814,at808,at712,at706,at700,at506,at500,at494,at524,at518,at512,at488,at482,at476,at542,at536,at530,at560,at554,at548,at578,at572,at566,at596,at590,at584,empty629,empty851]
  simp only [packedExcess,packedOriginalCost,packedOriginalCount,packedExteriorFold,packedOriginalFold,
    packedPoleLeading,packedPoleR,packedPoleEven,packedEligibleHigh] at budget
  try simp only [Fin.sum_univ_three,
    show nodeKindOfIndex (0 : Fin 3) = .H by rfl,
    show nodeKindOfIndex (1 : Fin 3) = .T by rfl,
    show nodeKindOfIndex (2 : Fin 3) = .B by rfl,
    Fin.val_zero,Fin.val_one,Fin.val_two] at budget
  simp only [sumOriginalAtH,sumOriginalAtT,sumOriginalAtB] at budget
  rw [packedPoleCountT,packedPoleCountB] at budget
  try simp only [sumOrdinalExt] at budget
  try simp only [sumOrdinalH] at budget
  try simp only [sumOrdinalT] at budget
  try simp only [sumOrdinalB] at budget
  try simp only [sum_fin3,sum_fin7,sum_fin32,sum_fin66,finiteSum68,finiteSum70,finiteSum72,finiteSum81] at budget
  try simp only [knownExt0leading,knownExt0middle,knownExt0order,knownExt1leading,knownExt1middle,knownExt1order,knownExt2leading,knownExt2middle,knownExt2order,knownExt3leading,knownExt3middle,knownExt3order,knownExt4leading,knownExt4middle,knownExt4order,knownExt5leading,knownExt5middle,knownExt5order,knownExt6leading,knownExt6middle,knownExt6order,knownExt7leading,knownExt7middle,knownExt7order,knownExt8leading,knownExt8middle,knownExt8order,knownExt9leading,knownExt9middle,knownExt9order,knownExt10leading,knownExt10middle,knownExt10order,knownExt11leading,knownExt11middle,knownExt11order,knownExt12leading,knownExt12middle,knownExt12order,knownExt13leading,knownExt13middle,knownExt13order,knownExt14leading,knownExt14middle,knownExt14order,knownExt15leading,knownExt15middle,knownExt15order,knownExt16leading,knownExt16middle,knownExt16order,knownExt17leading,knownExt17middle,knownExt17order,knownExt18leading,knownExt18middle,knownExt18order,knownExt19leading,knownExt19middle,knownExt19order,knownExt20leading,knownExt20middle,knownExt20order,knownExt21leading,knownExt21middle,knownExt21order,knownExt22leading,knownExt22middle,knownExt22order,knownExt23leading,knownExt23middle,knownExt23order,knownExt24leading,knownExt24middle,knownExt24order,knownExt25leading,knownExt25middle,knownExt25order,knownExt26leading,knownExt26middle,knownExt26order,knownExt27leading,knownExt27middle,knownExt27order,knownExt28leading,knownExt28middle,knownExt28order,knownExt29leading,knownExt29middle,knownExt29order,knownExt30leading,knownExt30middle,knownExt30order,knownExt31leading,knownExt31middle,knownExt31order,knownExt32leading,knownExt32middle,knownExt32order,knownExt33leading,knownExt33middle,knownExt33order,knownExt34leading,knownExt34middle,knownExt34order,knownExt35leading,knownExt35middle,knownExt35order,knownExt36leading,knownExt36middle,knownExt36order,knownExt37leading,knownExt37middle,knownExt37order,knownExt38leading,knownExt38middle,knownExt38order,knownExt39leading,knownExt39middle,knownExt39order,knownExt40leading,knownExt40middle,knownExt40order,knownExt41leading,knownExt41middle,knownExt41order,knownExt42leading,knownExt42middle,knownExt42order,knownExt43leading,knownExt43middle,knownExt43order,knownExt44leading,knownExt44middle,knownExt44order,knownExt45leading,knownExt45middle,knownExt45order,knownExt46leading,knownExt46middle,knownExt46order,knownExt47leading,knownExt47middle,knownExt47order,knownExt48leading,knownExt48middle,knownExt48order,knownExt49leading,knownExt49middle,knownExt49order,knownExt50leading,knownExt50middle,knownExt50order,knownExt51leading,knownExt51middle,knownExt51order,knownExt52leading,knownExt52middle,knownExt52order,knownExt53leading,knownExt53middle,knownExt53order,knownExt54leading,knownExt54middle,knownExt54order,knownExt55leading,knownExt55middle,knownExt55order,knownExt56leading,knownExt56middle,knownExt56order,knownExt57leading,knownExt57middle,knownExt57order,knownExt58leading,knownExt58middle,knownExt58order,knownExt59leading,knownExt59middle,knownExt59order,knownExt60leading,knownExt60middle,knownExt60order,knownExt61leading,knownExt61middle,knownExt61order,knownExt62leading,knownExt62middle,knownExt62order,knownExt63leading,knownExt63middle,knownExt63order,knownExt64leading,knownExt64middle,knownExt64order,knownExt65leading,knownExt65middle,knownExt65order,knownExt66leading,knownExt66middle,knownExt66order,knownExt67leading,knownExt67middle,knownExt67order,knownExt68leading,knownExt68middle,knownExt68order,knownExt69leading,knownExt69middle,knownExt69order,knownExt70leading,knownExt70middle,knownExt70order,knownExt71leading,knownExt71middle,knownExt71order,knownExt72leading,knownExt72middle,knownExt72order,knownExt73leading,knownExt73middle,knownExt73order,knownExt74leading,knownExt74middle,knownExt74order,knownExt75leading,knownExt75middle,knownExt75order,knownExt76leading,knownExt76middle,knownExt76order,knownExt77leading,knownExt77middle,knownExt77order,knownExt78leading,knownExt78middle,knownExt78order,knownExt79leading,knownExt79middle,knownExt79order,knownExt80leading,knownExt80middle,knownExt80order,knownH0leading,knownH0middle,knownH0order,knownH1leading,knownH1middle,knownH1order,knownH2leading,knownH2middle,knownH2order,knownH3leading,knownH3middle,knownH3order,knownH4leading,knownH4middle,knownH4order,knownH5leading,knownH5middle,knownH5order,knownH6leading,knownH6middle,knownH6order,knownH7leading,knownH7middle,knownH7order,knownH8leading,knownH8middle,knownH8order,knownH9leading,knownH9middle,knownH9order,knownH10leading,knownH10middle,knownH10order,knownH11leading,knownH11middle,knownH11order,knownH12leading,knownH12middle,knownH12order,knownH13leading,knownH13middle,knownH13order,knownH14leading,knownH14middle,knownH14order,knownH15leading,knownH15middle,knownH15order,knownH16leading,knownH16middle,knownH16order,knownH17leading,knownH17middle,knownH17order,knownH18leading,knownH18middle,knownH18order,knownH19leading,knownH19middle,knownH19order,knownH20leading,knownH20middle,knownH20order,knownH21leading,knownH21middle,knownH21order,knownH22leading,knownH22middle,knownH22order,knownH23leading,knownH23middle,knownH23order,knownH24leading,knownH24middle,knownH24order,knownH25leading,knownH25middle,knownH25order,knownH26leading,knownH26middle,knownH26order,knownH27leading,knownH27middle,knownH27order,knownH28leading,knownH28middle,knownH28order,knownH29leading,knownH29middle,knownH29order,knownH30leading,knownH30middle,knownH30order,knownH31leading,knownH31middle,knownH31order,knownH32leading,knownH32middle,knownH32order,knownH33leading,knownH33middle,knownH33order,knownH34leading,knownH34middle,knownH34order,knownH35leading,knownH35middle,knownH35order,knownH36leading,knownH36middle,knownH36order,knownH37leading,knownH37middle,knownH37order,knownH38leading,knownH38middle,knownH38order,knownH39leading,knownH39middle,knownH39order,knownH40leading,knownH40middle,knownH40order,knownH41leading,knownH41middle,knownH41order,knownH42leading,knownH42middle,knownH42order,knownH43leading,knownH43middle,knownH43order,knownH44leading,knownH44middle,knownH44order,knownH45leading,knownH45middle,knownH45order,knownH46leading,knownH46middle,knownH46order,knownH47leading,knownH47middle,knownH47order,knownH48leading,knownH48middle,knownH48order,knownH49leading,knownH49middle,knownH49order,knownH50leading,knownH50middle,knownH50order,knownH51leading,knownH51middle,knownH51order,knownH52leading,knownH52middle,knownH52order,knownH53leading,knownH53middle,knownH53order,knownH54leading,knownH54middle,knownH54order,knownH55leading,knownH55middle,knownH55order,knownH56leading,knownH56middle,knownH56order,knownH57leading,knownH57middle,knownH57order,knownH58leading,knownH58middle,knownH58order,knownH59leading,knownH59middle,knownH59order,knownH60leading,knownH60middle,knownH60order,knownH61leading,knownH61middle,knownH61order,knownH62leading,knownH62middle,knownH62order,knownH63leading,knownH63middle,knownH63order,knownH64leading,knownH64middle,knownH64order,knownH65leading,knownH65middle,knownH65order,knownH66leading,knownH66middle,knownH66order,knownH67leading,knownH67middle,knownH67order,knownT0leading,knownT0middle,knownT0order,knownT1leading,knownT1middle,knownT1order,knownT2leading,knownT2middle,knownT2order,knownT3leading,knownT3middle,knownT3order,knownT4leading,knownT4middle,knownT4order,knownT5leading,knownT5middle,knownT5order,knownT6leading,knownT6middle,knownT6order,knownT7leading,knownT7middle,knownT7order,knownT8leading,knownT8middle,knownT8order,knownT9leading,knownT9middle,knownT9order,knownT10leading,knownT10middle,knownT10order,knownT11leading,knownT11middle,knownT11order,knownT12leading,knownT12middle,knownT12order,knownT13leading,knownT13middle,knownT13order,knownT14leading,knownT14middle,knownT14order,knownT15leading,knownT15middle,knownT15order,knownT16leading,knownT16middle,knownT16order,knownT17leading,knownT17middle,knownT17order,knownT18leading,knownT18middle,knownT18order,knownT19leading,knownT19middle,knownT19order,knownT20leading,knownT20middle,knownT20order,knownT21leading,knownT21middle,knownT21order,knownT22leading,knownT22middle,knownT22order,knownT23leading,knownT23middle,knownT23order,knownT24leading,knownT24middle,knownT24order,knownT25leading,knownT25middle,knownT25order,knownT26leading,knownT26middle,knownT26order,knownT27leading,knownT27middle,knownT27order,knownT28leading,knownT28middle,knownT28order,knownT29leading,knownT29middle,knownT29order,knownT30leading,knownT30middle,knownT30order,knownT31leading,knownT31middle,knownT31order,knownT32leading,knownT32middle,knownT32order,knownT33leading,knownT33middle,knownT33order,knownT34leading,knownT34middle,knownT34order,knownT35leading,knownT35middle,knownT35order,knownT36leading,knownT36middle,knownT36order,knownT37leading,knownT37middle,knownT37order,knownT38leading,knownT38middle,knownT38order,knownT39leading,knownT39middle,knownT39order,knownT40leading,knownT40middle,knownT40order,knownT41leading,knownT41middle,knownT41order,knownT42leading,knownT42middle,knownT42order,knownT43leading,knownT43middle,knownT43order,knownT44leading,knownT44middle,knownT44order,knownT45leading,knownT45middle,knownT45order,knownT46leading,knownT46middle,knownT46order,knownT47leading,knownT47middle,knownT47order,knownT48leading,knownT48middle,knownT48order,knownT49leading,knownT49middle,knownT49order,knownT50leading,knownT50middle,knownT50order,knownT51leading,knownT51middle,knownT51order,knownT52leading,knownT52middle,knownT52order,knownT53leading,knownT53middle,knownT53order,knownT54leading,knownT54middle,knownT54order,knownT55leading,knownT55middle,knownT55order,knownT56leading,knownT56middle,knownT56order,knownT57leading,knownT57middle,knownT57order,knownT58leading,knownT58middle,knownT58order,knownT59leading,knownT59middle,knownT59order,knownT60leading,knownT60middle,knownT60order,knownT61leading,knownT61middle,knownT61order,knownT62leading,knownT62middle,knownT62order,knownT63leading,knownT63middle,knownT63order,knownT64leading,knownT64middle,knownT64order,knownT65leading,knownT65middle,knownT65order,knownT66leading,knownT66middle,knownT66order,knownT67leading,knownT67middle,knownT67order,knownT68leading,knownT68middle,knownT68order,knownT69leading,knownT69middle,knownT69order,knownT70leading,knownT70middle,knownT70order,knownT71leading,knownT71middle,knownT71order,knownB0leading,knownB0middle,knownB0order,knownB1leading,knownB1middle,knownB1order,knownB2leading,knownB2middle,knownB2order,knownB3leading,knownB3middle,knownB3order,knownB4leading,knownB4middle,knownB4order,knownB5leading,knownB5middle,knownB5order,knownB6leading,knownB6middle,knownB6order,knownB7leading,knownB7middle,knownB7order,knownB8leading,knownB8middle,knownB8order,knownB9leading,knownB9middle,knownB9order,knownB10leading,knownB10middle,knownB10order,knownB11leading,knownB11middle,knownB11order,knownB12leading,knownB12middle,knownB12order,knownB13leading,knownB13middle,knownB13order,knownB14leading,knownB14middle,knownB14order,knownB15leading,knownB15middle,knownB15order,knownB16leading,knownB16middle,knownB16order,knownB17leading,knownB17middle,knownB17order,knownB18leading,knownB18middle,knownB18order,knownB19leading,knownB19middle,knownB19order,knownB20leading,knownB20middle,knownB20order,knownB21leading,knownB21middle,knownB21order,knownB22leading,knownB22middle,knownB22order,knownB23leading,knownB23middle,knownB23order,knownB24leading,knownB24middle,knownB24order,knownB25leading,knownB25middle,knownB25order,knownB26leading,knownB26middle,knownB26order,knownB27leading,knownB27middle,knownB27order,knownB28leading,knownB28middle,knownB28order,knownB29leading,knownB29middle,knownB29order,knownB30leading,knownB30middle,knownB30order,knownB31leading,knownB31middle,knownB31order,knownB32leading,knownB32middle,knownB32order,knownB33leading,knownB33middle,knownB33order,knownB34leading,knownB34middle,knownB34order,knownB35leading,knownB35middle,knownB35order,knownB36leading,knownB36middle,knownB36order,knownB37leading,knownB37middle,knownB37order,knownB38leading,knownB38middle,knownB38order,knownB39leading,knownB39middle,knownB39order,knownB40leading,knownB40middle,knownB40order,knownB41leading,knownB41middle,knownB41order,knownB42leading,knownB42middle,knownB42order,knownB43leading,knownB43middle,knownB43order,knownB44leading,knownB44middle,knownB44order,knownB45leading,knownB45middle,knownB45order,knownB46leading,knownB46middle,knownB46order,knownB47leading,knownB47middle,knownB47order,knownB48leading,knownB48middle,knownB48order,knownB49leading,knownB49middle,knownB49order,knownB50leading,knownB50middle,knownB50order,knownB51leading,knownB51middle,knownB51order,knownB52leading,knownB52middle,knownB52order,knownB53leading,knownB53middle,knownB53order,knownB54leading,knownB54middle,knownB54order,knownB55leading,knownB55middle,knownB55order,knownB56leading,knownB56middle,knownB56order,knownB57leading,knownB57middle,knownB57order,knownB58leading,knownB58middle,knownB58order,knownB59leading,knownB59middle,knownB59order,knownB60leading,knownB60middle,knownB60order,knownB61leading,knownB61middle,knownB61order,knownB62leading,knownB62middle,knownB62order,knownB63leading,knownB63middle,knownB63order,knownB64leading,knownB64middle,knownB64order,knownB65leading,knownB65middle,knownB65order,knownB66leading,knownB66middle,knownB66order,knownB67leading,knownB67middle,knownB67order,knownB68leading,knownB68middle,knownB68order,knownB69leading,knownB69middle,knownB69order,j0PaletteKind32,j0PaletteKind33,j0PaletteKind34,j0PaletteKind35,j0PaletteKind36,j0PaletteKind37,j0PaletteKind38,j0PaletteKind39,j0PaletteKind40,j0PaletteKind41,j0PaletteKind42,j0PaletteKind43,j0PaletteKind44,j0PaletteKind45,j0PaletteKind46,j0PaletteKind47,j0PaletteKind48,j0PaletteKind49,j0PaletteKind50,j0PaletteKind51,j0PaletteKind52,j0PaletteKind53,j0PaletteKind54,j0PaletteKind55,j0PaletteKind56,j0PaletteKind57,j0PaletteKind58,j0PaletteKind59,j0PaletteKind60,j0PaletteKind61,j0PaletteKind62,j0PaletteKind63,j0PaletteKind64,j0PaletteKind65,j0PaletteKind66,j0PaletteKind67,j0PaletteKind68,j0PaletteKind69,j0PaletteKind70,j0PaletteKind71,j0PaletteKind72,j0PaletteKind73,j0PaletteKind74,j0PaletteKind75,j0PaletteKind76,j0PaletteKind77,j0PaletteKind78,j0PaletteKind79,j0PaletteKind80,j0PaletteKind81,j0PaletteKind82,j0PaletteKind83,j0PaletteKind84,j0PaletteKind85,j0PaletteKind86,j0PaletteKind87,j0PaletteKind88,j0PaletteKind89,j0PaletteKind90,j0PaletteKind91,j0PaletteKind92,j0PaletteKind93,j0PaletteKind94,j0PaletteKind95,j0PaletteKind96,j0PaletteKind97] at budget
  try simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at budget
  try simp only [j0PaletteKind32,j0PaletteKind33,j0PaletteKind34,j0PaletteKind35,j0PaletteKind36,j0PaletteKind37,j0PaletteKind38,j0PaletteKind39,j0PaletteKind40,j0PaletteKind41,j0PaletteKind42,j0PaletteKind43,j0PaletteKind44,j0PaletteKind45,j0PaletteKind46,j0PaletteKind47,j0PaletteKind48,j0PaletteKind49,j0PaletteKind50,j0PaletteKind51,j0PaletteKind52,j0PaletteKind53,j0PaletteKind54,j0PaletteKind55,j0PaletteKind56,j0PaletteKind57,j0PaletteKind58,j0PaletteKind59,j0PaletteKind60,j0PaletteKind61,j0PaletteKind62,j0PaletteKind63,j0PaletteKind64,j0PaletteKind65,j0PaletteKind66,j0PaletteKind67,j0PaletteKind68,j0PaletteKind69,j0PaletteKind70,j0PaletteKind71,j0PaletteKind72,j0PaletteKind73,j0PaletteKind74,j0PaletteKind75,j0PaletteKind76,j0PaletteKind77,j0PaletteKind78,j0PaletteKind79,j0PaletteKind80,j0PaletteKind81,j0PaletteKind82,j0PaletteKind83,j0PaletteKind84,j0PaletteKind85,j0PaletteKind86,j0PaletteKind87,j0PaletteKind88,j0PaletteKind89,j0PaletteKind90,j0PaletteKind91,j0PaletteKind92,j0PaletteKind93,j0PaletteKind94,j0PaletteKind95,j0PaletteKind96,j0PaletteKind97] at budget
  try simp only [Fin.succ,Fin.val_zero,Nat.reduceAdd] at budget
  try simp only [knownExt0leading,knownExt0middle,knownExt0order,knownExt1leading,knownExt1middle,knownExt1order,knownExt2leading,knownExt2middle,knownExt2order,knownExt3leading,knownExt3middle,knownExt3order,knownExt4leading,knownExt4middle,knownExt4order,knownExt5leading,knownExt5middle,knownExt5order,knownExt6leading,knownExt6middle,knownExt6order,knownExt7leading,knownExt7middle,knownExt7order,knownExt8leading,knownExt8middle,knownExt8order,knownExt9leading,knownExt9middle,knownExt9order,knownExt10leading,knownExt10middle,knownExt10order,knownExt11leading,knownExt11middle,knownExt11order,knownExt12leading,knownExt12middle,knownExt12order,knownExt13leading,knownExt13middle,knownExt13order,knownExt14leading,knownExt14middle,knownExt14order,knownExt15leading,knownExt15middle,knownExt15order,knownExt16leading,knownExt16middle,knownExt16order,knownExt17leading,knownExt17middle,knownExt17order,knownExt18leading,knownExt18middle,knownExt18order,knownExt19leading,knownExt19middle,knownExt19order,knownExt20leading,knownExt20middle,knownExt20order,knownExt21leading,knownExt21middle,knownExt21order,knownExt22leading,knownExt22middle,knownExt22order,knownExt23leading,knownExt23middle,knownExt23order,knownExt24leading,knownExt24middle,knownExt24order,knownExt25leading,knownExt25middle,knownExt25order,knownExt26leading,knownExt26middle,knownExt26order,knownExt27leading,knownExt27middle,knownExt27order,knownExt28leading,knownExt28middle,knownExt28order,knownExt29leading,knownExt29middle,knownExt29order,knownExt30leading,knownExt30middle,knownExt30order,knownExt31leading,knownExt31middle,knownExt31order,knownExt32leading,knownExt32middle,knownExt32order,knownExt33leading,knownExt33middle,knownExt33order,knownExt34leading,knownExt34middle,knownExt34order,knownExt35leading,knownExt35middle,knownExt35order,knownExt36leading,knownExt36middle,knownExt36order,knownExt37leading,knownExt37middle,knownExt37order,knownExt38leading,knownExt38middle,knownExt38order,knownExt39leading,knownExt39middle,knownExt39order,knownExt40leading,knownExt40middle,knownExt40order,knownExt41leading,knownExt41middle,knownExt41order,knownExt42leading,knownExt42middle,knownExt42order,knownExt43leading,knownExt43middle,knownExt43order,knownExt44leading,knownExt44middle,knownExt44order,knownExt45leading,knownExt45middle,knownExt45order,knownExt46leading,knownExt46middle,knownExt46order,knownExt47leading,knownExt47middle,knownExt47order,knownExt48leading,knownExt48middle,knownExt48order,knownExt49leading,knownExt49middle,knownExt49order,knownExt50leading,knownExt50middle,knownExt50order,knownExt51leading,knownExt51middle,knownExt51order,knownExt52leading,knownExt52middle,knownExt52order,knownExt53leading,knownExt53middle,knownExt53order,knownExt54leading,knownExt54middle,knownExt54order,knownExt55leading,knownExt55middle,knownExt55order,knownExt56leading,knownExt56middle,knownExt56order,knownExt57leading,knownExt57middle,knownExt57order,knownExt58leading,knownExt58middle,knownExt58order,knownExt59leading,knownExt59middle,knownExt59order,knownExt60leading,knownExt60middle,knownExt60order,knownExt61leading,knownExt61middle,knownExt61order,knownExt62leading,knownExt62middle,knownExt62order,knownExt63leading,knownExt63middle,knownExt63order,knownExt64leading,knownExt64middle,knownExt64order,knownExt65leading,knownExt65middle,knownExt65order,knownExt66leading,knownExt66middle,knownExt66order,knownExt67leading,knownExt67middle,knownExt67order,knownExt68leading,knownExt68middle,knownExt68order,knownExt69leading,knownExt69middle,knownExt69order,knownExt70leading,knownExt70middle,knownExt70order,knownExt71leading,knownExt71middle,knownExt71order,knownExt72leading,knownExt72middle,knownExt72order,knownExt73leading,knownExt73middle,knownExt73order,knownExt74leading,knownExt74middle,knownExt74order,knownExt75leading,knownExt75middle,knownExt75order,knownExt76leading,knownExt76middle,knownExt76order,knownExt77leading,knownExt77middle,knownExt77order,knownExt78leading,knownExt78middle,knownExt78order,knownExt79leading,knownExt79middle,knownExt79order,knownExt80leading,knownExt80middle,knownExt80order,knownH0leading,knownH0middle,knownH0order,knownH1leading,knownH1middle,knownH1order,knownH2leading,knownH2middle,knownH2order,knownH3leading,knownH3middle,knownH3order,knownH4leading,knownH4middle,knownH4order,knownH5leading,knownH5middle,knownH5order,knownH6leading,knownH6middle,knownH6order,knownH7leading,knownH7middle,knownH7order,knownH8leading,knownH8middle,knownH8order,knownH9leading,knownH9middle,knownH9order,knownH10leading,knownH10middle,knownH10order,knownH11leading,knownH11middle,knownH11order,knownH12leading,knownH12middle,knownH12order,knownH13leading,knownH13middle,knownH13order,knownH14leading,knownH14middle,knownH14order,knownH15leading,knownH15middle,knownH15order,knownH16leading,knownH16middle,knownH16order,knownH17leading,knownH17middle,knownH17order,knownH18leading,knownH18middle,knownH18order,knownH19leading,knownH19middle,knownH19order,knownH20leading,knownH20middle,knownH20order,knownH21leading,knownH21middle,knownH21order,knownH22leading,knownH22middle,knownH22order,knownH23leading,knownH23middle,knownH23order,knownH24leading,knownH24middle,knownH24order,knownH25leading,knownH25middle,knownH25order,knownH26leading,knownH26middle,knownH26order,knownH27leading,knownH27middle,knownH27order,knownH28leading,knownH28middle,knownH28order,knownH29leading,knownH29middle,knownH29order,knownH30leading,knownH30middle,knownH30order,knownH31leading,knownH31middle,knownH31order,knownH32leading,knownH32middle,knownH32order,knownH33leading,knownH33middle,knownH33order,knownH34leading,knownH34middle,knownH34order,knownH35leading,knownH35middle,knownH35order,knownH36leading,knownH36middle,knownH36order,knownH37leading,knownH37middle,knownH37order,knownH38leading,knownH38middle,knownH38order,knownH39leading,knownH39middle,knownH39order,knownH40leading,knownH40middle,knownH40order,knownH41leading,knownH41middle,knownH41order,knownH42leading,knownH42middle,knownH42order,knownH43leading,knownH43middle,knownH43order,knownH44leading,knownH44middle,knownH44order,knownH45leading,knownH45middle,knownH45order,knownH46leading,knownH46middle,knownH46order,knownH47leading,knownH47middle,knownH47order,knownH48leading,knownH48middle,knownH48order,knownH49leading,knownH49middle,knownH49order,knownH50leading,knownH50middle,knownH50order,knownH51leading,knownH51middle,knownH51order,knownH52leading,knownH52middle,knownH52order,knownH53leading,knownH53middle,knownH53order,knownH54leading,knownH54middle,knownH54order,knownH55leading,knownH55middle,knownH55order,knownH56leading,knownH56middle,knownH56order,knownH57leading,knownH57middle,knownH57order,knownH58leading,knownH58middle,knownH58order,knownH59leading,knownH59middle,knownH59order,knownH60leading,knownH60middle,knownH60order,knownH61leading,knownH61middle,knownH61order,knownH62leading,knownH62middle,knownH62order,knownH63leading,knownH63middle,knownH63order,knownH64leading,knownH64middle,knownH64order,knownH65leading,knownH65middle,knownH65order,knownH66leading,knownH66middle,knownH66order,knownH67leading,knownH67middle,knownH67order,knownT0leading,knownT0middle,knownT0order,knownT1leading,knownT1middle,knownT1order,knownT2leading,knownT2middle,knownT2order,knownT3leading,knownT3middle,knownT3order,knownT4leading,knownT4middle,knownT4order,knownT5leading,knownT5middle,knownT5order,knownT6leading,knownT6middle,knownT6order,knownT7leading,knownT7middle,knownT7order,knownT8leading,knownT8middle,knownT8order,knownT9leading,knownT9middle,knownT9order,knownT10leading,knownT10middle,knownT10order,knownT11leading,knownT11middle,knownT11order,knownT12leading,knownT12middle,knownT12order,knownT13leading,knownT13middle,knownT13order,knownT14leading,knownT14middle,knownT14order,knownT15leading,knownT15middle,knownT15order,knownT16leading,knownT16middle,knownT16order,knownT17leading,knownT17middle,knownT17order,knownT18leading,knownT18middle,knownT18order,knownT19leading,knownT19middle,knownT19order,knownT20leading,knownT20middle,knownT20order,knownT21leading,knownT21middle,knownT21order,knownT22leading,knownT22middle,knownT22order,knownT23leading,knownT23middle,knownT23order,knownT24leading,knownT24middle,knownT24order,knownT25leading,knownT25middle,knownT25order,knownT26leading,knownT26middle,knownT26order,knownT27leading,knownT27middle,knownT27order,knownT28leading,knownT28middle,knownT28order,knownT29leading,knownT29middle,knownT29order,knownT30leading,knownT30middle,knownT30order,knownT31leading,knownT31middle,knownT31order,knownT32leading,knownT32middle,knownT32order,knownT33leading,knownT33middle,knownT33order,knownT34leading,knownT34middle,knownT34order,knownT35leading,knownT35middle,knownT35order,knownT36leading,knownT36middle,knownT36order,knownT37leading,knownT37middle,knownT37order,knownT38leading,knownT38middle,knownT38order,knownT39leading,knownT39middle,knownT39order,knownT40leading,knownT40middle,knownT40order,knownT41leading,knownT41middle,knownT41order,knownT42leading,knownT42middle,knownT42order,knownT43leading,knownT43middle,knownT43order,knownT44leading,knownT44middle,knownT44order,knownT45leading,knownT45middle,knownT45order,knownT46leading,knownT46middle,knownT46order,knownT47leading,knownT47middle,knownT47order,knownT48leading,knownT48middle,knownT48order,knownT49leading,knownT49middle,knownT49order,knownT50leading,knownT50middle,knownT50order,knownT51leading,knownT51middle,knownT51order,knownT52leading,knownT52middle,knownT52order,knownT53leading,knownT53middle,knownT53order,knownT54leading,knownT54middle,knownT54order,knownT55leading,knownT55middle,knownT55order,knownT56leading,knownT56middle,knownT56order,knownT57leading,knownT57middle,knownT57order,knownT58leading,knownT58middle,knownT58order,knownT59leading,knownT59middle,knownT59order,knownT60leading,knownT60middle,knownT60order,knownT61leading,knownT61middle,knownT61order,knownT62leading,knownT62middle,knownT62order,knownT63leading,knownT63middle,knownT63order,knownT64leading,knownT64middle,knownT64order,knownT65leading,knownT65middle,knownT65order,knownT66leading,knownT66middle,knownT66order,knownT67leading,knownT67middle,knownT67order,knownT68leading,knownT68middle,knownT68order,knownT69leading,knownT69middle,knownT69order,knownT70leading,knownT70middle,knownT70order,knownT71leading,knownT71middle,knownT71order,knownB0leading,knownB0middle,knownB0order,knownB1leading,knownB1middle,knownB1order,knownB2leading,knownB2middle,knownB2order,knownB3leading,knownB3middle,knownB3order,knownB4leading,knownB4middle,knownB4order,knownB5leading,knownB5middle,knownB5order,knownB6leading,knownB6middle,knownB6order,knownB7leading,knownB7middle,knownB7order,knownB8leading,knownB8middle,knownB8order,knownB9leading,knownB9middle,knownB9order,knownB10leading,knownB10middle,knownB10order,knownB11leading,knownB11middle,knownB11order,knownB12leading,knownB12middle,knownB12order,knownB13leading,knownB13middle,knownB13order,knownB14leading,knownB14middle,knownB14order,knownB15leading,knownB15middle,knownB15order,knownB16leading,knownB16middle,knownB16order,knownB17leading,knownB17middle,knownB17order,knownB18leading,knownB18middle,knownB18order,knownB19leading,knownB19middle,knownB19order,knownB20leading,knownB20middle,knownB20order,knownB21leading,knownB21middle,knownB21order,knownB22leading,knownB22middle,knownB22order,knownB23leading,knownB23middle,knownB23order,knownB24leading,knownB24middle,knownB24order,knownB25leading,knownB25middle,knownB25order,knownB26leading,knownB26middle,knownB26order,knownB27leading,knownB27middle,knownB27order,knownB28leading,knownB28middle,knownB28order,knownB29leading,knownB29middle,knownB29order,knownB30leading,knownB30middle,knownB30order,knownB31leading,knownB31middle,knownB31order,knownB32leading,knownB32middle,knownB32order,knownB33leading,knownB33middle,knownB33order,knownB34leading,knownB34middle,knownB34order,knownB35leading,knownB35middle,knownB35order,knownB36leading,knownB36middle,knownB36order,knownB37leading,knownB37middle,knownB37order,knownB38leading,knownB38middle,knownB38order,knownB39leading,knownB39middle,knownB39order,knownB40leading,knownB40middle,knownB40order,knownB41leading,knownB41middle,knownB41order,knownB42leading,knownB42middle,knownB42order,knownB43leading,knownB43middle,knownB43order,knownB44leading,knownB44middle,knownB44order,knownB45leading,knownB45middle,knownB45order,knownB46leading,knownB46middle,knownB46order,knownB47leading,knownB47middle,knownB47order,knownB48leading,knownB48middle,knownB48order,knownB49leading,knownB49middle,knownB49order,knownB50leading,knownB50middle,knownB50order,knownB51leading,knownB51middle,knownB51order,knownB52leading,knownB52middle,knownB52order,knownB53leading,knownB53middle,knownB53order,knownB54leading,knownB54middle,knownB54order,knownB55leading,knownB55middle,knownB55order,knownB56leading,knownB56middle,knownB56order,knownB57leading,knownB57middle,knownB57order,knownB58leading,knownB58middle,knownB58order,knownB59leading,knownB59middle,knownB59order,knownB60leading,knownB60middle,knownB60order,knownB61leading,knownB61middle,knownB61order,knownB62leading,knownB62middle,knownB62order,knownB63leading,knownB63middle,knownB63order,knownB64leading,knownB64middle,knownB64order,knownB65leading,knownB65middle,knownB65order,knownB66leading,knownB66middle,knownB66order,knownB67leading,knownB67middle,knownB67order,knownB68leading,knownB68middle,knownB68order,knownB69leading,knownB69middle,knownB69order,j0PaletteKind32,j0PaletteKind33,j0PaletteKind34,j0PaletteKind35,j0PaletteKind36,j0PaletteKind37,j0PaletteKind38,j0PaletteKind39,j0PaletteKind40,j0PaletteKind41,j0PaletteKind42,j0PaletteKind43,j0PaletteKind44,j0PaletteKind45,j0PaletteKind46,j0PaletteKind47,j0PaletteKind48,j0PaletteKind49,j0PaletteKind50,j0PaletteKind51,j0PaletteKind52,j0PaletteKind53,j0PaletteKind54,j0PaletteKind55,j0PaletteKind56,j0PaletteKind57,j0PaletteKind58,j0PaletteKind59,j0PaletteKind60,j0PaletteKind61,j0PaletteKind62,j0PaletteKind63,j0PaletteKind64,j0PaletteKind65,j0PaletteKind66,j0PaletteKind67,j0PaletteKind68,j0PaletteKind69,j0PaletteKind70,j0PaletteKind71,j0PaletteKind72,j0PaletteKind73,j0PaletteKind74,j0PaletteKind75,j0PaletteKind76,j0PaletteKind77,j0PaletteKind78,j0PaletteKind79,j0PaletteKind80,j0PaletteKind81,j0PaletteKind82,j0PaletteKind83,j0PaletteKind84,j0PaletteKind85,j0PaletteKind86,j0PaletteKind87,j0PaletteKind88,j0PaletteKind89,j0PaletteKind90,j0PaletteKind91,j0PaletteKind92,j0PaletteKind93,j0PaletteKind94,j0PaletteKind95,j0PaletteKind96,j0PaletteKind97] at budget
  try simp only [ordinalExt,ordinalH,ordinalT,ordinalB] at budget
  norm_num [AggregateWeights.measure,nodeShift,PositiveLedger.evenOrder,positiveRootBucketAt] at budget
  push_cast at budget
  linarith only [budget]
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint3

end Merged_BetaKernelPositiveModel3Wide121

-- merged module BetaKernelPositiveModel3Wide123
section Merged_BetaKernelPositiveModel3Wide123
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint3
open BetaKernelPositiveModel3Rows
open scoped Classical BigOperators
set_option maxHeartbeats 8500000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

private theorem semanticWide123 (x : ℕ→ℚ) (one : x 0=1) (h : (((x 150) + (x 152) + (x 153) + (x 156) + (x 158) + (x 161) + (x 163) + (x 165) + (x 166) + (x 168) + (x 170) + (x 171) + (x 174) + (x 176) + (x 179) + (x 184) + (x 185) + (x 186) + (x 187) + (x 188) + (x 189) + (x 190) + (x 191) + (x 192) + (x 193) + (x 194) + (x 195) + (x 196) + (x 197) + (x 198) + (x 199) + (x 200) + (x 201) + (x 202) + (x 203) + (x 204) + (x 205) + (x 206) + (x 207) + (x 208) + (x 209) + (x 210) + (x 211) + (x 212) + (x 213) + (x 214) + (x 215) + (x 216) + (x 217) + (x 218) + (x 219) + (x 220) + (x 221) + (x 222) + (x 223) + (x 224) + (x 225) + (x 226) + (x 227) + (x 228) + (x 229) + (x 230) + (x 231) + (x 232) + (x 233) + (x 234) + (x 235) + (x 236) + (x 237) + (x 238) + (x 239) + (x 240) + (x 241) + (x 242) + (x 243) + (x 244) + (x 245) + (x 246) + (x 247) + (x 248) + (x 249) + (x 250) + (x 251) + (x 252) + (x 258) + (x 264) + (x 270) + (x 276) + (x 282) + (x 288) + (x 294) + (x 300) + (x 306) + (x 312) + (x 318) + (x 324) + (x 330) + (x 336) + (x 342) + (x 348) + (x 354) + (x 360) + (x 366) + (x 372) + (x 404) + (x 405) + (x 406) + (x 407) + (x 408) + (x 409) + (x 410) + (x 411) + (x 412) + (x 413) + (x 414) + (x 415) + (x 416) + (x 417) + (x 418) + (x 419) + (x 420) + (x 421) + (x 422) + (x 423) + (x 424) + (x 425) + (x 426) + (x 427) + (x 428) + (x 429) + (x 430) + (x 431) + (x 432) + (x 433) + (x 434) + (x 435) + (x 436) + (x 437) + (x 438) + (x 439) + (x 440) + (x 441) + (x 442) + (x 443) + (x 444) + (x 445) + (x 446) + (x 447) + (x 448) + (x 449) + (x 450) + (x 451) + (x 452) + (x 453) + (x 454) + (x 455) + (x 456) + (x 457) + (x 458) + (x 459) + (x 460) + (x 461) + (x 462) + (x 463) + (x 464) + (x 465) + (x 466) + (x 467) + (x 468) + (x 469) + (x 470) + (x 471) + (x 472) + (x 473) + (x 474) + (x 475) + (x 476) + (x 482) + (x 488) + (x 494) + (x 500) + (x 506) + (x 512) + (x 518) + (x 524) + (x 530) + (x 536) + (x 542) + (x 548) + (x 554) + (x 560) + (x 566) + (x 572) + (x 578) + (x 584) + (x 590) + (x 596) + (x 630) + (x 631) + (x 632) + (x 633) + (x 634) + (x 635) + (x 636) + (x 637) + (x 638) + (x 639) + (x 640) + (x 641) + (x 642) + (x 643) + (x 644) + (x 645) + (x 646) + (x 647) + (x 648) + (x 649) + (x 650) + (x 651) + (x 652) + (x 653) + (x 654) + (x 655) + (x 656) + (x 657) + (x 658) + (x 659) + (x 660) + (x 661) + (x 662) + (x 663) + (x 664) + (x 665) + (x 666) + (x 667) + (x 668) + (x 669) + (x 670) + (x 671) + (x 672) + (x 673) + (x 674) + (x 675) + (x 676) + (x 677) + (x 678) + (x 679) + (x 680) + (x 681) + (x 682) + (x 683) + (x 684) + (x 685) + (x 686) + (x 687) + (x 688) + (x 689) + (x 690) + (x 691) + (x 692) + (x 693) + (x 694) + (x 695) + (x 696) + (x 697) + (x 698) + (x 699) + (x 700) + (x 706) + (x 712) + (x 718) + (x 724) + (x 730) + (x 736) + (x 742) + (x 748) + (x 754) + (x 760) + (x 766) + (x 772) + (x 778) + (x 784) + (x 790) + (x 796) + (x 802) + (x 808) + (x 814) + (x 820)) ≤ (((8 : ℚ) * (x 4)) + (x 5)))) :
    positiveBeta3.Holds x 123 := by
  change r123.Holds x
  norm_num [r123,Row.Holds,Form.eval,one]
  linarith only [h]

theorem packedWide123 {v : Fin 4} (P : PackedInput v) (hm : v=3) (table : Fin 49→ℚ)
    (budget : ((∑ i,(exteriorPalette i).sourceOrder*P.extPole i : ℤ):ℚ)+((∑ k,packedOriginalCount P k:ℤ):ℚ)≤8*P.scalar 4+P.scalar 5) : positiveBeta3.Holds (packedPoint P hm table) 123 := by
  subst v
  apply semanticWide123 (packedPoint P rfl table) (Table.overlay_zero Table.positiveBeta3.tableSlot table (packedBase P rfl))
  change (((packedPoint P rfl table 150) + (packedPoint P rfl table 152) + (packedPoint P rfl table 153) + (packedPoint P rfl table 156) + (packedPoint P rfl table 158) + (packedPoint P rfl table 161) + (packedPoint P rfl table 163) + (packedPoint P rfl table 165) + (packedPoint P rfl table 166) + (packedPoint P rfl table 168) + (packedPoint P rfl table 170) + (packedPoint P rfl table 171) + (packedPoint P rfl table 174) + (packedPoint P rfl table 176) + (packedPoint P rfl table 179) + (packedPoint P rfl table 184) + (packedPoint P rfl table 185) + (packedPoint P rfl table 186) + (packedPoint P rfl table 187) + (packedPoint P rfl table 188) + (packedPoint P rfl table 189) + (packedPoint P rfl table 190) + (packedPoint P rfl table 191) + (packedPoint P rfl table 192) + (packedPoint P rfl table 193) + (packedPoint P rfl table 194) + (packedPoint P rfl table 195) + (packedPoint P rfl table 196) + (packedPoint P rfl table 197) + (packedPoint P rfl table 198) + (packedPoint P rfl table 199) + (packedPoint P rfl table 200) + (packedPoint P rfl table 201) + (packedPoint P rfl table 202) + (packedPoint P rfl table 203) + (packedPoint P rfl table 204) + (packedPoint P rfl table 205) + (packedPoint P rfl table 206) + (packedPoint P rfl table 207) + (packedPoint P rfl table 208) + (packedPoint P rfl table 209) + (packedPoint P rfl table 210) + (packedPoint P rfl table 211) + (packedPoint P rfl table 212) + (packedPoint P rfl table 213) + (packedPoint P rfl table 214) + (packedPoint P rfl table 215) + (packedPoint P rfl table 216) + (packedPoint P rfl table 217) + (packedPoint P rfl table 218) + (packedPoint P rfl table 219) + (packedPoint P rfl table 220) + (packedPoint P rfl table 221) + (packedPoint P rfl table 222) + (packedPoint P rfl table 223) + (packedPoint P rfl table 224) + (packedPoint P rfl table 225) + (packedPoint P rfl table 226) + (packedPoint P rfl table 227) + (packedPoint P rfl table 228) + (packedPoint P rfl table 229) + (packedPoint P rfl table 230) + (packedPoint P rfl table 231) + (packedPoint P rfl table 232) + (packedPoint P rfl table 233) + (packedPoint P rfl table 234) + (packedPoint P rfl table 235) + (packedPoint P rfl table 236) + (packedPoint P rfl table 237) + (packedPoint P rfl table 238) + (packedPoint P rfl table 239) + (packedPoint P rfl table 240) + (packedPoint P rfl table 241) + (packedPoint P rfl table 242) + (packedPoint P rfl table 243) + (packedPoint P rfl table 244) + (packedPoint P rfl table 245) + (packedPoint P rfl table 246) + (packedPoint P rfl table 247) + (packedPoint P rfl table 248) + (packedPoint P rfl table 249) + (packedPoint P rfl table 250) + (packedPoint P rfl table 251) + (packedPoint P rfl table 252) + (packedPoint P rfl table 258) + (packedPoint P rfl table 264) + (packedPoint P rfl table 270) + (packedPoint P rfl table 276) + (packedPoint P rfl table 282) + (packedPoint P rfl table 288) + (packedPoint P rfl table 294) + (packedPoint P rfl table 300) + (packedPoint P rfl table 306) + (packedPoint P rfl table 312) + (packedPoint P rfl table 318) + (packedPoint P rfl table 324) + (packedPoint P rfl table 330) + (packedPoint P rfl table 336) + (packedPoint P rfl table 342) + (packedPoint P rfl table 348) + (packedPoint P rfl table 354) + (packedPoint P rfl table 360) + (packedPoint P rfl table 366) + (packedPoint P rfl table 372) + (packedPoint P rfl table 404) + (packedPoint P rfl table 405) + (packedPoint P rfl table 406) + (packedPoint P rfl table 407) + (packedPoint P rfl table 408) + (packedPoint P rfl table 409) + (packedPoint P rfl table 410) + (packedPoint P rfl table 411) + (packedPoint P rfl table 412) + (packedPoint P rfl table 413) + (packedPoint P rfl table 414) + (packedPoint P rfl table 415) + (packedPoint P rfl table 416) + (packedPoint P rfl table 417) + (packedPoint P rfl table 418) + (packedPoint P rfl table 419) + (packedPoint P rfl table 420) + (packedPoint P rfl table 421) + (packedPoint P rfl table 422) + (packedPoint P rfl table 423) + (packedPoint P rfl table 424) + (packedPoint P rfl table 425) + (packedPoint P rfl table 426) + (packedPoint P rfl table 427) + (packedPoint P rfl table 428) + (packedPoint P rfl table 429) + (packedPoint P rfl table 430) + (packedPoint P rfl table 431) + (packedPoint P rfl table 432) + (packedPoint P rfl table 433) + (packedPoint P rfl table 434) + (packedPoint P rfl table 435) + (packedPoint P rfl table 436) + (packedPoint P rfl table 437) + (packedPoint P rfl table 438) + (packedPoint P rfl table 439) + (packedPoint P rfl table 440) + (packedPoint P rfl table 441) + (packedPoint P rfl table 442) + (packedPoint P rfl table 443) + (packedPoint P rfl table 444) + (packedPoint P rfl table 445) + (packedPoint P rfl table 446) + (packedPoint P rfl table 447) + (packedPoint P rfl table 448) + (packedPoint P rfl table 449) + (packedPoint P rfl table 450) + (packedPoint P rfl table 451) + (packedPoint P rfl table 452) + (packedPoint P rfl table 453) + (packedPoint P rfl table 454) + (packedPoint P rfl table 455) + (packedPoint P rfl table 456) + (packedPoint P rfl table 457) + (packedPoint P rfl table 458) + (packedPoint P rfl table 459) + (packedPoint P rfl table 460) + (packedPoint P rfl table 461) + (packedPoint P rfl table 462) + (packedPoint P rfl table 463) + (packedPoint P rfl table 464) + (packedPoint P rfl table 465) + (packedPoint P rfl table 466) + (packedPoint P rfl table 467) + (packedPoint P rfl table 468) + (packedPoint P rfl table 469) + (packedPoint P rfl table 470) + (packedPoint P rfl table 471) + (packedPoint P rfl table 472) + (packedPoint P rfl table 473) + (packedPoint P rfl table 474) + (packedPoint P rfl table 475) + (packedPoint P rfl table 476) + (packedPoint P rfl table 482) + (packedPoint P rfl table 488) + (packedPoint P rfl table 494) + (packedPoint P rfl table 500) + (packedPoint P rfl table 506) + (packedPoint P rfl table 512) + (packedPoint P rfl table 518) + (packedPoint P rfl table 524) + (packedPoint P rfl table 530) + (packedPoint P rfl table 536) + (packedPoint P rfl table 542) + (packedPoint P rfl table 548) + (packedPoint P rfl table 554) + (packedPoint P rfl table 560) + (packedPoint P rfl table 566) + (packedPoint P rfl table 572) + (packedPoint P rfl table 578) + (packedPoint P rfl table 584) + (packedPoint P rfl table 590) + (packedPoint P rfl table 596) + (packedPoint P rfl table 630) + (packedPoint P rfl table 631) + (packedPoint P rfl table 632) + (packedPoint P rfl table 633) + (packedPoint P rfl table 634) + (packedPoint P rfl table 635) + (packedPoint P rfl table 636) + (packedPoint P rfl table 637) + (packedPoint P rfl table 638) + (packedPoint P rfl table 639) + (packedPoint P rfl table 640) + (packedPoint P rfl table 641) + (packedPoint P rfl table 642) + (packedPoint P rfl table 643) + (packedPoint P rfl table 644) + (packedPoint P rfl table 645) + (packedPoint P rfl table 646) + (packedPoint P rfl table 647) + (packedPoint P rfl table 648) + (packedPoint P rfl table 649) + (packedPoint P rfl table 650) + (packedPoint P rfl table 651) + (packedPoint P rfl table 652) + (packedPoint P rfl table 653) + (packedPoint P rfl table 654) + (packedPoint P rfl table 655) + (packedPoint P rfl table 656) + (packedPoint P rfl table 657) + (packedPoint P rfl table 658) + (packedPoint P rfl table 659) + (packedPoint P rfl table 660) + (packedPoint P rfl table 661) + (packedPoint P rfl table 662) + (packedPoint P rfl table 663) + (packedPoint P rfl table 664) + (packedPoint P rfl table 665) + (packedPoint P rfl table 666) + (packedPoint P rfl table 667) + (packedPoint P rfl table 668) + (packedPoint P rfl table 669) + (packedPoint P rfl table 670) + (packedPoint P rfl table 671) + (packedPoint P rfl table 672) + (packedPoint P rfl table 673) + (packedPoint P rfl table 674) + (packedPoint P rfl table 675) + (packedPoint P rfl table 676) + (packedPoint P rfl table 677) + (packedPoint P rfl table 678) + (packedPoint P rfl table 679) + (packedPoint P rfl table 680) + (packedPoint P rfl table 681) + (packedPoint P rfl table 682) + (packedPoint P rfl table 683) + (packedPoint P rfl table 684) + (packedPoint P rfl table 685) + (packedPoint P rfl table 686) + (packedPoint P rfl table 687) + (packedPoint P rfl table 688) + (packedPoint P rfl table 689) + (packedPoint P rfl table 690) + (packedPoint P rfl table 691) + (packedPoint P rfl table 692) + (packedPoint P rfl table 693) + (packedPoint P rfl table 694) + (packedPoint P rfl table 695) + (packedPoint P rfl table 696) + (packedPoint P rfl table 697) + (packedPoint P rfl table 698) + (packedPoint P rfl table 699) + (packedPoint P rfl table 700) + (packedPoint P rfl table 706) + (packedPoint P rfl table 712) + (packedPoint P rfl table 718) + (packedPoint P rfl table 724) + (packedPoint P rfl table 730) + (packedPoint P rfl table 736) + (packedPoint P rfl table 742) + (packedPoint P rfl table 748) + (packedPoint P rfl table 754) + (packedPoint P rfl table 760) + (packedPoint P rfl table 766) + (packedPoint P rfl table 772) + (packedPoint P rfl table 778) + (packedPoint P rfl table 784) + (packedPoint P rfl table 790) + (packedPoint P rfl table 796) + (packedPoint P rfl table 802) + (packedPoint P rfl table 808) + (packedPoint P rfl table 814) + (packedPoint P rfl table 820)) ≤ (((8 : ℚ) * (packedPoint P rfl table 4)) + (packedPoint P rfl table 5)))
  have at630 : packedPoint P rfl table 630=(P.nodeColumn .B ⟨0,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=630 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (630:ℕ)≠0),dite_eq_right none]
    rfl
  have at631 : packedPoint P rfl table 631=(P.nodeColumn .B ⟨1,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=631 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (631:ℕ)≠0),dite_eq_right none]
    rfl
  have at640 : packedPoint P rfl table 640=(P.nodeColumn .B ⟨10,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=640 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (640:ℕ)≠0),dite_eq_right none]
    rfl
  have at641 : packedPoint P rfl table 641=(P.nodeColumn .B ⟨11,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=641 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (641:ℕ)≠0),dite_eq_right none]
    rfl
  have at642 : packedPoint P rfl table 642=(P.nodeColumn .B ⟨12,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=642 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (642:ℕ)≠0),dite_eq_right none]
    rfl
  have at643 : packedPoint P rfl table 643=(P.nodeColumn .B ⟨13,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=643 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (643:ℕ)≠0),dite_eq_right none]
    rfl
  have at644 : packedPoint P rfl table 644=(P.nodeColumn .B ⟨14,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=644 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (644:ℕ)≠0),dite_eq_right none]
    rfl
  have at645 : packedPoint P rfl table 645=(P.nodeColumn .B ⟨15,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=645 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (645:ℕ)≠0),dite_eq_right none]
    rfl
  have at646 : packedPoint P rfl table 646=(P.nodeColumn .B ⟨16,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=646 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (646:ℕ)≠0),dite_eq_right none]
    rfl
  have at647 : packedPoint P rfl table 647=(P.nodeColumn .B ⟨17,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=647 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (647:ℕ)≠0),dite_eq_right none]
    rfl
  have at648 : packedPoint P rfl table 648=(P.nodeColumn .B ⟨18,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=648 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (648:ℕ)≠0),dite_eq_right none]
    rfl
  have at649 : packedPoint P rfl table 649=(P.nodeColumn .B ⟨19,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=649 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (649:ℕ)≠0),dite_eq_right none]
    rfl
  have at632 : packedPoint P rfl table 632=(P.nodeColumn .B ⟨2,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=632 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (632:ℕ)≠0),dite_eq_right none]
    rfl
  have at650 : packedPoint P rfl table 650=(P.nodeColumn .B ⟨20,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=650 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (650:ℕ)≠0),dite_eq_right none]
    rfl
  have at651 : packedPoint P rfl table 651=(P.nodeColumn .B ⟨21,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=651 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (651:ℕ)≠0),dite_eq_right none]
    rfl
  have at652 : packedPoint P rfl table 652=(P.nodeColumn .B ⟨22,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=652 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (652:ℕ)≠0),dite_eq_right none]
    rfl
  have at653 : packedPoint P rfl table 653=(P.nodeColumn .B ⟨23,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=653 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (653:ℕ)≠0),dite_eq_right none]
    rfl
  have at654 : packedPoint P rfl table 654=(P.nodeColumn .B ⟨24,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=654 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (654:ℕ)≠0),dite_eq_right none]
    rfl
  have at655 : packedPoint P rfl table 655=(P.nodeColumn .B ⟨25,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=655 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (655:ℕ)≠0),dite_eq_right none]
    rfl
  have at656 : packedPoint P rfl table 656=(P.nodeColumn .B ⟨26,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=656 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (656:ℕ)≠0),dite_eq_right none]
    rfl
  have at657 : packedPoint P rfl table 657=(P.nodeColumn .B ⟨27,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=657 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (657:ℕ)≠0),dite_eq_right none]
    rfl
  have at658 : packedPoint P rfl table 658=(P.nodeColumn .B ⟨28,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=658 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (658:ℕ)≠0),dite_eq_right none]
    rfl
  have at659 : packedPoint P rfl table 659=(P.nodeColumn .B ⟨29,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=659 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (659:ℕ)≠0),dite_eq_right none]
    rfl
  have at633 : packedPoint P rfl table 633=(P.nodeColumn .B ⟨3,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=633 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (633:ℕ)≠0),dite_eq_right none]
    rfl
  have at660 : packedPoint P rfl table 660=(P.nodeColumn .B ⟨30,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=660 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (660:ℕ)≠0),dite_eq_right none]
    rfl
  have at661 : packedPoint P rfl table 661=(P.nodeColumn .B ⟨31,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=661 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (661:ℕ)≠0),dite_eq_right none]
    rfl
  have at662 : packedPoint P rfl table 662=(P.nodeColumn .B ⟨32,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=662 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (662:ℕ)≠0),dite_eq_right none]
    rfl
  have at663 : packedPoint P rfl table 663=(P.nodeColumn .B ⟨33,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=663 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (663:ℕ)≠0),dite_eq_right none]
    rfl
  have at664 : packedPoint P rfl table 664=(P.nodeColumn .B ⟨34,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=664 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (664:ℕ)≠0),dite_eq_right none]
    rfl
  have at665 : packedPoint P rfl table 665=(P.nodeColumn .B ⟨35,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=665 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (665:ℕ)≠0),dite_eq_right none]
    rfl
  have at666 : packedPoint P rfl table 666=(P.nodeColumn .B ⟨36,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=666 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (666:ℕ)≠0),dite_eq_right none]
    rfl
  have at667 : packedPoint P rfl table 667=(P.nodeColumn .B ⟨37,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=667 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (667:ℕ)≠0),dite_eq_right none]
    rfl
  have at668 : packedPoint P rfl table 668=(P.nodeColumn .B ⟨38,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=668 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (668:ℕ)≠0),dite_eq_right none]
    rfl
  have at669 : packedPoint P rfl table 669=(P.nodeColumn .B ⟨39,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=669 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (669:ℕ)≠0),dite_eq_right none]
    rfl
  have at634 : packedPoint P rfl table 634=(P.nodeColumn .B ⟨4,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=634 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (634:ℕ)≠0),dite_eq_right none]
    rfl
  have at670 : packedPoint P rfl table 670=(P.nodeColumn .B ⟨40,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=670 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (670:ℕ)≠0),dite_eq_right none]
    rfl
  have at671 : packedPoint P rfl table 671=(P.nodeColumn .B ⟨41,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=671 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (671:ℕ)≠0),dite_eq_right none]
    rfl
  have at672 : packedPoint P rfl table 672=(P.nodeColumn .B ⟨42,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=672 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (672:ℕ)≠0),dite_eq_right none]
    rfl
  have at673 : packedPoint P rfl table 673=(P.nodeColumn .B ⟨43,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=673 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (673:ℕ)≠0),dite_eq_right none]
    rfl
  have at674 : packedPoint P rfl table 674=(P.nodeColumn .B ⟨44,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=674 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (674:ℕ)≠0),dite_eq_right none]
    rfl
  have at675 : packedPoint P rfl table 675=(P.nodeColumn .B ⟨45,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=675 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (675:ℕ)≠0),dite_eq_right none]
    rfl
  have at676 : packedPoint P rfl table 676=(P.nodeColumn .B ⟨46,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=676 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (676:ℕ)≠0),dite_eq_right none]
    rfl
  have at677 : packedPoint P rfl table 677=(P.nodeColumn .B ⟨47,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=677 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (677:ℕ)≠0),dite_eq_right none]
    rfl
  have at678 : packedPoint P rfl table 678=(P.nodeColumn .B ⟨48,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=678 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (678:ℕ)≠0),dite_eq_right none]
    rfl
  have at679 : packedPoint P rfl table 679=(P.nodeColumn .B ⟨49,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=679 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (679:ℕ)≠0),dite_eq_right none]
    rfl
  have at635 : packedPoint P rfl table 635=(P.nodeColumn .B ⟨5,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=635 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (635:ℕ)≠0),dite_eq_right none]
    rfl
  have at680 : packedPoint P rfl table 680=(P.nodeColumn .B ⟨50,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=680 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (680:ℕ)≠0),dite_eq_right none]
    rfl
  have at681 : packedPoint P rfl table 681=(P.nodeColumn .B ⟨51,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=681 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (681:ℕ)≠0),dite_eq_right none]
    rfl
  have at682 : packedPoint P rfl table 682=(P.nodeColumn .B ⟨52,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=682 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (682:ℕ)≠0),dite_eq_right none]
    rfl
  have at683 : packedPoint P rfl table 683=(P.nodeColumn .B ⟨53,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=683 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (683:ℕ)≠0),dite_eq_right none]
    rfl
  have at684 : packedPoint P rfl table 684=(P.nodeColumn .B ⟨54,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=684 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (684:ℕ)≠0),dite_eq_right none]
    rfl
  have at685 : packedPoint P rfl table 685=(P.nodeColumn .B ⟨55,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=685 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (685:ℕ)≠0),dite_eq_right none]
    rfl
  have at686 : packedPoint P rfl table 686=(P.nodeColumn .B ⟨56,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=686 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (686:ℕ)≠0),dite_eq_right none]
    rfl
  have at687 : packedPoint P rfl table 687=(P.nodeColumn .B ⟨57,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=687 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (687:ℕ)≠0),dite_eq_right none]
    rfl
  have at688 : packedPoint P rfl table 688=(P.nodeColumn .B ⟨58,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=688 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (688:ℕ)≠0),dite_eq_right none]
    rfl
  have at689 : packedPoint P rfl table 689=(P.nodeColumn .B ⟨59,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=689 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (689:ℕ)≠0),dite_eq_right none]
    rfl
  have at636 : packedPoint P rfl table 636=(P.nodeColumn .B ⟨6,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=636 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (636:ℕ)≠0),dite_eq_right none]
    rfl
  have at690 : packedPoint P rfl table 690=(P.nodeColumn .B ⟨60,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=690 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (690:ℕ)≠0),dite_eq_right none]
    rfl
  have at691 : packedPoint P rfl table 691=(P.nodeColumn .B ⟨61,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=691 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (691:ℕ)≠0),dite_eq_right none]
    rfl
  have at692 : packedPoint P rfl table 692=(P.nodeColumn .B ⟨62,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=692 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (692:ℕ)≠0),dite_eq_right none]
    rfl
  have at693 : packedPoint P rfl table 693=(P.nodeColumn .B ⟨63,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=693 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (693:ℕ)≠0),dite_eq_right none]
    rfl
  have at694 : packedPoint P rfl table 694=(P.nodeColumn .B ⟨64,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=694 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (694:ℕ)≠0),dite_eq_right none]
    rfl
  have at695 : packedPoint P rfl table 695=(P.nodeColumn .B ⟨65,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=695 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (695:ℕ)≠0),dite_eq_right none]
    rfl
  have at696 : packedPoint P rfl table 696=(P.nodeColumn .B ⟨66,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=696 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (696:ℕ)≠0),dite_eq_right none]
    rfl
  have at697 : packedPoint P rfl table 697=(P.nodeColumn .B ⟨67,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=697 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (697:ℕ)≠0),dite_eq_right none]
    rfl
  have at698 : packedPoint P rfl table 698=(P.nodeColumn .B ⟨68,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=698 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (698:ℕ)≠0),dite_eq_right none]
    rfl
  have at699 : packedPoint P rfl table 699=(P.nodeColumn .B ⟨69,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=699 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (699:ℕ)≠0),dite_eq_right none]
    rfl
  have at637 : packedPoint P rfl table 637=(P.nodeColumn .B ⟨7,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=637 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (637:ℕ)≠0),dite_eq_right none]
    rfl
  have at638 : packedPoint P rfl table 638=(P.nodeColumn .B ⟨8,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=638 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (638:ℕ)≠0),dite_eq_right none]
    rfl
  have at639 : packedPoint P rfl table 639=(P.nodeColumn .B ⟨9,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=639 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (639:ℕ)≠0),dite_eq_right none]
    rfl
  have at184 : packedPoint P rfl table 184=(P.nodeColumn .H ⟨0,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=184 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (184:ℕ)≠0),dite_eq_right none]
    rfl
  have at185 : packedPoint P rfl table 185=(P.nodeColumn .H ⟨1,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=185 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (185:ℕ)≠0),dite_eq_right none]
    rfl
  have at194 : packedPoint P rfl table 194=(P.nodeColumn .H ⟨10,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=194 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (194:ℕ)≠0),dite_eq_right none]
    rfl
  have at195 : packedPoint P rfl table 195=(P.nodeColumn .H ⟨11,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=195 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (195:ℕ)≠0),dite_eq_right none]
    rfl
  have at196 : packedPoint P rfl table 196=(P.nodeColumn .H ⟨12,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=196 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (196:ℕ)≠0),dite_eq_right none]
    rfl
  have at197 : packedPoint P rfl table 197=(P.nodeColumn .H ⟨13,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=197 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (197:ℕ)≠0),dite_eq_right none]
    rfl
  have at198 : packedPoint P rfl table 198=(P.nodeColumn .H ⟨14,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=198 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (198:ℕ)≠0),dite_eq_right none]
    rfl
  have at199 : packedPoint P rfl table 199=(P.nodeColumn .H ⟨15,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=199 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (199:ℕ)≠0),dite_eq_right none]
    rfl
  have at200 : packedPoint P rfl table 200=(P.nodeColumn .H ⟨16,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=200 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (200:ℕ)≠0),dite_eq_right none]
    rfl
  have at201 : packedPoint P rfl table 201=(P.nodeColumn .H ⟨17,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=201 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (201:ℕ)≠0),dite_eq_right none]
    rfl
  have at202 : packedPoint P rfl table 202=(P.nodeColumn .H ⟨18,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=202 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (202:ℕ)≠0),dite_eq_right none]
    rfl
  have at203 : packedPoint P rfl table 203=(P.nodeColumn .H ⟨19,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=203 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (203:ℕ)≠0),dite_eq_right none]
    rfl
  have at186 : packedPoint P rfl table 186=(P.nodeColumn .H ⟨2,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=186 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (186:ℕ)≠0),dite_eq_right none]
    rfl
  have at204 : packedPoint P rfl table 204=(P.nodeColumn .H ⟨20,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=204 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (204:ℕ)≠0),dite_eq_right none]
    rfl
  have at205 : packedPoint P rfl table 205=(P.nodeColumn .H ⟨21,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=205 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (205:ℕ)≠0),dite_eq_right none]
    rfl
  have at206 : packedPoint P rfl table 206=(P.nodeColumn .H ⟨22,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=206 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (206:ℕ)≠0),dite_eq_right none]
    rfl
  have at207 : packedPoint P rfl table 207=(P.nodeColumn .H ⟨23,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=207 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (207:ℕ)≠0),dite_eq_right none]
    rfl
  have at208 : packedPoint P rfl table 208=(P.nodeColumn .H ⟨24,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=208 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (208:ℕ)≠0),dite_eq_right none]
    rfl
  have at209 : packedPoint P rfl table 209=(P.nodeColumn .H ⟨25,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=209 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (209:ℕ)≠0),dite_eq_right none]
    rfl
  have at210 : packedPoint P rfl table 210=(P.nodeColumn .H ⟨26,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=210 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (210:ℕ)≠0),dite_eq_right none]
    rfl
  have at211 : packedPoint P rfl table 211=(P.nodeColumn .H ⟨27,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=211 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (211:ℕ)≠0),dite_eq_right none]
    rfl
  have at212 : packedPoint P rfl table 212=(P.nodeColumn .H ⟨28,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=212 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (212:ℕ)≠0),dite_eq_right none]
    rfl
  have at213 : packedPoint P rfl table 213=(P.nodeColumn .H ⟨29,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=213 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (213:ℕ)≠0),dite_eq_right none]
    rfl
  have at187 : packedPoint P rfl table 187=(P.nodeColumn .H ⟨3,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=187 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (187:ℕ)≠0),dite_eq_right none]
    rfl
  have at214 : packedPoint P rfl table 214=(P.nodeColumn .H ⟨30,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=214 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (214:ℕ)≠0),dite_eq_right none]
    rfl
  have at215 : packedPoint P rfl table 215=(P.nodeColumn .H ⟨31,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=215 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (215:ℕ)≠0),dite_eq_right none]
    rfl
  have at216 : packedPoint P rfl table 216=(P.nodeColumn .H ⟨32,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=216 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (216:ℕ)≠0),dite_eq_right none]
    rfl
  have at217 : packedPoint P rfl table 217=(P.nodeColumn .H ⟨33,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=217 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (217:ℕ)≠0),dite_eq_right none]
    rfl
  have at218 : packedPoint P rfl table 218=(P.nodeColumn .H ⟨34,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=218 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (218:ℕ)≠0),dite_eq_right none]
    rfl
  have at219 : packedPoint P rfl table 219=(P.nodeColumn .H ⟨35,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=219 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (219:ℕ)≠0),dite_eq_right none]
    rfl
  have at220 : packedPoint P rfl table 220=(P.nodeColumn .H ⟨36,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=220 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (220:ℕ)≠0),dite_eq_right none]
    rfl
  have at221 : packedPoint P rfl table 221=(P.nodeColumn .H ⟨37,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=221 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (221:ℕ)≠0),dite_eq_right none]
    rfl
  have at222 : packedPoint P rfl table 222=(P.nodeColumn .H ⟨38,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=222 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (222:ℕ)≠0),dite_eq_right none]
    rfl
  have at223 : packedPoint P rfl table 223=(P.nodeColumn .H ⟨39,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=223 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (223:ℕ)≠0),dite_eq_right none]
    rfl
  have at188 : packedPoint P rfl table 188=(P.nodeColumn .H ⟨4,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=188 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (188:ℕ)≠0),dite_eq_right none]
    rfl
  have at224 : packedPoint P rfl table 224=(P.nodeColumn .H ⟨40,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=224 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (224:ℕ)≠0),dite_eq_right none]
    rfl
  have at225 : packedPoint P rfl table 225=(P.nodeColumn .H ⟨41,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=225 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (225:ℕ)≠0),dite_eq_right none]
    rfl
  have at226 : packedPoint P rfl table 226=(P.nodeColumn .H ⟨42,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=226 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (226:ℕ)≠0),dite_eq_right none]
    rfl
  have at227 : packedPoint P rfl table 227=(P.nodeColumn .H ⟨43,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=227 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (227:ℕ)≠0),dite_eq_right none]
    rfl
  have at228 : packedPoint P rfl table 228=(P.nodeColumn .H ⟨44,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=228 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (228:ℕ)≠0),dite_eq_right none]
    rfl
  have at229 : packedPoint P rfl table 229=(P.nodeColumn .H ⟨45,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=229 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (229:ℕ)≠0),dite_eq_right none]
    rfl
  have at230 : packedPoint P rfl table 230=(P.nodeColumn .H ⟨46,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=230 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (230:ℕ)≠0),dite_eq_right none]
    rfl
  have at231 : packedPoint P rfl table 231=(P.nodeColumn .H ⟨47,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=231 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (231:ℕ)≠0),dite_eq_right none]
    rfl
  have at232 : packedPoint P rfl table 232=(P.nodeColumn .H ⟨48,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=232 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (232:ℕ)≠0),dite_eq_right none]
    rfl
  have at233 : packedPoint P rfl table 233=(P.nodeColumn .H ⟨49,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=233 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (233:ℕ)≠0),dite_eq_right none]
    rfl
  have at189 : packedPoint P rfl table 189=(P.nodeColumn .H ⟨5,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=189 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (189:ℕ)≠0),dite_eq_right none]
    rfl
  have at234 : packedPoint P rfl table 234=(P.nodeColumn .H ⟨50,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=234 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (234:ℕ)≠0),dite_eq_right none]
    rfl
  have at235 : packedPoint P rfl table 235=(P.nodeColumn .H ⟨51,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=235 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (235:ℕ)≠0),dite_eq_right none]
    rfl
  have at236 : packedPoint P rfl table 236=(P.nodeColumn .H ⟨52,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=236 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (236:ℕ)≠0),dite_eq_right none]
    rfl
  have at237 : packedPoint P rfl table 237=(P.nodeColumn .H ⟨53,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=237 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (237:ℕ)≠0),dite_eq_right none]
    rfl
  have at238 : packedPoint P rfl table 238=(P.nodeColumn .H ⟨54,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=238 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (238:ℕ)≠0),dite_eq_right none]
    rfl
  have at239 : packedPoint P rfl table 239=(P.nodeColumn .H ⟨55,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=239 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (239:ℕ)≠0),dite_eq_right none]
    rfl
  have at240 : packedPoint P rfl table 240=(P.nodeColumn .H ⟨56,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=240 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (240:ℕ)≠0),dite_eq_right none]
    rfl
  have at241 : packedPoint P rfl table 241=(P.nodeColumn .H ⟨57,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=241 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (241:ℕ)≠0),dite_eq_right none]
    rfl
  have at242 : packedPoint P rfl table 242=(P.nodeColumn .H ⟨58,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=242 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (242:ℕ)≠0),dite_eq_right none]
    rfl
  have at243 : packedPoint P rfl table 243=(P.nodeColumn .H ⟨59,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=243 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (243:ℕ)≠0),dite_eq_right none]
    rfl
  have at190 : packedPoint P rfl table 190=(P.nodeColumn .H ⟨6,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=190 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (190:ℕ)≠0),dite_eq_right none]
    rfl
  have at244 : packedPoint P rfl table 244=(P.nodeColumn .H ⟨60,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=244 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (244:ℕ)≠0),dite_eq_right none]
    rfl
  have at245 : packedPoint P rfl table 245=(P.nodeColumn .H ⟨61,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=245 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (245:ℕ)≠0),dite_eq_right none]
    rfl
  have at246 : packedPoint P rfl table 246=(P.nodeColumn .H ⟨62,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=246 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (246:ℕ)≠0),dite_eq_right none]
    rfl
  have at247 : packedPoint P rfl table 247=(P.nodeColumn .H ⟨63,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=247 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (247:ℕ)≠0),dite_eq_right none]
    rfl
  have at248 : packedPoint P rfl table 248=(P.nodeColumn .H ⟨64,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=248 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (248:ℕ)≠0),dite_eq_right none]
    rfl
  have at249 : packedPoint P rfl table 249=(P.nodeColumn .H ⟨65,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=249 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (249:ℕ)≠0),dite_eq_right none]
    rfl
  have at250 : packedPoint P rfl table 250=(P.nodeColumn .H ⟨66,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=250 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (250:ℕ)≠0),dite_eq_right none]
    rfl
  have at251 : packedPoint P rfl table 251=(P.nodeColumn .H ⟨67,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=251 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (251:ℕ)≠0),dite_eq_right none]
    rfl
  have at191 : packedPoint P rfl table 191=(P.nodeColumn .H ⟨7,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=191 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (191:ℕ)≠0),dite_eq_right none]
    rfl
  have at192 : packedPoint P rfl table 192=(P.nodeColumn .H ⟨8,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=192 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (192:ℕ)≠0),dite_eq_right none]
    rfl
  have at193 : packedPoint P rfl table 193=(P.nodeColumn .H ⟨9,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=193 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (193:ℕ)≠0),dite_eq_right none]
    rfl
  have at404 : packedPoint P rfl table 404=(P.nodeColumn .T ⟨0,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=404 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (404:ℕ)≠0),dite_eq_right none]
    rfl
  have at405 : packedPoint P rfl table 405=(P.nodeColumn .T ⟨1,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=405 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (405:ℕ)≠0),dite_eq_right none]
    rfl
  have at414 : packedPoint P rfl table 414=(P.nodeColumn .T ⟨10,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=414 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (414:ℕ)≠0),dite_eq_right none]
    rfl
  have at415 : packedPoint P rfl table 415=(P.nodeColumn .T ⟨11,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=415 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (415:ℕ)≠0),dite_eq_right none]
    rfl
  have at416 : packedPoint P rfl table 416=(P.nodeColumn .T ⟨12,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=416 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (416:ℕ)≠0),dite_eq_right none]
    rfl
  have at417 : packedPoint P rfl table 417=(P.nodeColumn .T ⟨13,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=417 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (417:ℕ)≠0),dite_eq_right none]
    rfl
  have at418 : packedPoint P rfl table 418=(P.nodeColumn .T ⟨14,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=418 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (418:ℕ)≠0),dite_eq_right none]
    rfl
  have at419 : packedPoint P rfl table 419=(P.nodeColumn .T ⟨15,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=419 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (419:ℕ)≠0),dite_eq_right none]
    rfl
  have at420 : packedPoint P rfl table 420=(P.nodeColumn .T ⟨16,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=420 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (420:ℕ)≠0),dite_eq_right none]
    rfl
  have at421 : packedPoint P rfl table 421=(P.nodeColumn .T ⟨17,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=421 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (421:ℕ)≠0),dite_eq_right none]
    rfl
  have at422 : packedPoint P rfl table 422=(P.nodeColumn .T ⟨18,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=422 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (422:ℕ)≠0),dite_eq_right none]
    rfl
  have at423 : packedPoint P rfl table 423=(P.nodeColumn .T ⟨19,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=423 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (423:ℕ)≠0),dite_eq_right none]
    rfl
  have at406 : packedPoint P rfl table 406=(P.nodeColumn .T ⟨2,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=406 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (406:ℕ)≠0),dite_eq_right none]
    rfl
  have at424 : packedPoint P rfl table 424=(P.nodeColumn .T ⟨20,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=424 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (424:ℕ)≠0),dite_eq_right none]
    rfl
  have at425 : packedPoint P rfl table 425=(P.nodeColumn .T ⟨21,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=425 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (425:ℕ)≠0),dite_eq_right none]
    rfl
  have at426 : packedPoint P rfl table 426=(P.nodeColumn .T ⟨22,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=426 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (426:ℕ)≠0),dite_eq_right none]
    rfl
  have at427 : packedPoint P rfl table 427=(P.nodeColumn .T ⟨23,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=427 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (427:ℕ)≠0),dite_eq_right none]
    rfl
  have at428 : packedPoint P rfl table 428=(P.nodeColumn .T ⟨24,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=428 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (428:ℕ)≠0),dite_eq_right none]
    rfl
  have at429 : packedPoint P rfl table 429=(P.nodeColumn .T ⟨25,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=429 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (429:ℕ)≠0),dite_eq_right none]
    rfl
  have at430 : packedPoint P rfl table 430=(P.nodeColumn .T ⟨26,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=430 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (430:ℕ)≠0),dite_eq_right none]
    rfl
  have at431 : packedPoint P rfl table 431=(P.nodeColumn .T ⟨27,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=431 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (431:ℕ)≠0),dite_eq_right none]
    rfl
  have at432 : packedPoint P rfl table 432=(P.nodeColumn .T ⟨28,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=432 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (432:ℕ)≠0),dite_eq_right none]
    rfl
  have at433 : packedPoint P rfl table 433=(P.nodeColumn .T ⟨29,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=433 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (433:ℕ)≠0),dite_eq_right none]
    rfl
  have at407 : packedPoint P rfl table 407=(P.nodeColumn .T ⟨3,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=407 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (407:ℕ)≠0),dite_eq_right none]
    rfl
  have at434 : packedPoint P rfl table 434=(P.nodeColumn .T ⟨30,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=434 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (434:ℕ)≠0),dite_eq_right none]
    rfl
  have at435 : packedPoint P rfl table 435=(P.nodeColumn .T ⟨31,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=435 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (435:ℕ)≠0),dite_eq_right none]
    rfl
  have at436 : packedPoint P rfl table 436=(P.nodeColumn .T ⟨32,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=436 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (436:ℕ)≠0),dite_eq_right none]
    rfl
  have at437 : packedPoint P rfl table 437=(P.nodeColumn .T ⟨33,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=437 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (437:ℕ)≠0),dite_eq_right none]
    rfl
  have at438 : packedPoint P rfl table 438=(P.nodeColumn .T ⟨34,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=438 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (438:ℕ)≠0),dite_eq_right none]
    rfl
  have at439 : packedPoint P rfl table 439=(P.nodeColumn .T ⟨35,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=439 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (439:ℕ)≠0),dite_eq_right none]
    rfl
  have at440 : packedPoint P rfl table 440=(P.nodeColumn .T ⟨36,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=440 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (440:ℕ)≠0),dite_eq_right none]
    rfl
  have at441 : packedPoint P rfl table 441=(P.nodeColumn .T ⟨37,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=441 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (441:ℕ)≠0),dite_eq_right none]
    rfl
  have at442 : packedPoint P rfl table 442=(P.nodeColumn .T ⟨38,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=442 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (442:ℕ)≠0),dite_eq_right none]
    rfl
  have at443 : packedPoint P rfl table 443=(P.nodeColumn .T ⟨39,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=443 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (443:ℕ)≠0),dite_eq_right none]
    rfl
  have at408 : packedPoint P rfl table 408=(P.nodeColumn .T ⟨4,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=408 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (408:ℕ)≠0),dite_eq_right none]
    rfl
  have at444 : packedPoint P rfl table 444=(P.nodeColumn .T ⟨40,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=444 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (444:ℕ)≠0),dite_eq_right none]
    rfl
  have at445 : packedPoint P rfl table 445=(P.nodeColumn .T ⟨41,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=445 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (445:ℕ)≠0),dite_eq_right none]
    rfl
  have at446 : packedPoint P rfl table 446=(P.nodeColumn .T ⟨42,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=446 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (446:ℕ)≠0),dite_eq_right none]
    rfl
  have at447 : packedPoint P rfl table 447=(P.nodeColumn .T ⟨43,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=447 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (447:ℕ)≠0),dite_eq_right none]
    rfl
  have at448 : packedPoint P rfl table 448=(P.nodeColumn .T ⟨44,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=448 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (448:ℕ)≠0),dite_eq_right none]
    rfl
  have at449 : packedPoint P rfl table 449=(P.nodeColumn .T ⟨45,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=449 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (449:ℕ)≠0),dite_eq_right none]
    rfl
  have at450 : packedPoint P rfl table 450=(P.nodeColumn .T ⟨46,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=450 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (450:ℕ)≠0),dite_eq_right none]
    rfl
  have at451 : packedPoint P rfl table 451=(P.nodeColumn .T ⟨47,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=451 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (451:ℕ)≠0),dite_eq_right none]
    rfl
  have at452 : packedPoint P rfl table 452=(P.nodeColumn .T ⟨48,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=452 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (452:ℕ)≠0),dite_eq_right none]
    rfl
  have at453 : packedPoint P rfl table 453=(P.nodeColumn .T ⟨49,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=453 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (453:ℕ)≠0),dite_eq_right none]
    rfl
  have at409 : packedPoint P rfl table 409=(P.nodeColumn .T ⟨5,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=409 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (409:ℕ)≠0),dite_eq_right none]
    rfl
  have at454 : packedPoint P rfl table 454=(P.nodeColumn .T ⟨50,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=454 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (454:ℕ)≠0),dite_eq_right none]
    rfl
  have at455 : packedPoint P rfl table 455=(P.nodeColumn .T ⟨51,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=455 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (455:ℕ)≠0),dite_eq_right none]
    rfl
  have at456 : packedPoint P rfl table 456=(P.nodeColumn .T ⟨52,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=456 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (456:ℕ)≠0),dite_eq_right none]
    rfl
  have at457 : packedPoint P rfl table 457=(P.nodeColumn .T ⟨53,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=457 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (457:ℕ)≠0),dite_eq_right none]
    rfl
  have at458 : packedPoint P rfl table 458=(P.nodeColumn .T ⟨54,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=458 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (458:ℕ)≠0),dite_eq_right none]
    rfl
  have at459 : packedPoint P rfl table 459=(P.nodeColumn .T ⟨55,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=459 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (459:ℕ)≠0),dite_eq_right none]
    rfl
  have at460 : packedPoint P rfl table 460=(P.nodeColumn .T ⟨56,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=460 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (460:ℕ)≠0),dite_eq_right none]
    rfl
  have at461 : packedPoint P rfl table 461=(P.nodeColumn .T ⟨57,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=461 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (461:ℕ)≠0),dite_eq_right none]
    rfl
  have at462 : packedPoint P rfl table 462=(P.nodeColumn .T ⟨58,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=462 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (462:ℕ)≠0),dite_eq_right none]
    rfl
  have at463 : packedPoint P rfl table 463=(P.nodeColumn .T ⟨59,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=463 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (463:ℕ)≠0),dite_eq_right none]
    rfl
  have at410 : packedPoint P rfl table 410=(P.nodeColumn .T ⟨6,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=410 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (410:ℕ)≠0),dite_eq_right none]
    rfl
  have at464 : packedPoint P rfl table 464=(P.nodeColumn .T ⟨60,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=464 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (464:ℕ)≠0),dite_eq_right none]
    rfl
  have at465 : packedPoint P rfl table 465=(P.nodeColumn .T ⟨61,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=465 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (465:ℕ)≠0),dite_eq_right none]
    rfl
  have at466 : packedPoint P rfl table 466=(P.nodeColumn .T ⟨62,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=466 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (466:ℕ)≠0),dite_eq_right none]
    rfl
  have at467 : packedPoint P rfl table 467=(P.nodeColumn .T ⟨63,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=467 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (467:ℕ)≠0),dite_eq_right none]
    rfl
  have at468 : packedPoint P rfl table 468=(P.nodeColumn .T ⟨64,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=468 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (468:ℕ)≠0),dite_eq_right none]
    rfl
  have at469 : packedPoint P rfl table 469=(P.nodeColumn .T ⟨65,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=469 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (469:ℕ)≠0),dite_eq_right none]
    rfl
  have at470 : packedPoint P rfl table 470=(P.nodeColumn .T ⟨66,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=470 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (470:ℕ)≠0),dite_eq_right none]
    rfl
  have at471 : packedPoint P rfl table 471=(P.nodeColumn .T ⟨67,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=471 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (471:ℕ)≠0),dite_eq_right none]
    rfl
  have at472 : packedPoint P rfl table 472=(P.nodeColumn .T ⟨68,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=472 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (472:ℕ)≠0),dite_eq_right none]
    rfl
  have at473 : packedPoint P rfl table 473=(P.nodeColumn .T ⟨69,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=473 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (473:ℕ)≠0),dite_eq_right none]
    rfl
  have at411 : packedPoint P rfl table 411=(P.nodeColumn .T ⟨7,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=411 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (411:ℕ)≠0),dite_eq_right none]
    rfl
  have at474 : packedPoint P rfl table 474=(P.nodeColumn .T ⟨70,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=474 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (474:ℕ)≠0),dite_eq_right none]
    rfl
  have at475 : packedPoint P rfl table 475=(P.nodeColumn .T ⟨71,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=475 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (475:ℕ)≠0),dite_eq_right none]
    rfl
  have at412 : packedPoint P rfl table 412=(P.nodeColumn .T ⟨8,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=412 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (412:ℕ)≠0),dite_eq_right none]
    rfl
  have at413 : packedPoint P rfl table 413=(P.nodeColumn .T ⟨9,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=413 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (413:ℕ)≠0),dite_eq_right none]
    rfl
  have at4 : packedPoint P rfl table 4=P.scalar 4 := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=4 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (4:ℕ)≠0),dite_eq_right none]
    rfl
  have at5 : packedPoint P rfl table 5=P.scalar 5 := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=5 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (5:ℕ)≠0),dite_eq_right none]
    rfl
  have at730 : packedPoint P rfl table 730=((P.originalBucket .largeOrder 2 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=730 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (730:ℕ)≠0),dite_eq_right none]
    rfl
  have at724 : packedPoint P rfl table 724=((P.originalBucket .highPole 2 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=724 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (724:ℕ)≠0),dite_eq_right none]
    rfl
  have at718 : packedPoint P rfl table 718=((P.originalBucket .remainder 2 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=718 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (718:ℕ)≠0),dite_eq_right none]
    rfl
  have at748 : packedPoint P rfl table 748=((P.originalBucket .largeOrder 2 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=748 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (748:ℕ)≠0),dite_eq_right none]
    rfl
  have at742 : packedPoint P rfl table 742=((P.originalBucket .highPole 2 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=742 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (742:ℕ)≠0),dite_eq_right none]
    rfl
  have at736 : packedPoint P rfl table 736=((P.originalBucket .remainder 2 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=736 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (736:ℕ)≠0),dite_eq_right none]
    rfl
  have at766 : packedPoint P rfl table 766=((P.originalBucket .largeOrder 2 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=766 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (766:ℕ)≠0),dite_eq_right none]
    rfl
  have at760 : packedPoint P rfl table 760=((P.originalBucket .highPole 2 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=760 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (760:ℕ)≠0),dite_eq_right none]
    rfl
  have at754 : packedPoint P rfl table 754=((P.originalBucket .remainder 2 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=754 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (754:ℕ)≠0),dite_eq_right none]
    rfl
  have at784 : packedPoint P rfl table 784=((P.originalBucket .largeOrder 2 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=784 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (784:ℕ)≠0),dite_eq_right none]
    rfl
  have at778 : packedPoint P rfl table 778=((P.originalBucket .highPole 2 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=778 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (778:ℕ)≠0),dite_eq_right none]
    rfl
  have at772 : packedPoint P rfl table 772=((P.originalBucket .remainder 2 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=772 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (772:ℕ)≠0),dite_eq_right none]
    rfl
  have at802 : packedPoint P rfl table 802=((P.originalBucket .largeOrder 2 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=802 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (802:ℕ)≠0),dite_eq_right none]
    rfl
  have at796 : packedPoint P rfl table 796=((P.originalBucket .highPole 2 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=796 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (796:ℕ)≠0),dite_eq_right none]
    rfl
  have at790 : packedPoint P rfl table 790=((P.originalBucket .remainder 2 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=790 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (790:ℕ)≠0),dite_eq_right none]
    rfl
  have at820 : packedPoint P rfl table 820=((P.originalBucket .largeOrder 2 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=820 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (820:ℕ)≠0),dite_eq_right none]
    rfl
  have at814 : packedPoint P rfl table 814=((P.originalBucket .highPole 2 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=814 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (814:ℕ)≠0),dite_eq_right none]
    rfl
  have at808 : packedPoint P rfl table 808=((P.originalBucket .remainder 2 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=808 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (808:ℕ)≠0),dite_eq_right none]
    rfl
  have at712 : packedPoint P rfl table 712=((P.originalBucket .largeOrder 2 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=712 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (712:ℕ)≠0),dite_eq_right none]
    rfl
  have at706 : packedPoint P rfl table 706=((P.originalBucket .highPole 2 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=706 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (706:ℕ)≠0),dite_eq_right none]
    rfl
  have at700 : packedPoint P rfl table 700=((P.originalBucket .remainder 2 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=700 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (700:ℕ)≠0),dite_eq_right none]
    rfl
  have at282 : packedPoint P rfl table 282=((P.originalBucket .largeOrder 0 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=282 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (282:ℕ)≠0),dite_eq_right none]
    rfl
  have at276 : packedPoint P rfl table 276=((P.originalBucket .highPole 0 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=276 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (276:ℕ)≠0),dite_eq_right none]
    rfl
  have at270 : packedPoint P rfl table 270=((P.originalBucket .remainder 0 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=270 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (270:ℕ)≠0),dite_eq_right none]
    rfl
  have at300 : packedPoint P rfl table 300=((P.originalBucket .largeOrder 0 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=300 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (300:ℕ)≠0),dite_eq_right none]
    rfl
  have at294 : packedPoint P rfl table 294=((P.originalBucket .highPole 0 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=294 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (294:ℕ)≠0),dite_eq_right none]
    rfl
  have at288 : packedPoint P rfl table 288=((P.originalBucket .remainder 0 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=288 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (288:ℕ)≠0),dite_eq_right none]
    rfl
  have at264 : packedPoint P rfl table 264=((P.originalBucket .largeOrder 0 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=264 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (264:ℕ)≠0),dite_eq_right none]
    rfl
  have at258 : packedPoint P rfl table 258=((P.originalBucket .highPole 0 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=258 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (258:ℕ)≠0),dite_eq_right none]
    rfl
  have at252 : packedPoint P rfl table 252=((P.originalBucket .remainder 0 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=252 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (252:ℕ)≠0),dite_eq_right none]
    rfl
  have at318 : packedPoint P rfl table 318=((P.originalBucket .largeOrder 0 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=318 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (318:ℕ)≠0),dite_eq_right none]
    rfl
  have at312 : packedPoint P rfl table 312=((P.originalBucket .highPole 0 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=312 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (312:ℕ)≠0),dite_eq_right none]
    rfl
  have at306 : packedPoint P rfl table 306=((P.originalBucket .remainder 0 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=306 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (306:ℕ)≠0),dite_eq_right none]
    rfl
  have at336 : packedPoint P rfl table 336=((P.originalBucket .largeOrder 0 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=336 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (336:ℕ)≠0),dite_eq_right none]
    rfl
  have at330 : packedPoint P rfl table 330=((P.originalBucket .highPole 0 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=330 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (330:ℕ)≠0),dite_eq_right none]
    rfl
  have at324 : packedPoint P rfl table 324=((P.originalBucket .remainder 0 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=324 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (324:ℕ)≠0),dite_eq_right none]
    rfl
  have at354 : packedPoint P rfl table 354=((P.originalBucket .largeOrder 0 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=354 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (354:ℕ)≠0),dite_eq_right none]
    rfl
  have at348 : packedPoint P rfl table 348=((P.originalBucket .highPole 0 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=348 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (348:ℕ)≠0),dite_eq_right none]
    rfl
  have at342 : packedPoint P rfl table 342=((P.originalBucket .remainder 0 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=342 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (342:ℕ)≠0),dite_eq_right none]
    rfl
  have at372 : packedPoint P rfl table 372=((P.originalBucket .largeOrder 0 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=372 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (372:ℕ)≠0),dite_eq_right none]
    rfl
  have at366 : packedPoint P rfl table 366=((P.originalBucket .highPole 0 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=366 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (366:ℕ)≠0),dite_eq_right none]
    rfl
  have at360 : packedPoint P rfl table 360=((P.originalBucket .remainder 0 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=360 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (360:ℕ)≠0),dite_eq_right none]
    rfl
  have at506 : packedPoint P rfl table 506=((P.originalBucket .largeOrder 1 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=506 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (506:ℕ)≠0),dite_eq_right none]
    rfl
  have at500 : packedPoint P rfl table 500=((P.originalBucket .highPole 1 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=500 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (500:ℕ)≠0),dite_eq_right none]
    rfl
  have at494 : packedPoint P rfl table 494=((P.originalBucket .remainder 1 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=494 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (494:ℕ)≠0),dite_eq_right none]
    rfl
  have at524 : packedPoint P rfl table 524=((P.originalBucket .largeOrder 1 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=524 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (524:ℕ)≠0),dite_eq_right none]
    rfl
  have at518 : packedPoint P rfl table 518=((P.originalBucket .highPole 1 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=518 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (518:ℕ)≠0),dite_eq_right none]
    rfl
  have at512 : packedPoint P rfl table 512=((P.originalBucket .remainder 1 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=512 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (512:ℕ)≠0),dite_eq_right none]
    rfl
  have at488 : packedPoint P rfl table 488=((P.originalBucket .largeOrder 1 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=488 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (488:ℕ)≠0),dite_eq_right none]
    rfl
  have at482 : packedPoint P rfl table 482=((P.originalBucket .highPole 1 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=482 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (482:ℕ)≠0),dite_eq_right none]
    rfl
  have at476 : packedPoint P rfl table 476=((P.originalBucket .remainder 1 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=476 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (476:ℕ)≠0),dite_eq_right none]
    rfl
  have at542 : packedPoint P rfl table 542=((P.originalBucket .largeOrder 1 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=542 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (542:ℕ)≠0),dite_eq_right none]
    rfl
  have at536 : packedPoint P rfl table 536=((P.originalBucket .highPole 1 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=536 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (536:ℕ)≠0),dite_eq_right none]
    rfl
  have at530 : packedPoint P rfl table 530=((P.originalBucket .remainder 1 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=530 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (530:ℕ)≠0),dite_eq_right none]
    rfl
  have at560 : packedPoint P rfl table 560=((P.originalBucket .largeOrder 1 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=560 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (560:ℕ)≠0),dite_eq_right none]
    rfl
  have at554 : packedPoint P rfl table 554=((P.originalBucket .highPole 1 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=554 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (554:ℕ)≠0),dite_eq_right none]
    rfl
  have at548 : packedPoint P rfl table 548=((P.originalBucket .remainder 1 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=548 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (548:ℕ)≠0),dite_eq_right none]
    rfl
  have at578 : packedPoint P rfl table 578=((P.originalBucket .largeOrder 1 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=578 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (578:ℕ)≠0),dite_eq_right none]
    rfl
  have at572 : packedPoint P rfl table 572=((P.originalBucket .highPole 1 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=572 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (572:ℕ)≠0),dite_eq_right none]
    rfl
  have at566 : packedPoint P rfl table 566=((P.originalBucket .remainder 1 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=566 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (566:ℕ)≠0),dite_eq_right none]
    rfl
  have at596 : packedPoint P rfl table 596=((P.originalBucket .largeOrder 1 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=596 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (596:ℕ)≠0),dite_eq_right none]
    rfl
  have at590 : packedPoint P rfl table 590=((P.originalBucket .highPole 1 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=590 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (590:ℕ)≠0),dite_eq_right none]
    rfl
  have at584 : packedPoint P rfl table 584=((P.originalBucket .remainder 1 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=584 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (584:ℕ)≠0),dite_eq_right none]
    rfl
  have at158 : packedPoint P rfl table 158=(P.extPole 10 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=158 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (158:ℕ)≠0),dite_eq_right none]
    rfl
  have at161 : packedPoint P rfl table 161=(P.extPole 13 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=161 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (161:ℕ)≠0),dite_eq_right none]
    rfl
  have at163 : packedPoint P rfl table 163=(P.extPole 15 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=163 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (163:ℕ)≠0),dite_eq_right none]
    rfl
  have at165 : packedPoint P rfl table 165=(P.extPole 17 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=165 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (165:ℕ)≠0),dite_eq_right none]
    rfl
  have at166 : packedPoint P rfl table 166=(P.extPole 18 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=166 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (166:ℕ)≠0),dite_eq_right none]
    rfl
  have at150 : packedPoint P rfl table 150=(P.extPole 2 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=150 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (150:ℕ)≠0),dite_eq_right none]
    rfl
  have at168 : packedPoint P rfl table 168=(P.extPole 20 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=168 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (168:ℕ)≠0),dite_eq_right none]
    rfl
  have at170 : packedPoint P rfl table 170=(P.extPole 22 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=170 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (170:ℕ)≠0),dite_eq_right none]
    rfl
  have at171 : packedPoint P rfl table 171=(P.extPole 23 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=171 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (171:ℕ)≠0),dite_eq_right none]
    rfl
  have at174 : packedPoint P rfl table 174=(P.extPole 26 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=174 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (174:ℕ)≠0),dite_eq_right none]
    rfl
  have at176 : packedPoint P rfl table 176=(P.extPole 28 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=176 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (176:ℕ)≠0),dite_eq_right none]
    rfl
  have at179 : packedPoint P rfl table 179=(P.extPole 31 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=179 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (179:ℕ)≠0),dite_eq_right none]
    rfl
  have at152 : packedPoint P rfl table 152=(P.extPole 4 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=152 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (152:ℕ)≠0),dite_eq_right none]
    rfl
  have at153 : packedPoint P rfl table 153=(P.extPole 5 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=153 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (153:ℕ)≠0),dite_eq_right none]
    rfl
  have at156 : packedPoint P rfl table 156=(P.extPole 8 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=156 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (156:ℕ)≠0),dite_eq_right none]
    rfl
  simp only [at630,at631,at640,at641,at642,at643,at644,at645,at646,at647,at648,at649,at632,at650,at651,at652,at653,at654,at655,at656,at657,at658,at659,at633,at660,at661,at662,at663,at664,at665,at666,at667,at668,at669,at634,at670,at671,at672,at673,at674,at675,at676,at677,at678,at679,at635,at680,at681,at682,at683,at684,at685,at686,at687,at688,at689,at636,at690,at691,at692,at693,at694,at695,at696,at697,at698,at699,at637,at638,at639,at184,at185,at194,at195,at196,at197,at198,at199,at200,at201,at202,at203,at186,at204,at205,at206,at207,at208,at209,at210,at211,at212,at213,at187,at214,at215,at216,at217,at218,at219,at220,at221,at222,at223,at188,at224,at225,at226,at227,at228,at229,at230,at231,at232,at233,at189,at234,at235,at236,at237,at238,at239,at240,at241,at242,at243,at190,at244,at245,at246,at247,at248,at249,at250,at251,at191,at192,at193,at404,at405,at414,at415,at416,at417,at418,at419,at420,at421,at422,at423,at406,at424,at425,at426,at427,at428,at429,at430,at431,at432,at433,at407,at434,at435,at436,at437,at438,at439,at440,at441,at442,at443,at408,at444,at445,at446,at447,at448,at449,at450,at451,at452,at453,at409,at454,at455,at456,at457,at458,at459,at460,at461,at462,at463,at410,at464,at465,at466,at467,at468,at469,at470,at471,at472,at473,at411,at474,at475,at412,at413,at4,at5,at730,at724,at718,at748,at742,at736,at766,at760,at754,at784,at778,at772,at802,at796,at790,at820,at814,at808,at712,at706,at700,at282,at276,at270,at300,at294,at288,at264,at258,at252,at318,at312,at306,at336,at330,at324,at354,at348,at342,at372,at366,at360,at506,at500,at494,at524,at518,at512,at488,at482,at476,at542,at536,at530,at560,at554,at548,at578,at572,at566,at596,at590,at584,at158,at161,at163,at165,at166,at150,at168,at170,at171,at174,at176,at179,at152,at153,at156]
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
  try simp only [sum_fin3,sum_fin7,sum_fin32,sum_fin66,finiteSum68,finiteSum70,finiteSum72,finiteSum81] at budget
  try simp only [knownExt0leading,knownExt0middle,knownExt0order,knownExt1leading,knownExt1middle,knownExt1order,knownExt2leading,knownExt2middle,knownExt2order,knownExt3leading,knownExt3middle,knownExt3order,knownExt4leading,knownExt4middle,knownExt4order,knownExt5leading,knownExt5middle,knownExt5order,knownExt6leading,knownExt6middle,knownExt6order,knownExt7leading,knownExt7middle,knownExt7order,knownExt8leading,knownExt8middle,knownExt8order,knownExt9leading,knownExt9middle,knownExt9order,knownExt10leading,knownExt10middle,knownExt10order,knownExt11leading,knownExt11middle,knownExt11order,knownExt12leading,knownExt12middle,knownExt12order,knownExt13leading,knownExt13middle,knownExt13order,knownExt14leading,knownExt14middle,knownExt14order,knownExt15leading,knownExt15middle,knownExt15order,knownExt16leading,knownExt16middle,knownExt16order,knownExt17leading,knownExt17middle,knownExt17order,knownExt18leading,knownExt18middle,knownExt18order,knownExt19leading,knownExt19middle,knownExt19order,knownExt20leading,knownExt20middle,knownExt20order,knownExt21leading,knownExt21middle,knownExt21order,knownExt22leading,knownExt22middle,knownExt22order,knownExt23leading,knownExt23middle,knownExt23order,knownExt24leading,knownExt24middle,knownExt24order,knownExt25leading,knownExt25middle,knownExt25order,knownExt26leading,knownExt26middle,knownExt26order,knownExt27leading,knownExt27middle,knownExt27order,knownExt28leading,knownExt28middle,knownExt28order,knownExt29leading,knownExt29middle,knownExt29order,knownExt30leading,knownExt30middle,knownExt30order,knownExt31leading,knownExt31middle,knownExt31order,knownExt32leading,knownExt32middle,knownExt32order,knownExt33leading,knownExt33middle,knownExt33order,knownExt34leading,knownExt34middle,knownExt34order,knownExt35leading,knownExt35middle,knownExt35order,knownExt36leading,knownExt36middle,knownExt36order,knownExt37leading,knownExt37middle,knownExt37order,knownExt38leading,knownExt38middle,knownExt38order,knownExt39leading,knownExt39middle,knownExt39order,knownExt40leading,knownExt40middle,knownExt40order,knownExt41leading,knownExt41middle,knownExt41order,knownExt42leading,knownExt42middle,knownExt42order,knownExt43leading,knownExt43middle,knownExt43order,knownExt44leading,knownExt44middle,knownExt44order,knownExt45leading,knownExt45middle,knownExt45order,knownExt46leading,knownExt46middle,knownExt46order,knownExt47leading,knownExt47middle,knownExt47order,knownExt48leading,knownExt48middle,knownExt48order,knownExt49leading,knownExt49middle,knownExt49order,knownExt50leading,knownExt50middle,knownExt50order,knownExt51leading,knownExt51middle,knownExt51order,knownExt52leading,knownExt52middle,knownExt52order,knownExt53leading,knownExt53middle,knownExt53order,knownExt54leading,knownExt54middle,knownExt54order,knownExt55leading,knownExt55middle,knownExt55order,knownExt56leading,knownExt56middle,knownExt56order,knownExt57leading,knownExt57middle,knownExt57order,knownExt58leading,knownExt58middle,knownExt58order,knownExt59leading,knownExt59middle,knownExt59order,knownExt60leading,knownExt60middle,knownExt60order,knownExt61leading,knownExt61middle,knownExt61order,knownExt62leading,knownExt62middle,knownExt62order,knownExt63leading,knownExt63middle,knownExt63order,knownExt64leading,knownExt64middle,knownExt64order,knownExt65leading,knownExt65middle,knownExt65order,knownExt66leading,knownExt66middle,knownExt66order,knownExt67leading,knownExt67middle,knownExt67order,knownExt68leading,knownExt68middle,knownExt68order,knownExt69leading,knownExt69middle,knownExt69order,knownExt70leading,knownExt70middle,knownExt70order,knownExt71leading,knownExt71middle,knownExt71order,knownExt72leading,knownExt72middle,knownExt72order,knownExt73leading,knownExt73middle,knownExt73order,knownExt74leading,knownExt74middle,knownExt74order,knownExt75leading,knownExt75middle,knownExt75order,knownExt76leading,knownExt76middle,knownExt76order,knownExt77leading,knownExt77middle,knownExt77order,knownExt78leading,knownExt78middle,knownExt78order,knownExt79leading,knownExt79middle,knownExt79order,knownExt80leading,knownExt80middle,knownExt80order,knownH0leading,knownH0middle,knownH0order,knownH1leading,knownH1middle,knownH1order,knownH2leading,knownH2middle,knownH2order,knownH3leading,knownH3middle,knownH3order,knownH4leading,knownH4middle,knownH4order,knownH5leading,knownH5middle,knownH5order,knownH6leading,knownH6middle,knownH6order,knownH7leading,knownH7middle,knownH7order,knownH8leading,knownH8middle,knownH8order,knownH9leading,knownH9middle,knownH9order,knownH10leading,knownH10middle,knownH10order,knownH11leading,knownH11middle,knownH11order,knownH12leading,knownH12middle,knownH12order,knownH13leading,knownH13middle,knownH13order,knownH14leading,knownH14middle,knownH14order,knownH15leading,knownH15middle,knownH15order,knownH16leading,knownH16middle,knownH16order,knownH17leading,knownH17middle,knownH17order,knownH18leading,knownH18middle,knownH18order,knownH19leading,knownH19middle,knownH19order,knownH20leading,knownH20middle,knownH20order,knownH21leading,knownH21middle,knownH21order,knownH22leading,knownH22middle,knownH22order,knownH23leading,knownH23middle,knownH23order,knownH24leading,knownH24middle,knownH24order,knownH25leading,knownH25middle,knownH25order,knownH26leading,knownH26middle,knownH26order,knownH27leading,knownH27middle,knownH27order,knownH28leading,knownH28middle,knownH28order,knownH29leading,knownH29middle,knownH29order,knownH30leading,knownH30middle,knownH30order,knownH31leading,knownH31middle,knownH31order,knownH32leading,knownH32middle,knownH32order,knownH33leading,knownH33middle,knownH33order,knownH34leading,knownH34middle,knownH34order,knownH35leading,knownH35middle,knownH35order,knownH36leading,knownH36middle,knownH36order,knownH37leading,knownH37middle,knownH37order,knownH38leading,knownH38middle,knownH38order,knownH39leading,knownH39middle,knownH39order,knownH40leading,knownH40middle,knownH40order,knownH41leading,knownH41middle,knownH41order,knownH42leading,knownH42middle,knownH42order,knownH43leading,knownH43middle,knownH43order,knownH44leading,knownH44middle,knownH44order,knownH45leading,knownH45middle,knownH45order,knownH46leading,knownH46middle,knownH46order,knownH47leading,knownH47middle,knownH47order,knownH48leading,knownH48middle,knownH48order,knownH49leading,knownH49middle,knownH49order,knownH50leading,knownH50middle,knownH50order,knownH51leading,knownH51middle,knownH51order,knownH52leading,knownH52middle,knownH52order,knownH53leading,knownH53middle,knownH53order,knownH54leading,knownH54middle,knownH54order,knownH55leading,knownH55middle,knownH55order,knownH56leading,knownH56middle,knownH56order,knownH57leading,knownH57middle,knownH57order,knownH58leading,knownH58middle,knownH58order,knownH59leading,knownH59middle,knownH59order,knownH60leading,knownH60middle,knownH60order,knownH61leading,knownH61middle,knownH61order,knownH62leading,knownH62middle,knownH62order,knownH63leading,knownH63middle,knownH63order,knownH64leading,knownH64middle,knownH64order,knownH65leading,knownH65middle,knownH65order,knownH66leading,knownH66middle,knownH66order,knownH67leading,knownH67middle,knownH67order,knownT0leading,knownT0middle,knownT0order,knownT1leading,knownT1middle,knownT1order,knownT2leading,knownT2middle,knownT2order,knownT3leading,knownT3middle,knownT3order,knownT4leading,knownT4middle,knownT4order,knownT5leading,knownT5middle,knownT5order,knownT6leading,knownT6middle,knownT6order,knownT7leading,knownT7middle,knownT7order,knownT8leading,knownT8middle,knownT8order,knownT9leading,knownT9middle,knownT9order,knownT10leading,knownT10middle,knownT10order,knownT11leading,knownT11middle,knownT11order,knownT12leading,knownT12middle,knownT12order,knownT13leading,knownT13middle,knownT13order,knownT14leading,knownT14middle,knownT14order,knownT15leading,knownT15middle,knownT15order,knownT16leading,knownT16middle,knownT16order,knownT17leading,knownT17middle,knownT17order,knownT18leading,knownT18middle,knownT18order,knownT19leading,knownT19middle,knownT19order,knownT20leading,knownT20middle,knownT20order,knownT21leading,knownT21middle,knownT21order,knownT22leading,knownT22middle,knownT22order,knownT23leading,knownT23middle,knownT23order,knownT24leading,knownT24middle,knownT24order,knownT25leading,knownT25middle,knownT25order,knownT26leading,knownT26middle,knownT26order,knownT27leading,knownT27middle,knownT27order,knownT28leading,knownT28middle,knownT28order,knownT29leading,knownT29middle,knownT29order,knownT30leading,knownT30middle,knownT30order,knownT31leading,knownT31middle,knownT31order,knownT32leading,knownT32middle,knownT32order,knownT33leading,knownT33middle,knownT33order,knownT34leading,knownT34middle,knownT34order,knownT35leading,knownT35middle,knownT35order,knownT36leading,knownT36middle,knownT36order,knownT37leading,knownT37middle,knownT37order,knownT38leading,knownT38middle,knownT38order,knownT39leading,knownT39middle,knownT39order,knownT40leading,knownT40middle,knownT40order,knownT41leading,knownT41middle,knownT41order,knownT42leading,knownT42middle,knownT42order,knownT43leading,knownT43middle,knownT43order,knownT44leading,knownT44middle,knownT44order,knownT45leading,knownT45middle,knownT45order,knownT46leading,knownT46middle,knownT46order,knownT47leading,knownT47middle,knownT47order,knownT48leading,knownT48middle,knownT48order,knownT49leading,knownT49middle,knownT49order,knownT50leading,knownT50middle,knownT50order,knownT51leading,knownT51middle,knownT51order,knownT52leading,knownT52middle,knownT52order,knownT53leading,knownT53middle,knownT53order,knownT54leading,knownT54middle,knownT54order,knownT55leading,knownT55middle,knownT55order,knownT56leading,knownT56middle,knownT56order,knownT57leading,knownT57middle,knownT57order,knownT58leading,knownT58middle,knownT58order,knownT59leading,knownT59middle,knownT59order,knownT60leading,knownT60middle,knownT60order,knownT61leading,knownT61middle,knownT61order,knownT62leading,knownT62middle,knownT62order,knownT63leading,knownT63middle,knownT63order,knownT64leading,knownT64middle,knownT64order,knownT65leading,knownT65middle,knownT65order,knownT66leading,knownT66middle,knownT66order,knownT67leading,knownT67middle,knownT67order,knownT68leading,knownT68middle,knownT68order,knownT69leading,knownT69middle,knownT69order,knownT70leading,knownT70middle,knownT70order,knownT71leading,knownT71middle,knownT71order,knownB0leading,knownB0middle,knownB0order,knownB1leading,knownB1middle,knownB1order,knownB2leading,knownB2middle,knownB2order,knownB3leading,knownB3middle,knownB3order,knownB4leading,knownB4middle,knownB4order,knownB5leading,knownB5middle,knownB5order,knownB6leading,knownB6middle,knownB6order,knownB7leading,knownB7middle,knownB7order,knownB8leading,knownB8middle,knownB8order,knownB9leading,knownB9middle,knownB9order,knownB10leading,knownB10middle,knownB10order,knownB11leading,knownB11middle,knownB11order,knownB12leading,knownB12middle,knownB12order,knownB13leading,knownB13middle,knownB13order,knownB14leading,knownB14middle,knownB14order,knownB15leading,knownB15middle,knownB15order,knownB16leading,knownB16middle,knownB16order,knownB17leading,knownB17middle,knownB17order,knownB18leading,knownB18middle,knownB18order,knownB19leading,knownB19middle,knownB19order,knownB20leading,knownB20middle,knownB20order,knownB21leading,knownB21middle,knownB21order,knownB22leading,knownB22middle,knownB22order,knownB23leading,knownB23middle,knownB23order,knownB24leading,knownB24middle,knownB24order,knownB25leading,knownB25middle,knownB25order,knownB26leading,knownB26middle,knownB26order,knownB27leading,knownB27middle,knownB27order,knownB28leading,knownB28middle,knownB28order,knownB29leading,knownB29middle,knownB29order,knownB30leading,knownB30middle,knownB30order,knownB31leading,knownB31middle,knownB31order,knownB32leading,knownB32middle,knownB32order,knownB33leading,knownB33middle,knownB33order,knownB34leading,knownB34middle,knownB34order,knownB35leading,knownB35middle,knownB35order,knownB36leading,knownB36middle,knownB36order,knownB37leading,knownB37middle,knownB37order,knownB38leading,knownB38middle,knownB38order,knownB39leading,knownB39middle,knownB39order,knownB40leading,knownB40middle,knownB40order,knownB41leading,knownB41middle,knownB41order,knownB42leading,knownB42middle,knownB42order,knownB43leading,knownB43middle,knownB43order,knownB44leading,knownB44middle,knownB44order,knownB45leading,knownB45middle,knownB45order,knownB46leading,knownB46middle,knownB46order,knownB47leading,knownB47middle,knownB47order,knownB48leading,knownB48middle,knownB48order,knownB49leading,knownB49middle,knownB49order,knownB50leading,knownB50middle,knownB50order,knownB51leading,knownB51middle,knownB51order,knownB52leading,knownB52middle,knownB52order,knownB53leading,knownB53middle,knownB53order,knownB54leading,knownB54middle,knownB54order,knownB55leading,knownB55middle,knownB55order,knownB56leading,knownB56middle,knownB56order,knownB57leading,knownB57middle,knownB57order,knownB58leading,knownB58middle,knownB58order,knownB59leading,knownB59middle,knownB59order,knownB60leading,knownB60middle,knownB60order,knownB61leading,knownB61middle,knownB61order,knownB62leading,knownB62middle,knownB62order,knownB63leading,knownB63middle,knownB63order,knownB64leading,knownB64middle,knownB64order,knownB65leading,knownB65middle,knownB65order,knownB66leading,knownB66middle,knownB66order,knownB67leading,knownB67middle,knownB67order,knownB68leading,knownB68middle,knownB68order,knownB69leading,knownB69middle,knownB69order,j0PaletteSourceorder0,j0PaletteSourceorder1,j0PaletteSourceorder2,j0PaletteSourceorder3,j0PaletteSourceorder4,j0PaletteSourceorder5,j0PaletteSourceorder6,j0PaletteSourceorder7,j0PaletteSourceorder8,j0PaletteSourceorder9,j0PaletteSourceorder10,j0PaletteSourceorder11,j0PaletteSourceorder12,j0PaletteSourceorder13,j0PaletteSourceorder14,j0PaletteSourceorder15,j0PaletteSourceorder16,j0PaletteSourceorder17,j0PaletteSourceorder18,j0PaletteSourceorder19,j0PaletteSourceorder20,j0PaletteSourceorder21,j0PaletteSourceorder22,j0PaletteSourceorder23,j0PaletteSourceorder24,j0PaletteSourceorder25,j0PaletteSourceorder26,j0PaletteSourceorder27,j0PaletteSourceorder28,j0PaletteSourceorder29,j0PaletteSourceorder30,j0PaletteSourceorder31] at budget
  try simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at budget
  try simp only [j0PaletteSourceorder0,j0PaletteSourceorder1,j0PaletteSourceorder2,j0PaletteSourceorder3,j0PaletteSourceorder4,j0PaletteSourceorder5,j0PaletteSourceorder6,j0PaletteSourceorder7,j0PaletteSourceorder8,j0PaletteSourceorder9,j0PaletteSourceorder10,j0PaletteSourceorder11,j0PaletteSourceorder12,j0PaletteSourceorder13,j0PaletteSourceorder14,j0PaletteSourceorder15,j0PaletteSourceorder16,j0PaletteSourceorder17,j0PaletteSourceorder18,j0PaletteSourceorder19,j0PaletteSourceorder20,j0PaletteSourceorder21,j0PaletteSourceorder22,j0PaletteSourceorder23,j0PaletteSourceorder24,j0PaletteSourceorder25,j0PaletteSourceorder26,j0PaletteSourceorder27,j0PaletteSourceorder28,j0PaletteSourceorder29,j0PaletteSourceorder30,j0PaletteSourceorder31] at budget
  try simp only [Fin.succ,Fin.val_zero,Nat.reduceAdd] at budget
  try simp only [knownExt0leading,knownExt0middle,knownExt0order,knownExt1leading,knownExt1middle,knownExt1order,knownExt2leading,knownExt2middle,knownExt2order,knownExt3leading,knownExt3middle,knownExt3order,knownExt4leading,knownExt4middle,knownExt4order,knownExt5leading,knownExt5middle,knownExt5order,knownExt6leading,knownExt6middle,knownExt6order,knownExt7leading,knownExt7middle,knownExt7order,knownExt8leading,knownExt8middle,knownExt8order,knownExt9leading,knownExt9middle,knownExt9order,knownExt10leading,knownExt10middle,knownExt10order,knownExt11leading,knownExt11middle,knownExt11order,knownExt12leading,knownExt12middle,knownExt12order,knownExt13leading,knownExt13middle,knownExt13order,knownExt14leading,knownExt14middle,knownExt14order,knownExt15leading,knownExt15middle,knownExt15order,knownExt16leading,knownExt16middle,knownExt16order,knownExt17leading,knownExt17middle,knownExt17order,knownExt18leading,knownExt18middle,knownExt18order,knownExt19leading,knownExt19middle,knownExt19order,knownExt20leading,knownExt20middle,knownExt20order,knownExt21leading,knownExt21middle,knownExt21order,knownExt22leading,knownExt22middle,knownExt22order,knownExt23leading,knownExt23middle,knownExt23order,knownExt24leading,knownExt24middle,knownExt24order,knownExt25leading,knownExt25middle,knownExt25order,knownExt26leading,knownExt26middle,knownExt26order,knownExt27leading,knownExt27middle,knownExt27order,knownExt28leading,knownExt28middle,knownExt28order,knownExt29leading,knownExt29middle,knownExt29order,knownExt30leading,knownExt30middle,knownExt30order,knownExt31leading,knownExt31middle,knownExt31order,knownExt32leading,knownExt32middle,knownExt32order,knownExt33leading,knownExt33middle,knownExt33order,knownExt34leading,knownExt34middle,knownExt34order,knownExt35leading,knownExt35middle,knownExt35order,knownExt36leading,knownExt36middle,knownExt36order,knownExt37leading,knownExt37middle,knownExt37order,knownExt38leading,knownExt38middle,knownExt38order,knownExt39leading,knownExt39middle,knownExt39order,knownExt40leading,knownExt40middle,knownExt40order,knownExt41leading,knownExt41middle,knownExt41order,knownExt42leading,knownExt42middle,knownExt42order,knownExt43leading,knownExt43middle,knownExt43order,knownExt44leading,knownExt44middle,knownExt44order,knownExt45leading,knownExt45middle,knownExt45order,knownExt46leading,knownExt46middle,knownExt46order,knownExt47leading,knownExt47middle,knownExt47order,knownExt48leading,knownExt48middle,knownExt48order,knownExt49leading,knownExt49middle,knownExt49order,knownExt50leading,knownExt50middle,knownExt50order,knownExt51leading,knownExt51middle,knownExt51order,knownExt52leading,knownExt52middle,knownExt52order,knownExt53leading,knownExt53middle,knownExt53order,knownExt54leading,knownExt54middle,knownExt54order,knownExt55leading,knownExt55middle,knownExt55order,knownExt56leading,knownExt56middle,knownExt56order,knownExt57leading,knownExt57middle,knownExt57order,knownExt58leading,knownExt58middle,knownExt58order,knownExt59leading,knownExt59middle,knownExt59order,knownExt60leading,knownExt60middle,knownExt60order,knownExt61leading,knownExt61middle,knownExt61order,knownExt62leading,knownExt62middle,knownExt62order,knownExt63leading,knownExt63middle,knownExt63order,knownExt64leading,knownExt64middle,knownExt64order,knownExt65leading,knownExt65middle,knownExt65order,knownExt66leading,knownExt66middle,knownExt66order,knownExt67leading,knownExt67middle,knownExt67order,knownExt68leading,knownExt68middle,knownExt68order,knownExt69leading,knownExt69middle,knownExt69order,knownExt70leading,knownExt70middle,knownExt70order,knownExt71leading,knownExt71middle,knownExt71order,knownExt72leading,knownExt72middle,knownExt72order,knownExt73leading,knownExt73middle,knownExt73order,knownExt74leading,knownExt74middle,knownExt74order,knownExt75leading,knownExt75middle,knownExt75order,knownExt76leading,knownExt76middle,knownExt76order,knownExt77leading,knownExt77middle,knownExt77order,knownExt78leading,knownExt78middle,knownExt78order,knownExt79leading,knownExt79middle,knownExt79order,knownExt80leading,knownExt80middle,knownExt80order,knownH0leading,knownH0middle,knownH0order,knownH1leading,knownH1middle,knownH1order,knownH2leading,knownH2middle,knownH2order,knownH3leading,knownH3middle,knownH3order,knownH4leading,knownH4middle,knownH4order,knownH5leading,knownH5middle,knownH5order,knownH6leading,knownH6middle,knownH6order,knownH7leading,knownH7middle,knownH7order,knownH8leading,knownH8middle,knownH8order,knownH9leading,knownH9middle,knownH9order,knownH10leading,knownH10middle,knownH10order,knownH11leading,knownH11middle,knownH11order,knownH12leading,knownH12middle,knownH12order,knownH13leading,knownH13middle,knownH13order,knownH14leading,knownH14middle,knownH14order,knownH15leading,knownH15middle,knownH15order,knownH16leading,knownH16middle,knownH16order,knownH17leading,knownH17middle,knownH17order,knownH18leading,knownH18middle,knownH18order,knownH19leading,knownH19middle,knownH19order,knownH20leading,knownH20middle,knownH20order,knownH21leading,knownH21middle,knownH21order,knownH22leading,knownH22middle,knownH22order,knownH23leading,knownH23middle,knownH23order,knownH24leading,knownH24middle,knownH24order,knownH25leading,knownH25middle,knownH25order,knownH26leading,knownH26middle,knownH26order,knownH27leading,knownH27middle,knownH27order,knownH28leading,knownH28middle,knownH28order,knownH29leading,knownH29middle,knownH29order,knownH30leading,knownH30middle,knownH30order,knownH31leading,knownH31middle,knownH31order,knownH32leading,knownH32middle,knownH32order,knownH33leading,knownH33middle,knownH33order,knownH34leading,knownH34middle,knownH34order,knownH35leading,knownH35middle,knownH35order,knownH36leading,knownH36middle,knownH36order,knownH37leading,knownH37middle,knownH37order,knownH38leading,knownH38middle,knownH38order,knownH39leading,knownH39middle,knownH39order,knownH40leading,knownH40middle,knownH40order,knownH41leading,knownH41middle,knownH41order,knownH42leading,knownH42middle,knownH42order,knownH43leading,knownH43middle,knownH43order,knownH44leading,knownH44middle,knownH44order,knownH45leading,knownH45middle,knownH45order,knownH46leading,knownH46middle,knownH46order,knownH47leading,knownH47middle,knownH47order,knownH48leading,knownH48middle,knownH48order,knownH49leading,knownH49middle,knownH49order,knownH50leading,knownH50middle,knownH50order,knownH51leading,knownH51middle,knownH51order,knownH52leading,knownH52middle,knownH52order,knownH53leading,knownH53middle,knownH53order,knownH54leading,knownH54middle,knownH54order,knownH55leading,knownH55middle,knownH55order,knownH56leading,knownH56middle,knownH56order,knownH57leading,knownH57middle,knownH57order,knownH58leading,knownH58middle,knownH58order,knownH59leading,knownH59middle,knownH59order,knownH60leading,knownH60middle,knownH60order,knownH61leading,knownH61middle,knownH61order,knownH62leading,knownH62middle,knownH62order,knownH63leading,knownH63middle,knownH63order,knownH64leading,knownH64middle,knownH64order,knownH65leading,knownH65middle,knownH65order,knownH66leading,knownH66middle,knownH66order,knownH67leading,knownH67middle,knownH67order,knownT0leading,knownT0middle,knownT0order,knownT1leading,knownT1middle,knownT1order,knownT2leading,knownT2middle,knownT2order,knownT3leading,knownT3middle,knownT3order,knownT4leading,knownT4middle,knownT4order,knownT5leading,knownT5middle,knownT5order,knownT6leading,knownT6middle,knownT6order,knownT7leading,knownT7middle,knownT7order,knownT8leading,knownT8middle,knownT8order,knownT9leading,knownT9middle,knownT9order,knownT10leading,knownT10middle,knownT10order,knownT11leading,knownT11middle,knownT11order,knownT12leading,knownT12middle,knownT12order,knownT13leading,knownT13middle,knownT13order,knownT14leading,knownT14middle,knownT14order,knownT15leading,knownT15middle,knownT15order,knownT16leading,knownT16middle,knownT16order,knownT17leading,knownT17middle,knownT17order,knownT18leading,knownT18middle,knownT18order,knownT19leading,knownT19middle,knownT19order,knownT20leading,knownT20middle,knownT20order,knownT21leading,knownT21middle,knownT21order,knownT22leading,knownT22middle,knownT22order,knownT23leading,knownT23middle,knownT23order,knownT24leading,knownT24middle,knownT24order,knownT25leading,knownT25middle,knownT25order,knownT26leading,knownT26middle,knownT26order,knownT27leading,knownT27middle,knownT27order,knownT28leading,knownT28middle,knownT28order,knownT29leading,knownT29middle,knownT29order,knownT30leading,knownT30middle,knownT30order,knownT31leading,knownT31middle,knownT31order,knownT32leading,knownT32middle,knownT32order,knownT33leading,knownT33middle,knownT33order,knownT34leading,knownT34middle,knownT34order,knownT35leading,knownT35middle,knownT35order,knownT36leading,knownT36middle,knownT36order,knownT37leading,knownT37middle,knownT37order,knownT38leading,knownT38middle,knownT38order,knownT39leading,knownT39middle,knownT39order,knownT40leading,knownT40middle,knownT40order,knownT41leading,knownT41middle,knownT41order,knownT42leading,knownT42middle,knownT42order,knownT43leading,knownT43middle,knownT43order,knownT44leading,knownT44middle,knownT44order,knownT45leading,knownT45middle,knownT45order,knownT46leading,knownT46middle,knownT46order,knownT47leading,knownT47middle,knownT47order,knownT48leading,knownT48middle,knownT48order,knownT49leading,knownT49middle,knownT49order,knownT50leading,knownT50middle,knownT50order,knownT51leading,knownT51middle,knownT51order,knownT52leading,knownT52middle,knownT52order,knownT53leading,knownT53middle,knownT53order,knownT54leading,knownT54middle,knownT54order,knownT55leading,knownT55middle,knownT55order,knownT56leading,knownT56middle,knownT56order,knownT57leading,knownT57middle,knownT57order,knownT58leading,knownT58middle,knownT58order,knownT59leading,knownT59middle,knownT59order,knownT60leading,knownT60middle,knownT60order,knownT61leading,knownT61middle,knownT61order,knownT62leading,knownT62middle,knownT62order,knownT63leading,knownT63middle,knownT63order,knownT64leading,knownT64middle,knownT64order,knownT65leading,knownT65middle,knownT65order,knownT66leading,knownT66middle,knownT66order,knownT67leading,knownT67middle,knownT67order,knownT68leading,knownT68middle,knownT68order,knownT69leading,knownT69middle,knownT69order,knownT70leading,knownT70middle,knownT70order,knownT71leading,knownT71middle,knownT71order,knownB0leading,knownB0middle,knownB0order,knownB1leading,knownB1middle,knownB1order,knownB2leading,knownB2middle,knownB2order,knownB3leading,knownB3middle,knownB3order,knownB4leading,knownB4middle,knownB4order,knownB5leading,knownB5middle,knownB5order,knownB6leading,knownB6middle,knownB6order,knownB7leading,knownB7middle,knownB7order,knownB8leading,knownB8middle,knownB8order,knownB9leading,knownB9middle,knownB9order,knownB10leading,knownB10middle,knownB10order,knownB11leading,knownB11middle,knownB11order,knownB12leading,knownB12middle,knownB12order,knownB13leading,knownB13middle,knownB13order,knownB14leading,knownB14middle,knownB14order,knownB15leading,knownB15middle,knownB15order,knownB16leading,knownB16middle,knownB16order,knownB17leading,knownB17middle,knownB17order,knownB18leading,knownB18middle,knownB18order,knownB19leading,knownB19middle,knownB19order,knownB20leading,knownB20middle,knownB20order,knownB21leading,knownB21middle,knownB21order,knownB22leading,knownB22middle,knownB22order,knownB23leading,knownB23middle,knownB23order,knownB24leading,knownB24middle,knownB24order,knownB25leading,knownB25middle,knownB25order,knownB26leading,knownB26middle,knownB26order,knownB27leading,knownB27middle,knownB27order,knownB28leading,knownB28middle,knownB28order,knownB29leading,knownB29middle,knownB29order,knownB30leading,knownB30middle,knownB30order,knownB31leading,knownB31middle,knownB31order,knownB32leading,knownB32middle,knownB32order,knownB33leading,knownB33middle,knownB33order,knownB34leading,knownB34middle,knownB34order,knownB35leading,knownB35middle,knownB35order,knownB36leading,knownB36middle,knownB36order,knownB37leading,knownB37middle,knownB37order,knownB38leading,knownB38middle,knownB38order,knownB39leading,knownB39middle,knownB39order,knownB40leading,knownB40middle,knownB40order,knownB41leading,knownB41middle,knownB41order,knownB42leading,knownB42middle,knownB42order,knownB43leading,knownB43middle,knownB43order,knownB44leading,knownB44middle,knownB44order,knownB45leading,knownB45middle,knownB45order,knownB46leading,knownB46middle,knownB46order,knownB47leading,knownB47middle,knownB47order,knownB48leading,knownB48middle,knownB48order,knownB49leading,knownB49middle,knownB49order,knownB50leading,knownB50middle,knownB50order,knownB51leading,knownB51middle,knownB51order,knownB52leading,knownB52middle,knownB52order,knownB53leading,knownB53middle,knownB53order,knownB54leading,knownB54middle,knownB54order,knownB55leading,knownB55middle,knownB55order,knownB56leading,knownB56middle,knownB56order,knownB57leading,knownB57middle,knownB57order,knownB58leading,knownB58middle,knownB58order,knownB59leading,knownB59middle,knownB59order,knownB60leading,knownB60middle,knownB60order,knownB61leading,knownB61middle,knownB61order,knownB62leading,knownB62middle,knownB62order,knownB63leading,knownB63middle,knownB63order,knownB64leading,knownB64middle,knownB64order,knownB65leading,knownB65middle,knownB65order,knownB66leading,knownB66middle,knownB66order,knownB67leading,knownB67middle,knownB67order,knownB68leading,knownB68middle,knownB68order,knownB69leading,knownB69middle,knownB69order,j0PaletteSourceorder0,j0PaletteSourceorder1,j0PaletteSourceorder2,j0PaletteSourceorder3,j0PaletteSourceorder4,j0PaletteSourceorder5,j0PaletteSourceorder6,j0PaletteSourceorder7,j0PaletteSourceorder8,j0PaletteSourceorder9,j0PaletteSourceorder10,j0PaletteSourceorder11,j0PaletteSourceorder12,j0PaletteSourceorder13,j0PaletteSourceorder14,j0PaletteSourceorder15,j0PaletteSourceorder16,j0PaletteSourceorder17,j0PaletteSourceorder18,j0PaletteSourceorder19,j0PaletteSourceorder20,j0PaletteSourceorder21,j0PaletteSourceorder22,j0PaletteSourceorder23,j0PaletteSourceorder24,j0PaletteSourceorder25,j0PaletteSourceorder26,j0PaletteSourceorder27,j0PaletteSourceorder28,j0PaletteSourceorder29,j0PaletteSourceorder30,j0PaletteSourceorder31] at budget
  try simp only [ordinalExt,ordinalH,ordinalT,ordinalB] at budget
  norm_num [AggregateWeights.measure,nodeShift,PositiveLedger.evenOrder,positiveRootBucketAt] at budget
  push_cast at budget
  linarith only [budget]
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint3

end Merged_BetaKernelPositiveModel3Wide123

-- merged module BetaKernelPositiveModel3Wide223
section Merged_BetaKernelPositiveModel3Wide223
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint3
open BetaKernelPositiveModel3Rows
open scoped Classical BigOperators
set_option maxHeartbeats 8500000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

private theorem semanticWide223 (x : ℕ→ℚ) (one : x 0=1) (h : ((((16 : ℚ) * (x 13)) + ((16 : ℚ) * (x 14)) + ((16 : ℚ) * (x 15)) + ((16 : ℚ) * (x 16)) + ((16 : ℚ) * (x 17)) + ((16 : ℚ) * (x 18)) + ((16 : ℚ) * (x 19)) + ((16 : ℚ) * (x 20)) + ((16 : ℚ) * (x 21)) + ((16 : ℚ) * (x 22)) + ((16 : ℚ) * (x 23)) + ((16 : ℚ) * (x 24)) + ((16 : ℚ) * (x 25)) + ((16 : ℚ) * (x 26)) + ((16 : ℚ) * (x 27)) + ((16 : ℚ) * (x 28)) + ((16 : ℚ) * (x 29)) + ((16 : ℚ) * (x 30)) + ((16 : ℚ) * (x 31)) + ((16 : ℚ) * (x 32)) + ((16 : ℚ) * (x 33)) + ((16 : ℚ) * (x 34)) + ((16 : ℚ) * (x 35)) + ((16 : ℚ) * (x 36)) + ((16 : ℚ) * (x 37)) + ((16 : ℚ) * (x 38)) + ((16 : ℚ) * (x 39)) + ((16 : ℚ) * (x 40)) + ((16 : ℚ) * (x 41)) + ((16 : ℚ) * (x 42)) + ((16 : ℚ) * (x 43)) + ((16 : ℚ) * (x 44)) + ((16 : ℚ) * (x 45)) + ((16 : ℚ) * (x 46)) + ((16 : ℚ) * (x 47)) + ((16 : ℚ) * (x 48)) + ((16 : ℚ) * (x 49)) + ((16 : ℚ) * (x 50)) + ((16 : ℚ) * (x 51)) + ((16 : ℚ) * (x 52)) + ((16 : ℚ) * (x 53)) + ((16 : ℚ) * (x 54)) + ((16 : ℚ) * (x 55)) + ((16 : ℚ) * (x 56)) + ((16 : ℚ) * (x 57)) + ((16 : ℚ) * (x 58)) + ((16 : ℚ) * (x 59)) + ((16 : ℚ) * (x 60)) + ((16 : ℚ) * (x 61)) + ((16 : ℚ) * (x 62)) + ((16 : ℚ) * (x 63)) + ((16 : ℚ) * (x 64)) + ((16 : ℚ) * (x 65)) + ((16 : ℚ) * (x 66)) + ((16 : ℚ) * (x 67)) + ((16 : ℚ) * (x 68)) + ((16 : ℚ) * (x 69)) + ((16 : ℚ) * (x 70)) + ((16 : ℚ) * (x 71)) + ((16 : ℚ) * (x 72)) + ((16 : ℚ) * (x 73)) + ((16 : ℚ) * (x 74)) + ((16 : ℚ) * (x 75)) + ((16 : ℚ) * (x 76)) + ((16 : ℚ) * (x 77)) + ((16 : ℚ) * (x 78)) + ((16 : ℚ) * (x 79)) + ((16 : ℚ) * (x 80)) + ((16 : ℚ) * (x 81)) + ((16 : ℚ) * (x 82)) + ((16 : ℚ) * (x 83)) + ((16 : ℚ) * (x 84)) + ((16 : ℚ) * (x 85)) + ((16 : ℚ) * (x 86)) + ((16 : ℚ) * (x 87)) + ((16 : ℚ) * (x 88)) + ((16 : ℚ) * (x 89)) + ((16 : ℚ) * (x 90)) + ((16 : ℚ) * (x 91)) + ((16 : ℚ) * (x 92)) + ((16 : ℚ) * (x 93)) + (x 94) + (x 100) + (x 106) + (x 112) + (x 118) + (x 124) + (x 130) + (x 136) + (x 142) + ((16 : ℚ) * (x 184)) + ((16 : ℚ) * (x 185)) + ((16 : ℚ) * (x 186)) + ((16 : ℚ) * (x 187)) + ((16 : ℚ) * (x 188)) + ((16 : ℚ) * (x 189)) + ((16 : ℚ) * (x 190)) + ((16 : ℚ) * (x 191)) + ((16 : ℚ) * (x 192)) + ((16 : ℚ) * (x 193)) + ((16 : ℚ) * (x 194)) + ((16 : ℚ) * (x 195)) + ((16 : ℚ) * (x 196)) + ((16 : ℚ) * (x 197)) + ((16 : ℚ) * (x 198)) + ((16 : ℚ) * (x 199)) + ((16 : ℚ) * (x 200)) + ((16 : ℚ) * (x 201)) + ((16 : ℚ) * (x 202)) + ((16 : ℚ) * (x 203)) + ((16 : ℚ) * (x 204)) + ((16 : ℚ) * (x 205)) + ((16 : ℚ) * (x 206)) + ((16 : ℚ) * (x 207)) + ((16 : ℚ) * (x 208)) + ((16 : ℚ) * (x 209)) + ((16 : ℚ) * (x 210)) + ((16 : ℚ) * (x 211)) + ((16 : ℚ) * (x 212)) + ((16 : ℚ) * (x 213)) + ((16 : ℚ) * (x 214)) + ((16 : ℚ) * (x 215)) + ((16 : ℚ) * (x 216)) + ((16 : ℚ) * (x 217)) + ((16 : ℚ) * (x 218)) + ((16 : ℚ) * (x 219)) + ((16 : ℚ) * (x 220)) + ((16 : ℚ) * (x 221)) + ((16 : ℚ) * (x 222)) + ((16 : ℚ) * (x 223)) + ((16 : ℚ) * (x 224)) + ((16 : ℚ) * (x 225)) + ((16 : ℚ) * (x 226)) + ((16 : ℚ) * (x 227)) + ((16 : ℚ) * (x 228)) + ((16 : ℚ) * (x 229)) + ((16 : ℚ) * (x 230)) + ((16 : ℚ) * (x 231)) + ((16 : ℚ) * (x 232)) + ((16 : ℚ) * (x 233)) + ((16 : ℚ) * (x 234)) + ((16 : ℚ) * (x 235)) + ((16 : ℚ) * (x 236)) + ((16 : ℚ) * (x 237)) + ((16 : ℚ) * (x 238)) + ((16 : ℚ) * (x 239)) + ((16 : ℚ) * (x 240)) + ((16 : ℚ) * (x 241)) + ((16 : ℚ) * (x 242)) + ((16 : ℚ) * (x 243)) + ((16 : ℚ) * (x 244)) + ((16 : ℚ) * (x 245)) + ((16 : ℚ) * (x 246)) + ((16 : ℚ) * (x 247)) + ((16 : ℚ) * (x 248)) + ((16 : ℚ) * (x 249)) + ((16 : ℚ) * (x 250)) + ((16 : ℚ) * (x 251)) + (x 253) + (x 259) + (x 265) + (x 271) + (x 277) + (x 283) + (x 289) + (x 295) + (x 301) + (x 307) + (x 313) + (x 319) + (x 325) + (x 331) + (x 337) + (x 343) + (x 349) + (x 355) + (x 361) + (x 367) + (x 373) + ((16 : ℚ) * (x 404)) + ((16 : ℚ) * (x 405)) + ((16 : ℚ) * (x 406)) + ((16 : ℚ) * (x 407)) + ((16 : ℚ) * (x 408)) + ((16 : ℚ) * (x 409)) + ((16 : ℚ) * (x 410)) + ((16 : ℚ) * (x 411)) + ((16 : ℚ) * (x 412)) + ((16 : ℚ) * (x 413)) + ((16 : ℚ) * (x 414)) + ((16 : ℚ) * (x 415)) + ((16 : ℚ) * (x 416)) + ((16 : ℚ) * (x 417)) + ((16 : ℚ) * (x 418)) + ((16 : ℚ) * (x 419)) + ((16 : ℚ) * (x 420)) + ((16 : ℚ) * (x 421)) + ((16 : ℚ) * (x 422)) + ((16 : ℚ) * (x 423)) + ((16 : ℚ) * (x 424)) + ((16 : ℚ) * (x 425)) + ((16 : ℚ) * (x 426)) + ((16 : ℚ) * (x 427)) + ((16 : ℚ) * (x 428)) + ((16 : ℚ) * (x 429)) + ((16 : ℚ) * (x 430)) + ((16 : ℚ) * (x 431)) + ((16 : ℚ) * (x 432)) + ((16 : ℚ) * (x 433)) + ((16 : ℚ) * (x 434)) + ((16 : ℚ) * (x 435)) + ((16 : ℚ) * (x 436)) + ((16 : ℚ) * (x 437)) + ((16 : ℚ) * (x 438)) + ((16 : ℚ) * (x 439)) + ((16 : ℚ) * (x 440)) + ((16 : ℚ) * (x 441)) + ((16 : ℚ) * (x 442)) + ((16 : ℚ) * (x 443)) + ((16 : ℚ) * (x 444)) + ((16 : ℚ) * (x 445)) + ((16 : ℚ) * (x 446)) + ((16 : ℚ) * (x 447)) + ((16 : ℚ) * (x 448)) + ((16 : ℚ) * (x 449)) + ((16 : ℚ) * (x 450)) + ((16 : ℚ) * (x 451)) + ((16 : ℚ) * (x 452)) + ((16 : ℚ) * (x 453)) + ((16 : ℚ) * (x 454)) + ((16 : ℚ) * (x 455)) + ((16 : ℚ) * (x 456)) + ((16 : ℚ) * (x 457)) + ((16 : ℚ) * (x 458)) + ((16 : ℚ) * (x 459)) + ((16 : ℚ) * (x 460)) + ((16 : ℚ) * (x 461)) + ((16 : ℚ) * (x 462)) + ((16 : ℚ) * (x 463)) + ((16 : ℚ) * (x 464)) + ((16 : ℚ) * (x 465)) + ((16 : ℚ) * (x 466)) + ((16 : ℚ) * (x 467)) + ((16 : ℚ) * (x 468)) + ((16 : ℚ) * (x 469)) + ((16 : ℚ) * (x 470)) + ((16 : ℚ) * (x 471)) + ((16 : ℚ) * (x 472)) + ((16 : ℚ) * (x 473)) + ((16 : ℚ) * (x 474)) + ((16 : ℚ) * (x 475)) + (x 477) + (x 483) + (x 489) + (x 495) + (x 501) + (x 507) + (x 513) + (x 519) + (x 525) + (x 531) + (x 537) + (x 543) + (x 549) + (x 555) + (x 561) + (x 567) + (x 573) + (x 579) + (x 585) + (x 591) + (x 597) + ((16 : ℚ) * (x 630)) + ((16 : ℚ) * (x 631)) + ((16 : ℚ) * (x 632)) + ((16 : ℚ) * (x 633)) + ((16 : ℚ) * (x 634)) + ((16 : ℚ) * (x 635)) + ((16 : ℚ) * (x 636)) + ((16 : ℚ) * (x 637)) + ((16 : ℚ) * (x 638)) + ((16 : ℚ) * (x 639)) + ((16 : ℚ) * (x 640)) + ((16 : ℚ) * (x 641)) + ((16 : ℚ) * (x 642)) + ((16 : ℚ) * (x 643)) + ((16 : ℚ) * (x 644)) + ((16 : ℚ) * (x 645)) + ((16 : ℚ) * (x 646)) + ((16 : ℚ) * (x 647)) + ((16 : ℚ) * (x 648)) + ((16 : ℚ) * (x 649)) + ((16 : ℚ) * (x 650)) + ((16 : ℚ) * (x 651)) + ((16 : ℚ) * (x 652)) + ((16 : ℚ) * (x 653)) + ((16 : ℚ) * (x 654)) + ((16 : ℚ) * (x 655)) + ((16 : ℚ) * (x 656)) + ((16 : ℚ) * (x 657)) + ((16 : ℚ) * (x 658)) + ((16 : ℚ) * (x 659)) + ((16 : ℚ) * (x 660)) + ((16 : ℚ) * (x 661)) + ((16 : ℚ) * (x 662)) + ((16 : ℚ) * (x 663)) + ((16 : ℚ) * (x 664)) + ((16 : ℚ) * (x 665)) + ((16 : ℚ) * (x 666)) + ((16 : ℚ) * (x 667)) + ((16 : ℚ) * (x 668)) + ((16 : ℚ) * (x 669)) + ((16 : ℚ) * (x 670)) + ((16 : ℚ) * (x 671)) + ((16 : ℚ) * (x 672)) + ((16 : ℚ) * (x 673)) + ((16 : ℚ) * (x 674)) + ((16 : ℚ) * (x 675)) + ((16 : ℚ) * (x 676)) + ((16 : ℚ) * (x 677)) + ((16 : ℚ) * (x 678)) + ((16 : ℚ) * (x 679)) + ((16 : ℚ) * (x 680)) + ((16 : ℚ) * (x 681)) + ((16 : ℚ) * (x 682)) + ((16 : ℚ) * (x 683)) + ((16 : ℚ) * (x 684)) + ((16 : ℚ) * (x 685)) + ((16 : ℚ) * (x 686)) + ((16 : ℚ) * (x 687)) + ((16 : ℚ) * (x 688)) + ((16 : ℚ) * (x 689)) + ((16 : ℚ) * (x 690)) + ((16 : ℚ) * (x 691)) + ((16 : ℚ) * (x 692)) + ((16 : ℚ) * (x 693)) + ((16 : ℚ) * (x 694)) + ((16 : ℚ) * (x 695)) + ((16 : ℚ) * (x 696)) + ((16 : ℚ) * (x 697)) + ((16 : ℚ) * (x 698)) + ((16 : ℚ) * (x 699)) + (x 701) + (x 707) + (x 713) + (x 719) + (x 725) + (x 731) + (x 737) + (x 743) + (x 749) + (x 755) + (x 761) + (x 767) + (x 773) + (x 779) + (x 785) + (x 791) + (x 797) + (x 803) + (x 809) + (x 815) + (x 821)) = ((262144 : ℚ) + (x 4)))) :
    positiveBeta3.Holds x 223 := by
  change r223.Holds x
  norm_num [r223,Row.Holds,Form.eval,one]
  linarith only [h]

theorem packedWide223 {v : Fin 4} (P : PackedInput v) (hm : v=3) (table : Fin 49→ℚ)
    (budget : ((packedExteriorFold P (fun _ => 16) ⟨0,1,0,0,0⟩+packedOriginalFold P (fun _ => 16) ⟨0,1,0,0,0⟩ : ℤ):ℚ)=262144+P.scalar 4) : positiveBeta3.Holds (packedPoint P hm table) 223 := by
  subst v
  apply semanticWide223 (packedPoint P rfl table) (Table.overlay_zero Table.positiveBeta3.tableSlot table (packedBase P rfl))
  change ((((16 : ℚ) * (packedPoint P rfl table 13)) + ((16 : ℚ) * (packedPoint P rfl table 14)) + ((16 : ℚ) * (packedPoint P rfl table 15)) + ((16 : ℚ) * (packedPoint P rfl table 16)) + ((16 : ℚ) * (packedPoint P rfl table 17)) + ((16 : ℚ) * (packedPoint P rfl table 18)) + ((16 : ℚ) * (packedPoint P rfl table 19)) + ((16 : ℚ) * (packedPoint P rfl table 20)) + ((16 : ℚ) * (packedPoint P rfl table 21)) + ((16 : ℚ) * (packedPoint P rfl table 22)) + ((16 : ℚ) * (packedPoint P rfl table 23)) + ((16 : ℚ) * (packedPoint P rfl table 24)) + ((16 : ℚ) * (packedPoint P rfl table 25)) + ((16 : ℚ) * (packedPoint P rfl table 26)) + ((16 : ℚ) * (packedPoint P rfl table 27)) + ((16 : ℚ) * (packedPoint P rfl table 28)) + ((16 : ℚ) * (packedPoint P rfl table 29)) + ((16 : ℚ) * (packedPoint P rfl table 30)) + ((16 : ℚ) * (packedPoint P rfl table 31)) + ((16 : ℚ) * (packedPoint P rfl table 32)) + ((16 : ℚ) * (packedPoint P rfl table 33)) + ((16 : ℚ) * (packedPoint P rfl table 34)) + ((16 : ℚ) * (packedPoint P rfl table 35)) + ((16 : ℚ) * (packedPoint P rfl table 36)) + ((16 : ℚ) * (packedPoint P rfl table 37)) + ((16 : ℚ) * (packedPoint P rfl table 38)) + ((16 : ℚ) * (packedPoint P rfl table 39)) + ((16 : ℚ) * (packedPoint P rfl table 40)) + ((16 : ℚ) * (packedPoint P rfl table 41)) + ((16 : ℚ) * (packedPoint P rfl table 42)) + ((16 : ℚ) * (packedPoint P rfl table 43)) + ((16 : ℚ) * (packedPoint P rfl table 44)) + ((16 : ℚ) * (packedPoint P rfl table 45)) + ((16 : ℚ) * (packedPoint P rfl table 46)) + ((16 : ℚ) * (packedPoint P rfl table 47)) + ((16 : ℚ) * (packedPoint P rfl table 48)) + ((16 : ℚ) * (packedPoint P rfl table 49)) + ((16 : ℚ) * (packedPoint P rfl table 50)) + ((16 : ℚ) * (packedPoint P rfl table 51)) + ((16 : ℚ) * (packedPoint P rfl table 52)) + ((16 : ℚ) * (packedPoint P rfl table 53)) + ((16 : ℚ) * (packedPoint P rfl table 54)) + ((16 : ℚ) * (packedPoint P rfl table 55)) + ((16 : ℚ) * (packedPoint P rfl table 56)) + ((16 : ℚ) * (packedPoint P rfl table 57)) + ((16 : ℚ) * (packedPoint P rfl table 58)) + ((16 : ℚ) * (packedPoint P rfl table 59)) + ((16 : ℚ) * (packedPoint P rfl table 60)) + ((16 : ℚ) * (packedPoint P rfl table 61)) + ((16 : ℚ) * (packedPoint P rfl table 62)) + ((16 : ℚ) * (packedPoint P rfl table 63)) + ((16 : ℚ) * (packedPoint P rfl table 64)) + ((16 : ℚ) * (packedPoint P rfl table 65)) + ((16 : ℚ) * (packedPoint P rfl table 66)) + ((16 : ℚ) * (packedPoint P rfl table 67)) + ((16 : ℚ) * (packedPoint P rfl table 68)) + ((16 : ℚ) * (packedPoint P rfl table 69)) + ((16 : ℚ) * (packedPoint P rfl table 70)) + ((16 : ℚ) * (packedPoint P rfl table 71)) + ((16 : ℚ) * (packedPoint P rfl table 72)) + ((16 : ℚ) * (packedPoint P rfl table 73)) + ((16 : ℚ) * (packedPoint P rfl table 74)) + ((16 : ℚ) * (packedPoint P rfl table 75)) + ((16 : ℚ) * (packedPoint P rfl table 76)) + ((16 : ℚ) * (packedPoint P rfl table 77)) + ((16 : ℚ) * (packedPoint P rfl table 78)) + ((16 : ℚ) * (packedPoint P rfl table 79)) + ((16 : ℚ) * (packedPoint P rfl table 80)) + ((16 : ℚ) * (packedPoint P rfl table 81)) + ((16 : ℚ) * (packedPoint P rfl table 82)) + ((16 : ℚ) * (packedPoint P rfl table 83)) + ((16 : ℚ) * (packedPoint P rfl table 84)) + ((16 : ℚ) * (packedPoint P rfl table 85)) + ((16 : ℚ) * (packedPoint P rfl table 86)) + ((16 : ℚ) * (packedPoint P rfl table 87)) + ((16 : ℚ) * (packedPoint P rfl table 88)) + ((16 : ℚ) * (packedPoint P rfl table 89)) + ((16 : ℚ) * (packedPoint P rfl table 90)) + ((16 : ℚ) * (packedPoint P rfl table 91)) + ((16 : ℚ) * (packedPoint P rfl table 92)) + ((16 : ℚ) * (packedPoint P rfl table 93)) + (packedPoint P rfl table 94) + (packedPoint P rfl table 100) + (packedPoint P rfl table 106) + (packedPoint P rfl table 112) + (packedPoint P rfl table 118) + (packedPoint P rfl table 124) + (packedPoint P rfl table 130) + (packedPoint P rfl table 136) + (packedPoint P rfl table 142) + ((16 : ℚ) * (packedPoint P rfl table 184)) + ((16 : ℚ) * (packedPoint P rfl table 185)) + ((16 : ℚ) * (packedPoint P rfl table 186)) + ((16 : ℚ) * (packedPoint P rfl table 187)) + ((16 : ℚ) * (packedPoint P rfl table 188)) + ((16 : ℚ) * (packedPoint P rfl table 189)) + ((16 : ℚ) * (packedPoint P rfl table 190)) + ((16 : ℚ) * (packedPoint P rfl table 191)) + ((16 : ℚ) * (packedPoint P rfl table 192)) + ((16 : ℚ) * (packedPoint P rfl table 193)) + ((16 : ℚ) * (packedPoint P rfl table 194)) + ((16 : ℚ) * (packedPoint P rfl table 195)) + ((16 : ℚ) * (packedPoint P rfl table 196)) + ((16 : ℚ) * (packedPoint P rfl table 197)) + ((16 : ℚ) * (packedPoint P rfl table 198)) + ((16 : ℚ) * (packedPoint P rfl table 199)) + ((16 : ℚ) * (packedPoint P rfl table 200)) + ((16 : ℚ) * (packedPoint P rfl table 201)) + ((16 : ℚ) * (packedPoint P rfl table 202)) + ((16 : ℚ) * (packedPoint P rfl table 203)) + ((16 : ℚ) * (packedPoint P rfl table 204)) + ((16 : ℚ) * (packedPoint P rfl table 205)) + ((16 : ℚ) * (packedPoint P rfl table 206)) + ((16 : ℚ) * (packedPoint P rfl table 207)) + ((16 : ℚ) * (packedPoint P rfl table 208)) + ((16 : ℚ) * (packedPoint P rfl table 209)) + ((16 : ℚ) * (packedPoint P rfl table 210)) + ((16 : ℚ) * (packedPoint P rfl table 211)) + ((16 : ℚ) * (packedPoint P rfl table 212)) + ((16 : ℚ) * (packedPoint P rfl table 213)) + ((16 : ℚ) * (packedPoint P rfl table 214)) + ((16 : ℚ) * (packedPoint P rfl table 215)) + ((16 : ℚ) * (packedPoint P rfl table 216)) + ((16 : ℚ) * (packedPoint P rfl table 217)) + ((16 : ℚ) * (packedPoint P rfl table 218)) + ((16 : ℚ) * (packedPoint P rfl table 219)) + ((16 : ℚ) * (packedPoint P rfl table 220)) + ((16 : ℚ) * (packedPoint P rfl table 221)) + ((16 : ℚ) * (packedPoint P rfl table 222)) + ((16 : ℚ) * (packedPoint P rfl table 223)) + ((16 : ℚ) * (packedPoint P rfl table 224)) + ((16 : ℚ) * (packedPoint P rfl table 225)) + ((16 : ℚ) * (packedPoint P rfl table 226)) + ((16 : ℚ) * (packedPoint P rfl table 227)) + ((16 : ℚ) * (packedPoint P rfl table 228)) + ((16 : ℚ) * (packedPoint P rfl table 229)) + ((16 : ℚ) * (packedPoint P rfl table 230)) + ((16 : ℚ) * (packedPoint P rfl table 231)) + ((16 : ℚ) * (packedPoint P rfl table 232)) + ((16 : ℚ) * (packedPoint P rfl table 233)) + ((16 : ℚ) * (packedPoint P rfl table 234)) + ((16 : ℚ) * (packedPoint P rfl table 235)) + ((16 : ℚ) * (packedPoint P rfl table 236)) + ((16 : ℚ) * (packedPoint P rfl table 237)) + ((16 : ℚ) * (packedPoint P rfl table 238)) + ((16 : ℚ) * (packedPoint P rfl table 239)) + ((16 : ℚ) * (packedPoint P rfl table 240)) + ((16 : ℚ) * (packedPoint P rfl table 241)) + ((16 : ℚ) * (packedPoint P rfl table 242)) + ((16 : ℚ) * (packedPoint P rfl table 243)) + ((16 : ℚ) * (packedPoint P rfl table 244)) + ((16 : ℚ) * (packedPoint P rfl table 245)) + ((16 : ℚ) * (packedPoint P rfl table 246)) + ((16 : ℚ) * (packedPoint P rfl table 247)) + ((16 : ℚ) * (packedPoint P rfl table 248)) + ((16 : ℚ) * (packedPoint P rfl table 249)) + ((16 : ℚ) * (packedPoint P rfl table 250)) + ((16 : ℚ) * (packedPoint P rfl table 251)) + (packedPoint P rfl table 253) + (packedPoint P rfl table 259) + (packedPoint P rfl table 265) + (packedPoint P rfl table 271) + (packedPoint P rfl table 277) + (packedPoint P rfl table 283) + (packedPoint P rfl table 289) + (packedPoint P rfl table 295) + (packedPoint P rfl table 301) + (packedPoint P rfl table 307) + (packedPoint P rfl table 313) + (packedPoint P rfl table 319) + (packedPoint P rfl table 325) + (packedPoint P rfl table 331) + (packedPoint P rfl table 337) + (packedPoint P rfl table 343) + (packedPoint P rfl table 349) + (packedPoint P rfl table 355) + (packedPoint P rfl table 361) + (packedPoint P rfl table 367) + (packedPoint P rfl table 373) + ((16 : ℚ) * (packedPoint P rfl table 404)) + ((16 : ℚ) * (packedPoint P rfl table 405)) + ((16 : ℚ) * (packedPoint P rfl table 406)) + ((16 : ℚ) * (packedPoint P rfl table 407)) + ((16 : ℚ) * (packedPoint P rfl table 408)) + ((16 : ℚ) * (packedPoint P rfl table 409)) + ((16 : ℚ) * (packedPoint P rfl table 410)) + ((16 : ℚ) * (packedPoint P rfl table 411)) + ((16 : ℚ) * (packedPoint P rfl table 412)) + ((16 : ℚ) * (packedPoint P rfl table 413)) + ((16 : ℚ) * (packedPoint P rfl table 414)) + ((16 : ℚ) * (packedPoint P rfl table 415)) + ((16 : ℚ) * (packedPoint P rfl table 416)) + ((16 : ℚ) * (packedPoint P rfl table 417)) + ((16 : ℚ) * (packedPoint P rfl table 418)) + ((16 : ℚ) * (packedPoint P rfl table 419)) + ((16 : ℚ) * (packedPoint P rfl table 420)) + ((16 : ℚ) * (packedPoint P rfl table 421)) + ((16 : ℚ) * (packedPoint P rfl table 422)) + ((16 : ℚ) * (packedPoint P rfl table 423)) + ((16 : ℚ) * (packedPoint P rfl table 424)) + ((16 : ℚ) * (packedPoint P rfl table 425)) + ((16 : ℚ) * (packedPoint P rfl table 426)) + ((16 : ℚ) * (packedPoint P rfl table 427)) + ((16 : ℚ) * (packedPoint P rfl table 428)) + ((16 : ℚ) * (packedPoint P rfl table 429)) + ((16 : ℚ) * (packedPoint P rfl table 430)) + ((16 : ℚ) * (packedPoint P rfl table 431)) + ((16 : ℚ) * (packedPoint P rfl table 432)) + ((16 : ℚ) * (packedPoint P rfl table 433)) + ((16 : ℚ) * (packedPoint P rfl table 434)) + ((16 : ℚ) * (packedPoint P rfl table 435)) + ((16 : ℚ) * (packedPoint P rfl table 436)) + ((16 : ℚ) * (packedPoint P rfl table 437)) + ((16 : ℚ) * (packedPoint P rfl table 438)) + ((16 : ℚ) * (packedPoint P rfl table 439)) + ((16 : ℚ) * (packedPoint P rfl table 440)) + ((16 : ℚ) * (packedPoint P rfl table 441)) + ((16 : ℚ) * (packedPoint P rfl table 442)) + ((16 : ℚ) * (packedPoint P rfl table 443)) + ((16 : ℚ) * (packedPoint P rfl table 444)) + ((16 : ℚ) * (packedPoint P rfl table 445)) + ((16 : ℚ) * (packedPoint P rfl table 446)) + ((16 : ℚ) * (packedPoint P rfl table 447)) + ((16 : ℚ) * (packedPoint P rfl table 448)) + ((16 : ℚ) * (packedPoint P rfl table 449)) + ((16 : ℚ) * (packedPoint P rfl table 450)) + ((16 : ℚ) * (packedPoint P rfl table 451)) + ((16 : ℚ) * (packedPoint P rfl table 452)) + ((16 : ℚ) * (packedPoint P rfl table 453)) + ((16 : ℚ) * (packedPoint P rfl table 454)) + ((16 : ℚ) * (packedPoint P rfl table 455)) + ((16 : ℚ) * (packedPoint P rfl table 456)) + ((16 : ℚ) * (packedPoint P rfl table 457)) + ((16 : ℚ) * (packedPoint P rfl table 458)) + ((16 : ℚ) * (packedPoint P rfl table 459)) + ((16 : ℚ) * (packedPoint P rfl table 460)) + ((16 : ℚ) * (packedPoint P rfl table 461)) + ((16 : ℚ) * (packedPoint P rfl table 462)) + ((16 : ℚ) * (packedPoint P rfl table 463)) + ((16 : ℚ) * (packedPoint P rfl table 464)) + ((16 : ℚ) * (packedPoint P rfl table 465)) + ((16 : ℚ) * (packedPoint P rfl table 466)) + ((16 : ℚ) * (packedPoint P rfl table 467)) + ((16 : ℚ) * (packedPoint P rfl table 468)) + ((16 : ℚ) * (packedPoint P rfl table 469)) + ((16 : ℚ) * (packedPoint P rfl table 470)) + ((16 : ℚ) * (packedPoint P rfl table 471)) + ((16 : ℚ) * (packedPoint P rfl table 472)) + ((16 : ℚ) * (packedPoint P rfl table 473)) + ((16 : ℚ) * (packedPoint P rfl table 474)) + ((16 : ℚ) * (packedPoint P rfl table 475)) + (packedPoint P rfl table 477) + (packedPoint P rfl table 483) + (packedPoint P rfl table 489) + (packedPoint P rfl table 495) + (packedPoint P rfl table 501) + (packedPoint P rfl table 507) + (packedPoint P rfl table 513) + (packedPoint P rfl table 519) + (packedPoint P rfl table 525) + (packedPoint P rfl table 531) + (packedPoint P rfl table 537) + (packedPoint P rfl table 543) + (packedPoint P rfl table 549) + (packedPoint P rfl table 555) + (packedPoint P rfl table 561) + (packedPoint P rfl table 567) + (packedPoint P rfl table 573) + (packedPoint P rfl table 579) + (packedPoint P rfl table 585) + (packedPoint P rfl table 591) + (packedPoint P rfl table 597) + ((16 : ℚ) * (packedPoint P rfl table 630)) + ((16 : ℚ) * (packedPoint P rfl table 631)) + ((16 : ℚ) * (packedPoint P rfl table 632)) + ((16 : ℚ) * (packedPoint P rfl table 633)) + ((16 : ℚ) * (packedPoint P rfl table 634)) + ((16 : ℚ) * (packedPoint P rfl table 635)) + ((16 : ℚ) * (packedPoint P rfl table 636)) + ((16 : ℚ) * (packedPoint P rfl table 637)) + ((16 : ℚ) * (packedPoint P rfl table 638)) + ((16 : ℚ) * (packedPoint P rfl table 639)) + ((16 : ℚ) * (packedPoint P rfl table 640)) + ((16 : ℚ) * (packedPoint P rfl table 641)) + ((16 : ℚ) * (packedPoint P rfl table 642)) + ((16 : ℚ) * (packedPoint P rfl table 643)) + ((16 : ℚ) * (packedPoint P rfl table 644)) + ((16 : ℚ) * (packedPoint P rfl table 645)) + ((16 : ℚ) * (packedPoint P rfl table 646)) + ((16 : ℚ) * (packedPoint P rfl table 647)) + ((16 : ℚ) * (packedPoint P rfl table 648)) + ((16 : ℚ) * (packedPoint P rfl table 649)) + ((16 : ℚ) * (packedPoint P rfl table 650)) + ((16 : ℚ) * (packedPoint P rfl table 651)) + ((16 : ℚ) * (packedPoint P rfl table 652)) + ((16 : ℚ) * (packedPoint P rfl table 653)) + ((16 : ℚ) * (packedPoint P rfl table 654)) + ((16 : ℚ) * (packedPoint P rfl table 655)) + ((16 : ℚ) * (packedPoint P rfl table 656)) + ((16 : ℚ) * (packedPoint P rfl table 657)) + ((16 : ℚ) * (packedPoint P rfl table 658)) + ((16 : ℚ) * (packedPoint P rfl table 659)) + ((16 : ℚ) * (packedPoint P rfl table 660)) + ((16 : ℚ) * (packedPoint P rfl table 661)) + ((16 : ℚ) * (packedPoint P rfl table 662)) + ((16 : ℚ) * (packedPoint P rfl table 663)) + ((16 : ℚ) * (packedPoint P rfl table 664)) + ((16 : ℚ) * (packedPoint P rfl table 665)) + ((16 : ℚ) * (packedPoint P rfl table 666)) + ((16 : ℚ) * (packedPoint P rfl table 667)) + ((16 : ℚ) * (packedPoint P rfl table 668)) + ((16 : ℚ) * (packedPoint P rfl table 669)) + ((16 : ℚ) * (packedPoint P rfl table 670)) + ((16 : ℚ) * (packedPoint P rfl table 671)) + ((16 : ℚ) * (packedPoint P rfl table 672)) + ((16 : ℚ) * (packedPoint P rfl table 673)) + ((16 : ℚ) * (packedPoint P rfl table 674)) + ((16 : ℚ) * (packedPoint P rfl table 675)) + ((16 : ℚ) * (packedPoint P rfl table 676)) + ((16 : ℚ) * (packedPoint P rfl table 677)) + ((16 : ℚ) * (packedPoint P rfl table 678)) + ((16 : ℚ) * (packedPoint P rfl table 679)) + ((16 : ℚ) * (packedPoint P rfl table 680)) + ((16 : ℚ) * (packedPoint P rfl table 681)) + ((16 : ℚ) * (packedPoint P rfl table 682)) + ((16 : ℚ) * (packedPoint P rfl table 683)) + ((16 : ℚ) * (packedPoint P rfl table 684)) + ((16 : ℚ) * (packedPoint P rfl table 685)) + ((16 : ℚ) * (packedPoint P rfl table 686)) + ((16 : ℚ) * (packedPoint P rfl table 687)) + ((16 : ℚ) * (packedPoint P rfl table 688)) + ((16 : ℚ) * (packedPoint P rfl table 689)) + ((16 : ℚ) * (packedPoint P rfl table 690)) + ((16 : ℚ) * (packedPoint P rfl table 691)) + ((16 : ℚ) * (packedPoint P rfl table 692)) + ((16 : ℚ) * (packedPoint P rfl table 693)) + ((16 : ℚ) * (packedPoint P rfl table 694)) + ((16 : ℚ) * (packedPoint P rfl table 695)) + ((16 : ℚ) * (packedPoint P rfl table 696)) + ((16 : ℚ) * (packedPoint P rfl table 697)) + ((16 : ℚ) * (packedPoint P rfl table 698)) + ((16 : ℚ) * (packedPoint P rfl table 699)) + (packedPoint P rfl table 701) + (packedPoint P rfl table 707) + (packedPoint P rfl table 713) + (packedPoint P rfl table 719) + (packedPoint P rfl table 725) + (packedPoint P rfl table 731) + (packedPoint P rfl table 737) + (packedPoint P rfl table 743) + (packedPoint P rfl table 749) + (packedPoint P rfl table 755) + (packedPoint P rfl table 761) + (packedPoint P rfl table 767) + (packedPoint P rfl table 773) + (packedPoint P rfl table 779) + (packedPoint P rfl table 785) + (packedPoint P rfl table 791) + (packedPoint P rfl table 797) + (packedPoint P rfl table 803) + (packedPoint P rfl table 809) + (packedPoint P rfl table 815) + (packedPoint P rfl table 821)) = ((262144 : ℚ) + (packedPoint P rfl table 4)))
  have at630 : packedPoint P rfl table 630=(P.nodeColumn .B ⟨0,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=630 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (630:ℕ)≠0),dite_eq_right none]
    rfl
  have at631 : packedPoint P rfl table 631=(P.nodeColumn .B ⟨1,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=631 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (631:ℕ)≠0),dite_eq_right none]
    rfl
  have at640 : packedPoint P rfl table 640=(P.nodeColumn .B ⟨10,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=640 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (640:ℕ)≠0),dite_eq_right none]
    rfl
  have at641 : packedPoint P rfl table 641=(P.nodeColumn .B ⟨11,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=641 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (641:ℕ)≠0),dite_eq_right none]
    rfl
  have at642 : packedPoint P rfl table 642=(P.nodeColumn .B ⟨12,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=642 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (642:ℕ)≠0),dite_eq_right none]
    rfl
  have at643 : packedPoint P rfl table 643=(P.nodeColumn .B ⟨13,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=643 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (643:ℕ)≠0),dite_eq_right none]
    rfl
  have at644 : packedPoint P rfl table 644=(P.nodeColumn .B ⟨14,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=644 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (644:ℕ)≠0),dite_eq_right none]
    rfl
  have at645 : packedPoint P rfl table 645=(P.nodeColumn .B ⟨15,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=645 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (645:ℕ)≠0),dite_eq_right none]
    rfl
  have at646 : packedPoint P rfl table 646=(P.nodeColumn .B ⟨16,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=646 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (646:ℕ)≠0),dite_eq_right none]
    rfl
  have at647 : packedPoint P rfl table 647=(P.nodeColumn .B ⟨17,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=647 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (647:ℕ)≠0),dite_eq_right none]
    rfl
  have at648 : packedPoint P rfl table 648=(P.nodeColumn .B ⟨18,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=648 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (648:ℕ)≠0),dite_eq_right none]
    rfl
  have at649 : packedPoint P rfl table 649=(P.nodeColumn .B ⟨19,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=649 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (649:ℕ)≠0),dite_eq_right none]
    rfl
  have at632 : packedPoint P rfl table 632=(P.nodeColumn .B ⟨2,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=632 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (632:ℕ)≠0),dite_eq_right none]
    rfl
  have at650 : packedPoint P rfl table 650=(P.nodeColumn .B ⟨20,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=650 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (650:ℕ)≠0),dite_eq_right none]
    rfl
  have at651 : packedPoint P rfl table 651=(P.nodeColumn .B ⟨21,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=651 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (651:ℕ)≠0),dite_eq_right none]
    rfl
  have at652 : packedPoint P rfl table 652=(P.nodeColumn .B ⟨22,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=652 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (652:ℕ)≠0),dite_eq_right none]
    rfl
  have at653 : packedPoint P rfl table 653=(P.nodeColumn .B ⟨23,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=653 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (653:ℕ)≠0),dite_eq_right none]
    rfl
  have at654 : packedPoint P rfl table 654=(P.nodeColumn .B ⟨24,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=654 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (654:ℕ)≠0),dite_eq_right none]
    rfl
  have at655 : packedPoint P rfl table 655=(P.nodeColumn .B ⟨25,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=655 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (655:ℕ)≠0),dite_eq_right none]
    rfl
  have at656 : packedPoint P rfl table 656=(P.nodeColumn .B ⟨26,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=656 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (656:ℕ)≠0),dite_eq_right none]
    rfl
  have at657 : packedPoint P rfl table 657=(P.nodeColumn .B ⟨27,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=657 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (657:ℕ)≠0),dite_eq_right none]
    rfl
  have at658 : packedPoint P rfl table 658=(P.nodeColumn .B ⟨28,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=658 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (658:ℕ)≠0),dite_eq_right none]
    rfl
  have at659 : packedPoint P rfl table 659=(P.nodeColumn .B ⟨29,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=659 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (659:ℕ)≠0),dite_eq_right none]
    rfl
  have at633 : packedPoint P rfl table 633=(P.nodeColumn .B ⟨3,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=633 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (633:ℕ)≠0),dite_eq_right none]
    rfl
  have at660 : packedPoint P rfl table 660=(P.nodeColumn .B ⟨30,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=660 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (660:ℕ)≠0),dite_eq_right none]
    rfl
  have at661 : packedPoint P rfl table 661=(P.nodeColumn .B ⟨31,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=661 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (661:ℕ)≠0),dite_eq_right none]
    rfl
  have at662 : packedPoint P rfl table 662=(P.nodeColumn .B ⟨32,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=662 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (662:ℕ)≠0),dite_eq_right none]
    rfl
  have at663 : packedPoint P rfl table 663=(P.nodeColumn .B ⟨33,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=663 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (663:ℕ)≠0),dite_eq_right none]
    rfl
  have at664 : packedPoint P rfl table 664=(P.nodeColumn .B ⟨34,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=664 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (664:ℕ)≠0),dite_eq_right none]
    rfl
  have at665 : packedPoint P rfl table 665=(P.nodeColumn .B ⟨35,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=665 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (665:ℕ)≠0),dite_eq_right none]
    rfl
  have at666 : packedPoint P rfl table 666=(P.nodeColumn .B ⟨36,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=666 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (666:ℕ)≠0),dite_eq_right none]
    rfl
  have at667 : packedPoint P rfl table 667=(P.nodeColumn .B ⟨37,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=667 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (667:ℕ)≠0),dite_eq_right none]
    rfl
  have at668 : packedPoint P rfl table 668=(P.nodeColumn .B ⟨38,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=668 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (668:ℕ)≠0),dite_eq_right none]
    rfl
  have at669 : packedPoint P rfl table 669=(P.nodeColumn .B ⟨39,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=669 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (669:ℕ)≠0),dite_eq_right none]
    rfl
  have at634 : packedPoint P rfl table 634=(P.nodeColumn .B ⟨4,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=634 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (634:ℕ)≠0),dite_eq_right none]
    rfl
  have at670 : packedPoint P rfl table 670=(P.nodeColumn .B ⟨40,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=670 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (670:ℕ)≠0),dite_eq_right none]
    rfl
  have at671 : packedPoint P rfl table 671=(P.nodeColumn .B ⟨41,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=671 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (671:ℕ)≠0),dite_eq_right none]
    rfl
  have at672 : packedPoint P rfl table 672=(P.nodeColumn .B ⟨42,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=672 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (672:ℕ)≠0),dite_eq_right none]
    rfl
  have at673 : packedPoint P rfl table 673=(P.nodeColumn .B ⟨43,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=673 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (673:ℕ)≠0),dite_eq_right none]
    rfl
  have at674 : packedPoint P rfl table 674=(P.nodeColumn .B ⟨44,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=674 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (674:ℕ)≠0),dite_eq_right none]
    rfl
  have at675 : packedPoint P rfl table 675=(P.nodeColumn .B ⟨45,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=675 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (675:ℕ)≠0),dite_eq_right none]
    rfl
  have at676 : packedPoint P rfl table 676=(P.nodeColumn .B ⟨46,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=676 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (676:ℕ)≠0),dite_eq_right none]
    rfl
  have at677 : packedPoint P rfl table 677=(P.nodeColumn .B ⟨47,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=677 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (677:ℕ)≠0),dite_eq_right none]
    rfl
  have at678 : packedPoint P rfl table 678=(P.nodeColumn .B ⟨48,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=678 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (678:ℕ)≠0),dite_eq_right none]
    rfl
  have at679 : packedPoint P rfl table 679=(P.nodeColumn .B ⟨49,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=679 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (679:ℕ)≠0),dite_eq_right none]
    rfl
  have at635 : packedPoint P rfl table 635=(P.nodeColumn .B ⟨5,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=635 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (635:ℕ)≠0),dite_eq_right none]
    rfl
  have at680 : packedPoint P rfl table 680=(P.nodeColumn .B ⟨50,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=680 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (680:ℕ)≠0),dite_eq_right none]
    rfl
  have at681 : packedPoint P rfl table 681=(P.nodeColumn .B ⟨51,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=681 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (681:ℕ)≠0),dite_eq_right none]
    rfl
  have at682 : packedPoint P rfl table 682=(P.nodeColumn .B ⟨52,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=682 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (682:ℕ)≠0),dite_eq_right none]
    rfl
  have at683 : packedPoint P rfl table 683=(P.nodeColumn .B ⟨53,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=683 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (683:ℕ)≠0),dite_eq_right none]
    rfl
  have at684 : packedPoint P rfl table 684=(P.nodeColumn .B ⟨54,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=684 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (684:ℕ)≠0),dite_eq_right none]
    rfl
  have at685 : packedPoint P rfl table 685=(P.nodeColumn .B ⟨55,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=685 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (685:ℕ)≠0),dite_eq_right none]
    rfl
  have at686 : packedPoint P rfl table 686=(P.nodeColumn .B ⟨56,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=686 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (686:ℕ)≠0),dite_eq_right none]
    rfl
  have at687 : packedPoint P rfl table 687=(P.nodeColumn .B ⟨57,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=687 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (687:ℕ)≠0),dite_eq_right none]
    rfl
  have at688 : packedPoint P rfl table 688=(P.nodeColumn .B ⟨58,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=688 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (688:ℕ)≠0),dite_eq_right none]
    rfl
  have at689 : packedPoint P rfl table 689=(P.nodeColumn .B ⟨59,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=689 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (689:ℕ)≠0),dite_eq_right none]
    rfl
  have at636 : packedPoint P rfl table 636=(P.nodeColumn .B ⟨6,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=636 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (636:ℕ)≠0),dite_eq_right none]
    rfl
  have at690 : packedPoint P rfl table 690=(P.nodeColumn .B ⟨60,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=690 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (690:ℕ)≠0),dite_eq_right none]
    rfl
  have at691 : packedPoint P rfl table 691=(P.nodeColumn .B ⟨61,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=691 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (691:ℕ)≠0),dite_eq_right none]
    rfl
  have at692 : packedPoint P rfl table 692=(P.nodeColumn .B ⟨62,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=692 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (692:ℕ)≠0),dite_eq_right none]
    rfl
  have at693 : packedPoint P rfl table 693=(P.nodeColumn .B ⟨63,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=693 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (693:ℕ)≠0),dite_eq_right none]
    rfl
  have at694 : packedPoint P rfl table 694=(P.nodeColumn .B ⟨64,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=694 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (694:ℕ)≠0),dite_eq_right none]
    rfl
  have at695 : packedPoint P rfl table 695=(P.nodeColumn .B ⟨65,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=695 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (695:ℕ)≠0),dite_eq_right none]
    rfl
  have at696 : packedPoint P rfl table 696=(P.nodeColumn .B ⟨66,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=696 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (696:ℕ)≠0),dite_eq_right none]
    rfl
  have at697 : packedPoint P rfl table 697=(P.nodeColumn .B ⟨67,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=697 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (697:ℕ)≠0),dite_eq_right none]
    rfl
  have at698 : packedPoint P rfl table 698=(P.nodeColumn .B ⟨68,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=698 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (698:ℕ)≠0),dite_eq_right none]
    rfl
  have at699 : packedPoint P rfl table 699=(P.nodeColumn .B ⟨69,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=699 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (699:ℕ)≠0),dite_eq_right none]
    rfl
  have at637 : packedPoint P rfl table 637=(P.nodeColumn .B ⟨7,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=637 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (637:ℕ)≠0),dite_eq_right none]
    rfl
  have at638 : packedPoint P rfl table 638=(P.nodeColumn .B ⟨8,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=638 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (638:ℕ)≠0),dite_eq_right none]
    rfl
  have at639 : packedPoint P rfl table 639=(P.nodeColumn .B ⟨9,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=639 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (639:ℕ)≠0),dite_eq_right none]
    rfl
  have at184 : packedPoint P rfl table 184=(P.nodeColumn .H ⟨0,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=184 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (184:ℕ)≠0),dite_eq_right none]
    rfl
  have at185 : packedPoint P rfl table 185=(P.nodeColumn .H ⟨1,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=185 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (185:ℕ)≠0),dite_eq_right none]
    rfl
  have at194 : packedPoint P rfl table 194=(P.nodeColumn .H ⟨10,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=194 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (194:ℕ)≠0),dite_eq_right none]
    rfl
  have at195 : packedPoint P rfl table 195=(P.nodeColumn .H ⟨11,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=195 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (195:ℕ)≠0),dite_eq_right none]
    rfl
  have at196 : packedPoint P rfl table 196=(P.nodeColumn .H ⟨12,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=196 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (196:ℕ)≠0),dite_eq_right none]
    rfl
  have at197 : packedPoint P rfl table 197=(P.nodeColumn .H ⟨13,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=197 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (197:ℕ)≠0),dite_eq_right none]
    rfl
  have at198 : packedPoint P rfl table 198=(P.nodeColumn .H ⟨14,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=198 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (198:ℕ)≠0),dite_eq_right none]
    rfl
  have at199 : packedPoint P rfl table 199=(P.nodeColumn .H ⟨15,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=199 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (199:ℕ)≠0),dite_eq_right none]
    rfl
  have at200 : packedPoint P rfl table 200=(P.nodeColumn .H ⟨16,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=200 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (200:ℕ)≠0),dite_eq_right none]
    rfl
  have at201 : packedPoint P rfl table 201=(P.nodeColumn .H ⟨17,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=201 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (201:ℕ)≠0),dite_eq_right none]
    rfl
  have at202 : packedPoint P rfl table 202=(P.nodeColumn .H ⟨18,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=202 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (202:ℕ)≠0),dite_eq_right none]
    rfl
  have at203 : packedPoint P rfl table 203=(P.nodeColumn .H ⟨19,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=203 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (203:ℕ)≠0),dite_eq_right none]
    rfl
  have at186 : packedPoint P rfl table 186=(P.nodeColumn .H ⟨2,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=186 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (186:ℕ)≠0),dite_eq_right none]
    rfl
  have at204 : packedPoint P rfl table 204=(P.nodeColumn .H ⟨20,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=204 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (204:ℕ)≠0),dite_eq_right none]
    rfl
  have at205 : packedPoint P rfl table 205=(P.nodeColumn .H ⟨21,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=205 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (205:ℕ)≠0),dite_eq_right none]
    rfl
  have at206 : packedPoint P rfl table 206=(P.nodeColumn .H ⟨22,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=206 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (206:ℕ)≠0),dite_eq_right none]
    rfl
  have at207 : packedPoint P rfl table 207=(P.nodeColumn .H ⟨23,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=207 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (207:ℕ)≠0),dite_eq_right none]
    rfl
  have at208 : packedPoint P rfl table 208=(P.nodeColumn .H ⟨24,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=208 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (208:ℕ)≠0),dite_eq_right none]
    rfl
  have at209 : packedPoint P rfl table 209=(P.nodeColumn .H ⟨25,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=209 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (209:ℕ)≠0),dite_eq_right none]
    rfl
  have at210 : packedPoint P rfl table 210=(P.nodeColumn .H ⟨26,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=210 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (210:ℕ)≠0),dite_eq_right none]
    rfl
  have at211 : packedPoint P rfl table 211=(P.nodeColumn .H ⟨27,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=211 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (211:ℕ)≠0),dite_eq_right none]
    rfl
  have at212 : packedPoint P rfl table 212=(P.nodeColumn .H ⟨28,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=212 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (212:ℕ)≠0),dite_eq_right none]
    rfl
  have at213 : packedPoint P rfl table 213=(P.nodeColumn .H ⟨29,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=213 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (213:ℕ)≠0),dite_eq_right none]
    rfl
  have at187 : packedPoint P rfl table 187=(P.nodeColumn .H ⟨3,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=187 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (187:ℕ)≠0),dite_eq_right none]
    rfl
  have at214 : packedPoint P rfl table 214=(P.nodeColumn .H ⟨30,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=214 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (214:ℕ)≠0),dite_eq_right none]
    rfl
  have at215 : packedPoint P rfl table 215=(P.nodeColumn .H ⟨31,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=215 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (215:ℕ)≠0),dite_eq_right none]
    rfl
  have at216 : packedPoint P rfl table 216=(P.nodeColumn .H ⟨32,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=216 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (216:ℕ)≠0),dite_eq_right none]
    rfl
  have at217 : packedPoint P rfl table 217=(P.nodeColumn .H ⟨33,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=217 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (217:ℕ)≠0),dite_eq_right none]
    rfl
  have at218 : packedPoint P rfl table 218=(P.nodeColumn .H ⟨34,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=218 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (218:ℕ)≠0),dite_eq_right none]
    rfl
  have at219 : packedPoint P rfl table 219=(P.nodeColumn .H ⟨35,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=219 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (219:ℕ)≠0),dite_eq_right none]
    rfl
  have at220 : packedPoint P rfl table 220=(P.nodeColumn .H ⟨36,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=220 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (220:ℕ)≠0),dite_eq_right none]
    rfl
  have at221 : packedPoint P rfl table 221=(P.nodeColumn .H ⟨37,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=221 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (221:ℕ)≠0),dite_eq_right none]
    rfl
  have at222 : packedPoint P rfl table 222=(P.nodeColumn .H ⟨38,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=222 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (222:ℕ)≠0),dite_eq_right none]
    rfl
  have at223 : packedPoint P rfl table 223=(P.nodeColumn .H ⟨39,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=223 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (223:ℕ)≠0),dite_eq_right none]
    rfl
  have at188 : packedPoint P rfl table 188=(P.nodeColumn .H ⟨4,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=188 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (188:ℕ)≠0),dite_eq_right none]
    rfl
  have at224 : packedPoint P rfl table 224=(P.nodeColumn .H ⟨40,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=224 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (224:ℕ)≠0),dite_eq_right none]
    rfl
  have at225 : packedPoint P rfl table 225=(P.nodeColumn .H ⟨41,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=225 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (225:ℕ)≠0),dite_eq_right none]
    rfl
  have at226 : packedPoint P rfl table 226=(P.nodeColumn .H ⟨42,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=226 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (226:ℕ)≠0),dite_eq_right none]
    rfl
  have at227 : packedPoint P rfl table 227=(P.nodeColumn .H ⟨43,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=227 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (227:ℕ)≠0),dite_eq_right none]
    rfl
  have at228 : packedPoint P rfl table 228=(P.nodeColumn .H ⟨44,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=228 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (228:ℕ)≠0),dite_eq_right none]
    rfl
  have at229 : packedPoint P rfl table 229=(P.nodeColumn .H ⟨45,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=229 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (229:ℕ)≠0),dite_eq_right none]
    rfl
  have at230 : packedPoint P rfl table 230=(P.nodeColumn .H ⟨46,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=230 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (230:ℕ)≠0),dite_eq_right none]
    rfl
  have at231 : packedPoint P rfl table 231=(P.nodeColumn .H ⟨47,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=231 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (231:ℕ)≠0),dite_eq_right none]
    rfl
  have at232 : packedPoint P rfl table 232=(P.nodeColumn .H ⟨48,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=232 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (232:ℕ)≠0),dite_eq_right none]
    rfl
  have at233 : packedPoint P rfl table 233=(P.nodeColumn .H ⟨49,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=233 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (233:ℕ)≠0),dite_eq_right none]
    rfl
  have at189 : packedPoint P rfl table 189=(P.nodeColumn .H ⟨5,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=189 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (189:ℕ)≠0),dite_eq_right none]
    rfl
  have at234 : packedPoint P rfl table 234=(P.nodeColumn .H ⟨50,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=234 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (234:ℕ)≠0),dite_eq_right none]
    rfl
  have at235 : packedPoint P rfl table 235=(P.nodeColumn .H ⟨51,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=235 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (235:ℕ)≠0),dite_eq_right none]
    rfl
  have at236 : packedPoint P rfl table 236=(P.nodeColumn .H ⟨52,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=236 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (236:ℕ)≠0),dite_eq_right none]
    rfl
  have at237 : packedPoint P rfl table 237=(P.nodeColumn .H ⟨53,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=237 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (237:ℕ)≠0),dite_eq_right none]
    rfl
  have at238 : packedPoint P rfl table 238=(P.nodeColumn .H ⟨54,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=238 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (238:ℕ)≠0),dite_eq_right none]
    rfl
  have at239 : packedPoint P rfl table 239=(P.nodeColumn .H ⟨55,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=239 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (239:ℕ)≠0),dite_eq_right none]
    rfl
  have at240 : packedPoint P rfl table 240=(P.nodeColumn .H ⟨56,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=240 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (240:ℕ)≠0),dite_eq_right none]
    rfl
  have at241 : packedPoint P rfl table 241=(P.nodeColumn .H ⟨57,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=241 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (241:ℕ)≠0),dite_eq_right none]
    rfl
  have at242 : packedPoint P rfl table 242=(P.nodeColumn .H ⟨58,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=242 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (242:ℕ)≠0),dite_eq_right none]
    rfl
  have at243 : packedPoint P rfl table 243=(P.nodeColumn .H ⟨59,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=243 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (243:ℕ)≠0),dite_eq_right none]
    rfl
  have at190 : packedPoint P rfl table 190=(P.nodeColumn .H ⟨6,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=190 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (190:ℕ)≠0),dite_eq_right none]
    rfl
  have at244 : packedPoint P rfl table 244=(P.nodeColumn .H ⟨60,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=244 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (244:ℕ)≠0),dite_eq_right none]
    rfl
  have at245 : packedPoint P rfl table 245=(P.nodeColumn .H ⟨61,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=245 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (245:ℕ)≠0),dite_eq_right none]
    rfl
  have at246 : packedPoint P rfl table 246=(P.nodeColumn .H ⟨62,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=246 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (246:ℕ)≠0),dite_eq_right none]
    rfl
  have at247 : packedPoint P rfl table 247=(P.nodeColumn .H ⟨63,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=247 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (247:ℕ)≠0),dite_eq_right none]
    rfl
  have at248 : packedPoint P rfl table 248=(P.nodeColumn .H ⟨64,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=248 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (248:ℕ)≠0),dite_eq_right none]
    rfl
  have at249 : packedPoint P rfl table 249=(P.nodeColumn .H ⟨65,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=249 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (249:ℕ)≠0),dite_eq_right none]
    rfl
  have at250 : packedPoint P rfl table 250=(P.nodeColumn .H ⟨66,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=250 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (250:ℕ)≠0),dite_eq_right none]
    rfl
  have at251 : packedPoint P rfl table 251=(P.nodeColumn .H ⟨67,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=251 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (251:ℕ)≠0),dite_eq_right none]
    rfl
  have at191 : packedPoint P rfl table 191=(P.nodeColumn .H ⟨7,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=191 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (191:ℕ)≠0),dite_eq_right none]
    rfl
  have at192 : packedPoint P rfl table 192=(P.nodeColumn .H ⟨8,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=192 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (192:ℕ)≠0),dite_eq_right none]
    rfl
  have at193 : packedPoint P rfl table 193=(P.nodeColumn .H ⟨9,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=193 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (193:ℕ)≠0),dite_eq_right none]
    rfl
  have at404 : packedPoint P rfl table 404=(P.nodeColumn .T ⟨0,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=404 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (404:ℕ)≠0),dite_eq_right none]
    rfl
  have at405 : packedPoint P rfl table 405=(P.nodeColumn .T ⟨1,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=405 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (405:ℕ)≠0),dite_eq_right none]
    rfl
  have at414 : packedPoint P rfl table 414=(P.nodeColumn .T ⟨10,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=414 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (414:ℕ)≠0),dite_eq_right none]
    rfl
  have at415 : packedPoint P rfl table 415=(P.nodeColumn .T ⟨11,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=415 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (415:ℕ)≠0),dite_eq_right none]
    rfl
  have at416 : packedPoint P rfl table 416=(P.nodeColumn .T ⟨12,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=416 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (416:ℕ)≠0),dite_eq_right none]
    rfl
  have at417 : packedPoint P rfl table 417=(P.nodeColumn .T ⟨13,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=417 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (417:ℕ)≠0),dite_eq_right none]
    rfl
  have at418 : packedPoint P rfl table 418=(P.nodeColumn .T ⟨14,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=418 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (418:ℕ)≠0),dite_eq_right none]
    rfl
  have at419 : packedPoint P rfl table 419=(P.nodeColumn .T ⟨15,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=419 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (419:ℕ)≠0),dite_eq_right none]
    rfl
  have at420 : packedPoint P rfl table 420=(P.nodeColumn .T ⟨16,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=420 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (420:ℕ)≠0),dite_eq_right none]
    rfl
  have at421 : packedPoint P rfl table 421=(P.nodeColumn .T ⟨17,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=421 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (421:ℕ)≠0),dite_eq_right none]
    rfl
  have at422 : packedPoint P rfl table 422=(P.nodeColumn .T ⟨18,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=422 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (422:ℕ)≠0),dite_eq_right none]
    rfl
  have at423 : packedPoint P rfl table 423=(P.nodeColumn .T ⟨19,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=423 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (423:ℕ)≠0),dite_eq_right none]
    rfl
  have at406 : packedPoint P rfl table 406=(P.nodeColumn .T ⟨2,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=406 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (406:ℕ)≠0),dite_eq_right none]
    rfl
  have at424 : packedPoint P rfl table 424=(P.nodeColumn .T ⟨20,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=424 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (424:ℕ)≠0),dite_eq_right none]
    rfl
  have at425 : packedPoint P rfl table 425=(P.nodeColumn .T ⟨21,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=425 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (425:ℕ)≠0),dite_eq_right none]
    rfl
  have at426 : packedPoint P rfl table 426=(P.nodeColumn .T ⟨22,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=426 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (426:ℕ)≠0),dite_eq_right none]
    rfl
  have at427 : packedPoint P rfl table 427=(P.nodeColumn .T ⟨23,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=427 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (427:ℕ)≠0),dite_eq_right none]
    rfl
  have at428 : packedPoint P rfl table 428=(P.nodeColumn .T ⟨24,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=428 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (428:ℕ)≠0),dite_eq_right none]
    rfl
  have at429 : packedPoint P rfl table 429=(P.nodeColumn .T ⟨25,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=429 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (429:ℕ)≠0),dite_eq_right none]
    rfl
  have at430 : packedPoint P rfl table 430=(P.nodeColumn .T ⟨26,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=430 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (430:ℕ)≠0),dite_eq_right none]
    rfl
  have at431 : packedPoint P rfl table 431=(P.nodeColumn .T ⟨27,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=431 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (431:ℕ)≠0),dite_eq_right none]
    rfl
  have at432 : packedPoint P rfl table 432=(P.nodeColumn .T ⟨28,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=432 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (432:ℕ)≠0),dite_eq_right none]
    rfl
  have at433 : packedPoint P rfl table 433=(P.nodeColumn .T ⟨29,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=433 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (433:ℕ)≠0),dite_eq_right none]
    rfl
  have at407 : packedPoint P rfl table 407=(P.nodeColumn .T ⟨3,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=407 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (407:ℕ)≠0),dite_eq_right none]
    rfl
  have at434 : packedPoint P rfl table 434=(P.nodeColumn .T ⟨30,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=434 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (434:ℕ)≠0),dite_eq_right none]
    rfl
  have at435 : packedPoint P rfl table 435=(P.nodeColumn .T ⟨31,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=435 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (435:ℕ)≠0),dite_eq_right none]
    rfl
  have at436 : packedPoint P rfl table 436=(P.nodeColumn .T ⟨32,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=436 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (436:ℕ)≠0),dite_eq_right none]
    rfl
  have at437 : packedPoint P rfl table 437=(P.nodeColumn .T ⟨33,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=437 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (437:ℕ)≠0),dite_eq_right none]
    rfl
  have at438 : packedPoint P rfl table 438=(P.nodeColumn .T ⟨34,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=438 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (438:ℕ)≠0),dite_eq_right none]
    rfl
  have at439 : packedPoint P rfl table 439=(P.nodeColumn .T ⟨35,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=439 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (439:ℕ)≠0),dite_eq_right none]
    rfl
  have at440 : packedPoint P rfl table 440=(P.nodeColumn .T ⟨36,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=440 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (440:ℕ)≠0),dite_eq_right none]
    rfl
  have at441 : packedPoint P rfl table 441=(P.nodeColumn .T ⟨37,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=441 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (441:ℕ)≠0),dite_eq_right none]
    rfl
  have at442 : packedPoint P rfl table 442=(P.nodeColumn .T ⟨38,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=442 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (442:ℕ)≠0),dite_eq_right none]
    rfl
  have at443 : packedPoint P rfl table 443=(P.nodeColumn .T ⟨39,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=443 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (443:ℕ)≠0),dite_eq_right none]
    rfl
  have at408 : packedPoint P rfl table 408=(P.nodeColumn .T ⟨4,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=408 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (408:ℕ)≠0),dite_eq_right none]
    rfl
  have at444 : packedPoint P rfl table 444=(P.nodeColumn .T ⟨40,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=444 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (444:ℕ)≠0),dite_eq_right none]
    rfl
  have at445 : packedPoint P rfl table 445=(P.nodeColumn .T ⟨41,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=445 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (445:ℕ)≠0),dite_eq_right none]
    rfl
  have at446 : packedPoint P rfl table 446=(P.nodeColumn .T ⟨42,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=446 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (446:ℕ)≠0),dite_eq_right none]
    rfl
  have at447 : packedPoint P rfl table 447=(P.nodeColumn .T ⟨43,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=447 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (447:ℕ)≠0),dite_eq_right none]
    rfl
  have at448 : packedPoint P rfl table 448=(P.nodeColumn .T ⟨44,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=448 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (448:ℕ)≠0),dite_eq_right none]
    rfl
  have at449 : packedPoint P rfl table 449=(P.nodeColumn .T ⟨45,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=449 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (449:ℕ)≠0),dite_eq_right none]
    rfl
  have at450 : packedPoint P rfl table 450=(P.nodeColumn .T ⟨46,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=450 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (450:ℕ)≠0),dite_eq_right none]
    rfl
  have at451 : packedPoint P rfl table 451=(P.nodeColumn .T ⟨47,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=451 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (451:ℕ)≠0),dite_eq_right none]
    rfl
  have at452 : packedPoint P rfl table 452=(P.nodeColumn .T ⟨48,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=452 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (452:ℕ)≠0),dite_eq_right none]
    rfl
  have at453 : packedPoint P rfl table 453=(P.nodeColumn .T ⟨49,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=453 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (453:ℕ)≠0),dite_eq_right none]
    rfl
  have at409 : packedPoint P rfl table 409=(P.nodeColumn .T ⟨5,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=409 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (409:ℕ)≠0),dite_eq_right none]
    rfl
  have at454 : packedPoint P rfl table 454=(P.nodeColumn .T ⟨50,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=454 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (454:ℕ)≠0),dite_eq_right none]
    rfl
  have at455 : packedPoint P rfl table 455=(P.nodeColumn .T ⟨51,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=455 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (455:ℕ)≠0),dite_eq_right none]
    rfl
  have at456 : packedPoint P rfl table 456=(P.nodeColumn .T ⟨52,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=456 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (456:ℕ)≠0),dite_eq_right none]
    rfl
  have at457 : packedPoint P rfl table 457=(P.nodeColumn .T ⟨53,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=457 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (457:ℕ)≠0),dite_eq_right none]
    rfl
  have at458 : packedPoint P rfl table 458=(P.nodeColumn .T ⟨54,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=458 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (458:ℕ)≠0),dite_eq_right none]
    rfl
  have at459 : packedPoint P rfl table 459=(P.nodeColumn .T ⟨55,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=459 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (459:ℕ)≠0),dite_eq_right none]
    rfl
  have at460 : packedPoint P rfl table 460=(P.nodeColumn .T ⟨56,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=460 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (460:ℕ)≠0),dite_eq_right none]
    rfl
  have at461 : packedPoint P rfl table 461=(P.nodeColumn .T ⟨57,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=461 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (461:ℕ)≠0),dite_eq_right none]
    rfl
  have at462 : packedPoint P rfl table 462=(P.nodeColumn .T ⟨58,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=462 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (462:ℕ)≠0),dite_eq_right none]
    rfl
  have at463 : packedPoint P rfl table 463=(P.nodeColumn .T ⟨59,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=463 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (463:ℕ)≠0),dite_eq_right none]
    rfl
  have at410 : packedPoint P rfl table 410=(P.nodeColumn .T ⟨6,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=410 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (410:ℕ)≠0),dite_eq_right none]
    rfl
  have at464 : packedPoint P rfl table 464=(P.nodeColumn .T ⟨60,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=464 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (464:ℕ)≠0),dite_eq_right none]
    rfl
  have at465 : packedPoint P rfl table 465=(P.nodeColumn .T ⟨61,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=465 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (465:ℕ)≠0),dite_eq_right none]
    rfl
  have at466 : packedPoint P rfl table 466=(P.nodeColumn .T ⟨62,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=466 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (466:ℕ)≠0),dite_eq_right none]
    rfl
  have at467 : packedPoint P rfl table 467=(P.nodeColumn .T ⟨63,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=467 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (467:ℕ)≠0),dite_eq_right none]
    rfl
  have at468 : packedPoint P rfl table 468=(P.nodeColumn .T ⟨64,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=468 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (468:ℕ)≠0),dite_eq_right none]
    rfl
  have at469 : packedPoint P rfl table 469=(P.nodeColumn .T ⟨65,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=469 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (469:ℕ)≠0),dite_eq_right none]
    rfl
  have at470 : packedPoint P rfl table 470=(P.nodeColumn .T ⟨66,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=470 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (470:ℕ)≠0),dite_eq_right none]
    rfl
  have at471 : packedPoint P rfl table 471=(P.nodeColumn .T ⟨67,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=471 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (471:ℕ)≠0),dite_eq_right none]
    rfl
  have at472 : packedPoint P rfl table 472=(P.nodeColumn .T ⟨68,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=472 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (472:ℕ)≠0),dite_eq_right none]
    rfl
  have at473 : packedPoint P rfl table 473=(P.nodeColumn .T ⟨69,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=473 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (473:ℕ)≠0),dite_eq_right none]
    rfl
  have at411 : packedPoint P rfl table 411=(P.nodeColumn .T ⟨7,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=411 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (411:ℕ)≠0),dite_eq_right none]
    rfl
  have at474 : packedPoint P rfl table 474=(P.nodeColumn .T ⟨70,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=474 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (474:ℕ)≠0),dite_eq_right none]
    rfl
  have at475 : packedPoint P rfl table 475=(P.nodeColumn .T ⟨71,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=475 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (475:ℕ)≠0),dite_eq_right none]
    rfl
  have at412 : packedPoint P rfl table 412=(P.nodeColumn .T ⟨8,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=412 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (412:ℕ)≠0),dite_eq_right none]
    rfl
  have at413 : packedPoint P rfl table 413=(P.nodeColumn .T ⟨9,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=413 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (413:ℕ)≠0),dite_eq_right none]
    rfl
  have at13 : packedPoint P rfl table 13=(P.extColumn ⟨0,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=13 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (13:ℕ)≠0),dite_eq_right none]
    rfl
  have at14 : packedPoint P rfl table 14=(P.extColumn ⟨1,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=14 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (14:ℕ)≠0),dite_eq_right none]
    rfl
  have at23 : packedPoint P rfl table 23=(P.extColumn ⟨10,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=23 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (23:ℕ)≠0),dite_eq_right none]
    rfl
  have at24 : packedPoint P rfl table 24=(P.extColumn ⟨11,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=24 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (24:ℕ)≠0),dite_eq_right none]
    rfl
  have at25 : packedPoint P rfl table 25=(P.extColumn ⟨12,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=25 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (25:ℕ)≠0),dite_eq_right none]
    rfl
  have at26 : packedPoint P rfl table 26=(P.extColumn ⟨13,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=26 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (26:ℕ)≠0),dite_eq_right none]
    rfl
  have at27 : packedPoint P rfl table 27=(P.extColumn ⟨14,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=27 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (27:ℕ)≠0),dite_eq_right none]
    rfl
  have at28 : packedPoint P rfl table 28=(P.extColumn ⟨15,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=28 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (28:ℕ)≠0),dite_eq_right none]
    rfl
  have at29 : packedPoint P rfl table 29=(P.extColumn ⟨16,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=29 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (29:ℕ)≠0),dite_eq_right none]
    rfl
  have at30 : packedPoint P rfl table 30=(P.extColumn ⟨17,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=30 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (30:ℕ)≠0),dite_eq_right none]
    rfl
  have at31 : packedPoint P rfl table 31=(P.extColumn ⟨18,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=31 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (31:ℕ)≠0),dite_eq_right none]
    rfl
  have at32 : packedPoint P rfl table 32=(P.extColumn ⟨19,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=32 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (32:ℕ)≠0),dite_eq_right none]
    rfl
  have at15 : packedPoint P rfl table 15=(P.extColumn ⟨2,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=15 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (15:ℕ)≠0),dite_eq_right none]
    rfl
  have at33 : packedPoint P rfl table 33=(P.extColumn ⟨20,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=33 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (33:ℕ)≠0),dite_eq_right none]
    rfl
  have at34 : packedPoint P rfl table 34=(P.extColumn ⟨21,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=34 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (34:ℕ)≠0),dite_eq_right none]
    rfl
  have at35 : packedPoint P rfl table 35=(P.extColumn ⟨22,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=35 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (35:ℕ)≠0),dite_eq_right none]
    rfl
  have at36 : packedPoint P rfl table 36=(P.extColumn ⟨23,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=36 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (36:ℕ)≠0),dite_eq_right none]
    rfl
  have at37 : packedPoint P rfl table 37=(P.extColumn ⟨24,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=37 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (37:ℕ)≠0),dite_eq_right none]
    rfl
  have at38 : packedPoint P rfl table 38=(P.extColumn ⟨25,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=38 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (38:ℕ)≠0),dite_eq_right none]
    rfl
  have at39 : packedPoint P rfl table 39=(P.extColumn ⟨26,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=39 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (39:ℕ)≠0),dite_eq_right none]
    rfl
  have at40 : packedPoint P rfl table 40=(P.extColumn ⟨27,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=40 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (40:ℕ)≠0),dite_eq_right none]
    rfl
  have at41 : packedPoint P rfl table 41=(P.extColumn ⟨28,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=41 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (41:ℕ)≠0),dite_eq_right none]
    rfl
  have at42 : packedPoint P rfl table 42=(P.extColumn ⟨29,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=42 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (42:ℕ)≠0),dite_eq_right none]
    rfl
  have at16 : packedPoint P rfl table 16=(P.extColumn ⟨3,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=16 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (16:ℕ)≠0),dite_eq_right none]
    rfl
  have at43 : packedPoint P rfl table 43=(P.extColumn ⟨30,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=43 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (43:ℕ)≠0),dite_eq_right none]
    rfl
  have at44 : packedPoint P rfl table 44=(P.extColumn ⟨31,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=44 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (44:ℕ)≠0),dite_eq_right none]
    rfl
  have at45 : packedPoint P rfl table 45=(P.extColumn ⟨32,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=45 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (45:ℕ)≠0),dite_eq_right none]
    rfl
  have at46 : packedPoint P rfl table 46=(P.extColumn ⟨33,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=46 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (46:ℕ)≠0),dite_eq_right none]
    rfl
  have at47 : packedPoint P rfl table 47=(P.extColumn ⟨34,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=47 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (47:ℕ)≠0),dite_eq_right none]
    rfl
  have at48 : packedPoint P rfl table 48=(P.extColumn ⟨35,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=48 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (48:ℕ)≠0),dite_eq_right none]
    rfl
  have at49 : packedPoint P rfl table 49=(P.extColumn ⟨36,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=49 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (49:ℕ)≠0),dite_eq_right none]
    rfl
  have at50 : packedPoint P rfl table 50=(P.extColumn ⟨37,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=50 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (50:ℕ)≠0),dite_eq_right none]
    rfl
  have at51 : packedPoint P rfl table 51=(P.extColumn ⟨38,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=51 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (51:ℕ)≠0),dite_eq_right none]
    rfl
  have at52 : packedPoint P rfl table 52=(P.extColumn ⟨39,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=52 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (52:ℕ)≠0),dite_eq_right none]
    rfl
  have at17 : packedPoint P rfl table 17=(P.extColumn ⟨4,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=17 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (17:ℕ)≠0),dite_eq_right none]
    rfl
  have at53 : packedPoint P rfl table 53=(P.extColumn ⟨40,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=53 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (53:ℕ)≠0),dite_eq_right none]
    rfl
  have at54 : packedPoint P rfl table 54=(P.extColumn ⟨41,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=54 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (54:ℕ)≠0),dite_eq_right none]
    rfl
  have at55 : packedPoint P rfl table 55=(P.extColumn ⟨42,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=55 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (55:ℕ)≠0),dite_eq_right none]
    rfl
  have at56 : packedPoint P rfl table 56=(P.extColumn ⟨43,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=56 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (56:ℕ)≠0),dite_eq_right none]
    rfl
  have at57 : packedPoint P rfl table 57=(P.extColumn ⟨44,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=57 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (57:ℕ)≠0),dite_eq_right none]
    rfl
  have at58 : packedPoint P rfl table 58=(P.extColumn ⟨45,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=58 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (58:ℕ)≠0),dite_eq_right none]
    rfl
  have at59 : packedPoint P rfl table 59=(P.extColumn ⟨46,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=59 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (59:ℕ)≠0),dite_eq_right none]
    rfl
  have at60 : packedPoint P rfl table 60=(P.extColumn ⟨47,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=60 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (60:ℕ)≠0),dite_eq_right none]
    rfl
  have at61 : packedPoint P rfl table 61=(P.extColumn ⟨48,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=61 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (61:ℕ)≠0),dite_eq_right none]
    rfl
  have at62 : packedPoint P rfl table 62=(P.extColumn ⟨49,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=62 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (62:ℕ)≠0),dite_eq_right none]
    rfl
  have at18 : packedPoint P rfl table 18=(P.extColumn ⟨5,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=18 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (18:ℕ)≠0),dite_eq_right none]
    rfl
  have at63 : packedPoint P rfl table 63=(P.extColumn ⟨50,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=63 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (63:ℕ)≠0),dite_eq_right none]
    rfl
  have at64 : packedPoint P rfl table 64=(P.extColumn ⟨51,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=64 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (64:ℕ)≠0),dite_eq_right none]
    rfl
  have at65 : packedPoint P rfl table 65=(P.extColumn ⟨52,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=65 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (65:ℕ)≠0),dite_eq_right none]
    rfl
  have at66 : packedPoint P rfl table 66=(P.extColumn ⟨53,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=66 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (66:ℕ)≠0),dite_eq_right none]
    rfl
  have at67 : packedPoint P rfl table 67=(P.extColumn ⟨54,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=67 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (67:ℕ)≠0),dite_eq_right none]
    rfl
  have at68 : packedPoint P rfl table 68=(P.extColumn ⟨55,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=68 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (68:ℕ)≠0),dite_eq_right none]
    rfl
  have at69 : packedPoint P rfl table 69=(P.extColumn ⟨56,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=69 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (69:ℕ)≠0),dite_eq_right none]
    rfl
  have at70 : packedPoint P rfl table 70=(P.extColumn ⟨57,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=70 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (70:ℕ)≠0),dite_eq_right none]
    rfl
  have at71 : packedPoint P rfl table 71=(P.extColumn ⟨58,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=71 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (71:ℕ)≠0),dite_eq_right none]
    rfl
  have at72 : packedPoint P rfl table 72=(P.extColumn ⟨59,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=72 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (72:ℕ)≠0),dite_eq_right none]
    rfl
  have at19 : packedPoint P rfl table 19=(P.extColumn ⟨6,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=19 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (19:ℕ)≠0),dite_eq_right none]
    rfl
  have at73 : packedPoint P rfl table 73=(P.extColumn ⟨60,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=73 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (73:ℕ)≠0),dite_eq_right none]
    rfl
  have at74 : packedPoint P rfl table 74=(P.extColumn ⟨61,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=74 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (74:ℕ)≠0),dite_eq_right none]
    rfl
  have at75 : packedPoint P rfl table 75=(P.extColumn ⟨62,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=75 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (75:ℕ)≠0),dite_eq_right none]
    rfl
  have at76 : packedPoint P rfl table 76=(P.extColumn ⟨63,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=76 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (76:ℕ)≠0),dite_eq_right none]
    rfl
  have at77 : packedPoint P rfl table 77=(P.extColumn ⟨64,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=77 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (77:ℕ)≠0),dite_eq_right none]
    rfl
  have at78 : packedPoint P rfl table 78=(P.extColumn ⟨65,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=78 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (78:ℕ)≠0),dite_eq_right none]
    rfl
  have at79 : packedPoint P rfl table 79=(P.extColumn ⟨66,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=79 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (79:ℕ)≠0),dite_eq_right none]
    rfl
  have at80 : packedPoint P rfl table 80=(P.extColumn ⟨67,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=80 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (80:ℕ)≠0),dite_eq_right none]
    rfl
  have at81 : packedPoint P rfl table 81=(P.extColumn ⟨68,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=81 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (81:ℕ)≠0),dite_eq_right none]
    rfl
  have at82 : packedPoint P rfl table 82=(P.extColumn ⟨69,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=82 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (82:ℕ)≠0),dite_eq_right none]
    rfl
  have at20 : packedPoint P rfl table 20=(P.extColumn ⟨7,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=20 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (20:ℕ)≠0),dite_eq_right none]
    rfl
  have at83 : packedPoint P rfl table 83=(P.extColumn ⟨70,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=83 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (83:ℕ)≠0),dite_eq_right none]
    rfl
  have at84 : packedPoint P rfl table 84=(P.extColumn ⟨71,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=84 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (84:ℕ)≠0),dite_eq_right none]
    rfl
  have at85 : packedPoint P rfl table 85=(P.extColumn ⟨72,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=85 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (85:ℕ)≠0),dite_eq_right none]
    rfl
  have at86 : packedPoint P rfl table 86=(P.extColumn ⟨73,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=86 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (86:ℕ)≠0),dite_eq_right none]
    rfl
  have at87 : packedPoint P rfl table 87=(P.extColumn ⟨74,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=87 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (87:ℕ)≠0),dite_eq_right none]
    rfl
  have at88 : packedPoint P rfl table 88=(P.extColumn ⟨75,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=88 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (88:ℕ)≠0),dite_eq_right none]
    rfl
  have at89 : packedPoint P rfl table 89=(P.extColumn ⟨76,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=89 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (89:ℕ)≠0),dite_eq_right none]
    rfl
  have at90 : packedPoint P rfl table 90=(P.extColumn ⟨77,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=90 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (90:ℕ)≠0),dite_eq_right none]
    rfl
  have at91 : packedPoint P rfl table 91=(P.extColumn ⟨78,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=91 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (91:ℕ)≠0),dite_eq_right none]
    rfl
  have at92 : packedPoint P rfl table 92=(P.extColumn ⟨79,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=92 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (92:ℕ)≠0),dite_eq_right none]
    rfl
  have at21 : packedPoint P rfl table 21=(P.extColumn ⟨8,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=21 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (21:ℕ)≠0),dite_eq_right none]
    rfl
  have at93 : packedPoint P rfl table 93=(P.extColumn ⟨80,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=93 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (93:ℕ)≠0),dite_eq_right none]
    rfl
  have at22 : packedPoint P rfl table 22=(P.extColumn ⟨9,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=22 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (22:ℕ)≠0),dite_eq_right none]
    rfl
  have at4 : packedPoint P rfl table 4=P.scalar 4 := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=4 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (4:ℕ)≠0),dite_eq_right none]
    rfl
  have at731 : packedPoint P rfl table 731=((P.originalBucket .largeOrder 2 1).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=731 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (731:ℕ)≠0),dite_eq_right none]
    rfl
  have at725 : packedPoint P rfl table 725=((P.originalBucket .highPole 2 1).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=725 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (725:ℕ)≠0),dite_eq_right none]
    rfl
  have at719 : packedPoint P rfl table 719=((P.originalBucket .remainder 2 1).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=719 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (719:ℕ)≠0),dite_eq_right none]
    rfl
  have at749 : packedPoint P rfl table 749=((P.originalBucket .largeOrder 2 2).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=749 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (749:ℕ)≠0),dite_eq_right none]
    rfl
  have at743 : packedPoint P rfl table 743=((P.originalBucket .highPole 2 2).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=743 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (743:ℕ)≠0),dite_eq_right none]
    rfl
  have at737 : packedPoint P rfl table 737=((P.originalBucket .remainder 2 2).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=737 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (737:ℕ)≠0),dite_eq_right none]
    rfl
  have at767 : packedPoint P rfl table 767=((P.originalBucket .largeOrder 2 3).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=767 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (767:ℕ)≠0),dite_eq_right none]
    rfl
  have at761 : packedPoint P rfl table 761=((P.originalBucket .highPole 2 3).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=761 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (761:ℕ)≠0),dite_eq_right none]
    rfl
  have at755 : packedPoint P rfl table 755=((P.originalBucket .remainder 2 3).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=755 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (755:ℕ)≠0),dite_eq_right none]
    rfl
  have at785 : packedPoint P rfl table 785=((P.originalBucket .largeOrder 2 4).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=785 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (785:ℕ)≠0),dite_eq_right none]
    rfl
  have at779 : packedPoint P rfl table 779=((P.originalBucket .highPole 2 4).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=779 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (779:ℕ)≠0),dite_eq_right none]
    rfl
  have at773 : packedPoint P rfl table 773=((P.originalBucket .remainder 2 4).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=773 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (773:ℕ)≠0),dite_eq_right none]
    rfl
  have at803 : packedPoint P rfl table 803=((P.originalBucket .largeOrder 2 5).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=803 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (803:ℕ)≠0),dite_eq_right none]
    rfl
  have at797 : packedPoint P rfl table 797=((P.originalBucket .highPole 2 5).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=797 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (797:ℕ)≠0),dite_eq_right none]
    rfl
  have at791 : packedPoint P rfl table 791=((P.originalBucket .remainder 2 5).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=791 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (791:ℕ)≠0),dite_eq_right none]
    rfl
  have at821 : packedPoint P rfl table 821=((P.originalBucket .largeOrder 2 6).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=821 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (821:ℕ)≠0),dite_eq_right none]
    rfl
  have at815 : packedPoint P rfl table 815=((P.originalBucket .highPole 2 6).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=815 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (815:ℕ)≠0),dite_eq_right none]
    rfl
  have at809 : packedPoint P rfl table 809=((P.originalBucket .remainder 2 6).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=809 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (809:ℕ)≠0),dite_eq_right none]
    rfl
  have at713 : packedPoint P rfl table 713=((P.originalBucket .largeOrder 2 0).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=713 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (713:ℕ)≠0),dite_eq_right none]
    rfl
  have at707 : packedPoint P rfl table 707=((P.originalBucket .highPole 2 0).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=707 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (707:ℕ)≠0),dite_eq_right none]
    rfl
  have at701 : packedPoint P rfl table 701=((P.originalBucket .remainder 2 0).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=701 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (701:ℕ)≠0),dite_eq_right none]
    rfl
  have at283 : packedPoint P rfl table 283=((P.originalBucket .largeOrder 0 1).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=283 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (283:ℕ)≠0),dite_eq_right none]
    rfl
  have at277 : packedPoint P rfl table 277=((P.originalBucket .highPole 0 1).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=277 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (277:ℕ)≠0),dite_eq_right none]
    rfl
  have at271 : packedPoint P rfl table 271=((P.originalBucket .remainder 0 1).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=271 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (271:ℕ)≠0),dite_eq_right none]
    rfl
  have at301 : packedPoint P rfl table 301=((P.originalBucket .largeOrder 0 2).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=301 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (301:ℕ)≠0),dite_eq_right none]
    rfl
  have at295 : packedPoint P rfl table 295=((P.originalBucket .highPole 0 2).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=295 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (295:ℕ)≠0),dite_eq_right none]
    rfl
  have at289 : packedPoint P rfl table 289=((P.originalBucket .remainder 0 2).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=289 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (289:ℕ)≠0),dite_eq_right none]
    rfl
  have at265 : packedPoint P rfl table 265=((P.originalBucket .largeOrder 0 0).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=265 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (265:ℕ)≠0),dite_eq_right none]
    rfl
  have at259 : packedPoint P rfl table 259=((P.originalBucket .highPole 0 0).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=259 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (259:ℕ)≠0),dite_eq_right none]
    rfl
  have at253 : packedPoint P rfl table 253=((P.originalBucket .remainder 0 0).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=253 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (253:ℕ)≠0),dite_eq_right none]
    rfl
  have at319 : packedPoint P rfl table 319=((P.originalBucket .largeOrder 0 3).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=319 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (319:ℕ)≠0),dite_eq_right none]
    rfl
  have at313 : packedPoint P rfl table 313=((P.originalBucket .highPole 0 3).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=313 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (313:ℕ)≠0),dite_eq_right none]
    rfl
  have at307 : packedPoint P rfl table 307=((P.originalBucket .remainder 0 3).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=307 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (307:ℕ)≠0),dite_eq_right none]
    rfl
  have at337 : packedPoint P rfl table 337=((P.originalBucket .largeOrder 0 4).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=337 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (337:ℕ)≠0),dite_eq_right none]
    rfl
  have at331 : packedPoint P rfl table 331=((P.originalBucket .highPole 0 4).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=331 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (331:ℕ)≠0),dite_eq_right none]
    rfl
  have at325 : packedPoint P rfl table 325=((P.originalBucket .remainder 0 4).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=325 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (325:ℕ)≠0),dite_eq_right none]
    rfl
  have at355 : packedPoint P rfl table 355=((P.originalBucket .largeOrder 0 5).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=355 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (355:ℕ)≠0),dite_eq_right none]
    rfl
  have at349 : packedPoint P rfl table 349=((P.originalBucket .highPole 0 5).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=349 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (349:ℕ)≠0),dite_eq_right none]
    rfl
  have at343 : packedPoint P rfl table 343=((P.originalBucket .remainder 0 5).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=343 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (343:ℕ)≠0),dite_eq_right none]
    rfl
  have at373 : packedPoint P rfl table 373=((P.originalBucket .largeOrder 0 6).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=373 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (373:ℕ)≠0),dite_eq_right none]
    rfl
  have at367 : packedPoint P rfl table 367=((P.originalBucket .highPole 0 6).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=367 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (367:ℕ)≠0),dite_eq_right none]
    rfl
  have at361 : packedPoint P rfl table 361=((P.originalBucket .remainder 0 6).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=361 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (361:ℕ)≠0),dite_eq_right none]
    rfl
  have at507 : packedPoint P rfl table 507=((P.originalBucket .largeOrder 1 1).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=507 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (507:ℕ)≠0),dite_eq_right none]
    rfl
  have at501 : packedPoint P rfl table 501=((P.originalBucket .highPole 1 1).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=501 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (501:ℕ)≠0),dite_eq_right none]
    rfl
  have at495 : packedPoint P rfl table 495=((P.originalBucket .remainder 1 1).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=495 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (495:ℕ)≠0),dite_eq_right none]
    rfl
  have at525 : packedPoint P rfl table 525=((P.originalBucket .largeOrder 1 2).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=525 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (525:ℕ)≠0),dite_eq_right none]
    rfl
  have at519 : packedPoint P rfl table 519=((P.originalBucket .highPole 1 2).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=519 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (519:ℕ)≠0),dite_eq_right none]
    rfl
  have at513 : packedPoint P rfl table 513=((P.originalBucket .remainder 1 2).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=513 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (513:ℕ)≠0),dite_eq_right none]
    rfl
  have at489 : packedPoint P rfl table 489=((P.originalBucket .largeOrder 1 0).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=489 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (489:ℕ)≠0),dite_eq_right none]
    rfl
  have at483 : packedPoint P rfl table 483=((P.originalBucket .highPole 1 0).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=483 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (483:ℕ)≠0),dite_eq_right none]
    rfl
  have at477 : packedPoint P rfl table 477=((P.originalBucket .remainder 1 0).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=477 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (477:ℕ)≠0),dite_eq_right none]
    rfl
  have at543 : packedPoint P rfl table 543=((P.originalBucket .largeOrder 1 3).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=543 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (543:ℕ)≠0),dite_eq_right none]
    rfl
  have at537 : packedPoint P rfl table 537=((P.originalBucket .highPole 1 3).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=537 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (537:ℕ)≠0),dite_eq_right none]
    rfl
  have at531 : packedPoint P rfl table 531=((P.originalBucket .remainder 1 3).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=531 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (531:ℕ)≠0),dite_eq_right none]
    rfl
  have at561 : packedPoint P rfl table 561=((P.originalBucket .largeOrder 1 4).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=561 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (561:ℕ)≠0),dite_eq_right none]
    rfl
  have at555 : packedPoint P rfl table 555=((P.originalBucket .highPole 1 4).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=555 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (555:ℕ)≠0),dite_eq_right none]
    rfl
  have at549 : packedPoint P rfl table 549=((P.originalBucket .remainder 1 4).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=549 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (549:ℕ)≠0),dite_eq_right none]
    rfl
  have at579 : packedPoint P rfl table 579=((P.originalBucket .largeOrder 1 5).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=579 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (579:ℕ)≠0),dite_eq_right none]
    rfl
  have at573 : packedPoint P rfl table 573=((P.originalBucket .highPole 1 5).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=573 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (573:ℕ)≠0),dite_eq_right none]
    rfl
  have at567 : packedPoint P rfl table 567=((P.originalBucket .remainder 1 5).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=567 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (567:ℕ)≠0),dite_eq_right none]
    rfl
  have at597 : packedPoint P rfl table 597=((P.originalBucket .largeOrder 1 6).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=597 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (597:ℕ)≠0),dite_eq_right none]
    rfl
  have at591 : packedPoint P rfl table 591=((P.originalBucket .highPole 1 6).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=591 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (591:ℕ)≠0),dite_eq_right none]
    rfl
  have at585 : packedPoint P rfl table 585=((P.originalBucket .remainder 1 6).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=585 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (585:ℕ)≠0),dite_eq_right none]
    rfl
  have at106 : packedPoint P rfl table 106=((P.exteriorBucket .largeOrder 0).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=106 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (106:ℕ)≠0),dite_eq_right none]
    rfl
  have at124 : packedPoint P rfl table 124=((P.exteriorBucket .largeOrder 1).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=124 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (124:ℕ)≠0),dite_eq_right none]
    rfl
  have at142 : packedPoint P rfl table 142=((P.exteriorBucket .largeOrder 2).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=142 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (142:ℕ)≠0),dite_eq_right none]
    rfl
  have at100 : packedPoint P rfl table 100=((P.exteriorBucket .highPole 0).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=100 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (100:ℕ)≠0),dite_eq_right none]
    rfl
  have at118 : packedPoint P rfl table 118=((P.exteriorBucket .highPole 1).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=118 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (118:ℕ)≠0),dite_eq_right none]
    rfl
  have at136 : packedPoint P rfl table 136=((P.exteriorBucket .highPole 2).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=136 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (136:ℕ)≠0),dite_eq_right none]
    rfl
  have at94 : packedPoint P rfl table 94=((P.exteriorBucket .remainder 0).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=94 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (94:ℕ)≠0),dite_eq_right none]
    rfl
  have at112 : packedPoint P rfl table 112=((P.exteriorBucket .remainder 1).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=112 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (112:ℕ)≠0),dite_eq_right none]
    rfl
  have at130 : packedPoint P rfl table 130=((P.exteriorBucket .remainder 2).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=130 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (130:ℕ)≠0),dite_eq_right none]
    rfl
  simp only [at630,at631,at640,at641,at642,at643,at644,at645,at646,at647,at648,at649,at632,at650,at651,at652,at653,at654,at655,at656,at657,at658,at659,at633,at660,at661,at662,at663,at664,at665,at666,at667,at668,at669,at634,at670,at671,at672,at673,at674,at675,at676,at677,at678,at679,at635,at680,at681,at682,at683,at684,at685,at686,at687,at688,at689,at636,at690,at691,at692,at693,at694,at695,at696,at697,at698,at699,at637,at638,at639,at184,at185,at194,at195,at196,at197,at198,at199,at200,at201,at202,at203,at186,at204,at205,at206,at207,at208,at209,at210,at211,at212,at213,at187,at214,at215,at216,at217,at218,at219,at220,at221,at222,at223,at188,at224,at225,at226,at227,at228,at229,at230,at231,at232,at233,at189,at234,at235,at236,at237,at238,at239,at240,at241,at242,at243,at190,at244,at245,at246,at247,at248,at249,at250,at251,at191,at192,at193,at404,at405,at414,at415,at416,at417,at418,at419,at420,at421,at422,at423,at406,at424,at425,at426,at427,at428,at429,at430,at431,at432,at433,at407,at434,at435,at436,at437,at438,at439,at440,at441,at442,at443,at408,at444,at445,at446,at447,at448,at449,at450,at451,at452,at453,at409,at454,at455,at456,at457,at458,at459,at460,at461,at462,at463,at410,at464,at465,at466,at467,at468,at469,at470,at471,at472,at473,at411,at474,at475,at412,at413,at13,at14,at23,at24,at25,at26,at27,at28,at29,at30,at31,at32,at15,at33,at34,at35,at36,at37,at38,at39,at40,at41,at42,at16,at43,at44,at45,at46,at47,at48,at49,at50,at51,at52,at17,at53,at54,at55,at56,at57,at58,at59,at60,at61,at62,at18,at63,at64,at65,at66,at67,at68,at69,at70,at71,at72,at19,at73,at74,at75,at76,at77,at78,at79,at80,at81,at82,at20,at83,at84,at85,at86,at87,at88,at89,at90,at91,at92,at21,at93,at22,at4,at731,at725,at719,at749,at743,at737,at767,at761,at755,at785,at779,at773,at803,at797,at791,at821,at815,at809,at713,at707,at701,at283,at277,at271,at301,at295,at289,at265,at259,at253,at319,at313,at307,at337,at331,at325,at355,at349,at343,at373,at367,at361,at507,at501,at495,at525,at519,at513,at489,at483,at477,at543,at537,at531,at561,at555,at549,at579,at573,at567,at597,at591,at585,at106,at124,at142,at100,at118,at136,at94,at112,at130]
  simp only [packedExcess,packedOriginalCost,packedOriginalCount,packedExteriorFold,packedOriginalFold,
    packedPoleLeading,packedPoleR,packedPoleEven,packedEligibleHigh] at budget
  rw [sumOriginalKinds P (fun _ => 16)] at budget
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
  try simp only [sum_fin3,sum_fin7,sum_fin32,sum_fin66,finiteSum68,finiteSum70,finiteSum72,finiteSum81] at budget
  try simp only [knownExt0leading,knownExt0middle,knownExt0order,knownExt1leading,knownExt1middle,knownExt1order,knownExt2leading,knownExt2middle,knownExt2order,knownExt3leading,knownExt3middle,knownExt3order,knownExt4leading,knownExt4middle,knownExt4order,knownExt5leading,knownExt5middle,knownExt5order,knownExt6leading,knownExt6middle,knownExt6order,knownExt7leading,knownExt7middle,knownExt7order,knownExt8leading,knownExt8middle,knownExt8order,knownExt9leading,knownExt9middle,knownExt9order,knownExt10leading,knownExt10middle,knownExt10order,knownExt11leading,knownExt11middle,knownExt11order,knownExt12leading,knownExt12middle,knownExt12order,knownExt13leading,knownExt13middle,knownExt13order,knownExt14leading,knownExt14middle,knownExt14order,knownExt15leading,knownExt15middle,knownExt15order,knownExt16leading,knownExt16middle,knownExt16order,knownExt17leading,knownExt17middle,knownExt17order,knownExt18leading,knownExt18middle,knownExt18order,knownExt19leading,knownExt19middle,knownExt19order,knownExt20leading,knownExt20middle,knownExt20order,knownExt21leading,knownExt21middle,knownExt21order,knownExt22leading,knownExt22middle,knownExt22order,knownExt23leading,knownExt23middle,knownExt23order,knownExt24leading,knownExt24middle,knownExt24order,knownExt25leading,knownExt25middle,knownExt25order,knownExt26leading,knownExt26middle,knownExt26order,knownExt27leading,knownExt27middle,knownExt27order,knownExt28leading,knownExt28middle,knownExt28order,knownExt29leading,knownExt29middle,knownExt29order,knownExt30leading,knownExt30middle,knownExt30order,knownExt31leading,knownExt31middle,knownExt31order,knownExt32leading,knownExt32middle,knownExt32order,knownExt33leading,knownExt33middle,knownExt33order,knownExt34leading,knownExt34middle,knownExt34order,knownExt35leading,knownExt35middle,knownExt35order,knownExt36leading,knownExt36middle,knownExt36order,knownExt37leading,knownExt37middle,knownExt37order,knownExt38leading,knownExt38middle,knownExt38order,knownExt39leading,knownExt39middle,knownExt39order,knownExt40leading,knownExt40middle,knownExt40order,knownExt41leading,knownExt41middle,knownExt41order,knownExt42leading,knownExt42middle,knownExt42order,knownExt43leading,knownExt43middle,knownExt43order,knownExt44leading,knownExt44middle,knownExt44order,knownExt45leading,knownExt45middle,knownExt45order,knownExt46leading,knownExt46middle,knownExt46order,knownExt47leading,knownExt47middle,knownExt47order,knownExt48leading,knownExt48middle,knownExt48order,knownExt49leading,knownExt49middle,knownExt49order,knownExt50leading,knownExt50middle,knownExt50order,knownExt51leading,knownExt51middle,knownExt51order,knownExt52leading,knownExt52middle,knownExt52order,knownExt53leading,knownExt53middle,knownExt53order,knownExt54leading,knownExt54middle,knownExt54order,knownExt55leading,knownExt55middle,knownExt55order,knownExt56leading,knownExt56middle,knownExt56order,knownExt57leading,knownExt57middle,knownExt57order,knownExt58leading,knownExt58middle,knownExt58order,knownExt59leading,knownExt59middle,knownExt59order,knownExt60leading,knownExt60middle,knownExt60order,knownExt61leading,knownExt61middle,knownExt61order,knownExt62leading,knownExt62middle,knownExt62order,knownExt63leading,knownExt63middle,knownExt63order,knownExt64leading,knownExt64middle,knownExt64order,knownExt65leading,knownExt65middle,knownExt65order,knownExt66leading,knownExt66middle,knownExt66order,knownExt67leading,knownExt67middle,knownExt67order,knownExt68leading,knownExt68middle,knownExt68order,knownExt69leading,knownExt69middle,knownExt69order,knownExt70leading,knownExt70middle,knownExt70order,knownExt71leading,knownExt71middle,knownExt71order,knownExt72leading,knownExt72middle,knownExt72order,knownExt73leading,knownExt73middle,knownExt73order,knownExt74leading,knownExt74middle,knownExt74order,knownExt75leading,knownExt75middle,knownExt75order,knownExt76leading,knownExt76middle,knownExt76order,knownExt77leading,knownExt77middle,knownExt77order,knownExt78leading,knownExt78middle,knownExt78order,knownExt79leading,knownExt79middle,knownExt79order,knownExt80leading,knownExt80middle,knownExt80order,knownH0leading,knownH0middle,knownH0order,knownH1leading,knownH1middle,knownH1order,knownH2leading,knownH2middle,knownH2order,knownH3leading,knownH3middle,knownH3order,knownH4leading,knownH4middle,knownH4order,knownH5leading,knownH5middle,knownH5order,knownH6leading,knownH6middle,knownH6order,knownH7leading,knownH7middle,knownH7order,knownH8leading,knownH8middle,knownH8order,knownH9leading,knownH9middle,knownH9order,knownH10leading,knownH10middle,knownH10order,knownH11leading,knownH11middle,knownH11order,knownH12leading,knownH12middle,knownH12order,knownH13leading,knownH13middle,knownH13order,knownH14leading,knownH14middle,knownH14order,knownH15leading,knownH15middle,knownH15order,knownH16leading,knownH16middle,knownH16order,knownH17leading,knownH17middle,knownH17order,knownH18leading,knownH18middle,knownH18order,knownH19leading,knownH19middle,knownH19order,knownH20leading,knownH20middle,knownH20order,knownH21leading,knownH21middle,knownH21order,knownH22leading,knownH22middle,knownH22order,knownH23leading,knownH23middle,knownH23order,knownH24leading,knownH24middle,knownH24order,knownH25leading,knownH25middle,knownH25order,knownH26leading,knownH26middle,knownH26order,knownH27leading,knownH27middle,knownH27order,knownH28leading,knownH28middle,knownH28order,knownH29leading,knownH29middle,knownH29order,knownH30leading,knownH30middle,knownH30order,knownH31leading,knownH31middle,knownH31order,knownH32leading,knownH32middle,knownH32order,knownH33leading,knownH33middle,knownH33order,knownH34leading,knownH34middle,knownH34order,knownH35leading,knownH35middle,knownH35order,knownH36leading,knownH36middle,knownH36order,knownH37leading,knownH37middle,knownH37order,knownH38leading,knownH38middle,knownH38order,knownH39leading,knownH39middle,knownH39order,knownH40leading,knownH40middle,knownH40order,knownH41leading,knownH41middle,knownH41order,knownH42leading,knownH42middle,knownH42order,knownH43leading,knownH43middle,knownH43order,knownH44leading,knownH44middle,knownH44order,knownH45leading,knownH45middle,knownH45order,knownH46leading,knownH46middle,knownH46order,knownH47leading,knownH47middle,knownH47order,knownH48leading,knownH48middle,knownH48order,knownH49leading,knownH49middle,knownH49order,knownH50leading,knownH50middle,knownH50order,knownH51leading,knownH51middle,knownH51order,knownH52leading,knownH52middle,knownH52order,knownH53leading,knownH53middle,knownH53order,knownH54leading,knownH54middle,knownH54order,knownH55leading,knownH55middle,knownH55order,knownH56leading,knownH56middle,knownH56order,knownH57leading,knownH57middle,knownH57order,knownH58leading,knownH58middle,knownH58order,knownH59leading,knownH59middle,knownH59order,knownH60leading,knownH60middle,knownH60order,knownH61leading,knownH61middle,knownH61order,knownH62leading,knownH62middle,knownH62order,knownH63leading,knownH63middle,knownH63order,knownH64leading,knownH64middle,knownH64order,knownH65leading,knownH65middle,knownH65order,knownH66leading,knownH66middle,knownH66order,knownH67leading,knownH67middle,knownH67order,knownT0leading,knownT0middle,knownT0order,knownT1leading,knownT1middle,knownT1order,knownT2leading,knownT2middle,knownT2order,knownT3leading,knownT3middle,knownT3order,knownT4leading,knownT4middle,knownT4order,knownT5leading,knownT5middle,knownT5order,knownT6leading,knownT6middle,knownT6order,knownT7leading,knownT7middle,knownT7order,knownT8leading,knownT8middle,knownT8order,knownT9leading,knownT9middle,knownT9order,knownT10leading,knownT10middle,knownT10order,knownT11leading,knownT11middle,knownT11order,knownT12leading,knownT12middle,knownT12order,knownT13leading,knownT13middle,knownT13order,knownT14leading,knownT14middle,knownT14order,knownT15leading,knownT15middle,knownT15order,knownT16leading,knownT16middle,knownT16order,knownT17leading,knownT17middle,knownT17order,knownT18leading,knownT18middle,knownT18order,knownT19leading,knownT19middle,knownT19order,knownT20leading,knownT20middle,knownT20order,knownT21leading,knownT21middle,knownT21order,knownT22leading,knownT22middle,knownT22order,knownT23leading,knownT23middle,knownT23order,knownT24leading,knownT24middle,knownT24order,knownT25leading,knownT25middle,knownT25order,knownT26leading,knownT26middle,knownT26order,knownT27leading,knownT27middle,knownT27order,knownT28leading,knownT28middle,knownT28order,knownT29leading,knownT29middle,knownT29order,knownT30leading,knownT30middle,knownT30order,knownT31leading,knownT31middle,knownT31order,knownT32leading,knownT32middle,knownT32order,knownT33leading,knownT33middle,knownT33order,knownT34leading,knownT34middle,knownT34order,knownT35leading,knownT35middle,knownT35order,knownT36leading,knownT36middle,knownT36order,knownT37leading,knownT37middle,knownT37order,knownT38leading,knownT38middle,knownT38order,knownT39leading,knownT39middle,knownT39order,knownT40leading,knownT40middle,knownT40order,knownT41leading,knownT41middle,knownT41order,knownT42leading,knownT42middle,knownT42order,knownT43leading,knownT43middle,knownT43order,knownT44leading,knownT44middle,knownT44order,knownT45leading,knownT45middle,knownT45order,knownT46leading,knownT46middle,knownT46order,knownT47leading,knownT47middle,knownT47order,knownT48leading,knownT48middle,knownT48order,knownT49leading,knownT49middle,knownT49order,knownT50leading,knownT50middle,knownT50order,knownT51leading,knownT51middle,knownT51order,knownT52leading,knownT52middle,knownT52order,knownT53leading,knownT53middle,knownT53order,knownT54leading,knownT54middle,knownT54order,knownT55leading,knownT55middle,knownT55order,knownT56leading,knownT56middle,knownT56order,knownT57leading,knownT57middle,knownT57order,knownT58leading,knownT58middle,knownT58order,knownT59leading,knownT59middle,knownT59order,knownT60leading,knownT60middle,knownT60order,knownT61leading,knownT61middle,knownT61order,knownT62leading,knownT62middle,knownT62order,knownT63leading,knownT63middle,knownT63order,knownT64leading,knownT64middle,knownT64order,knownT65leading,knownT65middle,knownT65order,knownT66leading,knownT66middle,knownT66order,knownT67leading,knownT67middle,knownT67order,knownT68leading,knownT68middle,knownT68order,knownT69leading,knownT69middle,knownT69order,knownT70leading,knownT70middle,knownT70order,knownT71leading,knownT71middle,knownT71order,knownB0leading,knownB0middle,knownB0order,knownB1leading,knownB1middle,knownB1order,knownB2leading,knownB2middle,knownB2order,knownB3leading,knownB3middle,knownB3order,knownB4leading,knownB4middle,knownB4order,knownB5leading,knownB5middle,knownB5order,knownB6leading,knownB6middle,knownB6order,knownB7leading,knownB7middle,knownB7order,knownB8leading,knownB8middle,knownB8order,knownB9leading,knownB9middle,knownB9order,knownB10leading,knownB10middle,knownB10order,knownB11leading,knownB11middle,knownB11order,knownB12leading,knownB12middle,knownB12order,knownB13leading,knownB13middle,knownB13order,knownB14leading,knownB14middle,knownB14order,knownB15leading,knownB15middle,knownB15order,knownB16leading,knownB16middle,knownB16order,knownB17leading,knownB17middle,knownB17order,knownB18leading,knownB18middle,knownB18order,knownB19leading,knownB19middle,knownB19order,knownB20leading,knownB20middle,knownB20order,knownB21leading,knownB21middle,knownB21order,knownB22leading,knownB22middle,knownB22order,knownB23leading,knownB23middle,knownB23order,knownB24leading,knownB24middle,knownB24order,knownB25leading,knownB25middle,knownB25order,knownB26leading,knownB26middle,knownB26order,knownB27leading,knownB27middle,knownB27order,knownB28leading,knownB28middle,knownB28order,knownB29leading,knownB29middle,knownB29order,knownB30leading,knownB30middle,knownB30order,knownB31leading,knownB31middle,knownB31order,knownB32leading,knownB32middle,knownB32order,knownB33leading,knownB33middle,knownB33order,knownB34leading,knownB34middle,knownB34order,knownB35leading,knownB35middle,knownB35order,knownB36leading,knownB36middle,knownB36order,knownB37leading,knownB37middle,knownB37order,knownB38leading,knownB38middle,knownB38order,knownB39leading,knownB39middle,knownB39order,knownB40leading,knownB40middle,knownB40order,knownB41leading,knownB41middle,knownB41order,knownB42leading,knownB42middle,knownB42order,knownB43leading,knownB43middle,knownB43order,knownB44leading,knownB44middle,knownB44order,knownB45leading,knownB45middle,knownB45order,knownB46leading,knownB46middle,knownB46order,knownB47leading,knownB47middle,knownB47order,knownB48leading,knownB48middle,knownB48order,knownB49leading,knownB49middle,knownB49order,knownB50leading,knownB50middle,knownB50order,knownB51leading,knownB51middle,knownB51order,knownB52leading,knownB52middle,knownB52order,knownB53leading,knownB53middle,knownB53order,knownB54leading,knownB54middle,knownB54order,knownB55leading,knownB55middle,knownB55order,knownB56leading,knownB56middle,knownB56order,knownB57leading,knownB57middle,knownB57order,knownB58leading,knownB58middle,knownB58order,knownB59leading,knownB59middle,knownB59order,knownB60leading,knownB60middle,knownB60order,knownB61leading,knownB61middle,knownB61order,knownB62leading,knownB62middle,knownB62order,knownB63leading,knownB63middle,knownB63order,knownB64leading,knownB64middle,knownB64order,knownB65leading,knownB65middle,knownB65order,knownB66leading,knownB66middle,knownB66order,knownB67leading,knownB67middle,knownB67order,knownB68leading,knownB68middle,knownB68order,knownB69leading,knownB69middle,knownB69order] at budget
  try simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at budget
  try simp only [Fin.succ,Fin.val_zero,Nat.reduceAdd] at budget
  try simp only [knownExt0leading,knownExt0middle,knownExt0order,knownExt1leading,knownExt1middle,knownExt1order,knownExt2leading,knownExt2middle,knownExt2order,knownExt3leading,knownExt3middle,knownExt3order,knownExt4leading,knownExt4middle,knownExt4order,knownExt5leading,knownExt5middle,knownExt5order,knownExt6leading,knownExt6middle,knownExt6order,knownExt7leading,knownExt7middle,knownExt7order,knownExt8leading,knownExt8middle,knownExt8order,knownExt9leading,knownExt9middle,knownExt9order,knownExt10leading,knownExt10middle,knownExt10order,knownExt11leading,knownExt11middle,knownExt11order,knownExt12leading,knownExt12middle,knownExt12order,knownExt13leading,knownExt13middle,knownExt13order,knownExt14leading,knownExt14middle,knownExt14order,knownExt15leading,knownExt15middle,knownExt15order,knownExt16leading,knownExt16middle,knownExt16order,knownExt17leading,knownExt17middle,knownExt17order,knownExt18leading,knownExt18middle,knownExt18order,knownExt19leading,knownExt19middle,knownExt19order,knownExt20leading,knownExt20middle,knownExt20order,knownExt21leading,knownExt21middle,knownExt21order,knownExt22leading,knownExt22middle,knownExt22order,knownExt23leading,knownExt23middle,knownExt23order,knownExt24leading,knownExt24middle,knownExt24order,knownExt25leading,knownExt25middle,knownExt25order,knownExt26leading,knownExt26middle,knownExt26order,knownExt27leading,knownExt27middle,knownExt27order,knownExt28leading,knownExt28middle,knownExt28order,knownExt29leading,knownExt29middle,knownExt29order,knownExt30leading,knownExt30middle,knownExt30order,knownExt31leading,knownExt31middle,knownExt31order,knownExt32leading,knownExt32middle,knownExt32order,knownExt33leading,knownExt33middle,knownExt33order,knownExt34leading,knownExt34middle,knownExt34order,knownExt35leading,knownExt35middle,knownExt35order,knownExt36leading,knownExt36middle,knownExt36order,knownExt37leading,knownExt37middle,knownExt37order,knownExt38leading,knownExt38middle,knownExt38order,knownExt39leading,knownExt39middle,knownExt39order,knownExt40leading,knownExt40middle,knownExt40order,knownExt41leading,knownExt41middle,knownExt41order,knownExt42leading,knownExt42middle,knownExt42order,knownExt43leading,knownExt43middle,knownExt43order,knownExt44leading,knownExt44middle,knownExt44order,knownExt45leading,knownExt45middle,knownExt45order,knownExt46leading,knownExt46middle,knownExt46order,knownExt47leading,knownExt47middle,knownExt47order,knownExt48leading,knownExt48middle,knownExt48order,knownExt49leading,knownExt49middle,knownExt49order,knownExt50leading,knownExt50middle,knownExt50order,knownExt51leading,knownExt51middle,knownExt51order,knownExt52leading,knownExt52middle,knownExt52order,knownExt53leading,knownExt53middle,knownExt53order,knownExt54leading,knownExt54middle,knownExt54order,knownExt55leading,knownExt55middle,knownExt55order,knownExt56leading,knownExt56middle,knownExt56order,knownExt57leading,knownExt57middle,knownExt57order,knownExt58leading,knownExt58middle,knownExt58order,knownExt59leading,knownExt59middle,knownExt59order,knownExt60leading,knownExt60middle,knownExt60order,knownExt61leading,knownExt61middle,knownExt61order,knownExt62leading,knownExt62middle,knownExt62order,knownExt63leading,knownExt63middle,knownExt63order,knownExt64leading,knownExt64middle,knownExt64order,knownExt65leading,knownExt65middle,knownExt65order,knownExt66leading,knownExt66middle,knownExt66order,knownExt67leading,knownExt67middle,knownExt67order,knownExt68leading,knownExt68middle,knownExt68order,knownExt69leading,knownExt69middle,knownExt69order,knownExt70leading,knownExt70middle,knownExt70order,knownExt71leading,knownExt71middle,knownExt71order,knownExt72leading,knownExt72middle,knownExt72order,knownExt73leading,knownExt73middle,knownExt73order,knownExt74leading,knownExt74middle,knownExt74order,knownExt75leading,knownExt75middle,knownExt75order,knownExt76leading,knownExt76middle,knownExt76order,knownExt77leading,knownExt77middle,knownExt77order,knownExt78leading,knownExt78middle,knownExt78order,knownExt79leading,knownExt79middle,knownExt79order,knownExt80leading,knownExt80middle,knownExt80order,knownH0leading,knownH0middle,knownH0order,knownH1leading,knownH1middle,knownH1order,knownH2leading,knownH2middle,knownH2order,knownH3leading,knownH3middle,knownH3order,knownH4leading,knownH4middle,knownH4order,knownH5leading,knownH5middle,knownH5order,knownH6leading,knownH6middle,knownH6order,knownH7leading,knownH7middle,knownH7order,knownH8leading,knownH8middle,knownH8order,knownH9leading,knownH9middle,knownH9order,knownH10leading,knownH10middle,knownH10order,knownH11leading,knownH11middle,knownH11order,knownH12leading,knownH12middle,knownH12order,knownH13leading,knownH13middle,knownH13order,knownH14leading,knownH14middle,knownH14order,knownH15leading,knownH15middle,knownH15order,knownH16leading,knownH16middle,knownH16order,knownH17leading,knownH17middle,knownH17order,knownH18leading,knownH18middle,knownH18order,knownH19leading,knownH19middle,knownH19order,knownH20leading,knownH20middle,knownH20order,knownH21leading,knownH21middle,knownH21order,knownH22leading,knownH22middle,knownH22order,knownH23leading,knownH23middle,knownH23order,knownH24leading,knownH24middle,knownH24order,knownH25leading,knownH25middle,knownH25order,knownH26leading,knownH26middle,knownH26order,knownH27leading,knownH27middle,knownH27order,knownH28leading,knownH28middle,knownH28order,knownH29leading,knownH29middle,knownH29order,knownH30leading,knownH30middle,knownH30order,knownH31leading,knownH31middle,knownH31order,knownH32leading,knownH32middle,knownH32order,knownH33leading,knownH33middle,knownH33order,knownH34leading,knownH34middle,knownH34order,knownH35leading,knownH35middle,knownH35order,knownH36leading,knownH36middle,knownH36order,knownH37leading,knownH37middle,knownH37order,knownH38leading,knownH38middle,knownH38order,knownH39leading,knownH39middle,knownH39order,knownH40leading,knownH40middle,knownH40order,knownH41leading,knownH41middle,knownH41order,knownH42leading,knownH42middle,knownH42order,knownH43leading,knownH43middle,knownH43order,knownH44leading,knownH44middle,knownH44order,knownH45leading,knownH45middle,knownH45order,knownH46leading,knownH46middle,knownH46order,knownH47leading,knownH47middle,knownH47order,knownH48leading,knownH48middle,knownH48order,knownH49leading,knownH49middle,knownH49order,knownH50leading,knownH50middle,knownH50order,knownH51leading,knownH51middle,knownH51order,knownH52leading,knownH52middle,knownH52order,knownH53leading,knownH53middle,knownH53order,knownH54leading,knownH54middle,knownH54order,knownH55leading,knownH55middle,knownH55order,knownH56leading,knownH56middle,knownH56order,knownH57leading,knownH57middle,knownH57order,knownH58leading,knownH58middle,knownH58order,knownH59leading,knownH59middle,knownH59order,knownH60leading,knownH60middle,knownH60order,knownH61leading,knownH61middle,knownH61order,knownH62leading,knownH62middle,knownH62order,knownH63leading,knownH63middle,knownH63order,knownH64leading,knownH64middle,knownH64order,knownH65leading,knownH65middle,knownH65order,knownH66leading,knownH66middle,knownH66order,knownH67leading,knownH67middle,knownH67order,knownT0leading,knownT0middle,knownT0order,knownT1leading,knownT1middle,knownT1order,knownT2leading,knownT2middle,knownT2order,knownT3leading,knownT3middle,knownT3order,knownT4leading,knownT4middle,knownT4order,knownT5leading,knownT5middle,knownT5order,knownT6leading,knownT6middle,knownT6order,knownT7leading,knownT7middle,knownT7order,knownT8leading,knownT8middle,knownT8order,knownT9leading,knownT9middle,knownT9order,knownT10leading,knownT10middle,knownT10order,knownT11leading,knownT11middle,knownT11order,knownT12leading,knownT12middle,knownT12order,knownT13leading,knownT13middle,knownT13order,knownT14leading,knownT14middle,knownT14order,knownT15leading,knownT15middle,knownT15order,knownT16leading,knownT16middle,knownT16order,knownT17leading,knownT17middle,knownT17order,knownT18leading,knownT18middle,knownT18order,knownT19leading,knownT19middle,knownT19order,knownT20leading,knownT20middle,knownT20order,knownT21leading,knownT21middle,knownT21order,knownT22leading,knownT22middle,knownT22order,knownT23leading,knownT23middle,knownT23order,knownT24leading,knownT24middle,knownT24order,knownT25leading,knownT25middle,knownT25order,knownT26leading,knownT26middle,knownT26order,knownT27leading,knownT27middle,knownT27order,knownT28leading,knownT28middle,knownT28order,knownT29leading,knownT29middle,knownT29order,knownT30leading,knownT30middle,knownT30order,knownT31leading,knownT31middle,knownT31order,knownT32leading,knownT32middle,knownT32order,knownT33leading,knownT33middle,knownT33order,knownT34leading,knownT34middle,knownT34order,knownT35leading,knownT35middle,knownT35order,knownT36leading,knownT36middle,knownT36order,knownT37leading,knownT37middle,knownT37order,knownT38leading,knownT38middle,knownT38order,knownT39leading,knownT39middle,knownT39order,knownT40leading,knownT40middle,knownT40order,knownT41leading,knownT41middle,knownT41order,knownT42leading,knownT42middle,knownT42order,knownT43leading,knownT43middle,knownT43order,knownT44leading,knownT44middle,knownT44order,knownT45leading,knownT45middle,knownT45order,knownT46leading,knownT46middle,knownT46order,knownT47leading,knownT47middle,knownT47order,knownT48leading,knownT48middle,knownT48order,knownT49leading,knownT49middle,knownT49order,knownT50leading,knownT50middle,knownT50order,knownT51leading,knownT51middle,knownT51order,knownT52leading,knownT52middle,knownT52order,knownT53leading,knownT53middle,knownT53order,knownT54leading,knownT54middle,knownT54order,knownT55leading,knownT55middle,knownT55order,knownT56leading,knownT56middle,knownT56order,knownT57leading,knownT57middle,knownT57order,knownT58leading,knownT58middle,knownT58order,knownT59leading,knownT59middle,knownT59order,knownT60leading,knownT60middle,knownT60order,knownT61leading,knownT61middle,knownT61order,knownT62leading,knownT62middle,knownT62order,knownT63leading,knownT63middle,knownT63order,knownT64leading,knownT64middle,knownT64order,knownT65leading,knownT65middle,knownT65order,knownT66leading,knownT66middle,knownT66order,knownT67leading,knownT67middle,knownT67order,knownT68leading,knownT68middle,knownT68order,knownT69leading,knownT69middle,knownT69order,knownT70leading,knownT70middle,knownT70order,knownT71leading,knownT71middle,knownT71order,knownB0leading,knownB0middle,knownB0order,knownB1leading,knownB1middle,knownB1order,knownB2leading,knownB2middle,knownB2order,knownB3leading,knownB3middle,knownB3order,knownB4leading,knownB4middle,knownB4order,knownB5leading,knownB5middle,knownB5order,knownB6leading,knownB6middle,knownB6order,knownB7leading,knownB7middle,knownB7order,knownB8leading,knownB8middle,knownB8order,knownB9leading,knownB9middle,knownB9order,knownB10leading,knownB10middle,knownB10order,knownB11leading,knownB11middle,knownB11order,knownB12leading,knownB12middle,knownB12order,knownB13leading,knownB13middle,knownB13order,knownB14leading,knownB14middle,knownB14order,knownB15leading,knownB15middle,knownB15order,knownB16leading,knownB16middle,knownB16order,knownB17leading,knownB17middle,knownB17order,knownB18leading,knownB18middle,knownB18order,knownB19leading,knownB19middle,knownB19order,knownB20leading,knownB20middle,knownB20order,knownB21leading,knownB21middle,knownB21order,knownB22leading,knownB22middle,knownB22order,knownB23leading,knownB23middle,knownB23order,knownB24leading,knownB24middle,knownB24order,knownB25leading,knownB25middle,knownB25order,knownB26leading,knownB26middle,knownB26order,knownB27leading,knownB27middle,knownB27order,knownB28leading,knownB28middle,knownB28order,knownB29leading,knownB29middle,knownB29order,knownB30leading,knownB30middle,knownB30order,knownB31leading,knownB31middle,knownB31order,knownB32leading,knownB32middle,knownB32order,knownB33leading,knownB33middle,knownB33order,knownB34leading,knownB34middle,knownB34order,knownB35leading,knownB35middle,knownB35order,knownB36leading,knownB36middle,knownB36order,knownB37leading,knownB37middle,knownB37order,knownB38leading,knownB38middle,knownB38order,knownB39leading,knownB39middle,knownB39order,knownB40leading,knownB40middle,knownB40order,knownB41leading,knownB41middle,knownB41order,knownB42leading,knownB42middle,knownB42order,knownB43leading,knownB43middle,knownB43order,knownB44leading,knownB44middle,knownB44order,knownB45leading,knownB45middle,knownB45order,knownB46leading,knownB46middle,knownB46order,knownB47leading,knownB47middle,knownB47order,knownB48leading,knownB48middle,knownB48order,knownB49leading,knownB49middle,knownB49order,knownB50leading,knownB50middle,knownB50order,knownB51leading,knownB51middle,knownB51order,knownB52leading,knownB52middle,knownB52order,knownB53leading,knownB53middle,knownB53order,knownB54leading,knownB54middle,knownB54order,knownB55leading,knownB55middle,knownB55order,knownB56leading,knownB56middle,knownB56order,knownB57leading,knownB57middle,knownB57order,knownB58leading,knownB58middle,knownB58order,knownB59leading,knownB59middle,knownB59order,knownB60leading,knownB60middle,knownB60order,knownB61leading,knownB61middle,knownB61order,knownB62leading,knownB62middle,knownB62order,knownB63leading,knownB63middle,knownB63order,knownB64leading,knownB64middle,knownB64order,knownB65leading,knownB65middle,knownB65order,knownB66leading,knownB66middle,knownB66order,knownB67leading,knownB67middle,knownB67order,knownB68leading,knownB68middle,knownB68order,knownB69leading,knownB69middle,knownB69order] at budget
  try simp only [ordinalExt,ordinalH,ordinalT,ordinalB] at budget
  norm_num [AggregateWeights.measure,nodeShift,PositiveLedger.evenOrder,positiveRootBucketAt] at budget
  push_cast at budget
  linarith only [budget]
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint3

end Merged_BetaKernelPositiveModel3Wide223
