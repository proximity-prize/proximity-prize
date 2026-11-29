import ProximityPrize.SubmissionBinaryLower.BetaKernelPositiveModel1WideDefinitions
set_option Elab.async false

-- merged module BetaKernelPositiveModel1Wide107
section Merged_BetaKernelPositiveModel1Wide107
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint1
open BetaKernelPositiveModel1Rows
open scoped Classical BigOperators
set_option maxHeartbeats 8500000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

private theorem semanticWide107 (x : ℕ→ℚ) (one : x 0=1) (h : (((((1 : ℚ) / (4 : ℚ)) * (x 55)) + ((-1 : ℚ) * (x 56)) + (((1 : ℚ) / (4 : ℚ)) * (x 73)) + ((-1 : ℚ) * (x 74)) + (((1 : ℚ) / (4 : ℚ)) * (x 91)) + ((-1 : ℚ) * (x 92)) + (((1 : ℚ) / (4 : ℚ)) * (x 171)) + ((-1 : ℚ) * (x 170)) + (((1 : ℚ) / (4 : ℚ)) * (x 189)) + ((-1 : ℚ) * (x 188)) + (((1 : ℚ) / (4 : ℚ)) * (x 207)) + ((-1 : ℚ) * (x 206)) + (((1 : ℚ) / (4 : ℚ)) * (x 225)) + ((-1 : ℚ) * (x 224)) + (((1 : ℚ) / (4 : ℚ)) * (x 243)) + ((-1 : ℚ) * (x 242)) + (((1 : ℚ) / (4 : ℚ)) * (x 261)) + ((-1 : ℚ) * (x 260)) + (((1 : ℚ) / (4 : ℚ)) * (x 279)) + ((-1 : ℚ) * (x 278)) + (((1 : ℚ) / (4 : ℚ)) * (x 353)) + ((-1 : ℚ) * (x 352)) + (((1 : ℚ) / (4 : ℚ)) * (x 371)) + ((-1 : ℚ) * (x 370)) + (((1 : ℚ) / (4 : ℚ)) * (x 389)) + ((-1 : ℚ) * (x 388)) + (((1 : ℚ) / (4 : ℚ)) * (x 407)) + ((-1 : ℚ) * (x 406)) + (((1 : ℚ) / (4 : ℚ)) * (x 425)) + ((-1 : ℚ) * (x 424)) + (((1 : ℚ) / (4 : ℚ)) * (x 443)) + ((-1 : ℚ) * (x 442)) + (((1 : ℚ) / (4 : ℚ)) * (x 461)) + ((-1 : ℚ) * (x 460)) + (((1 : ℚ) / (4 : ℚ)) * (x 534)) + ((-1 : ℚ) * (x 533)) + (((1 : ℚ) / (4 : ℚ)) * (x 552)) + ((-1 : ℚ) * (x 551)) + (((1 : ℚ) / (4 : ℚ)) * (x 570)) + ((-1 : ℚ) * (x 569)) + (((1 : ℚ) / (4 : ℚ)) * (x 588)) + ((-1 : ℚ) * (x 587)) + (((1 : ℚ) / (4 : ℚ)) * (x 606)) + ((-1 : ℚ) * (x 605)) + (((1 : ℚ) / (4 : ℚ)) * (x 624)) + ((-1 : ℚ) * (x 623)) + (((1 : ℚ) / (4 : ℚ)) * (x 642)) + ((-1 : ℚ) * (x 641))) ≤ (x 13))) :
    positiveBeta1.Holds x 107 := by
  change r107.Holds x
  norm_num [r107,Row.Holds,Form.eval,one]
  linarith only [h]

theorem packedWide107 {v : Fin 4} (P : PackedInput v) (hm : v=1) (table : Fin 49→ℚ)
    (budget : (packedExcess P 4:ℚ)/4≤P.scalar 13) : positiveBeta1.Holds (packedPoint P hm table) 107 := by
  subst v
  apply semanticWide107 (packedPoint P rfl table) (Table.overlay_zero Table.positiveBeta1.tableSlot table (packedBase P rfl))
  change (((((1 : ℚ) / (4 : ℚ)) * (packedPoint P rfl table 55)) + ((-1 : ℚ) * (packedPoint P rfl table 56)) + (((1 : ℚ) / (4 : ℚ)) * (packedPoint P rfl table 73)) + ((-1 : ℚ) * (packedPoint P rfl table 74)) + (((1 : ℚ) / (4 : ℚ)) * (packedPoint P rfl table 91)) + ((-1 : ℚ) * (packedPoint P rfl table 92)) + (((1 : ℚ) / (4 : ℚ)) * (packedPoint P rfl table 171)) + ((-1 : ℚ) * (packedPoint P rfl table 170)) + (((1 : ℚ) / (4 : ℚ)) * (packedPoint P rfl table 189)) + ((-1 : ℚ) * (packedPoint P rfl table 188)) + (((1 : ℚ) / (4 : ℚ)) * (packedPoint P rfl table 207)) + ((-1 : ℚ) * (packedPoint P rfl table 206)) + (((1 : ℚ) / (4 : ℚ)) * (packedPoint P rfl table 225)) + ((-1 : ℚ) * (packedPoint P rfl table 224)) + (((1 : ℚ) / (4 : ℚ)) * (packedPoint P rfl table 243)) + ((-1 : ℚ) * (packedPoint P rfl table 242)) + (((1 : ℚ) / (4 : ℚ)) * (packedPoint P rfl table 261)) + ((-1 : ℚ) * (packedPoint P rfl table 260)) + (((1 : ℚ) / (4 : ℚ)) * (packedPoint P rfl table 279)) + ((-1 : ℚ) * (packedPoint P rfl table 278)) + (((1 : ℚ) / (4 : ℚ)) * (packedPoint P rfl table 353)) + ((-1 : ℚ) * (packedPoint P rfl table 352)) + (((1 : ℚ) / (4 : ℚ)) * (packedPoint P rfl table 371)) + ((-1 : ℚ) * (packedPoint P rfl table 370)) + (((1 : ℚ) / (4 : ℚ)) * (packedPoint P rfl table 389)) + ((-1 : ℚ) * (packedPoint P rfl table 388)) + (((1 : ℚ) / (4 : ℚ)) * (packedPoint P rfl table 407)) + ((-1 : ℚ) * (packedPoint P rfl table 406)) + (((1 : ℚ) / (4 : ℚ)) * (packedPoint P rfl table 425)) + ((-1 : ℚ) * (packedPoint P rfl table 424)) + (((1 : ℚ) / (4 : ℚ)) * (packedPoint P rfl table 443)) + ((-1 : ℚ) * (packedPoint P rfl table 442)) + (((1 : ℚ) / (4 : ℚ)) * (packedPoint P rfl table 461)) + ((-1 : ℚ) * (packedPoint P rfl table 460)) + (((1 : ℚ) / (4 : ℚ)) * (packedPoint P rfl table 534)) + ((-1 : ℚ) * (packedPoint P rfl table 533)) + (((1 : ℚ) / (4 : ℚ)) * (packedPoint P rfl table 552)) + ((-1 : ℚ) * (packedPoint P rfl table 551)) + (((1 : ℚ) / (4 : ℚ)) * (packedPoint P rfl table 570)) + ((-1 : ℚ) * (packedPoint P rfl table 569)) + (((1 : ℚ) / (4 : ℚ)) * (packedPoint P rfl table 588)) + ((-1 : ℚ) * (packedPoint P rfl table 587)) + (((1 : ℚ) / (4 : ℚ)) * (packedPoint P rfl table 606)) + ((-1 : ℚ) * (packedPoint P rfl table 605)) + (((1 : ℚ) / (4 : ℚ)) * (packedPoint P rfl table 624)) + ((-1 : ℚ) * (packedPoint P rfl table 623)) + (((1 : ℚ) / (4 : ℚ)) * (packedPoint P rfl table 642)) + ((-1 : ℚ) * (packedPoint P rfl table 641))) ≤ (packedPoint P rfl table 13))
  have at551 : packedPoint P rfl table 551=((P.originalBucket .largeOrder 2 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=551 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (551:ℕ)≠0),dite_eq_right none]
    rfl
  have at569 : packedPoint P rfl table 569=((P.originalBucket .largeOrder 2 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=569 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (569:ℕ)≠0),dite_eq_right none]
    rfl
  have at587 : packedPoint P rfl table 587=((P.originalBucket .largeOrder 2 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=587 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (587:ℕ)≠0),dite_eq_right none]
    rfl
  have at605 : packedPoint P rfl table 605=((P.originalBucket .largeOrder 2 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=605 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (605:ℕ)≠0),dite_eq_right none]
    rfl
  have at623 : packedPoint P rfl table 623=((P.originalBucket .largeOrder 2 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=623 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (623:ℕ)≠0),dite_eq_right none]
    rfl
  have at641 : packedPoint P rfl table 641=((P.originalBucket .largeOrder 2 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=641 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (641:ℕ)≠0),dite_eq_right none]
    rfl
  have at533 : packedPoint P rfl table 533=((P.originalBucket .largeOrder 2 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=533 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (533:ℕ)≠0),dite_eq_right none]
    rfl
  have at188 : packedPoint P rfl table 188=((P.originalBucket .largeOrder 0 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=188 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (188:ℕ)≠0),dite_eq_right none]
    rfl
  have at206 : packedPoint P rfl table 206=((P.originalBucket .largeOrder 0 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=206 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (206:ℕ)≠0),dite_eq_right none]
    rfl
  have at170 : packedPoint P rfl table 170=((P.originalBucket .largeOrder 0 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=170 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (170:ℕ)≠0),dite_eq_right none]
    rfl
  have at224 : packedPoint P rfl table 224=((P.originalBucket .largeOrder 0 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=224 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (224:ℕ)≠0),dite_eq_right none]
    rfl
  have at242 : packedPoint P rfl table 242=((P.originalBucket .largeOrder 0 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=242 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (242:ℕ)≠0),dite_eq_right none]
    rfl
  have at260 : packedPoint P rfl table 260=((P.originalBucket .largeOrder 0 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=260 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (260:ℕ)≠0),dite_eq_right none]
    rfl
  have at278 : packedPoint P rfl table 278=((P.originalBucket .largeOrder 0 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=278 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (278:ℕ)≠0),dite_eq_right none]
    rfl
  have at370 : packedPoint P rfl table 370=((P.originalBucket .largeOrder 1 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=370 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (370:ℕ)≠0),dite_eq_right none]
    rfl
  have at388 : packedPoint P rfl table 388=((P.originalBucket .largeOrder 1 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=388 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (388:ℕ)≠0),dite_eq_right none]
    rfl
  have at352 : packedPoint P rfl table 352=((P.originalBucket .largeOrder 1 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=352 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (352:ℕ)≠0),dite_eq_right none]
    rfl
  have at406 : packedPoint P rfl table 406=((P.originalBucket .largeOrder 1 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=406 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (406:ℕ)≠0),dite_eq_right none]
    rfl
  have at424 : packedPoint P rfl table 424=((P.originalBucket .largeOrder 1 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=424 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (424:ℕ)≠0),dite_eq_right none]
    rfl
  have at442 : packedPoint P rfl table 442=((P.originalBucket .largeOrder 1 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=442 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (442:ℕ)≠0),dite_eq_right none]
    rfl
  have at460 : packedPoint P rfl table 460=((P.originalBucket .largeOrder 1 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=460 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (460:ℕ)≠0),dite_eq_right none]
    rfl
  have at56 : packedPoint P rfl table 56=((P.exteriorBucket .largeOrder 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=56 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (56:ℕ)≠0),dite_eq_right none]
    rfl
  have at74 : packedPoint P rfl table 74=((P.exteriorBucket .largeOrder 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=74 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (74:ℕ)≠0),dite_eq_right none]
    rfl
  have at92 : packedPoint P rfl table 92=((P.exteriorBucket .largeOrder 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=92 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (92:ℕ)≠0),dite_eq_right none]
    rfl
  have at552 : packedPoint P rfl table 552=((P.originalBucket .largeOrder 2 1).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=552 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (552:ℕ)≠0),dite_eq_right none]
    rfl
  have at570 : packedPoint P rfl table 570=((P.originalBucket .largeOrder 2 2).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=570 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (570:ℕ)≠0),dite_eq_right none]
    rfl
  have at588 : packedPoint P rfl table 588=((P.originalBucket .largeOrder 2 3).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=588 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (588:ℕ)≠0),dite_eq_right none]
    rfl
  have at606 : packedPoint P rfl table 606=((P.originalBucket .largeOrder 2 4).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=606 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (606:ℕ)≠0),dite_eq_right none]
    rfl
  have at624 : packedPoint P rfl table 624=((P.originalBucket .largeOrder 2 5).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=624 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (624:ℕ)≠0),dite_eq_right none]
    rfl
  have at642 : packedPoint P rfl table 642=((P.originalBucket .largeOrder 2 6).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=642 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (642:ℕ)≠0),dite_eq_right none]
    rfl
  have at534 : packedPoint P rfl table 534=((P.originalBucket .largeOrder 2 0).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=534 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (534:ℕ)≠0),dite_eq_right none]
    rfl
  have at189 : packedPoint P rfl table 189=((P.originalBucket .largeOrder 0 1).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=189 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (189:ℕ)≠0),dite_eq_right none]
    rfl
  have at207 : packedPoint P rfl table 207=((P.originalBucket .largeOrder 0 2).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=207 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (207:ℕ)≠0),dite_eq_right none]
    rfl
  have at171 : packedPoint P rfl table 171=((P.originalBucket .largeOrder 0 0).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=171 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (171:ℕ)≠0),dite_eq_right none]
    rfl
  have at225 : packedPoint P rfl table 225=((P.originalBucket .largeOrder 0 3).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=225 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (225:ℕ)≠0),dite_eq_right none]
    rfl
  have at243 : packedPoint P rfl table 243=((P.originalBucket .largeOrder 0 4).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=243 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (243:ℕ)≠0),dite_eq_right none]
    rfl
  have at261 : packedPoint P rfl table 261=((P.originalBucket .largeOrder 0 5).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=261 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (261:ℕ)≠0),dite_eq_right none]
    rfl
  have at279 : packedPoint P rfl table 279=((P.originalBucket .largeOrder 0 6).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=279 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (279:ℕ)≠0),dite_eq_right none]
    rfl
  have at371 : packedPoint P rfl table 371=((P.originalBucket .largeOrder 1 1).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=371 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (371:ℕ)≠0),dite_eq_right none]
    rfl
  have at389 : packedPoint P rfl table 389=((P.originalBucket .largeOrder 1 2).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=389 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (389:ℕ)≠0),dite_eq_right none]
    rfl
  have at353 : packedPoint P rfl table 353=((P.originalBucket .largeOrder 1 0).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=353 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (353:ℕ)≠0),dite_eq_right none]
    rfl
  have at407 : packedPoint P rfl table 407=((P.originalBucket .largeOrder 1 3).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=407 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (407:ℕ)≠0),dite_eq_right none]
    rfl
  have at425 : packedPoint P rfl table 425=((P.originalBucket .largeOrder 1 4).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=425 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (425:ℕ)≠0),dite_eq_right none]
    rfl
  have at443 : packedPoint P rfl table 443=((P.originalBucket .largeOrder 1 5).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=443 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (443:ℕ)≠0),dite_eq_right none]
    rfl
  have at461 : packedPoint P rfl table 461=((P.originalBucket .largeOrder 1 6).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=461 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (461:ℕ)≠0),dite_eq_right none]
    rfl
  have at55 : packedPoint P rfl table 55=((P.exteriorBucket .largeOrder 0).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=55 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (55:ℕ)≠0),dite_eq_right none]
    rfl
  have at73 : packedPoint P rfl table 73=((P.exteriorBucket .largeOrder 1).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=73 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (73:ℕ)≠0),dite_eq_right none]
    rfl
  have at91 : packedPoint P rfl table 91=((P.exteriorBucket .largeOrder 2).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=91 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (91:ℕ)≠0),dite_eq_right none]
    rfl
  have at13 : packedPoint P rfl table 13=P.scalar 13 := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=13 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (13:ℕ)≠0),dite_eq_right none]
    rfl
  simp only [at551,at569,at587,at605,at623,at641,at533,at188,at206,at170,at224,at242,at260,at278,at370,at388,at352,at406,at424,at442,at460,at56,at74,at92,at552,at570,at588,at606,at624,at642,at534,at189,at207,at171,at225,at243,at261,at279,at371,at389,at353,at407,at425,at443,at461,at55,at73,at91,at13]
  simp only [packedExcess,packedOriginalCost,packedOriginalCount,packedExteriorFold,packedOriginalFold,
    packedPoleLeading,packedPoleR,packedPoleEven,packedEligibleHigh] at budget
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
  try simp only [sum_fin3,sum_fin7,sum_fin32,sum_fin66,finiteSum25,finiteSum27,finiteSum29,finiteSum30] at budget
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
  try rw [asNumeral66_40] at budget
  try rw [asNumeral66_39] at budget
  try rw [asNumeral66_38] at budget
  try rw [asNumeral66_37] at budget
  try rw [asNumeral66_36] at budget
  try rw [asNumeral66_35] at budget
  try rw [asNumeral66_34] at budget
  try rw [asNumeral66_33] at budget
  try rw [asNumeral66_32] at budget
  try rw [asNumeral32_31] at budget
  try rw [asNumeral66_31] at budget
  try rw [asNumeral32_30] at budget
  try rw [asNumeral66_30] at budget
  try rw [asNumeral30_29] at budget
  try rw [asNumeral32_29] at budget
  try rw [asNumeral66_29] at budget
  try rw [asNumeral29_28] at budget
  try rw [asNumeral30_28] at budget
  try rw [asNumeral32_28] at budget
  try rw [asNumeral66_28] at budget
  try rw [asNumeral29_27] at budget
  try rw [asNumeral30_27] at budget
  try rw [asNumeral32_27] at budget
  try rw [asNumeral66_27] at budget
  try rw [asNumeral27_26] at budget
  try rw [asNumeral29_26] at budget
  try rw [asNumeral30_26] at budget
  try rw [asNumeral32_26] at budget
  try rw [asNumeral66_26] at budget
  try rw [asNumeral27_25] at budget
  try rw [asNumeral29_25] at budget
  try rw [asNumeral30_25] at budget
  try rw [asNumeral32_25] at budget
  try rw [asNumeral66_25] at budget
  try rw [asNumeral25_24] at budget
  try rw [asNumeral27_24] at budget
  try rw [asNumeral29_24] at budget
  try rw [asNumeral30_24] at budget
  try rw [asNumeral32_24] at budget
  try rw [asNumeral66_24] at budget
  try rw [asNumeral25_23] at budget
  try rw [asNumeral27_23] at budget
  try rw [asNumeral29_23] at budget
  try rw [asNumeral30_23] at budget
  try rw [asNumeral32_23] at budget
  try rw [asNumeral66_23] at budget
  try rw [asNumeral25_22] at budget
  try rw [asNumeral27_22] at budget
  try rw [asNumeral29_22] at budget
  try rw [asNumeral30_22] at budget
  try rw [asNumeral32_22] at budget
  try rw [asNumeral66_22] at budget
  try rw [asNumeral25_21] at budget
  try rw [asNumeral27_21] at budget
  try rw [asNumeral29_21] at budget
  try rw [asNumeral30_21] at budget
  try rw [asNumeral32_21] at budget
  try rw [asNumeral66_21] at budget
  try rw [asNumeral25_20] at budget
  try rw [asNumeral27_20] at budget
  try rw [asNumeral29_20] at budget
  try rw [asNumeral30_20] at budget
  try rw [asNumeral32_20] at budget
  try rw [asNumeral66_20] at budget
  try rw [asNumeral25_19] at budget
  try rw [asNumeral27_19] at budget
  try rw [asNumeral29_19] at budget
  try rw [asNumeral30_19] at budget
  try rw [asNumeral32_19] at budget
  try rw [asNumeral66_19] at budget
  try rw [asNumeral25_18] at budget
  try rw [asNumeral27_18] at budget
  try rw [asNumeral29_18] at budget
  try rw [asNumeral30_18] at budget
  try rw [asNumeral32_18] at budget
  try rw [asNumeral66_18] at budget
  try rw [asNumeral25_17] at budget
  try rw [asNumeral27_17] at budget
  try rw [asNumeral29_17] at budget
  try rw [asNumeral30_17] at budget
  try rw [asNumeral32_17] at budget
  try rw [asNumeral66_17] at budget
  try rw [asNumeral25_16] at budget
  try rw [asNumeral27_16] at budget
  try rw [asNumeral29_16] at budget
  try rw [asNumeral30_16] at budget
  try rw [asNumeral32_16] at budget
  try rw [asNumeral66_16] at budget
  try rw [asNumeral25_15] at budget
  try rw [asNumeral27_15] at budget
  try rw [asNumeral29_15] at budget
  try rw [asNumeral30_15] at budget
  try rw [asNumeral32_15] at budget
  try rw [asNumeral66_15] at budget
  try rw [asNumeral25_14] at budget
  try rw [asNumeral27_14] at budget
  try rw [asNumeral29_14] at budget
  try rw [asNumeral30_14] at budget
  try rw [asNumeral32_14] at budget
  try rw [asNumeral66_14] at budget
  try rw [asNumeral25_13] at budget
  try rw [asNumeral27_13] at budget
  try rw [asNumeral29_13] at budget
  try rw [asNumeral30_13] at budget
  try rw [asNumeral32_13] at budget
  try rw [asNumeral66_13] at budget
  try rw [asNumeral25_12] at budget
  try rw [asNumeral27_12] at budget
  try rw [asNumeral29_12] at budget
  try rw [asNumeral30_12] at budget
  try rw [asNumeral32_12] at budget
  try rw [asNumeral66_12] at budget
  try rw [asNumeral25_11] at budget
  try rw [asNumeral27_11] at budget
  try rw [asNumeral29_11] at budget
  try rw [asNumeral30_11] at budget
  try rw [asNumeral32_11] at budget
  try rw [asNumeral66_11] at budget
  try rw [asNumeral25_10] at budget
  try rw [asNumeral27_10] at budget
  try rw [asNumeral29_10] at budget
  try rw [asNumeral30_10] at budget
  try rw [asNumeral32_10] at budget
  try rw [asNumeral66_10] at budget
  try rw [asNumeral25_9] at budget
  try rw [asNumeral27_9] at budget
  try rw [asNumeral29_9] at budget
  try rw [asNumeral30_9] at budget
  try rw [asNumeral32_9] at budget
  try rw [asNumeral66_9] at budget
  try rw [asNumeral25_8] at budget
  try rw [asNumeral27_8] at budget
  try rw [asNumeral29_8] at budget
  try rw [asNumeral30_8] at budget
  try rw [asNumeral32_8] at budget
  try rw [asNumeral66_8] at budget
  try rw [asNumeral25_7] at budget
  try rw [asNumeral27_7] at budget
  try rw [asNumeral29_7] at budget
  try rw [asNumeral30_7] at budget
  try rw [asNumeral32_7] at budget
  try rw [asNumeral66_7] at budget
  try rw [asNumeral7_6] at budget
  try rw [asNumeral25_6] at budget
  try rw [asNumeral27_6] at budget
  try rw [asNumeral29_6] at budget
  try rw [asNumeral30_6] at budget
  try rw [asNumeral32_6] at budget
  try rw [asNumeral66_6] at budget
  try rw [asNumeral7_5] at budget
  try rw [asNumeral25_5] at budget
  try rw [asNumeral27_5] at budget
  try rw [asNumeral29_5] at budget
  try rw [asNumeral30_5] at budget
  try rw [asNumeral32_5] at budget
  try rw [asNumeral66_5] at budget
  try rw [asNumeral7_4] at budget
  try rw [asNumeral25_4] at budget
  try rw [asNumeral27_4] at budget
  try rw [asNumeral29_4] at budget
  try rw [asNumeral30_4] at budget
  try rw [asNumeral32_4] at budget
  try rw [asNumeral66_4] at budget
  try rw [asNumeral7_3] at budget
  try rw [asNumeral25_3] at budget
  try rw [asNumeral27_3] at budget
  try rw [asNumeral29_3] at budget
  try rw [asNumeral30_3] at budget
  try rw [asNumeral32_3] at budget
  try rw [asNumeral66_3] at budget
  try rw [asNumeral3_2] at budget
  try rw [asNumeral7_2] at budget
  try rw [asNumeral25_2] at budget
  try rw [asNumeral27_2] at budget
  try rw [asNumeral29_2] at budget
  try rw [asNumeral30_2] at budget
  try rw [asNumeral32_2] at budget
  try rw [asNumeral66_2] at budget
  try rw [asNumeral3_1] at budget
  try rw [asNumeral7_1] at budget
  try rw [asNumeral25_1] at budget
  try rw [asNumeral27_1] at budget
  try rw [asNumeral29_1] at budget
  try rw [asNumeral30_1] at budget
  try rw [asNumeral32_1] at budget
  try rw [asNumeral66_1] at budget
  try simp only [knownExt0leading,knownExt0middle,knownExt0order,knownExt1leading,knownExt1middle,knownExt1order,knownExt2leading,knownExt2middle,knownExt2order,knownExt3leading,knownExt3middle,knownExt3order,knownExt4leading,knownExt4middle,knownExt4order,knownExt5leading,knownExt5middle,knownExt5order,knownExt6leading,knownExt6middle,knownExt6order,knownExt7leading,knownExt7middle,knownExt7order,knownExt8leading,knownExt8middle,knownExt8order,knownExt9leading,knownExt9middle,knownExt9order,knownExt10leading,knownExt10middle,knownExt10order,knownExt11leading,knownExt11middle,knownExt11order,knownExt12leading,knownExt12middle,knownExt12order,knownExt13leading,knownExt13middle,knownExt13order,knownExt14leading,knownExt14middle,knownExt14order,knownExt15leading,knownExt15middle,knownExt15order,knownExt16leading,knownExt16middle,knownExt16order,knownExt17leading,knownExt17middle,knownExt17order,knownExt18leading,knownExt18middle,knownExt18order,knownExt19leading,knownExt19middle,knownExt19order,knownExt20leading,knownExt20middle,knownExt20order,knownExt21leading,knownExt21middle,knownExt21order,knownExt22leading,knownExt22middle,knownExt22order,knownExt23leading,knownExt23middle,knownExt23order,knownExt24leading,knownExt24middle,knownExt24order,knownExt25leading,knownExt25middle,knownExt25order,knownExt26leading,knownExt26middle,knownExt26order,knownExt27leading,knownExt27middle,knownExt27order,knownExt28leading,knownExt28middle,knownExt28order,knownH0leading,knownH0middle,knownH0order,knownH1leading,knownH1middle,knownH1order,knownH2leading,knownH2middle,knownH2order,knownH3leading,knownH3middle,knownH3order,knownH4leading,knownH4middle,knownH4order,knownH5leading,knownH5middle,knownH5order,knownH6leading,knownH6middle,knownH6order,knownH7leading,knownH7middle,knownH7order,knownH8leading,knownH8middle,knownH8order,knownH9leading,knownH9middle,knownH9order,knownH10leading,knownH10middle,knownH10order,knownH11leading,knownH11middle,knownH11order,knownH12leading,knownH12middle,knownH12order,knownH13leading,knownH13middle,knownH13order,knownH14leading,knownH14middle,knownH14order,knownH15leading,knownH15middle,knownH15order,knownH16leading,knownH16middle,knownH16order,knownH17leading,knownH17middle,knownH17order,knownH18leading,knownH18middle,knownH18order,knownH19leading,knownH19middle,knownH19order,knownH20leading,knownH20middle,knownH20order,knownH21leading,knownH21middle,knownH21order,knownH22leading,knownH22middle,knownH22order,knownH23leading,knownH23middle,knownH23order,knownH24leading,knownH24middle,knownH24order,knownT0leading,knownT0middle,knownT0order,knownT1leading,knownT1middle,knownT1order,knownT2leading,knownT2middle,knownT2order,knownT3leading,knownT3middle,knownT3order,knownT4leading,knownT4middle,knownT4order,knownT5leading,knownT5middle,knownT5order,knownT6leading,knownT6middle,knownT6order,knownT7leading,knownT7middle,knownT7order,knownT8leading,knownT8middle,knownT8order,knownT9leading,knownT9middle,knownT9order,knownT10leading,knownT10middle,knownT10order,knownT11leading,knownT11middle,knownT11order,knownT12leading,knownT12middle,knownT12order,knownT13leading,knownT13middle,knownT13order,knownT14leading,knownT14middle,knownT14order,knownT15leading,knownT15middle,knownT15order,knownT16leading,knownT16middle,knownT16order,knownT17leading,knownT17middle,knownT17order,knownT18leading,knownT18middle,knownT18order,knownT19leading,knownT19middle,knownT19order,knownT20leading,knownT20middle,knownT20order,knownT21leading,knownT21middle,knownT21order,knownT22leading,knownT22middle,knownT22order,knownT23leading,knownT23middle,knownT23order,knownT24leading,knownT24middle,knownT24order,knownT25leading,knownT25middle,knownT25order,knownT26leading,knownT26middle,knownT26order,knownT27leading,knownT27middle,knownT27order,knownT28leading,knownT28middle,knownT28order,knownT29leading,knownT29middle,knownT29order,knownB0leading,knownB0middle,knownB0order,knownB1leading,knownB1middle,knownB1order,knownB2leading,knownB2middle,knownB2order,knownB3leading,knownB3middle,knownB3order,knownB4leading,knownB4middle,knownB4order,knownB5leading,knownB5middle,knownB5order,knownB6leading,knownB6middle,knownB6order,knownB7leading,knownB7middle,knownB7order,knownB8leading,knownB8middle,knownB8order,knownB9leading,knownB9middle,knownB9order,knownB10leading,knownB10middle,knownB10order,knownB11leading,knownB11middle,knownB11order,knownB12leading,knownB12middle,knownB12order,knownB13leading,knownB13middle,knownB13order,knownB14leading,knownB14middle,knownB14order,knownB15leading,knownB15middle,knownB15order,knownB16leading,knownB16middle,knownB16order,knownB17leading,knownB17middle,knownB17order,knownB18leading,knownB18middle,knownB18order,knownB19leading,knownB19middle,knownB19order,knownB20leading,knownB20middle,knownB20order,knownB21leading,knownB21middle,knownB21order,knownB22leading,knownB22middle,knownB22order,knownB23leading,knownB23middle,knownB23order,knownB24leading,knownB24middle,knownB24order,knownB25leading,knownB25middle,knownB25order,knownB26leading,knownB26middle,knownB26order] at budget
  try simp only [ordinalExt,ordinalH,ordinalT,ordinalB] at budget
  norm_num [AggregateWeights.measure,nodeShift,PositiveLedger.evenOrder,positiveRootBucketAt] at budget
  push_cast at budget
  linarith only [budget]
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint1

end Merged_BetaKernelPositiveModel1Wide107

-- merged module BetaKernelPositiveModel1Wide108
section Merged_BetaKernelPositiveModel1Wide108
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint1
open BetaKernelPositiveModel1Rows
open scoped Classical BigOperators
set_option maxHeartbeats 8500000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

private theorem semanticWide108 (x : ℕ→ℚ) (one : x 0=1) (h : ((((12 : ℚ) * (x 14)) + ((12 : ℚ) * (x 15)) + ((12 : ℚ) * (x 16)) + ((12 : ℚ) * (x 17)) + ((12 : ℚ) * (x 18)) + ((12 : ℚ) * (x 19)) + ((12 : ℚ) * (x 20)) + ((12 : ℚ) * (x 21)) + ((9 : ℚ) * (x 22)) + ((9 : ℚ) * (x 23)) + ((9 : ℚ) * (x 24)) + ((9 : ℚ) * (x 25)) + ((9 : ℚ) * (x 26)) + ((7 : ℚ) * (x 27)) + ((7 : ℚ) * (x 28)) + ((7 : ℚ) * (x 29)) + ((7 : ℚ) * (x 30)) + ((9 : ℚ) * (x 31)) + ((4 : ℚ) * (x 32)) + ((4 : ℚ) * (x 33)) + ((4 : ℚ) * (x 34)) + ((4 : ℚ) * (x 35)) + ((2 : ℚ) * (x 36)) + ((4 : ℚ) * (x 37)) + (((1 : ℚ) / (2 : ℚ)) * (x 45)) + (((1 : ℚ) / (2 : ℚ)) * (x 46)) + (((1 : ℚ) / (2 : ℚ)) * (x 51)) + (((1 : ℚ) / (2 : ℚ)) * (x 52)) + (((1 : ℚ) / (2 : ℚ)) * (x 57)) + (((1 : ℚ) / (2 : ℚ)) * (x 58)) + (((1 : ℚ) / (2 : ℚ)) * (x 63)) + (((1 : ℚ) / (2 : ℚ)) * (x 64)) + (((1 : ℚ) / (2 : ℚ)) * (x 69)) + (((1 : ℚ) / (2 : ℚ)) * (x 70)) + (((1 : ℚ) / (2 : ℚ)) * (x 75)) + (((1 : ℚ) / (2 : ℚ)) * (x 76)) + (((1 : ℚ) / (2 : ℚ)) * (x 81)) + (((1 : ℚ) / (2 : ℚ)) * (x 82)) + (((1 : ℚ) / (2 : ℚ)) * (x 87)) + (((1 : ℚ) / (2 : ℚ)) * (x 88)) + (((1 : ℚ) / (2 : ℚ)) * (x 93)) + (((1 : ℚ) / (2 : ℚ)) * (x 94)) + ((11 : ℚ) * (x 133)) + ((9 : ℚ) * (x 134)) + ((9 : ℚ) * (x 135)) + ((9 : ℚ) * (x 136)) + ((9 : ℚ) * (x 137)) + ((9 : ℚ) * (x 138)) + ((9 : ℚ) * (x 139)) + ((7 : ℚ) * (x 140)) + ((7 : ℚ) * (x 141)) + ((7 : ℚ) * (x 142)) + ((7 : ℚ) * (x 143)) + ((9 : ℚ) * (x 144)) + ((4 : ℚ) * (x 145)) + ((4 : ℚ) * (x 146)) + ((4 : ℚ) * (x 147)) + ((2 : ℚ) * (x 148)) + ((2 : ℚ) * (x 149)) + ((7 : ℚ) * (x 150)) + ((5 : ℚ) * (x 153)) + ((3 : ℚ) * (x 156)) + (((1 : ℚ) / (2 : ℚ)) * (x 160)) + (((-1 : ℚ) / (2 : ℚ)) * (x 158)) + (((1 : ℚ) / (2 : ℚ)) * (x 161)) + (((1 : ℚ) / (2 : ℚ)) * (x 166)) + (((-1 : ℚ) / (2 : ℚ)) * (x 164)) + (((1 : ℚ) / (2 : ℚ)) * (x 167)) + (((1 : ℚ) / (2 : ℚ)) * (x 172)) + (((-1 : ℚ) / (2 : ℚ)) * (x 170)) + (((1 : ℚ) / (2 : ℚ)) * (x 173)) + (((1 : ℚ) / (2 : ℚ)) * (x 178)) + (((-1 : ℚ) / (2 : ℚ)) * (x 176)) + (((1 : ℚ) / (2 : ℚ)) * (x 179)) + (((1 : ℚ) / (2 : ℚ)) * (x 184)) + (((-1 : ℚ) / (2 : ℚ)) * (x 182)) + (((1 : ℚ) / (2 : ℚ)) * (x 185)) + (((1 : ℚ) / (2 : ℚ)) * (x 190)) + (((-1 : ℚ) / (2 : ℚ)) * (x 188)) + (((1 : ℚ) / (2 : ℚ)) * (x 191)) + (((1 : ℚ) / (2 : ℚ)) * (x 196)) + (((-1 : ℚ) / (2 : ℚ)) * (x 194)) + (((1 : ℚ) / (2 : ℚ)) * (x 197)) + (((1 : ℚ) / (2 : ℚ)) * (x 202)) + (((-1 : ℚ) / (2 : ℚ)) * (x 200)) + (((1 : ℚ) / (2 : ℚ)) * (x 203)) + (((1 : ℚ) / (2 : ℚ)) * (x 208)) + (((-1 : ℚ) / (2 : ℚ)) * (x 206)) + (((1 : ℚ) / (2 : ℚ)) * (x 209)) + (((1 : ℚ) / (2 : ℚ)) * (x 214)) + (((-1 : ℚ) / (2 : ℚ)) * (x 212)) + (((1 : ℚ) / (2 : ℚ)) * (x 215)) + (((1 : ℚ) / (2 : ℚ)) * (x 220)) + (((-1 : ℚ) / (2 : ℚ)) * (x 218)) + (((1 : ℚ) / (2 : ℚ)) * (x 221)) + (((1 : ℚ) / (2 : ℚ)) * (x 226)) + (((-1 : ℚ) / (2 : ℚ)) * (x 224)) + (((1 : ℚ) / (2 : ℚ)) * (x 227)) + (((1 : ℚ) / (2 : ℚ)) * (x 232)) + (((-1 : ℚ) / (2 : ℚ)) * (x 230)) + (((1 : ℚ) / (2 : ℚ)) * (x 233)) + (((1 : ℚ) / (2 : ℚ)) * (x 238)) + (((-1 : ℚ) / (2 : ℚ)) * (x 236)) + (((1 : ℚ) / (2 : ℚ)) * (x 239)) + (((1 : ℚ) / (2 : ℚ)) * (x 244)) + (((-1 : ℚ) / (2 : ℚ)) * (x 242)) + (((1 : ℚ) / (2 : ℚ)) * (x 245)) + (((1 : ℚ) / (2 : ℚ)) * (x 250)) + (((-1 : ℚ) / (2 : ℚ)) * (x 248)) + (((1 : ℚ) / (2 : ℚ)) * (x 251)) + (((1 : ℚ) / (2 : ℚ)) * (x 256)) + (((-1 : ℚ) / (2 : ℚ)) * (x 254)) + (((1 : ℚ) / (2 : ℚ)) * (x 257)) + (((1 : ℚ) / (2 : ℚ)) * (x 262)) + (((-1 : ℚ) / (2 : ℚ)) * (x 260)) + (((1 : ℚ) / (2 : ℚ)) * (x 263)) + (((1 : ℚ) / (2 : ℚ)) * (x 268)) + (((-1 : ℚ) / (2 : ℚ)) * (x 266)) + (((1 : ℚ) / (2 : ℚ)) * (x 269)) + (((1 : ℚ) / (2 : ℚ)) * (x 274)) + (((-1 : ℚ) / (2 : ℚ)) * (x 272)) + (((1 : ℚ) / (2 : ℚ)) * (x 275)) + (((1 : ℚ) / (2 : ℚ)) * (x 280)) + (((-1 : ℚ) / (2 : ℚ)) * (x 278)) + (((1 : ℚ) / (2 : ℚ)) * (x 281)) + ((11 : ℚ) * (x 310)) + ((10 : ℚ) * (x 311)) + ((10 : ℚ) * (x 312)) + ((10 : ℚ) * (x 313)) + ((10 : ℚ) * (x 314)) + ((10 : ℚ) * (x 315)) + ((10 : ℚ) * (x 316)) + ((11 : ℚ) * (x 317)) + ((11 : ℚ) * (x 318)) + ((7 : ℚ) * (x 319)) + ((7 : ℚ) * (x 320)) + ((7 : ℚ) * (x 321)) + ((7 : ℚ) * (x 322)) + ((9 : ℚ) * (x 323)) + ((5 : ℚ) * (x 324)) + ((5 : ℚ) * (x 325)) + ((5 : ℚ) * (x 326)) + ((5 : ℚ) * (x 327)) + ((2 : ℚ) * (x 328)) + ((2 : ℚ) * (x 329)) + ((7 : ℚ) * (x 330)) + ((5 : ℚ) * (x 333)) + ((-1 : ℚ) * (x 334)) + ((3 : ℚ) * (x 336)) + ((-1 : ℚ) * (x 337)) + (x 339) + (((1 : ℚ) / (2 : ℚ)) * (x 342)) + ((-1 : ℚ) * (x 340)) + (((1 : ℚ) / (2 : ℚ)) * (x 343)) + (((1 : ℚ) / (2 : ℚ)) * (x 348)) + ((-1 : ℚ) * (x 346)) + (((1 : ℚ) / (2 : ℚ)) * (x 349)) + (((1 : ℚ) / (2 : ℚ)) * (x 354)) + ((-1 : ℚ) * (x 352)) + (((1 : ℚ) / (2 : ℚ)) * (x 355)) + (((1 : ℚ) / (2 : ℚ)) * (x 360)) + ((-1 : ℚ) * (x 358)) + (((1 : ℚ) / (2 : ℚ)) * (x 361)) + (((1 : ℚ) / (2 : ℚ)) * (x 366)) + ((-1 : ℚ) * (x 364)) + (((1 : ℚ) / (2 : ℚ)) * (x 367)) + (((1 : ℚ) / (2 : ℚ)) * (x 372)) + ((-1 : ℚ) * (x 370)) + (((1 : ℚ) / (2 : ℚ)) * (x 373)) + (((1 : ℚ) / (2 : ℚ)) * (x 378)) + ((-1 : ℚ) * (x 376)) + (((1 : ℚ) / (2 : ℚ)) * (x 379)) + (((1 : ℚ) / (2 : ℚ)) * (x 384)) + ((-1 : ℚ) * (x 382)) + (((1 : ℚ) / (2 : ℚ)) * (x 385)) + (((1 : ℚ) / (2 : ℚ)) * (x 390)) + ((-1 : ℚ) * (x 388)) + (((1 : ℚ) / (2 : ℚ)) * (x 391)) + (((1 : ℚ) / (2 : ℚ)) * (x 396)) + ((-1 : ℚ) * (x 394)) + (((1 : ℚ) / (2 : ℚ)) * (x 397)) + (((1 : ℚ) / (2 : ℚ)) * (x 402)) + ((-1 : ℚ) * (x 400)) + (((1 : ℚ) / (2 : ℚ)) * (x 403)) + (((1 : ℚ) / (2 : ℚ)) * (x 408)) + ((-1 : ℚ) * (x 406)) + (((1 : ℚ) / (2 : ℚ)) * (x 409)) + (((1 : ℚ) / (2 : ℚ)) * (x 414)) + ((-1 : ℚ) * (x 412)) + (((1 : ℚ) / (2 : ℚ)) * (x 415)) + (((1 : ℚ) / (2 : ℚ)) * (x 420)) + ((-1 : ℚ) * (x 418)) + (((1 : ℚ) / (2 : ℚ)) * (x 421)) + (((1 : ℚ) / (2 : ℚ)) * (x 426)) + ((-1 : ℚ) * (x 424)) + (((1 : ℚ) / (2 : ℚ)) * (x 427)) + (((1 : ℚ) / (2 : ℚ)) * (x 432)) + ((-1 : ℚ) * (x 430)) + (((1 : ℚ) / (2 : ℚ)) * (x 433)) + (((1 : ℚ) / (2 : ℚ)) * (x 438)) + ((-1 : ℚ) * (x 436)) + (((1 : ℚ) / (2 : ℚ)) * (x 439)) + (((1 : ℚ) / (2 : ℚ)) * (x 444)) + ((-1 : ℚ) * (x 442)) + (((1 : ℚ) / (2 : ℚ)) * (x 445)) + (((1 : ℚ) / (2 : ℚ)) * (x 450)) + ((-1 : ℚ) * (x 448)) + (((1 : ℚ) / (2 : ℚ)) * (x 451)) + (((1 : ℚ) / (2 : ℚ)) * (x 456)) + ((-1 : ℚ) * (x 454)) + (((1 : ℚ) / (2 : ℚ)) * (x 457)) + (((1 : ℚ) / (2 : ℚ)) * (x 462)) + ((-1 : ℚ) * (x 460)) + (((1 : ℚ) / (2 : ℚ)) * (x 463)) + ((11 : ℚ) * (x 494)) + ((9 : ℚ) * (x 495)) + ((9 : ℚ) * (x 496)) + ((9 : ℚ) * (x 497)) + ((9 : ℚ) * (x 498)) + ((9 : ℚ) * (x 499)) + ((9 : ℚ) * (x 500)) + ((7 : ℚ) * (x 501)) + ((7 : ℚ) * (x 502)) + ((7 : ℚ) * (x 503)) + ((7 : ℚ) * (x 504)) + ((9 : ℚ) * (x 505)) + ((4 : ℚ) * (x 506)) + ((4 : ℚ) * (x 507)) + ((4 : ℚ) * (x 508)) + ((2 : ℚ) * (x 509)) + ((2 : ℚ) * (x 510)) + ((7 : ℚ) * (x 511)) + ((-1 : ℚ) * (x 512)) + ((5 : ℚ) * (x 514)) + ((-1 : ℚ) * (x 515)) + ((3 : ℚ) * (x 517)) + ((-1 : ℚ) * (x 518)) + (x 520) + (((1 : ℚ) / (2 : ℚ)) * (x 523)) + ((-1 : ℚ) * (x 521)) + (((1 : ℚ) / (2 : ℚ)) * (x 524)) + (((1 : ℚ) / (2 : ℚ)) * (x 529)) + ((-1 : ℚ) * (x 527)) + (((1 : ℚ) / (2 : ℚ)) * (x 530)) + (((1 : ℚ) / (2 : ℚ)) * (x 535)) + ((-1 : ℚ) * (x 533)) + (((1 : ℚ) / (2 : ℚ)) * (x 536)) + (((1 : ℚ) / (2 : ℚ)) * (x 541)) + ((-1 : ℚ) * (x 539)) + (((1 : ℚ) / (2 : ℚ)) * (x 542)) + (((1 : ℚ) / (2 : ℚ)) * (x 547)) + ((-1 : ℚ) * (x 545)) + (((1 : ℚ) / (2 : ℚ)) * (x 548)) + (((1 : ℚ) / (2 : ℚ)) * (x 553)) + ((-1 : ℚ) * (x 551)) + (((1 : ℚ) / (2 : ℚ)) * (x 554)) + (((1 : ℚ) / (2 : ℚ)) * (x 559)) + ((-1 : ℚ) * (x 557)) + (((1 : ℚ) / (2 : ℚ)) * (x 560)) + (((1 : ℚ) / (2 : ℚ)) * (x 565)) + ((-1 : ℚ) * (x 563)) + (((1 : ℚ) / (2 : ℚ)) * (x 566)) + (((1 : ℚ) / (2 : ℚ)) * (x 571)) + ((-1 : ℚ) * (x 569)) + (((1 : ℚ) / (2 : ℚ)) * (x 572)) + (((1 : ℚ) / (2 : ℚ)) * (x 577)) + ((-1 : ℚ) * (x 575)) + (((1 : ℚ) / (2 : ℚ)) * (x 578)) + (((1 : ℚ) / (2 : ℚ)) * (x 583)) + ((-1 : ℚ) * (x 581)) + (((1 : ℚ) / (2 : ℚ)) * (x 584)) + (((1 : ℚ) / (2 : ℚ)) * (x 589)) + ((-1 : ℚ) * (x 587)) + (((1 : ℚ) / (2 : ℚ)) * (x 590)) + (((1 : ℚ) / (2 : ℚ)) * (x 595)) + ((-1 : ℚ) * (x 593)) + (((1 : ℚ) / (2 : ℚ)) * (x 596)) + (((1 : ℚ) / (2 : ℚ)) * (x 601)) + ((-1 : ℚ) * (x 599)) + (((1 : ℚ) / (2 : ℚ)) * (x 602)) + (((1 : ℚ) / (2 : ℚ)) * (x 607)) + ((-1 : ℚ) * (x 605)) + (((1 : ℚ) / (2 : ℚ)) * (x 608)) + (((1 : ℚ) / (2 : ℚ)) * (x 613)) + ((-1 : ℚ) * (x 611)) + (((1 : ℚ) / (2 : ℚ)) * (x 614)) + (((1 : ℚ) / (2 : ℚ)) * (x 619)) + ((-1 : ℚ) * (x 617)) + (((1 : ℚ) / (2 : ℚ)) * (x 620)) + (((1 : ℚ) / (2 : ℚ)) * (x 625)) + ((-1 : ℚ) * (x 623)) + (((1 : ℚ) / (2 : ℚ)) * (x 626)) + (((1 : ℚ) / (2 : ℚ)) * (x 631)) + ((-1 : ℚ) * (x 629)) + (((1 : ℚ) / (2 : ℚ)) * (x 632)) + (((1 : ℚ) / (2 : ℚ)) * (x 637)) + ((-1 : ℚ) * (x 635)) + (((1 : ℚ) / (2 : ℚ)) * (x 638)) + (((1 : ℚ) / (2 : ℚ)) * (x 643)) + ((-1 : ℚ) * (x 641)) + (((1 : ℚ) / (2 : ℚ)) * (x 644))) ≤ (x 6))) :
    positiveBeta1.Holds x 108 := by
  change r108.Holds x
  norm_num [r108,Row.Holds,Form.eval,one]
  linarith only [h]

theorem packedWide108 {v : Fin 4} (P : PackedInput v) (hm : v=1) (table : Fin 49→ℚ)
    (budget : ((packedExteriorFold P (fun c => c.leading+c.middle) ⟨0,0,1,1,0⟩+packedOriginalFold P (fun c => c.leading+c.middle-1) ⟨-1,0,1,1,0⟩:ℤ):ℚ)≤2*P.scalar 6) : positiveBeta1.Holds (packedPoint P hm table) 108 := by
  subst v
  apply semanticWide108 (packedPoint P rfl table) (Table.overlay_zero Table.positiveBeta1.tableSlot table (packedBase P rfl))
  change ((((12 : ℚ) * (packedPoint P rfl table 14)) + ((12 : ℚ) * (packedPoint P rfl table 15)) + ((12 : ℚ) * (packedPoint P rfl table 16)) + ((12 : ℚ) * (packedPoint P rfl table 17)) + ((12 : ℚ) * (packedPoint P rfl table 18)) + ((12 : ℚ) * (packedPoint P rfl table 19)) + ((12 : ℚ) * (packedPoint P rfl table 20)) + ((12 : ℚ) * (packedPoint P rfl table 21)) + ((9 : ℚ) * (packedPoint P rfl table 22)) + ((9 : ℚ) * (packedPoint P rfl table 23)) + ((9 : ℚ) * (packedPoint P rfl table 24)) + ((9 : ℚ) * (packedPoint P rfl table 25)) + ((9 : ℚ) * (packedPoint P rfl table 26)) + ((7 : ℚ) * (packedPoint P rfl table 27)) + ((7 : ℚ) * (packedPoint P rfl table 28)) + ((7 : ℚ) * (packedPoint P rfl table 29)) + ((7 : ℚ) * (packedPoint P rfl table 30)) + ((9 : ℚ) * (packedPoint P rfl table 31)) + ((4 : ℚ) * (packedPoint P rfl table 32)) + ((4 : ℚ) * (packedPoint P rfl table 33)) + ((4 : ℚ) * (packedPoint P rfl table 34)) + ((4 : ℚ) * (packedPoint P rfl table 35)) + ((2 : ℚ) * (packedPoint P rfl table 36)) + ((4 : ℚ) * (packedPoint P rfl table 37)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 45)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 46)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 51)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 52)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 57)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 58)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 63)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 64)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 69)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 70)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 75)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 76)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 81)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 82)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 87)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 88)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 93)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 94)) + ((11 : ℚ) * (packedPoint P rfl table 133)) + ((9 : ℚ) * (packedPoint P rfl table 134)) + ((9 : ℚ) * (packedPoint P rfl table 135)) + ((9 : ℚ) * (packedPoint P rfl table 136)) + ((9 : ℚ) * (packedPoint P rfl table 137)) + ((9 : ℚ) * (packedPoint P rfl table 138)) + ((9 : ℚ) * (packedPoint P rfl table 139)) + ((7 : ℚ) * (packedPoint P rfl table 140)) + ((7 : ℚ) * (packedPoint P rfl table 141)) + ((7 : ℚ) * (packedPoint P rfl table 142)) + ((7 : ℚ) * (packedPoint P rfl table 143)) + ((9 : ℚ) * (packedPoint P rfl table 144)) + ((4 : ℚ) * (packedPoint P rfl table 145)) + ((4 : ℚ) * (packedPoint P rfl table 146)) + ((4 : ℚ) * (packedPoint P rfl table 147)) + ((2 : ℚ) * (packedPoint P rfl table 148)) + ((2 : ℚ) * (packedPoint P rfl table 149)) + ((7 : ℚ) * (packedPoint P rfl table 150)) + ((5 : ℚ) * (packedPoint P rfl table 153)) + ((3 : ℚ) * (packedPoint P rfl table 156)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 160)) + (((-1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 158)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 161)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 166)) + (((-1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 164)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 167)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 172)) + (((-1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 170)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 173)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 178)) + (((-1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 176)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 179)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 184)) + (((-1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 182)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 185)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 190)) + (((-1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 188)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 191)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 196)) + (((-1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 194)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 197)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 202)) + (((-1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 200)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 203)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 208)) + (((-1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 206)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 209)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 214)) + (((-1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 212)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 215)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 220)) + (((-1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 218)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 221)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 226)) + (((-1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 224)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 227)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 232)) + (((-1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 230)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 233)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 238)) + (((-1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 236)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 239)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 244)) + (((-1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 242)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 245)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 250)) + (((-1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 248)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 251)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 256)) + (((-1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 254)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 257)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 262)) + (((-1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 260)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 263)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 268)) + (((-1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 266)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 269)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 274)) + (((-1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 272)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 275)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 280)) + (((-1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 278)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 281)) + ((11 : ℚ) * (packedPoint P rfl table 310)) + ((10 : ℚ) * (packedPoint P rfl table 311)) + ((10 : ℚ) * (packedPoint P rfl table 312)) + ((10 : ℚ) * (packedPoint P rfl table 313)) + ((10 : ℚ) * (packedPoint P rfl table 314)) + ((10 : ℚ) * (packedPoint P rfl table 315)) + ((10 : ℚ) * (packedPoint P rfl table 316)) + ((11 : ℚ) * (packedPoint P rfl table 317)) + ((11 : ℚ) * (packedPoint P rfl table 318)) + ((7 : ℚ) * (packedPoint P rfl table 319)) + ((7 : ℚ) * (packedPoint P rfl table 320)) + ((7 : ℚ) * (packedPoint P rfl table 321)) + ((7 : ℚ) * (packedPoint P rfl table 322)) + ((9 : ℚ) * (packedPoint P rfl table 323)) + ((5 : ℚ) * (packedPoint P rfl table 324)) + ((5 : ℚ) * (packedPoint P rfl table 325)) + ((5 : ℚ) * (packedPoint P rfl table 326)) + ((5 : ℚ) * (packedPoint P rfl table 327)) + ((2 : ℚ) * (packedPoint P rfl table 328)) + ((2 : ℚ) * (packedPoint P rfl table 329)) + ((7 : ℚ) * (packedPoint P rfl table 330)) + ((5 : ℚ) * (packedPoint P rfl table 333)) + ((-1 : ℚ) * (packedPoint P rfl table 334)) + ((3 : ℚ) * (packedPoint P rfl table 336)) + ((-1 : ℚ) * (packedPoint P rfl table 337)) + (packedPoint P rfl table 339) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 342)) + ((-1 : ℚ) * (packedPoint P rfl table 340)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 343)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 348)) + ((-1 : ℚ) * (packedPoint P rfl table 346)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 349)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 354)) + ((-1 : ℚ) * (packedPoint P rfl table 352)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 355)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 360)) + ((-1 : ℚ) * (packedPoint P rfl table 358)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 361)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 366)) + ((-1 : ℚ) * (packedPoint P rfl table 364)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 367)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 372)) + ((-1 : ℚ) * (packedPoint P rfl table 370)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 373)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 378)) + ((-1 : ℚ) * (packedPoint P rfl table 376)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 379)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 384)) + ((-1 : ℚ) * (packedPoint P rfl table 382)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 385)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 390)) + ((-1 : ℚ) * (packedPoint P rfl table 388)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 391)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 396)) + ((-1 : ℚ) * (packedPoint P rfl table 394)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 397)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 402)) + ((-1 : ℚ) * (packedPoint P rfl table 400)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 403)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 408)) + ((-1 : ℚ) * (packedPoint P rfl table 406)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 409)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 414)) + ((-1 : ℚ) * (packedPoint P rfl table 412)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 415)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 420)) + ((-1 : ℚ) * (packedPoint P rfl table 418)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 421)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 426)) + ((-1 : ℚ) * (packedPoint P rfl table 424)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 427)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 432)) + ((-1 : ℚ) * (packedPoint P rfl table 430)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 433)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 438)) + ((-1 : ℚ) * (packedPoint P rfl table 436)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 439)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 444)) + ((-1 : ℚ) * (packedPoint P rfl table 442)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 445)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 450)) + ((-1 : ℚ) * (packedPoint P rfl table 448)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 451)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 456)) + ((-1 : ℚ) * (packedPoint P rfl table 454)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 457)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 462)) + ((-1 : ℚ) * (packedPoint P rfl table 460)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 463)) + ((11 : ℚ) * (packedPoint P rfl table 494)) + ((9 : ℚ) * (packedPoint P rfl table 495)) + ((9 : ℚ) * (packedPoint P rfl table 496)) + ((9 : ℚ) * (packedPoint P rfl table 497)) + ((9 : ℚ) * (packedPoint P rfl table 498)) + ((9 : ℚ) * (packedPoint P rfl table 499)) + ((9 : ℚ) * (packedPoint P rfl table 500)) + ((7 : ℚ) * (packedPoint P rfl table 501)) + ((7 : ℚ) * (packedPoint P rfl table 502)) + ((7 : ℚ) * (packedPoint P rfl table 503)) + ((7 : ℚ) * (packedPoint P rfl table 504)) + ((9 : ℚ) * (packedPoint P rfl table 505)) + ((4 : ℚ) * (packedPoint P rfl table 506)) + ((4 : ℚ) * (packedPoint P rfl table 507)) + ((4 : ℚ) * (packedPoint P rfl table 508)) + ((2 : ℚ) * (packedPoint P rfl table 509)) + ((2 : ℚ) * (packedPoint P rfl table 510)) + ((7 : ℚ) * (packedPoint P rfl table 511)) + ((-1 : ℚ) * (packedPoint P rfl table 512)) + ((5 : ℚ) * (packedPoint P rfl table 514)) + ((-1 : ℚ) * (packedPoint P rfl table 515)) + ((3 : ℚ) * (packedPoint P rfl table 517)) + ((-1 : ℚ) * (packedPoint P rfl table 518)) + (packedPoint P rfl table 520) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 523)) + ((-1 : ℚ) * (packedPoint P rfl table 521)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 524)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 529)) + ((-1 : ℚ) * (packedPoint P rfl table 527)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 530)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 535)) + ((-1 : ℚ) * (packedPoint P rfl table 533)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 536)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 541)) + ((-1 : ℚ) * (packedPoint P rfl table 539)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 542)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 547)) + ((-1 : ℚ) * (packedPoint P rfl table 545)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 548)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 553)) + ((-1 : ℚ) * (packedPoint P rfl table 551)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 554)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 559)) + ((-1 : ℚ) * (packedPoint P rfl table 557)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 560)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 565)) + ((-1 : ℚ) * (packedPoint P rfl table 563)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 566)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 571)) + ((-1 : ℚ) * (packedPoint P rfl table 569)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 572)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 577)) + ((-1 : ℚ) * (packedPoint P rfl table 575)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 578)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 583)) + ((-1 : ℚ) * (packedPoint P rfl table 581)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 584)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 589)) + ((-1 : ℚ) * (packedPoint P rfl table 587)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 590)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 595)) + ((-1 : ℚ) * (packedPoint P rfl table 593)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 596)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 601)) + ((-1 : ℚ) * (packedPoint P rfl table 599)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 602)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 607)) + ((-1 : ℚ) * (packedPoint P rfl table 605)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 608)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 613)) + ((-1 : ℚ) * (packedPoint P rfl table 611)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 614)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 619)) + ((-1 : ℚ) * (packedPoint P rfl table 617)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 620)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 625)) + ((-1 : ℚ) * (packedPoint P rfl table 623)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 626)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 631)) + ((-1 : ℚ) * (packedPoint P rfl table 629)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 632)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 637)) + ((-1 : ℚ) * (packedPoint P rfl table 635)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 638)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 643)) + ((-1 : ℚ) * (packedPoint P rfl table 641)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 644))) ≤ (packedPoint P rfl table 6))
  have at494 : packedPoint P rfl table 494=(P.nodeColumn .B ⟨0,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=494 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (494:ℕ)≠0),dite_eq_right none]
    rfl
  have at495 : packedPoint P rfl table 495=(P.nodeColumn .B ⟨1,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=495 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (495:ℕ)≠0),dite_eq_right none]
    rfl
  have at504 : packedPoint P rfl table 504=(P.nodeColumn .B ⟨10,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=504 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (504:ℕ)≠0),dite_eq_right none]
    rfl
  have at505 : packedPoint P rfl table 505=(P.nodeColumn .B ⟨11,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=505 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (505:ℕ)≠0),dite_eq_right none]
    rfl
  have at506 : packedPoint P rfl table 506=(P.nodeColumn .B ⟨12,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=506 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (506:ℕ)≠0),dite_eq_right none]
    rfl
  have at507 : packedPoint P rfl table 507=(P.nodeColumn .B ⟨13,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=507 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (507:ℕ)≠0),dite_eq_right none]
    rfl
  have at508 : packedPoint P rfl table 508=(P.nodeColumn .B ⟨14,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=508 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (508:ℕ)≠0),dite_eq_right none]
    rfl
  have at509 : packedPoint P rfl table 509=(P.nodeColumn .B ⟨15,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=509 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (509:ℕ)≠0),dite_eq_right none]
    rfl
  have at510 : packedPoint P rfl table 510=(P.nodeColumn .B ⟨16,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=510 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (510:ℕ)≠0),dite_eq_right none]
    rfl
  have at511 : packedPoint P rfl table 511=(P.nodeColumn .B ⟨17,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=511 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (511:ℕ)≠0),dite_eq_right none]
    rfl
  have at512 : packedPoint P rfl table 512=(P.nodeColumn .B ⟨18,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=512 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (512:ℕ)≠0),dite_eq_right none]
    rfl
  have at496 : packedPoint P rfl table 496=(P.nodeColumn .B ⟨2,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=496 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (496:ℕ)≠0),dite_eq_right none]
    rfl
  have at514 : packedPoint P rfl table 514=(P.nodeColumn .B ⟨20,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=514 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (514:ℕ)≠0),dite_eq_right none]
    rfl
  have at515 : packedPoint P rfl table 515=(P.nodeColumn .B ⟨21,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=515 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (515:ℕ)≠0),dite_eq_right none]
    rfl
  have at517 : packedPoint P rfl table 517=(P.nodeColumn .B ⟨23,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=517 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (517:ℕ)≠0),dite_eq_right none]
    rfl
  have at518 : packedPoint P rfl table 518=(P.nodeColumn .B ⟨24,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=518 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (518:ℕ)≠0),dite_eq_right none]
    rfl
  have at520 : packedPoint P rfl table 520=(P.nodeColumn .B ⟨26,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=520 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (520:ℕ)≠0),dite_eq_right none]
    rfl
  have at497 : packedPoint P rfl table 497=(P.nodeColumn .B ⟨3,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=497 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (497:ℕ)≠0),dite_eq_right none]
    rfl
  have at498 : packedPoint P rfl table 498=(P.nodeColumn .B ⟨4,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=498 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (498:ℕ)≠0),dite_eq_right none]
    rfl
  have at499 : packedPoint P rfl table 499=(P.nodeColumn .B ⟨5,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=499 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (499:ℕ)≠0),dite_eq_right none]
    rfl
  have at500 : packedPoint P rfl table 500=(P.nodeColumn .B ⟨6,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=500 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (500:ℕ)≠0),dite_eq_right none]
    rfl
  have at501 : packedPoint P rfl table 501=(P.nodeColumn .B ⟨7,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=501 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (501:ℕ)≠0),dite_eq_right none]
    rfl
  have at502 : packedPoint P rfl table 502=(P.nodeColumn .B ⟨8,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=502 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (502:ℕ)≠0),dite_eq_right none]
    rfl
  have at503 : packedPoint P rfl table 503=(P.nodeColumn .B ⟨9,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=503 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (503:ℕ)≠0),dite_eq_right none]
    rfl
  have at133 : packedPoint P rfl table 133=(P.nodeColumn .H ⟨0,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=133 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (133:ℕ)≠0),dite_eq_right none]
    rfl
  have at134 : packedPoint P rfl table 134=(P.nodeColumn .H ⟨1,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=134 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (134:ℕ)≠0),dite_eq_right none]
    rfl
  have at143 : packedPoint P rfl table 143=(P.nodeColumn .H ⟨10,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=143 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (143:ℕ)≠0),dite_eq_right none]
    rfl
  have at144 : packedPoint P rfl table 144=(P.nodeColumn .H ⟨11,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=144 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (144:ℕ)≠0),dite_eq_right none]
    rfl
  have at145 : packedPoint P rfl table 145=(P.nodeColumn .H ⟨12,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=145 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (145:ℕ)≠0),dite_eq_right none]
    rfl
  have at146 : packedPoint P rfl table 146=(P.nodeColumn .H ⟨13,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=146 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (146:ℕ)≠0),dite_eq_right none]
    rfl
  have at147 : packedPoint P rfl table 147=(P.nodeColumn .H ⟨14,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=147 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (147:ℕ)≠0),dite_eq_right none]
    rfl
  have at148 : packedPoint P rfl table 148=(P.nodeColumn .H ⟨15,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=148 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (148:ℕ)≠0),dite_eq_right none]
    rfl
  have at149 : packedPoint P rfl table 149=(P.nodeColumn .H ⟨16,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=149 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (149:ℕ)≠0),dite_eq_right none]
    rfl
  have at150 : packedPoint P rfl table 150=(P.nodeColumn .H ⟨17,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=150 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (150:ℕ)≠0),dite_eq_right none]
    rfl
  have at135 : packedPoint P rfl table 135=(P.nodeColumn .H ⟨2,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=135 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (135:ℕ)≠0),dite_eq_right none]
    rfl
  have at153 : packedPoint P rfl table 153=(P.nodeColumn .H ⟨20,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=153 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (153:ℕ)≠0),dite_eq_right none]
    rfl
  have at156 : packedPoint P rfl table 156=(P.nodeColumn .H ⟨23,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=156 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (156:ℕ)≠0),dite_eq_right none]
    rfl
  have at136 : packedPoint P rfl table 136=(P.nodeColumn .H ⟨3,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=136 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (136:ℕ)≠0),dite_eq_right none]
    rfl
  have at137 : packedPoint P rfl table 137=(P.nodeColumn .H ⟨4,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=137 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (137:ℕ)≠0),dite_eq_right none]
    rfl
  have at138 : packedPoint P rfl table 138=(P.nodeColumn .H ⟨5,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=138 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (138:ℕ)≠0),dite_eq_right none]
    rfl
  have at139 : packedPoint P rfl table 139=(P.nodeColumn .H ⟨6,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=139 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (139:ℕ)≠0),dite_eq_right none]
    rfl
  have at140 : packedPoint P rfl table 140=(P.nodeColumn .H ⟨7,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=140 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (140:ℕ)≠0),dite_eq_right none]
    rfl
  have at141 : packedPoint P rfl table 141=(P.nodeColumn .H ⟨8,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=141 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (141:ℕ)≠0),dite_eq_right none]
    rfl
  have at142 : packedPoint P rfl table 142=(P.nodeColumn .H ⟨9,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=142 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (142:ℕ)≠0),dite_eq_right none]
    rfl
  have at310 : packedPoint P rfl table 310=(P.nodeColumn .T ⟨0,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=310 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (310:ℕ)≠0),dite_eq_right none]
    rfl
  have at311 : packedPoint P rfl table 311=(P.nodeColumn .T ⟨1,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=311 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (311:ℕ)≠0),dite_eq_right none]
    rfl
  have at320 : packedPoint P rfl table 320=(P.nodeColumn .T ⟨10,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=320 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (320:ℕ)≠0),dite_eq_right none]
    rfl
  have at321 : packedPoint P rfl table 321=(P.nodeColumn .T ⟨11,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=321 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (321:ℕ)≠0),dite_eq_right none]
    rfl
  have at322 : packedPoint P rfl table 322=(P.nodeColumn .T ⟨12,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=322 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (322:ℕ)≠0),dite_eq_right none]
    rfl
  have at323 : packedPoint P rfl table 323=(P.nodeColumn .T ⟨13,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=323 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (323:ℕ)≠0),dite_eq_right none]
    rfl
  have at324 : packedPoint P rfl table 324=(P.nodeColumn .T ⟨14,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=324 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (324:ℕ)≠0),dite_eq_right none]
    rfl
  have at325 : packedPoint P rfl table 325=(P.nodeColumn .T ⟨15,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=325 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (325:ℕ)≠0),dite_eq_right none]
    rfl
  have at326 : packedPoint P rfl table 326=(P.nodeColumn .T ⟨16,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=326 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (326:ℕ)≠0),dite_eq_right none]
    rfl
  have at327 : packedPoint P rfl table 327=(P.nodeColumn .T ⟨17,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=327 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (327:ℕ)≠0),dite_eq_right none]
    rfl
  have at328 : packedPoint P rfl table 328=(P.nodeColumn .T ⟨18,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=328 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (328:ℕ)≠0),dite_eq_right none]
    rfl
  have at329 : packedPoint P rfl table 329=(P.nodeColumn .T ⟨19,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=329 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (329:ℕ)≠0),dite_eq_right none]
    rfl
  have at312 : packedPoint P rfl table 312=(P.nodeColumn .T ⟨2,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=312 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (312:ℕ)≠0),dite_eq_right none]
    rfl
  have at330 : packedPoint P rfl table 330=(P.nodeColumn .T ⟨20,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=330 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (330:ℕ)≠0),dite_eq_right none]
    rfl
  have at333 : packedPoint P rfl table 333=(P.nodeColumn .T ⟨23,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=333 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (333:ℕ)≠0),dite_eq_right none]
    rfl
  have at334 : packedPoint P rfl table 334=(P.nodeColumn .T ⟨24,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=334 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (334:ℕ)≠0),dite_eq_right none]
    rfl
  have at336 : packedPoint P rfl table 336=(P.nodeColumn .T ⟨26,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=336 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (336:ℕ)≠0),dite_eq_right none]
    rfl
  have at337 : packedPoint P rfl table 337=(P.nodeColumn .T ⟨27,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=337 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (337:ℕ)≠0),dite_eq_right none]
    rfl
  have at339 : packedPoint P rfl table 339=(P.nodeColumn .T ⟨29,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=339 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (339:ℕ)≠0),dite_eq_right none]
    rfl
  have at313 : packedPoint P rfl table 313=(P.nodeColumn .T ⟨3,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=313 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (313:ℕ)≠0),dite_eq_right none]
    rfl
  have at314 : packedPoint P rfl table 314=(P.nodeColumn .T ⟨4,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=314 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (314:ℕ)≠0),dite_eq_right none]
    rfl
  have at315 : packedPoint P rfl table 315=(P.nodeColumn .T ⟨5,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=315 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (315:ℕ)≠0),dite_eq_right none]
    rfl
  have at316 : packedPoint P rfl table 316=(P.nodeColumn .T ⟨6,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=316 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (316:ℕ)≠0),dite_eq_right none]
    rfl
  have at317 : packedPoint P rfl table 317=(P.nodeColumn .T ⟨7,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=317 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (317:ℕ)≠0),dite_eq_right none]
    rfl
  have at318 : packedPoint P rfl table 318=(P.nodeColumn .T ⟨8,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=318 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (318:ℕ)≠0),dite_eq_right none]
    rfl
  have at319 : packedPoint P rfl table 319=(P.nodeColumn .T ⟨9,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=319 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (319:ℕ)≠0),dite_eq_right none]
    rfl
  have at14 : packedPoint P rfl table 14=(P.extColumn ⟨0,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=14 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (14:ℕ)≠0),dite_eq_right none]
    rfl
  have at15 : packedPoint P rfl table 15=(P.extColumn ⟨1,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=15 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (15:ℕ)≠0),dite_eq_right none]
    rfl
  have at24 : packedPoint P rfl table 24=(P.extColumn ⟨10,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=24 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (24:ℕ)≠0),dite_eq_right none]
    rfl
  have at25 : packedPoint P rfl table 25=(P.extColumn ⟨11,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=25 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (25:ℕ)≠0),dite_eq_right none]
    rfl
  have at26 : packedPoint P rfl table 26=(P.extColumn ⟨12,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=26 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (26:ℕ)≠0),dite_eq_right none]
    rfl
  have at27 : packedPoint P rfl table 27=(P.extColumn ⟨13,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=27 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (27:ℕ)≠0),dite_eq_right none]
    rfl
  have at28 : packedPoint P rfl table 28=(P.extColumn ⟨14,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=28 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (28:ℕ)≠0),dite_eq_right none]
    rfl
  have at29 : packedPoint P rfl table 29=(P.extColumn ⟨15,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=29 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (29:ℕ)≠0),dite_eq_right none]
    rfl
  have at30 : packedPoint P rfl table 30=(P.extColumn ⟨16,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=30 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (30:ℕ)≠0),dite_eq_right none]
    rfl
  have at31 : packedPoint P rfl table 31=(P.extColumn ⟨17,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=31 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (31:ℕ)≠0),dite_eq_right none]
    rfl
  have at32 : packedPoint P rfl table 32=(P.extColumn ⟨18,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=32 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (32:ℕ)≠0),dite_eq_right none]
    rfl
  have at33 : packedPoint P rfl table 33=(P.extColumn ⟨19,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=33 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (33:ℕ)≠0),dite_eq_right none]
    rfl
  have at16 : packedPoint P rfl table 16=(P.extColumn ⟨2,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=16 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (16:ℕ)≠0),dite_eq_right none]
    rfl
  have at34 : packedPoint P rfl table 34=(P.extColumn ⟨20,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=34 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (34:ℕ)≠0),dite_eq_right none]
    rfl
  have at35 : packedPoint P rfl table 35=(P.extColumn ⟨21,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=35 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (35:ℕ)≠0),dite_eq_right none]
    rfl
  have at36 : packedPoint P rfl table 36=(P.extColumn ⟨22,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=36 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (36:ℕ)≠0),dite_eq_right none]
    rfl
  have at37 : packedPoint P rfl table 37=(P.extColumn ⟨23,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=37 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (37:ℕ)≠0),dite_eq_right none]
    rfl
  have at17 : packedPoint P rfl table 17=(P.extColumn ⟨3,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=17 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (17:ℕ)≠0),dite_eq_right none]
    rfl
  have at18 : packedPoint P rfl table 18=(P.extColumn ⟨4,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=18 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (18:ℕ)≠0),dite_eq_right none]
    rfl
  have at19 : packedPoint P rfl table 19=(P.extColumn ⟨5,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=19 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (19:ℕ)≠0),dite_eq_right none]
    rfl
  have at20 : packedPoint P rfl table 20=(P.extColumn ⟨6,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=20 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (20:ℕ)≠0),dite_eq_right none]
    rfl
  have at21 : packedPoint P rfl table 21=(P.extColumn ⟨7,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=21 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (21:ℕ)≠0),dite_eq_right none]
    rfl
  have at22 : packedPoint P rfl table 22=(P.extColumn ⟨8,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=22 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (22:ℕ)≠0),dite_eq_right none]
    rfl
  have at23 : packedPoint P rfl table 23=(P.extColumn ⟨9,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=23 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (23:ℕ)≠0),dite_eq_right none]
    rfl
  have at554 : packedPoint P rfl table 554=((P.originalBucket .largeOrder 2 1).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=554 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (554:ℕ)≠0),dite_eq_right none]
    rfl
  have at548 : packedPoint P rfl table 548=((P.originalBucket .highPole 2 1).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=548 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (548:ℕ)≠0),dite_eq_right none]
    rfl
  have at542 : packedPoint P rfl table 542=((P.originalBucket .remainder 2 1).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=542 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (542:ℕ)≠0),dite_eq_right none]
    rfl
  have at572 : packedPoint P rfl table 572=((P.originalBucket .largeOrder 2 2).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=572 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (572:ℕ)≠0),dite_eq_right none]
    rfl
  have at566 : packedPoint P rfl table 566=((P.originalBucket .highPole 2 2).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=566 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (566:ℕ)≠0),dite_eq_right none]
    rfl
  have at560 : packedPoint P rfl table 560=((P.originalBucket .remainder 2 2).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=560 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (560:ℕ)≠0),dite_eq_right none]
    rfl
  have at590 : packedPoint P rfl table 590=((P.originalBucket .largeOrder 2 3).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=590 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (590:ℕ)≠0),dite_eq_right none]
    rfl
  have at584 : packedPoint P rfl table 584=((P.originalBucket .highPole 2 3).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=584 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (584:ℕ)≠0),dite_eq_right none]
    rfl
  have at578 : packedPoint P rfl table 578=((P.originalBucket .remainder 2 3).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=578 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (578:ℕ)≠0),dite_eq_right none]
    rfl
  have at608 : packedPoint P rfl table 608=((P.originalBucket .largeOrder 2 4).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=608 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (608:ℕ)≠0),dite_eq_right none]
    rfl
  have at602 : packedPoint P rfl table 602=((P.originalBucket .highPole 2 4).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=602 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (602:ℕ)≠0),dite_eq_right none]
    rfl
  have at596 : packedPoint P rfl table 596=((P.originalBucket .remainder 2 4).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=596 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (596:ℕ)≠0),dite_eq_right none]
    rfl
  have at626 : packedPoint P rfl table 626=((P.originalBucket .largeOrder 2 5).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=626 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (626:ℕ)≠0),dite_eq_right none]
    rfl
  have at620 : packedPoint P rfl table 620=((P.originalBucket .highPole 2 5).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=620 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (620:ℕ)≠0),dite_eq_right none]
    rfl
  have at614 : packedPoint P rfl table 614=((P.originalBucket .remainder 2 5).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=614 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (614:ℕ)≠0),dite_eq_right none]
    rfl
  have at644 : packedPoint P rfl table 644=((P.originalBucket .largeOrder 2 6).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=644 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (644:ℕ)≠0),dite_eq_right none]
    rfl
  have at638 : packedPoint P rfl table 638=((P.originalBucket .highPole 2 6).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=638 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (638:ℕ)≠0),dite_eq_right none]
    rfl
  have at632 : packedPoint P rfl table 632=((P.originalBucket .remainder 2 6).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=632 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (632:ℕ)≠0),dite_eq_right none]
    rfl
  have at536 : packedPoint P rfl table 536=((P.originalBucket .largeOrder 2 0).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=536 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (536:ℕ)≠0),dite_eq_right none]
    rfl
  have at530 : packedPoint P rfl table 530=((P.originalBucket .highPole 2 0).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=530 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (530:ℕ)≠0),dite_eq_right none]
    rfl
  have at524 : packedPoint P rfl table 524=((P.originalBucket .remainder 2 0).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=524 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (524:ℕ)≠0),dite_eq_right none]
    rfl
  have at191 : packedPoint P rfl table 191=((P.originalBucket .largeOrder 0 1).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=191 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (191:ℕ)≠0),dite_eq_right none]
    rfl
  have at185 : packedPoint P rfl table 185=((P.originalBucket .highPole 0 1).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=185 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (185:ℕ)≠0),dite_eq_right none]
    rfl
  have at179 : packedPoint P rfl table 179=((P.originalBucket .remainder 0 1).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=179 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (179:ℕ)≠0),dite_eq_right none]
    rfl
  have at209 : packedPoint P rfl table 209=((P.originalBucket .largeOrder 0 2).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=209 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (209:ℕ)≠0),dite_eq_right none]
    rfl
  have at203 : packedPoint P rfl table 203=((P.originalBucket .highPole 0 2).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=203 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (203:ℕ)≠0),dite_eq_right none]
    rfl
  have at197 : packedPoint P rfl table 197=((P.originalBucket .remainder 0 2).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=197 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (197:ℕ)≠0),dite_eq_right none]
    rfl
  have at173 : packedPoint P rfl table 173=((P.originalBucket .largeOrder 0 0).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=173 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (173:ℕ)≠0),dite_eq_right none]
    rfl
  have at167 : packedPoint P rfl table 167=((P.originalBucket .highPole 0 0).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=167 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (167:ℕ)≠0),dite_eq_right none]
    rfl
  have at161 : packedPoint P rfl table 161=((P.originalBucket .remainder 0 0).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=161 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (161:ℕ)≠0),dite_eq_right none]
    rfl
  have at227 : packedPoint P rfl table 227=((P.originalBucket .largeOrder 0 3).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=227 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (227:ℕ)≠0),dite_eq_right none]
    rfl
  have at221 : packedPoint P rfl table 221=((P.originalBucket .highPole 0 3).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=221 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (221:ℕ)≠0),dite_eq_right none]
    rfl
  have at215 : packedPoint P rfl table 215=((P.originalBucket .remainder 0 3).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=215 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (215:ℕ)≠0),dite_eq_right none]
    rfl
  have at245 : packedPoint P rfl table 245=((P.originalBucket .largeOrder 0 4).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=245 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (245:ℕ)≠0),dite_eq_right none]
    rfl
  have at239 : packedPoint P rfl table 239=((P.originalBucket .highPole 0 4).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=239 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (239:ℕ)≠0),dite_eq_right none]
    rfl
  have at233 : packedPoint P rfl table 233=((P.originalBucket .remainder 0 4).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=233 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (233:ℕ)≠0),dite_eq_right none]
    rfl
  have at263 : packedPoint P rfl table 263=((P.originalBucket .largeOrder 0 5).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=263 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (263:ℕ)≠0),dite_eq_right none]
    rfl
  have at257 : packedPoint P rfl table 257=((P.originalBucket .highPole 0 5).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=257 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (257:ℕ)≠0),dite_eq_right none]
    rfl
  have at251 : packedPoint P rfl table 251=((P.originalBucket .remainder 0 5).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=251 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (251:ℕ)≠0),dite_eq_right none]
    rfl
  have at281 : packedPoint P rfl table 281=((P.originalBucket .largeOrder 0 6).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=281 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (281:ℕ)≠0),dite_eq_right none]
    rfl
  have at275 : packedPoint P rfl table 275=((P.originalBucket .highPole 0 6).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=275 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (275:ℕ)≠0),dite_eq_right none]
    rfl
  have at269 : packedPoint P rfl table 269=((P.originalBucket .remainder 0 6).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=269 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (269:ℕ)≠0),dite_eq_right none]
    rfl
  have at373 : packedPoint P rfl table 373=((P.originalBucket .largeOrder 1 1).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=373 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (373:ℕ)≠0),dite_eq_right none]
    rfl
  have at367 : packedPoint P rfl table 367=((P.originalBucket .highPole 1 1).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=367 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (367:ℕ)≠0),dite_eq_right none]
    rfl
  have at361 : packedPoint P rfl table 361=((P.originalBucket .remainder 1 1).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=361 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (361:ℕ)≠0),dite_eq_right none]
    rfl
  have at391 : packedPoint P rfl table 391=((P.originalBucket .largeOrder 1 2).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=391 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (391:ℕ)≠0),dite_eq_right none]
    rfl
  have at385 : packedPoint P rfl table 385=((P.originalBucket .highPole 1 2).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=385 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (385:ℕ)≠0),dite_eq_right none]
    rfl
  have at379 : packedPoint P rfl table 379=((P.originalBucket .remainder 1 2).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=379 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (379:ℕ)≠0),dite_eq_right none]
    rfl
  have at355 : packedPoint P rfl table 355=((P.originalBucket .largeOrder 1 0).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=355 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (355:ℕ)≠0),dite_eq_right none]
    rfl
  have at349 : packedPoint P rfl table 349=((P.originalBucket .highPole 1 0).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=349 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (349:ℕ)≠0),dite_eq_right none]
    rfl
  have at343 : packedPoint P rfl table 343=((P.originalBucket .remainder 1 0).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=343 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (343:ℕ)≠0),dite_eq_right none]
    rfl
  have at409 : packedPoint P rfl table 409=((P.originalBucket .largeOrder 1 3).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=409 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (409:ℕ)≠0),dite_eq_right none]
    rfl
  have at403 : packedPoint P rfl table 403=((P.originalBucket .highPole 1 3).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=403 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (403:ℕ)≠0),dite_eq_right none]
    rfl
  have at397 : packedPoint P rfl table 397=((P.originalBucket .remainder 1 3).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=397 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (397:ℕ)≠0),dite_eq_right none]
    rfl
  have at427 : packedPoint P rfl table 427=((P.originalBucket .largeOrder 1 4).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=427 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (427:ℕ)≠0),dite_eq_right none]
    rfl
  have at421 : packedPoint P rfl table 421=((P.originalBucket .highPole 1 4).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=421 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (421:ℕ)≠0),dite_eq_right none]
    rfl
  have at415 : packedPoint P rfl table 415=((P.originalBucket .remainder 1 4).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=415 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (415:ℕ)≠0),dite_eq_right none]
    rfl
  have at445 : packedPoint P rfl table 445=((P.originalBucket .largeOrder 1 5).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=445 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (445:ℕ)≠0),dite_eq_right none]
    rfl
  have at439 : packedPoint P rfl table 439=((P.originalBucket .highPole 1 5).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=439 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (439:ℕ)≠0),dite_eq_right none]
    rfl
  have at433 : packedPoint P rfl table 433=((P.originalBucket .remainder 1 5).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=433 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (433:ℕ)≠0),dite_eq_right none]
    rfl
  have at463 : packedPoint P rfl table 463=((P.originalBucket .largeOrder 1 6).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=463 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (463:ℕ)≠0),dite_eq_right none]
    rfl
  have at457 : packedPoint P rfl table 457=((P.originalBucket .highPole 1 6).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=457 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (457:ℕ)≠0),dite_eq_right none]
    rfl
  have at451 : packedPoint P rfl table 451=((P.originalBucket .remainder 1 6).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=451 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (451:ℕ)≠0),dite_eq_right none]
    rfl
  have at58 : packedPoint P rfl table 58=((P.exteriorBucket .largeOrder 0).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=58 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (58:ℕ)≠0),dite_eq_right none]
    rfl
  have at76 : packedPoint P rfl table 76=((P.exteriorBucket .largeOrder 1).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=76 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (76:ℕ)≠0),dite_eq_right none]
    rfl
  have at94 : packedPoint P rfl table 94=((P.exteriorBucket .largeOrder 2).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=94 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (94:ℕ)≠0),dite_eq_right none]
    rfl
  have at52 : packedPoint P rfl table 52=((P.exteriorBucket .highPole 0).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=52 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (52:ℕ)≠0),dite_eq_right none]
    rfl
  have at70 : packedPoint P rfl table 70=((P.exteriorBucket .highPole 1).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=70 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (70:ℕ)≠0),dite_eq_right none]
    rfl
  have at88 : packedPoint P rfl table 88=((P.exteriorBucket .highPole 2).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=88 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (88:ℕ)≠0),dite_eq_right none]
    rfl
  have at46 : packedPoint P rfl table 46=((P.exteriorBucket .remainder 0).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=46 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (46:ℕ)≠0),dite_eq_right none]
    rfl
  have at64 : packedPoint P rfl table 64=((P.exteriorBucket .remainder 1).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=64 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (64:ℕ)≠0),dite_eq_right none]
    rfl
  have at82 : packedPoint P rfl table 82=((P.exteriorBucket .remainder 2).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=82 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (82:ℕ)≠0),dite_eq_right none]
    rfl
  have at551 : packedPoint P rfl table 551=((P.originalBucket .largeOrder 2 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=551 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (551:ℕ)≠0),dite_eq_right none]
    rfl
  have at545 : packedPoint P rfl table 545=((P.originalBucket .highPole 2 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=545 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (545:ℕ)≠0),dite_eq_right none]
    rfl
  have at539 : packedPoint P rfl table 539=((P.originalBucket .remainder 2 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=539 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (539:ℕ)≠0),dite_eq_right none]
    rfl
  have at569 : packedPoint P rfl table 569=((P.originalBucket .largeOrder 2 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=569 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (569:ℕ)≠0),dite_eq_right none]
    rfl
  have at563 : packedPoint P rfl table 563=((P.originalBucket .highPole 2 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=563 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (563:ℕ)≠0),dite_eq_right none]
    rfl
  have at557 : packedPoint P rfl table 557=((P.originalBucket .remainder 2 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=557 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (557:ℕ)≠0),dite_eq_right none]
    rfl
  have at587 : packedPoint P rfl table 587=((P.originalBucket .largeOrder 2 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=587 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (587:ℕ)≠0),dite_eq_right none]
    rfl
  have at581 : packedPoint P rfl table 581=((P.originalBucket .highPole 2 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=581 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (581:ℕ)≠0),dite_eq_right none]
    rfl
  have at575 : packedPoint P rfl table 575=((P.originalBucket .remainder 2 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=575 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (575:ℕ)≠0),dite_eq_right none]
    rfl
  have at605 : packedPoint P rfl table 605=((P.originalBucket .largeOrder 2 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=605 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (605:ℕ)≠0),dite_eq_right none]
    rfl
  have at599 : packedPoint P rfl table 599=((P.originalBucket .highPole 2 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=599 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (599:ℕ)≠0),dite_eq_right none]
    rfl
  have at593 : packedPoint P rfl table 593=((P.originalBucket .remainder 2 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=593 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (593:ℕ)≠0),dite_eq_right none]
    rfl
  have at623 : packedPoint P rfl table 623=((P.originalBucket .largeOrder 2 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=623 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (623:ℕ)≠0),dite_eq_right none]
    rfl
  have at617 : packedPoint P rfl table 617=((P.originalBucket .highPole 2 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=617 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (617:ℕ)≠0),dite_eq_right none]
    rfl
  have at611 : packedPoint P rfl table 611=((P.originalBucket .remainder 2 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=611 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (611:ℕ)≠0),dite_eq_right none]
    rfl
  have at641 : packedPoint P rfl table 641=((P.originalBucket .largeOrder 2 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=641 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (641:ℕ)≠0),dite_eq_right none]
    rfl
  have at635 : packedPoint P rfl table 635=((P.originalBucket .highPole 2 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=635 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (635:ℕ)≠0),dite_eq_right none]
    rfl
  have at629 : packedPoint P rfl table 629=((P.originalBucket .remainder 2 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=629 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (629:ℕ)≠0),dite_eq_right none]
    rfl
  have at533 : packedPoint P rfl table 533=((P.originalBucket .largeOrder 2 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=533 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (533:ℕ)≠0),dite_eq_right none]
    rfl
  have at527 : packedPoint P rfl table 527=((P.originalBucket .highPole 2 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=527 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (527:ℕ)≠0),dite_eq_right none]
    rfl
  have at521 : packedPoint P rfl table 521=((P.originalBucket .remainder 2 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=521 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (521:ℕ)≠0),dite_eq_right none]
    rfl
  have at188 : packedPoint P rfl table 188=((P.originalBucket .largeOrder 0 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=188 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (188:ℕ)≠0),dite_eq_right none]
    rfl
  have at182 : packedPoint P rfl table 182=((P.originalBucket .highPole 0 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=182 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (182:ℕ)≠0),dite_eq_right none]
    rfl
  have at176 : packedPoint P rfl table 176=((P.originalBucket .remainder 0 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=176 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (176:ℕ)≠0),dite_eq_right none]
    rfl
  have at206 : packedPoint P rfl table 206=((P.originalBucket .largeOrder 0 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=206 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (206:ℕ)≠0),dite_eq_right none]
    rfl
  have at200 : packedPoint P rfl table 200=((P.originalBucket .highPole 0 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=200 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (200:ℕ)≠0),dite_eq_right none]
    rfl
  have at194 : packedPoint P rfl table 194=((P.originalBucket .remainder 0 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=194 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (194:ℕ)≠0),dite_eq_right none]
    rfl
  have at170 : packedPoint P rfl table 170=((P.originalBucket .largeOrder 0 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=170 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (170:ℕ)≠0),dite_eq_right none]
    rfl
  have at164 : packedPoint P rfl table 164=((P.originalBucket .highPole 0 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=164 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (164:ℕ)≠0),dite_eq_right none]
    rfl
  have at158 : packedPoint P rfl table 158=((P.originalBucket .remainder 0 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=158 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (158:ℕ)≠0),dite_eq_right none]
    rfl
  have at224 : packedPoint P rfl table 224=((P.originalBucket .largeOrder 0 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=224 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (224:ℕ)≠0),dite_eq_right none]
    rfl
  have at218 : packedPoint P rfl table 218=((P.originalBucket .highPole 0 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=218 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (218:ℕ)≠0),dite_eq_right none]
    rfl
  have at212 : packedPoint P rfl table 212=((P.originalBucket .remainder 0 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=212 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (212:ℕ)≠0),dite_eq_right none]
    rfl
  have at242 : packedPoint P rfl table 242=((P.originalBucket .largeOrder 0 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=242 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (242:ℕ)≠0),dite_eq_right none]
    rfl
  have at236 : packedPoint P rfl table 236=((P.originalBucket .highPole 0 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=236 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (236:ℕ)≠0),dite_eq_right none]
    rfl
  have at230 : packedPoint P rfl table 230=((P.originalBucket .remainder 0 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=230 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (230:ℕ)≠0),dite_eq_right none]
    rfl
  have at260 : packedPoint P rfl table 260=((P.originalBucket .largeOrder 0 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=260 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (260:ℕ)≠0),dite_eq_right none]
    rfl
  have at254 : packedPoint P rfl table 254=((P.originalBucket .highPole 0 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=254 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (254:ℕ)≠0),dite_eq_right none]
    rfl
  have at248 : packedPoint P rfl table 248=((P.originalBucket .remainder 0 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=248 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (248:ℕ)≠0),dite_eq_right none]
    rfl
  have at278 : packedPoint P rfl table 278=((P.originalBucket .largeOrder 0 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=278 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (278:ℕ)≠0),dite_eq_right none]
    rfl
  have at272 : packedPoint P rfl table 272=((P.originalBucket .highPole 0 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=272 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (272:ℕ)≠0),dite_eq_right none]
    rfl
  have at266 : packedPoint P rfl table 266=((P.originalBucket .remainder 0 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=266 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (266:ℕ)≠0),dite_eq_right none]
    rfl
  have at370 : packedPoint P rfl table 370=((P.originalBucket .largeOrder 1 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=370 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (370:ℕ)≠0),dite_eq_right none]
    rfl
  have at364 : packedPoint P rfl table 364=((P.originalBucket .highPole 1 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=364 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (364:ℕ)≠0),dite_eq_right none]
    rfl
  have at358 : packedPoint P rfl table 358=((P.originalBucket .remainder 1 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=358 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (358:ℕ)≠0),dite_eq_right none]
    rfl
  have at388 : packedPoint P rfl table 388=((P.originalBucket .largeOrder 1 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=388 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (388:ℕ)≠0),dite_eq_right none]
    rfl
  have at382 : packedPoint P rfl table 382=((P.originalBucket .highPole 1 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=382 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (382:ℕ)≠0),dite_eq_right none]
    rfl
  have at376 : packedPoint P rfl table 376=((P.originalBucket .remainder 1 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=376 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (376:ℕ)≠0),dite_eq_right none]
    rfl
  have at352 : packedPoint P rfl table 352=((P.originalBucket .largeOrder 1 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=352 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (352:ℕ)≠0),dite_eq_right none]
    rfl
  have at346 : packedPoint P rfl table 346=((P.originalBucket .highPole 1 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=346 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (346:ℕ)≠0),dite_eq_right none]
    rfl
  have at340 : packedPoint P rfl table 340=((P.originalBucket .remainder 1 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=340 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (340:ℕ)≠0),dite_eq_right none]
    rfl
  have at406 : packedPoint P rfl table 406=((P.originalBucket .largeOrder 1 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=406 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (406:ℕ)≠0),dite_eq_right none]
    rfl
  have at400 : packedPoint P rfl table 400=((P.originalBucket .highPole 1 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=400 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (400:ℕ)≠0),dite_eq_right none]
    rfl
  have at394 : packedPoint P rfl table 394=((P.originalBucket .remainder 1 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=394 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (394:ℕ)≠0),dite_eq_right none]
    rfl
  have at424 : packedPoint P rfl table 424=((P.originalBucket .largeOrder 1 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=424 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (424:ℕ)≠0),dite_eq_right none]
    rfl
  have at418 : packedPoint P rfl table 418=((P.originalBucket .highPole 1 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=418 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (418:ℕ)≠0),dite_eq_right none]
    rfl
  have at412 : packedPoint P rfl table 412=((P.originalBucket .remainder 1 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=412 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (412:ℕ)≠0),dite_eq_right none]
    rfl
  have at442 : packedPoint P rfl table 442=((P.originalBucket .largeOrder 1 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=442 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (442:ℕ)≠0),dite_eq_right none]
    rfl
  have at436 : packedPoint P rfl table 436=((P.originalBucket .highPole 1 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=436 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (436:ℕ)≠0),dite_eq_right none]
    rfl
  have at430 : packedPoint P rfl table 430=((P.originalBucket .remainder 1 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=430 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (430:ℕ)≠0),dite_eq_right none]
    rfl
  have at460 : packedPoint P rfl table 460=((P.originalBucket .largeOrder 1 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=460 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (460:ℕ)≠0),dite_eq_right none]
    rfl
  have at454 : packedPoint P rfl table 454=((P.originalBucket .highPole 1 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=454 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (454:ℕ)≠0),dite_eq_right none]
    rfl
  have at448 : packedPoint P rfl table 448=((P.originalBucket .remainder 1 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=448 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (448:ℕ)≠0),dite_eq_right none]
    rfl
  have at6 : packedPoint P rfl table 6=P.scalar 6 := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=6 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (6:ℕ)≠0),dite_eq_right none]
    rfl
  have at553 : packedPoint P rfl table 553=((P.originalBucket .largeOrder 2 1).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=553 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (553:ℕ)≠0),dite_eq_right none]
    rfl
  have at547 : packedPoint P rfl table 547=((P.originalBucket .highPole 2 1).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=547 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (547:ℕ)≠0),dite_eq_right none]
    rfl
  have at541 : packedPoint P rfl table 541=((P.originalBucket .remainder 2 1).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=541 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (541:ℕ)≠0),dite_eq_right none]
    rfl
  have at571 : packedPoint P rfl table 571=((P.originalBucket .largeOrder 2 2).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=571 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (571:ℕ)≠0),dite_eq_right none]
    rfl
  have at565 : packedPoint P rfl table 565=((P.originalBucket .highPole 2 2).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=565 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (565:ℕ)≠0),dite_eq_right none]
    rfl
  have at559 : packedPoint P rfl table 559=((P.originalBucket .remainder 2 2).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=559 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (559:ℕ)≠0),dite_eq_right none]
    rfl
  have at589 : packedPoint P rfl table 589=((P.originalBucket .largeOrder 2 3).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=589 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (589:ℕ)≠0),dite_eq_right none]
    rfl
  have at583 : packedPoint P rfl table 583=((P.originalBucket .highPole 2 3).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=583 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (583:ℕ)≠0),dite_eq_right none]
    rfl
  have at577 : packedPoint P rfl table 577=((P.originalBucket .remainder 2 3).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=577 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (577:ℕ)≠0),dite_eq_right none]
    rfl
  have at607 : packedPoint P rfl table 607=((P.originalBucket .largeOrder 2 4).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=607 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (607:ℕ)≠0),dite_eq_right none]
    rfl
  have at601 : packedPoint P rfl table 601=((P.originalBucket .highPole 2 4).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=601 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (601:ℕ)≠0),dite_eq_right none]
    rfl
  have at595 : packedPoint P rfl table 595=((P.originalBucket .remainder 2 4).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=595 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (595:ℕ)≠0),dite_eq_right none]
    rfl
  have at625 : packedPoint P rfl table 625=((P.originalBucket .largeOrder 2 5).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=625 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (625:ℕ)≠0),dite_eq_right none]
    rfl
  have at619 : packedPoint P rfl table 619=((P.originalBucket .highPole 2 5).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=619 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (619:ℕ)≠0),dite_eq_right none]
    rfl
  have at613 : packedPoint P rfl table 613=((P.originalBucket .remainder 2 5).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=613 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (613:ℕ)≠0),dite_eq_right none]
    rfl
  have at643 : packedPoint P rfl table 643=((P.originalBucket .largeOrder 2 6).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=643 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (643:ℕ)≠0),dite_eq_right none]
    rfl
  have at637 : packedPoint P rfl table 637=((P.originalBucket .highPole 2 6).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=637 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (637:ℕ)≠0),dite_eq_right none]
    rfl
  have at631 : packedPoint P rfl table 631=((P.originalBucket .remainder 2 6).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=631 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (631:ℕ)≠0),dite_eq_right none]
    rfl
  have at535 : packedPoint P rfl table 535=((P.originalBucket .largeOrder 2 0).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=535 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (535:ℕ)≠0),dite_eq_right none]
    rfl
  have at529 : packedPoint P rfl table 529=((P.originalBucket .highPole 2 0).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=529 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (529:ℕ)≠0),dite_eq_right none]
    rfl
  have at523 : packedPoint P rfl table 523=((P.originalBucket .remainder 2 0).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=523 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (523:ℕ)≠0),dite_eq_right none]
    rfl
  have at190 : packedPoint P rfl table 190=((P.originalBucket .largeOrder 0 1).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=190 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (190:ℕ)≠0),dite_eq_right none]
    rfl
  have at184 : packedPoint P rfl table 184=((P.originalBucket .highPole 0 1).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=184 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (184:ℕ)≠0),dite_eq_right none]
    rfl
  have at178 : packedPoint P rfl table 178=((P.originalBucket .remainder 0 1).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=178 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (178:ℕ)≠0),dite_eq_right none]
    rfl
  have at208 : packedPoint P rfl table 208=((P.originalBucket .largeOrder 0 2).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=208 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (208:ℕ)≠0),dite_eq_right none]
    rfl
  have at202 : packedPoint P rfl table 202=((P.originalBucket .highPole 0 2).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=202 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (202:ℕ)≠0),dite_eq_right none]
    rfl
  have at196 : packedPoint P rfl table 196=((P.originalBucket .remainder 0 2).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=196 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (196:ℕ)≠0),dite_eq_right none]
    rfl
  have at172 : packedPoint P rfl table 172=((P.originalBucket .largeOrder 0 0).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=172 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (172:ℕ)≠0),dite_eq_right none]
    rfl
  have at166 : packedPoint P rfl table 166=((P.originalBucket .highPole 0 0).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=166 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (166:ℕ)≠0),dite_eq_right none]
    rfl
  have at160 : packedPoint P rfl table 160=((P.originalBucket .remainder 0 0).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=160 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (160:ℕ)≠0),dite_eq_right none]
    rfl
  have at226 : packedPoint P rfl table 226=((P.originalBucket .largeOrder 0 3).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=226 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (226:ℕ)≠0),dite_eq_right none]
    rfl
  have at220 : packedPoint P rfl table 220=((P.originalBucket .highPole 0 3).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=220 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (220:ℕ)≠0),dite_eq_right none]
    rfl
  have at214 : packedPoint P rfl table 214=((P.originalBucket .remainder 0 3).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=214 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (214:ℕ)≠0),dite_eq_right none]
    rfl
  have at244 : packedPoint P rfl table 244=((P.originalBucket .largeOrder 0 4).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=244 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (244:ℕ)≠0),dite_eq_right none]
    rfl
  have at238 : packedPoint P rfl table 238=((P.originalBucket .highPole 0 4).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=238 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (238:ℕ)≠0),dite_eq_right none]
    rfl
  have at232 : packedPoint P rfl table 232=((P.originalBucket .remainder 0 4).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=232 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (232:ℕ)≠0),dite_eq_right none]
    rfl
  have at262 : packedPoint P rfl table 262=((P.originalBucket .largeOrder 0 5).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=262 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (262:ℕ)≠0),dite_eq_right none]
    rfl
  have at256 : packedPoint P rfl table 256=((P.originalBucket .highPole 0 5).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=256 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (256:ℕ)≠0),dite_eq_right none]
    rfl
  have at250 : packedPoint P rfl table 250=((P.originalBucket .remainder 0 5).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=250 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (250:ℕ)≠0),dite_eq_right none]
    rfl
  have at280 : packedPoint P rfl table 280=((P.originalBucket .largeOrder 0 6).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=280 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (280:ℕ)≠0),dite_eq_right none]
    rfl
  have at274 : packedPoint P rfl table 274=((P.originalBucket .highPole 0 6).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=274 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (274:ℕ)≠0),dite_eq_right none]
    rfl
  have at268 : packedPoint P rfl table 268=((P.originalBucket .remainder 0 6).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=268 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (268:ℕ)≠0),dite_eq_right none]
    rfl
  have at372 : packedPoint P rfl table 372=((P.originalBucket .largeOrder 1 1).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=372 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (372:ℕ)≠0),dite_eq_right none]
    rfl
  have at366 : packedPoint P rfl table 366=((P.originalBucket .highPole 1 1).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=366 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (366:ℕ)≠0),dite_eq_right none]
    rfl
  have at360 : packedPoint P rfl table 360=((P.originalBucket .remainder 1 1).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=360 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (360:ℕ)≠0),dite_eq_right none]
    rfl
  have at390 : packedPoint P rfl table 390=((P.originalBucket .largeOrder 1 2).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=390 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (390:ℕ)≠0),dite_eq_right none]
    rfl
  have at384 : packedPoint P rfl table 384=((P.originalBucket .highPole 1 2).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=384 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (384:ℕ)≠0),dite_eq_right none]
    rfl
  have at378 : packedPoint P rfl table 378=((P.originalBucket .remainder 1 2).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=378 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (378:ℕ)≠0),dite_eq_right none]
    rfl
  have at354 : packedPoint P rfl table 354=((P.originalBucket .largeOrder 1 0).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=354 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (354:ℕ)≠0),dite_eq_right none]
    rfl
  have at348 : packedPoint P rfl table 348=((P.originalBucket .highPole 1 0).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=348 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (348:ℕ)≠0),dite_eq_right none]
    rfl
  have at342 : packedPoint P rfl table 342=((P.originalBucket .remainder 1 0).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=342 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (342:ℕ)≠0),dite_eq_right none]
    rfl
  have at408 : packedPoint P rfl table 408=((P.originalBucket .largeOrder 1 3).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=408 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (408:ℕ)≠0),dite_eq_right none]
    rfl
  have at402 : packedPoint P rfl table 402=((P.originalBucket .highPole 1 3).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=402 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (402:ℕ)≠0),dite_eq_right none]
    rfl
  have at396 : packedPoint P rfl table 396=((P.originalBucket .remainder 1 3).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=396 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (396:ℕ)≠0),dite_eq_right none]
    rfl
  have at426 : packedPoint P rfl table 426=((P.originalBucket .largeOrder 1 4).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=426 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (426:ℕ)≠0),dite_eq_right none]
    rfl
  have at420 : packedPoint P rfl table 420=((P.originalBucket .highPole 1 4).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=420 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (420:ℕ)≠0),dite_eq_right none]
    rfl
  have at414 : packedPoint P rfl table 414=((P.originalBucket .remainder 1 4).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=414 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (414:ℕ)≠0),dite_eq_right none]
    rfl
  have at444 : packedPoint P rfl table 444=((P.originalBucket .largeOrder 1 5).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=444 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (444:ℕ)≠0),dite_eq_right none]
    rfl
  have at438 : packedPoint P rfl table 438=((P.originalBucket .highPole 1 5).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=438 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (438:ℕ)≠0),dite_eq_right none]
    rfl
  have at432 : packedPoint P rfl table 432=((P.originalBucket .remainder 1 5).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=432 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (432:ℕ)≠0),dite_eq_right none]
    rfl
  have at462 : packedPoint P rfl table 462=((P.originalBucket .largeOrder 1 6).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=462 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (462:ℕ)≠0),dite_eq_right none]
    rfl
  have at456 : packedPoint P rfl table 456=((P.originalBucket .highPole 1 6).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=456 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (456:ℕ)≠0),dite_eq_right none]
    rfl
  have at450 : packedPoint P rfl table 450=((P.originalBucket .remainder 1 6).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=450 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (450:ℕ)≠0),dite_eq_right none]
    rfl
  have at57 : packedPoint P rfl table 57=((P.exteriorBucket .largeOrder 0).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=57 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (57:ℕ)≠0),dite_eq_right none]
    rfl
  have at75 : packedPoint P rfl table 75=((P.exteriorBucket .largeOrder 1).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=75 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (75:ℕ)≠0),dite_eq_right none]
    rfl
  have at93 : packedPoint P rfl table 93=((P.exteriorBucket .largeOrder 2).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=93 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (93:ℕ)≠0),dite_eq_right none]
    rfl
  have at51 : packedPoint P rfl table 51=((P.exteriorBucket .highPole 0).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=51 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (51:ℕ)≠0),dite_eq_right none]
    rfl
  have at69 : packedPoint P rfl table 69=((P.exteriorBucket .highPole 1).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=69 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (69:ℕ)≠0),dite_eq_right none]
    rfl
  have at87 : packedPoint P rfl table 87=((P.exteriorBucket .highPole 2).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=87 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (87:ℕ)≠0),dite_eq_right none]
    rfl
  have at45 : packedPoint P rfl table 45=((P.exteriorBucket .remainder 0).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=45 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (45:ℕ)≠0),dite_eq_right none]
    rfl
  have at63 : packedPoint P rfl table 63=((P.exteriorBucket .remainder 1).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=63 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (63:ℕ)≠0),dite_eq_right none]
    rfl
  have at81 : packedPoint P rfl table 81=((P.exteriorBucket .remainder 2).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=81 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (81:ℕ)≠0),dite_eq_right none]
    rfl
  simp only [at494,at495,at504,at505,at506,at507,at508,at509,at510,at511,at512,at496,at514,at515,at517,at518,at520,at497,at498,at499,at500,at501,at502,at503,at133,at134,at143,at144,at145,at146,at147,at148,at149,at150,at135,at153,at156,at136,at137,at138,at139,at140,at141,at142,at310,at311,at320,at321,at322,at323,at324,at325,at326,at327,at328,at329,at312,at330,at333,at334,at336,at337,at339,at313,at314,at315,at316,at317,at318,at319,at14,at15,at24,at25,at26,at27,at28,at29,at30,at31,at32,at33,at16,at34,at35,at36,at37,at17,at18,at19,at20,at21,at22,at23,at554,at548,at542,at572,at566,at560,at590,at584,at578,at608,at602,at596,at626,at620,at614,at644,at638,at632,at536,at530,at524,at191,at185,at179,at209,at203,at197,at173,at167,at161,at227,at221,at215,at245,at239,at233,at263,at257,at251,at281,at275,at269,at373,at367,at361,at391,at385,at379,at355,at349,at343,at409,at403,at397,at427,at421,at415,at445,at439,at433,at463,at457,at451,at58,at76,at94,at52,at70,at88,at46,at64,at82,at551,at545,at539,at569,at563,at557,at587,at581,at575,at605,at599,at593,at623,at617,at611,at641,at635,at629,at533,at527,at521,at188,at182,at176,at206,at200,at194,at170,at164,at158,at224,at218,at212,at242,at236,at230,at260,at254,at248,at278,at272,at266,at370,at364,at358,at388,at382,at376,at352,at346,at340,at406,at400,at394,at424,at418,at412,at442,at436,at430,at460,at454,at448,at6,at553,at547,at541,at571,at565,at559,at589,at583,at577,at607,at601,at595,at625,at619,at613,at643,at637,at631,at535,at529,at523,at190,at184,at178,at208,at202,at196,at172,at166,at160,at226,at220,at214,at244,at238,at232,at262,at256,at250,at280,at274,at268,at372,at366,at360,at390,at384,at378,at354,at348,at342,at408,at402,at396,at426,at420,at414,at444,at438,at432,at462,at456,at450,at57,at75,at93,at51,at69,at87,at45,at63,at81]
  simp only [packedExcess,packedOriginalCost,packedOriginalCount,packedExteriorFold,packedOriginalFold,
    packedPoleLeading,packedPoleR,packedPoleEven,packedEligibleHigh] at budget
  rw [sumOriginalKinds P (fun c => c.leading+c.middle-1)] at budget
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
  try simp only [sum_fin3,sum_fin7,sum_fin32,sum_fin66,finiteSum25,finiteSum27,finiteSum29,finiteSum30] at budget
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
  try rw [asNumeral66_40] at budget
  try rw [asNumeral66_39] at budget
  try rw [asNumeral66_38] at budget
  try rw [asNumeral66_37] at budget
  try rw [asNumeral66_36] at budget
  try rw [asNumeral66_35] at budget
  try rw [asNumeral66_34] at budget
  try rw [asNumeral66_33] at budget
  try rw [asNumeral66_32] at budget
  try rw [asNumeral32_31] at budget
  try rw [asNumeral66_31] at budget
  try rw [asNumeral32_30] at budget
  try rw [asNumeral66_30] at budget
  try rw [asNumeral30_29] at budget
  try rw [asNumeral32_29] at budget
  try rw [asNumeral66_29] at budget
  try rw [asNumeral29_28] at budget
  try rw [asNumeral30_28] at budget
  try rw [asNumeral32_28] at budget
  try rw [asNumeral66_28] at budget
  try rw [asNumeral29_27] at budget
  try rw [asNumeral30_27] at budget
  try rw [asNumeral32_27] at budget
  try rw [asNumeral66_27] at budget
  try rw [asNumeral27_26] at budget
  try rw [asNumeral29_26] at budget
  try rw [asNumeral30_26] at budget
  try rw [asNumeral32_26] at budget
  try rw [asNumeral66_26] at budget
  try rw [asNumeral27_25] at budget
  try rw [asNumeral29_25] at budget
  try rw [asNumeral30_25] at budget
  try rw [asNumeral32_25] at budget
  try rw [asNumeral66_25] at budget
  try rw [asNumeral25_24] at budget
  try rw [asNumeral27_24] at budget
  try rw [asNumeral29_24] at budget
  try rw [asNumeral30_24] at budget
  try rw [asNumeral32_24] at budget
  try rw [asNumeral66_24] at budget
  try rw [asNumeral25_23] at budget
  try rw [asNumeral27_23] at budget
  try rw [asNumeral29_23] at budget
  try rw [asNumeral30_23] at budget
  try rw [asNumeral32_23] at budget
  try rw [asNumeral66_23] at budget
  try rw [asNumeral25_22] at budget
  try rw [asNumeral27_22] at budget
  try rw [asNumeral29_22] at budget
  try rw [asNumeral30_22] at budget
  try rw [asNumeral32_22] at budget
  try rw [asNumeral66_22] at budget
  try rw [asNumeral25_21] at budget
  try rw [asNumeral27_21] at budget
  try rw [asNumeral29_21] at budget
  try rw [asNumeral30_21] at budget
  try rw [asNumeral32_21] at budget
  try rw [asNumeral66_21] at budget
  try rw [asNumeral25_20] at budget
  try rw [asNumeral27_20] at budget
  try rw [asNumeral29_20] at budget
  try rw [asNumeral30_20] at budget
  try rw [asNumeral32_20] at budget
  try rw [asNumeral66_20] at budget
  try rw [asNumeral25_19] at budget
  try rw [asNumeral27_19] at budget
  try rw [asNumeral29_19] at budget
  try rw [asNumeral30_19] at budget
  try rw [asNumeral32_19] at budget
  try rw [asNumeral66_19] at budget
  try rw [asNumeral25_18] at budget
  try rw [asNumeral27_18] at budget
  try rw [asNumeral29_18] at budget
  try rw [asNumeral30_18] at budget
  try rw [asNumeral32_18] at budget
  try rw [asNumeral66_18] at budget
  try rw [asNumeral25_17] at budget
  try rw [asNumeral27_17] at budget
  try rw [asNumeral29_17] at budget
  try rw [asNumeral30_17] at budget
  try rw [asNumeral32_17] at budget
  try rw [asNumeral66_17] at budget
  try rw [asNumeral25_16] at budget
  try rw [asNumeral27_16] at budget
  try rw [asNumeral29_16] at budget
  try rw [asNumeral30_16] at budget
  try rw [asNumeral32_16] at budget
  try rw [asNumeral66_16] at budget
  try rw [asNumeral25_15] at budget
  try rw [asNumeral27_15] at budget
  try rw [asNumeral29_15] at budget
  try rw [asNumeral30_15] at budget
  try rw [asNumeral32_15] at budget
  try rw [asNumeral66_15] at budget
  try rw [asNumeral25_14] at budget
  try rw [asNumeral27_14] at budget
  try rw [asNumeral29_14] at budget
  try rw [asNumeral30_14] at budget
  try rw [asNumeral32_14] at budget
  try rw [asNumeral66_14] at budget
  try rw [asNumeral25_13] at budget
  try rw [asNumeral27_13] at budget
  try rw [asNumeral29_13] at budget
  try rw [asNumeral30_13] at budget
  try rw [asNumeral32_13] at budget
  try rw [asNumeral66_13] at budget
  try rw [asNumeral25_12] at budget
  try rw [asNumeral27_12] at budget
  try rw [asNumeral29_12] at budget
  try rw [asNumeral30_12] at budget
  try rw [asNumeral32_12] at budget
  try rw [asNumeral66_12] at budget
  try rw [asNumeral25_11] at budget
  try rw [asNumeral27_11] at budget
  try rw [asNumeral29_11] at budget
  try rw [asNumeral30_11] at budget
  try rw [asNumeral32_11] at budget
  try rw [asNumeral66_11] at budget
  try rw [asNumeral25_10] at budget
  try rw [asNumeral27_10] at budget
  try rw [asNumeral29_10] at budget
  try rw [asNumeral30_10] at budget
  try rw [asNumeral32_10] at budget
  try rw [asNumeral66_10] at budget
  try rw [asNumeral25_9] at budget
  try rw [asNumeral27_9] at budget
  try rw [asNumeral29_9] at budget
  try rw [asNumeral30_9] at budget
  try rw [asNumeral32_9] at budget
  try rw [asNumeral66_9] at budget
  try rw [asNumeral25_8] at budget
  try rw [asNumeral27_8] at budget
  try rw [asNumeral29_8] at budget
  try rw [asNumeral30_8] at budget
  try rw [asNumeral32_8] at budget
  try rw [asNumeral66_8] at budget
  try rw [asNumeral25_7] at budget
  try rw [asNumeral27_7] at budget
  try rw [asNumeral29_7] at budget
  try rw [asNumeral30_7] at budget
  try rw [asNumeral32_7] at budget
  try rw [asNumeral66_7] at budget
  try rw [asNumeral7_6] at budget
  try rw [asNumeral25_6] at budget
  try rw [asNumeral27_6] at budget
  try rw [asNumeral29_6] at budget
  try rw [asNumeral30_6] at budget
  try rw [asNumeral32_6] at budget
  try rw [asNumeral66_6] at budget
  try rw [asNumeral7_5] at budget
  try rw [asNumeral25_5] at budget
  try rw [asNumeral27_5] at budget
  try rw [asNumeral29_5] at budget
  try rw [asNumeral30_5] at budget
  try rw [asNumeral32_5] at budget
  try rw [asNumeral66_5] at budget
  try rw [asNumeral7_4] at budget
  try rw [asNumeral25_4] at budget
  try rw [asNumeral27_4] at budget
  try rw [asNumeral29_4] at budget
  try rw [asNumeral30_4] at budget
  try rw [asNumeral32_4] at budget
  try rw [asNumeral66_4] at budget
  try rw [asNumeral7_3] at budget
  try rw [asNumeral25_3] at budget
  try rw [asNumeral27_3] at budget
  try rw [asNumeral29_3] at budget
  try rw [asNumeral30_3] at budget
  try rw [asNumeral32_3] at budget
  try rw [asNumeral66_3] at budget
  try rw [asNumeral3_2] at budget
  try rw [asNumeral7_2] at budget
  try rw [asNumeral25_2] at budget
  try rw [asNumeral27_2] at budget
  try rw [asNumeral29_2] at budget
  try rw [asNumeral30_2] at budget
  try rw [asNumeral32_2] at budget
  try rw [asNumeral66_2] at budget
  try rw [asNumeral3_1] at budget
  try rw [asNumeral7_1] at budget
  try rw [asNumeral25_1] at budget
  try rw [asNumeral27_1] at budget
  try rw [asNumeral29_1] at budget
  try rw [asNumeral30_1] at budget
  try rw [asNumeral32_1] at budget
  try rw [asNumeral66_1] at budget
  try simp only [knownExt0leading,knownExt0middle,knownExt0order,knownExt1leading,knownExt1middle,knownExt1order,knownExt2leading,knownExt2middle,knownExt2order,knownExt3leading,knownExt3middle,knownExt3order,knownExt4leading,knownExt4middle,knownExt4order,knownExt5leading,knownExt5middle,knownExt5order,knownExt6leading,knownExt6middle,knownExt6order,knownExt7leading,knownExt7middle,knownExt7order,knownExt8leading,knownExt8middle,knownExt8order,knownExt9leading,knownExt9middle,knownExt9order,knownExt10leading,knownExt10middle,knownExt10order,knownExt11leading,knownExt11middle,knownExt11order,knownExt12leading,knownExt12middle,knownExt12order,knownExt13leading,knownExt13middle,knownExt13order,knownExt14leading,knownExt14middle,knownExt14order,knownExt15leading,knownExt15middle,knownExt15order,knownExt16leading,knownExt16middle,knownExt16order,knownExt17leading,knownExt17middle,knownExt17order,knownExt18leading,knownExt18middle,knownExt18order,knownExt19leading,knownExt19middle,knownExt19order,knownExt20leading,knownExt20middle,knownExt20order,knownExt21leading,knownExt21middle,knownExt21order,knownExt22leading,knownExt22middle,knownExt22order,knownExt23leading,knownExt23middle,knownExt23order,knownExt24leading,knownExt24middle,knownExt24order,knownExt25leading,knownExt25middle,knownExt25order,knownExt26leading,knownExt26middle,knownExt26order,knownExt27leading,knownExt27middle,knownExt27order,knownExt28leading,knownExt28middle,knownExt28order,knownH0leading,knownH0middle,knownH0order,knownH1leading,knownH1middle,knownH1order,knownH2leading,knownH2middle,knownH2order,knownH3leading,knownH3middle,knownH3order,knownH4leading,knownH4middle,knownH4order,knownH5leading,knownH5middle,knownH5order,knownH6leading,knownH6middle,knownH6order,knownH7leading,knownH7middle,knownH7order,knownH8leading,knownH8middle,knownH8order,knownH9leading,knownH9middle,knownH9order,knownH10leading,knownH10middle,knownH10order,knownH11leading,knownH11middle,knownH11order,knownH12leading,knownH12middle,knownH12order,knownH13leading,knownH13middle,knownH13order,knownH14leading,knownH14middle,knownH14order,knownH15leading,knownH15middle,knownH15order,knownH16leading,knownH16middle,knownH16order,knownH17leading,knownH17middle,knownH17order,knownH18leading,knownH18middle,knownH18order,knownH19leading,knownH19middle,knownH19order,knownH20leading,knownH20middle,knownH20order,knownH21leading,knownH21middle,knownH21order,knownH22leading,knownH22middle,knownH22order,knownH23leading,knownH23middle,knownH23order,knownH24leading,knownH24middle,knownH24order,knownT0leading,knownT0middle,knownT0order,knownT1leading,knownT1middle,knownT1order,knownT2leading,knownT2middle,knownT2order,knownT3leading,knownT3middle,knownT3order,knownT4leading,knownT4middle,knownT4order,knownT5leading,knownT5middle,knownT5order,knownT6leading,knownT6middle,knownT6order,knownT7leading,knownT7middle,knownT7order,knownT8leading,knownT8middle,knownT8order,knownT9leading,knownT9middle,knownT9order,knownT10leading,knownT10middle,knownT10order,knownT11leading,knownT11middle,knownT11order,knownT12leading,knownT12middle,knownT12order,knownT13leading,knownT13middle,knownT13order,knownT14leading,knownT14middle,knownT14order,knownT15leading,knownT15middle,knownT15order,knownT16leading,knownT16middle,knownT16order,knownT17leading,knownT17middle,knownT17order,knownT18leading,knownT18middle,knownT18order,knownT19leading,knownT19middle,knownT19order,knownT20leading,knownT20middle,knownT20order,knownT21leading,knownT21middle,knownT21order,knownT22leading,knownT22middle,knownT22order,knownT23leading,knownT23middle,knownT23order,knownT24leading,knownT24middle,knownT24order,knownT25leading,knownT25middle,knownT25order,knownT26leading,knownT26middle,knownT26order,knownT27leading,knownT27middle,knownT27order,knownT28leading,knownT28middle,knownT28order,knownT29leading,knownT29middle,knownT29order,knownB0leading,knownB0middle,knownB0order,knownB1leading,knownB1middle,knownB1order,knownB2leading,knownB2middle,knownB2order,knownB3leading,knownB3middle,knownB3order,knownB4leading,knownB4middle,knownB4order,knownB5leading,knownB5middle,knownB5order,knownB6leading,knownB6middle,knownB6order,knownB7leading,knownB7middle,knownB7order,knownB8leading,knownB8middle,knownB8order,knownB9leading,knownB9middle,knownB9order,knownB10leading,knownB10middle,knownB10order,knownB11leading,knownB11middle,knownB11order,knownB12leading,knownB12middle,knownB12order,knownB13leading,knownB13middle,knownB13order,knownB14leading,knownB14middle,knownB14order,knownB15leading,knownB15middle,knownB15order,knownB16leading,knownB16middle,knownB16order,knownB17leading,knownB17middle,knownB17order,knownB18leading,knownB18middle,knownB18order,knownB19leading,knownB19middle,knownB19order,knownB20leading,knownB20middle,knownB20order,knownB21leading,knownB21middle,knownB21order,knownB22leading,knownB22middle,knownB22order,knownB23leading,knownB23middle,knownB23order,knownB24leading,knownB24middle,knownB24order,knownB25leading,knownB25middle,knownB25order,knownB26leading,knownB26middle,knownB26order] at budget
  try simp only [ordinalExt,ordinalH,ordinalT,ordinalB] at budget
  norm_num [AggregateWeights.measure,nodeShift,PositiveLedger.evenOrder,positiveRootBucketAt] at budget
  push_cast at budget
  linarith only [budget]
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint1

end Merged_BetaKernelPositiveModel1Wide108

-- merged module BetaKernelPositiveModel1Wide119
section Merged_BetaKernelPositiveModel1Wide119
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint1
open BetaKernelPositiveModel1Rows
open scoped Classical BigOperators
set_option maxHeartbeats 8500000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

private theorem semanticWide119 (x : ℕ→ℚ) (one : x 0=1) (h : (((x 494) + (x 495) + (x 496) + (x 497) + (x 498) + (x 499) + (x 500) + (x 501) + (x 502) + (x 503) + (x 504) + (x 505) + (x 506) + (x 507) + (x 508) + (x 509) + (x 510) + (x 511) + (x 512) + (x 513) + (x 514) + (x 515) + (x 516) + (x 517) + (x 518) + (x 519) + (x 520) + (x 521) + (x 527) + (x 533) + (x 539) + (x 545) + (x 551) + (x 557) + (x 563) + (x 569) + (x 575) + (x 581) + (x 587) + (x 593) + (x 599) + (x 605) + (x 611) + (x 617) + (x 623) + (x 629) + (x 635) + (x 641) + (x 647) + (x 648) + (x 649) + (x 650) + (x 651) + (x 652) + (x 653) + (x 654) + (x 655) + (x 656) + (x 657) + (x 658) + (x 659) + (x 660) + (x 661) + (x 662) + (x 663) + (x 664) + (x 665) + (x 666) + (x 667) + (x 668) + (x 672)) ≤ (x 673))) :
    positiveBeta1.Holds x 119 := by
  change r119.Holds x
  norm_num [r119,Row.Holds,Form.eval,one]
  linarith only [h]

theorem packedWide119 {v : Fin 4} (P : PackedInput v) (hm : v=1) (table : Fin 49→ℚ)
    (empty672 : P.scalar 672=0)
    (budget : (packedOriginalCost P 2:ℚ)≤P.scalar 673) : positiveBeta1.Holds (packedPoint P hm table) 119 := by
  subst v
  apply semanticWide119 (packedPoint P rfl table) (Table.overlay_zero Table.positiveBeta1.tableSlot table (packedBase P rfl))
  change (((packedPoint P rfl table 494) + (packedPoint P rfl table 495) + (packedPoint P rfl table 496) + (packedPoint P rfl table 497) + (packedPoint P rfl table 498) + (packedPoint P rfl table 499) + (packedPoint P rfl table 500) + (packedPoint P rfl table 501) + (packedPoint P rfl table 502) + (packedPoint P rfl table 503) + (packedPoint P rfl table 504) + (packedPoint P rfl table 505) + (packedPoint P rfl table 506) + (packedPoint P rfl table 507) + (packedPoint P rfl table 508) + (packedPoint P rfl table 509) + (packedPoint P rfl table 510) + (packedPoint P rfl table 511) + (packedPoint P rfl table 512) + (packedPoint P rfl table 513) + (packedPoint P rfl table 514) + (packedPoint P rfl table 515) + (packedPoint P rfl table 516) + (packedPoint P rfl table 517) + (packedPoint P rfl table 518) + (packedPoint P rfl table 519) + (packedPoint P rfl table 520) + (packedPoint P rfl table 521) + (packedPoint P rfl table 527) + (packedPoint P rfl table 533) + (packedPoint P rfl table 539) + (packedPoint P rfl table 545) + (packedPoint P rfl table 551) + (packedPoint P rfl table 557) + (packedPoint P rfl table 563) + (packedPoint P rfl table 569) + (packedPoint P rfl table 575) + (packedPoint P rfl table 581) + (packedPoint P rfl table 587) + (packedPoint P rfl table 593) + (packedPoint P rfl table 599) + (packedPoint P rfl table 605) + (packedPoint P rfl table 611) + (packedPoint P rfl table 617) + (packedPoint P rfl table 623) + (packedPoint P rfl table 629) + (packedPoint P rfl table 635) + (packedPoint P rfl table 641) + (packedPoint P rfl table 647) + (packedPoint P rfl table 648) + (packedPoint P rfl table 649) + (packedPoint P rfl table 650) + (packedPoint P rfl table 651) + (packedPoint P rfl table 652) + (packedPoint P rfl table 653) + (packedPoint P rfl table 654) + (packedPoint P rfl table 655) + (packedPoint P rfl table 656) + (packedPoint P rfl table 657) + (packedPoint P rfl table 658) + (packedPoint P rfl table 659) + (packedPoint P rfl table 660) + (packedPoint P rfl table 661) + (packedPoint P rfl table 662) + (packedPoint P rfl table 663) + (packedPoint P rfl table 664) + (packedPoint P rfl table 665) + (packedPoint P rfl table 666) + (packedPoint P rfl table 667) + (packedPoint P rfl table 668) + (packedPoint P rfl table 672)) ≤ (packedPoint P rfl table 673))
  have at672 : packedPoint P rfl table 672=P.scalar 672 := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=672 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (672:ℕ)≠0),dite_eq_right none]
    rfl
  have at494 : packedPoint P rfl table 494=(P.nodeColumn .B ⟨0,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=494 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (494:ℕ)≠0),dite_eq_right none]
    rfl
  have at495 : packedPoint P rfl table 495=(P.nodeColumn .B ⟨1,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=495 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (495:ℕ)≠0),dite_eq_right none]
    rfl
  have at504 : packedPoint P rfl table 504=(P.nodeColumn .B ⟨10,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=504 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (504:ℕ)≠0),dite_eq_right none]
    rfl
  have at505 : packedPoint P rfl table 505=(P.nodeColumn .B ⟨11,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=505 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (505:ℕ)≠0),dite_eq_right none]
    rfl
  have at506 : packedPoint P rfl table 506=(P.nodeColumn .B ⟨12,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=506 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (506:ℕ)≠0),dite_eq_right none]
    rfl
  have at507 : packedPoint P rfl table 507=(P.nodeColumn .B ⟨13,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=507 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (507:ℕ)≠0),dite_eq_right none]
    rfl
  have at508 : packedPoint P rfl table 508=(P.nodeColumn .B ⟨14,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=508 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (508:ℕ)≠0),dite_eq_right none]
    rfl
  have at509 : packedPoint P rfl table 509=(P.nodeColumn .B ⟨15,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=509 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (509:ℕ)≠0),dite_eq_right none]
    rfl
  have at510 : packedPoint P rfl table 510=(P.nodeColumn .B ⟨16,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=510 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (510:ℕ)≠0),dite_eq_right none]
    rfl
  have at511 : packedPoint P rfl table 511=(P.nodeColumn .B ⟨17,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=511 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (511:ℕ)≠0),dite_eq_right none]
    rfl
  have at512 : packedPoint P rfl table 512=(P.nodeColumn .B ⟨18,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=512 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (512:ℕ)≠0),dite_eq_right none]
    rfl
  have at513 : packedPoint P rfl table 513=(P.nodeColumn .B ⟨19,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=513 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (513:ℕ)≠0),dite_eq_right none]
    rfl
  have at496 : packedPoint P rfl table 496=(P.nodeColumn .B ⟨2,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=496 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (496:ℕ)≠0),dite_eq_right none]
    rfl
  have at514 : packedPoint P rfl table 514=(P.nodeColumn .B ⟨20,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=514 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (514:ℕ)≠0),dite_eq_right none]
    rfl
  have at515 : packedPoint P rfl table 515=(P.nodeColumn .B ⟨21,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=515 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (515:ℕ)≠0),dite_eq_right none]
    rfl
  have at516 : packedPoint P rfl table 516=(P.nodeColumn .B ⟨22,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=516 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (516:ℕ)≠0),dite_eq_right none]
    rfl
  have at517 : packedPoint P rfl table 517=(P.nodeColumn .B ⟨23,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=517 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (517:ℕ)≠0),dite_eq_right none]
    rfl
  have at518 : packedPoint P rfl table 518=(P.nodeColumn .B ⟨24,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=518 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (518:ℕ)≠0),dite_eq_right none]
    rfl
  have at519 : packedPoint P rfl table 519=(P.nodeColumn .B ⟨25,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=519 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (519:ℕ)≠0),dite_eq_right none]
    rfl
  have at520 : packedPoint P rfl table 520=(P.nodeColumn .B ⟨26,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=520 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (520:ℕ)≠0),dite_eq_right none]
    rfl
  have at497 : packedPoint P rfl table 497=(P.nodeColumn .B ⟨3,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=497 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (497:ℕ)≠0),dite_eq_right none]
    rfl
  have at498 : packedPoint P rfl table 498=(P.nodeColumn .B ⟨4,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=498 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (498:ℕ)≠0),dite_eq_right none]
    rfl
  have at499 : packedPoint P rfl table 499=(P.nodeColumn .B ⟨5,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=499 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (499:ℕ)≠0),dite_eq_right none]
    rfl
  have at500 : packedPoint P rfl table 500=(P.nodeColumn .B ⟨6,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=500 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (500:ℕ)≠0),dite_eq_right none]
    rfl
  have at501 : packedPoint P rfl table 501=(P.nodeColumn .B ⟨7,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=501 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (501:ℕ)≠0),dite_eq_right none]
    rfl
  have at502 : packedPoint P rfl table 502=(P.nodeColumn .B ⟨8,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=502 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (502:ℕ)≠0),dite_eq_right none]
    rfl
  have at503 : packedPoint P rfl table 503=(P.nodeColumn .B ⟨9,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=503 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (503:ℕ)≠0),dite_eq_right none]
    rfl
  have at647 : packedPoint P rfl table 647=(P.nodePole (nodePaletteIndex 45) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=647 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (647:ℕ)≠0),dite_eq_right none]
    rfl
  have at648 : packedPoint P rfl table 648=(P.nodePole (nodePaletteIndex 46) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=648 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (648:ℕ)≠0),dite_eq_right none]
    rfl
  have at657 : packedPoint P rfl table 657=(P.nodePole (nodePaletteIndex 55) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=657 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (657:ℕ)≠0),dite_eq_right none]
    rfl
  have at658 : packedPoint P rfl table 658=(P.nodePole (nodePaletteIndex 56) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=658 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (658:ℕ)≠0),dite_eq_right none]
    rfl
  have at659 : packedPoint P rfl table 659=(P.nodePole (nodePaletteIndex 57) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=659 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (659:ℕ)≠0),dite_eq_right none]
    rfl
  have at660 : packedPoint P rfl table 660=(P.nodePole (nodePaletteIndex 58) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=660 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (660:ℕ)≠0),dite_eq_right none]
    rfl
  have at661 : packedPoint P rfl table 661=(P.nodePole (nodePaletteIndex 59) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=661 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (661:ℕ)≠0),dite_eq_right none]
    rfl
  have at662 : packedPoint P rfl table 662=(P.nodePole (nodePaletteIndex 60) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=662 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (662:ℕ)≠0),dite_eq_right none]
    rfl
  have at663 : packedPoint P rfl table 663=(P.nodePole (nodePaletteIndex 61) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=663 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (663:ℕ)≠0),dite_eq_right none]
    rfl
  have at664 : packedPoint P rfl table 664=(P.nodePole (nodePaletteIndex 62) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=664 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (664:ℕ)≠0),dite_eq_right none]
    rfl
  have at665 : packedPoint P rfl table 665=(P.nodePole (nodePaletteIndex 63) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=665 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (665:ℕ)≠0),dite_eq_right none]
    rfl
  have at666 : packedPoint P rfl table 666=(P.nodePole (nodePaletteIndex 64) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=666 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (666:ℕ)≠0),dite_eq_right none]
    rfl
  have at649 : packedPoint P rfl table 649=(P.nodePole (nodePaletteIndex 47) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=649 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (649:ℕ)≠0),dite_eq_right none]
    rfl
  have at667 : packedPoint P rfl table 667=(P.nodePole (nodePaletteIndex 65) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=667 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (667:ℕ)≠0),dite_eq_right none]
    rfl
  have at650 : packedPoint P rfl table 650=(P.nodePole (nodePaletteIndex 48) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=650 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (650:ℕ)≠0),dite_eq_right none]
    rfl
  have at651 : packedPoint P rfl table 651=(P.nodePole (nodePaletteIndex 49) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=651 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (651:ℕ)≠0),dite_eq_right none]
    rfl
  have at652 : packedPoint P rfl table 652=(P.nodePole (nodePaletteIndex 50) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=652 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (652:ℕ)≠0),dite_eq_right none]
    rfl
  have at653 : packedPoint P rfl table 653=(P.nodePole (nodePaletteIndex 51) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=653 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (653:ℕ)≠0),dite_eq_right none]
    rfl
  have at654 : packedPoint P rfl table 654=(P.nodePole (nodePaletteIndex 52) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=654 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (654:ℕ)≠0),dite_eq_right none]
    rfl
  have at655 : packedPoint P rfl table 655=(P.nodePole (nodePaletteIndex 53) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=655 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (655:ℕ)≠0),dite_eq_right none]
    rfl
  have at656 : packedPoint P rfl table 656=(P.nodePole (nodePaletteIndex 54) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=656 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (656:ℕ)≠0),dite_eq_right none]
    rfl
  have at668 : packedPoint P rfl table 668=((P.originalBig 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=668 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (668:ℕ)≠0),dite_eq_right none]
    rfl
  have at551 : packedPoint P rfl table 551=((P.originalBucket .largeOrder 2 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=551 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (551:ℕ)≠0),dite_eq_right none]
    rfl
  have at545 : packedPoint P rfl table 545=((P.originalBucket .highPole 2 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=545 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (545:ℕ)≠0),dite_eq_right none]
    rfl
  have at539 : packedPoint P rfl table 539=((P.originalBucket .remainder 2 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=539 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (539:ℕ)≠0),dite_eq_right none]
    rfl
  have at569 : packedPoint P rfl table 569=((P.originalBucket .largeOrder 2 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=569 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (569:ℕ)≠0),dite_eq_right none]
    rfl
  have at563 : packedPoint P rfl table 563=((P.originalBucket .highPole 2 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=563 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (563:ℕ)≠0),dite_eq_right none]
    rfl
  have at557 : packedPoint P rfl table 557=((P.originalBucket .remainder 2 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=557 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (557:ℕ)≠0),dite_eq_right none]
    rfl
  have at587 : packedPoint P rfl table 587=((P.originalBucket .largeOrder 2 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=587 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (587:ℕ)≠0),dite_eq_right none]
    rfl
  have at581 : packedPoint P rfl table 581=((P.originalBucket .highPole 2 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=581 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (581:ℕ)≠0),dite_eq_right none]
    rfl
  have at575 : packedPoint P rfl table 575=((P.originalBucket .remainder 2 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=575 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (575:ℕ)≠0),dite_eq_right none]
    rfl
  have at605 : packedPoint P rfl table 605=((P.originalBucket .largeOrder 2 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=605 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (605:ℕ)≠0),dite_eq_right none]
    rfl
  have at599 : packedPoint P rfl table 599=((P.originalBucket .highPole 2 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=599 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (599:ℕ)≠0),dite_eq_right none]
    rfl
  have at593 : packedPoint P rfl table 593=((P.originalBucket .remainder 2 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=593 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (593:ℕ)≠0),dite_eq_right none]
    rfl
  have at623 : packedPoint P rfl table 623=((P.originalBucket .largeOrder 2 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=623 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (623:ℕ)≠0),dite_eq_right none]
    rfl
  have at617 : packedPoint P rfl table 617=((P.originalBucket .highPole 2 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=617 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (617:ℕ)≠0),dite_eq_right none]
    rfl
  have at611 : packedPoint P rfl table 611=((P.originalBucket .remainder 2 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=611 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (611:ℕ)≠0),dite_eq_right none]
    rfl
  have at641 : packedPoint P rfl table 641=((P.originalBucket .largeOrder 2 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=641 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (641:ℕ)≠0),dite_eq_right none]
    rfl
  have at635 : packedPoint P rfl table 635=((P.originalBucket .highPole 2 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=635 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (635:ℕ)≠0),dite_eq_right none]
    rfl
  have at629 : packedPoint P rfl table 629=((P.originalBucket .remainder 2 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=629 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (629:ℕ)≠0),dite_eq_right none]
    rfl
  have at533 : packedPoint P rfl table 533=((P.originalBucket .largeOrder 2 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=533 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (533:ℕ)≠0),dite_eq_right none]
    rfl
  have at527 : packedPoint P rfl table 527=((P.originalBucket .highPole 2 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=527 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (527:ℕ)≠0),dite_eq_right none]
    rfl
  have at521 : packedPoint P rfl table 521=((P.originalBucket .remainder 2 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=521 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (521:ℕ)≠0),dite_eq_right none]
    rfl
  have at673 : packedPoint P rfl table 673=P.scalar 673 := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=673 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (673:ℕ)≠0),dite_eq_right none]
    rfl
  simp only [at672,at494,at495,at504,at505,at506,at507,at508,at509,at510,at511,at512,at513,at496,at514,at515,at516,at517,at518,at519,at520,at497,at498,at499,at500,at501,at502,at503,at647,at648,at657,at658,at659,at660,at661,at662,at663,at664,at665,at666,at649,at667,at650,at651,at652,at653,at654,at655,at656,at668,at551,at545,at539,at569,at563,at557,at587,at581,at575,at605,at599,at593,at623,at617,at611,at641,at635,at629,at533,at527,at521,at673,empty672]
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
  try simp only [sum_fin3,sum_fin7,sum_fin32,sum_fin66,finiteSum25,finiteSum27,finiteSum29,finiteSum30] at budget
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
  try rw [asNumeral66_40] at budget
  try rw [asNumeral66_39] at budget
  try rw [asNumeral66_38] at budget
  try rw [asNumeral66_37] at budget
  try rw [asNumeral66_36] at budget
  try rw [asNumeral66_35] at budget
  try rw [asNumeral66_34] at budget
  try rw [asNumeral66_33] at budget
  try rw [asNumeral66_32] at budget
  try rw [asNumeral32_31] at budget
  try rw [asNumeral66_31] at budget
  try rw [asNumeral32_30] at budget
  try rw [asNumeral66_30] at budget
  try rw [asNumeral30_29] at budget
  try rw [asNumeral32_29] at budget
  try rw [asNumeral66_29] at budget
  try rw [asNumeral29_28] at budget
  try rw [asNumeral30_28] at budget
  try rw [asNumeral32_28] at budget
  try rw [asNumeral66_28] at budget
  try rw [asNumeral29_27] at budget
  try rw [asNumeral30_27] at budget
  try rw [asNumeral32_27] at budget
  try rw [asNumeral66_27] at budget
  try rw [asNumeral27_26] at budget
  try rw [asNumeral29_26] at budget
  try rw [asNumeral30_26] at budget
  try rw [asNumeral32_26] at budget
  try rw [asNumeral66_26] at budget
  try rw [asNumeral27_25] at budget
  try rw [asNumeral29_25] at budget
  try rw [asNumeral30_25] at budget
  try rw [asNumeral32_25] at budget
  try rw [asNumeral66_25] at budget
  try rw [asNumeral25_24] at budget
  try rw [asNumeral27_24] at budget
  try rw [asNumeral29_24] at budget
  try rw [asNumeral30_24] at budget
  try rw [asNumeral32_24] at budget
  try rw [asNumeral66_24] at budget
  try rw [asNumeral25_23] at budget
  try rw [asNumeral27_23] at budget
  try rw [asNumeral29_23] at budget
  try rw [asNumeral30_23] at budget
  try rw [asNumeral32_23] at budget
  try rw [asNumeral66_23] at budget
  try rw [asNumeral25_22] at budget
  try rw [asNumeral27_22] at budget
  try rw [asNumeral29_22] at budget
  try rw [asNumeral30_22] at budget
  try rw [asNumeral32_22] at budget
  try rw [asNumeral66_22] at budget
  try rw [asNumeral25_21] at budget
  try rw [asNumeral27_21] at budget
  try rw [asNumeral29_21] at budget
  try rw [asNumeral30_21] at budget
  try rw [asNumeral32_21] at budget
  try rw [asNumeral66_21] at budget
  try rw [asNumeral25_20] at budget
  try rw [asNumeral27_20] at budget
  try rw [asNumeral29_20] at budget
  try rw [asNumeral30_20] at budget
  try rw [asNumeral32_20] at budget
  try rw [asNumeral66_20] at budget
  try rw [asNumeral25_19] at budget
  try rw [asNumeral27_19] at budget
  try rw [asNumeral29_19] at budget
  try rw [asNumeral30_19] at budget
  try rw [asNumeral32_19] at budget
  try rw [asNumeral66_19] at budget
  try rw [asNumeral25_18] at budget
  try rw [asNumeral27_18] at budget
  try rw [asNumeral29_18] at budget
  try rw [asNumeral30_18] at budget
  try rw [asNumeral32_18] at budget
  try rw [asNumeral66_18] at budget
  try rw [asNumeral25_17] at budget
  try rw [asNumeral27_17] at budget
  try rw [asNumeral29_17] at budget
  try rw [asNumeral30_17] at budget
  try rw [asNumeral32_17] at budget
  try rw [asNumeral66_17] at budget
  try rw [asNumeral25_16] at budget
  try rw [asNumeral27_16] at budget
  try rw [asNumeral29_16] at budget
  try rw [asNumeral30_16] at budget
  try rw [asNumeral32_16] at budget
  try rw [asNumeral66_16] at budget
  try rw [asNumeral25_15] at budget
  try rw [asNumeral27_15] at budget
  try rw [asNumeral29_15] at budget
  try rw [asNumeral30_15] at budget
  try rw [asNumeral32_15] at budget
  try rw [asNumeral66_15] at budget
  try rw [asNumeral25_14] at budget
  try rw [asNumeral27_14] at budget
  try rw [asNumeral29_14] at budget
  try rw [asNumeral30_14] at budget
  try rw [asNumeral32_14] at budget
  try rw [asNumeral66_14] at budget
  try rw [asNumeral25_13] at budget
  try rw [asNumeral27_13] at budget
  try rw [asNumeral29_13] at budget
  try rw [asNumeral30_13] at budget
  try rw [asNumeral32_13] at budget
  try rw [asNumeral66_13] at budget
  try rw [asNumeral25_12] at budget
  try rw [asNumeral27_12] at budget
  try rw [asNumeral29_12] at budget
  try rw [asNumeral30_12] at budget
  try rw [asNumeral32_12] at budget
  try rw [asNumeral66_12] at budget
  try rw [asNumeral25_11] at budget
  try rw [asNumeral27_11] at budget
  try rw [asNumeral29_11] at budget
  try rw [asNumeral30_11] at budget
  try rw [asNumeral32_11] at budget
  try rw [asNumeral66_11] at budget
  try rw [asNumeral25_10] at budget
  try rw [asNumeral27_10] at budget
  try rw [asNumeral29_10] at budget
  try rw [asNumeral30_10] at budget
  try rw [asNumeral32_10] at budget
  try rw [asNumeral66_10] at budget
  try rw [asNumeral25_9] at budget
  try rw [asNumeral27_9] at budget
  try rw [asNumeral29_9] at budget
  try rw [asNumeral30_9] at budget
  try rw [asNumeral32_9] at budget
  try rw [asNumeral66_9] at budget
  try rw [asNumeral25_8] at budget
  try rw [asNumeral27_8] at budget
  try rw [asNumeral29_8] at budget
  try rw [asNumeral30_8] at budget
  try rw [asNumeral32_8] at budget
  try rw [asNumeral66_8] at budget
  try rw [asNumeral25_7] at budget
  try rw [asNumeral27_7] at budget
  try rw [asNumeral29_7] at budget
  try rw [asNumeral30_7] at budget
  try rw [asNumeral32_7] at budget
  try rw [asNumeral66_7] at budget
  try rw [asNumeral7_6] at budget
  try rw [asNumeral25_6] at budget
  try rw [asNumeral27_6] at budget
  try rw [asNumeral29_6] at budget
  try rw [asNumeral30_6] at budget
  try rw [asNumeral32_6] at budget
  try rw [asNumeral66_6] at budget
  try rw [asNumeral7_5] at budget
  try rw [asNumeral25_5] at budget
  try rw [asNumeral27_5] at budget
  try rw [asNumeral29_5] at budget
  try rw [asNumeral30_5] at budget
  try rw [asNumeral32_5] at budget
  try rw [asNumeral66_5] at budget
  try rw [asNumeral7_4] at budget
  try rw [asNumeral25_4] at budget
  try rw [asNumeral27_4] at budget
  try rw [asNumeral29_4] at budget
  try rw [asNumeral30_4] at budget
  try rw [asNumeral32_4] at budget
  try rw [asNumeral66_4] at budget
  try rw [asNumeral7_3] at budget
  try rw [asNumeral25_3] at budget
  try rw [asNumeral27_3] at budget
  try rw [asNumeral29_3] at budget
  try rw [asNumeral30_3] at budget
  try rw [asNumeral32_3] at budget
  try rw [asNumeral66_3] at budget
  try rw [asNumeral3_2] at budget
  try rw [asNumeral7_2] at budget
  try rw [asNumeral25_2] at budget
  try rw [asNumeral27_2] at budget
  try rw [asNumeral29_2] at budget
  try rw [asNumeral30_2] at budget
  try rw [asNumeral32_2] at budget
  try rw [asNumeral66_2] at budget
  try rw [asNumeral3_1] at budget
  try rw [asNumeral7_1] at budget
  try rw [asNumeral25_1] at budget
  try rw [asNumeral27_1] at budget
  try rw [asNumeral29_1] at budget
  try rw [asNumeral30_1] at budget
  try rw [asNumeral32_1] at budget
  try rw [asNumeral66_1] at budget
  try simp only [knownExt0leading,knownExt0middle,knownExt0order,knownExt1leading,knownExt1middle,knownExt1order,knownExt2leading,knownExt2middle,knownExt2order,knownExt3leading,knownExt3middle,knownExt3order,knownExt4leading,knownExt4middle,knownExt4order,knownExt5leading,knownExt5middle,knownExt5order,knownExt6leading,knownExt6middle,knownExt6order,knownExt7leading,knownExt7middle,knownExt7order,knownExt8leading,knownExt8middle,knownExt8order,knownExt9leading,knownExt9middle,knownExt9order,knownExt10leading,knownExt10middle,knownExt10order,knownExt11leading,knownExt11middle,knownExt11order,knownExt12leading,knownExt12middle,knownExt12order,knownExt13leading,knownExt13middle,knownExt13order,knownExt14leading,knownExt14middle,knownExt14order,knownExt15leading,knownExt15middle,knownExt15order,knownExt16leading,knownExt16middle,knownExt16order,knownExt17leading,knownExt17middle,knownExt17order,knownExt18leading,knownExt18middle,knownExt18order,knownExt19leading,knownExt19middle,knownExt19order,knownExt20leading,knownExt20middle,knownExt20order,knownExt21leading,knownExt21middle,knownExt21order,knownExt22leading,knownExt22middle,knownExt22order,knownExt23leading,knownExt23middle,knownExt23order,knownExt24leading,knownExt24middle,knownExt24order,knownExt25leading,knownExt25middle,knownExt25order,knownExt26leading,knownExt26middle,knownExt26order,knownExt27leading,knownExt27middle,knownExt27order,knownExt28leading,knownExt28middle,knownExt28order,knownH0leading,knownH0middle,knownH0order,knownH1leading,knownH1middle,knownH1order,knownH2leading,knownH2middle,knownH2order,knownH3leading,knownH3middle,knownH3order,knownH4leading,knownH4middle,knownH4order,knownH5leading,knownH5middle,knownH5order,knownH6leading,knownH6middle,knownH6order,knownH7leading,knownH7middle,knownH7order,knownH8leading,knownH8middle,knownH8order,knownH9leading,knownH9middle,knownH9order,knownH10leading,knownH10middle,knownH10order,knownH11leading,knownH11middle,knownH11order,knownH12leading,knownH12middle,knownH12order,knownH13leading,knownH13middle,knownH13order,knownH14leading,knownH14middle,knownH14order,knownH15leading,knownH15middle,knownH15order,knownH16leading,knownH16middle,knownH16order,knownH17leading,knownH17middle,knownH17order,knownH18leading,knownH18middle,knownH18order,knownH19leading,knownH19middle,knownH19order,knownH20leading,knownH20middle,knownH20order,knownH21leading,knownH21middle,knownH21order,knownH22leading,knownH22middle,knownH22order,knownH23leading,knownH23middle,knownH23order,knownH24leading,knownH24middle,knownH24order,knownT0leading,knownT0middle,knownT0order,knownT1leading,knownT1middle,knownT1order,knownT2leading,knownT2middle,knownT2order,knownT3leading,knownT3middle,knownT3order,knownT4leading,knownT4middle,knownT4order,knownT5leading,knownT5middle,knownT5order,knownT6leading,knownT6middle,knownT6order,knownT7leading,knownT7middle,knownT7order,knownT8leading,knownT8middle,knownT8order,knownT9leading,knownT9middle,knownT9order,knownT10leading,knownT10middle,knownT10order,knownT11leading,knownT11middle,knownT11order,knownT12leading,knownT12middle,knownT12order,knownT13leading,knownT13middle,knownT13order,knownT14leading,knownT14middle,knownT14order,knownT15leading,knownT15middle,knownT15order,knownT16leading,knownT16middle,knownT16order,knownT17leading,knownT17middle,knownT17order,knownT18leading,knownT18middle,knownT18order,knownT19leading,knownT19middle,knownT19order,knownT20leading,knownT20middle,knownT20order,knownT21leading,knownT21middle,knownT21order,knownT22leading,knownT22middle,knownT22order,knownT23leading,knownT23middle,knownT23order,knownT24leading,knownT24middle,knownT24order,knownT25leading,knownT25middle,knownT25order,knownT26leading,knownT26middle,knownT26order,knownT27leading,knownT27middle,knownT27order,knownT28leading,knownT28middle,knownT28order,knownT29leading,knownT29middle,knownT29order,knownB0leading,knownB0middle,knownB0order,knownB1leading,knownB1middle,knownB1order,knownB2leading,knownB2middle,knownB2order,knownB3leading,knownB3middle,knownB3order,knownB4leading,knownB4middle,knownB4order,knownB5leading,knownB5middle,knownB5order,knownB6leading,knownB6middle,knownB6order,knownB7leading,knownB7middle,knownB7order,knownB8leading,knownB8middle,knownB8order,knownB9leading,knownB9middle,knownB9order,knownB10leading,knownB10middle,knownB10order,knownB11leading,knownB11middle,knownB11order,knownB12leading,knownB12middle,knownB12order,knownB13leading,knownB13middle,knownB13order,knownB14leading,knownB14middle,knownB14order,knownB15leading,knownB15middle,knownB15order,knownB16leading,knownB16middle,knownB16order,knownB17leading,knownB17middle,knownB17order,knownB18leading,knownB18middle,knownB18order,knownB19leading,knownB19middle,knownB19order,knownB20leading,knownB20middle,knownB20order,knownB21leading,knownB21middle,knownB21order,knownB22leading,knownB22middle,knownB22order,knownB23leading,knownB23middle,knownB23order,knownB24leading,knownB24middle,knownB24order,knownB25leading,knownB25middle,knownB25order,knownB26leading,knownB26middle,knownB26order,j0PaletteKind32,j0PaletteKind33,j0PaletteKind34,j0PaletteKind35,j0PaletteKind36,j0PaletteKind37,j0PaletteKind38,j0PaletteKind39,j0PaletteKind40,j0PaletteKind41,j0PaletteKind42,j0PaletteKind43,j0PaletteKind44,j0PaletteKind45,j0PaletteKind46,j0PaletteKind47,j0PaletteKind48,j0PaletteKind49,j0PaletteKind50,j0PaletteKind51,j0PaletteKind52,j0PaletteKind53,j0PaletteKind54,j0PaletteKind55,j0PaletteKind56,j0PaletteKind57,j0PaletteKind58,j0PaletteKind59,j0PaletteKind60,j0PaletteKind61,j0PaletteKind62,j0PaletteKind63,j0PaletteKind64,j0PaletteKind65,j0PaletteKind66,j0PaletteKind67,j0PaletteKind68,j0PaletteKind69,j0PaletteKind70,j0PaletteKind71,j0PaletteKind72,j0PaletteKind73,j0PaletteKind74,j0PaletteKind75,j0PaletteKind76,j0PaletteKind77,j0PaletteKind78,j0PaletteKind79,j0PaletteKind80,j0PaletteKind81,j0PaletteKind82,j0PaletteKind83,j0PaletteKind84,j0PaletteKind85,j0PaletteKind86,j0PaletteKind87,j0PaletteKind88,j0PaletteKind89,j0PaletteKind90,j0PaletteKind91,j0PaletteKind92,j0PaletteKind93,j0PaletteKind94,j0PaletteKind95,j0PaletteKind96,j0PaletteKind97] at budget
  try simp only [ordinalExt,ordinalH,ordinalT,ordinalB] at budget
  norm_num [AggregateWeights.measure,nodeShift,PositiveLedger.evenOrder,positiveRootBucketAt] at budget
  push_cast at budget
  linarith only [budget]
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint1

end Merged_BetaKernelPositiveModel1Wide119

-- merged module BetaKernelPositiveModel1Wide120
section Merged_BetaKernelPositiveModel1Wide120
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint1
open BetaKernelPositiveModel1Rows
open scoped Classical BigOperators
set_option maxHeartbeats 8500000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

private theorem semanticWide120 (x : ℕ→ℚ) (one : x 0=1) (h : (((x 310) + (x 311) + (x 312) + (x 313) + (x 314) + (x 315) + (x 316) + (x 317) + (x 318) + (x 319) + (x 320) + (x 321) + (x 322) + (x 323) + (x 324) + (x 325) + (x 326) + (x 327) + (x 328) + (x 329) + (x 330) + (x 331) + (x 332) + (x 333) + (x 334) + (x 335) + (x 336) + (x 337) + (x 338) + (x 339) + (x 340) + (x 346) + (x 352) + (x 358) + (x 364) + (x 370) + (x 376) + (x 382) + (x 388) + (x 394) + (x 400) + (x 406) + (x 412) + (x 418) + (x 424) + (x 430) + (x 436) + (x 442) + (x 448) + (x 454) + (x 460) + (x 466) + (x 467) + (x 468) + (x 469) + (x 470) + (x 471) + (x 472) + (x 473) + (x 474) + (x 475) + (x 476) + (x 477) + (x 478) + (x 479) + (x 480) + (x 481) + (x 482) + (x 483) + (x 484) + (x 485) + (x 486) + (x 487) + (x 488) + (x 489) + (x 493) + (x 494) + (x 495) + (x 496) + (x 497) + (x 498) + (x 499) + (x 500) + (x 501) + (x 502) + (x 503) + (x 504) + (x 505) + (x 506) + (x 507) + (x 508) + (x 509) + (x 510) + (x 511) + (x 512) + (x 513) + (x 514) + (x 515) + (x 516) + (x 517) + (x 518) + (x 519) + (x 520) + (x 521) + (x 527) + (x 533) + (x 539) + (x 545) + (x 551) + (x 557) + (x 563) + (x 569) + (x 575) + (x 581) + (x 587) + (x 593) + (x 599) + (x 605) + (x 611) + (x 617) + (x 623) + (x 629) + (x 635) + (x 641) + (x 647) + (x 648) + (x 649) + (x 650) + (x 651) + (x 652) + (x 653) + (x 654) + (x 655) + (x 656) + (x 657) + (x 658) + (x 659) + (x 660) + (x 661) + (x 662) + (x 663) + (x 664) + (x 665) + (x 666) + (x 667) + (x 668) + (x 672)) ≤ (x 10))) :
    positiveBeta1.Holds x 120 := by
  change r120.Holds x
  norm_num [r120,Row.Holds,Form.eval,one]
  linarith only [h]

theorem packedWide120 {v : Fin 4} (P : PackedInput v) (hm : v=1) (table : Fin 49→ℚ)
    (empty493 : P.scalar 493=0)
    (empty672 : P.scalar 672=0)
    (budget : ((packedOriginalCost P 1+packedOriginalCost P 2:ℤ):ℚ)≤P.scalar 10) : positiveBeta1.Holds (packedPoint P hm table) 120 := by
  subst v
  apply semanticWide120 (packedPoint P rfl table) (Table.overlay_zero Table.positiveBeta1.tableSlot table (packedBase P rfl))
  change (((packedPoint P rfl table 310) + (packedPoint P rfl table 311) + (packedPoint P rfl table 312) + (packedPoint P rfl table 313) + (packedPoint P rfl table 314) + (packedPoint P rfl table 315) + (packedPoint P rfl table 316) + (packedPoint P rfl table 317) + (packedPoint P rfl table 318) + (packedPoint P rfl table 319) + (packedPoint P rfl table 320) + (packedPoint P rfl table 321) + (packedPoint P rfl table 322) + (packedPoint P rfl table 323) + (packedPoint P rfl table 324) + (packedPoint P rfl table 325) + (packedPoint P rfl table 326) + (packedPoint P rfl table 327) + (packedPoint P rfl table 328) + (packedPoint P rfl table 329) + (packedPoint P rfl table 330) + (packedPoint P rfl table 331) + (packedPoint P rfl table 332) + (packedPoint P rfl table 333) + (packedPoint P rfl table 334) + (packedPoint P rfl table 335) + (packedPoint P rfl table 336) + (packedPoint P rfl table 337) + (packedPoint P rfl table 338) + (packedPoint P rfl table 339) + (packedPoint P rfl table 340) + (packedPoint P rfl table 346) + (packedPoint P rfl table 352) + (packedPoint P rfl table 358) + (packedPoint P rfl table 364) + (packedPoint P rfl table 370) + (packedPoint P rfl table 376) + (packedPoint P rfl table 382) + (packedPoint P rfl table 388) + (packedPoint P rfl table 394) + (packedPoint P rfl table 400) + (packedPoint P rfl table 406) + (packedPoint P rfl table 412) + (packedPoint P rfl table 418) + (packedPoint P rfl table 424) + (packedPoint P rfl table 430) + (packedPoint P rfl table 436) + (packedPoint P rfl table 442) + (packedPoint P rfl table 448) + (packedPoint P rfl table 454) + (packedPoint P rfl table 460) + (packedPoint P rfl table 466) + (packedPoint P rfl table 467) + (packedPoint P rfl table 468) + (packedPoint P rfl table 469) + (packedPoint P rfl table 470) + (packedPoint P rfl table 471) + (packedPoint P rfl table 472) + (packedPoint P rfl table 473) + (packedPoint P rfl table 474) + (packedPoint P rfl table 475) + (packedPoint P rfl table 476) + (packedPoint P rfl table 477) + (packedPoint P rfl table 478) + (packedPoint P rfl table 479) + (packedPoint P rfl table 480) + (packedPoint P rfl table 481) + (packedPoint P rfl table 482) + (packedPoint P rfl table 483) + (packedPoint P rfl table 484) + (packedPoint P rfl table 485) + (packedPoint P rfl table 486) + (packedPoint P rfl table 487) + (packedPoint P rfl table 488) + (packedPoint P rfl table 489) + (packedPoint P rfl table 493) + (packedPoint P rfl table 494) + (packedPoint P rfl table 495) + (packedPoint P rfl table 496) + (packedPoint P rfl table 497) + (packedPoint P rfl table 498) + (packedPoint P rfl table 499) + (packedPoint P rfl table 500) + (packedPoint P rfl table 501) + (packedPoint P rfl table 502) + (packedPoint P rfl table 503) + (packedPoint P rfl table 504) + (packedPoint P rfl table 505) + (packedPoint P rfl table 506) + (packedPoint P rfl table 507) + (packedPoint P rfl table 508) + (packedPoint P rfl table 509) + (packedPoint P rfl table 510) + (packedPoint P rfl table 511) + (packedPoint P rfl table 512) + (packedPoint P rfl table 513) + (packedPoint P rfl table 514) + (packedPoint P rfl table 515) + (packedPoint P rfl table 516) + (packedPoint P rfl table 517) + (packedPoint P rfl table 518) + (packedPoint P rfl table 519) + (packedPoint P rfl table 520) + (packedPoint P rfl table 521) + (packedPoint P rfl table 527) + (packedPoint P rfl table 533) + (packedPoint P rfl table 539) + (packedPoint P rfl table 545) + (packedPoint P rfl table 551) + (packedPoint P rfl table 557) + (packedPoint P rfl table 563) + (packedPoint P rfl table 569) + (packedPoint P rfl table 575) + (packedPoint P rfl table 581) + (packedPoint P rfl table 587) + (packedPoint P rfl table 593) + (packedPoint P rfl table 599) + (packedPoint P rfl table 605) + (packedPoint P rfl table 611) + (packedPoint P rfl table 617) + (packedPoint P rfl table 623) + (packedPoint P rfl table 629) + (packedPoint P rfl table 635) + (packedPoint P rfl table 641) + (packedPoint P rfl table 647) + (packedPoint P rfl table 648) + (packedPoint P rfl table 649) + (packedPoint P rfl table 650) + (packedPoint P rfl table 651) + (packedPoint P rfl table 652) + (packedPoint P rfl table 653) + (packedPoint P rfl table 654) + (packedPoint P rfl table 655) + (packedPoint P rfl table 656) + (packedPoint P rfl table 657) + (packedPoint P rfl table 658) + (packedPoint P rfl table 659) + (packedPoint P rfl table 660) + (packedPoint P rfl table 661) + (packedPoint P rfl table 662) + (packedPoint P rfl table 663) + (packedPoint P rfl table 664) + (packedPoint P rfl table 665) + (packedPoint P rfl table 666) + (packedPoint P rfl table 667) + (packedPoint P rfl table 668) + (packedPoint P rfl table 672)) ≤ (packedPoint P rfl table 10))
  have at672 : packedPoint P rfl table 672=P.scalar 672 := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=672 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (672:ℕ)≠0),dite_eq_right none]
    rfl
  have at493 : packedPoint P rfl table 493=P.scalar 493 := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=493 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (493:ℕ)≠0),dite_eq_right none]
    rfl
  have at494 : packedPoint P rfl table 494=(P.nodeColumn .B ⟨0,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=494 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (494:ℕ)≠0),dite_eq_right none]
    rfl
  have at495 : packedPoint P rfl table 495=(P.nodeColumn .B ⟨1,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=495 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (495:ℕ)≠0),dite_eq_right none]
    rfl
  have at504 : packedPoint P rfl table 504=(P.nodeColumn .B ⟨10,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=504 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (504:ℕ)≠0),dite_eq_right none]
    rfl
  have at505 : packedPoint P rfl table 505=(P.nodeColumn .B ⟨11,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=505 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (505:ℕ)≠0),dite_eq_right none]
    rfl
  have at506 : packedPoint P rfl table 506=(P.nodeColumn .B ⟨12,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=506 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (506:ℕ)≠0),dite_eq_right none]
    rfl
  have at507 : packedPoint P rfl table 507=(P.nodeColumn .B ⟨13,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=507 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (507:ℕ)≠0),dite_eq_right none]
    rfl
  have at508 : packedPoint P rfl table 508=(P.nodeColumn .B ⟨14,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=508 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (508:ℕ)≠0),dite_eq_right none]
    rfl
  have at509 : packedPoint P rfl table 509=(P.nodeColumn .B ⟨15,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=509 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (509:ℕ)≠0),dite_eq_right none]
    rfl
  have at510 : packedPoint P rfl table 510=(P.nodeColumn .B ⟨16,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=510 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (510:ℕ)≠0),dite_eq_right none]
    rfl
  have at511 : packedPoint P rfl table 511=(P.nodeColumn .B ⟨17,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=511 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (511:ℕ)≠0),dite_eq_right none]
    rfl
  have at512 : packedPoint P rfl table 512=(P.nodeColumn .B ⟨18,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=512 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (512:ℕ)≠0),dite_eq_right none]
    rfl
  have at513 : packedPoint P rfl table 513=(P.nodeColumn .B ⟨19,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=513 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (513:ℕ)≠0),dite_eq_right none]
    rfl
  have at496 : packedPoint P rfl table 496=(P.nodeColumn .B ⟨2,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=496 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (496:ℕ)≠0),dite_eq_right none]
    rfl
  have at514 : packedPoint P rfl table 514=(P.nodeColumn .B ⟨20,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=514 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (514:ℕ)≠0),dite_eq_right none]
    rfl
  have at515 : packedPoint P rfl table 515=(P.nodeColumn .B ⟨21,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=515 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (515:ℕ)≠0),dite_eq_right none]
    rfl
  have at516 : packedPoint P rfl table 516=(P.nodeColumn .B ⟨22,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=516 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (516:ℕ)≠0),dite_eq_right none]
    rfl
  have at517 : packedPoint P rfl table 517=(P.nodeColumn .B ⟨23,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=517 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (517:ℕ)≠0),dite_eq_right none]
    rfl
  have at518 : packedPoint P rfl table 518=(P.nodeColumn .B ⟨24,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=518 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (518:ℕ)≠0),dite_eq_right none]
    rfl
  have at519 : packedPoint P rfl table 519=(P.nodeColumn .B ⟨25,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=519 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (519:ℕ)≠0),dite_eq_right none]
    rfl
  have at520 : packedPoint P rfl table 520=(P.nodeColumn .B ⟨26,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=520 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (520:ℕ)≠0),dite_eq_right none]
    rfl
  have at497 : packedPoint P rfl table 497=(P.nodeColumn .B ⟨3,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=497 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (497:ℕ)≠0),dite_eq_right none]
    rfl
  have at498 : packedPoint P rfl table 498=(P.nodeColumn .B ⟨4,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=498 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (498:ℕ)≠0),dite_eq_right none]
    rfl
  have at499 : packedPoint P rfl table 499=(P.nodeColumn .B ⟨5,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=499 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (499:ℕ)≠0),dite_eq_right none]
    rfl
  have at500 : packedPoint P rfl table 500=(P.nodeColumn .B ⟨6,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=500 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (500:ℕ)≠0),dite_eq_right none]
    rfl
  have at501 : packedPoint P rfl table 501=(P.nodeColumn .B ⟨7,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=501 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (501:ℕ)≠0),dite_eq_right none]
    rfl
  have at502 : packedPoint P rfl table 502=(P.nodeColumn .B ⟨8,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=502 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (502:ℕ)≠0),dite_eq_right none]
    rfl
  have at503 : packedPoint P rfl table 503=(P.nodeColumn .B ⟨9,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=503 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (503:ℕ)≠0),dite_eq_right none]
    rfl
  have at310 : packedPoint P rfl table 310=(P.nodeColumn .T ⟨0,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=310 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (310:ℕ)≠0),dite_eq_right none]
    rfl
  have at311 : packedPoint P rfl table 311=(P.nodeColumn .T ⟨1,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=311 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (311:ℕ)≠0),dite_eq_right none]
    rfl
  have at320 : packedPoint P rfl table 320=(P.nodeColumn .T ⟨10,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=320 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (320:ℕ)≠0),dite_eq_right none]
    rfl
  have at321 : packedPoint P rfl table 321=(P.nodeColumn .T ⟨11,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=321 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (321:ℕ)≠0),dite_eq_right none]
    rfl
  have at322 : packedPoint P rfl table 322=(P.nodeColumn .T ⟨12,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=322 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (322:ℕ)≠0),dite_eq_right none]
    rfl
  have at323 : packedPoint P rfl table 323=(P.nodeColumn .T ⟨13,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=323 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (323:ℕ)≠0),dite_eq_right none]
    rfl
  have at324 : packedPoint P rfl table 324=(P.nodeColumn .T ⟨14,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=324 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (324:ℕ)≠0),dite_eq_right none]
    rfl
  have at325 : packedPoint P rfl table 325=(P.nodeColumn .T ⟨15,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=325 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (325:ℕ)≠0),dite_eq_right none]
    rfl
  have at326 : packedPoint P rfl table 326=(P.nodeColumn .T ⟨16,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=326 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (326:ℕ)≠0),dite_eq_right none]
    rfl
  have at327 : packedPoint P rfl table 327=(P.nodeColumn .T ⟨17,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=327 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (327:ℕ)≠0),dite_eq_right none]
    rfl
  have at328 : packedPoint P rfl table 328=(P.nodeColumn .T ⟨18,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=328 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (328:ℕ)≠0),dite_eq_right none]
    rfl
  have at329 : packedPoint P rfl table 329=(P.nodeColumn .T ⟨19,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=329 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (329:ℕ)≠0),dite_eq_right none]
    rfl
  have at312 : packedPoint P rfl table 312=(P.nodeColumn .T ⟨2,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=312 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (312:ℕ)≠0),dite_eq_right none]
    rfl
  have at330 : packedPoint P rfl table 330=(P.nodeColumn .T ⟨20,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=330 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (330:ℕ)≠0),dite_eq_right none]
    rfl
  have at331 : packedPoint P rfl table 331=(P.nodeColumn .T ⟨21,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=331 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (331:ℕ)≠0),dite_eq_right none]
    rfl
  have at332 : packedPoint P rfl table 332=(P.nodeColumn .T ⟨22,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=332 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (332:ℕ)≠0),dite_eq_right none]
    rfl
  have at333 : packedPoint P rfl table 333=(P.nodeColumn .T ⟨23,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=333 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (333:ℕ)≠0),dite_eq_right none]
    rfl
  have at334 : packedPoint P rfl table 334=(P.nodeColumn .T ⟨24,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=334 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (334:ℕ)≠0),dite_eq_right none]
    rfl
  have at335 : packedPoint P rfl table 335=(P.nodeColumn .T ⟨25,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=335 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (335:ℕ)≠0),dite_eq_right none]
    rfl
  have at336 : packedPoint P rfl table 336=(P.nodeColumn .T ⟨26,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=336 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (336:ℕ)≠0),dite_eq_right none]
    rfl
  have at337 : packedPoint P rfl table 337=(P.nodeColumn .T ⟨27,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=337 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (337:ℕ)≠0),dite_eq_right none]
    rfl
  have at338 : packedPoint P rfl table 338=(P.nodeColumn .T ⟨28,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=338 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (338:ℕ)≠0),dite_eq_right none]
    rfl
  have at339 : packedPoint P rfl table 339=(P.nodeColumn .T ⟨29,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=339 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (339:ℕ)≠0),dite_eq_right none]
    rfl
  have at313 : packedPoint P rfl table 313=(P.nodeColumn .T ⟨3,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=313 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (313:ℕ)≠0),dite_eq_right none]
    rfl
  have at314 : packedPoint P rfl table 314=(P.nodeColumn .T ⟨4,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=314 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (314:ℕ)≠0),dite_eq_right none]
    rfl
  have at315 : packedPoint P rfl table 315=(P.nodeColumn .T ⟨5,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=315 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (315:ℕ)≠0),dite_eq_right none]
    rfl
  have at316 : packedPoint P rfl table 316=(P.nodeColumn .T ⟨6,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=316 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (316:ℕ)≠0),dite_eq_right none]
    rfl
  have at317 : packedPoint P rfl table 317=(P.nodeColumn .T ⟨7,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=317 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (317:ℕ)≠0),dite_eq_right none]
    rfl
  have at318 : packedPoint P rfl table 318=(P.nodeColumn .T ⟨8,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=318 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (318:ℕ)≠0),dite_eq_right none]
    rfl
  have at319 : packedPoint P rfl table 319=(P.nodeColumn .T ⟨9,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=319 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (319:ℕ)≠0),dite_eq_right none]
    rfl
  have at647 : packedPoint P rfl table 647=(P.nodePole (nodePaletteIndex 45) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=647 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (647:ℕ)≠0),dite_eq_right none]
    rfl
  have at648 : packedPoint P rfl table 648=(P.nodePole (nodePaletteIndex 46) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=648 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (648:ℕ)≠0),dite_eq_right none]
    rfl
  have at657 : packedPoint P rfl table 657=(P.nodePole (nodePaletteIndex 55) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=657 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (657:ℕ)≠0),dite_eq_right none]
    rfl
  have at658 : packedPoint P rfl table 658=(P.nodePole (nodePaletteIndex 56) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=658 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (658:ℕ)≠0),dite_eq_right none]
    rfl
  have at659 : packedPoint P rfl table 659=(P.nodePole (nodePaletteIndex 57) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=659 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (659:ℕ)≠0),dite_eq_right none]
    rfl
  have at660 : packedPoint P rfl table 660=(P.nodePole (nodePaletteIndex 58) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=660 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (660:ℕ)≠0),dite_eq_right none]
    rfl
  have at661 : packedPoint P rfl table 661=(P.nodePole (nodePaletteIndex 59) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=661 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (661:ℕ)≠0),dite_eq_right none]
    rfl
  have at662 : packedPoint P rfl table 662=(P.nodePole (nodePaletteIndex 60) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=662 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (662:ℕ)≠0),dite_eq_right none]
    rfl
  have at663 : packedPoint P rfl table 663=(P.nodePole (nodePaletteIndex 61) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=663 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (663:ℕ)≠0),dite_eq_right none]
    rfl
  have at664 : packedPoint P rfl table 664=(P.nodePole (nodePaletteIndex 62) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=664 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (664:ℕ)≠0),dite_eq_right none]
    rfl
  have at665 : packedPoint P rfl table 665=(P.nodePole (nodePaletteIndex 63) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=665 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (665:ℕ)≠0),dite_eq_right none]
    rfl
  have at666 : packedPoint P rfl table 666=(P.nodePole (nodePaletteIndex 64) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=666 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (666:ℕ)≠0),dite_eq_right none]
    rfl
  have at649 : packedPoint P rfl table 649=(P.nodePole (nodePaletteIndex 47) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=649 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (649:ℕ)≠0),dite_eq_right none]
    rfl
  have at667 : packedPoint P rfl table 667=(P.nodePole (nodePaletteIndex 65) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=667 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (667:ℕ)≠0),dite_eq_right none]
    rfl
  have at650 : packedPoint P rfl table 650=(P.nodePole (nodePaletteIndex 48) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=650 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (650:ℕ)≠0),dite_eq_right none]
    rfl
  have at651 : packedPoint P rfl table 651=(P.nodePole (nodePaletteIndex 49) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=651 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (651:ℕ)≠0),dite_eq_right none]
    rfl
  have at652 : packedPoint P rfl table 652=(P.nodePole (nodePaletteIndex 50) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=652 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (652:ℕ)≠0),dite_eq_right none]
    rfl
  have at653 : packedPoint P rfl table 653=(P.nodePole (nodePaletteIndex 51) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=653 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (653:ℕ)≠0),dite_eq_right none]
    rfl
  have at654 : packedPoint P rfl table 654=(P.nodePole (nodePaletteIndex 52) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=654 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (654:ℕ)≠0),dite_eq_right none]
    rfl
  have at655 : packedPoint P rfl table 655=(P.nodePole (nodePaletteIndex 53) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=655 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (655:ℕ)≠0),dite_eq_right none]
    rfl
  have at656 : packedPoint P rfl table 656=(P.nodePole (nodePaletteIndex 54) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=656 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (656:ℕ)≠0),dite_eq_right none]
    rfl
  have at466 : packedPoint P rfl table 466=(P.nodePole (nodePaletteIndex 22) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=466 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (466:ℕ)≠0),dite_eq_right none]
    rfl
  have at467 : packedPoint P rfl table 467=(P.nodePole (nodePaletteIndex 23) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=467 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (467:ℕ)≠0),dite_eq_right none]
    rfl
  have at476 : packedPoint P rfl table 476=(P.nodePole (nodePaletteIndex 32) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=476 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (476:ℕ)≠0),dite_eq_right none]
    rfl
  have at477 : packedPoint P rfl table 477=(P.nodePole (nodePaletteIndex 33) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=477 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (477:ℕ)≠0),dite_eq_right none]
    rfl
  have at478 : packedPoint P rfl table 478=(P.nodePole (nodePaletteIndex 34) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=478 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (478:ℕ)≠0),dite_eq_right none]
    rfl
  have at479 : packedPoint P rfl table 479=(P.nodePole (nodePaletteIndex 35) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=479 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (479:ℕ)≠0),dite_eq_right none]
    rfl
  have at480 : packedPoint P rfl table 480=(P.nodePole (nodePaletteIndex 36) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=480 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (480:ℕ)≠0),dite_eq_right none]
    rfl
  have at481 : packedPoint P rfl table 481=(P.nodePole (nodePaletteIndex 37) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=481 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (481:ℕ)≠0),dite_eq_right none]
    rfl
  have at482 : packedPoint P rfl table 482=(P.nodePole (nodePaletteIndex 38) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=482 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (482:ℕ)≠0),dite_eq_right none]
    rfl
  have at483 : packedPoint P rfl table 483=(P.nodePole (nodePaletteIndex 39) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=483 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (483:ℕ)≠0),dite_eq_right none]
    rfl
  have at484 : packedPoint P rfl table 484=(P.nodePole (nodePaletteIndex 40) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=484 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (484:ℕ)≠0),dite_eq_right none]
    rfl
  have at485 : packedPoint P rfl table 485=(P.nodePole (nodePaletteIndex 41) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=485 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (485:ℕ)≠0),dite_eq_right none]
    rfl
  have at468 : packedPoint P rfl table 468=(P.nodePole (nodePaletteIndex 24) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=468 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (468:ℕ)≠0),dite_eq_right none]
    rfl
  have at486 : packedPoint P rfl table 486=(P.nodePole (nodePaletteIndex 42) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=486 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (486:ℕ)≠0),dite_eq_right none]
    rfl
  have at487 : packedPoint P rfl table 487=(P.nodePole (nodePaletteIndex 43) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=487 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (487:ℕ)≠0),dite_eq_right none]
    rfl
  have at488 : packedPoint P rfl table 488=(P.nodePole (nodePaletteIndex 44) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=488 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (488:ℕ)≠0),dite_eq_right none]
    rfl
  have at469 : packedPoint P rfl table 469=(P.nodePole (nodePaletteIndex 25) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=469 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (469:ℕ)≠0),dite_eq_right none]
    rfl
  have at470 : packedPoint P rfl table 470=(P.nodePole (nodePaletteIndex 26) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=470 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (470:ℕ)≠0),dite_eq_right none]
    rfl
  have at471 : packedPoint P rfl table 471=(P.nodePole (nodePaletteIndex 27) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=471 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (471:ℕ)≠0),dite_eq_right none]
    rfl
  have at472 : packedPoint P rfl table 472=(P.nodePole (nodePaletteIndex 28) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=472 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (472:ℕ)≠0),dite_eq_right none]
    rfl
  have at473 : packedPoint P rfl table 473=(P.nodePole (nodePaletteIndex 29) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=473 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (473:ℕ)≠0),dite_eq_right none]
    rfl
  have at474 : packedPoint P rfl table 474=(P.nodePole (nodePaletteIndex 30) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=474 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (474:ℕ)≠0),dite_eq_right none]
    rfl
  have at475 : packedPoint P rfl table 475=(P.nodePole (nodePaletteIndex 31) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=475 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (475:ℕ)≠0),dite_eq_right none]
    rfl
  have at10 : packedPoint P rfl table 10=P.scalar 10 := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=10 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (10:ℕ)≠0),dite_eq_right none]
    rfl
  have at668 : packedPoint P rfl table 668=((P.originalBig 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=668 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (668:ℕ)≠0),dite_eq_right none]
    rfl
  have at489 : packedPoint P rfl table 489=((P.originalBig 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=489 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (489:ℕ)≠0),dite_eq_right none]
    rfl
  have at551 : packedPoint P rfl table 551=((P.originalBucket .largeOrder 2 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=551 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (551:ℕ)≠0),dite_eq_right none]
    rfl
  have at545 : packedPoint P rfl table 545=((P.originalBucket .highPole 2 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=545 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (545:ℕ)≠0),dite_eq_right none]
    rfl
  have at539 : packedPoint P rfl table 539=((P.originalBucket .remainder 2 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=539 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (539:ℕ)≠0),dite_eq_right none]
    rfl
  have at569 : packedPoint P rfl table 569=((P.originalBucket .largeOrder 2 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=569 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (569:ℕ)≠0),dite_eq_right none]
    rfl
  have at563 : packedPoint P rfl table 563=((P.originalBucket .highPole 2 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=563 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (563:ℕ)≠0),dite_eq_right none]
    rfl
  have at557 : packedPoint P rfl table 557=((P.originalBucket .remainder 2 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=557 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (557:ℕ)≠0),dite_eq_right none]
    rfl
  have at587 : packedPoint P rfl table 587=((P.originalBucket .largeOrder 2 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=587 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (587:ℕ)≠0),dite_eq_right none]
    rfl
  have at581 : packedPoint P rfl table 581=((P.originalBucket .highPole 2 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=581 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (581:ℕ)≠0),dite_eq_right none]
    rfl
  have at575 : packedPoint P rfl table 575=((P.originalBucket .remainder 2 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=575 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (575:ℕ)≠0),dite_eq_right none]
    rfl
  have at605 : packedPoint P rfl table 605=((P.originalBucket .largeOrder 2 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=605 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (605:ℕ)≠0),dite_eq_right none]
    rfl
  have at599 : packedPoint P rfl table 599=((P.originalBucket .highPole 2 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=599 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (599:ℕ)≠0),dite_eq_right none]
    rfl
  have at593 : packedPoint P rfl table 593=((P.originalBucket .remainder 2 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=593 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (593:ℕ)≠0),dite_eq_right none]
    rfl
  have at623 : packedPoint P rfl table 623=((P.originalBucket .largeOrder 2 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=623 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (623:ℕ)≠0),dite_eq_right none]
    rfl
  have at617 : packedPoint P rfl table 617=((P.originalBucket .highPole 2 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=617 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (617:ℕ)≠0),dite_eq_right none]
    rfl
  have at611 : packedPoint P rfl table 611=((P.originalBucket .remainder 2 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=611 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (611:ℕ)≠0),dite_eq_right none]
    rfl
  have at641 : packedPoint P rfl table 641=((P.originalBucket .largeOrder 2 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=641 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (641:ℕ)≠0),dite_eq_right none]
    rfl
  have at635 : packedPoint P rfl table 635=((P.originalBucket .highPole 2 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=635 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (635:ℕ)≠0),dite_eq_right none]
    rfl
  have at629 : packedPoint P rfl table 629=((P.originalBucket .remainder 2 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=629 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (629:ℕ)≠0),dite_eq_right none]
    rfl
  have at533 : packedPoint P rfl table 533=((P.originalBucket .largeOrder 2 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=533 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (533:ℕ)≠0),dite_eq_right none]
    rfl
  have at527 : packedPoint P rfl table 527=((P.originalBucket .highPole 2 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=527 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (527:ℕ)≠0),dite_eq_right none]
    rfl
  have at521 : packedPoint P rfl table 521=((P.originalBucket .remainder 2 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=521 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (521:ℕ)≠0),dite_eq_right none]
    rfl
  have at370 : packedPoint P rfl table 370=((P.originalBucket .largeOrder 1 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=370 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (370:ℕ)≠0),dite_eq_right none]
    rfl
  have at364 : packedPoint P rfl table 364=((P.originalBucket .highPole 1 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=364 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (364:ℕ)≠0),dite_eq_right none]
    rfl
  have at358 : packedPoint P rfl table 358=((P.originalBucket .remainder 1 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=358 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (358:ℕ)≠0),dite_eq_right none]
    rfl
  have at388 : packedPoint P rfl table 388=((P.originalBucket .largeOrder 1 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=388 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (388:ℕ)≠0),dite_eq_right none]
    rfl
  have at382 : packedPoint P rfl table 382=((P.originalBucket .highPole 1 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=382 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (382:ℕ)≠0),dite_eq_right none]
    rfl
  have at376 : packedPoint P rfl table 376=((P.originalBucket .remainder 1 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=376 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (376:ℕ)≠0),dite_eq_right none]
    rfl
  have at352 : packedPoint P rfl table 352=((P.originalBucket .largeOrder 1 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=352 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (352:ℕ)≠0),dite_eq_right none]
    rfl
  have at346 : packedPoint P rfl table 346=((P.originalBucket .highPole 1 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=346 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (346:ℕ)≠0),dite_eq_right none]
    rfl
  have at340 : packedPoint P rfl table 340=((P.originalBucket .remainder 1 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=340 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (340:ℕ)≠0),dite_eq_right none]
    rfl
  have at406 : packedPoint P rfl table 406=((P.originalBucket .largeOrder 1 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=406 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (406:ℕ)≠0),dite_eq_right none]
    rfl
  have at400 : packedPoint P rfl table 400=((P.originalBucket .highPole 1 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=400 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (400:ℕ)≠0),dite_eq_right none]
    rfl
  have at394 : packedPoint P rfl table 394=((P.originalBucket .remainder 1 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=394 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (394:ℕ)≠0),dite_eq_right none]
    rfl
  have at424 : packedPoint P rfl table 424=((P.originalBucket .largeOrder 1 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=424 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (424:ℕ)≠0),dite_eq_right none]
    rfl
  have at418 : packedPoint P rfl table 418=((P.originalBucket .highPole 1 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=418 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (418:ℕ)≠0),dite_eq_right none]
    rfl
  have at412 : packedPoint P rfl table 412=((P.originalBucket .remainder 1 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=412 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (412:ℕ)≠0),dite_eq_right none]
    rfl
  have at442 : packedPoint P rfl table 442=((P.originalBucket .largeOrder 1 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=442 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (442:ℕ)≠0),dite_eq_right none]
    rfl
  have at436 : packedPoint P rfl table 436=((P.originalBucket .highPole 1 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=436 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (436:ℕ)≠0),dite_eq_right none]
    rfl
  have at430 : packedPoint P rfl table 430=((P.originalBucket .remainder 1 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=430 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (430:ℕ)≠0),dite_eq_right none]
    rfl
  have at460 : packedPoint P rfl table 460=((P.originalBucket .largeOrder 1 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=460 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (460:ℕ)≠0),dite_eq_right none]
    rfl
  have at454 : packedPoint P rfl table 454=((P.originalBucket .highPole 1 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=454 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (454:ℕ)≠0),dite_eq_right none]
    rfl
  have at448 : packedPoint P rfl table 448=((P.originalBucket .remainder 1 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=448 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (448:ℕ)≠0),dite_eq_right none]
    rfl
  simp only [at672,at493,at494,at495,at504,at505,at506,at507,at508,at509,at510,at511,at512,at513,at496,at514,at515,at516,at517,at518,at519,at520,at497,at498,at499,at500,at501,at502,at503,at310,at311,at320,at321,at322,at323,at324,at325,at326,at327,at328,at329,at312,at330,at331,at332,at333,at334,at335,at336,at337,at338,at339,at313,at314,at315,at316,at317,at318,at319,at647,at648,at657,at658,at659,at660,at661,at662,at663,at664,at665,at666,at649,at667,at650,at651,at652,at653,at654,at655,at656,at466,at467,at476,at477,at478,at479,at480,at481,at482,at483,at484,at485,at468,at486,at487,at488,at469,at470,at471,at472,at473,at474,at475,at10,at668,at489,at551,at545,at539,at569,at563,at557,at587,at581,at575,at605,at599,at593,at623,at617,at611,at641,at635,at629,at533,at527,at521,at370,at364,at358,at388,at382,at376,at352,at346,at340,at406,at400,at394,at424,at418,at412,at442,at436,at430,at460,at454,at448,empty493,empty672]
  simp only [packedExcess,packedOriginalCost,packedOriginalCount,packedExteriorFold,packedOriginalFold,
    packedPoleLeading,packedPoleR,packedPoleEven,packedEligibleHigh] at budget
  try simp only [Fin.sum_univ_three,
    show nodeKindOfIndex (0 : Fin 3) = .H by rfl,
    show nodeKindOfIndex (1 : Fin 3) = .T by rfl,
    show nodeKindOfIndex (2 : Fin 3) = .B by rfl,
    Fin.val_zero,Fin.val_one,Fin.val_two] at budget
  simp only [sumOriginalAtH,sumOriginalAtT,sumOriginalAtB] at budget
  try rw [sum_nodePalette] at budget
  rw [sum_nodePalette] at budget
  try simp only [sumOrdinalExt] at budget
  try simp only [sumOrdinalH] at budget
  try simp only [sumOrdinalT] at budget
  try simp only [sumOrdinalB] at budget
  try simp only [sum_fin3,sum_fin7,sum_fin32,sum_fin66,finiteSum25,finiteSum27,finiteSum29,finiteSum30] at budget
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
  try rw [asNumeral66_40] at budget
  try rw [asNumeral66_39] at budget
  try rw [asNumeral66_38] at budget
  try rw [asNumeral66_37] at budget
  try rw [asNumeral66_36] at budget
  try rw [asNumeral66_35] at budget
  try rw [asNumeral66_34] at budget
  try rw [asNumeral66_33] at budget
  try rw [asNumeral66_32] at budget
  try rw [asNumeral32_31] at budget
  try rw [asNumeral66_31] at budget
  try rw [asNumeral32_30] at budget
  try rw [asNumeral66_30] at budget
  try rw [asNumeral30_29] at budget
  try rw [asNumeral32_29] at budget
  try rw [asNumeral66_29] at budget
  try rw [asNumeral29_28] at budget
  try rw [asNumeral30_28] at budget
  try rw [asNumeral32_28] at budget
  try rw [asNumeral66_28] at budget
  try rw [asNumeral29_27] at budget
  try rw [asNumeral30_27] at budget
  try rw [asNumeral32_27] at budget
  try rw [asNumeral66_27] at budget
  try rw [asNumeral27_26] at budget
  try rw [asNumeral29_26] at budget
  try rw [asNumeral30_26] at budget
  try rw [asNumeral32_26] at budget
  try rw [asNumeral66_26] at budget
  try rw [asNumeral27_25] at budget
  try rw [asNumeral29_25] at budget
  try rw [asNumeral30_25] at budget
  try rw [asNumeral32_25] at budget
  try rw [asNumeral66_25] at budget
  try rw [asNumeral25_24] at budget
  try rw [asNumeral27_24] at budget
  try rw [asNumeral29_24] at budget
  try rw [asNumeral30_24] at budget
  try rw [asNumeral32_24] at budget
  try rw [asNumeral66_24] at budget
  try rw [asNumeral25_23] at budget
  try rw [asNumeral27_23] at budget
  try rw [asNumeral29_23] at budget
  try rw [asNumeral30_23] at budget
  try rw [asNumeral32_23] at budget
  try rw [asNumeral66_23] at budget
  try rw [asNumeral25_22] at budget
  try rw [asNumeral27_22] at budget
  try rw [asNumeral29_22] at budget
  try rw [asNumeral30_22] at budget
  try rw [asNumeral32_22] at budget
  try rw [asNumeral66_22] at budget
  try rw [asNumeral25_21] at budget
  try rw [asNumeral27_21] at budget
  try rw [asNumeral29_21] at budget
  try rw [asNumeral30_21] at budget
  try rw [asNumeral32_21] at budget
  try rw [asNumeral66_21] at budget
  try rw [asNumeral25_20] at budget
  try rw [asNumeral27_20] at budget
  try rw [asNumeral29_20] at budget
  try rw [asNumeral30_20] at budget
  try rw [asNumeral32_20] at budget
  try rw [asNumeral66_20] at budget
  try rw [asNumeral25_19] at budget
  try rw [asNumeral27_19] at budget
  try rw [asNumeral29_19] at budget
  try rw [asNumeral30_19] at budget
  try rw [asNumeral32_19] at budget
  try rw [asNumeral66_19] at budget
  try rw [asNumeral25_18] at budget
  try rw [asNumeral27_18] at budget
  try rw [asNumeral29_18] at budget
  try rw [asNumeral30_18] at budget
  try rw [asNumeral32_18] at budget
  try rw [asNumeral66_18] at budget
  try rw [asNumeral25_17] at budget
  try rw [asNumeral27_17] at budget
  try rw [asNumeral29_17] at budget
  try rw [asNumeral30_17] at budget
  try rw [asNumeral32_17] at budget
  try rw [asNumeral66_17] at budget
  try rw [asNumeral25_16] at budget
  try rw [asNumeral27_16] at budget
  try rw [asNumeral29_16] at budget
  try rw [asNumeral30_16] at budget
  try rw [asNumeral32_16] at budget
  try rw [asNumeral66_16] at budget
  try rw [asNumeral25_15] at budget
  try rw [asNumeral27_15] at budget
  try rw [asNumeral29_15] at budget
  try rw [asNumeral30_15] at budget
  try rw [asNumeral32_15] at budget
  try rw [asNumeral66_15] at budget
  try rw [asNumeral25_14] at budget
  try rw [asNumeral27_14] at budget
  try rw [asNumeral29_14] at budget
  try rw [asNumeral30_14] at budget
  try rw [asNumeral32_14] at budget
  try rw [asNumeral66_14] at budget
  try rw [asNumeral25_13] at budget
  try rw [asNumeral27_13] at budget
  try rw [asNumeral29_13] at budget
  try rw [asNumeral30_13] at budget
  try rw [asNumeral32_13] at budget
  try rw [asNumeral66_13] at budget
  try rw [asNumeral25_12] at budget
  try rw [asNumeral27_12] at budget
  try rw [asNumeral29_12] at budget
  try rw [asNumeral30_12] at budget
  try rw [asNumeral32_12] at budget
  try rw [asNumeral66_12] at budget
  try rw [asNumeral25_11] at budget
  try rw [asNumeral27_11] at budget
  try rw [asNumeral29_11] at budget
  try rw [asNumeral30_11] at budget
  try rw [asNumeral32_11] at budget
  try rw [asNumeral66_11] at budget
  try rw [asNumeral25_10] at budget
  try rw [asNumeral27_10] at budget
  try rw [asNumeral29_10] at budget
  try rw [asNumeral30_10] at budget
  try rw [asNumeral32_10] at budget
  try rw [asNumeral66_10] at budget
  try rw [asNumeral25_9] at budget
  try rw [asNumeral27_9] at budget
  try rw [asNumeral29_9] at budget
  try rw [asNumeral30_9] at budget
  try rw [asNumeral32_9] at budget
  try rw [asNumeral66_9] at budget
  try rw [asNumeral25_8] at budget
  try rw [asNumeral27_8] at budget
  try rw [asNumeral29_8] at budget
  try rw [asNumeral30_8] at budget
  try rw [asNumeral32_8] at budget
  try rw [asNumeral66_8] at budget
  try rw [asNumeral25_7] at budget
  try rw [asNumeral27_7] at budget
  try rw [asNumeral29_7] at budget
  try rw [asNumeral30_7] at budget
  try rw [asNumeral32_7] at budget
  try rw [asNumeral66_7] at budget
  try rw [asNumeral7_6] at budget
  try rw [asNumeral25_6] at budget
  try rw [asNumeral27_6] at budget
  try rw [asNumeral29_6] at budget
  try rw [asNumeral30_6] at budget
  try rw [asNumeral32_6] at budget
  try rw [asNumeral66_6] at budget
  try rw [asNumeral7_5] at budget
  try rw [asNumeral25_5] at budget
  try rw [asNumeral27_5] at budget
  try rw [asNumeral29_5] at budget
  try rw [asNumeral30_5] at budget
  try rw [asNumeral32_5] at budget
  try rw [asNumeral66_5] at budget
  try rw [asNumeral7_4] at budget
  try rw [asNumeral25_4] at budget
  try rw [asNumeral27_4] at budget
  try rw [asNumeral29_4] at budget
  try rw [asNumeral30_4] at budget
  try rw [asNumeral32_4] at budget
  try rw [asNumeral66_4] at budget
  try rw [asNumeral7_3] at budget
  try rw [asNumeral25_3] at budget
  try rw [asNumeral27_3] at budget
  try rw [asNumeral29_3] at budget
  try rw [asNumeral30_3] at budget
  try rw [asNumeral32_3] at budget
  try rw [asNumeral66_3] at budget
  try rw [asNumeral3_2] at budget
  try rw [asNumeral7_2] at budget
  try rw [asNumeral25_2] at budget
  try rw [asNumeral27_2] at budget
  try rw [asNumeral29_2] at budget
  try rw [asNumeral30_2] at budget
  try rw [asNumeral32_2] at budget
  try rw [asNumeral66_2] at budget
  try rw [asNumeral3_1] at budget
  try rw [asNumeral7_1] at budget
  try rw [asNumeral25_1] at budget
  try rw [asNumeral27_1] at budget
  try rw [asNumeral29_1] at budget
  try rw [asNumeral30_1] at budget
  try rw [asNumeral32_1] at budget
  try rw [asNumeral66_1] at budget
  try simp only [knownExt0leading,knownExt0middle,knownExt0order,knownExt1leading,knownExt1middle,knownExt1order,knownExt2leading,knownExt2middle,knownExt2order,knownExt3leading,knownExt3middle,knownExt3order,knownExt4leading,knownExt4middle,knownExt4order,knownExt5leading,knownExt5middle,knownExt5order,knownExt6leading,knownExt6middle,knownExt6order,knownExt7leading,knownExt7middle,knownExt7order,knownExt8leading,knownExt8middle,knownExt8order,knownExt9leading,knownExt9middle,knownExt9order,knownExt10leading,knownExt10middle,knownExt10order,knownExt11leading,knownExt11middle,knownExt11order,knownExt12leading,knownExt12middle,knownExt12order,knownExt13leading,knownExt13middle,knownExt13order,knownExt14leading,knownExt14middle,knownExt14order,knownExt15leading,knownExt15middle,knownExt15order,knownExt16leading,knownExt16middle,knownExt16order,knownExt17leading,knownExt17middle,knownExt17order,knownExt18leading,knownExt18middle,knownExt18order,knownExt19leading,knownExt19middle,knownExt19order,knownExt20leading,knownExt20middle,knownExt20order,knownExt21leading,knownExt21middle,knownExt21order,knownExt22leading,knownExt22middle,knownExt22order,knownExt23leading,knownExt23middle,knownExt23order,knownExt24leading,knownExt24middle,knownExt24order,knownExt25leading,knownExt25middle,knownExt25order,knownExt26leading,knownExt26middle,knownExt26order,knownExt27leading,knownExt27middle,knownExt27order,knownExt28leading,knownExt28middle,knownExt28order,knownH0leading,knownH0middle,knownH0order,knownH1leading,knownH1middle,knownH1order,knownH2leading,knownH2middle,knownH2order,knownH3leading,knownH3middle,knownH3order,knownH4leading,knownH4middle,knownH4order,knownH5leading,knownH5middle,knownH5order,knownH6leading,knownH6middle,knownH6order,knownH7leading,knownH7middle,knownH7order,knownH8leading,knownH8middle,knownH8order,knownH9leading,knownH9middle,knownH9order,knownH10leading,knownH10middle,knownH10order,knownH11leading,knownH11middle,knownH11order,knownH12leading,knownH12middle,knownH12order,knownH13leading,knownH13middle,knownH13order,knownH14leading,knownH14middle,knownH14order,knownH15leading,knownH15middle,knownH15order,knownH16leading,knownH16middle,knownH16order,knownH17leading,knownH17middle,knownH17order,knownH18leading,knownH18middle,knownH18order,knownH19leading,knownH19middle,knownH19order,knownH20leading,knownH20middle,knownH20order,knownH21leading,knownH21middle,knownH21order,knownH22leading,knownH22middle,knownH22order,knownH23leading,knownH23middle,knownH23order,knownH24leading,knownH24middle,knownH24order,knownT0leading,knownT0middle,knownT0order,knownT1leading,knownT1middle,knownT1order,knownT2leading,knownT2middle,knownT2order,knownT3leading,knownT3middle,knownT3order,knownT4leading,knownT4middle,knownT4order,knownT5leading,knownT5middle,knownT5order,knownT6leading,knownT6middle,knownT6order,knownT7leading,knownT7middle,knownT7order,knownT8leading,knownT8middle,knownT8order,knownT9leading,knownT9middle,knownT9order,knownT10leading,knownT10middle,knownT10order,knownT11leading,knownT11middle,knownT11order,knownT12leading,knownT12middle,knownT12order,knownT13leading,knownT13middle,knownT13order,knownT14leading,knownT14middle,knownT14order,knownT15leading,knownT15middle,knownT15order,knownT16leading,knownT16middle,knownT16order,knownT17leading,knownT17middle,knownT17order,knownT18leading,knownT18middle,knownT18order,knownT19leading,knownT19middle,knownT19order,knownT20leading,knownT20middle,knownT20order,knownT21leading,knownT21middle,knownT21order,knownT22leading,knownT22middle,knownT22order,knownT23leading,knownT23middle,knownT23order,knownT24leading,knownT24middle,knownT24order,knownT25leading,knownT25middle,knownT25order,knownT26leading,knownT26middle,knownT26order,knownT27leading,knownT27middle,knownT27order,knownT28leading,knownT28middle,knownT28order,knownT29leading,knownT29middle,knownT29order,knownB0leading,knownB0middle,knownB0order,knownB1leading,knownB1middle,knownB1order,knownB2leading,knownB2middle,knownB2order,knownB3leading,knownB3middle,knownB3order,knownB4leading,knownB4middle,knownB4order,knownB5leading,knownB5middle,knownB5order,knownB6leading,knownB6middle,knownB6order,knownB7leading,knownB7middle,knownB7order,knownB8leading,knownB8middle,knownB8order,knownB9leading,knownB9middle,knownB9order,knownB10leading,knownB10middle,knownB10order,knownB11leading,knownB11middle,knownB11order,knownB12leading,knownB12middle,knownB12order,knownB13leading,knownB13middle,knownB13order,knownB14leading,knownB14middle,knownB14order,knownB15leading,knownB15middle,knownB15order,knownB16leading,knownB16middle,knownB16order,knownB17leading,knownB17middle,knownB17order,knownB18leading,knownB18middle,knownB18order,knownB19leading,knownB19middle,knownB19order,knownB20leading,knownB20middle,knownB20order,knownB21leading,knownB21middle,knownB21order,knownB22leading,knownB22middle,knownB22order,knownB23leading,knownB23middle,knownB23order,knownB24leading,knownB24middle,knownB24order,knownB25leading,knownB25middle,knownB25order,knownB26leading,knownB26middle,knownB26order,j0PaletteKind32,j0PaletteKind33,j0PaletteKind34,j0PaletteKind35,j0PaletteKind36,j0PaletteKind37,j0PaletteKind38,j0PaletteKind39,j0PaletteKind40,j0PaletteKind41,j0PaletteKind42,j0PaletteKind43,j0PaletteKind44,j0PaletteKind45,j0PaletteKind46,j0PaletteKind47,j0PaletteKind48,j0PaletteKind49,j0PaletteKind50,j0PaletteKind51,j0PaletteKind52,j0PaletteKind53,j0PaletteKind54,j0PaletteKind55,j0PaletteKind56,j0PaletteKind57,j0PaletteKind58,j0PaletteKind59,j0PaletteKind60,j0PaletteKind61,j0PaletteKind62,j0PaletteKind63,j0PaletteKind64,j0PaletteKind65,j0PaletteKind66,j0PaletteKind67,j0PaletteKind68,j0PaletteKind69,j0PaletteKind70,j0PaletteKind71,j0PaletteKind72,j0PaletteKind73,j0PaletteKind74,j0PaletteKind75,j0PaletteKind76,j0PaletteKind77,j0PaletteKind78,j0PaletteKind79,j0PaletteKind80,j0PaletteKind81,j0PaletteKind82,j0PaletteKind83,j0PaletteKind84,j0PaletteKind85,j0PaletteKind86,j0PaletteKind87,j0PaletteKind88,j0PaletteKind89,j0PaletteKind90,j0PaletteKind91,j0PaletteKind92,j0PaletteKind93,j0PaletteKind94,j0PaletteKind95,j0PaletteKind96,j0PaletteKind97] at budget
  try simp only [ordinalExt,ordinalH,ordinalT,ordinalB] at budget
  norm_num [AggregateWeights.measure,nodeShift,PositiveLedger.evenOrder,positiveRootBucketAt] at budget
  push_cast at budget
  linarith only [budget]
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint1

end Merged_BetaKernelPositiveModel1Wide120

-- merged module BetaKernelPositiveModel1Wide122
section Merged_BetaKernelPositiveModel1Wide122
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint1
open BetaKernelPositiveModel1Rows
open scoped Classical BigOperators
set_option maxHeartbeats 8500000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

private theorem semanticWide122 (x : ℕ→ℚ) (one : x 0=1) (h : (((x 99) + (x 101) + (x 102) + (x 105) + (x 107) + (x 110) + (x 112) + (x 114) + (x 115) + (x 117) + (x 119) + (x 120) + (x 123) + (x 125) + (x 128) + (x 133) + (x 134) + (x 135) + (x 136) + (x 137) + (x 138) + (x 139) + (x 140) + (x 141) + (x 142) + (x 143) + (x 144) + (x 145) + (x 146) + (x 147) + (x 148) + (x 149) + (x 150) + (x 151) + (x 152) + (x 153) + (x 154) + (x 155) + (x 156) + (x 157) + (x 158) + (x 164) + (x 170) + (x 176) + (x 182) + (x 188) + (x 194) + (x 200) + (x 206) + (x 212) + (x 218) + (x 224) + (x 230) + (x 236) + (x 242) + (x 248) + (x 254) + (x 260) + (x 266) + (x 272) + (x 278) + (x 310) + (x 311) + (x 312) + (x 313) + (x 314) + (x 315) + (x 316) + (x 317) + (x 318) + (x 319) + (x 320) + (x 321) + (x 322) + (x 323) + (x 324) + (x 325) + (x 326) + (x 327) + (x 328) + (x 329) + (x 330) + (x 331) + (x 332) + (x 333) + (x 334) + (x 335) + (x 336) + (x 337) + (x 338) + (x 339) + (x 340) + (x 346) + (x 352) + (x 358) + (x 364) + (x 370) + (x 376) + (x 382) + (x 388) + (x 394) + (x 400) + (x 406) + (x 412) + (x 418) + (x 424) + (x 430) + (x 436) + (x 442) + (x 448) + (x 454) + (x 460) + (x 494) + (x 495) + (x 496) + (x 497) + (x 498) + (x 499) + (x 500) + (x 501) + (x 502) + (x 503) + (x 504) + (x 505) + (x 506) + (x 507) + (x 508) + (x 509) + (x 510) + (x 511) + (x 512) + (x 513) + (x 514) + (x 515) + (x 516) + (x 517) + (x 518) + (x 519) + (x 520) + (x 521) + (x 527) + (x 533) + (x 539) + (x 545) + (x 551) + (x 557) + (x 563) + (x 569) + (x 575) + (x 581) + (x 587) + (x 593) + (x 599) + (x 605) + (x 611) + (x 617) + (x 623) + (x 629) + (x 635) + (x 641)) ≤ (((8 : ℚ) * (x 4)) + (x 5)))) :
    positiveBeta1.Holds x 122 := by
  change r122.Holds x
  norm_num [r122,Row.Holds,Form.eval,one]
  linarith only [h]

theorem packedWide122 {v : Fin 4} (P : PackedInput v) (hm : v=1) (table : Fin 49→ℚ)
    (budget : ((∑ i,(exteriorPalette i).sourceOrder*P.extPole i : ℤ):ℚ)+((∑ k,packedOriginalCount P k:ℤ):ℚ)≤8*P.scalar 4+P.scalar 5) : positiveBeta1.Holds (packedPoint P hm table) 122 := by
  subst v
  apply semanticWide122 (packedPoint P rfl table) (Table.overlay_zero Table.positiveBeta1.tableSlot table (packedBase P rfl))
  change (((packedPoint P rfl table 99) + (packedPoint P rfl table 101) + (packedPoint P rfl table 102) + (packedPoint P rfl table 105) + (packedPoint P rfl table 107) + (packedPoint P rfl table 110) + (packedPoint P rfl table 112) + (packedPoint P rfl table 114) + (packedPoint P rfl table 115) + (packedPoint P rfl table 117) + (packedPoint P rfl table 119) + (packedPoint P rfl table 120) + (packedPoint P rfl table 123) + (packedPoint P rfl table 125) + (packedPoint P rfl table 128) + (packedPoint P rfl table 133) + (packedPoint P rfl table 134) + (packedPoint P rfl table 135) + (packedPoint P rfl table 136) + (packedPoint P rfl table 137) + (packedPoint P rfl table 138) + (packedPoint P rfl table 139) + (packedPoint P rfl table 140) + (packedPoint P rfl table 141) + (packedPoint P rfl table 142) + (packedPoint P rfl table 143) + (packedPoint P rfl table 144) + (packedPoint P rfl table 145) + (packedPoint P rfl table 146) + (packedPoint P rfl table 147) + (packedPoint P rfl table 148) + (packedPoint P rfl table 149) + (packedPoint P rfl table 150) + (packedPoint P rfl table 151) + (packedPoint P rfl table 152) + (packedPoint P rfl table 153) + (packedPoint P rfl table 154) + (packedPoint P rfl table 155) + (packedPoint P rfl table 156) + (packedPoint P rfl table 157) + (packedPoint P rfl table 158) + (packedPoint P rfl table 164) + (packedPoint P rfl table 170) + (packedPoint P rfl table 176) + (packedPoint P rfl table 182) + (packedPoint P rfl table 188) + (packedPoint P rfl table 194) + (packedPoint P rfl table 200) + (packedPoint P rfl table 206) + (packedPoint P rfl table 212) + (packedPoint P rfl table 218) + (packedPoint P rfl table 224) + (packedPoint P rfl table 230) + (packedPoint P rfl table 236) + (packedPoint P rfl table 242) + (packedPoint P rfl table 248) + (packedPoint P rfl table 254) + (packedPoint P rfl table 260) + (packedPoint P rfl table 266) + (packedPoint P rfl table 272) + (packedPoint P rfl table 278) + (packedPoint P rfl table 310) + (packedPoint P rfl table 311) + (packedPoint P rfl table 312) + (packedPoint P rfl table 313) + (packedPoint P rfl table 314) + (packedPoint P rfl table 315) + (packedPoint P rfl table 316) + (packedPoint P rfl table 317) + (packedPoint P rfl table 318) + (packedPoint P rfl table 319) + (packedPoint P rfl table 320) + (packedPoint P rfl table 321) + (packedPoint P rfl table 322) + (packedPoint P rfl table 323) + (packedPoint P rfl table 324) + (packedPoint P rfl table 325) + (packedPoint P rfl table 326) + (packedPoint P rfl table 327) + (packedPoint P rfl table 328) + (packedPoint P rfl table 329) + (packedPoint P rfl table 330) + (packedPoint P rfl table 331) + (packedPoint P rfl table 332) + (packedPoint P rfl table 333) + (packedPoint P rfl table 334) + (packedPoint P rfl table 335) + (packedPoint P rfl table 336) + (packedPoint P rfl table 337) + (packedPoint P rfl table 338) + (packedPoint P rfl table 339) + (packedPoint P rfl table 340) + (packedPoint P rfl table 346) + (packedPoint P rfl table 352) + (packedPoint P rfl table 358) + (packedPoint P rfl table 364) + (packedPoint P rfl table 370) + (packedPoint P rfl table 376) + (packedPoint P rfl table 382) + (packedPoint P rfl table 388) + (packedPoint P rfl table 394) + (packedPoint P rfl table 400) + (packedPoint P rfl table 406) + (packedPoint P rfl table 412) + (packedPoint P rfl table 418) + (packedPoint P rfl table 424) + (packedPoint P rfl table 430) + (packedPoint P rfl table 436) + (packedPoint P rfl table 442) + (packedPoint P rfl table 448) + (packedPoint P rfl table 454) + (packedPoint P rfl table 460) + (packedPoint P rfl table 494) + (packedPoint P rfl table 495) + (packedPoint P rfl table 496) + (packedPoint P rfl table 497) + (packedPoint P rfl table 498) + (packedPoint P rfl table 499) + (packedPoint P rfl table 500) + (packedPoint P rfl table 501) + (packedPoint P rfl table 502) + (packedPoint P rfl table 503) + (packedPoint P rfl table 504) + (packedPoint P rfl table 505) + (packedPoint P rfl table 506) + (packedPoint P rfl table 507) + (packedPoint P rfl table 508) + (packedPoint P rfl table 509) + (packedPoint P rfl table 510) + (packedPoint P rfl table 511) + (packedPoint P rfl table 512) + (packedPoint P rfl table 513) + (packedPoint P rfl table 514) + (packedPoint P rfl table 515) + (packedPoint P rfl table 516) + (packedPoint P rfl table 517) + (packedPoint P rfl table 518) + (packedPoint P rfl table 519) + (packedPoint P rfl table 520) + (packedPoint P rfl table 521) + (packedPoint P rfl table 527) + (packedPoint P rfl table 533) + (packedPoint P rfl table 539) + (packedPoint P rfl table 545) + (packedPoint P rfl table 551) + (packedPoint P rfl table 557) + (packedPoint P rfl table 563) + (packedPoint P rfl table 569) + (packedPoint P rfl table 575) + (packedPoint P rfl table 581) + (packedPoint P rfl table 587) + (packedPoint P rfl table 593) + (packedPoint P rfl table 599) + (packedPoint P rfl table 605) + (packedPoint P rfl table 611) + (packedPoint P rfl table 617) + (packedPoint P rfl table 623) + (packedPoint P rfl table 629) + (packedPoint P rfl table 635) + (packedPoint P rfl table 641)) ≤ (((8 : ℚ) * (packedPoint P rfl table 4)) + (packedPoint P rfl table 5)))
  have at494 : packedPoint P rfl table 494=(P.nodeColumn .B ⟨0,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=494 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (494:ℕ)≠0),dite_eq_right none]
    rfl
  have at495 : packedPoint P rfl table 495=(P.nodeColumn .B ⟨1,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=495 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (495:ℕ)≠0),dite_eq_right none]
    rfl
  have at504 : packedPoint P rfl table 504=(P.nodeColumn .B ⟨10,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=504 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (504:ℕ)≠0),dite_eq_right none]
    rfl
  have at505 : packedPoint P rfl table 505=(P.nodeColumn .B ⟨11,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=505 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (505:ℕ)≠0),dite_eq_right none]
    rfl
  have at506 : packedPoint P rfl table 506=(P.nodeColumn .B ⟨12,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=506 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (506:ℕ)≠0),dite_eq_right none]
    rfl
  have at507 : packedPoint P rfl table 507=(P.nodeColumn .B ⟨13,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=507 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (507:ℕ)≠0),dite_eq_right none]
    rfl
  have at508 : packedPoint P rfl table 508=(P.nodeColumn .B ⟨14,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=508 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (508:ℕ)≠0),dite_eq_right none]
    rfl
  have at509 : packedPoint P rfl table 509=(P.nodeColumn .B ⟨15,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=509 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (509:ℕ)≠0),dite_eq_right none]
    rfl
  have at510 : packedPoint P rfl table 510=(P.nodeColumn .B ⟨16,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=510 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (510:ℕ)≠0),dite_eq_right none]
    rfl
  have at511 : packedPoint P rfl table 511=(P.nodeColumn .B ⟨17,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=511 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (511:ℕ)≠0),dite_eq_right none]
    rfl
  have at512 : packedPoint P rfl table 512=(P.nodeColumn .B ⟨18,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=512 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (512:ℕ)≠0),dite_eq_right none]
    rfl
  have at513 : packedPoint P rfl table 513=(P.nodeColumn .B ⟨19,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=513 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (513:ℕ)≠0),dite_eq_right none]
    rfl
  have at496 : packedPoint P rfl table 496=(P.nodeColumn .B ⟨2,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=496 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (496:ℕ)≠0),dite_eq_right none]
    rfl
  have at514 : packedPoint P rfl table 514=(P.nodeColumn .B ⟨20,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=514 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (514:ℕ)≠0),dite_eq_right none]
    rfl
  have at515 : packedPoint P rfl table 515=(P.nodeColumn .B ⟨21,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=515 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (515:ℕ)≠0),dite_eq_right none]
    rfl
  have at516 : packedPoint P rfl table 516=(P.nodeColumn .B ⟨22,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=516 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (516:ℕ)≠0),dite_eq_right none]
    rfl
  have at517 : packedPoint P rfl table 517=(P.nodeColumn .B ⟨23,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=517 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (517:ℕ)≠0),dite_eq_right none]
    rfl
  have at518 : packedPoint P rfl table 518=(P.nodeColumn .B ⟨24,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=518 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (518:ℕ)≠0),dite_eq_right none]
    rfl
  have at519 : packedPoint P rfl table 519=(P.nodeColumn .B ⟨25,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=519 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (519:ℕ)≠0),dite_eq_right none]
    rfl
  have at520 : packedPoint P rfl table 520=(P.nodeColumn .B ⟨26,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=520 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (520:ℕ)≠0),dite_eq_right none]
    rfl
  have at497 : packedPoint P rfl table 497=(P.nodeColumn .B ⟨3,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=497 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (497:ℕ)≠0),dite_eq_right none]
    rfl
  have at498 : packedPoint P rfl table 498=(P.nodeColumn .B ⟨4,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=498 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (498:ℕ)≠0),dite_eq_right none]
    rfl
  have at499 : packedPoint P rfl table 499=(P.nodeColumn .B ⟨5,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=499 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (499:ℕ)≠0),dite_eq_right none]
    rfl
  have at500 : packedPoint P rfl table 500=(P.nodeColumn .B ⟨6,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=500 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (500:ℕ)≠0),dite_eq_right none]
    rfl
  have at501 : packedPoint P rfl table 501=(P.nodeColumn .B ⟨7,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=501 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (501:ℕ)≠0),dite_eq_right none]
    rfl
  have at502 : packedPoint P rfl table 502=(P.nodeColumn .B ⟨8,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=502 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (502:ℕ)≠0),dite_eq_right none]
    rfl
  have at503 : packedPoint P rfl table 503=(P.nodeColumn .B ⟨9,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=503 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (503:ℕ)≠0),dite_eq_right none]
    rfl
  have at133 : packedPoint P rfl table 133=(P.nodeColumn .H ⟨0,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=133 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (133:ℕ)≠0),dite_eq_right none]
    rfl
  have at134 : packedPoint P rfl table 134=(P.nodeColumn .H ⟨1,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=134 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (134:ℕ)≠0),dite_eq_right none]
    rfl
  have at143 : packedPoint P rfl table 143=(P.nodeColumn .H ⟨10,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=143 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (143:ℕ)≠0),dite_eq_right none]
    rfl
  have at144 : packedPoint P rfl table 144=(P.nodeColumn .H ⟨11,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=144 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (144:ℕ)≠0),dite_eq_right none]
    rfl
  have at145 : packedPoint P rfl table 145=(P.nodeColumn .H ⟨12,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=145 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (145:ℕ)≠0),dite_eq_right none]
    rfl
  have at146 : packedPoint P rfl table 146=(P.nodeColumn .H ⟨13,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=146 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (146:ℕ)≠0),dite_eq_right none]
    rfl
  have at147 : packedPoint P rfl table 147=(P.nodeColumn .H ⟨14,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=147 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (147:ℕ)≠0),dite_eq_right none]
    rfl
  have at148 : packedPoint P rfl table 148=(P.nodeColumn .H ⟨15,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=148 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (148:ℕ)≠0),dite_eq_right none]
    rfl
  have at149 : packedPoint P rfl table 149=(P.nodeColumn .H ⟨16,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=149 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (149:ℕ)≠0),dite_eq_right none]
    rfl
  have at150 : packedPoint P rfl table 150=(P.nodeColumn .H ⟨17,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=150 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (150:ℕ)≠0),dite_eq_right none]
    rfl
  have at151 : packedPoint P rfl table 151=(P.nodeColumn .H ⟨18,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=151 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (151:ℕ)≠0),dite_eq_right none]
    rfl
  have at152 : packedPoint P rfl table 152=(P.nodeColumn .H ⟨19,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=152 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (152:ℕ)≠0),dite_eq_right none]
    rfl
  have at135 : packedPoint P rfl table 135=(P.nodeColumn .H ⟨2,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=135 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (135:ℕ)≠0),dite_eq_right none]
    rfl
  have at153 : packedPoint P rfl table 153=(P.nodeColumn .H ⟨20,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=153 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (153:ℕ)≠0),dite_eq_right none]
    rfl
  have at154 : packedPoint P rfl table 154=(P.nodeColumn .H ⟨21,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=154 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (154:ℕ)≠0),dite_eq_right none]
    rfl
  have at155 : packedPoint P rfl table 155=(P.nodeColumn .H ⟨22,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=155 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (155:ℕ)≠0),dite_eq_right none]
    rfl
  have at156 : packedPoint P rfl table 156=(P.nodeColumn .H ⟨23,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=156 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (156:ℕ)≠0),dite_eq_right none]
    rfl
  have at157 : packedPoint P rfl table 157=(P.nodeColumn .H ⟨24,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=157 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (157:ℕ)≠0),dite_eq_right none]
    rfl
  have at136 : packedPoint P rfl table 136=(P.nodeColumn .H ⟨3,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=136 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (136:ℕ)≠0),dite_eq_right none]
    rfl
  have at137 : packedPoint P rfl table 137=(P.nodeColumn .H ⟨4,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=137 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (137:ℕ)≠0),dite_eq_right none]
    rfl
  have at138 : packedPoint P rfl table 138=(P.nodeColumn .H ⟨5,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=138 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (138:ℕ)≠0),dite_eq_right none]
    rfl
  have at139 : packedPoint P rfl table 139=(P.nodeColumn .H ⟨6,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=139 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (139:ℕ)≠0),dite_eq_right none]
    rfl
  have at140 : packedPoint P rfl table 140=(P.nodeColumn .H ⟨7,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=140 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (140:ℕ)≠0),dite_eq_right none]
    rfl
  have at141 : packedPoint P rfl table 141=(P.nodeColumn .H ⟨8,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=141 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (141:ℕ)≠0),dite_eq_right none]
    rfl
  have at142 : packedPoint P rfl table 142=(P.nodeColumn .H ⟨9,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=142 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (142:ℕ)≠0),dite_eq_right none]
    rfl
  have at310 : packedPoint P rfl table 310=(P.nodeColumn .T ⟨0,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=310 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (310:ℕ)≠0),dite_eq_right none]
    rfl
  have at311 : packedPoint P rfl table 311=(P.nodeColumn .T ⟨1,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=311 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (311:ℕ)≠0),dite_eq_right none]
    rfl
  have at320 : packedPoint P rfl table 320=(P.nodeColumn .T ⟨10,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=320 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (320:ℕ)≠0),dite_eq_right none]
    rfl
  have at321 : packedPoint P rfl table 321=(P.nodeColumn .T ⟨11,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=321 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (321:ℕ)≠0),dite_eq_right none]
    rfl
  have at322 : packedPoint P rfl table 322=(P.nodeColumn .T ⟨12,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=322 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (322:ℕ)≠0),dite_eq_right none]
    rfl
  have at323 : packedPoint P rfl table 323=(P.nodeColumn .T ⟨13,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=323 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (323:ℕ)≠0),dite_eq_right none]
    rfl
  have at324 : packedPoint P rfl table 324=(P.nodeColumn .T ⟨14,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=324 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (324:ℕ)≠0),dite_eq_right none]
    rfl
  have at325 : packedPoint P rfl table 325=(P.nodeColumn .T ⟨15,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=325 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (325:ℕ)≠0),dite_eq_right none]
    rfl
  have at326 : packedPoint P rfl table 326=(P.nodeColumn .T ⟨16,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=326 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (326:ℕ)≠0),dite_eq_right none]
    rfl
  have at327 : packedPoint P rfl table 327=(P.nodeColumn .T ⟨17,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=327 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (327:ℕ)≠0),dite_eq_right none]
    rfl
  have at328 : packedPoint P rfl table 328=(P.nodeColumn .T ⟨18,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=328 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (328:ℕ)≠0),dite_eq_right none]
    rfl
  have at329 : packedPoint P rfl table 329=(P.nodeColumn .T ⟨19,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=329 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (329:ℕ)≠0),dite_eq_right none]
    rfl
  have at312 : packedPoint P rfl table 312=(P.nodeColumn .T ⟨2,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=312 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (312:ℕ)≠0),dite_eq_right none]
    rfl
  have at330 : packedPoint P rfl table 330=(P.nodeColumn .T ⟨20,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=330 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (330:ℕ)≠0),dite_eq_right none]
    rfl
  have at331 : packedPoint P rfl table 331=(P.nodeColumn .T ⟨21,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=331 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (331:ℕ)≠0),dite_eq_right none]
    rfl
  have at332 : packedPoint P rfl table 332=(P.nodeColumn .T ⟨22,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=332 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (332:ℕ)≠0),dite_eq_right none]
    rfl
  have at333 : packedPoint P rfl table 333=(P.nodeColumn .T ⟨23,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=333 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (333:ℕ)≠0),dite_eq_right none]
    rfl
  have at334 : packedPoint P rfl table 334=(P.nodeColumn .T ⟨24,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=334 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (334:ℕ)≠0),dite_eq_right none]
    rfl
  have at335 : packedPoint P rfl table 335=(P.nodeColumn .T ⟨25,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=335 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (335:ℕ)≠0),dite_eq_right none]
    rfl
  have at336 : packedPoint P rfl table 336=(P.nodeColumn .T ⟨26,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=336 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (336:ℕ)≠0),dite_eq_right none]
    rfl
  have at337 : packedPoint P rfl table 337=(P.nodeColumn .T ⟨27,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=337 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (337:ℕ)≠0),dite_eq_right none]
    rfl
  have at338 : packedPoint P rfl table 338=(P.nodeColumn .T ⟨28,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=338 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (338:ℕ)≠0),dite_eq_right none]
    rfl
  have at339 : packedPoint P rfl table 339=(P.nodeColumn .T ⟨29,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=339 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (339:ℕ)≠0),dite_eq_right none]
    rfl
  have at313 : packedPoint P rfl table 313=(P.nodeColumn .T ⟨3,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=313 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (313:ℕ)≠0),dite_eq_right none]
    rfl
  have at314 : packedPoint P rfl table 314=(P.nodeColumn .T ⟨4,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=314 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (314:ℕ)≠0),dite_eq_right none]
    rfl
  have at315 : packedPoint P rfl table 315=(P.nodeColumn .T ⟨5,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=315 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (315:ℕ)≠0),dite_eq_right none]
    rfl
  have at316 : packedPoint P rfl table 316=(P.nodeColumn .T ⟨6,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=316 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (316:ℕ)≠0),dite_eq_right none]
    rfl
  have at317 : packedPoint P rfl table 317=(P.nodeColumn .T ⟨7,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=317 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (317:ℕ)≠0),dite_eq_right none]
    rfl
  have at318 : packedPoint P rfl table 318=(P.nodeColumn .T ⟨8,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=318 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (318:ℕ)≠0),dite_eq_right none]
    rfl
  have at319 : packedPoint P rfl table 319=(P.nodeColumn .T ⟨9,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=319 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (319:ℕ)≠0),dite_eq_right none]
    rfl
  have at4 : packedPoint P rfl table 4=P.scalar 4 := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=4 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (4:ℕ)≠0),dite_eq_right none]
    rfl
  have at5 : packedPoint P rfl table 5=P.scalar 5 := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=5 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (5:ℕ)≠0),dite_eq_right none]
    rfl
  have at551 : packedPoint P rfl table 551=((P.originalBucket .largeOrder 2 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=551 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (551:ℕ)≠0),dite_eq_right none]
    rfl
  have at545 : packedPoint P rfl table 545=((P.originalBucket .highPole 2 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=545 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (545:ℕ)≠0),dite_eq_right none]
    rfl
  have at539 : packedPoint P rfl table 539=((P.originalBucket .remainder 2 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=539 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (539:ℕ)≠0),dite_eq_right none]
    rfl
  have at569 : packedPoint P rfl table 569=((P.originalBucket .largeOrder 2 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=569 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (569:ℕ)≠0),dite_eq_right none]
    rfl
  have at563 : packedPoint P rfl table 563=((P.originalBucket .highPole 2 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=563 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (563:ℕ)≠0),dite_eq_right none]
    rfl
  have at557 : packedPoint P rfl table 557=((P.originalBucket .remainder 2 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=557 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (557:ℕ)≠0),dite_eq_right none]
    rfl
  have at587 : packedPoint P rfl table 587=((P.originalBucket .largeOrder 2 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=587 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (587:ℕ)≠0),dite_eq_right none]
    rfl
  have at581 : packedPoint P rfl table 581=((P.originalBucket .highPole 2 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=581 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (581:ℕ)≠0),dite_eq_right none]
    rfl
  have at575 : packedPoint P rfl table 575=((P.originalBucket .remainder 2 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=575 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (575:ℕ)≠0),dite_eq_right none]
    rfl
  have at605 : packedPoint P rfl table 605=((P.originalBucket .largeOrder 2 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=605 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (605:ℕ)≠0),dite_eq_right none]
    rfl
  have at599 : packedPoint P rfl table 599=((P.originalBucket .highPole 2 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=599 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (599:ℕ)≠0),dite_eq_right none]
    rfl
  have at593 : packedPoint P rfl table 593=((P.originalBucket .remainder 2 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=593 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (593:ℕ)≠0),dite_eq_right none]
    rfl
  have at623 : packedPoint P rfl table 623=((P.originalBucket .largeOrder 2 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=623 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (623:ℕ)≠0),dite_eq_right none]
    rfl
  have at617 : packedPoint P rfl table 617=((P.originalBucket .highPole 2 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=617 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (617:ℕ)≠0),dite_eq_right none]
    rfl
  have at611 : packedPoint P rfl table 611=((P.originalBucket .remainder 2 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=611 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (611:ℕ)≠0),dite_eq_right none]
    rfl
  have at641 : packedPoint P rfl table 641=((P.originalBucket .largeOrder 2 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=641 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (641:ℕ)≠0),dite_eq_right none]
    rfl
  have at635 : packedPoint P rfl table 635=((P.originalBucket .highPole 2 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=635 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (635:ℕ)≠0),dite_eq_right none]
    rfl
  have at629 : packedPoint P rfl table 629=((P.originalBucket .remainder 2 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=629 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (629:ℕ)≠0),dite_eq_right none]
    rfl
  have at533 : packedPoint P rfl table 533=((P.originalBucket .largeOrder 2 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=533 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (533:ℕ)≠0),dite_eq_right none]
    rfl
  have at527 : packedPoint P rfl table 527=((P.originalBucket .highPole 2 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=527 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (527:ℕ)≠0),dite_eq_right none]
    rfl
  have at521 : packedPoint P rfl table 521=((P.originalBucket .remainder 2 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=521 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (521:ℕ)≠0),dite_eq_right none]
    rfl
  have at188 : packedPoint P rfl table 188=((P.originalBucket .largeOrder 0 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=188 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (188:ℕ)≠0),dite_eq_right none]
    rfl
  have at182 : packedPoint P rfl table 182=((P.originalBucket .highPole 0 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=182 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (182:ℕ)≠0),dite_eq_right none]
    rfl
  have at176 : packedPoint P rfl table 176=((P.originalBucket .remainder 0 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=176 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (176:ℕ)≠0),dite_eq_right none]
    rfl
  have at206 : packedPoint P rfl table 206=((P.originalBucket .largeOrder 0 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=206 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (206:ℕ)≠0),dite_eq_right none]
    rfl
  have at200 : packedPoint P rfl table 200=((P.originalBucket .highPole 0 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=200 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (200:ℕ)≠0),dite_eq_right none]
    rfl
  have at194 : packedPoint P rfl table 194=((P.originalBucket .remainder 0 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=194 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (194:ℕ)≠0),dite_eq_right none]
    rfl
  have at170 : packedPoint P rfl table 170=((P.originalBucket .largeOrder 0 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=170 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (170:ℕ)≠0),dite_eq_right none]
    rfl
  have at164 : packedPoint P rfl table 164=((P.originalBucket .highPole 0 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=164 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (164:ℕ)≠0),dite_eq_right none]
    rfl
  have at158 : packedPoint P rfl table 158=((P.originalBucket .remainder 0 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=158 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (158:ℕ)≠0),dite_eq_right none]
    rfl
  have at224 : packedPoint P rfl table 224=((P.originalBucket .largeOrder 0 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=224 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (224:ℕ)≠0),dite_eq_right none]
    rfl
  have at218 : packedPoint P rfl table 218=((P.originalBucket .highPole 0 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=218 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (218:ℕ)≠0),dite_eq_right none]
    rfl
  have at212 : packedPoint P rfl table 212=((P.originalBucket .remainder 0 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=212 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (212:ℕ)≠0),dite_eq_right none]
    rfl
  have at242 : packedPoint P rfl table 242=((P.originalBucket .largeOrder 0 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=242 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (242:ℕ)≠0),dite_eq_right none]
    rfl
  have at236 : packedPoint P rfl table 236=((P.originalBucket .highPole 0 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=236 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (236:ℕ)≠0),dite_eq_right none]
    rfl
  have at230 : packedPoint P rfl table 230=((P.originalBucket .remainder 0 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=230 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (230:ℕ)≠0),dite_eq_right none]
    rfl
  have at260 : packedPoint P rfl table 260=((P.originalBucket .largeOrder 0 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=260 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (260:ℕ)≠0),dite_eq_right none]
    rfl
  have at254 : packedPoint P rfl table 254=((P.originalBucket .highPole 0 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=254 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (254:ℕ)≠0),dite_eq_right none]
    rfl
  have at248 : packedPoint P rfl table 248=((P.originalBucket .remainder 0 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=248 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (248:ℕ)≠0),dite_eq_right none]
    rfl
  have at278 : packedPoint P rfl table 278=((P.originalBucket .largeOrder 0 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=278 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (278:ℕ)≠0),dite_eq_right none]
    rfl
  have at272 : packedPoint P rfl table 272=((P.originalBucket .highPole 0 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=272 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (272:ℕ)≠0),dite_eq_right none]
    rfl
  have at266 : packedPoint P rfl table 266=((P.originalBucket .remainder 0 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=266 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (266:ℕ)≠0),dite_eq_right none]
    rfl
  have at370 : packedPoint P rfl table 370=((P.originalBucket .largeOrder 1 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=370 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (370:ℕ)≠0),dite_eq_right none]
    rfl
  have at364 : packedPoint P rfl table 364=((P.originalBucket .highPole 1 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=364 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (364:ℕ)≠0),dite_eq_right none]
    rfl
  have at358 : packedPoint P rfl table 358=((P.originalBucket .remainder 1 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=358 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (358:ℕ)≠0),dite_eq_right none]
    rfl
  have at388 : packedPoint P rfl table 388=((P.originalBucket .largeOrder 1 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=388 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (388:ℕ)≠0),dite_eq_right none]
    rfl
  have at382 : packedPoint P rfl table 382=((P.originalBucket .highPole 1 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=382 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (382:ℕ)≠0),dite_eq_right none]
    rfl
  have at376 : packedPoint P rfl table 376=((P.originalBucket .remainder 1 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=376 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (376:ℕ)≠0),dite_eq_right none]
    rfl
  have at352 : packedPoint P rfl table 352=((P.originalBucket .largeOrder 1 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=352 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (352:ℕ)≠0),dite_eq_right none]
    rfl
  have at346 : packedPoint P rfl table 346=((P.originalBucket .highPole 1 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=346 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (346:ℕ)≠0),dite_eq_right none]
    rfl
  have at340 : packedPoint P rfl table 340=((P.originalBucket .remainder 1 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=340 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (340:ℕ)≠0),dite_eq_right none]
    rfl
  have at406 : packedPoint P rfl table 406=((P.originalBucket .largeOrder 1 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=406 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (406:ℕ)≠0),dite_eq_right none]
    rfl
  have at400 : packedPoint P rfl table 400=((P.originalBucket .highPole 1 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=400 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (400:ℕ)≠0),dite_eq_right none]
    rfl
  have at394 : packedPoint P rfl table 394=((P.originalBucket .remainder 1 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=394 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (394:ℕ)≠0),dite_eq_right none]
    rfl
  have at424 : packedPoint P rfl table 424=((P.originalBucket .largeOrder 1 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=424 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (424:ℕ)≠0),dite_eq_right none]
    rfl
  have at418 : packedPoint P rfl table 418=((P.originalBucket .highPole 1 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=418 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (418:ℕ)≠0),dite_eq_right none]
    rfl
  have at412 : packedPoint P rfl table 412=((P.originalBucket .remainder 1 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=412 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (412:ℕ)≠0),dite_eq_right none]
    rfl
  have at442 : packedPoint P rfl table 442=((P.originalBucket .largeOrder 1 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=442 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (442:ℕ)≠0),dite_eq_right none]
    rfl
  have at436 : packedPoint P rfl table 436=((P.originalBucket .highPole 1 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=436 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (436:ℕ)≠0),dite_eq_right none]
    rfl
  have at430 : packedPoint P rfl table 430=((P.originalBucket .remainder 1 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=430 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (430:ℕ)≠0),dite_eq_right none]
    rfl
  have at460 : packedPoint P rfl table 460=((P.originalBucket .largeOrder 1 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=460 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (460:ℕ)≠0),dite_eq_right none]
    rfl
  have at454 : packedPoint P rfl table 454=((P.originalBucket .highPole 1 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=454 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (454:ℕ)≠0),dite_eq_right none]
    rfl
  have at448 : packedPoint P rfl table 448=((P.originalBucket .remainder 1 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=448 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (448:ℕ)≠0),dite_eq_right none]
    rfl
  have at107 : packedPoint P rfl table 107=(P.extPole 10 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=107 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (107:ℕ)≠0),dite_eq_right none]
    rfl
  have at110 : packedPoint P rfl table 110=(P.extPole 13 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=110 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (110:ℕ)≠0),dite_eq_right none]
    rfl
  have at112 : packedPoint P rfl table 112=(P.extPole 15 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=112 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (112:ℕ)≠0),dite_eq_right none]
    rfl
  have at114 : packedPoint P rfl table 114=(P.extPole 17 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=114 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (114:ℕ)≠0),dite_eq_right none]
    rfl
  have at115 : packedPoint P rfl table 115=(P.extPole 18 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=115 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (115:ℕ)≠0),dite_eq_right none]
    rfl
  have at99 : packedPoint P rfl table 99=(P.extPole 2 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=99 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (99:ℕ)≠0),dite_eq_right none]
    rfl
  have at117 : packedPoint P rfl table 117=(P.extPole 20 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=117 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (117:ℕ)≠0),dite_eq_right none]
    rfl
  have at119 : packedPoint P rfl table 119=(P.extPole 22 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=119 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (119:ℕ)≠0),dite_eq_right none]
    rfl
  have at120 : packedPoint P rfl table 120=(P.extPole 23 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=120 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (120:ℕ)≠0),dite_eq_right none]
    rfl
  have at123 : packedPoint P rfl table 123=(P.extPole 26 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=123 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (123:ℕ)≠0),dite_eq_right none]
    rfl
  have at125 : packedPoint P rfl table 125=(P.extPole 28 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=125 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (125:ℕ)≠0),dite_eq_right none]
    rfl
  have at128 : packedPoint P rfl table 128=(P.extPole 31 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=128 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (128:ℕ)≠0),dite_eq_right none]
    rfl
  have at101 : packedPoint P rfl table 101=(P.extPole 4 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=101 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (101:ℕ)≠0),dite_eq_right none]
    rfl
  have at102 : packedPoint P rfl table 102=(P.extPole 5 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=102 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (102:ℕ)≠0),dite_eq_right none]
    rfl
  have at105 : packedPoint P rfl table 105=(P.extPole 8 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=105 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (105:ℕ)≠0),dite_eq_right none]
    rfl
  simp only [at494,at495,at504,at505,at506,at507,at508,at509,at510,at511,at512,at513,at496,at514,at515,at516,at517,at518,at519,at520,at497,at498,at499,at500,at501,at502,at503,at133,at134,at143,at144,at145,at146,at147,at148,at149,at150,at151,at152,at135,at153,at154,at155,at156,at157,at136,at137,at138,at139,at140,at141,at142,at310,at311,at320,at321,at322,at323,at324,at325,at326,at327,at328,at329,at312,at330,at331,at332,at333,at334,at335,at336,at337,at338,at339,at313,at314,at315,at316,at317,at318,at319,at4,at5,at551,at545,at539,at569,at563,at557,at587,at581,at575,at605,at599,at593,at623,at617,at611,at641,at635,at629,at533,at527,at521,at188,at182,at176,at206,at200,at194,at170,at164,at158,at224,at218,at212,at242,at236,at230,at260,at254,at248,at278,at272,at266,at370,at364,at358,at388,at382,at376,at352,at346,at340,at406,at400,at394,at424,at418,at412,at442,at436,at430,at460,at454,at448,at107,at110,at112,at114,at115,at99,at117,at119,at120,at123,at125,at128,at101,at102,at105]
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
  try simp only [sum_fin3,sum_fin7,sum_fin32,sum_fin66,finiteSum25,finiteSum27,finiteSum29,finiteSum30] at budget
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
  try rw [asNumeral66_40] at budget
  try rw [asNumeral66_39] at budget
  try rw [asNumeral66_38] at budget
  try rw [asNumeral66_37] at budget
  try rw [asNumeral66_36] at budget
  try rw [asNumeral66_35] at budget
  try rw [asNumeral66_34] at budget
  try rw [asNumeral66_33] at budget
  try rw [asNumeral66_32] at budget
  try rw [asNumeral32_31] at budget
  try rw [asNumeral66_31] at budget
  try rw [asNumeral32_30] at budget
  try rw [asNumeral66_30] at budget
  try rw [asNumeral30_29] at budget
  try rw [asNumeral32_29] at budget
  try rw [asNumeral66_29] at budget
  try rw [asNumeral29_28] at budget
  try rw [asNumeral30_28] at budget
  try rw [asNumeral32_28] at budget
  try rw [asNumeral66_28] at budget
  try rw [asNumeral29_27] at budget
  try rw [asNumeral30_27] at budget
  try rw [asNumeral32_27] at budget
  try rw [asNumeral66_27] at budget
  try rw [asNumeral27_26] at budget
  try rw [asNumeral29_26] at budget
  try rw [asNumeral30_26] at budget
  try rw [asNumeral32_26] at budget
  try rw [asNumeral66_26] at budget
  try rw [asNumeral27_25] at budget
  try rw [asNumeral29_25] at budget
  try rw [asNumeral30_25] at budget
  try rw [asNumeral32_25] at budget
  try rw [asNumeral66_25] at budget
  try rw [asNumeral25_24] at budget
  try rw [asNumeral27_24] at budget
  try rw [asNumeral29_24] at budget
  try rw [asNumeral30_24] at budget
  try rw [asNumeral32_24] at budget
  try rw [asNumeral66_24] at budget
  try rw [asNumeral25_23] at budget
  try rw [asNumeral27_23] at budget
  try rw [asNumeral29_23] at budget
  try rw [asNumeral30_23] at budget
  try rw [asNumeral32_23] at budget
  try rw [asNumeral66_23] at budget
  try rw [asNumeral25_22] at budget
  try rw [asNumeral27_22] at budget
  try rw [asNumeral29_22] at budget
  try rw [asNumeral30_22] at budget
  try rw [asNumeral32_22] at budget
  try rw [asNumeral66_22] at budget
  try rw [asNumeral25_21] at budget
  try rw [asNumeral27_21] at budget
  try rw [asNumeral29_21] at budget
  try rw [asNumeral30_21] at budget
  try rw [asNumeral32_21] at budget
  try rw [asNumeral66_21] at budget
  try rw [asNumeral25_20] at budget
  try rw [asNumeral27_20] at budget
  try rw [asNumeral29_20] at budget
  try rw [asNumeral30_20] at budget
  try rw [asNumeral32_20] at budget
  try rw [asNumeral66_20] at budget
  try rw [asNumeral25_19] at budget
  try rw [asNumeral27_19] at budget
  try rw [asNumeral29_19] at budget
  try rw [asNumeral30_19] at budget
  try rw [asNumeral32_19] at budget
  try rw [asNumeral66_19] at budget
  try rw [asNumeral25_18] at budget
  try rw [asNumeral27_18] at budget
  try rw [asNumeral29_18] at budget
  try rw [asNumeral30_18] at budget
  try rw [asNumeral32_18] at budget
  try rw [asNumeral66_18] at budget
  try rw [asNumeral25_17] at budget
  try rw [asNumeral27_17] at budget
  try rw [asNumeral29_17] at budget
  try rw [asNumeral30_17] at budget
  try rw [asNumeral32_17] at budget
  try rw [asNumeral66_17] at budget
  try rw [asNumeral25_16] at budget
  try rw [asNumeral27_16] at budget
  try rw [asNumeral29_16] at budget
  try rw [asNumeral30_16] at budget
  try rw [asNumeral32_16] at budget
  try rw [asNumeral66_16] at budget
  try rw [asNumeral25_15] at budget
  try rw [asNumeral27_15] at budget
  try rw [asNumeral29_15] at budget
  try rw [asNumeral30_15] at budget
  try rw [asNumeral32_15] at budget
  try rw [asNumeral66_15] at budget
  try rw [asNumeral25_14] at budget
  try rw [asNumeral27_14] at budget
  try rw [asNumeral29_14] at budget
  try rw [asNumeral30_14] at budget
  try rw [asNumeral32_14] at budget
  try rw [asNumeral66_14] at budget
  try rw [asNumeral25_13] at budget
  try rw [asNumeral27_13] at budget
  try rw [asNumeral29_13] at budget
  try rw [asNumeral30_13] at budget
  try rw [asNumeral32_13] at budget
  try rw [asNumeral66_13] at budget
  try rw [asNumeral25_12] at budget
  try rw [asNumeral27_12] at budget
  try rw [asNumeral29_12] at budget
  try rw [asNumeral30_12] at budget
  try rw [asNumeral32_12] at budget
  try rw [asNumeral66_12] at budget
  try rw [asNumeral25_11] at budget
  try rw [asNumeral27_11] at budget
  try rw [asNumeral29_11] at budget
  try rw [asNumeral30_11] at budget
  try rw [asNumeral32_11] at budget
  try rw [asNumeral66_11] at budget
  try rw [asNumeral25_10] at budget
  try rw [asNumeral27_10] at budget
  try rw [asNumeral29_10] at budget
  try rw [asNumeral30_10] at budget
  try rw [asNumeral32_10] at budget
  try rw [asNumeral66_10] at budget
  try rw [asNumeral25_9] at budget
  try rw [asNumeral27_9] at budget
  try rw [asNumeral29_9] at budget
  try rw [asNumeral30_9] at budget
  try rw [asNumeral32_9] at budget
  try rw [asNumeral66_9] at budget
  try rw [asNumeral25_8] at budget
  try rw [asNumeral27_8] at budget
  try rw [asNumeral29_8] at budget
  try rw [asNumeral30_8] at budget
  try rw [asNumeral32_8] at budget
  try rw [asNumeral66_8] at budget
  try rw [asNumeral25_7] at budget
  try rw [asNumeral27_7] at budget
  try rw [asNumeral29_7] at budget
  try rw [asNumeral30_7] at budget
  try rw [asNumeral32_7] at budget
  try rw [asNumeral66_7] at budget
  try rw [asNumeral7_6] at budget
  try rw [asNumeral25_6] at budget
  try rw [asNumeral27_6] at budget
  try rw [asNumeral29_6] at budget
  try rw [asNumeral30_6] at budget
  try rw [asNumeral32_6] at budget
  try rw [asNumeral66_6] at budget
  try rw [asNumeral7_5] at budget
  try rw [asNumeral25_5] at budget
  try rw [asNumeral27_5] at budget
  try rw [asNumeral29_5] at budget
  try rw [asNumeral30_5] at budget
  try rw [asNumeral32_5] at budget
  try rw [asNumeral66_5] at budget
  try rw [asNumeral7_4] at budget
  try rw [asNumeral25_4] at budget
  try rw [asNumeral27_4] at budget
  try rw [asNumeral29_4] at budget
  try rw [asNumeral30_4] at budget
  try rw [asNumeral32_4] at budget
  try rw [asNumeral66_4] at budget
  try rw [asNumeral7_3] at budget
  try rw [asNumeral25_3] at budget
  try rw [asNumeral27_3] at budget
  try rw [asNumeral29_3] at budget
  try rw [asNumeral30_3] at budget
  try rw [asNumeral32_3] at budget
  try rw [asNumeral66_3] at budget
  try rw [asNumeral3_2] at budget
  try rw [asNumeral7_2] at budget
  try rw [asNumeral25_2] at budget
  try rw [asNumeral27_2] at budget
  try rw [asNumeral29_2] at budget
  try rw [asNumeral30_2] at budget
  try rw [asNumeral32_2] at budget
  try rw [asNumeral66_2] at budget
  try rw [asNumeral3_1] at budget
  try rw [asNumeral7_1] at budget
  try rw [asNumeral25_1] at budget
  try rw [asNumeral27_1] at budget
  try rw [asNumeral29_1] at budget
  try rw [asNumeral30_1] at budget
  try rw [asNumeral32_1] at budget
  try rw [asNumeral66_1] at budget
  try simp only [knownExt0leading,knownExt0middle,knownExt0order,knownExt1leading,knownExt1middle,knownExt1order,knownExt2leading,knownExt2middle,knownExt2order,knownExt3leading,knownExt3middle,knownExt3order,knownExt4leading,knownExt4middle,knownExt4order,knownExt5leading,knownExt5middle,knownExt5order,knownExt6leading,knownExt6middle,knownExt6order,knownExt7leading,knownExt7middle,knownExt7order,knownExt8leading,knownExt8middle,knownExt8order,knownExt9leading,knownExt9middle,knownExt9order,knownExt10leading,knownExt10middle,knownExt10order,knownExt11leading,knownExt11middle,knownExt11order,knownExt12leading,knownExt12middle,knownExt12order,knownExt13leading,knownExt13middle,knownExt13order,knownExt14leading,knownExt14middle,knownExt14order,knownExt15leading,knownExt15middle,knownExt15order,knownExt16leading,knownExt16middle,knownExt16order,knownExt17leading,knownExt17middle,knownExt17order,knownExt18leading,knownExt18middle,knownExt18order,knownExt19leading,knownExt19middle,knownExt19order,knownExt20leading,knownExt20middle,knownExt20order,knownExt21leading,knownExt21middle,knownExt21order,knownExt22leading,knownExt22middle,knownExt22order,knownExt23leading,knownExt23middle,knownExt23order,knownExt24leading,knownExt24middle,knownExt24order,knownExt25leading,knownExt25middle,knownExt25order,knownExt26leading,knownExt26middle,knownExt26order,knownExt27leading,knownExt27middle,knownExt27order,knownExt28leading,knownExt28middle,knownExt28order,knownH0leading,knownH0middle,knownH0order,knownH1leading,knownH1middle,knownH1order,knownH2leading,knownH2middle,knownH2order,knownH3leading,knownH3middle,knownH3order,knownH4leading,knownH4middle,knownH4order,knownH5leading,knownH5middle,knownH5order,knownH6leading,knownH6middle,knownH6order,knownH7leading,knownH7middle,knownH7order,knownH8leading,knownH8middle,knownH8order,knownH9leading,knownH9middle,knownH9order,knownH10leading,knownH10middle,knownH10order,knownH11leading,knownH11middle,knownH11order,knownH12leading,knownH12middle,knownH12order,knownH13leading,knownH13middle,knownH13order,knownH14leading,knownH14middle,knownH14order,knownH15leading,knownH15middle,knownH15order,knownH16leading,knownH16middle,knownH16order,knownH17leading,knownH17middle,knownH17order,knownH18leading,knownH18middle,knownH18order,knownH19leading,knownH19middle,knownH19order,knownH20leading,knownH20middle,knownH20order,knownH21leading,knownH21middle,knownH21order,knownH22leading,knownH22middle,knownH22order,knownH23leading,knownH23middle,knownH23order,knownH24leading,knownH24middle,knownH24order,knownT0leading,knownT0middle,knownT0order,knownT1leading,knownT1middle,knownT1order,knownT2leading,knownT2middle,knownT2order,knownT3leading,knownT3middle,knownT3order,knownT4leading,knownT4middle,knownT4order,knownT5leading,knownT5middle,knownT5order,knownT6leading,knownT6middle,knownT6order,knownT7leading,knownT7middle,knownT7order,knownT8leading,knownT8middle,knownT8order,knownT9leading,knownT9middle,knownT9order,knownT10leading,knownT10middle,knownT10order,knownT11leading,knownT11middle,knownT11order,knownT12leading,knownT12middle,knownT12order,knownT13leading,knownT13middle,knownT13order,knownT14leading,knownT14middle,knownT14order,knownT15leading,knownT15middle,knownT15order,knownT16leading,knownT16middle,knownT16order,knownT17leading,knownT17middle,knownT17order,knownT18leading,knownT18middle,knownT18order,knownT19leading,knownT19middle,knownT19order,knownT20leading,knownT20middle,knownT20order,knownT21leading,knownT21middle,knownT21order,knownT22leading,knownT22middle,knownT22order,knownT23leading,knownT23middle,knownT23order,knownT24leading,knownT24middle,knownT24order,knownT25leading,knownT25middle,knownT25order,knownT26leading,knownT26middle,knownT26order,knownT27leading,knownT27middle,knownT27order,knownT28leading,knownT28middle,knownT28order,knownT29leading,knownT29middle,knownT29order,knownB0leading,knownB0middle,knownB0order,knownB1leading,knownB1middle,knownB1order,knownB2leading,knownB2middle,knownB2order,knownB3leading,knownB3middle,knownB3order,knownB4leading,knownB4middle,knownB4order,knownB5leading,knownB5middle,knownB5order,knownB6leading,knownB6middle,knownB6order,knownB7leading,knownB7middle,knownB7order,knownB8leading,knownB8middle,knownB8order,knownB9leading,knownB9middle,knownB9order,knownB10leading,knownB10middle,knownB10order,knownB11leading,knownB11middle,knownB11order,knownB12leading,knownB12middle,knownB12order,knownB13leading,knownB13middle,knownB13order,knownB14leading,knownB14middle,knownB14order,knownB15leading,knownB15middle,knownB15order,knownB16leading,knownB16middle,knownB16order,knownB17leading,knownB17middle,knownB17order,knownB18leading,knownB18middle,knownB18order,knownB19leading,knownB19middle,knownB19order,knownB20leading,knownB20middle,knownB20order,knownB21leading,knownB21middle,knownB21order,knownB22leading,knownB22middle,knownB22order,knownB23leading,knownB23middle,knownB23order,knownB24leading,knownB24middle,knownB24order,knownB25leading,knownB25middle,knownB25order,knownB26leading,knownB26middle,knownB26order,j0PaletteSourceorder0,j0PaletteSourceorder1,j0PaletteSourceorder2,j0PaletteSourceorder3,j0PaletteSourceorder4,j0PaletteSourceorder5,j0PaletteSourceorder6,j0PaletteSourceorder7,j0PaletteSourceorder8,j0PaletteSourceorder9,j0PaletteSourceorder10,j0PaletteSourceorder11,j0PaletteSourceorder12,j0PaletteSourceorder13,j0PaletteSourceorder14,j0PaletteSourceorder15,j0PaletteSourceorder16,j0PaletteSourceorder17,j0PaletteSourceorder18,j0PaletteSourceorder19,j0PaletteSourceorder20,j0PaletteSourceorder21,j0PaletteSourceorder22,j0PaletteSourceorder23,j0PaletteSourceorder24,j0PaletteSourceorder25,j0PaletteSourceorder26,j0PaletteSourceorder27,j0PaletteSourceorder28,j0PaletteSourceorder29,j0PaletteSourceorder30,j0PaletteSourceorder31] at budget
  try simp only [ordinalExt,ordinalH,ordinalT,ordinalB] at budget
  norm_num [AggregateWeights.measure,nodeShift,PositiveLedger.evenOrder,positiveRootBucketAt] at budget
  push_cast at budget
  linarith only [budget]
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint1

end Merged_BetaKernelPositiveModel1Wide122

-- merged module BetaKernelPositiveModel1Wide234
section Merged_BetaKernelPositiveModel1Wide234
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint1
open BetaKernelPositiveModel1Rows
open scoped Classical BigOperators
set_option maxHeartbeats 8500000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

private theorem semanticWide234 (x : ℕ→ℚ) (one : x 0=1) (h : ((((4 : ℚ) * (x 14)) + ((4 : ℚ) * (x 15)) + ((4 : ℚ) * (x 16)) + ((4 : ℚ) * (x 17)) + ((4 : ℚ) * (x 18)) + ((4 : ℚ) * (x 19)) + ((4 : ℚ) * (x 20)) + ((4 : ℚ) * (x 21)) + ((4 : ℚ) * (x 22)) + ((4 : ℚ) * (x 23)) + ((4 : ℚ) * (x 24)) + ((4 : ℚ) * (x 25)) + ((4 : ℚ) * (x 26)) + ((4 : ℚ) * (x 27)) + ((4 : ℚ) * (x 28)) + ((4 : ℚ) * (x 29)) + ((4 : ℚ) * (x 30)) + ((4 : ℚ) * (x 31)) + ((4 : ℚ) * (x 32)) + ((4 : ℚ) * (x 33)) + ((4 : ℚ) * (x 34)) + ((4 : ℚ) * (x 35)) + ((4 : ℚ) * (x 36)) + ((4 : ℚ) * (x 37)) + ((4 : ℚ) * (x 38)) + ((4 : ℚ) * (x 39)) + ((4 : ℚ) * (x 40)) + ((4 : ℚ) * (x 41)) + ((4 : ℚ) * (x 42)) + (x 43) + (x 49) + (x 55) + (x 61) + (x 67) + (x 73) + (x 79) + (x 85) + (x 91) + ((4 : ℚ) * (x 133)) + ((4 : ℚ) * (x 134)) + ((4 : ℚ) * (x 135)) + ((4 : ℚ) * (x 136)) + ((4 : ℚ) * (x 137)) + ((4 : ℚ) * (x 138)) + ((4 : ℚ) * (x 139)) + ((4 : ℚ) * (x 140)) + ((4 : ℚ) * (x 141)) + ((4 : ℚ) * (x 142)) + ((4 : ℚ) * (x 143)) + ((4 : ℚ) * (x 144)) + ((4 : ℚ) * (x 145)) + ((4 : ℚ) * (x 146)) + ((4 : ℚ) * (x 147)) + ((4 : ℚ) * (x 148)) + ((4 : ℚ) * (x 149)) + ((4 : ℚ) * (x 150)) + ((4 : ℚ) * (x 151)) + ((4 : ℚ) * (x 152)) + ((4 : ℚ) * (x 153)) + ((4 : ℚ) * (x 154)) + ((4 : ℚ) * (x 155)) + ((4 : ℚ) * (x 156)) + ((4 : ℚ) * (x 157)) + (x 159) + (x 165) + (x 171) + (x 177) + (x 183) + (x 189) + (x 195) + (x 201) + (x 207) + (x 213) + (x 219) + (x 225) + (x 231) + (x 237) + (x 243) + (x 249) + (x 255) + (x 261) + (x 267) + (x 273) + (x 279) + ((4 : ℚ) * (x 310)) + ((4 : ℚ) * (x 311)) + ((4 : ℚ) * (x 312)) + ((4 : ℚ) * (x 313)) + ((4 : ℚ) * (x 314)) + ((4 : ℚ) * (x 315)) + ((4 : ℚ) * (x 316)) + ((4 : ℚ) * (x 317)) + ((4 : ℚ) * (x 318)) + ((4 : ℚ) * (x 319)) + ((4 : ℚ) * (x 320)) + ((4 : ℚ) * (x 321)) + ((4 : ℚ) * (x 322)) + ((4 : ℚ) * (x 323)) + ((4 : ℚ) * (x 324)) + ((4 : ℚ) * (x 325)) + ((4 : ℚ) * (x 326)) + ((4 : ℚ) * (x 327)) + ((4 : ℚ) * (x 328)) + ((4 : ℚ) * (x 329)) + ((4 : ℚ) * (x 330)) + ((4 : ℚ) * (x 331)) + ((4 : ℚ) * (x 332)) + ((4 : ℚ) * (x 333)) + ((4 : ℚ) * (x 334)) + ((4 : ℚ) * (x 335)) + ((4 : ℚ) * (x 336)) + ((4 : ℚ) * (x 337)) + ((4 : ℚ) * (x 338)) + ((4 : ℚ) * (x 339)) + (x 341) + (x 347) + (x 353) + (x 359) + (x 365) + (x 371) + (x 377) + (x 383) + (x 389) + (x 395) + (x 401) + (x 407) + (x 413) + (x 419) + (x 425) + (x 431) + (x 437) + (x 443) + (x 449) + (x 455) + (x 461) + ((4 : ℚ) * (x 494)) + ((4 : ℚ) * (x 495)) + ((4 : ℚ) * (x 496)) + ((4 : ℚ) * (x 497)) + ((4 : ℚ) * (x 498)) + ((4 : ℚ) * (x 499)) + ((4 : ℚ) * (x 500)) + ((4 : ℚ) * (x 501)) + ((4 : ℚ) * (x 502)) + ((4 : ℚ) * (x 503)) + ((4 : ℚ) * (x 504)) + ((4 : ℚ) * (x 505)) + ((4 : ℚ) * (x 506)) + ((4 : ℚ) * (x 507)) + ((4 : ℚ) * (x 508)) + ((4 : ℚ) * (x 509)) + ((4 : ℚ) * (x 510)) + ((4 : ℚ) * (x 511)) + ((4 : ℚ) * (x 512)) + ((4 : ℚ) * (x 513)) + ((4 : ℚ) * (x 514)) + ((4 : ℚ) * (x 515)) + ((4 : ℚ) * (x 516)) + ((4 : ℚ) * (x 517)) + ((4 : ℚ) * (x 518)) + ((4 : ℚ) * (x 519)) + ((4 : ℚ) * (x 520)) + (x 522) + (x 528) + (x 534) + (x 540) + (x 546) + (x 552) + (x 558) + (x 564) + (x 570) + (x 576) + (x 582) + (x 588) + (x 594) + (x 600) + (x 606) + (x 612) + (x 618) + (x 624) + (x 630) + (x 636) + (x 642)) = ((262144 : ℚ) + (x 4)))) :
    positiveBeta1.Holds x 234 := by
  change r234.Holds x
  norm_num [r234,Row.Holds,Form.eval,one]
  linarith only [h]

theorem packedWide234 {v : Fin 4} (P : PackedInput v) (hm : v=1) (table : Fin 49→ℚ)
    (budget : ((packedExteriorFold P (fun _ => 4) ⟨0,1,0,0,0⟩+packedOriginalFold P (fun _ => 4) ⟨0,1,0,0,0⟩ : ℤ):ℚ)=262144+P.scalar 4) : positiveBeta1.Holds (packedPoint P hm table) 234 := by
  subst v
  apply semanticWide234 (packedPoint P rfl table) (Table.overlay_zero Table.positiveBeta1.tableSlot table (packedBase P rfl))
  change ((((4 : ℚ) * (packedPoint P rfl table 14)) + ((4 : ℚ) * (packedPoint P rfl table 15)) + ((4 : ℚ) * (packedPoint P rfl table 16)) + ((4 : ℚ) * (packedPoint P rfl table 17)) + ((4 : ℚ) * (packedPoint P rfl table 18)) + ((4 : ℚ) * (packedPoint P rfl table 19)) + ((4 : ℚ) * (packedPoint P rfl table 20)) + ((4 : ℚ) * (packedPoint P rfl table 21)) + ((4 : ℚ) * (packedPoint P rfl table 22)) + ((4 : ℚ) * (packedPoint P rfl table 23)) + ((4 : ℚ) * (packedPoint P rfl table 24)) + ((4 : ℚ) * (packedPoint P rfl table 25)) + ((4 : ℚ) * (packedPoint P rfl table 26)) + ((4 : ℚ) * (packedPoint P rfl table 27)) + ((4 : ℚ) * (packedPoint P rfl table 28)) + ((4 : ℚ) * (packedPoint P rfl table 29)) + ((4 : ℚ) * (packedPoint P rfl table 30)) + ((4 : ℚ) * (packedPoint P rfl table 31)) + ((4 : ℚ) * (packedPoint P rfl table 32)) + ((4 : ℚ) * (packedPoint P rfl table 33)) + ((4 : ℚ) * (packedPoint P rfl table 34)) + ((4 : ℚ) * (packedPoint P rfl table 35)) + ((4 : ℚ) * (packedPoint P rfl table 36)) + ((4 : ℚ) * (packedPoint P rfl table 37)) + ((4 : ℚ) * (packedPoint P rfl table 38)) + ((4 : ℚ) * (packedPoint P rfl table 39)) + ((4 : ℚ) * (packedPoint P rfl table 40)) + ((4 : ℚ) * (packedPoint P rfl table 41)) + ((4 : ℚ) * (packedPoint P rfl table 42)) + (packedPoint P rfl table 43) + (packedPoint P rfl table 49) + (packedPoint P rfl table 55) + (packedPoint P rfl table 61) + (packedPoint P rfl table 67) + (packedPoint P rfl table 73) + (packedPoint P rfl table 79) + (packedPoint P rfl table 85) + (packedPoint P rfl table 91) + ((4 : ℚ) * (packedPoint P rfl table 133)) + ((4 : ℚ) * (packedPoint P rfl table 134)) + ((4 : ℚ) * (packedPoint P rfl table 135)) + ((4 : ℚ) * (packedPoint P rfl table 136)) + ((4 : ℚ) * (packedPoint P rfl table 137)) + ((4 : ℚ) * (packedPoint P rfl table 138)) + ((4 : ℚ) * (packedPoint P rfl table 139)) + ((4 : ℚ) * (packedPoint P rfl table 140)) + ((4 : ℚ) * (packedPoint P rfl table 141)) + ((4 : ℚ) * (packedPoint P rfl table 142)) + ((4 : ℚ) * (packedPoint P rfl table 143)) + ((4 : ℚ) * (packedPoint P rfl table 144)) + ((4 : ℚ) * (packedPoint P rfl table 145)) + ((4 : ℚ) * (packedPoint P rfl table 146)) + ((4 : ℚ) * (packedPoint P rfl table 147)) + ((4 : ℚ) * (packedPoint P rfl table 148)) + ((4 : ℚ) * (packedPoint P rfl table 149)) + ((4 : ℚ) * (packedPoint P rfl table 150)) + ((4 : ℚ) * (packedPoint P rfl table 151)) + ((4 : ℚ) * (packedPoint P rfl table 152)) + ((4 : ℚ) * (packedPoint P rfl table 153)) + ((4 : ℚ) * (packedPoint P rfl table 154)) + ((4 : ℚ) * (packedPoint P rfl table 155)) + ((4 : ℚ) * (packedPoint P rfl table 156)) + ((4 : ℚ) * (packedPoint P rfl table 157)) + (packedPoint P rfl table 159) + (packedPoint P rfl table 165) + (packedPoint P rfl table 171) + (packedPoint P rfl table 177) + (packedPoint P rfl table 183) + (packedPoint P rfl table 189) + (packedPoint P rfl table 195) + (packedPoint P rfl table 201) + (packedPoint P rfl table 207) + (packedPoint P rfl table 213) + (packedPoint P rfl table 219) + (packedPoint P rfl table 225) + (packedPoint P rfl table 231) + (packedPoint P rfl table 237) + (packedPoint P rfl table 243) + (packedPoint P rfl table 249) + (packedPoint P rfl table 255) + (packedPoint P rfl table 261) + (packedPoint P rfl table 267) + (packedPoint P rfl table 273) + (packedPoint P rfl table 279) + ((4 : ℚ) * (packedPoint P rfl table 310)) + ((4 : ℚ) * (packedPoint P rfl table 311)) + ((4 : ℚ) * (packedPoint P rfl table 312)) + ((4 : ℚ) * (packedPoint P rfl table 313)) + ((4 : ℚ) * (packedPoint P rfl table 314)) + ((4 : ℚ) * (packedPoint P rfl table 315)) + ((4 : ℚ) * (packedPoint P rfl table 316)) + ((4 : ℚ) * (packedPoint P rfl table 317)) + ((4 : ℚ) * (packedPoint P rfl table 318)) + ((4 : ℚ) * (packedPoint P rfl table 319)) + ((4 : ℚ) * (packedPoint P rfl table 320)) + ((4 : ℚ) * (packedPoint P rfl table 321)) + ((4 : ℚ) * (packedPoint P rfl table 322)) + ((4 : ℚ) * (packedPoint P rfl table 323)) + ((4 : ℚ) * (packedPoint P rfl table 324)) + ((4 : ℚ) * (packedPoint P rfl table 325)) + ((4 : ℚ) * (packedPoint P rfl table 326)) + ((4 : ℚ) * (packedPoint P rfl table 327)) + ((4 : ℚ) * (packedPoint P rfl table 328)) + ((4 : ℚ) * (packedPoint P rfl table 329)) + ((4 : ℚ) * (packedPoint P rfl table 330)) + ((4 : ℚ) * (packedPoint P rfl table 331)) + ((4 : ℚ) * (packedPoint P rfl table 332)) + ((4 : ℚ) * (packedPoint P rfl table 333)) + ((4 : ℚ) * (packedPoint P rfl table 334)) + ((4 : ℚ) * (packedPoint P rfl table 335)) + ((4 : ℚ) * (packedPoint P rfl table 336)) + ((4 : ℚ) * (packedPoint P rfl table 337)) + ((4 : ℚ) * (packedPoint P rfl table 338)) + ((4 : ℚ) * (packedPoint P rfl table 339)) + (packedPoint P rfl table 341) + (packedPoint P rfl table 347) + (packedPoint P rfl table 353) + (packedPoint P rfl table 359) + (packedPoint P rfl table 365) + (packedPoint P rfl table 371) + (packedPoint P rfl table 377) + (packedPoint P rfl table 383) + (packedPoint P rfl table 389) + (packedPoint P rfl table 395) + (packedPoint P rfl table 401) + (packedPoint P rfl table 407) + (packedPoint P rfl table 413) + (packedPoint P rfl table 419) + (packedPoint P rfl table 425) + (packedPoint P rfl table 431) + (packedPoint P rfl table 437) + (packedPoint P rfl table 443) + (packedPoint P rfl table 449) + (packedPoint P rfl table 455) + (packedPoint P rfl table 461) + ((4 : ℚ) * (packedPoint P rfl table 494)) + ((4 : ℚ) * (packedPoint P rfl table 495)) + ((4 : ℚ) * (packedPoint P rfl table 496)) + ((4 : ℚ) * (packedPoint P rfl table 497)) + ((4 : ℚ) * (packedPoint P rfl table 498)) + ((4 : ℚ) * (packedPoint P rfl table 499)) + ((4 : ℚ) * (packedPoint P rfl table 500)) + ((4 : ℚ) * (packedPoint P rfl table 501)) + ((4 : ℚ) * (packedPoint P rfl table 502)) + ((4 : ℚ) * (packedPoint P rfl table 503)) + ((4 : ℚ) * (packedPoint P rfl table 504)) + ((4 : ℚ) * (packedPoint P rfl table 505)) + ((4 : ℚ) * (packedPoint P rfl table 506)) + ((4 : ℚ) * (packedPoint P rfl table 507)) + ((4 : ℚ) * (packedPoint P rfl table 508)) + ((4 : ℚ) * (packedPoint P rfl table 509)) + ((4 : ℚ) * (packedPoint P rfl table 510)) + ((4 : ℚ) * (packedPoint P rfl table 511)) + ((4 : ℚ) * (packedPoint P rfl table 512)) + ((4 : ℚ) * (packedPoint P rfl table 513)) + ((4 : ℚ) * (packedPoint P rfl table 514)) + ((4 : ℚ) * (packedPoint P rfl table 515)) + ((4 : ℚ) * (packedPoint P rfl table 516)) + ((4 : ℚ) * (packedPoint P rfl table 517)) + ((4 : ℚ) * (packedPoint P rfl table 518)) + ((4 : ℚ) * (packedPoint P rfl table 519)) + ((4 : ℚ) * (packedPoint P rfl table 520)) + (packedPoint P rfl table 522) + (packedPoint P rfl table 528) + (packedPoint P rfl table 534) + (packedPoint P rfl table 540) + (packedPoint P rfl table 546) + (packedPoint P rfl table 552) + (packedPoint P rfl table 558) + (packedPoint P rfl table 564) + (packedPoint P rfl table 570) + (packedPoint P rfl table 576) + (packedPoint P rfl table 582) + (packedPoint P rfl table 588) + (packedPoint P rfl table 594) + (packedPoint P rfl table 600) + (packedPoint P rfl table 606) + (packedPoint P rfl table 612) + (packedPoint P rfl table 618) + (packedPoint P rfl table 624) + (packedPoint P rfl table 630) + (packedPoint P rfl table 636) + (packedPoint P rfl table 642)) = ((262144 : ℚ) + (packedPoint P rfl table 4)))
  have at494 : packedPoint P rfl table 494=(P.nodeColumn .B ⟨0,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=494 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (494:ℕ)≠0),dite_eq_right none]
    rfl
  have at495 : packedPoint P rfl table 495=(P.nodeColumn .B ⟨1,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=495 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (495:ℕ)≠0),dite_eq_right none]
    rfl
  have at504 : packedPoint P rfl table 504=(P.nodeColumn .B ⟨10,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=504 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (504:ℕ)≠0),dite_eq_right none]
    rfl
  have at505 : packedPoint P rfl table 505=(P.nodeColumn .B ⟨11,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=505 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (505:ℕ)≠0),dite_eq_right none]
    rfl
  have at506 : packedPoint P rfl table 506=(P.nodeColumn .B ⟨12,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=506 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (506:ℕ)≠0),dite_eq_right none]
    rfl
  have at507 : packedPoint P rfl table 507=(P.nodeColumn .B ⟨13,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=507 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (507:ℕ)≠0),dite_eq_right none]
    rfl
  have at508 : packedPoint P rfl table 508=(P.nodeColumn .B ⟨14,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=508 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (508:ℕ)≠0),dite_eq_right none]
    rfl
  have at509 : packedPoint P rfl table 509=(P.nodeColumn .B ⟨15,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=509 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (509:ℕ)≠0),dite_eq_right none]
    rfl
  have at510 : packedPoint P rfl table 510=(P.nodeColumn .B ⟨16,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=510 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (510:ℕ)≠0),dite_eq_right none]
    rfl
  have at511 : packedPoint P rfl table 511=(P.nodeColumn .B ⟨17,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=511 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (511:ℕ)≠0),dite_eq_right none]
    rfl
  have at512 : packedPoint P rfl table 512=(P.nodeColumn .B ⟨18,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=512 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (512:ℕ)≠0),dite_eq_right none]
    rfl
  have at513 : packedPoint P rfl table 513=(P.nodeColumn .B ⟨19,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=513 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (513:ℕ)≠0),dite_eq_right none]
    rfl
  have at496 : packedPoint P rfl table 496=(P.nodeColumn .B ⟨2,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=496 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (496:ℕ)≠0),dite_eq_right none]
    rfl
  have at514 : packedPoint P rfl table 514=(P.nodeColumn .B ⟨20,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=514 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (514:ℕ)≠0),dite_eq_right none]
    rfl
  have at515 : packedPoint P rfl table 515=(P.nodeColumn .B ⟨21,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=515 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (515:ℕ)≠0),dite_eq_right none]
    rfl
  have at516 : packedPoint P rfl table 516=(P.nodeColumn .B ⟨22,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=516 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (516:ℕ)≠0),dite_eq_right none]
    rfl
  have at517 : packedPoint P rfl table 517=(P.nodeColumn .B ⟨23,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=517 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (517:ℕ)≠0),dite_eq_right none]
    rfl
  have at518 : packedPoint P rfl table 518=(P.nodeColumn .B ⟨24,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=518 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (518:ℕ)≠0),dite_eq_right none]
    rfl
  have at519 : packedPoint P rfl table 519=(P.nodeColumn .B ⟨25,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=519 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (519:ℕ)≠0),dite_eq_right none]
    rfl
  have at520 : packedPoint P rfl table 520=(P.nodeColumn .B ⟨26,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=520 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (520:ℕ)≠0),dite_eq_right none]
    rfl
  have at497 : packedPoint P rfl table 497=(P.nodeColumn .B ⟨3,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=497 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (497:ℕ)≠0),dite_eq_right none]
    rfl
  have at498 : packedPoint P rfl table 498=(P.nodeColumn .B ⟨4,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=498 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (498:ℕ)≠0),dite_eq_right none]
    rfl
  have at499 : packedPoint P rfl table 499=(P.nodeColumn .B ⟨5,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=499 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (499:ℕ)≠0),dite_eq_right none]
    rfl
  have at500 : packedPoint P rfl table 500=(P.nodeColumn .B ⟨6,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=500 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (500:ℕ)≠0),dite_eq_right none]
    rfl
  have at501 : packedPoint P rfl table 501=(P.nodeColumn .B ⟨7,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=501 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (501:ℕ)≠0),dite_eq_right none]
    rfl
  have at502 : packedPoint P rfl table 502=(P.nodeColumn .B ⟨8,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=502 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (502:ℕ)≠0),dite_eq_right none]
    rfl
  have at503 : packedPoint P rfl table 503=(P.nodeColumn .B ⟨9,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=503 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (503:ℕ)≠0),dite_eq_right none]
    rfl
  have at133 : packedPoint P rfl table 133=(P.nodeColumn .H ⟨0,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=133 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (133:ℕ)≠0),dite_eq_right none]
    rfl
  have at134 : packedPoint P rfl table 134=(P.nodeColumn .H ⟨1,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=134 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (134:ℕ)≠0),dite_eq_right none]
    rfl
  have at143 : packedPoint P rfl table 143=(P.nodeColumn .H ⟨10,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=143 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (143:ℕ)≠0),dite_eq_right none]
    rfl
  have at144 : packedPoint P rfl table 144=(P.nodeColumn .H ⟨11,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=144 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (144:ℕ)≠0),dite_eq_right none]
    rfl
  have at145 : packedPoint P rfl table 145=(P.nodeColumn .H ⟨12,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=145 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (145:ℕ)≠0),dite_eq_right none]
    rfl
  have at146 : packedPoint P rfl table 146=(P.nodeColumn .H ⟨13,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=146 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (146:ℕ)≠0),dite_eq_right none]
    rfl
  have at147 : packedPoint P rfl table 147=(P.nodeColumn .H ⟨14,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=147 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (147:ℕ)≠0),dite_eq_right none]
    rfl
  have at148 : packedPoint P rfl table 148=(P.nodeColumn .H ⟨15,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=148 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (148:ℕ)≠0),dite_eq_right none]
    rfl
  have at149 : packedPoint P rfl table 149=(P.nodeColumn .H ⟨16,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=149 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (149:ℕ)≠0),dite_eq_right none]
    rfl
  have at150 : packedPoint P rfl table 150=(P.nodeColumn .H ⟨17,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=150 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (150:ℕ)≠0),dite_eq_right none]
    rfl
  have at151 : packedPoint P rfl table 151=(P.nodeColumn .H ⟨18,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=151 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (151:ℕ)≠0),dite_eq_right none]
    rfl
  have at152 : packedPoint P rfl table 152=(P.nodeColumn .H ⟨19,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=152 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (152:ℕ)≠0),dite_eq_right none]
    rfl
  have at135 : packedPoint P rfl table 135=(P.nodeColumn .H ⟨2,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=135 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (135:ℕ)≠0),dite_eq_right none]
    rfl
  have at153 : packedPoint P rfl table 153=(P.nodeColumn .H ⟨20,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=153 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (153:ℕ)≠0),dite_eq_right none]
    rfl
  have at154 : packedPoint P rfl table 154=(P.nodeColumn .H ⟨21,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=154 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (154:ℕ)≠0),dite_eq_right none]
    rfl
  have at155 : packedPoint P rfl table 155=(P.nodeColumn .H ⟨22,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=155 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (155:ℕ)≠0),dite_eq_right none]
    rfl
  have at156 : packedPoint P rfl table 156=(P.nodeColumn .H ⟨23,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=156 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (156:ℕ)≠0),dite_eq_right none]
    rfl
  have at157 : packedPoint P rfl table 157=(P.nodeColumn .H ⟨24,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=157 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (157:ℕ)≠0),dite_eq_right none]
    rfl
  have at136 : packedPoint P rfl table 136=(P.nodeColumn .H ⟨3,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=136 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (136:ℕ)≠0),dite_eq_right none]
    rfl
  have at137 : packedPoint P rfl table 137=(P.nodeColumn .H ⟨4,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=137 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (137:ℕ)≠0),dite_eq_right none]
    rfl
  have at138 : packedPoint P rfl table 138=(P.nodeColumn .H ⟨5,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=138 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (138:ℕ)≠0),dite_eq_right none]
    rfl
  have at139 : packedPoint P rfl table 139=(P.nodeColumn .H ⟨6,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=139 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (139:ℕ)≠0),dite_eq_right none]
    rfl
  have at140 : packedPoint P rfl table 140=(P.nodeColumn .H ⟨7,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=140 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (140:ℕ)≠0),dite_eq_right none]
    rfl
  have at141 : packedPoint P rfl table 141=(P.nodeColumn .H ⟨8,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=141 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (141:ℕ)≠0),dite_eq_right none]
    rfl
  have at142 : packedPoint P rfl table 142=(P.nodeColumn .H ⟨9,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=142 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (142:ℕ)≠0),dite_eq_right none]
    rfl
  have at310 : packedPoint P rfl table 310=(P.nodeColumn .T ⟨0,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=310 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (310:ℕ)≠0),dite_eq_right none]
    rfl
  have at311 : packedPoint P rfl table 311=(P.nodeColumn .T ⟨1,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=311 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (311:ℕ)≠0),dite_eq_right none]
    rfl
  have at320 : packedPoint P rfl table 320=(P.nodeColumn .T ⟨10,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=320 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (320:ℕ)≠0),dite_eq_right none]
    rfl
  have at321 : packedPoint P rfl table 321=(P.nodeColumn .T ⟨11,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=321 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (321:ℕ)≠0),dite_eq_right none]
    rfl
  have at322 : packedPoint P rfl table 322=(P.nodeColumn .T ⟨12,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=322 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (322:ℕ)≠0),dite_eq_right none]
    rfl
  have at323 : packedPoint P rfl table 323=(P.nodeColumn .T ⟨13,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=323 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (323:ℕ)≠0),dite_eq_right none]
    rfl
  have at324 : packedPoint P rfl table 324=(P.nodeColumn .T ⟨14,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=324 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (324:ℕ)≠0),dite_eq_right none]
    rfl
  have at325 : packedPoint P rfl table 325=(P.nodeColumn .T ⟨15,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=325 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (325:ℕ)≠0),dite_eq_right none]
    rfl
  have at326 : packedPoint P rfl table 326=(P.nodeColumn .T ⟨16,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=326 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (326:ℕ)≠0),dite_eq_right none]
    rfl
  have at327 : packedPoint P rfl table 327=(P.nodeColumn .T ⟨17,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=327 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (327:ℕ)≠0),dite_eq_right none]
    rfl
  have at328 : packedPoint P rfl table 328=(P.nodeColumn .T ⟨18,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=328 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (328:ℕ)≠0),dite_eq_right none]
    rfl
  have at329 : packedPoint P rfl table 329=(P.nodeColumn .T ⟨19,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=329 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (329:ℕ)≠0),dite_eq_right none]
    rfl
  have at312 : packedPoint P rfl table 312=(P.nodeColumn .T ⟨2,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=312 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (312:ℕ)≠0),dite_eq_right none]
    rfl
  have at330 : packedPoint P rfl table 330=(P.nodeColumn .T ⟨20,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=330 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (330:ℕ)≠0),dite_eq_right none]
    rfl
  have at331 : packedPoint P rfl table 331=(P.nodeColumn .T ⟨21,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=331 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (331:ℕ)≠0),dite_eq_right none]
    rfl
  have at332 : packedPoint P rfl table 332=(P.nodeColumn .T ⟨22,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=332 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (332:ℕ)≠0),dite_eq_right none]
    rfl
  have at333 : packedPoint P rfl table 333=(P.nodeColumn .T ⟨23,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=333 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (333:ℕ)≠0),dite_eq_right none]
    rfl
  have at334 : packedPoint P rfl table 334=(P.nodeColumn .T ⟨24,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=334 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (334:ℕ)≠0),dite_eq_right none]
    rfl
  have at335 : packedPoint P rfl table 335=(P.nodeColumn .T ⟨25,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=335 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (335:ℕ)≠0),dite_eq_right none]
    rfl
  have at336 : packedPoint P rfl table 336=(P.nodeColumn .T ⟨26,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=336 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (336:ℕ)≠0),dite_eq_right none]
    rfl
  have at337 : packedPoint P rfl table 337=(P.nodeColumn .T ⟨27,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=337 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (337:ℕ)≠0),dite_eq_right none]
    rfl
  have at338 : packedPoint P rfl table 338=(P.nodeColumn .T ⟨28,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=338 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (338:ℕ)≠0),dite_eq_right none]
    rfl
  have at339 : packedPoint P rfl table 339=(P.nodeColumn .T ⟨29,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=339 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (339:ℕ)≠0),dite_eq_right none]
    rfl
  have at313 : packedPoint P rfl table 313=(P.nodeColumn .T ⟨3,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=313 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (313:ℕ)≠0),dite_eq_right none]
    rfl
  have at314 : packedPoint P rfl table 314=(P.nodeColumn .T ⟨4,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=314 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (314:ℕ)≠0),dite_eq_right none]
    rfl
  have at315 : packedPoint P rfl table 315=(P.nodeColumn .T ⟨5,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=315 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (315:ℕ)≠0),dite_eq_right none]
    rfl
  have at316 : packedPoint P rfl table 316=(P.nodeColumn .T ⟨6,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=316 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (316:ℕ)≠0),dite_eq_right none]
    rfl
  have at317 : packedPoint P rfl table 317=(P.nodeColumn .T ⟨7,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=317 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (317:ℕ)≠0),dite_eq_right none]
    rfl
  have at318 : packedPoint P rfl table 318=(P.nodeColumn .T ⟨8,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=318 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (318:ℕ)≠0),dite_eq_right none]
    rfl
  have at319 : packedPoint P rfl table 319=(P.nodeColumn .T ⟨9,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=319 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (319:ℕ)≠0),dite_eq_right none]
    rfl
  have at14 : packedPoint P rfl table 14=(P.extColumn ⟨0,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=14 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (14:ℕ)≠0),dite_eq_right none]
    rfl
  have at15 : packedPoint P rfl table 15=(P.extColumn ⟨1,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=15 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (15:ℕ)≠0),dite_eq_right none]
    rfl
  have at24 : packedPoint P rfl table 24=(P.extColumn ⟨10,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=24 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (24:ℕ)≠0),dite_eq_right none]
    rfl
  have at25 : packedPoint P rfl table 25=(P.extColumn ⟨11,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=25 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (25:ℕ)≠0),dite_eq_right none]
    rfl
  have at26 : packedPoint P rfl table 26=(P.extColumn ⟨12,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=26 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (26:ℕ)≠0),dite_eq_right none]
    rfl
  have at27 : packedPoint P rfl table 27=(P.extColumn ⟨13,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=27 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (27:ℕ)≠0),dite_eq_right none]
    rfl
  have at28 : packedPoint P rfl table 28=(P.extColumn ⟨14,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=28 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (28:ℕ)≠0),dite_eq_right none]
    rfl
  have at29 : packedPoint P rfl table 29=(P.extColumn ⟨15,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=29 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (29:ℕ)≠0),dite_eq_right none]
    rfl
  have at30 : packedPoint P rfl table 30=(P.extColumn ⟨16,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=30 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (30:ℕ)≠0),dite_eq_right none]
    rfl
  have at31 : packedPoint P rfl table 31=(P.extColumn ⟨17,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=31 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (31:ℕ)≠0),dite_eq_right none]
    rfl
  have at32 : packedPoint P rfl table 32=(P.extColumn ⟨18,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=32 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (32:ℕ)≠0),dite_eq_right none]
    rfl
  have at33 : packedPoint P rfl table 33=(P.extColumn ⟨19,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=33 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (33:ℕ)≠0),dite_eq_right none]
    rfl
  have at16 : packedPoint P rfl table 16=(P.extColumn ⟨2,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=16 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (16:ℕ)≠0),dite_eq_right none]
    rfl
  have at34 : packedPoint P rfl table 34=(P.extColumn ⟨20,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=34 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (34:ℕ)≠0),dite_eq_right none]
    rfl
  have at35 : packedPoint P rfl table 35=(P.extColumn ⟨21,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=35 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (35:ℕ)≠0),dite_eq_right none]
    rfl
  have at36 : packedPoint P rfl table 36=(P.extColumn ⟨22,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=36 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (36:ℕ)≠0),dite_eq_right none]
    rfl
  have at37 : packedPoint P rfl table 37=(P.extColumn ⟨23,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=37 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (37:ℕ)≠0),dite_eq_right none]
    rfl
  have at38 : packedPoint P rfl table 38=(P.extColumn ⟨24,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=38 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (38:ℕ)≠0),dite_eq_right none]
    rfl
  have at39 : packedPoint P rfl table 39=(P.extColumn ⟨25,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=39 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (39:ℕ)≠0),dite_eq_right none]
    rfl
  have at40 : packedPoint P rfl table 40=(P.extColumn ⟨26,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=40 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (40:ℕ)≠0),dite_eq_right none]
    rfl
  have at41 : packedPoint P rfl table 41=(P.extColumn ⟨27,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=41 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (41:ℕ)≠0),dite_eq_right none]
    rfl
  have at42 : packedPoint P rfl table 42=(P.extColumn ⟨28,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=42 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (42:ℕ)≠0),dite_eq_right none]
    rfl
  have at17 : packedPoint P rfl table 17=(P.extColumn ⟨3,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=17 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (17:ℕ)≠0),dite_eq_right none]
    rfl
  have at18 : packedPoint P rfl table 18=(P.extColumn ⟨4,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=18 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (18:ℕ)≠0),dite_eq_right none]
    rfl
  have at19 : packedPoint P rfl table 19=(P.extColumn ⟨5,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=19 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (19:ℕ)≠0),dite_eq_right none]
    rfl
  have at20 : packedPoint P rfl table 20=(P.extColumn ⟨6,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=20 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (20:ℕ)≠0),dite_eq_right none]
    rfl
  have at21 : packedPoint P rfl table 21=(P.extColumn ⟨7,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=21 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (21:ℕ)≠0),dite_eq_right none]
    rfl
  have at22 : packedPoint P rfl table 22=(P.extColumn ⟨8,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=22 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (22:ℕ)≠0),dite_eq_right none]
    rfl
  have at23 : packedPoint P rfl table 23=(P.extColumn ⟨9,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=23 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (23:ℕ)≠0),dite_eq_right none]
    rfl
  have at4 : packedPoint P rfl table 4=P.scalar 4 := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=4 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (4:ℕ)≠0),dite_eq_right none]
    rfl
  have at552 : packedPoint P rfl table 552=((P.originalBucket .largeOrder 2 1).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=552 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (552:ℕ)≠0),dite_eq_right none]
    rfl
  have at546 : packedPoint P rfl table 546=((P.originalBucket .highPole 2 1).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=546 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (546:ℕ)≠0),dite_eq_right none]
    rfl
  have at540 : packedPoint P rfl table 540=((P.originalBucket .remainder 2 1).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=540 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (540:ℕ)≠0),dite_eq_right none]
    rfl
  have at570 : packedPoint P rfl table 570=((P.originalBucket .largeOrder 2 2).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=570 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (570:ℕ)≠0),dite_eq_right none]
    rfl
  have at564 : packedPoint P rfl table 564=((P.originalBucket .highPole 2 2).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=564 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (564:ℕ)≠0),dite_eq_right none]
    rfl
  have at558 : packedPoint P rfl table 558=((P.originalBucket .remainder 2 2).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=558 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (558:ℕ)≠0),dite_eq_right none]
    rfl
  have at588 : packedPoint P rfl table 588=((P.originalBucket .largeOrder 2 3).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=588 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (588:ℕ)≠0),dite_eq_right none]
    rfl
  have at582 : packedPoint P rfl table 582=((P.originalBucket .highPole 2 3).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=582 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (582:ℕ)≠0),dite_eq_right none]
    rfl
  have at576 : packedPoint P rfl table 576=((P.originalBucket .remainder 2 3).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=576 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (576:ℕ)≠0),dite_eq_right none]
    rfl
  have at606 : packedPoint P rfl table 606=((P.originalBucket .largeOrder 2 4).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=606 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (606:ℕ)≠0),dite_eq_right none]
    rfl
  have at600 : packedPoint P rfl table 600=((P.originalBucket .highPole 2 4).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=600 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (600:ℕ)≠0),dite_eq_right none]
    rfl
  have at594 : packedPoint P rfl table 594=((P.originalBucket .remainder 2 4).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=594 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (594:ℕ)≠0),dite_eq_right none]
    rfl
  have at624 : packedPoint P rfl table 624=((P.originalBucket .largeOrder 2 5).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=624 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (624:ℕ)≠0),dite_eq_right none]
    rfl
  have at618 : packedPoint P rfl table 618=((P.originalBucket .highPole 2 5).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=618 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (618:ℕ)≠0),dite_eq_right none]
    rfl
  have at612 : packedPoint P rfl table 612=((P.originalBucket .remainder 2 5).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=612 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (612:ℕ)≠0),dite_eq_right none]
    rfl
  have at642 : packedPoint P rfl table 642=((P.originalBucket .largeOrder 2 6).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=642 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (642:ℕ)≠0),dite_eq_right none]
    rfl
  have at636 : packedPoint P rfl table 636=((P.originalBucket .highPole 2 6).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=636 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (636:ℕ)≠0),dite_eq_right none]
    rfl
  have at630 : packedPoint P rfl table 630=((P.originalBucket .remainder 2 6).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=630 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (630:ℕ)≠0),dite_eq_right none]
    rfl
  have at534 : packedPoint P rfl table 534=((P.originalBucket .largeOrder 2 0).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=534 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (534:ℕ)≠0),dite_eq_right none]
    rfl
  have at528 : packedPoint P rfl table 528=((P.originalBucket .highPole 2 0).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=528 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (528:ℕ)≠0),dite_eq_right none]
    rfl
  have at522 : packedPoint P rfl table 522=((P.originalBucket .remainder 2 0).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=522 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (522:ℕ)≠0),dite_eq_right none]
    rfl
  have at189 : packedPoint P rfl table 189=((P.originalBucket .largeOrder 0 1).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=189 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (189:ℕ)≠0),dite_eq_right none]
    rfl
  have at183 : packedPoint P rfl table 183=((P.originalBucket .highPole 0 1).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=183 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (183:ℕ)≠0),dite_eq_right none]
    rfl
  have at177 : packedPoint P rfl table 177=((P.originalBucket .remainder 0 1).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=177 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (177:ℕ)≠0),dite_eq_right none]
    rfl
  have at207 : packedPoint P rfl table 207=((P.originalBucket .largeOrder 0 2).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=207 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (207:ℕ)≠0),dite_eq_right none]
    rfl
  have at201 : packedPoint P rfl table 201=((P.originalBucket .highPole 0 2).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=201 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (201:ℕ)≠0),dite_eq_right none]
    rfl
  have at195 : packedPoint P rfl table 195=((P.originalBucket .remainder 0 2).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=195 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (195:ℕ)≠0),dite_eq_right none]
    rfl
  have at171 : packedPoint P rfl table 171=((P.originalBucket .largeOrder 0 0).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=171 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (171:ℕ)≠0),dite_eq_right none]
    rfl
  have at165 : packedPoint P rfl table 165=((P.originalBucket .highPole 0 0).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=165 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (165:ℕ)≠0),dite_eq_right none]
    rfl
  have at159 : packedPoint P rfl table 159=((P.originalBucket .remainder 0 0).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=159 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (159:ℕ)≠0),dite_eq_right none]
    rfl
  have at225 : packedPoint P rfl table 225=((P.originalBucket .largeOrder 0 3).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=225 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (225:ℕ)≠0),dite_eq_right none]
    rfl
  have at219 : packedPoint P rfl table 219=((P.originalBucket .highPole 0 3).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=219 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (219:ℕ)≠0),dite_eq_right none]
    rfl
  have at213 : packedPoint P rfl table 213=((P.originalBucket .remainder 0 3).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=213 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (213:ℕ)≠0),dite_eq_right none]
    rfl
  have at243 : packedPoint P rfl table 243=((P.originalBucket .largeOrder 0 4).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=243 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (243:ℕ)≠0),dite_eq_right none]
    rfl
  have at237 : packedPoint P rfl table 237=((P.originalBucket .highPole 0 4).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=237 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (237:ℕ)≠0),dite_eq_right none]
    rfl
  have at231 : packedPoint P rfl table 231=((P.originalBucket .remainder 0 4).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=231 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (231:ℕ)≠0),dite_eq_right none]
    rfl
  have at261 : packedPoint P rfl table 261=((P.originalBucket .largeOrder 0 5).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=261 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (261:ℕ)≠0),dite_eq_right none]
    rfl
  have at255 : packedPoint P rfl table 255=((P.originalBucket .highPole 0 5).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=255 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (255:ℕ)≠0),dite_eq_right none]
    rfl
  have at249 : packedPoint P rfl table 249=((P.originalBucket .remainder 0 5).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=249 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (249:ℕ)≠0),dite_eq_right none]
    rfl
  have at279 : packedPoint P rfl table 279=((P.originalBucket .largeOrder 0 6).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=279 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (279:ℕ)≠0),dite_eq_right none]
    rfl
  have at273 : packedPoint P rfl table 273=((P.originalBucket .highPole 0 6).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=273 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (273:ℕ)≠0),dite_eq_right none]
    rfl
  have at267 : packedPoint P rfl table 267=((P.originalBucket .remainder 0 6).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=267 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (267:ℕ)≠0),dite_eq_right none]
    rfl
  have at371 : packedPoint P rfl table 371=((P.originalBucket .largeOrder 1 1).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=371 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (371:ℕ)≠0),dite_eq_right none]
    rfl
  have at365 : packedPoint P rfl table 365=((P.originalBucket .highPole 1 1).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=365 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (365:ℕ)≠0),dite_eq_right none]
    rfl
  have at359 : packedPoint P rfl table 359=((P.originalBucket .remainder 1 1).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=359 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (359:ℕ)≠0),dite_eq_right none]
    rfl
  have at389 : packedPoint P rfl table 389=((P.originalBucket .largeOrder 1 2).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=389 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (389:ℕ)≠0),dite_eq_right none]
    rfl
  have at383 : packedPoint P rfl table 383=((P.originalBucket .highPole 1 2).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=383 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (383:ℕ)≠0),dite_eq_right none]
    rfl
  have at377 : packedPoint P rfl table 377=((P.originalBucket .remainder 1 2).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=377 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (377:ℕ)≠0),dite_eq_right none]
    rfl
  have at353 : packedPoint P rfl table 353=((P.originalBucket .largeOrder 1 0).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=353 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (353:ℕ)≠0),dite_eq_right none]
    rfl
  have at347 : packedPoint P rfl table 347=((P.originalBucket .highPole 1 0).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=347 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (347:ℕ)≠0),dite_eq_right none]
    rfl
  have at341 : packedPoint P rfl table 341=((P.originalBucket .remainder 1 0).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=341 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (341:ℕ)≠0),dite_eq_right none]
    rfl
  have at407 : packedPoint P rfl table 407=((P.originalBucket .largeOrder 1 3).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=407 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (407:ℕ)≠0),dite_eq_right none]
    rfl
  have at401 : packedPoint P rfl table 401=((P.originalBucket .highPole 1 3).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=401 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (401:ℕ)≠0),dite_eq_right none]
    rfl
  have at395 : packedPoint P rfl table 395=((P.originalBucket .remainder 1 3).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=395 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (395:ℕ)≠0),dite_eq_right none]
    rfl
  have at425 : packedPoint P rfl table 425=((P.originalBucket .largeOrder 1 4).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=425 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (425:ℕ)≠0),dite_eq_right none]
    rfl
  have at419 : packedPoint P rfl table 419=((P.originalBucket .highPole 1 4).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=419 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (419:ℕ)≠0),dite_eq_right none]
    rfl
  have at413 : packedPoint P rfl table 413=((P.originalBucket .remainder 1 4).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=413 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (413:ℕ)≠0),dite_eq_right none]
    rfl
  have at443 : packedPoint P rfl table 443=((P.originalBucket .largeOrder 1 5).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=443 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (443:ℕ)≠0),dite_eq_right none]
    rfl
  have at437 : packedPoint P rfl table 437=((P.originalBucket .highPole 1 5).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=437 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (437:ℕ)≠0),dite_eq_right none]
    rfl
  have at431 : packedPoint P rfl table 431=((P.originalBucket .remainder 1 5).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=431 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (431:ℕ)≠0),dite_eq_right none]
    rfl
  have at461 : packedPoint P rfl table 461=((P.originalBucket .largeOrder 1 6).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=461 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (461:ℕ)≠0),dite_eq_right none]
    rfl
  have at455 : packedPoint P rfl table 455=((P.originalBucket .highPole 1 6).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=455 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (455:ℕ)≠0),dite_eq_right none]
    rfl
  have at449 : packedPoint P rfl table 449=((P.originalBucket .remainder 1 6).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=449 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (449:ℕ)≠0),dite_eq_right none]
    rfl
  have at55 : packedPoint P rfl table 55=((P.exteriorBucket .largeOrder 0).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=55 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (55:ℕ)≠0),dite_eq_right none]
    rfl
  have at73 : packedPoint P rfl table 73=((P.exteriorBucket .largeOrder 1).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=73 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (73:ℕ)≠0),dite_eq_right none]
    rfl
  have at91 : packedPoint P rfl table 91=((P.exteriorBucket .largeOrder 2).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=91 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (91:ℕ)≠0),dite_eq_right none]
    rfl
  have at49 : packedPoint P rfl table 49=((P.exteriorBucket .highPole 0).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=49 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (49:ℕ)≠0),dite_eq_right none]
    rfl
  have at67 : packedPoint P rfl table 67=((P.exteriorBucket .highPole 1).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=67 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (67:ℕ)≠0),dite_eq_right none]
    rfl
  have at85 : packedPoint P rfl table 85=((P.exteriorBucket .highPole 2).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=85 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (85:ℕ)≠0),dite_eq_right none]
    rfl
  have at43 : packedPoint P rfl table 43=((P.exteriorBucket .remainder 0).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=43 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (43:ℕ)≠0),dite_eq_right none]
    rfl
  have at61 : packedPoint P rfl table 61=((P.exteriorBucket .remainder 1).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=61 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (61:ℕ)≠0),dite_eq_right none]
    rfl
  have at79 : packedPoint P rfl table 79=((P.exteriorBucket .remainder 2).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=79 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (79:ℕ)≠0),dite_eq_right none]
    rfl
  simp only [at494,at495,at504,at505,at506,at507,at508,at509,at510,at511,at512,at513,at496,at514,at515,at516,at517,at518,at519,at520,at497,at498,at499,at500,at501,at502,at503,at133,at134,at143,at144,at145,at146,at147,at148,at149,at150,at151,at152,at135,at153,at154,at155,at156,at157,at136,at137,at138,at139,at140,at141,at142,at310,at311,at320,at321,at322,at323,at324,at325,at326,at327,at328,at329,at312,at330,at331,at332,at333,at334,at335,at336,at337,at338,at339,at313,at314,at315,at316,at317,at318,at319,at14,at15,at24,at25,at26,at27,at28,at29,at30,at31,at32,at33,at16,at34,at35,at36,at37,at38,at39,at40,at41,at42,at17,at18,at19,at20,at21,at22,at23,at4,at552,at546,at540,at570,at564,at558,at588,at582,at576,at606,at600,at594,at624,at618,at612,at642,at636,at630,at534,at528,at522,at189,at183,at177,at207,at201,at195,at171,at165,at159,at225,at219,at213,at243,at237,at231,at261,at255,at249,at279,at273,at267,at371,at365,at359,at389,at383,at377,at353,at347,at341,at407,at401,at395,at425,at419,at413,at443,at437,at431,at461,at455,at449,at55,at73,at91,at49,at67,at85,at43,at61,at79]
  simp only [packedExcess,packedOriginalCost,packedOriginalCount,packedExteriorFold,packedOriginalFold,
    packedPoleLeading,packedPoleR,packedPoleEven,packedEligibleHigh] at budget
  rw [sumOriginalKinds P (fun _ => 4)] at budget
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
  try simp only [sum_fin3,sum_fin7,sum_fin32,sum_fin66,finiteSum25,finiteSum27,finiteSum29,finiteSum30] at budget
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
  try rw [asNumeral66_40] at budget
  try rw [asNumeral66_39] at budget
  try rw [asNumeral66_38] at budget
  try rw [asNumeral66_37] at budget
  try rw [asNumeral66_36] at budget
  try rw [asNumeral66_35] at budget
  try rw [asNumeral66_34] at budget
  try rw [asNumeral66_33] at budget
  try rw [asNumeral66_32] at budget
  try rw [asNumeral32_31] at budget
  try rw [asNumeral66_31] at budget
  try rw [asNumeral32_30] at budget
  try rw [asNumeral66_30] at budget
  try rw [asNumeral30_29] at budget
  try rw [asNumeral32_29] at budget
  try rw [asNumeral66_29] at budget
  try rw [asNumeral29_28] at budget
  try rw [asNumeral30_28] at budget
  try rw [asNumeral32_28] at budget
  try rw [asNumeral66_28] at budget
  try rw [asNumeral29_27] at budget
  try rw [asNumeral30_27] at budget
  try rw [asNumeral32_27] at budget
  try rw [asNumeral66_27] at budget
  try rw [asNumeral27_26] at budget
  try rw [asNumeral29_26] at budget
  try rw [asNumeral30_26] at budget
  try rw [asNumeral32_26] at budget
  try rw [asNumeral66_26] at budget
  try rw [asNumeral27_25] at budget
  try rw [asNumeral29_25] at budget
  try rw [asNumeral30_25] at budget
  try rw [asNumeral32_25] at budget
  try rw [asNumeral66_25] at budget
  try rw [asNumeral25_24] at budget
  try rw [asNumeral27_24] at budget
  try rw [asNumeral29_24] at budget
  try rw [asNumeral30_24] at budget
  try rw [asNumeral32_24] at budget
  try rw [asNumeral66_24] at budget
  try rw [asNumeral25_23] at budget
  try rw [asNumeral27_23] at budget
  try rw [asNumeral29_23] at budget
  try rw [asNumeral30_23] at budget
  try rw [asNumeral32_23] at budget
  try rw [asNumeral66_23] at budget
  try rw [asNumeral25_22] at budget
  try rw [asNumeral27_22] at budget
  try rw [asNumeral29_22] at budget
  try rw [asNumeral30_22] at budget
  try rw [asNumeral32_22] at budget
  try rw [asNumeral66_22] at budget
  try rw [asNumeral25_21] at budget
  try rw [asNumeral27_21] at budget
  try rw [asNumeral29_21] at budget
  try rw [asNumeral30_21] at budget
  try rw [asNumeral32_21] at budget
  try rw [asNumeral66_21] at budget
  try rw [asNumeral25_20] at budget
  try rw [asNumeral27_20] at budget
  try rw [asNumeral29_20] at budget
  try rw [asNumeral30_20] at budget
  try rw [asNumeral32_20] at budget
  try rw [asNumeral66_20] at budget
  try rw [asNumeral25_19] at budget
  try rw [asNumeral27_19] at budget
  try rw [asNumeral29_19] at budget
  try rw [asNumeral30_19] at budget
  try rw [asNumeral32_19] at budget
  try rw [asNumeral66_19] at budget
  try rw [asNumeral25_18] at budget
  try rw [asNumeral27_18] at budget
  try rw [asNumeral29_18] at budget
  try rw [asNumeral30_18] at budget
  try rw [asNumeral32_18] at budget
  try rw [asNumeral66_18] at budget
  try rw [asNumeral25_17] at budget
  try rw [asNumeral27_17] at budget
  try rw [asNumeral29_17] at budget
  try rw [asNumeral30_17] at budget
  try rw [asNumeral32_17] at budget
  try rw [asNumeral66_17] at budget
  try rw [asNumeral25_16] at budget
  try rw [asNumeral27_16] at budget
  try rw [asNumeral29_16] at budget
  try rw [asNumeral30_16] at budget
  try rw [asNumeral32_16] at budget
  try rw [asNumeral66_16] at budget
  try rw [asNumeral25_15] at budget
  try rw [asNumeral27_15] at budget
  try rw [asNumeral29_15] at budget
  try rw [asNumeral30_15] at budget
  try rw [asNumeral32_15] at budget
  try rw [asNumeral66_15] at budget
  try rw [asNumeral25_14] at budget
  try rw [asNumeral27_14] at budget
  try rw [asNumeral29_14] at budget
  try rw [asNumeral30_14] at budget
  try rw [asNumeral32_14] at budget
  try rw [asNumeral66_14] at budget
  try rw [asNumeral25_13] at budget
  try rw [asNumeral27_13] at budget
  try rw [asNumeral29_13] at budget
  try rw [asNumeral30_13] at budget
  try rw [asNumeral32_13] at budget
  try rw [asNumeral66_13] at budget
  try rw [asNumeral25_12] at budget
  try rw [asNumeral27_12] at budget
  try rw [asNumeral29_12] at budget
  try rw [asNumeral30_12] at budget
  try rw [asNumeral32_12] at budget
  try rw [asNumeral66_12] at budget
  try rw [asNumeral25_11] at budget
  try rw [asNumeral27_11] at budget
  try rw [asNumeral29_11] at budget
  try rw [asNumeral30_11] at budget
  try rw [asNumeral32_11] at budget
  try rw [asNumeral66_11] at budget
  try rw [asNumeral25_10] at budget
  try rw [asNumeral27_10] at budget
  try rw [asNumeral29_10] at budget
  try rw [asNumeral30_10] at budget
  try rw [asNumeral32_10] at budget
  try rw [asNumeral66_10] at budget
  try rw [asNumeral25_9] at budget
  try rw [asNumeral27_9] at budget
  try rw [asNumeral29_9] at budget
  try rw [asNumeral30_9] at budget
  try rw [asNumeral32_9] at budget
  try rw [asNumeral66_9] at budget
  try rw [asNumeral25_8] at budget
  try rw [asNumeral27_8] at budget
  try rw [asNumeral29_8] at budget
  try rw [asNumeral30_8] at budget
  try rw [asNumeral32_8] at budget
  try rw [asNumeral66_8] at budget
  try rw [asNumeral25_7] at budget
  try rw [asNumeral27_7] at budget
  try rw [asNumeral29_7] at budget
  try rw [asNumeral30_7] at budget
  try rw [asNumeral32_7] at budget
  try rw [asNumeral66_7] at budget
  try rw [asNumeral7_6] at budget
  try rw [asNumeral25_6] at budget
  try rw [asNumeral27_6] at budget
  try rw [asNumeral29_6] at budget
  try rw [asNumeral30_6] at budget
  try rw [asNumeral32_6] at budget
  try rw [asNumeral66_6] at budget
  try rw [asNumeral7_5] at budget
  try rw [asNumeral25_5] at budget
  try rw [asNumeral27_5] at budget
  try rw [asNumeral29_5] at budget
  try rw [asNumeral30_5] at budget
  try rw [asNumeral32_5] at budget
  try rw [asNumeral66_5] at budget
  try rw [asNumeral7_4] at budget
  try rw [asNumeral25_4] at budget
  try rw [asNumeral27_4] at budget
  try rw [asNumeral29_4] at budget
  try rw [asNumeral30_4] at budget
  try rw [asNumeral32_4] at budget
  try rw [asNumeral66_4] at budget
  try rw [asNumeral7_3] at budget
  try rw [asNumeral25_3] at budget
  try rw [asNumeral27_3] at budget
  try rw [asNumeral29_3] at budget
  try rw [asNumeral30_3] at budget
  try rw [asNumeral32_3] at budget
  try rw [asNumeral66_3] at budget
  try rw [asNumeral3_2] at budget
  try rw [asNumeral7_2] at budget
  try rw [asNumeral25_2] at budget
  try rw [asNumeral27_2] at budget
  try rw [asNumeral29_2] at budget
  try rw [asNumeral30_2] at budget
  try rw [asNumeral32_2] at budget
  try rw [asNumeral66_2] at budget
  try rw [asNumeral3_1] at budget
  try rw [asNumeral7_1] at budget
  try rw [asNumeral25_1] at budget
  try rw [asNumeral27_1] at budget
  try rw [asNumeral29_1] at budget
  try rw [asNumeral30_1] at budget
  try rw [asNumeral32_1] at budget
  try rw [asNumeral66_1] at budget
  try simp only [knownExt0leading,knownExt0middle,knownExt0order,knownExt1leading,knownExt1middle,knownExt1order,knownExt2leading,knownExt2middle,knownExt2order,knownExt3leading,knownExt3middle,knownExt3order,knownExt4leading,knownExt4middle,knownExt4order,knownExt5leading,knownExt5middle,knownExt5order,knownExt6leading,knownExt6middle,knownExt6order,knownExt7leading,knownExt7middle,knownExt7order,knownExt8leading,knownExt8middle,knownExt8order,knownExt9leading,knownExt9middle,knownExt9order,knownExt10leading,knownExt10middle,knownExt10order,knownExt11leading,knownExt11middle,knownExt11order,knownExt12leading,knownExt12middle,knownExt12order,knownExt13leading,knownExt13middle,knownExt13order,knownExt14leading,knownExt14middle,knownExt14order,knownExt15leading,knownExt15middle,knownExt15order,knownExt16leading,knownExt16middle,knownExt16order,knownExt17leading,knownExt17middle,knownExt17order,knownExt18leading,knownExt18middle,knownExt18order,knownExt19leading,knownExt19middle,knownExt19order,knownExt20leading,knownExt20middle,knownExt20order,knownExt21leading,knownExt21middle,knownExt21order,knownExt22leading,knownExt22middle,knownExt22order,knownExt23leading,knownExt23middle,knownExt23order,knownExt24leading,knownExt24middle,knownExt24order,knownExt25leading,knownExt25middle,knownExt25order,knownExt26leading,knownExt26middle,knownExt26order,knownExt27leading,knownExt27middle,knownExt27order,knownExt28leading,knownExt28middle,knownExt28order,knownH0leading,knownH0middle,knownH0order,knownH1leading,knownH1middle,knownH1order,knownH2leading,knownH2middle,knownH2order,knownH3leading,knownH3middle,knownH3order,knownH4leading,knownH4middle,knownH4order,knownH5leading,knownH5middle,knownH5order,knownH6leading,knownH6middle,knownH6order,knownH7leading,knownH7middle,knownH7order,knownH8leading,knownH8middle,knownH8order,knownH9leading,knownH9middle,knownH9order,knownH10leading,knownH10middle,knownH10order,knownH11leading,knownH11middle,knownH11order,knownH12leading,knownH12middle,knownH12order,knownH13leading,knownH13middle,knownH13order,knownH14leading,knownH14middle,knownH14order,knownH15leading,knownH15middle,knownH15order,knownH16leading,knownH16middle,knownH16order,knownH17leading,knownH17middle,knownH17order,knownH18leading,knownH18middle,knownH18order,knownH19leading,knownH19middle,knownH19order,knownH20leading,knownH20middle,knownH20order,knownH21leading,knownH21middle,knownH21order,knownH22leading,knownH22middle,knownH22order,knownH23leading,knownH23middle,knownH23order,knownH24leading,knownH24middle,knownH24order,knownT0leading,knownT0middle,knownT0order,knownT1leading,knownT1middle,knownT1order,knownT2leading,knownT2middle,knownT2order,knownT3leading,knownT3middle,knownT3order,knownT4leading,knownT4middle,knownT4order,knownT5leading,knownT5middle,knownT5order,knownT6leading,knownT6middle,knownT6order,knownT7leading,knownT7middle,knownT7order,knownT8leading,knownT8middle,knownT8order,knownT9leading,knownT9middle,knownT9order,knownT10leading,knownT10middle,knownT10order,knownT11leading,knownT11middle,knownT11order,knownT12leading,knownT12middle,knownT12order,knownT13leading,knownT13middle,knownT13order,knownT14leading,knownT14middle,knownT14order,knownT15leading,knownT15middle,knownT15order,knownT16leading,knownT16middle,knownT16order,knownT17leading,knownT17middle,knownT17order,knownT18leading,knownT18middle,knownT18order,knownT19leading,knownT19middle,knownT19order,knownT20leading,knownT20middle,knownT20order,knownT21leading,knownT21middle,knownT21order,knownT22leading,knownT22middle,knownT22order,knownT23leading,knownT23middle,knownT23order,knownT24leading,knownT24middle,knownT24order,knownT25leading,knownT25middle,knownT25order,knownT26leading,knownT26middle,knownT26order,knownT27leading,knownT27middle,knownT27order,knownT28leading,knownT28middle,knownT28order,knownT29leading,knownT29middle,knownT29order,knownB0leading,knownB0middle,knownB0order,knownB1leading,knownB1middle,knownB1order,knownB2leading,knownB2middle,knownB2order,knownB3leading,knownB3middle,knownB3order,knownB4leading,knownB4middle,knownB4order,knownB5leading,knownB5middle,knownB5order,knownB6leading,knownB6middle,knownB6order,knownB7leading,knownB7middle,knownB7order,knownB8leading,knownB8middle,knownB8order,knownB9leading,knownB9middle,knownB9order,knownB10leading,knownB10middle,knownB10order,knownB11leading,knownB11middle,knownB11order,knownB12leading,knownB12middle,knownB12order,knownB13leading,knownB13middle,knownB13order,knownB14leading,knownB14middle,knownB14order,knownB15leading,knownB15middle,knownB15order,knownB16leading,knownB16middle,knownB16order,knownB17leading,knownB17middle,knownB17order,knownB18leading,knownB18middle,knownB18order,knownB19leading,knownB19middle,knownB19order,knownB20leading,knownB20middle,knownB20order,knownB21leading,knownB21middle,knownB21order,knownB22leading,knownB22middle,knownB22order,knownB23leading,knownB23middle,knownB23order,knownB24leading,knownB24middle,knownB24order,knownB25leading,knownB25middle,knownB25order,knownB26leading,knownB26middle,knownB26order] at budget
  try simp only [ordinalExt,ordinalH,ordinalT,ordinalB] at budget
  norm_num [AggregateWeights.measure,nodeShift,PositiveLedger.evenOrder,positiveRootBucketAt] at budget
  push_cast at budget
  linarith only [budget]
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint1

end Merged_BetaKernelPositiveModel1Wide234
