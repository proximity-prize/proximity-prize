import ProximityPrize.SubmissionBinaryLower.BetaKernelPositiveModel0WideDefinitions
set_option Elab.async false

-- merged module BetaKernelPositiveModel0Wide108
section Merged_BetaKernelPositiveModel0Wide108
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint0
open BetaKernelPositiveModel0Rows
open scoped Classical BigOperators
set_option maxHeartbeats 8500000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

private theorem semanticWide108 (x : ℕ→ℚ) (one : x 0=1) (h : (((((1 : ℚ) / (2 : ℚ)) * (x 53)) + ((-1 : ℚ) * (x 54)) + (((1 : ℚ) / (2 : ℚ)) * (x 71)) + ((-1 : ℚ) * (x 72)) + (((1 : ℚ) / (2 : ℚ)) * (x 89)) + ((-1 : ℚ) * (x 90)) + (((1 : ℚ) / (2 : ℚ)) * (x 169)) + ((-1 : ℚ) * (x 168)) + (((1 : ℚ) / (2 : ℚ)) * (x 187)) + ((-1 : ℚ) * (x 186)) + (((1 : ℚ) / (2 : ℚ)) * (x 205)) + ((-1 : ℚ) * (x 204)) + (((1 : ℚ) / (2 : ℚ)) * (x 223)) + ((-1 : ℚ) * (x 222)) + (((1 : ℚ) / (2 : ℚ)) * (x 241)) + ((-1 : ℚ) * (x 240)) + (((1 : ℚ) / (2 : ℚ)) * (x 259)) + ((-1 : ℚ) * (x 258)) + (((1 : ℚ) / (2 : ℚ)) * (x 277)) + ((-1 : ℚ) * (x 276)) + (((1 : ℚ) / (2 : ℚ)) * (x 348)) + ((-1 : ℚ) * (x 347)) + (((1 : ℚ) / (2 : ℚ)) * (x 366)) + ((-1 : ℚ) * (x 365)) + (((1 : ℚ) / (2 : ℚ)) * (x 384)) + ((-1 : ℚ) * (x 383)) + (((1 : ℚ) / (2 : ℚ)) * (x 402)) + ((-1 : ℚ) * (x 401)) + (((1 : ℚ) / (2 : ℚ)) * (x 420)) + ((-1 : ℚ) * (x 419)) + (((1 : ℚ) / (2 : ℚ)) * (x 438)) + ((-1 : ℚ) * (x 437)) + (((1 : ℚ) / (2 : ℚ)) * (x 456)) + ((-1 : ℚ) * (x 455)) + (((1 : ℚ) / (2 : ℚ)) * (x 526)) + ((-1 : ℚ) * (x 525)) + (((1 : ℚ) / (2 : ℚ)) * (x 544)) + ((-1 : ℚ) * (x 543)) + (((1 : ℚ) / (2 : ℚ)) * (x 562)) + ((-1 : ℚ) * (x 561)) + (((1 : ℚ) / (2 : ℚ)) * (x 580)) + ((-1 : ℚ) * (x 579)) + (((1 : ℚ) / (2 : ℚ)) * (x 598)) + ((-1 : ℚ) * (x 597)) + (((1 : ℚ) / (2 : ℚ)) * (x 616)) + ((-1 : ℚ) * (x 615)) + (((1 : ℚ) / (2 : ℚ)) * (x 634)) + ((-1 : ℚ) * (x 633))) ≤ (x 13))) :
    positiveBeta0.Holds x 108 := by
  change r108.Holds x
  norm_num [r108,Row.Holds,Form.eval,one]
  linarith only [h]

theorem packedWide108 {v : Fin 4} (P : PackedInput v) (hm : v=0) (table : Fin 49→ℚ)
    (budget : (packedExcess P 2:ℚ)/2≤P.scalar 13) : positiveBeta0.Holds (packedPoint P hm table) 108 := by
  subst v
  apply semanticWide108 (packedPoint P rfl table) (Table.overlay_zero Table.positiveBeta0.tableSlot table (packedBase P rfl))
  change (((((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 53)) + ((-1 : ℚ) * (packedPoint P rfl table 54)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 71)) + ((-1 : ℚ) * (packedPoint P rfl table 72)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 89)) + ((-1 : ℚ) * (packedPoint P rfl table 90)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 169)) + ((-1 : ℚ) * (packedPoint P rfl table 168)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 187)) + ((-1 : ℚ) * (packedPoint P rfl table 186)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 205)) + ((-1 : ℚ) * (packedPoint P rfl table 204)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 223)) + ((-1 : ℚ) * (packedPoint P rfl table 222)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 241)) + ((-1 : ℚ) * (packedPoint P rfl table 240)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 259)) + ((-1 : ℚ) * (packedPoint P rfl table 258)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 277)) + ((-1 : ℚ) * (packedPoint P rfl table 276)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 348)) + ((-1 : ℚ) * (packedPoint P rfl table 347)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 366)) + ((-1 : ℚ) * (packedPoint P rfl table 365)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 384)) + ((-1 : ℚ) * (packedPoint P rfl table 383)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 402)) + ((-1 : ℚ) * (packedPoint P rfl table 401)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 420)) + ((-1 : ℚ) * (packedPoint P rfl table 419)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 438)) + ((-1 : ℚ) * (packedPoint P rfl table 437)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 456)) + ((-1 : ℚ) * (packedPoint P rfl table 455)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 526)) + ((-1 : ℚ) * (packedPoint P rfl table 525)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 544)) + ((-1 : ℚ) * (packedPoint P rfl table 543)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 562)) + ((-1 : ℚ) * (packedPoint P rfl table 561)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 580)) + ((-1 : ℚ) * (packedPoint P rfl table 579)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 598)) + ((-1 : ℚ) * (packedPoint P rfl table 597)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 616)) + ((-1 : ℚ) * (packedPoint P rfl table 615)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 634)) + ((-1 : ℚ) * (packedPoint P rfl table 633))) ≤ (packedPoint P rfl table 13))
  have at543 : packedPoint P rfl table 543=((P.originalBucket .largeOrder 2 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=543 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (543:ℕ)≠0),dite_eq_right none]
    rfl
  have at561 : packedPoint P rfl table 561=((P.originalBucket .largeOrder 2 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=561 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (561:ℕ)≠0),dite_eq_right none]
    rfl
  have at579 : packedPoint P rfl table 579=((P.originalBucket .largeOrder 2 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=579 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (579:ℕ)≠0),dite_eq_right none]
    rfl
  have at597 : packedPoint P rfl table 597=((P.originalBucket .largeOrder 2 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=597 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (597:ℕ)≠0),dite_eq_right none]
    rfl
  have at615 : packedPoint P rfl table 615=((P.originalBucket .largeOrder 2 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=615 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (615:ℕ)≠0),dite_eq_right none]
    rfl
  have at633 : packedPoint P rfl table 633=((P.originalBucket .largeOrder 2 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=633 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (633:ℕ)≠0),dite_eq_right none]
    rfl
  have at525 : packedPoint P rfl table 525=((P.originalBucket .largeOrder 2 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=525 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (525:ℕ)≠0),dite_eq_right none]
    rfl
  have at186 : packedPoint P rfl table 186=((P.originalBucket .largeOrder 0 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=186 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (186:ℕ)≠0),dite_eq_right none]
    rfl
  have at204 : packedPoint P rfl table 204=((P.originalBucket .largeOrder 0 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=204 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (204:ℕ)≠0),dite_eq_right none]
    rfl
  have at168 : packedPoint P rfl table 168=((P.originalBucket .largeOrder 0 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=168 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (168:ℕ)≠0),dite_eq_right none]
    rfl
  have at222 : packedPoint P rfl table 222=((P.originalBucket .largeOrder 0 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=222 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (222:ℕ)≠0),dite_eq_right none]
    rfl
  have at240 : packedPoint P rfl table 240=((P.originalBucket .largeOrder 0 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=240 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (240:ℕ)≠0),dite_eq_right none]
    rfl
  have at258 : packedPoint P rfl table 258=((P.originalBucket .largeOrder 0 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=258 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (258:ℕ)≠0),dite_eq_right none]
    rfl
  have at276 : packedPoint P rfl table 276=((P.originalBucket .largeOrder 0 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=276 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (276:ℕ)≠0),dite_eq_right none]
    rfl
  have at365 : packedPoint P rfl table 365=((P.originalBucket .largeOrder 1 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=365 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (365:ℕ)≠0),dite_eq_right none]
    rfl
  have at383 : packedPoint P rfl table 383=((P.originalBucket .largeOrder 1 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=383 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (383:ℕ)≠0),dite_eq_right none]
    rfl
  have at347 : packedPoint P rfl table 347=((P.originalBucket .largeOrder 1 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=347 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (347:ℕ)≠0),dite_eq_right none]
    rfl
  have at401 : packedPoint P rfl table 401=((P.originalBucket .largeOrder 1 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=401 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (401:ℕ)≠0),dite_eq_right none]
    rfl
  have at419 : packedPoint P rfl table 419=((P.originalBucket .largeOrder 1 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=419 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (419:ℕ)≠0),dite_eq_right none]
    rfl
  have at437 : packedPoint P rfl table 437=((P.originalBucket .largeOrder 1 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=437 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (437:ℕ)≠0),dite_eq_right none]
    rfl
  have at455 : packedPoint P rfl table 455=((P.originalBucket .largeOrder 1 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=455 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (455:ℕ)≠0),dite_eq_right none]
    rfl
  have at54 : packedPoint P rfl table 54=((P.exteriorBucket .largeOrder 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=54 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (54:ℕ)≠0),dite_eq_right none]
    rfl
  have at72 : packedPoint P rfl table 72=((P.exteriorBucket .largeOrder 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=72 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (72:ℕ)≠0),dite_eq_right none]
    rfl
  have at90 : packedPoint P rfl table 90=((P.exteriorBucket .largeOrder 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=90 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (90:ℕ)≠0),dite_eq_right none]
    rfl
  have at544 : packedPoint P rfl table 544=((P.originalBucket .largeOrder 2 1).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=544 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (544:ℕ)≠0),dite_eq_right none]
    rfl
  have at562 : packedPoint P rfl table 562=((P.originalBucket .largeOrder 2 2).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=562 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (562:ℕ)≠0),dite_eq_right none]
    rfl
  have at580 : packedPoint P rfl table 580=((P.originalBucket .largeOrder 2 3).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=580 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (580:ℕ)≠0),dite_eq_right none]
    rfl
  have at598 : packedPoint P rfl table 598=((P.originalBucket .largeOrder 2 4).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=598 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (598:ℕ)≠0),dite_eq_right none]
    rfl
  have at616 : packedPoint P rfl table 616=((P.originalBucket .largeOrder 2 5).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=616 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (616:ℕ)≠0),dite_eq_right none]
    rfl
  have at634 : packedPoint P rfl table 634=((P.originalBucket .largeOrder 2 6).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=634 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (634:ℕ)≠0),dite_eq_right none]
    rfl
  have at526 : packedPoint P rfl table 526=((P.originalBucket .largeOrder 2 0).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=526 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (526:ℕ)≠0),dite_eq_right none]
    rfl
  have at187 : packedPoint P rfl table 187=((P.originalBucket .largeOrder 0 1).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=187 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (187:ℕ)≠0),dite_eq_right none]
    rfl
  have at205 : packedPoint P rfl table 205=((P.originalBucket .largeOrder 0 2).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=205 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (205:ℕ)≠0),dite_eq_right none]
    rfl
  have at169 : packedPoint P rfl table 169=((P.originalBucket .largeOrder 0 0).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=169 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (169:ℕ)≠0),dite_eq_right none]
    rfl
  have at223 : packedPoint P rfl table 223=((P.originalBucket .largeOrder 0 3).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=223 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (223:ℕ)≠0),dite_eq_right none]
    rfl
  have at241 : packedPoint P rfl table 241=((P.originalBucket .largeOrder 0 4).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=241 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (241:ℕ)≠0),dite_eq_right none]
    rfl
  have at259 : packedPoint P rfl table 259=((P.originalBucket .largeOrder 0 5).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=259 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (259:ℕ)≠0),dite_eq_right none]
    rfl
  have at277 : packedPoint P rfl table 277=((P.originalBucket .largeOrder 0 6).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=277 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (277:ℕ)≠0),dite_eq_right none]
    rfl
  have at366 : packedPoint P rfl table 366=((P.originalBucket .largeOrder 1 1).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=366 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (366:ℕ)≠0),dite_eq_right none]
    rfl
  have at384 : packedPoint P rfl table 384=((P.originalBucket .largeOrder 1 2).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=384 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (384:ℕ)≠0),dite_eq_right none]
    rfl
  have at348 : packedPoint P rfl table 348=((P.originalBucket .largeOrder 1 0).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=348 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (348:ℕ)≠0),dite_eq_right none]
    rfl
  have at402 : packedPoint P rfl table 402=((P.originalBucket .largeOrder 1 3).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=402 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (402:ℕ)≠0),dite_eq_right none]
    rfl
  have at420 : packedPoint P rfl table 420=((P.originalBucket .largeOrder 1 4).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=420 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (420:ℕ)≠0),dite_eq_right none]
    rfl
  have at438 : packedPoint P rfl table 438=((P.originalBucket .largeOrder 1 5).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=438 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (438:ℕ)≠0),dite_eq_right none]
    rfl
  have at456 : packedPoint P rfl table 456=((P.originalBucket .largeOrder 1 6).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=456 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (456:ℕ)≠0),dite_eq_right none]
    rfl
  have at53 : packedPoint P rfl table 53=((P.exteriorBucket .largeOrder 0).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=53 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (53:ℕ)≠0),dite_eq_right none]
    rfl
  have at71 : packedPoint P rfl table 71=((P.exteriorBucket .largeOrder 1).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=71 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (71:ℕ)≠0),dite_eq_right none]
    rfl
  have at89 : packedPoint P rfl table 89=((P.exteriorBucket .largeOrder 2).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=89 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (89:ℕ)≠0),dite_eq_right none]
    rfl
  have at13 : packedPoint P rfl table 13=P.scalar 13 := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=13 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (13:ℕ)≠0),dite_eq_right none]
    rfl
  simp only [at543,at561,at579,at597,at615,at633,at525,at186,at204,at168,at222,at240,at258,at276,at365,at383,at347,at401,at419,at437,at455,at54,at72,at90,at544,at562,at580,at598,at616,at634,at526,at187,at205,at169,at223,at241,at259,at277,at366,at384,at348,at402,at420,at438,at456,at53,at71,at89,at13]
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
  try simp only [sum_fin3,sum_fin7,sum_fin32,sum_fin66,finiteSum24,finiteSum25,finiteSum27] at budget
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
  try rw [asNumeral32_29] at budget
  try rw [asNumeral66_29] at budget
  try rw [asNumeral32_28] at budget
  try rw [asNumeral66_28] at budget
  try rw [asNumeral32_27] at budget
  try rw [asNumeral66_27] at budget
  try rw [asNumeral27_26] at budget
  try rw [asNumeral32_26] at budget
  try rw [asNumeral66_26] at budget
  try rw [asNumeral27_25] at budget
  try rw [asNumeral32_25] at budget
  try rw [asNumeral66_25] at budget
  try rw [asNumeral25_24] at budget
  try rw [asNumeral27_24] at budget
  try rw [asNumeral32_24] at budget
  try rw [asNumeral66_24] at budget
  try rw [asNumeral24_23] at budget
  try rw [asNumeral25_23] at budget
  try rw [asNumeral27_23] at budget
  try rw [asNumeral32_23] at budget
  try rw [asNumeral66_23] at budget
  try rw [asNumeral24_22] at budget
  try rw [asNumeral25_22] at budget
  try rw [asNumeral27_22] at budget
  try rw [asNumeral32_22] at budget
  try rw [asNumeral66_22] at budget
  try rw [asNumeral24_21] at budget
  try rw [asNumeral25_21] at budget
  try rw [asNumeral27_21] at budget
  try rw [asNumeral32_21] at budget
  try rw [asNumeral66_21] at budget
  try rw [asNumeral24_20] at budget
  try rw [asNumeral25_20] at budget
  try rw [asNumeral27_20] at budget
  try rw [asNumeral32_20] at budget
  try rw [asNumeral66_20] at budget
  try rw [asNumeral24_19] at budget
  try rw [asNumeral25_19] at budget
  try rw [asNumeral27_19] at budget
  try rw [asNumeral32_19] at budget
  try rw [asNumeral66_19] at budget
  try rw [asNumeral24_18] at budget
  try rw [asNumeral25_18] at budget
  try rw [asNumeral27_18] at budget
  try rw [asNumeral32_18] at budget
  try rw [asNumeral66_18] at budget
  try rw [asNumeral24_17] at budget
  try rw [asNumeral25_17] at budget
  try rw [asNumeral27_17] at budget
  try rw [asNumeral32_17] at budget
  try rw [asNumeral66_17] at budget
  try rw [asNumeral24_16] at budget
  try rw [asNumeral25_16] at budget
  try rw [asNumeral27_16] at budget
  try rw [asNumeral32_16] at budget
  try rw [asNumeral66_16] at budget
  try rw [asNumeral24_15] at budget
  try rw [asNumeral25_15] at budget
  try rw [asNumeral27_15] at budget
  try rw [asNumeral32_15] at budget
  try rw [asNumeral66_15] at budget
  try rw [asNumeral24_14] at budget
  try rw [asNumeral25_14] at budget
  try rw [asNumeral27_14] at budget
  try rw [asNumeral32_14] at budget
  try rw [asNumeral66_14] at budget
  try rw [asNumeral24_13] at budget
  try rw [asNumeral25_13] at budget
  try rw [asNumeral27_13] at budget
  try rw [asNumeral32_13] at budget
  try rw [asNumeral66_13] at budget
  try rw [asNumeral24_12] at budget
  try rw [asNumeral25_12] at budget
  try rw [asNumeral27_12] at budget
  try rw [asNumeral32_12] at budget
  try rw [asNumeral66_12] at budget
  try rw [asNumeral24_11] at budget
  try rw [asNumeral25_11] at budget
  try rw [asNumeral27_11] at budget
  try rw [asNumeral32_11] at budget
  try rw [asNumeral66_11] at budget
  try rw [asNumeral24_10] at budget
  try rw [asNumeral25_10] at budget
  try rw [asNumeral27_10] at budget
  try rw [asNumeral32_10] at budget
  try rw [asNumeral66_10] at budget
  try rw [asNumeral24_9] at budget
  try rw [asNumeral25_9] at budget
  try rw [asNumeral27_9] at budget
  try rw [asNumeral32_9] at budget
  try rw [asNumeral66_9] at budget
  try rw [asNumeral24_8] at budget
  try rw [asNumeral25_8] at budget
  try rw [asNumeral27_8] at budget
  try rw [asNumeral32_8] at budget
  try rw [asNumeral66_8] at budget
  try rw [asNumeral24_7] at budget
  try rw [asNumeral25_7] at budget
  try rw [asNumeral27_7] at budget
  try rw [asNumeral32_7] at budget
  try rw [asNumeral66_7] at budget
  try rw [asNumeral7_6] at budget
  try rw [asNumeral24_6] at budget
  try rw [asNumeral25_6] at budget
  try rw [asNumeral27_6] at budget
  try rw [asNumeral32_6] at budget
  try rw [asNumeral66_6] at budget
  try rw [asNumeral7_5] at budget
  try rw [asNumeral24_5] at budget
  try rw [asNumeral25_5] at budget
  try rw [asNumeral27_5] at budget
  try rw [asNumeral32_5] at budget
  try rw [asNumeral66_5] at budget
  try rw [asNumeral7_4] at budget
  try rw [asNumeral24_4] at budget
  try rw [asNumeral25_4] at budget
  try rw [asNumeral27_4] at budget
  try rw [asNumeral32_4] at budget
  try rw [asNumeral66_4] at budget
  try rw [asNumeral7_3] at budget
  try rw [asNumeral24_3] at budget
  try rw [asNumeral25_3] at budget
  try rw [asNumeral27_3] at budget
  try rw [asNumeral32_3] at budget
  try rw [asNumeral66_3] at budget
  try rw [asNumeral3_2] at budget
  try rw [asNumeral7_2] at budget
  try rw [asNumeral24_2] at budget
  try rw [asNumeral25_2] at budget
  try rw [asNumeral27_2] at budget
  try rw [asNumeral32_2] at budget
  try rw [asNumeral66_2] at budget
  try rw [asNumeral3_1] at budget
  try rw [asNumeral7_1] at budget
  try rw [asNumeral24_1] at budget
  try rw [asNumeral25_1] at budget
  try rw [asNumeral27_1] at budget
  try rw [asNumeral32_1] at budget
  try rw [asNumeral66_1] at budget
  try simp only [knownExt0leading,knownExt0middle,knownExt0order,knownExt1leading,knownExt1middle,knownExt1order,knownExt2leading,knownExt2middle,knownExt2order,knownExt3leading,knownExt3middle,knownExt3order,knownExt4leading,knownExt4middle,knownExt4order,knownExt5leading,knownExt5middle,knownExt5order,knownExt6leading,knownExt6middle,knownExt6order,knownExt7leading,knownExt7middle,knownExt7order,knownExt8leading,knownExt8middle,knownExt8order,knownExt9leading,knownExt9middle,knownExt9order,knownExt10leading,knownExt10middle,knownExt10order,knownExt11leading,knownExt11middle,knownExt11order,knownExt12leading,knownExt12middle,knownExt12order,knownExt13leading,knownExt13middle,knownExt13order,knownExt14leading,knownExt14middle,knownExt14order,knownExt15leading,knownExt15middle,knownExt15order,knownExt16leading,knownExt16middle,knownExt16order,knownExt17leading,knownExt17middle,knownExt17order,knownExt18leading,knownExt18middle,knownExt18order,knownExt19leading,knownExt19middle,knownExt19order,knownExt20leading,knownExt20middle,knownExt20order,knownExt21leading,knownExt21middle,knownExt21order,knownExt22leading,knownExt22middle,knownExt22order,knownExt23leading,knownExt23middle,knownExt23order,knownExt24leading,knownExt24middle,knownExt24order,knownExt25leading,knownExt25middle,knownExt25order,knownExt26leading,knownExt26middle,knownExt26order,knownH0leading,knownH0middle,knownH0order,knownH1leading,knownH1middle,knownH1order,knownH2leading,knownH2middle,knownH2order,knownH3leading,knownH3middle,knownH3order,knownH4leading,knownH4middle,knownH4order,knownH5leading,knownH5middle,knownH5order,knownH6leading,knownH6middle,knownH6order,knownH7leading,knownH7middle,knownH7order,knownH8leading,knownH8middle,knownH8order,knownH9leading,knownH9middle,knownH9order,knownH10leading,knownH10middle,knownH10order,knownH11leading,knownH11middle,knownH11order,knownH12leading,knownH12middle,knownH12order,knownH13leading,knownH13middle,knownH13order,knownH14leading,knownH14middle,knownH14order,knownH15leading,knownH15middle,knownH15order,knownH16leading,knownH16middle,knownH16order,knownH17leading,knownH17middle,knownH17order,knownH18leading,knownH18middle,knownH18order,knownH19leading,knownH19middle,knownH19order,knownH20leading,knownH20middle,knownH20order,knownH21leading,knownH21middle,knownH21order,knownH22leading,knownH22middle,knownH22order,knownH23leading,knownH23middle,knownH23order,knownH24leading,knownH24middle,knownH24order,knownT0leading,knownT0middle,knownT0order,knownT1leading,knownT1middle,knownT1order,knownT2leading,knownT2middle,knownT2order,knownT3leading,knownT3middle,knownT3order,knownT4leading,knownT4middle,knownT4order,knownT5leading,knownT5middle,knownT5order,knownT6leading,knownT6middle,knownT6order,knownT7leading,knownT7middle,knownT7order,knownT8leading,knownT8middle,knownT8order,knownT9leading,knownT9middle,knownT9order,knownT10leading,knownT10middle,knownT10order,knownT11leading,knownT11middle,knownT11order,knownT12leading,knownT12middle,knownT12order,knownT13leading,knownT13middle,knownT13order,knownT14leading,knownT14middle,knownT14order,knownT15leading,knownT15middle,knownT15order,knownT16leading,knownT16middle,knownT16order,knownT17leading,knownT17middle,knownT17order,knownT18leading,knownT18middle,knownT18order,knownT19leading,knownT19middle,knownT19order,knownT20leading,knownT20middle,knownT20order,knownT21leading,knownT21middle,knownT21order,knownT22leading,knownT22middle,knownT22order,knownT23leading,knownT23middle,knownT23order,knownT24leading,knownT24middle,knownT24order,knownT25leading,knownT25middle,knownT25order,knownT26leading,knownT26middle,knownT26order,knownB0leading,knownB0middle,knownB0order,knownB1leading,knownB1middle,knownB1order,knownB2leading,knownB2middle,knownB2order,knownB3leading,knownB3middle,knownB3order,knownB4leading,knownB4middle,knownB4order,knownB5leading,knownB5middle,knownB5order,knownB6leading,knownB6middle,knownB6order,knownB7leading,knownB7middle,knownB7order,knownB8leading,knownB8middle,knownB8order,knownB9leading,knownB9middle,knownB9order,knownB10leading,knownB10middle,knownB10order,knownB11leading,knownB11middle,knownB11order,knownB12leading,knownB12middle,knownB12order,knownB13leading,knownB13middle,knownB13order,knownB14leading,knownB14middle,knownB14order,knownB15leading,knownB15middle,knownB15order,knownB16leading,knownB16middle,knownB16order,knownB17leading,knownB17middle,knownB17order,knownB18leading,knownB18middle,knownB18order,knownB19leading,knownB19middle,knownB19order,knownB20leading,knownB20middle,knownB20order,knownB21leading,knownB21middle,knownB21order,knownB22leading,knownB22middle,knownB22order,knownB23leading,knownB23middle,knownB23order] at budget
  try simp only [ordinalExt,ordinalH,ordinalT,ordinalB] at budget
  norm_num [AggregateWeights.measure,nodeShift,PositiveLedger.evenOrder,positiveRootBucketAt] at budget
  push_cast at budget
  linarith only [budget]
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint0

end Merged_BetaKernelPositiveModel0Wide108

-- merged module BetaKernelPositiveModel0Wide111
section Merged_BetaKernelPositiveModel0Wide111
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint0
open BetaKernelPositiveModel0Rows
open scoped Classical BigOperators
set_option maxHeartbeats 8500000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

private theorem semanticWide111 (x : ℕ→ℚ) (one : x 0=1) (h : ((((10 : ℚ) * (x 14)) + ((10 : ℚ) * (x 15)) + ((10 : ℚ) * (x 16)) + ((10 : ℚ) * (x 17)) + ((10 : ℚ) * (x 18)) + ((10 : ℚ) * (x 19)) + ((10 : ℚ) * (x 20)) + ((8 : ℚ) * (x 21)) + ((7 : ℚ) * (x 22)) + ((7 : ℚ) * (x 23)) + ((7 : ℚ) * (x 24)) + ((7 : ℚ) * (x 25)) + ((7 : ℚ) * (x 26)) + ((5 : ℚ) * (x 27)) + ((5 : ℚ) * (x 28)) + ((5 : ℚ) * (x 29)) + ((6 : ℚ) * (x 30)) + ((3 : ℚ) * (x 31)) + ((2 : ℚ) * (x 32)) + ((2 : ℚ) * (x 33)) + (x 34) + ((2 : ℚ) * (x 35)) + ((2 : ℚ) * (x 40)) + (((1 : ℚ) / (2 : ℚ)) * (x 43)) + (((1 : ℚ) / (2 : ℚ)) * (x 44)) + (((1 : ℚ) / (2 : ℚ)) * (x 49)) + (((1 : ℚ) / (2 : ℚ)) * (x 50)) + (((1 : ℚ) / (2 : ℚ)) * (x 55)) + (((1 : ℚ) / (2 : ℚ)) * (x 56)) + (((1 : ℚ) / (2 : ℚ)) * (x 61)) + (((1 : ℚ) / (2 : ℚ)) * (x 62)) + (((1 : ℚ) / (2 : ℚ)) * (x 67)) + (((1 : ℚ) / (2 : ℚ)) * (x 68)) + (((1 : ℚ) / (2 : ℚ)) * (x 73)) + (((1 : ℚ) / (2 : ℚ)) * (x 74)) + (((1 : ℚ) / (2 : ℚ)) * (x 79)) + (((1 : ℚ) / (2 : ℚ)) * (x 80)) + (((1 : ℚ) / (2 : ℚ)) * (x 85)) + (((1 : ℚ) / (2 : ℚ)) * (x 86)) + (((1 : ℚ) / (2 : ℚ)) * (x 91)) + (((1 : ℚ) / (2 : ℚ)) * (x 92)) + ((9 : ℚ) * (x 131)) + ((7 : ℚ) * (x 132)) + ((7 : ℚ) * (x 133)) + ((7 : ℚ) * (x 134)) + ((7 : ℚ) * (x 135)) + ((7 : ℚ) * (x 136)) + ((7 : ℚ) * (x 137)) + ((7 : ℚ) * (x 138)) + ((7 : ℚ) * (x 139)) + ((5 : ℚ) * (x 140)) + ((5 : ℚ) * (x 141)) + ((5 : ℚ) * (x 142)) + ((5 : ℚ) * (x 143)) + ((5 : ℚ) * (x 144)) + ((2 : ℚ) * (x 145)) + ((2 : ℚ) * (x 146)) + ((3 : ℚ) * (x 148)) + (x 151) + (((1 : ℚ) / (2 : ℚ)) * (x 158)) + (((-1 : ℚ) / (2 : ℚ)) * (x 156)) + (((1 : ℚ) / (2 : ℚ)) * (x 159)) + (((1 : ℚ) / (2 : ℚ)) * (x 164)) + (((-1 : ℚ) / (2 : ℚ)) * (x 162)) + (((1 : ℚ) / (2 : ℚ)) * (x 165)) + (((1 : ℚ) / (2 : ℚ)) * (x 170)) + (((-1 : ℚ) / (2 : ℚ)) * (x 168)) + (((1 : ℚ) / (2 : ℚ)) * (x 171)) + (((1 : ℚ) / (2 : ℚ)) * (x 176)) + (((-1 : ℚ) / (2 : ℚ)) * (x 174)) + (((1 : ℚ) / (2 : ℚ)) * (x 177)) + (((1 : ℚ) / (2 : ℚ)) * (x 182)) + (((-1 : ℚ) / (2 : ℚ)) * (x 180)) + (((1 : ℚ) / (2 : ℚ)) * (x 183)) + (((1 : ℚ) / (2 : ℚ)) * (x 188)) + (((-1 : ℚ) / (2 : ℚ)) * (x 186)) + (((1 : ℚ) / (2 : ℚ)) * (x 189)) + (((1 : ℚ) / (2 : ℚ)) * (x 194)) + (((-1 : ℚ) / (2 : ℚ)) * (x 192)) + (((1 : ℚ) / (2 : ℚ)) * (x 195)) + (((1 : ℚ) / (2 : ℚ)) * (x 200)) + (((-1 : ℚ) / (2 : ℚ)) * (x 198)) + (((1 : ℚ) / (2 : ℚ)) * (x 201)) + (((1 : ℚ) / (2 : ℚ)) * (x 206)) + (((-1 : ℚ) / (2 : ℚ)) * (x 204)) + (((1 : ℚ) / (2 : ℚ)) * (x 207)) + (((1 : ℚ) / (2 : ℚ)) * (x 212)) + (((-1 : ℚ) / (2 : ℚ)) * (x 210)) + (((1 : ℚ) / (2 : ℚ)) * (x 213)) + (((1 : ℚ) / (2 : ℚ)) * (x 218)) + (((-1 : ℚ) / (2 : ℚ)) * (x 216)) + (((1 : ℚ) / (2 : ℚ)) * (x 219)) + (((1 : ℚ) / (2 : ℚ)) * (x 224)) + (((-1 : ℚ) / (2 : ℚ)) * (x 222)) + (((1 : ℚ) / (2 : ℚ)) * (x 225)) + (((1 : ℚ) / (2 : ℚ)) * (x 230)) + (((-1 : ℚ) / (2 : ℚ)) * (x 228)) + (((1 : ℚ) / (2 : ℚ)) * (x 231)) + (((1 : ℚ) / (2 : ℚ)) * (x 236)) + (((-1 : ℚ) / (2 : ℚ)) * (x 234)) + (((1 : ℚ) / (2 : ℚ)) * (x 237)) + (((1 : ℚ) / (2 : ℚ)) * (x 242)) + (((-1 : ℚ) / (2 : ℚ)) * (x 240)) + (((1 : ℚ) / (2 : ℚ)) * (x 243)) + (((1 : ℚ) / (2 : ℚ)) * (x 248)) + (((-1 : ℚ) / (2 : ℚ)) * (x 246)) + (((1 : ℚ) / (2 : ℚ)) * (x 249)) + (((1 : ℚ) / (2 : ℚ)) * (x 254)) + (((-1 : ℚ) / (2 : ℚ)) * (x 252)) + (((1 : ℚ) / (2 : ℚ)) * (x 255)) + (((1 : ℚ) / (2 : ℚ)) * (x 260)) + (((-1 : ℚ) / (2 : ℚ)) * (x 258)) + (((1 : ℚ) / (2 : ℚ)) * (x 261)) + (((1 : ℚ) / (2 : ℚ)) * (x 266)) + (((-1 : ℚ) / (2 : ℚ)) * (x 264)) + (((1 : ℚ) / (2 : ℚ)) * (x 267)) + (((1 : ℚ) / (2 : ℚ)) * (x 272)) + (((-1 : ℚ) / (2 : ℚ)) * (x 270)) + (((1 : ℚ) / (2 : ℚ)) * (x 273)) + (((1 : ℚ) / (2 : ℚ)) * (x 278)) + (((-1 : ℚ) / (2 : ℚ)) * (x 276)) + (((1 : ℚ) / (2 : ℚ)) * (x 279)) + ((9 : ℚ) * (x 308)) + ((9 : ℚ) * (x 309)) + ((9 : ℚ) * (x 310)) + ((9 : ℚ) * (x 311)) + ((8 : ℚ) * (x 312)) + ((8 : ℚ) * (x 313)) + ((8 : ℚ) * (x 314)) + ((8 : ℚ) * (x 315)) + ((8 : ℚ) * (x 316)) + ((7 : ℚ) * (x 317)) + ((7 : ℚ) * (x 318)) + ((5 : ℚ) * (x 319)) + ((5 : ℚ) * (x 320)) + ((5 : ℚ) * (x 321)) + ((5 : ℚ) * (x 322)) + ((5 : ℚ) * (x 323)) + ((3 : ℚ) * (x 324)) + ((3 : ℚ) * (x 325)) + ((3 : ℚ) * (x 326)) + ((3 : ℚ) * (x 328)) + ((-1 : ℚ) * (x 329)) + (x 331) + ((-1 : ℚ) * (x 332)) + ((-1 : ℚ) * (x 333)) + ((-1 : ℚ) * (x 334)) + (((1 : ℚ) / (2 : ℚ)) * (x 337)) + ((-1 : ℚ) * (x 335)) + (((1 : ℚ) / (2 : ℚ)) * (x 338)) + (((1 : ℚ) / (2 : ℚ)) * (x 343)) + ((-1 : ℚ) * (x 341)) + (((1 : ℚ) / (2 : ℚ)) * (x 344)) + (((1 : ℚ) / (2 : ℚ)) * (x 349)) + ((-1 : ℚ) * (x 347)) + (((1 : ℚ) / (2 : ℚ)) * (x 350)) + (((1 : ℚ) / (2 : ℚ)) * (x 355)) + ((-1 : ℚ) * (x 353)) + (((1 : ℚ) / (2 : ℚ)) * (x 356)) + (((1 : ℚ) / (2 : ℚ)) * (x 361)) + ((-1 : ℚ) * (x 359)) + (((1 : ℚ) / (2 : ℚ)) * (x 362)) + (((1 : ℚ) / (2 : ℚ)) * (x 367)) + ((-1 : ℚ) * (x 365)) + (((1 : ℚ) / (2 : ℚ)) * (x 368)) + (((1 : ℚ) / (2 : ℚ)) * (x 373)) + ((-1 : ℚ) * (x 371)) + (((1 : ℚ) / (2 : ℚ)) * (x 374)) + (((1 : ℚ) / (2 : ℚ)) * (x 379)) + ((-1 : ℚ) * (x 377)) + (((1 : ℚ) / (2 : ℚ)) * (x 380)) + (((1 : ℚ) / (2 : ℚ)) * (x 385)) + ((-1 : ℚ) * (x 383)) + (((1 : ℚ) / (2 : ℚ)) * (x 386)) + (((1 : ℚ) / (2 : ℚ)) * (x 391)) + ((-1 : ℚ) * (x 389)) + (((1 : ℚ) / (2 : ℚ)) * (x 392)) + (((1 : ℚ) / (2 : ℚ)) * (x 397)) + ((-1 : ℚ) * (x 395)) + (((1 : ℚ) / (2 : ℚ)) * (x 398)) + (((1 : ℚ) / (2 : ℚ)) * (x 403)) + ((-1 : ℚ) * (x 401)) + (((1 : ℚ) / (2 : ℚ)) * (x 404)) + (((1 : ℚ) / (2 : ℚ)) * (x 409)) + ((-1 : ℚ) * (x 407)) + (((1 : ℚ) / (2 : ℚ)) * (x 410)) + (((1 : ℚ) / (2 : ℚ)) * (x 415)) + ((-1 : ℚ) * (x 413)) + (((1 : ℚ) / (2 : ℚ)) * (x 416)) + (((1 : ℚ) / (2 : ℚ)) * (x 421)) + ((-1 : ℚ) * (x 419)) + (((1 : ℚ) / (2 : ℚ)) * (x 422)) + (((1 : ℚ) / (2 : ℚ)) * (x 427)) + ((-1 : ℚ) * (x 425)) + (((1 : ℚ) / (2 : ℚ)) * (x 428)) + (((1 : ℚ) / (2 : ℚ)) * (x 433)) + ((-1 : ℚ) * (x 431)) + (((1 : ℚ) / (2 : ℚ)) * (x 434)) + (((1 : ℚ) / (2 : ℚ)) * (x 439)) + ((-1 : ℚ) * (x 437)) + (((1 : ℚ) / (2 : ℚ)) * (x 440)) + (((1 : ℚ) / (2 : ℚ)) * (x 445)) + ((-1 : ℚ) * (x 443)) + (((1 : ℚ) / (2 : ℚ)) * (x 446)) + (((1 : ℚ) / (2 : ℚ)) * (x 451)) + ((-1 : ℚ) * (x 449)) + (((1 : ℚ) / (2 : ℚ)) * (x 452)) + (((1 : ℚ) / (2 : ℚ)) * (x 457)) + ((-1 : ℚ) * (x 455)) + (((1 : ℚ) / (2 : ℚ)) * (x 458)) + ((9 : ℚ) * (x 489)) + ((7 : ℚ) * (x 490)) + ((7 : ℚ) * (x 491)) + ((7 : ℚ) * (x 492)) + ((7 : ℚ) * (x 493)) + ((7 : ℚ) * (x 494)) + ((7 : ℚ) * (x 495)) + ((7 : ℚ) * (x 496)) + ((7 : ℚ) * (x 497)) + ((5 : ℚ) * (x 498)) + ((5 : ℚ) * (x 499)) + ((5 : ℚ) * (x 500)) + ((5 : ℚ) * (x 501)) + ((5 : ℚ) * (x 502)) + ((2 : ℚ) * (x 503)) + ((2 : ℚ) * (x 504)) + ((3 : ℚ) * (x 506)) + ((-1 : ℚ) * (x 507)) + (x 509) + ((-1 : ℚ) * (x 510)) + ((-1 : ℚ) * (x 511)) + ((-1 : ℚ) * (x 512)) + (((1 : ℚ) / (2 : ℚ)) * (x 515)) + ((-1 : ℚ) * (x 513)) + (((1 : ℚ) / (2 : ℚ)) * (x 516)) + (((1 : ℚ) / (2 : ℚ)) * (x 521)) + ((-1 : ℚ) * (x 519)) + (((1 : ℚ) / (2 : ℚ)) * (x 522)) + (((1 : ℚ) / (2 : ℚ)) * (x 527)) + ((-1 : ℚ) * (x 525)) + (((1 : ℚ) / (2 : ℚ)) * (x 528)) + (((1 : ℚ) / (2 : ℚ)) * (x 533)) + ((-1 : ℚ) * (x 531)) + (((1 : ℚ) / (2 : ℚ)) * (x 534)) + (((1 : ℚ) / (2 : ℚ)) * (x 539)) + ((-1 : ℚ) * (x 537)) + (((1 : ℚ) / (2 : ℚ)) * (x 540)) + (((1 : ℚ) / (2 : ℚ)) * (x 545)) + ((-1 : ℚ) * (x 543)) + (((1 : ℚ) / (2 : ℚ)) * (x 546)) + (((1 : ℚ) / (2 : ℚ)) * (x 551)) + ((-1 : ℚ) * (x 549)) + (((1 : ℚ) / (2 : ℚ)) * (x 552)) + (((1 : ℚ) / (2 : ℚ)) * (x 557)) + ((-1 : ℚ) * (x 555)) + (((1 : ℚ) / (2 : ℚ)) * (x 558)) + (((1 : ℚ) / (2 : ℚ)) * (x 563)) + ((-1 : ℚ) * (x 561)) + (((1 : ℚ) / (2 : ℚ)) * (x 564)) + (((1 : ℚ) / (2 : ℚ)) * (x 569)) + ((-1 : ℚ) * (x 567)) + (((1 : ℚ) / (2 : ℚ)) * (x 570)) + (((1 : ℚ) / (2 : ℚ)) * (x 575)) + ((-1 : ℚ) * (x 573)) + (((1 : ℚ) / (2 : ℚ)) * (x 576)) + (((1 : ℚ) / (2 : ℚ)) * (x 581)) + ((-1 : ℚ) * (x 579)) + (((1 : ℚ) / (2 : ℚ)) * (x 582)) + (((1 : ℚ) / (2 : ℚ)) * (x 587)) + ((-1 : ℚ) * (x 585)) + (((1 : ℚ) / (2 : ℚ)) * (x 588)) + (((1 : ℚ) / (2 : ℚ)) * (x 593)) + ((-1 : ℚ) * (x 591)) + (((1 : ℚ) / (2 : ℚ)) * (x 594)) + (((1 : ℚ) / (2 : ℚ)) * (x 599)) + ((-1 : ℚ) * (x 597)) + (((1 : ℚ) / (2 : ℚ)) * (x 600)) + (((1 : ℚ) / (2 : ℚ)) * (x 605)) + ((-1 : ℚ) * (x 603)) + (((1 : ℚ) / (2 : ℚ)) * (x 606)) + (((1 : ℚ) / (2 : ℚ)) * (x 611)) + ((-1 : ℚ) * (x 609)) + (((1 : ℚ) / (2 : ℚ)) * (x 612)) + (((1 : ℚ) / (2 : ℚ)) * (x 617)) + ((-1 : ℚ) * (x 615)) + (((1 : ℚ) / (2 : ℚ)) * (x 618)) + (((1 : ℚ) / (2 : ℚ)) * (x 623)) + ((-1 : ℚ) * (x 621)) + (((1 : ℚ) / (2 : ℚ)) * (x 624)) + (((1 : ℚ) / (2 : ℚ)) * (x 629)) + ((-1 : ℚ) * (x 627)) + (((1 : ℚ) / (2 : ℚ)) * (x 630)) + (((1 : ℚ) / (2 : ℚ)) * (x 635)) + ((-1 : ℚ) * (x 633)) + (((1 : ℚ) / (2 : ℚ)) * (x 636))) ≤ (x 6))) :
    positiveBeta0.Holds x 111 := by
  change r111.Holds x
  norm_num [r111,Row.Holds,Form.eval,one]
  linarith only [h]

theorem packedWide111 {v : Fin 4} (P : PackedInput v) (hm : v=0) (table : Fin 49→ℚ)
    (budget : ((packedExteriorFold P (fun c => c.leading+c.middle) ⟨0,0,1,1,0⟩+packedOriginalFold P (fun c => c.leading+c.middle-1) ⟨-1,0,1,1,0⟩:ℤ):ℚ)≤2*P.scalar 6) : positiveBeta0.Holds (packedPoint P hm table) 111 := by
  subst v
  apply semanticWide111 (packedPoint P rfl table) (Table.overlay_zero Table.positiveBeta0.tableSlot table (packedBase P rfl))
  change ((((10 : ℚ) * (packedPoint P rfl table 14)) + ((10 : ℚ) * (packedPoint P rfl table 15)) + ((10 : ℚ) * (packedPoint P rfl table 16)) + ((10 : ℚ) * (packedPoint P rfl table 17)) + ((10 : ℚ) * (packedPoint P rfl table 18)) + ((10 : ℚ) * (packedPoint P rfl table 19)) + ((10 : ℚ) * (packedPoint P rfl table 20)) + ((8 : ℚ) * (packedPoint P rfl table 21)) + ((7 : ℚ) * (packedPoint P rfl table 22)) + ((7 : ℚ) * (packedPoint P rfl table 23)) + ((7 : ℚ) * (packedPoint P rfl table 24)) + ((7 : ℚ) * (packedPoint P rfl table 25)) + ((7 : ℚ) * (packedPoint P rfl table 26)) + ((5 : ℚ) * (packedPoint P rfl table 27)) + ((5 : ℚ) * (packedPoint P rfl table 28)) + ((5 : ℚ) * (packedPoint P rfl table 29)) + ((6 : ℚ) * (packedPoint P rfl table 30)) + ((3 : ℚ) * (packedPoint P rfl table 31)) + ((2 : ℚ) * (packedPoint P rfl table 32)) + ((2 : ℚ) * (packedPoint P rfl table 33)) + (packedPoint P rfl table 34) + ((2 : ℚ) * (packedPoint P rfl table 35)) + ((2 : ℚ) * (packedPoint P rfl table 40)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 43)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 44)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 49)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 50)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 55)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 56)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 61)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 62)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 67)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 68)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 73)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 74)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 79)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 80)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 85)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 86)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 91)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 92)) + ((9 : ℚ) * (packedPoint P rfl table 131)) + ((7 : ℚ) * (packedPoint P rfl table 132)) + ((7 : ℚ) * (packedPoint P rfl table 133)) + ((7 : ℚ) * (packedPoint P rfl table 134)) + ((7 : ℚ) * (packedPoint P rfl table 135)) + ((7 : ℚ) * (packedPoint P rfl table 136)) + ((7 : ℚ) * (packedPoint P rfl table 137)) + ((7 : ℚ) * (packedPoint P rfl table 138)) + ((7 : ℚ) * (packedPoint P rfl table 139)) + ((5 : ℚ) * (packedPoint P rfl table 140)) + ((5 : ℚ) * (packedPoint P rfl table 141)) + ((5 : ℚ) * (packedPoint P rfl table 142)) + ((5 : ℚ) * (packedPoint P rfl table 143)) + ((5 : ℚ) * (packedPoint P rfl table 144)) + ((2 : ℚ) * (packedPoint P rfl table 145)) + ((2 : ℚ) * (packedPoint P rfl table 146)) + ((3 : ℚ) * (packedPoint P rfl table 148)) + (packedPoint P rfl table 151) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 158)) + (((-1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 156)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 159)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 164)) + (((-1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 162)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 165)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 170)) + (((-1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 168)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 171)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 176)) + (((-1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 174)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 177)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 182)) + (((-1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 180)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 183)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 188)) + (((-1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 186)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 189)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 194)) + (((-1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 192)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 195)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 200)) + (((-1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 198)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 201)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 206)) + (((-1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 204)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 207)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 212)) + (((-1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 210)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 213)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 218)) + (((-1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 216)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 219)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 224)) + (((-1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 222)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 225)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 230)) + (((-1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 228)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 231)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 236)) + (((-1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 234)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 237)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 242)) + (((-1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 240)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 243)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 248)) + (((-1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 246)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 249)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 254)) + (((-1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 252)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 255)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 260)) + (((-1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 258)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 261)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 266)) + (((-1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 264)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 267)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 272)) + (((-1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 270)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 273)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 278)) + (((-1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 276)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 279)) + ((9 : ℚ) * (packedPoint P rfl table 308)) + ((9 : ℚ) * (packedPoint P rfl table 309)) + ((9 : ℚ) * (packedPoint P rfl table 310)) + ((9 : ℚ) * (packedPoint P rfl table 311)) + ((8 : ℚ) * (packedPoint P rfl table 312)) + ((8 : ℚ) * (packedPoint P rfl table 313)) + ((8 : ℚ) * (packedPoint P rfl table 314)) + ((8 : ℚ) * (packedPoint P rfl table 315)) + ((8 : ℚ) * (packedPoint P rfl table 316)) + ((7 : ℚ) * (packedPoint P rfl table 317)) + ((7 : ℚ) * (packedPoint P rfl table 318)) + ((5 : ℚ) * (packedPoint P rfl table 319)) + ((5 : ℚ) * (packedPoint P rfl table 320)) + ((5 : ℚ) * (packedPoint P rfl table 321)) + ((5 : ℚ) * (packedPoint P rfl table 322)) + ((5 : ℚ) * (packedPoint P rfl table 323)) + ((3 : ℚ) * (packedPoint P rfl table 324)) + ((3 : ℚ) * (packedPoint P rfl table 325)) + ((3 : ℚ) * (packedPoint P rfl table 326)) + ((3 : ℚ) * (packedPoint P rfl table 328)) + ((-1 : ℚ) * (packedPoint P rfl table 329)) + (packedPoint P rfl table 331) + ((-1 : ℚ) * (packedPoint P rfl table 332)) + ((-1 : ℚ) * (packedPoint P rfl table 333)) + ((-1 : ℚ) * (packedPoint P rfl table 334)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 337)) + ((-1 : ℚ) * (packedPoint P rfl table 335)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 338)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 343)) + ((-1 : ℚ) * (packedPoint P rfl table 341)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 344)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 349)) + ((-1 : ℚ) * (packedPoint P rfl table 347)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 350)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 355)) + ((-1 : ℚ) * (packedPoint P rfl table 353)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 356)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 361)) + ((-1 : ℚ) * (packedPoint P rfl table 359)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 362)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 367)) + ((-1 : ℚ) * (packedPoint P rfl table 365)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 368)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 373)) + ((-1 : ℚ) * (packedPoint P rfl table 371)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 374)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 379)) + ((-1 : ℚ) * (packedPoint P rfl table 377)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 380)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 385)) + ((-1 : ℚ) * (packedPoint P rfl table 383)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 386)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 391)) + ((-1 : ℚ) * (packedPoint P rfl table 389)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 392)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 397)) + ((-1 : ℚ) * (packedPoint P rfl table 395)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 398)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 403)) + ((-1 : ℚ) * (packedPoint P rfl table 401)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 404)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 409)) + ((-1 : ℚ) * (packedPoint P rfl table 407)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 410)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 415)) + ((-1 : ℚ) * (packedPoint P rfl table 413)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 416)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 421)) + ((-1 : ℚ) * (packedPoint P rfl table 419)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 422)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 427)) + ((-1 : ℚ) * (packedPoint P rfl table 425)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 428)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 433)) + ((-1 : ℚ) * (packedPoint P rfl table 431)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 434)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 439)) + ((-1 : ℚ) * (packedPoint P rfl table 437)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 440)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 445)) + ((-1 : ℚ) * (packedPoint P rfl table 443)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 446)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 451)) + ((-1 : ℚ) * (packedPoint P rfl table 449)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 452)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 457)) + ((-1 : ℚ) * (packedPoint P rfl table 455)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 458)) + ((9 : ℚ) * (packedPoint P rfl table 489)) + ((7 : ℚ) * (packedPoint P rfl table 490)) + ((7 : ℚ) * (packedPoint P rfl table 491)) + ((7 : ℚ) * (packedPoint P rfl table 492)) + ((7 : ℚ) * (packedPoint P rfl table 493)) + ((7 : ℚ) * (packedPoint P rfl table 494)) + ((7 : ℚ) * (packedPoint P rfl table 495)) + ((7 : ℚ) * (packedPoint P rfl table 496)) + ((7 : ℚ) * (packedPoint P rfl table 497)) + ((5 : ℚ) * (packedPoint P rfl table 498)) + ((5 : ℚ) * (packedPoint P rfl table 499)) + ((5 : ℚ) * (packedPoint P rfl table 500)) + ((5 : ℚ) * (packedPoint P rfl table 501)) + ((5 : ℚ) * (packedPoint P rfl table 502)) + ((2 : ℚ) * (packedPoint P rfl table 503)) + ((2 : ℚ) * (packedPoint P rfl table 504)) + ((3 : ℚ) * (packedPoint P rfl table 506)) + ((-1 : ℚ) * (packedPoint P rfl table 507)) + (packedPoint P rfl table 509) + ((-1 : ℚ) * (packedPoint P rfl table 510)) + ((-1 : ℚ) * (packedPoint P rfl table 511)) + ((-1 : ℚ) * (packedPoint P rfl table 512)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 515)) + ((-1 : ℚ) * (packedPoint P rfl table 513)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 516)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 521)) + ((-1 : ℚ) * (packedPoint P rfl table 519)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 522)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 527)) + ((-1 : ℚ) * (packedPoint P rfl table 525)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 528)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 533)) + ((-1 : ℚ) * (packedPoint P rfl table 531)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 534)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 539)) + ((-1 : ℚ) * (packedPoint P rfl table 537)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 540)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 545)) + ((-1 : ℚ) * (packedPoint P rfl table 543)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 546)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 551)) + ((-1 : ℚ) * (packedPoint P rfl table 549)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 552)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 557)) + ((-1 : ℚ) * (packedPoint P rfl table 555)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 558)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 563)) + ((-1 : ℚ) * (packedPoint P rfl table 561)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 564)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 569)) + ((-1 : ℚ) * (packedPoint P rfl table 567)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 570)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 575)) + ((-1 : ℚ) * (packedPoint P rfl table 573)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 576)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 581)) + ((-1 : ℚ) * (packedPoint P rfl table 579)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 582)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 587)) + ((-1 : ℚ) * (packedPoint P rfl table 585)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 588)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 593)) + ((-1 : ℚ) * (packedPoint P rfl table 591)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 594)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 599)) + ((-1 : ℚ) * (packedPoint P rfl table 597)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 600)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 605)) + ((-1 : ℚ) * (packedPoint P rfl table 603)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 606)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 611)) + ((-1 : ℚ) * (packedPoint P rfl table 609)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 612)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 617)) + ((-1 : ℚ) * (packedPoint P rfl table 615)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 618)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 623)) + ((-1 : ℚ) * (packedPoint P rfl table 621)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 624)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 629)) + ((-1 : ℚ) * (packedPoint P rfl table 627)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 630)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 635)) + ((-1 : ℚ) * (packedPoint P rfl table 633)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 636))) ≤ (packedPoint P rfl table 6))
  have at489 : packedPoint P rfl table 489=(P.nodeColumn .B ⟨0,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=489 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (489:ℕ)≠0),dite_eq_right none]
    rfl
  have at490 : packedPoint P rfl table 490=(P.nodeColumn .B ⟨1,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=490 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (490:ℕ)≠0),dite_eq_right none]
    rfl
  have at499 : packedPoint P rfl table 499=(P.nodeColumn .B ⟨10,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=499 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (499:ℕ)≠0),dite_eq_right none]
    rfl
  have at500 : packedPoint P rfl table 500=(P.nodeColumn .B ⟨11,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=500 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (500:ℕ)≠0),dite_eq_right none]
    rfl
  have at501 : packedPoint P rfl table 501=(P.nodeColumn .B ⟨12,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=501 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (501:ℕ)≠0),dite_eq_right none]
    rfl
  have at502 : packedPoint P rfl table 502=(P.nodeColumn .B ⟨13,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=502 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (502:ℕ)≠0),dite_eq_right none]
    rfl
  have at503 : packedPoint P rfl table 503=(P.nodeColumn .B ⟨14,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=503 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (503:ℕ)≠0),dite_eq_right none]
    rfl
  have at504 : packedPoint P rfl table 504=(P.nodeColumn .B ⟨15,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=504 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (504:ℕ)≠0),dite_eq_right none]
    rfl
  have at506 : packedPoint P rfl table 506=(P.nodeColumn .B ⟨17,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=506 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (506:ℕ)≠0),dite_eq_right none]
    rfl
  have at507 : packedPoint P rfl table 507=(P.nodeColumn .B ⟨18,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=507 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (507:ℕ)≠0),dite_eq_right none]
    rfl
  have at491 : packedPoint P rfl table 491=(P.nodeColumn .B ⟨2,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=491 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (491:ℕ)≠0),dite_eq_right none]
    rfl
  have at509 : packedPoint P rfl table 509=(P.nodeColumn .B ⟨20,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=509 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (509:ℕ)≠0),dite_eq_right none]
    rfl
  have at510 : packedPoint P rfl table 510=(P.nodeColumn .B ⟨21,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=510 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (510:ℕ)≠0),dite_eq_right none]
    rfl
  have at511 : packedPoint P rfl table 511=(P.nodeColumn .B ⟨22,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=511 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (511:ℕ)≠0),dite_eq_right none]
    rfl
  have at512 : packedPoint P rfl table 512=(P.nodeColumn .B ⟨23,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=512 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (512:ℕ)≠0),dite_eq_right none]
    rfl
  have at492 : packedPoint P rfl table 492=(P.nodeColumn .B ⟨3,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=492 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (492:ℕ)≠0),dite_eq_right none]
    rfl
  have at493 : packedPoint P rfl table 493=(P.nodeColumn .B ⟨4,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=493 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (493:ℕ)≠0),dite_eq_right none]
    rfl
  have at494 : packedPoint P rfl table 494=(P.nodeColumn .B ⟨5,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=494 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (494:ℕ)≠0),dite_eq_right none]
    rfl
  have at495 : packedPoint P rfl table 495=(P.nodeColumn .B ⟨6,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=495 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (495:ℕ)≠0),dite_eq_right none]
    rfl
  have at496 : packedPoint P rfl table 496=(P.nodeColumn .B ⟨7,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=496 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (496:ℕ)≠0),dite_eq_right none]
    rfl
  have at497 : packedPoint P rfl table 497=(P.nodeColumn .B ⟨8,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=497 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (497:ℕ)≠0),dite_eq_right none]
    rfl
  have at498 : packedPoint P rfl table 498=(P.nodeColumn .B ⟨9,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=498 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (498:ℕ)≠0),dite_eq_right none]
    rfl
  have at131 : packedPoint P rfl table 131=(P.nodeColumn .H ⟨0,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=131 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (131:ℕ)≠0),dite_eq_right none]
    rfl
  have at132 : packedPoint P rfl table 132=(P.nodeColumn .H ⟨1,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=132 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (132:ℕ)≠0),dite_eq_right none]
    rfl
  have at141 : packedPoint P rfl table 141=(P.nodeColumn .H ⟨10,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=141 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (141:ℕ)≠0),dite_eq_right none]
    rfl
  have at142 : packedPoint P rfl table 142=(P.nodeColumn .H ⟨11,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=142 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (142:ℕ)≠0),dite_eq_right none]
    rfl
  have at143 : packedPoint P rfl table 143=(P.nodeColumn .H ⟨12,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=143 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (143:ℕ)≠0),dite_eq_right none]
    rfl
  have at144 : packedPoint P rfl table 144=(P.nodeColumn .H ⟨13,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=144 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (144:ℕ)≠0),dite_eq_right none]
    rfl
  have at145 : packedPoint P rfl table 145=(P.nodeColumn .H ⟨14,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=145 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (145:ℕ)≠0),dite_eq_right none]
    rfl
  have at146 : packedPoint P rfl table 146=(P.nodeColumn .H ⟨15,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=146 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (146:ℕ)≠0),dite_eq_right none]
    rfl
  have at148 : packedPoint P rfl table 148=(P.nodeColumn .H ⟨17,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=148 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (148:ℕ)≠0),dite_eq_right none]
    rfl
  have at133 : packedPoint P rfl table 133=(P.nodeColumn .H ⟨2,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=133 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (133:ℕ)≠0),dite_eq_right none]
    rfl
  have at151 : packedPoint P rfl table 151=(P.nodeColumn .H ⟨20,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=151 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (151:ℕ)≠0),dite_eq_right none]
    rfl
  have at134 : packedPoint P rfl table 134=(P.nodeColumn .H ⟨3,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=134 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (134:ℕ)≠0),dite_eq_right none]
    rfl
  have at135 : packedPoint P rfl table 135=(P.nodeColumn .H ⟨4,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=135 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (135:ℕ)≠0),dite_eq_right none]
    rfl
  have at136 : packedPoint P rfl table 136=(P.nodeColumn .H ⟨5,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=136 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (136:ℕ)≠0),dite_eq_right none]
    rfl
  have at137 : packedPoint P rfl table 137=(P.nodeColumn .H ⟨6,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=137 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (137:ℕ)≠0),dite_eq_right none]
    rfl
  have at138 : packedPoint P rfl table 138=(P.nodeColumn .H ⟨7,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=138 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (138:ℕ)≠0),dite_eq_right none]
    rfl
  have at139 : packedPoint P rfl table 139=(P.nodeColumn .H ⟨8,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=139 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (139:ℕ)≠0),dite_eq_right none]
    rfl
  have at140 : packedPoint P rfl table 140=(P.nodeColumn .H ⟨9,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=140 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (140:ℕ)≠0),dite_eq_right none]
    rfl
  have at308 : packedPoint P rfl table 308=(P.nodeColumn .T ⟨0,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=308 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (308:ℕ)≠0),dite_eq_right none]
    rfl
  have at309 : packedPoint P rfl table 309=(P.nodeColumn .T ⟨1,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=309 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (309:ℕ)≠0),dite_eq_right none]
    rfl
  have at318 : packedPoint P rfl table 318=(P.nodeColumn .T ⟨10,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=318 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (318:ℕ)≠0),dite_eq_right none]
    rfl
  have at319 : packedPoint P rfl table 319=(P.nodeColumn .T ⟨11,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=319 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (319:ℕ)≠0),dite_eq_right none]
    rfl
  have at320 : packedPoint P rfl table 320=(P.nodeColumn .T ⟨12,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=320 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (320:ℕ)≠0),dite_eq_right none]
    rfl
  have at321 : packedPoint P rfl table 321=(P.nodeColumn .T ⟨13,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=321 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (321:ℕ)≠0),dite_eq_right none]
    rfl
  have at322 : packedPoint P rfl table 322=(P.nodeColumn .T ⟨14,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=322 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (322:ℕ)≠0),dite_eq_right none]
    rfl
  have at323 : packedPoint P rfl table 323=(P.nodeColumn .T ⟨15,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=323 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (323:ℕ)≠0),dite_eq_right none]
    rfl
  have at324 : packedPoint P rfl table 324=(P.nodeColumn .T ⟨16,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=324 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (324:ℕ)≠0),dite_eq_right none]
    rfl
  have at325 : packedPoint P rfl table 325=(P.nodeColumn .T ⟨17,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=325 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (325:ℕ)≠0),dite_eq_right none]
    rfl
  have at326 : packedPoint P rfl table 326=(P.nodeColumn .T ⟨18,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=326 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (326:ℕ)≠0),dite_eq_right none]
    rfl
  have at310 : packedPoint P rfl table 310=(P.nodeColumn .T ⟨2,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=310 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (310:ℕ)≠0),dite_eq_right none]
    rfl
  have at328 : packedPoint P rfl table 328=(P.nodeColumn .T ⟨20,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=328 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (328:ℕ)≠0),dite_eq_right none]
    rfl
  have at329 : packedPoint P rfl table 329=(P.nodeColumn .T ⟨21,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=329 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (329:ℕ)≠0),dite_eq_right none]
    rfl
  have at331 : packedPoint P rfl table 331=(P.nodeColumn .T ⟨23,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=331 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (331:ℕ)≠0),dite_eq_right none]
    rfl
  have at332 : packedPoint P rfl table 332=(P.nodeColumn .T ⟨24,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=332 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (332:ℕ)≠0),dite_eq_right none]
    rfl
  have at333 : packedPoint P rfl table 333=(P.nodeColumn .T ⟨25,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=333 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (333:ℕ)≠0),dite_eq_right none]
    rfl
  have at334 : packedPoint P rfl table 334=(P.nodeColumn .T ⟨26,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=334 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (334:ℕ)≠0),dite_eq_right none]
    rfl
  have at311 : packedPoint P rfl table 311=(P.nodeColumn .T ⟨3,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=311 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (311:ℕ)≠0),dite_eq_right none]
    rfl
  have at312 : packedPoint P rfl table 312=(P.nodeColumn .T ⟨4,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=312 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (312:ℕ)≠0),dite_eq_right none]
    rfl
  have at313 : packedPoint P rfl table 313=(P.nodeColumn .T ⟨5,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=313 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (313:ℕ)≠0),dite_eq_right none]
    rfl
  have at314 : packedPoint P rfl table 314=(P.nodeColumn .T ⟨6,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=314 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (314:ℕ)≠0),dite_eq_right none]
    rfl
  have at315 : packedPoint P rfl table 315=(P.nodeColumn .T ⟨7,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=315 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (315:ℕ)≠0),dite_eq_right none]
    rfl
  have at316 : packedPoint P rfl table 316=(P.nodeColumn .T ⟨8,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=316 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (316:ℕ)≠0),dite_eq_right none]
    rfl
  have at317 : packedPoint P rfl table 317=(P.nodeColumn .T ⟨9,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=317 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (317:ℕ)≠0),dite_eq_right none]
    rfl
  have at14 : packedPoint P rfl table 14=(P.extColumn ⟨0,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=14 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (14:ℕ)≠0),dite_eq_right none]
    rfl
  have at15 : packedPoint P rfl table 15=(P.extColumn ⟨1,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=15 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (15:ℕ)≠0),dite_eq_right none]
    rfl
  have at24 : packedPoint P rfl table 24=(P.extColumn ⟨10,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=24 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (24:ℕ)≠0),dite_eq_right none]
    rfl
  have at25 : packedPoint P rfl table 25=(P.extColumn ⟨11,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=25 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (25:ℕ)≠0),dite_eq_right none]
    rfl
  have at26 : packedPoint P rfl table 26=(P.extColumn ⟨12,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=26 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (26:ℕ)≠0),dite_eq_right none]
    rfl
  have at27 : packedPoint P rfl table 27=(P.extColumn ⟨13,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=27 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (27:ℕ)≠0),dite_eq_right none]
    rfl
  have at28 : packedPoint P rfl table 28=(P.extColumn ⟨14,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=28 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (28:ℕ)≠0),dite_eq_right none]
    rfl
  have at29 : packedPoint P rfl table 29=(P.extColumn ⟨15,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=29 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (29:ℕ)≠0),dite_eq_right none]
    rfl
  have at30 : packedPoint P rfl table 30=(P.extColumn ⟨16,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=30 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (30:ℕ)≠0),dite_eq_right none]
    rfl
  have at31 : packedPoint P rfl table 31=(P.extColumn ⟨17,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=31 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (31:ℕ)≠0),dite_eq_right none]
    rfl
  have at32 : packedPoint P rfl table 32=(P.extColumn ⟨18,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=32 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (32:ℕ)≠0),dite_eq_right none]
    rfl
  have at33 : packedPoint P rfl table 33=(P.extColumn ⟨19,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=33 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (33:ℕ)≠0),dite_eq_right none]
    rfl
  have at16 : packedPoint P rfl table 16=(P.extColumn ⟨2,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=16 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (16:ℕ)≠0),dite_eq_right none]
    rfl
  have at34 : packedPoint P rfl table 34=(P.extColumn ⟨20,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=34 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (34:ℕ)≠0),dite_eq_right none]
    rfl
  have at35 : packedPoint P rfl table 35=(P.extColumn ⟨21,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=35 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (35:ℕ)≠0),dite_eq_right none]
    rfl
  have at40 : packedPoint P rfl table 40=(P.extColumn ⟨26,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=40 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (40:ℕ)≠0),dite_eq_right none]
    rfl
  have at17 : packedPoint P rfl table 17=(P.extColumn ⟨3,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=17 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (17:ℕ)≠0),dite_eq_right none]
    rfl
  have at18 : packedPoint P rfl table 18=(P.extColumn ⟨4,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=18 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (18:ℕ)≠0),dite_eq_right none]
    rfl
  have at19 : packedPoint P rfl table 19=(P.extColumn ⟨5,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=19 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (19:ℕ)≠0),dite_eq_right none]
    rfl
  have at20 : packedPoint P rfl table 20=(P.extColumn ⟨6,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=20 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (20:ℕ)≠0),dite_eq_right none]
    rfl
  have at21 : packedPoint P rfl table 21=(P.extColumn ⟨7,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=21 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (21:ℕ)≠0),dite_eq_right none]
    rfl
  have at22 : packedPoint P rfl table 22=(P.extColumn ⟨8,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=22 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (22:ℕ)≠0),dite_eq_right none]
    rfl
  have at23 : packedPoint P rfl table 23=(P.extColumn ⟨9,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=23 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (23:ℕ)≠0),dite_eq_right none]
    rfl
  have at546 : packedPoint P rfl table 546=((P.originalBucket .largeOrder 2 1).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=546 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (546:ℕ)≠0),dite_eq_right none]
    rfl
  have at540 : packedPoint P rfl table 540=((P.originalBucket .highPole 2 1).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=540 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (540:ℕ)≠0),dite_eq_right none]
    rfl
  have at534 : packedPoint P rfl table 534=((P.originalBucket .remainder 2 1).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=534 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (534:ℕ)≠0),dite_eq_right none]
    rfl
  have at564 : packedPoint P rfl table 564=((P.originalBucket .largeOrder 2 2).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=564 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (564:ℕ)≠0),dite_eq_right none]
    rfl
  have at558 : packedPoint P rfl table 558=((P.originalBucket .highPole 2 2).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=558 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (558:ℕ)≠0),dite_eq_right none]
    rfl
  have at552 : packedPoint P rfl table 552=((P.originalBucket .remainder 2 2).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=552 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (552:ℕ)≠0),dite_eq_right none]
    rfl
  have at582 : packedPoint P rfl table 582=((P.originalBucket .largeOrder 2 3).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=582 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (582:ℕ)≠0),dite_eq_right none]
    rfl
  have at576 : packedPoint P rfl table 576=((P.originalBucket .highPole 2 3).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=576 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (576:ℕ)≠0),dite_eq_right none]
    rfl
  have at570 : packedPoint P rfl table 570=((P.originalBucket .remainder 2 3).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=570 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (570:ℕ)≠0),dite_eq_right none]
    rfl
  have at600 : packedPoint P rfl table 600=((P.originalBucket .largeOrder 2 4).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=600 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (600:ℕ)≠0),dite_eq_right none]
    rfl
  have at594 : packedPoint P rfl table 594=((P.originalBucket .highPole 2 4).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=594 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (594:ℕ)≠0),dite_eq_right none]
    rfl
  have at588 : packedPoint P rfl table 588=((P.originalBucket .remainder 2 4).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=588 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (588:ℕ)≠0),dite_eq_right none]
    rfl
  have at618 : packedPoint P rfl table 618=((P.originalBucket .largeOrder 2 5).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=618 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (618:ℕ)≠0),dite_eq_right none]
    rfl
  have at612 : packedPoint P rfl table 612=((P.originalBucket .highPole 2 5).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=612 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (612:ℕ)≠0),dite_eq_right none]
    rfl
  have at606 : packedPoint P rfl table 606=((P.originalBucket .remainder 2 5).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=606 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (606:ℕ)≠0),dite_eq_right none]
    rfl
  have at636 : packedPoint P rfl table 636=((P.originalBucket .largeOrder 2 6).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=636 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (636:ℕ)≠0),dite_eq_right none]
    rfl
  have at630 : packedPoint P rfl table 630=((P.originalBucket .highPole 2 6).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=630 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (630:ℕ)≠0),dite_eq_right none]
    rfl
  have at624 : packedPoint P rfl table 624=((P.originalBucket .remainder 2 6).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=624 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (624:ℕ)≠0),dite_eq_right none]
    rfl
  have at528 : packedPoint P rfl table 528=((P.originalBucket .largeOrder 2 0).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=528 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (528:ℕ)≠0),dite_eq_right none]
    rfl
  have at522 : packedPoint P rfl table 522=((P.originalBucket .highPole 2 0).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=522 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (522:ℕ)≠0),dite_eq_right none]
    rfl
  have at516 : packedPoint P rfl table 516=((P.originalBucket .remainder 2 0).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=516 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (516:ℕ)≠0),dite_eq_right none]
    rfl
  have at189 : packedPoint P rfl table 189=((P.originalBucket .largeOrder 0 1).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=189 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (189:ℕ)≠0),dite_eq_right none]
    rfl
  have at183 : packedPoint P rfl table 183=((P.originalBucket .highPole 0 1).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=183 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (183:ℕ)≠0),dite_eq_right none]
    rfl
  have at177 : packedPoint P rfl table 177=((P.originalBucket .remainder 0 1).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=177 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (177:ℕ)≠0),dite_eq_right none]
    rfl
  have at207 : packedPoint P rfl table 207=((P.originalBucket .largeOrder 0 2).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=207 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (207:ℕ)≠0),dite_eq_right none]
    rfl
  have at201 : packedPoint P rfl table 201=((P.originalBucket .highPole 0 2).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=201 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (201:ℕ)≠0),dite_eq_right none]
    rfl
  have at195 : packedPoint P rfl table 195=((P.originalBucket .remainder 0 2).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=195 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (195:ℕ)≠0),dite_eq_right none]
    rfl
  have at171 : packedPoint P rfl table 171=((P.originalBucket .largeOrder 0 0).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=171 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (171:ℕ)≠0),dite_eq_right none]
    rfl
  have at165 : packedPoint P rfl table 165=((P.originalBucket .highPole 0 0).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=165 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (165:ℕ)≠0),dite_eq_right none]
    rfl
  have at159 : packedPoint P rfl table 159=((P.originalBucket .remainder 0 0).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=159 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (159:ℕ)≠0),dite_eq_right none]
    rfl
  have at225 : packedPoint P rfl table 225=((P.originalBucket .largeOrder 0 3).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=225 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (225:ℕ)≠0),dite_eq_right none]
    rfl
  have at219 : packedPoint P rfl table 219=((P.originalBucket .highPole 0 3).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=219 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (219:ℕ)≠0),dite_eq_right none]
    rfl
  have at213 : packedPoint P rfl table 213=((P.originalBucket .remainder 0 3).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=213 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (213:ℕ)≠0),dite_eq_right none]
    rfl
  have at243 : packedPoint P rfl table 243=((P.originalBucket .largeOrder 0 4).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=243 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (243:ℕ)≠0),dite_eq_right none]
    rfl
  have at237 : packedPoint P rfl table 237=((P.originalBucket .highPole 0 4).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=237 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (237:ℕ)≠0),dite_eq_right none]
    rfl
  have at231 : packedPoint P rfl table 231=((P.originalBucket .remainder 0 4).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=231 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (231:ℕ)≠0),dite_eq_right none]
    rfl
  have at261 : packedPoint P rfl table 261=((P.originalBucket .largeOrder 0 5).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=261 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (261:ℕ)≠0),dite_eq_right none]
    rfl
  have at255 : packedPoint P rfl table 255=((P.originalBucket .highPole 0 5).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=255 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (255:ℕ)≠0),dite_eq_right none]
    rfl
  have at249 : packedPoint P rfl table 249=((P.originalBucket .remainder 0 5).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=249 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (249:ℕ)≠0),dite_eq_right none]
    rfl
  have at279 : packedPoint P rfl table 279=((P.originalBucket .largeOrder 0 6).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=279 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (279:ℕ)≠0),dite_eq_right none]
    rfl
  have at273 : packedPoint P rfl table 273=((P.originalBucket .highPole 0 6).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=273 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (273:ℕ)≠0),dite_eq_right none]
    rfl
  have at267 : packedPoint P rfl table 267=((P.originalBucket .remainder 0 6).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=267 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (267:ℕ)≠0),dite_eq_right none]
    rfl
  have at368 : packedPoint P rfl table 368=((P.originalBucket .largeOrder 1 1).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=368 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (368:ℕ)≠0),dite_eq_right none]
    rfl
  have at362 : packedPoint P rfl table 362=((P.originalBucket .highPole 1 1).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=362 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (362:ℕ)≠0),dite_eq_right none]
    rfl
  have at356 : packedPoint P rfl table 356=((P.originalBucket .remainder 1 1).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=356 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (356:ℕ)≠0),dite_eq_right none]
    rfl
  have at386 : packedPoint P rfl table 386=((P.originalBucket .largeOrder 1 2).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=386 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (386:ℕ)≠0),dite_eq_right none]
    rfl
  have at380 : packedPoint P rfl table 380=((P.originalBucket .highPole 1 2).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=380 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (380:ℕ)≠0),dite_eq_right none]
    rfl
  have at374 : packedPoint P rfl table 374=((P.originalBucket .remainder 1 2).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=374 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (374:ℕ)≠0),dite_eq_right none]
    rfl
  have at350 : packedPoint P rfl table 350=((P.originalBucket .largeOrder 1 0).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=350 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (350:ℕ)≠0),dite_eq_right none]
    rfl
  have at344 : packedPoint P rfl table 344=((P.originalBucket .highPole 1 0).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=344 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (344:ℕ)≠0),dite_eq_right none]
    rfl
  have at338 : packedPoint P rfl table 338=((P.originalBucket .remainder 1 0).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=338 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (338:ℕ)≠0),dite_eq_right none]
    rfl
  have at404 : packedPoint P rfl table 404=((P.originalBucket .largeOrder 1 3).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=404 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (404:ℕ)≠0),dite_eq_right none]
    rfl
  have at398 : packedPoint P rfl table 398=((P.originalBucket .highPole 1 3).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=398 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (398:ℕ)≠0),dite_eq_right none]
    rfl
  have at392 : packedPoint P rfl table 392=((P.originalBucket .remainder 1 3).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=392 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (392:ℕ)≠0),dite_eq_right none]
    rfl
  have at422 : packedPoint P rfl table 422=((P.originalBucket .largeOrder 1 4).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=422 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (422:ℕ)≠0),dite_eq_right none]
    rfl
  have at416 : packedPoint P rfl table 416=((P.originalBucket .highPole 1 4).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=416 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (416:ℕ)≠0),dite_eq_right none]
    rfl
  have at410 : packedPoint P rfl table 410=((P.originalBucket .remainder 1 4).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=410 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (410:ℕ)≠0),dite_eq_right none]
    rfl
  have at440 : packedPoint P rfl table 440=((P.originalBucket .largeOrder 1 5).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=440 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (440:ℕ)≠0),dite_eq_right none]
    rfl
  have at434 : packedPoint P rfl table 434=((P.originalBucket .highPole 1 5).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=434 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (434:ℕ)≠0),dite_eq_right none]
    rfl
  have at428 : packedPoint P rfl table 428=((P.originalBucket .remainder 1 5).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=428 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (428:ℕ)≠0),dite_eq_right none]
    rfl
  have at458 : packedPoint P rfl table 458=((P.originalBucket .largeOrder 1 6).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=458 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (458:ℕ)≠0),dite_eq_right none]
    rfl
  have at452 : packedPoint P rfl table 452=((P.originalBucket .highPole 1 6).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=452 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (452:ℕ)≠0),dite_eq_right none]
    rfl
  have at446 : packedPoint P rfl table 446=((P.originalBucket .remainder 1 6).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=446 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (446:ℕ)≠0),dite_eq_right none]
    rfl
  have at56 : packedPoint P rfl table 56=((P.exteriorBucket .largeOrder 0).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=56 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (56:ℕ)≠0),dite_eq_right none]
    rfl
  have at74 : packedPoint P rfl table 74=((P.exteriorBucket .largeOrder 1).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=74 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (74:ℕ)≠0),dite_eq_right none]
    rfl
  have at92 : packedPoint P rfl table 92=((P.exteriorBucket .largeOrder 2).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=92 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (92:ℕ)≠0),dite_eq_right none]
    rfl
  have at50 : packedPoint P rfl table 50=((P.exteriorBucket .highPole 0).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=50 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (50:ℕ)≠0),dite_eq_right none]
    rfl
  have at68 : packedPoint P rfl table 68=((P.exteriorBucket .highPole 1).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=68 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (68:ℕ)≠0),dite_eq_right none]
    rfl
  have at86 : packedPoint P rfl table 86=((P.exteriorBucket .highPole 2).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=86 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (86:ℕ)≠0),dite_eq_right none]
    rfl
  have at44 : packedPoint P rfl table 44=((P.exteriorBucket .remainder 0).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=44 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (44:ℕ)≠0),dite_eq_right none]
    rfl
  have at62 : packedPoint P rfl table 62=((P.exteriorBucket .remainder 1).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=62 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (62:ℕ)≠0),dite_eq_right none]
    rfl
  have at80 : packedPoint P rfl table 80=((P.exteriorBucket .remainder 2).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=80 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (80:ℕ)≠0),dite_eq_right none]
    rfl
  have at543 : packedPoint P rfl table 543=((P.originalBucket .largeOrder 2 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=543 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (543:ℕ)≠0),dite_eq_right none]
    rfl
  have at537 : packedPoint P rfl table 537=((P.originalBucket .highPole 2 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=537 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (537:ℕ)≠0),dite_eq_right none]
    rfl
  have at531 : packedPoint P rfl table 531=((P.originalBucket .remainder 2 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=531 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (531:ℕ)≠0),dite_eq_right none]
    rfl
  have at561 : packedPoint P rfl table 561=((P.originalBucket .largeOrder 2 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=561 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (561:ℕ)≠0),dite_eq_right none]
    rfl
  have at555 : packedPoint P rfl table 555=((P.originalBucket .highPole 2 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=555 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (555:ℕ)≠0),dite_eq_right none]
    rfl
  have at549 : packedPoint P rfl table 549=((P.originalBucket .remainder 2 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=549 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (549:ℕ)≠0),dite_eq_right none]
    rfl
  have at579 : packedPoint P rfl table 579=((P.originalBucket .largeOrder 2 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=579 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (579:ℕ)≠0),dite_eq_right none]
    rfl
  have at573 : packedPoint P rfl table 573=((P.originalBucket .highPole 2 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=573 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (573:ℕ)≠0),dite_eq_right none]
    rfl
  have at567 : packedPoint P rfl table 567=((P.originalBucket .remainder 2 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=567 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (567:ℕ)≠0),dite_eq_right none]
    rfl
  have at597 : packedPoint P rfl table 597=((P.originalBucket .largeOrder 2 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=597 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (597:ℕ)≠0),dite_eq_right none]
    rfl
  have at591 : packedPoint P rfl table 591=((P.originalBucket .highPole 2 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=591 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (591:ℕ)≠0),dite_eq_right none]
    rfl
  have at585 : packedPoint P rfl table 585=((P.originalBucket .remainder 2 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=585 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (585:ℕ)≠0),dite_eq_right none]
    rfl
  have at615 : packedPoint P rfl table 615=((P.originalBucket .largeOrder 2 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=615 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (615:ℕ)≠0),dite_eq_right none]
    rfl
  have at609 : packedPoint P rfl table 609=((P.originalBucket .highPole 2 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=609 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (609:ℕ)≠0),dite_eq_right none]
    rfl
  have at603 : packedPoint P rfl table 603=((P.originalBucket .remainder 2 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=603 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (603:ℕ)≠0),dite_eq_right none]
    rfl
  have at633 : packedPoint P rfl table 633=((P.originalBucket .largeOrder 2 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=633 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (633:ℕ)≠0),dite_eq_right none]
    rfl
  have at627 : packedPoint P rfl table 627=((P.originalBucket .highPole 2 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=627 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (627:ℕ)≠0),dite_eq_right none]
    rfl
  have at621 : packedPoint P rfl table 621=((P.originalBucket .remainder 2 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=621 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (621:ℕ)≠0),dite_eq_right none]
    rfl
  have at525 : packedPoint P rfl table 525=((P.originalBucket .largeOrder 2 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=525 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (525:ℕ)≠0),dite_eq_right none]
    rfl
  have at519 : packedPoint P rfl table 519=((P.originalBucket .highPole 2 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=519 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (519:ℕ)≠0),dite_eq_right none]
    rfl
  have at513 : packedPoint P rfl table 513=((P.originalBucket .remainder 2 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=513 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (513:ℕ)≠0),dite_eq_right none]
    rfl
  have at186 : packedPoint P rfl table 186=((P.originalBucket .largeOrder 0 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=186 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (186:ℕ)≠0),dite_eq_right none]
    rfl
  have at180 : packedPoint P rfl table 180=((P.originalBucket .highPole 0 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=180 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (180:ℕ)≠0),dite_eq_right none]
    rfl
  have at174 : packedPoint P rfl table 174=((P.originalBucket .remainder 0 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=174 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (174:ℕ)≠0),dite_eq_right none]
    rfl
  have at204 : packedPoint P rfl table 204=((P.originalBucket .largeOrder 0 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=204 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (204:ℕ)≠0),dite_eq_right none]
    rfl
  have at198 : packedPoint P rfl table 198=((P.originalBucket .highPole 0 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=198 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (198:ℕ)≠0),dite_eq_right none]
    rfl
  have at192 : packedPoint P rfl table 192=((P.originalBucket .remainder 0 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=192 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (192:ℕ)≠0),dite_eq_right none]
    rfl
  have at168 : packedPoint P rfl table 168=((P.originalBucket .largeOrder 0 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=168 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (168:ℕ)≠0),dite_eq_right none]
    rfl
  have at162 : packedPoint P rfl table 162=((P.originalBucket .highPole 0 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=162 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (162:ℕ)≠0),dite_eq_right none]
    rfl
  have at156 : packedPoint P rfl table 156=((P.originalBucket .remainder 0 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=156 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (156:ℕ)≠0),dite_eq_right none]
    rfl
  have at222 : packedPoint P rfl table 222=((P.originalBucket .largeOrder 0 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=222 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (222:ℕ)≠0),dite_eq_right none]
    rfl
  have at216 : packedPoint P rfl table 216=((P.originalBucket .highPole 0 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=216 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (216:ℕ)≠0),dite_eq_right none]
    rfl
  have at210 : packedPoint P rfl table 210=((P.originalBucket .remainder 0 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=210 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (210:ℕ)≠0),dite_eq_right none]
    rfl
  have at240 : packedPoint P rfl table 240=((P.originalBucket .largeOrder 0 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=240 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (240:ℕ)≠0),dite_eq_right none]
    rfl
  have at234 : packedPoint P rfl table 234=((P.originalBucket .highPole 0 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=234 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (234:ℕ)≠0),dite_eq_right none]
    rfl
  have at228 : packedPoint P rfl table 228=((P.originalBucket .remainder 0 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=228 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (228:ℕ)≠0),dite_eq_right none]
    rfl
  have at258 : packedPoint P rfl table 258=((P.originalBucket .largeOrder 0 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=258 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (258:ℕ)≠0),dite_eq_right none]
    rfl
  have at252 : packedPoint P rfl table 252=((P.originalBucket .highPole 0 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=252 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (252:ℕ)≠0),dite_eq_right none]
    rfl
  have at246 : packedPoint P rfl table 246=((P.originalBucket .remainder 0 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=246 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (246:ℕ)≠0),dite_eq_right none]
    rfl
  have at276 : packedPoint P rfl table 276=((P.originalBucket .largeOrder 0 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=276 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (276:ℕ)≠0),dite_eq_right none]
    rfl
  have at270 : packedPoint P rfl table 270=((P.originalBucket .highPole 0 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=270 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (270:ℕ)≠0),dite_eq_right none]
    rfl
  have at264 : packedPoint P rfl table 264=((P.originalBucket .remainder 0 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=264 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (264:ℕ)≠0),dite_eq_right none]
    rfl
  have at365 : packedPoint P rfl table 365=((P.originalBucket .largeOrder 1 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=365 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (365:ℕ)≠0),dite_eq_right none]
    rfl
  have at359 : packedPoint P rfl table 359=((P.originalBucket .highPole 1 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=359 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (359:ℕ)≠0),dite_eq_right none]
    rfl
  have at353 : packedPoint P rfl table 353=((P.originalBucket .remainder 1 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=353 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (353:ℕ)≠0),dite_eq_right none]
    rfl
  have at383 : packedPoint P rfl table 383=((P.originalBucket .largeOrder 1 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=383 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (383:ℕ)≠0),dite_eq_right none]
    rfl
  have at377 : packedPoint P rfl table 377=((P.originalBucket .highPole 1 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=377 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (377:ℕ)≠0),dite_eq_right none]
    rfl
  have at371 : packedPoint P rfl table 371=((P.originalBucket .remainder 1 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=371 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (371:ℕ)≠0),dite_eq_right none]
    rfl
  have at347 : packedPoint P rfl table 347=((P.originalBucket .largeOrder 1 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=347 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (347:ℕ)≠0),dite_eq_right none]
    rfl
  have at341 : packedPoint P rfl table 341=((P.originalBucket .highPole 1 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=341 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (341:ℕ)≠0),dite_eq_right none]
    rfl
  have at335 : packedPoint P rfl table 335=((P.originalBucket .remainder 1 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=335 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (335:ℕ)≠0),dite_eq_right none]
    rfl
  have at401 : packedPoint P rfl table 401=((P.originalBucket .largeOrder 1 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=401 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (401:ℕ)≠0),dite_eq_right none]
    rfl
  have at395 : packedPoint P rfl table 395=((P.originalBucket .highPole 1 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=395 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (395:ℕ)≠0),dite_eq_right none]
    rfl
  have at389 : packedPoint P rfl table 389=((P.originalBucket .remainder 1 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=389 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (389:ℕ)≠0),dite_eq_right none]
    rfl
  have at419 : packedPoint P rfl table 419=((P.originalBucket .largeOrder 1 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=419 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (419:ℕ)≠0),dite_eq_right none]
    rfl
  have at413 : packedPoint P rfl table 413=((P.originalBucket .highPole 1 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=413 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (413:ℕ)≠0),dite_eq_right none]
    rfl
  have at407 : packedPoint P rfl table 407=((P.originalBucket .remainder 1 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=407 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (407:ℕ)≠0),dite_eq_right none]
    rfl
  have at437 : packedPoint P rfl table 437=((P.originalBucket .largeOrder 1 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=437 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (437:ℕ)≠0),dite_eq_right none]
    rfl
  have at431 : packedPoint P rfl table 431=((P.originalBucket .highPole 1 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=431 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (431:ℕ)≠0),dite_eq_right none]
    rfl
  have at425 : packedPoint P rfl table 425=((P.originalBucket .remainder 1 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=425 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (425:ℕ)≠0),dite_eq_right none]
    rfl
  have at455 : packedPoint P rfl table 455=((P.originalBucket .largeOrder 1 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=455 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (455:ℕ)≠0),dite_eq_right none]
    rfl
  have at449 : packedPoint P rfl table 449=((P.originalBucket .highPole 1 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=449 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (449:ℕ)≠0),dite_eq_right none]
    rfl
  have at443 : packedPoint P rfl table 443=((P.originalBucket .remainder 1 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=443 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (443:ℕ)≠0),dite_eq_right none]
    rfl
  have at6 : packedPoint P rfl table 6=P.scalar 6 := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=6 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (6:ℕ)≠0),dite_eq_right none]
    rfl
  have at545 : packedPoint P rfl table 545=((P.originalBucket .largeOrder 2 1).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=545 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (545:ℕ)≠0),dite_eq_right none]
    rfl
  have at539 : packedPoint P rfl table 539=((P.originalBucket .highPole 2 1).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=539 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (539:ℕ)≠0),dite_eq_right none]
    rfl
  have at533 : packedPoint P rfl table 533=((P.originalBucket .remainder 2 1).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=533 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (533:ℕ)≠0),dite_eq_right none]
    rfl
  have at563 : packedPoint P rfl table 563=((P.originalBucket .largeOrder 2 2).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=563 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (563:ℕ)≠0),dite_eq_right none]
    rfl
  have at557 : packedPoint P rfl table 557=((P.originalBucket .highPole 2 2).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=557 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (557:ℕ)≠0),dite_eq_right none]
    rfl
  have at551 : packedPoint P rfl table 551=((P.originalBucket .remainder 2 2).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=551 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (551:ℕ)≠0),dite_eq_right none]
    rfl
  have at581 : packedPoint P rfl table 581=((P.originalBucket .largeOrder 2 3).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=581 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (581:ℕ)≠0),dite_eq_right none]
    rfl
  have at575 : packedPoint P rfl table 575=((P.originalBucket .highPole 2 3).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=575 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (575:ℕ)≠0),dite_eq_right none]
    rfl
  have at569 : packedPoint P rfl table 569=((P.originalBucket .remainder 2 3).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=569 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (569:ℕ)≠0),dite_eq_right none]
    rfl
  have at599 : packedPoint P rfl table 599=((P.originalBucket .largeOrder 2 4).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=599 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (599:ℕ)≠0),dite_eq_right none]
    rfl
  have at593 : packedPoint P rfl table 593=((P.originalBucket .highPole 2 4).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=593 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (593:ℕ)≠0),dite_eq_right none]
    rfl
  have at587 : packedPoint P rfl table 587=((P.originalBucket .remainder 2 4).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=587 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (587:ℕ)≠0),dite_eq_right none]
    rfl
  have at617 : packedPoint P rfl table 617=((P.originalBucket .largeOrder 2 5).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=617 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (617:ℕ)≠0),dite_eq_right none]
    rfl
  have at611 : packedPoint P rfl table 611=((P.originalBucket .highPole 2 5).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=611 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (611:ℕ)≠0),dite_eq_right none]
    rfl
  have at605 : packedPoint P rfl table 605=((P.originalBucket .remainder 2 5).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=605 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (605:ℕ)≠0),dite_eq_right none]
    rfl
  have at635 : packedPoint P rfl table 635=((P.originalBucket .largeOrder 2 6).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=635 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (635:ℕ)≠0),dite_eq_right none]
    rfl
  have at629 : packedPoint P rfl table 629=((P.originalBucket .highPole 2 6).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=629 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (629:ℕ)≠0),dite_eq_right none]
    rfl
  have at623 : packedPoint P rfl table 623=((P.originalBucket .remainder 2 6).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=623 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (623:ℕ)≠0),dite_eq_right none]
    rfl
  have at527 : packedPoint P rfl table 527=((P.originalBucket .largeOrder 2 0).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=527 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (527:ℕ)≠0),dite_eq_right none]
    rfl
  have at521 : packedPoint P rfl table 521=((P.originalBucket .highPole 2 0).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=521 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (521:ℕ)≠0),dite_eq_right none]
    rfl
  have at515 : packedPoint P rfl table 515=((P.originalBucket .remainder 2 0).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=515 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (515:ℕ)≠0),dite_eq_right none]
    rfl
  have at188 : packedPoint P rfl table 188=((P.originalBucket .largeOrder 0 1).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=188 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (188:ℕ)≠0),dite_eq_right none]
    rfl
  have at182 : packedPoint P rfl table 182=((P.originalBucket .highPole 0 1).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=182 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (182:ℕ)≠0),dite_eq_right none]
    rfl
  have at176 : packedPoint P rfl table 176=((P.originalBucket .remainder 0 1).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=176 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (176:ℕ)≠0),dite_eq_right none]
    rfl
  have at206 : packedPoint P rfl table 206=((P.originalBucket .largeOrder 0 2).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=206 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (206:ℕ)≠0),dite_eq_right none]
    rfl
  have at200 : packedPoint P rfl table 200=((P.originalBucket .highPole 0 2).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=200 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (200:ℕ)≠0),dite_eq_right none]
    rfl
  have at194 : packedPoint P rfl table 194=((P.originalBucket .remainder 0 2).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=194 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (194:ℕ)≠0),dite_eq_right none]
    rfl
  have at170 : packedPoint P rfl table 170=((P.originalBucket .largeOrder 0 0).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=170 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (170:ℕ)≠0),dite_eq_right none]
    rfl
  have at164 : packedPoint P rfl table 164=((P.originalBucket .highPole 0 0).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=164 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (164:ℕ)≠0),dite_eq_right none]
    rfl
  have at158 : packedPoint P rfl table 158=((P.originalBucket .remainder 0 0).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=158 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (158:ℕ)≠0),dite_eq_right none]
    rfl
  have at224 : packedPoint P rfl table 224=((P.originalBucket .largeOrder 0 3).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=224 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (224:ℕ)≠0),dite_eq_right none]
    rfl
  have at218 : packedPoint P rfl table 218=((P.originalBucket .highPole 0 3).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=218 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (218:ℕ)≠0),dite_eq_right none]
    rfl
  have at212 : packedPoint P rfl table 212=((P.originalBucket .remainder 0 3).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=212 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (212:ℕ)≠0),dite_eq_right none]
    rfl
  have at242 : packedPoint P rfl table 242=((P.originalBucket .largeOrder 0 4).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=242 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (242:ℕ)≠0),dite_eq_right none]
    rfl
  have at236 : packedPoint P rfl table 236=((P.originalBucket .highPole 0 4).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=236 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (236:ℕ)≠0),dite_eq_right none]
    rfl
  have at230 : packedPoint P rfl table 230=((P.originalBucket .remainder 0 4).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=230 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (230:ℕ)≠0),dite_eq_right none]
    rfl
  have at260 : packedPoint P rfl table 260=((P.originalBucket .largeOrder 0 5).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=260 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (260:ℕ)≠0),dite_eq_right none]
    rfl
  have at254 : packedPoint P rfl table 254=((P.originalBucket .highPole 0 5).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=254 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (254:ℕ)≠0),dite_eq_right none]
    rfl
  have at248 : packedPoint P rfl table 248=((P.originalBucket .remainder 0 5).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=248 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (248:ℕ)≠0),dite_eq_right none]
    rfl
  have at278 : packedPoint P rfl table 278=((P.originalBucket .largeOrder 0 6).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=278 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (278:ℕ)≠0),dite_eq_right none]
    rfl
  have at272 : packedPoint P rfl table 272=((P.originalBucket .highPole 0 6).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=272 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (272:ℕ)≠0),dite_eq_right none]
    rfl
  have at266 : packedPoint P rfl table 266=((P.originalBucket .remainder 0 6).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=266 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (266:ℕ)≠0),dite_eq_right none]
    rfl
  have at367 : packedPoint P rfl table 367=((P.originalBucket .largeOrder 1 1).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=367 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (367:ℕ)≠0),dite_eq_right none]
    rfl
  have at361 : packedPoint P rfl table 361=((P.originalBucket .highPole 1 1).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=361 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (361:ℕ)≠0),dite_eq_right none]
    rfl
  have at355 : packedPoint P rfl table 355=((P.originalBucket .remainder 1 1).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=355 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (355:ℕ)≠0),dite_eq_right none]
    rfl
  have at385 : packedPoint P rfl table 385=((P.originalBucket .largeOrder 1 2).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=385 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (385:ℕ)≠0),dite_eq_right none]
    rfl
  have at379 : packedPoint P rfl table 379=((P.originalBucket .highPole 1 2).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=379 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (379:ℕ)≠0),dite_eq_right none]
    rfl
  have at373 : packedPoint P rfl table 373=((P.originalBucket .remainder 1 2).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=373 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (373:ℕ)≠0),dite_eq_right none]
    rfl
  have at349 : packedPoint P rfl table 349=((P.originalBucket .largeOrder 1 0).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=349 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (349:ℕ)≠0),dite_eq_right none]
    rfl
  have at343 : packedPoint P rfl table 343=((P.originalBucket .highPole 1 0).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=343 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (343:ℕ)≠0),dite_eq_right none]
    rfl
  have at337 : packedPoint P rfl table 337=((P.originalBucket .remainder 1 0).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=337 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (337:ℕ)≠0),dite_eq_right none]
    rfl
  have at403 : packedPoint P rfl table 403=((P.originalBucket .largeOrder 1 3).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=403 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (403:ℕ)≠0),dite_eq_right none]
    rfl
  have at397 : packedPoint P rfl table 397=((P.originalBucket .highPole 1 3).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=397 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (397:ℕ)≠0),dite_eq_right none]
    rfl
  have at391 : packedPoint P rfl table 391=((P.originalBucket .remainder 1 3).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=391 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (391:ℕ)≠0),dite_eq_right none]
    rfl
  have at421 : packedPoint P rfl table 421=((P.originalBucket .largeOrder 1 4).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=421 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (421:ℕ)≠0),dite_eq_right none]
    rfl
  have at415 : packedPoint P rfl table 415=((P.originalBucket .highPole 1 4).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=415 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (415:ℕ)≠0),dite_eq_right none]
    rfl
  have at409 : packedPoint P rfl table 409=((P.originalBucket .remainder 1 4).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=409 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (409:ℕ)≠0),dite_eq_right none]
    rfl
  have at439 : packedPoint P rfl table 439=((P.originalBucket .largeOrder 1 5).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=439 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (439:ℕ)≠0),dite_eq_right none]
    rfl
  have at433 : packedPoint P rfl table 433=((P.originalBucket .highPole 1 5).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=433 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (433:ℕ)≠0),dite_eq_right none]
    rfl
  have at427 : packedPoint P rfl table 427=((P.originalBucket .remainder 1 5).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=427 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (427:ℕ)≠0),dite_eq_right none]
    rfl
  have at457 : packedPoint P rfl table 457=((P.originalBucket .largeOrder 1 6).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=457 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (457:ℕ)≠0),dite_eq_right none]
    rfl
  have at451 : packedPoint P rfl table 451=((P.originalBucket .highPole 1 6).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=451 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (451:ℕ)≠0),dite_eq_right none]
    rfl
  have at445 : packedPoint P rfl table 445=((P.originalBucket .remainder 1 6).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=445 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (445:ℕ)≠0),dite_eq_right none]
    rfl
  have at55 : packedPoint P rfl table 55=((P.exteriorBucket .largeOrder 0).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=55 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (55:ℕ)≠0),dite_eq_right none]
    rfl
  have at73 : packedPoint P rfl table 73=((P.exteriorBucket .largeOrder 1).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=73 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (73:ℕ)≠0),dite_eq_right none]
    rfl
  have at91 : packedPoint P rfl table 91=((P.exteriorBucket .largeOrder 2).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=91 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (91:ℕ)≠0),dite_eq_right none]
    rfl
  have at49 : packedPoint P rfl table 49=((P.exteriorBucket .highPole 0).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=49 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (49:ℕ)≠0),dite_eq_right none]
    rfl
  have at67 : packedPoint P rfl table 67=((P.exteriorBucket .highPole 1).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=67 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (67:ℕ)≠0),dite_eq_right none]
    rfl
  have at85 : packedPoint P rfl table 85=((P.exteriorBucket .highPole 2).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=85 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (85:ℕ)≠0),dite_eq_right none]
    rfl
  have at43 : packedPoint P rfl table 43=((P.exteriorBucket .remainder 0).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=43 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (43:ℕ)≠0),dite_eq_right none]
    rfl
  have at61 : packedPoint P rfl table 61=((P.exteriorBucket .remainder 1).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=61 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (61:ℕ)≠0),dite_eq_right none]
    rfl
  have at79 : packedPoint P rfl table 79=((P.exteriorBucket .remainder 2).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=79 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (79:ℕ)≠0),dite_eq_right none]
    rfl
  simp only [at489,at490,at499,at500,at501,at502,at503,at504,at506,at507,at491,at509,at510,at511,at512,at492,at493,at494,at495,at496,at497,at498,at131,at132,at141,at142,at143,at144,at145,at146,at148,at133,at151,at134,at135,at136,at137,at138,at139,at140,at308,at309,at318,at319,at320,at321,at322,at323,at324,at325,at326,at310,at328,at329,at331,at332,at333,at334,at311,at312,at313,at314,at315,at316,at317,at14,at15,at24,at25,at26,at27,at28,at29,at30,at31,at32,at33,at16,at34,at35,at40,at17,at18,at19,at20,at21,at22,at23,at546,at540,at534,at564,at558,at552,at582,at576,at570,at600,at594,at588,at618,at612,at606,at636,at630,at624,at528,at522,at516,at189,at183,at177,at207,at201,at195,at171,at165,at159,at225,at219,at213,at243,at237,at231,at261,at255,at249,at279,at273,at267,at368,at362,at356,at386,at380,at374,at350,at344,at338,at404,at398,at392,at422,at416,at410,at440,at434,at428,at458,at452,at446,at56,at74,at92,at50,at68,at86,at44,at62,at80,at543,at537,at531,at561,at555,at549,at579,at573,at567,at597,at591,at585,at615,at609,at603,at633,at627,at621,at525,at519,at513,at186,at180,at174,at204,at198,at192,at168,at162,at156,at222,at216,at210,at240,at234,at228,at258,at252,at246,at276,at270,at264,at365,at359,at353,at383,at377,at371,at347,at341,at335,at401,at395,at389,at419,at413,at407,at437,at431,at425,at455,at449,at443,at6,at545,at539,at533,at563,at557,at551,at581,at575,at569,at599,at593,at587,at617,at611,at605,at635,at629,at623,at527,at521,at515,at188,at182,at176,at206,at200,at194,at170,at164,at158,at224,at218,at212,at242,at236,at230,at260,at254,at248,at278,at272,at266,at367,at361,at355,at385,at379,at373,at349,at343,at337,at403,at397,at391,at421,at415,at409,at439,at433,at427,at457,at451,at445,at55,at73,at91,at49,at67,at85,at43,at61,at79]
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
  try simp only [sum_fin3,sum_fin7,sum_fin32,sum_fin66,finiteSum24,finiteSum25,finiteSum27] at budget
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
  try rw [asNumeral32_29] at budget
  try rw [asNumeral66_29] at budget
  try rw [asNumeral32_28] at budget
  try rw [asNumeral66_28] at budget
  try rw [asNumeral32_27] at budget
  try rw [asNumeral66_27] at budget
  try rw [asNumeral27_26] at budget
  try rw [asNumeral32_26] at budget
  try rw [asNumeral66_26] at budget
  try rw [asNumeral27_25] at budget
  try rw [asNumeral32_25] at budget
  try rw [asNumeral66_25] at budget
  try rw [asNumeral25_24] at budget
  try rw [asNumeral27_24] at budget
  try rw [asNumeral32_24] at budget
  try rw [asNumeral66_24] at budget
  try rw [asNumeral24_23] at budget
  try rw [asNumeral25_23] at budget
  try rw [asNumeral27_23] at budget
  try rw [asNumeral32_23] at budget
  try rw [asNumeral66_23] at budget
  try rw [asNumeral24_22] at budget
  try rw [asNumeral25_22] at budget
  try rw [asNumeral27_22] at budget
  try rw [asNumeral32_22] at budget
  try rw [asNumeral66_22] at budget
  try rw [asNumeral24_21] at budget
  try rw [asNumeral25_21] at budget
  try rw [asNumeral27_21] at budget
  try rw [asNumeral32_21] at budget
  try rw [asNumeral66_21] at budget
  try rw [asNumeral24_20] at budget
  try rw [asNumeral25_20] at budget
  try rw [asNumeral27_20] at budget
  try rw [asNumeral32_20] at budget
  try rw [asNumeral66_20] at budget
  try rw [asNumeral24_19] at budget
  try rw [asNumeral25_19] at budget
  try rw [asNumeral27_19] at budget
  try rw [asNumeral32_19] at budget
  try rw [asNumeral66_19] at budget
  try rw [asNumeral24_18] at budget
  try rw [asNumeral25_18] at budget
  try rw [asNumeral27_18] at budget
  try rw [asNumeral32_18] at budget
  try rw [asNumeral66_18] at budget
  try rw [asNumeral24_17] at budget
  try rw [asNumeral25_17] at budget
  try rw [asNumeral27_17] at budget
  try rw [asNumeral32_17] at budget
  try rw [asNumeral66_17] at budget
  try rw [asNumeral24_16] at budget
  try rw [asNumeral25_16] at budget
  try rw [asNumeral27_16] at budget
  try rw [asNumeral32_16] at budget
  try rw [asNumeral66_16] at budget
  try rw [asNumeral24_15] at budget
  try rw [asNumeral25_15] at budget
  try rw [asNumeral27_15] at budget
  try rw [asNumeral32_15] at budget
  try rw [asNumeral66_15] at budget
  try rw [asNumeral24_14] at budget
  try rw [asNumeral25_14] at budget
  try rw [asNumeral27_14] at budget
  try rw [asNumeral32_14] at budget
  try rw [asNumeral66_14] at budget
  try rw [asNumeral24_13] at budget
  try rw [asNumeral25_13] at budget
  try rw [asNumeral27_13] at budget
  try rw [asNumeral32_13] at budget
  try rw [asNumeral66_13] at budget
  try rw [asNumeral24_12] at budget
  try rw [asNumeral25_12] at budget
  try rw [asNumeral27_12] at budget
  try rw [asNumeral32_12] at budget
  try rw [asNumeral66_12] at budget
  try rw [asNumeral24_11] at budget
  try rw [asNumeral25_11] at budget
  try rw [asNumeral27_11] at budget
  try rw [asNumeral32_11] at budget
  try rw [asNumeral66_11] at budget
  try rw [asNumeral24_10] at budget
  try rw [asNumeral25_10] at budget
  try rw [asNumeral27_10] at budget
  try rw [asNumeral32_10] at budget
  try rw [asNumeral66_10] at budget
  try rw [asNumeral24_9] at budget
  try rw [asNumeral25_9] at budget
  try rw [asNumeral27_9] at budget
  try rw [asNumeral32_9] at budget
  try rw [asNumeral66_9] at budget
  try rw [asNumeral24_8] at budget
  try rw [asNumeral25_8] at budget
  try rw [asNumeral27_8] at budget
  try rw [asNumeral32_8] at budget
  try rw [asNumeral66_8] at budget
  try rw [asNumeral24_7] at budget
  try rw [asNumeral25_7] at budget
  try rw [asNumeral27_7] at budget
  try rw [asNumeral32_7] at budget
  try rw [asNumeral66_7] at budget
  try rw [asNumeral7_6] at budget
  try rw [asNumeral24_6] at budget
  try rw [asNumeral25_6] at budget
  try rw [asNumeral27_6] at budget
  try rw [asNumeral32_6] at budget
  try rw [asNumeral66_6] at budget
  try rw [asNumeral7_5] at budget
  try rw [asNumeral24_5] at budget
  try rw [asNumeral25_5] at budget
  try rw [asNumeral27_5] at budget
  try rw [asNumeral32_5] at budget
  try rw [asNumeral66_5] at budget
  try rw [asNumeral7_4] at budget
  try rw [asNumeral24_4] at budget
  try rw [asNumeral25_4] at budget
  try rw [asNumeral27_4] at budget
  try rw [asNumeral32_4] at budget
  try rw [asNumeral66_4] at budget
  try rw [asNumeral7_3] at budget
  try rw [asNumeral24_3] at budget
  try rw [asNumeral25_3] at budget
  try rw [asNumeral27_3] at budget
  try rw [asNumeral32_3] at budget
  try rw [asNumeral66_3] at budget
  try rw [asNumeral3_2] at budget
  try rw [asNumeral7_2] at budget
  try rw [asNumeral24_2] at budget
  try rw [asNumeral25_2] at budget
  try rw [asNumeral27_2] at budget
  try rw [asNumeral32_2] at budget
  try rw [asNumeral66_2] at budget
  try rw [asNumeral3_1] at budget
  try rw [asNumeral7_1] at budget
  try rw [asNumeral24_1] at budget
  try rw [asNumeral25_1] at budget
  try rw [asNumeral27_1] at budget
  try rw [asNumeral32_1] at budget
  try rw [asNumeral66_1] at budget
  try simp only [knownExt0leading,knownExt0middle,knownExt0order,knownExt1leading,knownExt1middle,knownExt1order,knownExt2leading,knownExt2middle,knownExt2order,knownExt3leading,knownExt3middle,knownExt3order,knownExt4leading,knownExt4middle,knownExt4order,knownExt5leading,knownExt5middle,knownExt5order,knownExt6leading,knownExt6middle,knownExt6order,knownExt7leading,knownExt7middle,knownExt7order,knownExt8leading,knownExt8middle,knownExt8order,knownExt9leading,knownExt9middle,knownExt9order,knownExt10leading,knownExt10middle,knownExt10order,knownExt11leading,knownExt11middle,knownExt11order,knownExt12leading,knownExt12middle,knownExt12order,knownExt13leading,knownExt13middle,knownExt13order,knownExt14leading,knownExt14middle,knownExt14order,knownExt15leading,knownExt15middle,knownExt15order,knownExt16leading,knownExt16middle,knownExt16order,knownExt17leading,knownExt17middle,knownExt17order,knownExt18leading,knownExt18middle,knownExt18order,knownExt19leading,knownExt19middle,knownExt19order,knownExt20leading,knownExt20middle,knownExt20order,knownExt21leading,knownExt21middle,knownExt21order,knownExt22leading,knownExt22middle,knownExt22order,knownExt23leading,knownExt23middle,knownExt23order,knownExt24leading,knownExt24middle,knownExt24order,knownExt25leading,knownExt25middle,knownExt25order,knownExt26leading,knownExt26middle,knownExt26order,knownH0leading,knownH0middle,knownH0order,knownH1leading,knownH1middle,knownH1order,knownH2leading,knownH2middle,knownH2order,knownH3leading,knownH3middle,knownH3order,knownH4leading,knownH4middle,knownH4order,knownH5leading,knownH5middle,knownH5order,knownH6leading,knownH6middle,knownH6order,knownH7leading,knownH7middle,knownH7order,knownH8leading,knownH8middle,knownH8order,knownH9leading,knownH9middle,knownH9order,knownH10leading,knownH10middle,knownH10order,knownH11leading,knownH11middle,knownH11order,knownH12leading,knownH12middle,knownH12order,knownH13leading,knownH13middle,knownH13order,knownH14leading,knownH14middle,knownH14order,knownH15leading,knownH15middle,knownH15order,knownH16leading,knownH16middle,knownH16order,knownH17leading,knownH17middle,knownH17order,knownH18leading,knownH18middle,knownH18order,knownH19leading,knownH19middle,knownH19order,knownH20leading,knownH20middle,knownH20order,knownH21leading,knownH21middle,knownH21order,knownH22leading,knownH22middle,knownH22order,knownH23leading,knownH23middle,knownH23order,knownH24leading,knownH24middle,knownH24order,knownT0leading,knownT0middle,knownT0order,knownT1leading,knownT1middle,knownT1order,knownT2leading,knownT2middle,knownT2order,knownT3leading,knownT3middle,knownT3order,knownT4leading,knownT4middle,knownT4order,knownT5leading,knownT5middle,knownT5order,knownT6leading,knownT6middle,knownT6order,knownT7leading,knownT7middle,knownT7order,knownT8leading,knownT8middle,knownT8order,knownT9leading,knownT9middle,knownT9order,knownT10leading,knownT10middle,knownT10order,knownT11leading,knownT11middle,knownT11order,knownT12leading,knownT12middle,knownT12order,knownT13leading,knownT13middle,knownT13order,knownT14leading,knownT14middle,knownT14order,knownT15leading,knownT15middle,knownT15order,knownT16leading,knownT16middle,knownT16order,knownT17leading,knownT17middle,knownT17order,knownT18leading,knownT18middle,knownT18order,knownT19leading,knownT19middle,knownT19order,knownT20leading,knownT20middle,knownT20order,knownT21leading,knownT21middle,knownT21order,knownT22leading,knownT22middle,knownT22order,knownT23leading,knownT23middle,knownT23order,knownT24leading,knownT24middle,knownT24order,knownT25leading,knownT25middle,knownT25order,knownT26leading,knownT26middle,knownT26order,knownB0leading,knownB0middle,knownB0order,knownB1leading,knownB1middle,knownB1order,knownB2leading,knownB2middle,knownB2order,knownB3leading,knownB3middle,knownB3order,knownB4leading,knownB4middle,knownB4order,knownB5leading,knownB5middle,knownB5order,knownB6leading,knownB6middle,knownB6order,knownB7leading,knownB7middle,knownB7order,knownB8leading,knownB8middle,knownB8order,knownB9leading,knownB9middle,knownB9order,knownB10leading,knownB10middle,knownB10order,knownB11leading,knownB11middle,knownB11order,knownB12leading,knownB12middle,knownB12order,knownB13leading,knownB13middle,knownB13order,knownB14leading,knownB14middle,knownB14order,knownB15leading,knownB15middle,knownB15order,knownB16leading,knownB16middle,knownB16order,knownB17leading,knownB17middle,knownB17order,knownB18leading,knownB18middle,knownB18order,knownB19leading,knownB19middle,knownB19order,knownB20leading,knownB20middle,knownB20order,knownB21leading,knownB21middle,knownB21order,knownB22leading,knownB22middle,knownB22order,knownB23leading,knownB23middle,knownB23order] at budget
  try simp only [ordinalExt,ordinalH,ordinalT,ordinalB] at budget
  norm_num [AggregateWeights.measure,nodeShift,PositiveLedger.evenOrder,positiveRootBucketAt] at budget
  push_cast at budget
  linarith only [budget]
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint0

end Merged_BetaKernelPositiveModel0Wide111

-- merged module BetaKernelPositiveModel0Wide125
section Merged_BetaKernelPositiveModel0Wide125
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint0
open BetaKernelPositiveModel0Rows
open scoped Classical BigOperators
set_option maxHeartbeats 8500000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

private theorem semanticWide125 (x : ℕ→ℚ) (one : x 0=1) (h : (((x 489) + (x 490) + (x 491) + (x 492) + (x 493) + (x 494) + (x 495) + (x 496) + (x 497) + (x 498) + (x 499) + (x 500) + (x 501) + (x 502) + (x 503) + (x 504) + (x 505) + (x 506) + (x 507) + (x 508) + (x 509) + (x 510) + (x 511) + (x 512) + (x 513) + (x 519) + (x 525) + (x 531) + (x 537) + (x 543) + (x 549) + (x 555) + (x 561) + (x 567) + (x 573) + (x 579) + (x 585) + (x 591) + (x 597) + (x 603) + (x 609) + (x 615) + (x 621) + (x 627) + (x 633) + (x 639) + (x 640) + (x 641) + (x 642) + (x 643) + (x 644) + (x 645) + (x 646) + (x 647) + (x 648) + (x 649) + (x 650) + (x 651) + (x 652) + (x 653) + (x 654) + (x 655) + (x 656) + (x 657) + (x 658) + (x 659) + (x 660) + (x 664)) ≤ (x 665))) :
    positiveBeta0.Holds x 125 := by
  change r125.Holds x
  norm_num [r125,Row.Holds,Form.eval,one]
  linarith only [h]

theorem packedWide125 {v : Fin 4} (P : PackedInput v) (hm : v=0) (table : Fin 49→ℚ)
    (empty664 : P.scalar 664=0)
    (budget : (packedOriginalCost P 2:ℚ)≤P.scalar 665) : positiveBeta0.Holds (packedPoint P hm table) 125 := by
  subst v
  apply semanticWide125 (packedPoint P rfl table) (Table.overlay_zero Table.positiveBeta0.tableSlot table (packedBase P rfl))
  change (((packedPoint P rfl table 489) + (packedPoint P rfl table 490) + (packedPoint P rfl table 491) + (packedPoint P rfl table 492) + (packedPoint P rfl table 493) + (packedPoint P rfl table 494) + (packedPoint P rfl table 495) + (packedPoint P rfl table 496) + (packedPoint P rfl table 497) + (packedPoint P rfl table 498) + (packedPoint P rfl table 499) + (packedPoint P rfl table 500) + (packedPoint P rfl table 501) + (packedPoint P rfl table 502) + (packedPoint P rfl table 503) + (packedPoint P rfl table 504) + (packedPoint P rfl table 505) + (packedPoint P rfl table 506) + (packedPoint P rfl table 507) + (packedPoint P rfl table 508) + (packedPoint P rfl table 509) + (packedPoint P rfl table 510) + (packedPoint P rfl table 511) + (packedPoint P rfl table 512) + (packedPoint P rfl table 513) + (packedPoint P rfl table 519) + (packedPoint P rfl table 525) + (packedPoint P rfl table 531) + (packedPoint P rfl table 537) + (packedPoint P rfl table 543) + (packedPoint P rfl table 549) + (packedPoint P rfl table 555) + (packedPoint P rfl table 561) + (packedPoint P rfl table 567) + (packedPoint P rfl table 573) + (packedPoint P rfl table 579) + (packedPoint P rfl table 585) + (packedPoint P rfl table 591) + (packedPoint P rfl table 597) + (packedPoint P rfl table 603) + (packedPoint P rfl table 609) + (packedPoint P rfl table 615) + (packedPoint P rfl table 621) + (packedPoint P rfl table 627) + (packedPoint P rfl table 633) + (packedPoint P rfl table 639) + (packedPoint P rfl table 640) + (packedPoint P rfl table 641) + (packedPoint P rfl table 642) + (packedPoint P rfl table 643) + (packedPoint P rfl table 644) + (packedPoint P rfl table 645) + (packedPoint P rfl table 646) + (packedPoint P rfl table 647) + (packedPoint P rfl table 648) + (packedPoint P rfl table 649) + (packedPoint P rfl table 650) + (packedPoint P rfl table 651) + (packedPoint P rfl table 652) + (packedPoint P rfl table 653) + (packedPoint P rfl table 654) + (packedPoint P rfl table 655) + (packedPoint P rfl table 656) + (packedPoint P rfl table 657) + (packedPoint P rfl table 658) + (packedPoint P rfl table 659) + (packedPoint P rfl table 660) + (packedPoint P rfl table 664)) ≤ (packedPoint P rfl table 665))
  have at664 : packedPoint P rfl table 664=P.scalar 664 := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=664 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (664:ℕ)≠0),dite_eq_right none]
    rfl
  have at489 : packedPoint P rfl table 489=(P.nodeColumn .B ⟨0,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=489 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (489:ℕ)≠0),dite_eq_right none]
    rfl
  have at490 : packedPoint P rfl table 490=(P.nodeColumn .B ⟨1,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=490 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (490:ℕ)≠0),dite_eq_right none]
    rfl
  have at499 : packedPoint P rfl table 499=(P.nodeColumn .B ⟨10,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=499 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (499:ℕ)≠0),dite_eq_right none]
    rfl
  have at500 : packedPoint P rfl table 500=(P.nodeColumn .B ⟨11,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=500 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (500:ℕ)≠0),dite_eq_right none]
    rfl
  have at501 : packedPoint P rfl table 501=(P.nodeColumn .B ⟨12,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=501 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (501:ℕ)≠0),dite_eq_right none]
    rfl
  have at502 : packedPoint P rfl table 502=(P.nodeColumn .B ⟨13,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=502 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (502:ℕ)≠0),dite_eq_right none]
    rfl
  have at503 : packedPoint P rfl table 503=(P.nodeColumn .B ⟨14,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=503 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (503:ℕ)≠0),dite_eq_right none]
    rfl
  have at504 : packedPoint P rfl table 504=(P.nodeColumn .B ⟨15,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=504 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (504:ℕ)≠0),dite_eq_right none]
    rfl
  have at505 : packedPoint P rfl table 505=(P.nodeColumn .B ⟨16,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=505 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (505:ℕ)≠0),dite_eq_right none]
    rfl
  have at506 : packedPoint P rfl table 506=(P.nodeColumn .B ⟨17,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=506 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (506:ℕ)≠0),dite_eq_right none]
    rfl
  have at507 : packedPoint P rfl table 507=(P.nodeColumn .B ⟨18,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=507 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (507:ℕ)≠0),dite_eq_right none]
    rfl
  have at508 : packedPoint P rfl table 508=(P.nodeColumn .B ⟨19,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=508 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (508:ℕ)≠0),dite_eq_right none]
    rfl
  have at491 : packedPoint P rfl table 491=(P.nodeColumn .B ⟨2,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=491 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (491:ℕ)≠0),dite_eq_right none]
    rfl
  have at509 : packedPoint P rfl table 509=(P.nodeColumn .B ⟨20,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=509 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (509:ℕ)≠0),dite_eq_right none]
    rfl
  have at510 : packedPoint P rfl table 510=(P.nodeColumn .B ⟨21,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=510 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (510:ℕ)≠0),dite_eq_right none]
    rfl
  have at511 : packedPoint P rfl table 511=(P.nodeColumn .B ⟨22,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=511 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (511:ℕ)≠0),dite_eq_right none]
    rfl
  have at512 : packedPoint P rfl table 512=(P.nodeColumn .B ⟨23,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=512 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (512:ℕ)≠0),dite_eq_right none]
    rfl
  have at492 : packedPoint P rfl table 492=(P.nodeColumn .B ⟨3,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=492 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (492:ℕ)≠0),dite_eq_right none]
    rfl
  have at493 : packedPoint P rfl table 493=(P.nodeColumn .B ⟨4,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=493 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (493:ℕ)≠0),dite_eq_right none]
    rfl
  have at494 : packedPoint P rfl table 494=(P.nodeColumn .B ⟨5,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=494 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (494:ℕ)≠0),dite_eq_right none]
    rfl
  have at495 : packedPoint P rfl table 495=(P.nodeColumn .B ⟨6,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=495 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (495:ℕ)≠0),dite_eq_right none]
    rfl
  have at496 : packedPoint P rfl table 496=(P.nodeColumn .B ⟨7,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=496 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (496:ℕ)≠0),dite_eq_right none]
    rfl
  have at497 : packedPoint P rfl table 497=(P.nodeColumn .B ⟨8,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=497 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (497:ℕ)≠0),dite_eq_right none]
    rfl
  have at498 : packedPoint P rfl table 498=(P.nodeColumn .B ⟨9,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=498 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (498:ℕ)≠0),dite_eq_right none]
    rfl
  have at639 : packedPoint P rfl table 639=(P.nodePole (nodePaletteIndex 45) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=639 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (639:ℕ)≠0),dite_eq_right none]
    rfl
  have at640 : packedPoint P rfl table 640=(P.nodePole (nodePaletteIndex 46) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=640 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (640:ℕ)≠0),dite_eq_right none]
    rfl
  have at649 : packedPoint P rfl table 649=(P.nodePole (nodePaletteIndex 55) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=649 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (649:ℕ)≠0),dite_eq_right none]
    rfl
  have at650 : packedPoint P rfl table 650=(P.nodePole (nodePaletteIndex 56) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=650 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (650:ℕ)≠0),dite_eq_right none]
    rfl
  have at651 : packedPoint P rfl table 651=(P.nodePole (nodePaletteIndex 57) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=651 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (651:ℕ)≠0),dite_eq_right none]
    rfl
  have at652 : packedPoint P rfl table 652=(P.nodePole (nodePaletteIndex 58) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=652 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (652:ℕ)≠0),dite_eq_right none]
    rfl
  have at653 : packedPoint P rfl table 653=(P.nodePole (nodePaletteIndex 59) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=653 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (653:ℕ)≠0),dite_eq_right none]
    rfl
  have at654 : packedPoint P rfl table 654=(P.nodePole (nodePaletteIndex 60) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=654 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (654:ℕ)≠0),dite_eq_right none]
    rfl
  have at655 : packedPoint P rfl table 655=(P.nodePole (nodePaletteIndex 61) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=655 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (655:ℕ)≠0),dite_eq_right none]
    rfl
  have at656 : packedPoint P rfl table 656=(P.nodePole (nodePaletteIndex 62) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=656 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (656:ℕ)≠0),dite_eq_right none]
    rfl
  have at657 : packedPoint P rfl table 657=(P.nodePole (nodePaletteIndex 63) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=657 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (657:ℕ)≠0),dite_eq_right none]
    rfl
  have at658 : packedPoint P rfl table 658=(P.nodePole (nodePaletteIndex 64) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=658 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (658:ℕ)≠0),dite_eq_right none]
    rfl
  have at641 : packedPoint P rfl table 641=(P.nodePole (nodePaletteIndex 47) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=641 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (641:ℕ)≠0),dite_eq_right none]
    rfl
  have at659 : packedPoint P rfl table 659=(P.nodePole (nodePaletteIndex 65) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=659 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (659:ℕ)≠0),dite_eq_right none]
    rfl
  have at642 : packedPoint P rfl table 642=(P.nodePole (nodePaletteIndex 48) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=642 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (642:ℕ)≠0),dite_eq_right none]
    rfl
  have at643 : packedPoint P rfl table 643=(P.nodePole (nodePaletteIndex 49) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=643 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (643:ℕ)≠0),dite_eq_right none]
    rfl
  have at644 : packedPoint P rfl table 644=(P.nodePole (nodePaletteIndex 50) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=644 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (644:ℕ)≠0),dite_eq_right none]
    rfl
  have at645 : packedPoint P rfl table 645=(P.nodePole (nodePaletteIndex 51) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=645 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (645:ℕ)≠0),dite_eq_right none]
    rfl
  have at646 : packedPoint P rfl table 646=(P.nodePole (nodePaletteIndex 52) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=646 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (646:ℕ)≠0),dite_eq_right none]
    rfl
  have at647 : packedPoint P rfl table 647=(P.nodePole (nodePaletteIndex 53) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=647 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (647:ℕ)≠0),dite_eq_right none]
    rfl
  have at648 : packedPoint P rfl table 648=(P.nodePole (nodePaletteIndex 54) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=648 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (648:ℕ)≠0),dite_eq_right none]
    rfl
  have at660 : packedPoint P rfl table 660=((P.originalBig 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=660 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (660:ℕ)≠0),dite_eq_right none]
    rfl
  have at543 : packedPoint P rfl table 543=((P.originalBucket .largeOrder 2 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=543 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (543:ℕ)≠0),dite_eq_right none]
    rfl
  have at537 : packedPoint P rfl table 537=((P.originalBucket .highPole 2 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=537 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (537:ℕ)≠0),dite_eq_right none]
    rfl
  have at531 : packedPoint P rfl table 531=((P.originalBucket .remainder 2 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=531 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (531:ℕ)≠0),dite_eq_right none]
    rfl
  have at561 : packedPoint P rfl table 561=((P.originalBucket .largeOrder 2 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=561 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (561:ℕ)≠0),dite_eq_right none]
    rfl
  have at555 : packedPoint P rfl table 555=((P.originalBucket .highPole 2 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=555 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (555:ℕ)≠0),dite_eq_right none]
    rfl
  have at549 : packedPoint P rfl table 549=((P.originalBucket .remainder 2 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=549 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (549:ℕ)≠0),dite_eq_right none]
    rfl
  have at579 : packedPoint P rfl table 579=((P.originalBucket .largeOrder 2 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=579 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (579:ℕ)≠0),dite_eq_right none]
    rfl
  have at573 : packedPoint P rfl table 573=((P.originalBucket .highPole 2 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=573 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (573:ℕ)≠0),dite_eq_right none]
    rfl
  have at567 : packedPoint P rfl table 567=((P.originalBucket .remainder 2 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=567 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (567:ℕ)≠0),dite_eq_right none]
    rfl
  have at597 : packedPoint P rfl table 597=((P.originalBucket .largeOrder 2 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=597 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (597:ℕ)≠0),dite_eq_right none]
    rfl
  have at591 : packedPoint P rfl table 591=((P.originalBucket .highPole 2 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=591 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (591:ℕ)≠0),dite_eq_right none]
    rfl
  have at585 : packedPoint P rfl table 585=((P.originalBucket .remainder 2 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=585 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (585:ℕ)≠0),dite_eq_right none]
    rfl
  have at615 : packedPoint P rfl table 615=((P.originalBucket .largeOrder 2 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=615 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (615:ℕ)≠0),dite_eq_right none]
    rfl
  have at609 : packedPoint P rfl table 609=((P.originalBucket .highPole 2 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=609 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (609:ℕ)≠0),dite_eq_right none]
    rfl
  have at603 : packedPoint P rfl table 603=((P.originalBucket .remainder 2 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=603 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (603:ℕ)≠0),dite_eq_right none]
    rfl
  have at633 : packedPoint P rfl table 633=((P.originalBucket .largeOrder 2 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=633 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (633:ℕ)≠0),dite_eq_right none]
    rfl
  have at627 : packedPoint P rfl table 627=((P.originalBucket .highPole 2 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=627 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (627:ℕ)≠0),dite_eq_right none]
    rfl
  have at621 : packedPoint P rfl table 621=((P.originalBucket .remainder 2 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=621 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (621:ℕ)≠0),dite_eq_right none]
    rfl
  have at525 : packedPoint P rfl table 525=((P.originalBucket .largeOrder 2 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=525 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (525:ℕ)≠0),dite_eq_right none]
    rfl
  have at519 : packedPoint P rfl table 519=((P.originalBucket .highPole 2 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=519 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (519:ℕ)≠0),dite_eq_right none]
    rfl
  have at513 : packedPoint P rfl table 513=((P.originalBucket .remainder 2 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=513 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (513:ℕ)≠0),dite_eq_right none]
    rfl
  have at665 : packedPoint P rfl table 665=P.scalar 665 := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=665 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (665:ℕ)≠0),dite_eq_right none]
    rfl
  simp only [at664,at489,at490,at499,at500,at501,at502,at503,at504,at505,at506,at507,at508,at491,at509,at510,at511,at512,at492,at493,at494,at495,at496,at497,at498,at639,at640,at649,at650,at651,at652,at653,at654,at655,at656,at657,at658,at641,at659,at642,at643,at644,at645,at646,at647,at648,at660,at543,at537,at531,at561,at555,at549,at579,at573,at567,at597,at591,at585,at615,at609,at603,at633,at627,at621,at525,at519,at513,at665,empty664]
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
  try simp only [sum_fin3,sum_fin7,sum_fin32,sum_fin66,finiteSum24,finiteSum25,finiteSum27] at budget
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
  try rw [asNumeral32_29] at budget
  try rw [asNumeral66_29] at budget
  try rw [asNumeral32_28] at budget
  try rw [asNumeral66_28] at budget
  try rw [asNumeral32_27] at budget
  try rw [asNumeral66_27] at budget
  try rw [asNumeral27_26] at budget
  try rw [asNumeral32_26] at budget
  try rw [asNumeral66_26] at budget
  try rw [asNumeral27_25] at budget
  try rw [asNumeral32_25] at budget
  try rw [asNumeral66_25] at budget
  try rw [asNumeral25_24] at budget
  try rw [asNumeral27_24] at budget
  try rw [asNumeral32_24] at budget
  try rw [asNumeral66_24] at budget
  try rw [asNumeral24_23] at budget
  try rw [asNumeral25_23] at budget
  try rw [asNumeral27_23] at budget
  try rw [asNumeral32_23] at budget
  try rw [asNumeral66_23] at budget
  try rw [asNumeral24_22] at budget
  try rw [asNumeral25_22] at budget
  try rw [asNumeral27_22] at budget
  try rw [asNumeral32_22] at budget
  try rw [asNumeral66_22] at budget
  try rw [asNumeral24_21] at budget
  try rw [asNumeral25_21] at budget
  try rw [asNumeral27_21] at budget
  try rw [asNumeral32_21] at budget
  try rw [asNumeral66_21] at budget
  try rw [asNumeral24_20] at budget
  try rw [asNumeral25_20] at budget
  try rw [asNumeral27_20] at budget
  try rw [asNumeral32_20] at budget
  try rw [asNumeral66_20] at budget
  try rw [asNumeral24_19] at budget
  try rw [asNumeral25_19] at budget
  try rw [asNumeral27_19] at budget
  try rw [asNumeral32_19] at budget
  try rw [asNumeral66_19] at budget
  try rw [asNumeral24_18] at budget
  try rw [asNumeral25_18] at budget
  try rw [asNumeral27_18] at budget
  try rw [asNumeral32_18] at budget
  try rw [asNumeral66_18] at budget
  try rw [asNumeral24_17] at budget
  try rw [asNumeral25_17] at budget
  try rw [asNumeral27_17] at budget
  try rw [asNumeral32_17] at budget
  try rw [asNumeral66_17] at budget
  try rw [asNumeral24_16] at budget
  try rw [asNumeral25_16] at budget
  try rw [asNumeral27_16] at budget
  try rw [asNumeral32_16] at budget
  try rw [asNumeral66_16] at budget
  try rw [asNumeral24_15] at budget
  try rw [asNumeral25_15] at budget
  try rw [asNumeral27_15] at budget
  try rw [asNumeral32_15] at budget
  try rw [asNumeral66_15] at budget
  try rw [asNumeral24_14] at budget
  try rw [asNumeral25_14] at budget
  try rw [asNumeral27_14] at budget
  try rw [asNumeral32_14] at budget
  try rw [asNumeral66_14] at budget
  try rw [asNumeral24_13] at budget
  try rw [asNumeral25_13] at budget
  try rw [asNumeral27_13] at budget
  try rw [asNumeral32_13] at budget
  try rw [asNumeral66_13] at budget
  try rw [asNumeral24_12] at budget
  try rw [asNumeral25_12] at budget
  try rw [asNumeral27_12] at budget
  try rw [asNumeral32_12] at budget
  try rw [asNumeral66_12] at budget
  try rw [asNumeral24_11] at budget
  try rw [asNumeral25_11] at budget
  try rw [asNumeral27_11] at budget
  try rw [asNumeral32_11] at budget
  try rw [asNumeral66_11] at budget
  try rw [asNumeral24_10] at budget
  try rw [asNumeral25_10] at budget
  try rw [asNumeral27_10] at budget
  try rw [asNumeral32_10] at budget
  try rw [asNumeral66_10] at budget
  try rw [asNumeral24_9] at budget
  try rw [asNumeral25_9] at budget
  try rw [asNumeral27_9] at budget
  try rw [asNumeral32_9] at budget
  try rw [asNumeral66_9] at budget
  try rw [asNumeral24_8] at budget
  try rw [asNumeral25_8] at budget
  try rw [asNumeral27_8] at budget
  try rw [asNumeral32_8] at budget
  try rw [asNumeral66_8] at budget
  try rw [asNumeral24_7] at budget
  try rw [asNumeral25_7] at budget
  try rw [asNumeral27_7] at budget
  try rw [asNumeral32_7] at budget
  try rw [asNumeral66_7] at budget
  try rw [asNumeral7_6] at budget
  try rw [asNumeral24_6] at budget
  try rw [asNumeral25_6] at budget
  try rw [asNumeral27_6] at budget
  try rw [asNumeral32_6] at budget
  try rw [asNumeral66_6] at budget
  try rw [asNumeral7_5] at budget
  try rw [asNumeral24_5] at budget
  try rw [asNumeral25_5] at budget
  try rw [asNumeral27_5] at budget
  try rw [asNumeral32_5] at budget
  try rw [asNumeral66_5] at budget
  try rw [asNumeral7_4] at budget
  try rw [asNumeral24_4] at budget
  try rw [asNumeral25_4] at budget
  try rw [asNumeral27_4] at budget
  try rw [asNumeral32_4] at budget
  try rw [asNumeral66_4] at budget
  try rw [asNumeral7_3] at budget
  try rw [asNumeral24_3] at budget
  try rw [asNumeral25_3] at budget
  try rw [asNumeral27_3] at budget
  try rw [asNumeral32_3] at budget
  try rw [asNumeral66_3] at budget
  try rw [asNumeral3_2] at budget
  try rw [asNumeral7_2] at budget
  try rw [asNumeral24_2] at budget
  try rw [asNumeral25_2] at budget
  try rw [asNumeral27_2] at budget
  try rw [asNumeral32_2] at budget
  try rw [asNumeral66_2] at budget
  try rw [asNumeral3_1] at budget
  try rw [asNumeral7_1] at budget
  try rw [asNumeral24_1] at budget
  try rw [asNumeral25_1] at budget
  try rw [asNumeral27_1] at budget
  try rw [asNumeral32_1] at budget
  try rw [asNumeral66_1] at budget
  try simp only [knownExt0leading,knownExt0middle,knownExt0order,knownExt1leading,knownExt1middle,knownExt1order,knownExt2leading,knownExt2middle,knownExt2order,knownExt3leading,knownExt3middle,knownExt3order,knownExt4leading,knownExt4middle,knownExt4order,knownExt5leading,knownExt5middle,knownExt5order,knownExt6leading,knownExt6middle,knownExt6order,knownExt7leading,knownExt7middle,knownExt7order,knownExt8leading,knownExt8middle,knownExt8order,knownExt9leading,knownExt9middle,knownExt9order,knownExt10leading,knownExt10middle,knownExt10order,knownExt11leading,knownExt11middle,knownExt11order,knownExt12leading,knownExt12middle,knownExt12order,knownExt13leading,knownExt13middle,knownExt13order,knownExt14leading,knownExt14middle,knownExt14order,knownExt15leading,knownExt15middle,knownExt15order,knownExt16leading,knownExt16middle,knownExt16order,knownExt17leading,knownExt17middle,knownExt17order,knownExt18leading,knownExt18middle,knownExt18order,knownExt19leading,knownExt19middle,knownExt19order,knownExt20leading,knownExt20middle,knownExt20order,knownExt21leading,knownExt21middle,knownExt21order,knownExt22leading,knownExt22middle,knownExt22order,knownExt23leading,knownExt23middle,knownExt23order,knownExt24leading,knownExt24middle,knownExt24order,knownExt25leading,knownExt25middle,knownExt25order,knownExt26leading,knownExt26middle,knownExt26order,knownH0leading,knownH0middle,knownH0order,knownH1leading,knownH1middle,knownH1order,knownH2leading,knownH2middle,knownH2order,knownH3leading,knownH3middle,knownH3order,knownH4leading,knownH4middle,knownH4order,knownH5leading,knownH5middle,knownH5order,knownH6leading,knownH6middle,knownH6order,knownH7leading,knownH7middle,knownH7order,knownH8leading,knownH8middle,knownH8order,knownH9leading,knownH9middle,knownH9order,knownH10leading,knownH10middle,knownH10order,knownH11leading,knownH11middle,knownH11order,knownH12leading,knownH12middle,knownH12order,knownH13leading,knownH13middle,knownH13order,knownH14leading,knownH14middle,knownH14order,knownH15leading,knownH15middle,knownH15order,knownH16leading,knownH16middle,knownH16order,knownH17leading,knownH17middle,knownH17order,knownH18leading,knownH18middle,knownH18order,knownH19leading,knownH19middle,knownH19order,knownH20leading,knownH20middle,knownH20order,knownH21leading,knownH21middle,knownH21order,knownH22leading,knownH22middle,knownH22order,knownH23leading,knownH23middle,knownH23order,knownH24leading,knownH24middle,knownH24order,knownT0leading,knownT0middle,knownT0order,knownT1leading,knownT1middle,knownT1order,knownT2leading,knownT2middle,knownT2order,knownT3leading,knownT3middle,knownT3order,knownT4leading,knownT4middle,knownT4order,knownT5leading,knownT5middle,knownT5order,knownT6leading,knownT6middle,knownT6order,knownT7leading,knownT7middle,knownT7order,knownT8leading,knownT8middle,knownT8order,knownT9leading,knownT9middle,knownT9order,knownT10leading,knownT10middle,knownT10order,knownT11leading,knownT11middle,knownT11order,knownT12leading,knownT12middle,knownT12order,knownT13leading,knownT13middle,knownT13order,knownT14leading,knownT14middle,knownT14order,knownT15leading,knownT15middle,knownT15order,knownT16leading,knownT16middle,knownT16order,knownT17leading,knownT17middle,knownT17order,knownT18leading,knownT18middle,knownT18order,knownT19leading,knownT19middle,knownT19order,knownT20leading,knownT20middle,knownT20order,knownT21leading,knownT21middle,knownT21order,knownT22leading,knownT22middle,knownT22order,knownT23leading,knownT23middle,knownT23order,knownT24leading,knownT24middle,knownT24order,knownT25leading,knownT25middle,knownT25order,knownT26leading,knownT26middle,knownT26order,knownB0leading,knownB0middle,knownB0order,knownB1leading,knownB1middle,knownB1order,knownB2leading,knownB2middle,knownB2order,knownB3leading,knownB3middle,knownB3order,knownB4leading,knownB4middle,knownB4order,knownB5leading,knownB5middle,knownB5order,knownB6leading,knownB6middle,knownB6order,knownB7leading,knownB7middle,knownB7order,knownB8leading,knownB8middle,knownB8order,knownB9leading,knownB9middle,knownB9order,knownB10leading,knownB10middle,knownB10order,knownB11leading,knownB11middle,knownB11order,knownB12leading,knownB12middle,knownB12order,knownB13leading,knownB13middle,knownB13order,knownB14leading,knownB14middle,knownB14order,knownB15leading,knownB15middle,knownB15order,knownB16leading,knownB16middle,knownB16order,knownB17leading,knownB17middle,knownB17order,knownB18leading,knownB18middle,knownB18order,knownB19leading,knownB19middle,knownB19order,knownB20leading,knownB20middle,knownB20order,knownB21leading,knownB21middle,knownB21order,knownB22leading,knownB22middle,knownB22order,knownB23leading,knownB23middle,knownB23order,j0PaletteKind32,j0PaletteKind33,j0PaletteKind34,j0PaletteKind35,j0PaletteKind36,j0PaletteKind37,j0PaletteKind38,j0PaletteKind39,j0PaletteKind40,j0PaletteKind41,j0PaletteKind42,j0PaletteKind43,j0PaletteKind44,j0PaletteKind45,j0PaletteKind46,j0PaletteKind47,j0PaletteKind48,j0PaletteKind49,j0PaletteKind50,j0PaletteKind51,j0PaletteKind52,j0PaletteKind53,j0PaletteKind54,j0PaletteKind55,j0PaletteKind56,j0PaletteKind57,j0PaletteKind58,j0PaletteKind59,j0PaletteKind60,j0PaletteKind61,j0PaletteKind62,j0PaletteKind63,j0PaletteKind64,j0PaletteKind65,j0PaletteKind66,j0PaletteKind67,j0PaletteKind68,j0PaletteKind69,j0PaletteKind70,j0PaletteKind71,j0PaletteKind72,j0PaletteKind73,j0PaletteKind74,j0PaletteKind75,j0PaletteKind76,j0PaletteKind77,j0PaletteKind78,j0PaletteKind79,j0PaletteKind80,j0PaletteKind81,j0PaletteKind82,j0PaletteKind83,j0PaletteKind84,j0PaletteKind85,j0PaletteKind86,j0PaletteKind87,j0PaletteKind88,j0PaletteKind89,j0PaletteKind90,j0PaletteKind91,j0PaletteKind92,j0PaletteKind93,j0PaletteKind94,j0PaletteKind95,j0PaletteKind96,j0PaletteKind97] at budget
  try simp only [ordinalExt,ordinalH,ordinalT,ordinalB] at budget
  norm_num [AggregateWeights.measure,nodeShift,PositiveLedger.evenOrder,positiveRootBucketAt] at budget
  push_cast at budget
  linarith only [budget]
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint0

end Merged_BetaKernelPositiveModel0Wide125

-- merged module BetaKernelPositiveModel0Wide126
section Merged_BetaKernelPositiveModel0Wide126
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint0
open BetaKernelPositiveModel0Rows
open scoped Classical BigOperators
set_option maxHeartbeats 8500000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

private theorem semanticWide126 (x : ℕ→ℚ) (one : x 0=1) (h : (((x 308) + (x 309) + (x 310) + (x 311) + (x 312) + (x 313) + (x 314) + (x 315) + (x 316) + (x 317) + (x 318) + (x 319) + (x 320) + (x 321) + (x 322) + (x 323) + (x 324) + (x 325) + (x 326) + (x 327) + (x 328) + (x 329) + (x 330) + (x 331) + (x 332) + (x 333) + (x 334) + (x 335) + (x 341) + (x 347) + (x 353) + (x 359) + (x 365) + (x 371) + (x 377) + (x 383) + (x 389) + (x 395) + (x 401) + (x 407) + (x 413) + (x 419) + (x 425) + (x 431) + (x 437) + (x 443) + (x 449) + (x 455) + (x 461) + (x 462) + (x 463) + (x 464) + (x 465) + (x 466) + (x 467) + (x 468) + (x 469) + (x 470) + (x 471) + (x 472) + (x 473) + (x 474) + (x 475) + (x 476) + (x 477) + (x 478) + (x 479) + (x 480) + (x 481) + (x 482) + (x 483) + (x 484) + (x 488) + (x 489) + (x 490) + (x 491) + (x 492) + (x 493) + (x 494) + (x 495) + (x 496) + (x 497) + (x 498) + (x 499) + (x 500) + (x 501) + (x 502) + (x 503) + (x 504) + (x 505) + (x 506) + (x 507) + (x 508) + (x 509) + (x 510) + (x 511) + (x 512) + (x 513) + (x 519) + (x 525) + (x 531) + (x 537) + (x 543) + (x 549) + (x 555) + (x 561) + (x 567) + (x 573) + (x 579) + (x 585) + (x 591) + (x 597) + (x 603) + (x 609) + (x 615) + (x 621) + (x 627) + (x 633) + (x 639) + (x 640) + (x 641) + (x 642) + (x 643) + (x 644) + (x 645) + (x 646) + (x 647) + (x 648) + (x 649) + (x 650) + (x 651) + (x 652) + (x 653) + (x 654) + (x 655) + (x 656) + (x 657) + (x 658) + (x 659) + (x 660) + (x 664)) ≤ (x 10))) :
    positiveBeta0.Holds x 126 := by
  change r126.Holds x
  norm_num [r126,Row.Holds,Form.eval,one]
  linarith only [h]

theorem packedWide126 {v : Fin 4} (P : PackedInput v) (hm : v=0) (table : Fin 49→ℚ)
    (empty488 : P.scalar 488=0)
    (empty664 : P.scalar 664=0)
    (budget : ((packedOriginalCost P 1+packedOriginalCost P 2:ℤ):ℚ)≤P.scalar 10) : positiveBeta0.Holds (packedPoint P hm table) 126 := by
  subst v
  apply semanticWide126 (packedPoint P rfl table) (Table.overlay_zero Table.positiveBeta0.tableSlot table (packedBase P rfl))
  change (((packedPoint P rfl table 308) + (packedPoint P rfl table 309) + (packedPoint P rfl table 310) + (packedPoint P rfl table 311) + (packedPoint P rfl table 312) + (packedPoint P rfl table 313) + (packedPoint P rfl table 314) + (packedPoint P rfl table 315) + (packedPoint P rfl table 316) + (packedPoint P rfl table 317) + (packedPoint P rfl table 318) + (packedPoint P rfl table 319) + (packedPoint P rfl table 320) + (packedPoint P rfl table 321) + (packedPoint P rfl table 322) + (packedPoint P rfl table 323) + (packedPoint P rfl table 324) + (packedPoint P rfl table 325) + (packedPoint P rfl table 326) + (packedPoint P rfl table 327) + (packedPoint P rfl table 328) + (packedPoint P rfl table 329) + (packedPoint P rfl table 330) + (packedPoint P rfl table 331) + (packedPoint P rfl table 332) + (packedPoint P rfl table 333) + (packedPoint P rfl table 334) + (packedPoint P rfl table 335) + (packedPoint P rfl table 341) + (packedPoint P rfl table 347) + (packedPoint P rfl table 353) + (packedPoint P rfl table 359) + (packedPoint P rfl table 365) + (packedPoint P rfl table 371) + (packedPoint P rfl table 377) + (packedPoint P rfl table 383) + (packedPoint P rfl table 389) + (packedPoint P rfl table 395) + (packedPoint P rfl table 401) + (packedPoint P rfl table 407) + (packedPoint P rfl table 413) + (packedPoint P rfl table 419) + (packedPoint P rfl table 425) + (packedPoint P rfl table 431) + (packedPoint P rfl table 437) + (packedPoint P rfl table 443) + (packedPoint P rfl table 449) + (packedPoint P rfl table 455) + (packedPoint P rfl table 461) + (packedPoint P rfl table 462) + (packedPoint P rfl table 463) + (packedPoint P rfl table 464) + (packedPoint P rfl table 465) + (packedPoint P rfl table 466) + (packedPoint P rfl table 467) + (packedPoint P rfl table 468) + (packedPoint P rfl table 469) + (packedPoint P rfl table 470) + (packedPoint P rfl table 471) + (packedPoint P rfl table 472) + (packedPoint P rfl table 473) + (packedPoint P rfl table 474) + (packedPoint P rfl table 475) + (packedPoint P rfl table 476) + (packedPoint P rfl table 477) + (packedPoint P rfl table 478) + (packedPoint P rfl table 479) + (packedPoint P rfl table 480) + (packedPoint P rfl table 481) + (packedPoint P rfl table 482) + (packedPoint P rfl table 483) + (packedPoint P rfl table 484) + (packedPoint P rfl table 488) + (packedPoint P rfl table 489) + (packedPoint P rfl table 490) + (packedPoint P rfl table 491) + (packedPoint P rfl table 492) + (packedPoint P rfl table 493) + (packedPoint P rfl table 494) + (packedPoint P rfl table 495) + (packedPoint P rfl table 496) + (packedPoint P rfl table 497) + (packedPoint P rfl table 498) + (packedPoint P rfl table 499) + (packedPoint P rfl table 500) + (packedPoint P rfl table 501) + (packedPoint P rfl table 502) + (packedPoint P rfl table 503) + (packedPoint P rfl table 504) + (packedPoint P rfl table 505) + (packedPoint P rfl table 506) + (packedPoint P rfl table 507) + (packedPoint P rfl table 508) + (packedPoint P rfl table 509) + (packedPoint P rfl table 510) + (packedPoint P rfl table 511) + (packedPoint P rfl table 512) + (packedPoint P rfl table 513) + (packedPoint P rfl table 519) + (packedPoint P rfl table 525) + (packedPoint P rfl table 531) + (packedPoint P rfl table 537) + (packedPoint P rfl table 543) + (packedPoint P rfl table 549) + (packedPoint P rfl table 555) + (packedPoint P rfl table 561) + (packedPoint P rfl table 567) + (packedPoint P rfl table 573) + (packedPoint P rfl table 579) + (packedPoint P rfl table 585) + (packedPoint P rfl table 591) + (packedPoint P rfl table 597) + (packedPoint P rfl table 603) + (packedPoint P rfl table 609) + (packedPoint P rfl table 615) + (packedPoint P rfl table 621) + (packedPoint P rfl table 627) + (packedPoint P rfl table 633) + (packedPoint P rfl table 639) + (packedPoint P rfl table 640) + (packedPoint P rfl table 641) + (packedPoint P rfl table 642) + (packedPoint P rfl table 643) + (packedPoint P rfl table 644) + (packedPoint P rfl table 645) + (packedPoint P rfl table 646) + (packedPoint P rfl table 647) + (packedPoint P rfl table 648) + (packedPoint P rfl table 649) + (packedPoint P rfl table 650) + (packedPoint P rfl table 651) + (packedPoint P rfl table 652) + (packedPoint P rfl table 653) + (packedPoint P rfl table 654) + (packedPoint P rfl table 655) + (packedPoint P rfl table 656) + (packedPoint P rfl table 657) + (packedPoint P rfl table 658) + (packedPoint P rfl table 659) + (packedPoint P rfl table 660) + (packedPoint P rfl table 664)) ≤ (packedPoint P rfl table 10))
  have at664 : packedPoint P rfl table 664=P.scalar 664 := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=664 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (664:ℕ)≠0),dite_eq_right none]
    rfl
  have at488 : packedPoint P rfl table 488=P.scalar 488 := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=488 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (488:ℕ)≠0),dite_eq_right none]
    rfl
  have at489 : packedPoint P rfl table 489=(P.nodeColumn .B ⟨0,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=489 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (489:ℕ)≠0),dite_eq_right none]
    rfl
  have at490 : packedPoint P rfl table 490=(P.nodeColumn .B ⟨1,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=490 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (490:ℕ)≠0),dite_eq_right none]
    rfl
  have at499 : packedPoint P rfl table 499=(P.nodeColumn .B ⟨10,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=499 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (499:ℕ)≠0),dite_eq_right none]
    rfl
  have at500 : packedPoint P rfl table 500=(P.nodeColumn .B ⟨11,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=500 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (500:ℕ)≠0),dite_eq_right none]
    rfl
  have at501 : packedPoint P rfl table 501=(P.nodeColumn .B ⟨12,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=501 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (501:ℕ)≠0),dite_eq_right none]
    rfl
  have at502 : packedPoint P rfl table 502=(P.nodeColumn .B ⟨13,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=502 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (502:ℕ)≠0),dite_eq_right none]
    rfl
  have at503 : packedPoint P rfl table 503=(P.nodeColumn .B ⟨14,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=503 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (503:ℕ)≠0),dite_eq_right none]
    rfl
  have at504 : packedPoint P rfl table 504=(P.nodeColumn .B ⟨15,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=504 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (504:ℕ)≠0),dite_eq_right none]
    rfl
  have at505 : packedPoint P rfl table 505=(P.nodeColumn .B ⟨16,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=505 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (505:ℕ)≠0),dite_eq_right none]
    rfl
  have at506 : packedPoint P rfl table 506=(P.nodeColumn .B ⟨17,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=506 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (506:ℕ)≠0),dite_eq_right none]
    rfl
  have at507 : packedPoint P rfl table 507=(P.nodeColumn .B ⟨18,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=507 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (507:ℕ)≠0),dite_eq_right none]
    rfl
  have at508 : packedPoint P rfl table 508=(P.nodeColumn .B ⟨19,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=508 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (508:ℕ)≠0),dite_eq_right none]
    rfl
  have at491 : packedPoint P rfl table 491=(P.nodeColumn .B ⟨2,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=491 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (491:ℕ)≠0),dite_eq_right none]
    rfl
  have at509 : packedPoint P rfl table 509=(P.nodeColumn .B ⟨20,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=509 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (509:ℕ)≠0),dite_eq_right none]
    rfl
  have at510 : packedPoint P rfl table 510=(P.nodeColumn .B ⟨21,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=510 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (510:ℕ)≠0),dite_eq_right none]
    rfl
  have at511 : packedPoint P rfl table 511=(P.nodeColumn .B ⟨22,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=511 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (511:ℕ)≠0),dite_eq_right none]
    rfl
  have at512 : packedPoint P rfl table 512=(P.nodeColumn .B ⟨23,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=512 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (512:ℕ)≠0),dite_eq_right none]
    rfl
  have at492 : packedPoint P rfl table 492=(P.nodeColumn .B ⟨3,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=492 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (492:ℕ)≠0),dite_eq_right none]
    rfl
  have at493 : packedPoint P rfl table 493=(P.nodeColumn .B ⟨4,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=493 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (493:ℕ)≠0),dite_eq_right none]
    rfl
  have at494 : packedPoint P rfl table 494=(P.nodeColumn .B ⟨5,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=494 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (494:ℕ)≠0),dite_eq_right none]
    rfl
  have at495 : packedPoint P rfl table 495=(P.nodeColumn .B ⟨6,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=495 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (495:ℕ)≠0),dite_eq_right none]
    rfl
  have at496 : packedPoint P rfl table 496=(P.nodeColumn .B ⟨7,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=496 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (496:ℕ)≠0),dite_eq_right none]
    rfl
  have at497 : packedPoint P rfl table 497=(P.nodeColumn .B ⟨8,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=497 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (497:ℕ)≠0),dite_eq_right none]
    rfl
  have at498 : packedPoint P rfl table 498=(P.nodeColumn .B ⟨9,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=498 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (498:ℕ)≠0),dite_eq_right none]
    rfl
  have at308 : packedPoint P rfl table 308=(P.nodeColumn .T ⟨0,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=308 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (308:ℕ)≠0),dite_eq_right none]
    rfl
  have at309 : packedPoint P rfl table 309=(P.nodeColumn .T ⟨1,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=309 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (309:ℕ)≠0),dite_eq_right none]
    rfl
  have at318 : packedPoint P rfl table 318=(P.nodeColumn .T ⟨10,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=318 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (318:ℕ)≠0),dite_eq_right none]
    rfl
  have at319 : packedPoint P rfl table 319=(P.nodeColumn .T ⟨11,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=319 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (319:ℕ)≠0),dite_eq_right none]
    rfl
  have at320 : packedPoint P rfl table 320=(P.nodeColumn .T ⟨12,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=320 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (320:ℕ)≠0),dite_eq_right none]
    rfl
  have at321 : packedPoint P rfl table 321=(P.nodeColumn .T ⟨13,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=321 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (321:ℕ)≠0),dite_eq_right none]
    rfl
  have at322 : packedPoint P rfl table 322=(P.nodeColumn .T ⟨14,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=322 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (322:ℕ)≠0),dite_eq_right none]
    rfl
  have at323 : packedPoint P rfl table 323=(P.nodeColumn .T ⟨15,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=323 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (323:ℕ)≠0),dite_eq_right none]
    rfl
  have at324 : packedPoint P rfl table 324=(P.nodeColumn .T ⟨16,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=324 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (324:ℕ)≠0),dite_eq_right none]
    rfl
  have at325 : packedPoint P rfl table 325=(P.nodeColumn .T ⟨17,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=325 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (325:ℕ)≠0),dite_eq_right none]
    rfl
  have at326 : packedPoint P rfl table 326=(P.nodeColumn .T ⟨18,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=326 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (326:ℕ)≠0),dite_eq_right none]
    rfl
  have at327 : packedPoint P rfl table 327=(P.nodeColumn .T ⟨19,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=327 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (327:ℕ)≠0),dite_eq_right none]
    rfl
  have at310 : packedPoint P rfl table 310=(P.nodeColumn .T ⟨2,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=310 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (310:ℕ)≠0),dite_eq_right none]
    rfl
  have at328 : packedPoint P rfl table 328=(P.nodeColumn .T ⟨20,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=328 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (328:ℕ)≠0),dite_eq_right none]
    rfl
  have at329 : packedPoint P rfl table 329=(P.nodeColumn .T ⟨21,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=329 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (329:ℕ)≠0),dite_eq_right none]
    rfl
  have at330 : packedPoint P rfl table 330=(P.nodeColumn .T ⟨22,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=330 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (330:ℕ)≠0),dite_eq_right none]
    rfl
  have at331 : packedPoint P rfl table 331=(P.nodeColumn .T ⟨23,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=331 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (331:ℕ)≠0),dite_eq_right none]
    rfl
  have at332 : packedPoint P rfl table 332=(P.nodeColumn .T ⟨24,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=332 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (332:ℕ)≠0),dite_eq_right none]
    rfl
  have at333 : packedPoint P rfl table 333=(P.nodeColumn .T ⟨25,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=333 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (333:ℕ)≠0),dite_eq_right none]
    rfl
  have at334 : packedPoint P rfl table 334=(P.nodeColumn .T ⟨26,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=334 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (334:ℕ)≠0),dite_eq_right none]
    rfl
  have at311 : packedPoint P rfl table 311=(P.nodeColumn .T ⟨3,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=311 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (311:ℕ)≠0),dite_eq_right none]
    rfl
  have at312 : packedPoint P rfl table 312=(P.nodeColumn .T ⟨4,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=312 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (312:ℕ)≠0),dite_eq_right none]
    rfl
  have at313 : packedPoint P rfl table 313=(P.nodeColumn .T ⟨5,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=313 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (313:ℕ)≠0),dite_eq_right none]
    rfl
  have at314 : packedPoint P rfl table 314=(P.nodeColumn .T ⟨6,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=314 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (314:ℕ)≠0),dite_eq_right none]
    rfl
  have at315 : packedPoint P rfl table 315=(P.nodeColumn .T ⟨7,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=315 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (315:ℕ)≠0),dite_eq_right none]
    rfl
  have at316 : packedPoint P rfl table 316=(P.nodeColumn .T ⟨8,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=316 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (316:ℕ)≠0),dite_eq_right none]
    rfl
  have at317 : packedPoint P rfl table 317=(P.nodeColumn .T ⟨9,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=317 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (317:ℕ)≠0),dite_eq_right none]
    rfl
  have at639 : packedPoint P rfl table 639=(P.nodePole (nodePaletteIndex 45) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=639 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (639:ℕ)≠0),dite_eq_right none]
    rfl
  have at640 : packedPoint P rfl table 640=(P.nodePole (nodePaletteIndex 46) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=640 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (640:ℕ)≠0),dite_eq_right none]
    rfl
  have at649 : packedPoint P rfl table 649=(P.nodePole (nodePaletteIndex 55) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=649 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (649:ℕ)≠0),dite_eq_right none]
    rfl
  have at650 : packedPoint P rfl table 650=(P.nodePole (nodePaletteIndex 56) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=650 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (650:ℕ)≠0),dite_eq_right none]
    rfl
  have at651 : packedPoint P rfl table 651=(P.nodePole (nodePaletteIndex 57) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=651 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (651:ℕ)≠0),dite_eq_right none]
    rfl
  have at652 : packedPoint P rfl table 652=(P.nodePole (nodePaletteIndex 58) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=652 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (652:ℕ)≠0),dite_eq_right none]
    rfl
  have at653 : packedPoint P rfl table 653=(P.nodePole (nodePaletteIndex 59) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=653 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (653:ℕ)≠0),dite_eq_right none]
    rfl
  have at654 : packedPoint P rfl table 654=(P.nodePole (nodePaletteIndex 60) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=654 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (654:ℕ)≠0),dite_eq_right none]
    rfl
  have at655 : packedPoint P rfl table 655=(P.nodePole (nodePaletteIndex 61) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=655 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (655:ℕ)≠0),dite_eq_right none]
    rfl
  have at656 : packedPoint P rfl table 656=(P.nodePole (nodePaletteIndex 62) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=656 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (656:ℕ)≠0),dite_eq_right none]
    rfl
  have at657 : packedPoint P rfl table 657=(P.nodePole (nodePaletteIndex 63) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=657 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (657:ℕ)≠0),dite_eq_right none]
    rfl
  have at658 : packedPoint P rfl table 658=(P.nodePole (nodePaletteIndex 64) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=658 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (658:ℕ)≠0),dite_eq_right none]
    rfl
  have at641 : packedPoint P rfl table 641=(P.nodePole (nodePaletteIndex 47) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=641 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (641:ℕ)≠0),dite_eq_right none]
    rfl
  have at659 : packedPoint P rfl table 659=(P.nodePole (nodePaletteIndex 65) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=659 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (659:ℕ)≠0),dite_eq_right none]
    rfl
  have at642 : packedPoint P rfl table 642=(P.nodePole (nodePaletteIndex 48) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=642 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (642:ℕ)≠0),dite_eq_right none]
    rfl
  have at643 : packedPoint P rfl table 643=(P.nodePole (nodePaletteIndex 49) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=643 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (643:ℕ)≠0),dite_eq_right none]
    rfl
  have at644 : packedPoint P rfl table 644=(P.nodePole (nodePaletteIndex 50) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=644 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (644:ℕ)≠0),dite_eq_right none]
    rfl
  have at645 : packedPoint P rfl table 645=(P.nodePole (nodePaletteIndex 51) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=645 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (645:ℕ)≠0),dite_eq_right none]
    rfl
  have at646 : packedPoint P rfl table 646=(P.nodePole (nodePaletteIndex 52) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=646 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (646:ℕ)≠0),dite_eq_right none]
    rfl
  have at647 : packedPoint P rfl table 647=(P.nodePole (nodePaletteIndex 53) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=647 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (647:ℕ)≠0),dite_eq_right none]
    rfl
  have at648 : packedPoint P rfl table 648=(P.nodePole (nodePaletteIndex 54) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=648 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (648:ℕ)≠0),dite_eq_right none]
    rfl
  have at461 : packedPoint P rfl table 461=(P.nodePole (nodePaletteIndex 22) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=461 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (461:ℕ)≠0),dite_eq_right none]
    rfl
  have at462 : packedPoint P rfl table 462=(P.nodePole (nodePaletteIndex 23) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=462 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (462:ℕ)≠0),dite_eq_right none]
    rfl
  have at471 : packedPoint P rfl table 471=(P.nodePole (nodePaletteIndex 32) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=471 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (471:ℕ)≠0),dite_eq_right none]
    rfl
  have at472 : packedPoint P rfl table 472=(P.nodePole (nodePaletteIndex 33) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=472 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (472:ℕ)≠0),dite_eq_right none]
    rfl
  have at473 : packedPoint P rfl table 473=(P.nodePole (nodePaletteIndex 34) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=473 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (473:ℕ)≠0),dite_eq_right none]
    rfl
  have at474 : packedPoint P rfl table 474=(P.nodePole (nodePaletteIndex 35) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=474 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (474:ℕ)≠0),dite_eq_right none]
    rfl
  have at475 : packedPoint P rfl table 475=(P.nodePole (nodePaletteIndex 36) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=475 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (475:ℕ)≠0),dite_eq_right none]
    rfl
  have at476 : packedPoint P rfl table 476=(P.nodePole (nodePaletteIndex 37) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=476 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (476:ℕ)≠0),dite_eq_right none]
    rfl
  have at477 : packedPoint P rfl table 477=(P.nodePole (nodePaletteIndex 38) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=477 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (477:ℕ)≠0),dite_eq_right none]
    rfl
  have at478 : packedPoint P rfl table 478=(P.nodePole (nodePaletteIndex 39) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=478 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (478:ℕ)≠0),dite_eq_right none]
    rfl
  have at479 : packedPoint P rfl table 479=(P.nodePole (nodePaletteIndex 40) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=479 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (479:ℕ)≠0),dite_eq_right none]
    rfl
  have at480 : packedPoint P rfl table 480=(P.nodePole (nodePaletteIndex 41) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=480 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (480:ℕ)≠0),dite_eq_right none]
    rfl
  have at463 : packedPoint P rfl table 463=(P.nodePole (nodePaletteIndex 24) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=463 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (463:ℕ)≠0),dite_eq_right none]
    rfl
  have at481 : packedPoint P rfl table 481=(P.nodePole (nodePaletteIndex 42) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=481 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (481:ℕ)≠0),dite_eq_right none]
    rfl
  have at482 : packedPoint P rfl table 482=(P.nodePole (nodePaletteIndex 43) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=482 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (482:ℕ)≠0),dite_eq_right none]
    rfl
  have at483 : packedPoint P rfl table 483=(P.nodePole (nodePaletteIndex 44) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=483 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (483:ℕ)≠0),dite_eq_right none]
    rfl
  have at464 : packedPoint P rfl table 464=(P.nodePole (nodePaletteIndex 25) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=464 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (464:ℕ)≠0),dite_eq_right none]
    rfl
  have at465 : packedPoint P rfl table 465=(P.nodePole (nodePaletteIndex 26) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=465 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (465:ℕ)≠0),dite_eq_right none]
    rfl
  have at466 : packedPoint P rfl table 466=(P.nodePole (nodePaletteIndex 27) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=466 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (466:ℕ)≠0),dite_eq_right none]
    rfl
  have at467 : packedPoint P rfl table 467=(P.nodePole (nodePaletteIndex 28) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=467 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (467:ℕ)≠0),dite_eq_right none]
    rfl
  have at468 : packedPoint P rfl table 468=(P.nodePole (nodePaletteIndex 29) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=468 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (468:ℕ)≠0),dite_eq_right none]
    rfl
  have at469 : packedPoint P rfl table 469=(P.nodePole (nodePaletteIndex 30) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=469 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (469:ℕ)≠0),dite_eq_right none]
    rfl
  have at470 : packedPoint P rfl table 470=(P.nodePole (nodePaletteIndex 31) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=470 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (470:ℕ)≠0),dite_eq_right none]
    rfl
  have at10 : packedPoint P rfl table 10=P.scalar 10 := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=10 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (10:ℕ)≠0),dite_eq_right none]
    rfl
  have at660 : packedPoint P rfl table 660=((P.originalBig 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=660 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (660:ℕ)≠0),dite_eq_right none]
    rfl
  have at484 : packedPoint P rfl table 484=((P.originalBig 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=484 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (484:ℕ)≠0),dite_eq_right none]
    rfl
  have at543 : packedPoint P rfl table 543=((P.originalBucket .largeOrder 2 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=543 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (543:ℕ)≠0),dite_eq_right none]
    rfl
  have at537 : packedPoint P rfl table 537=((P.originalBucket .highPole 2 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=537 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (537:ℕ)≠0),dite_eq_right none]
    rfl
  have at531 : packedPoint P rfl table 531=((P.originalBucket .remainder 2 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=531 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (531:ℕ)≠0),dite_eq_right none]
    rfl
  have at561 : packedPoint P rfl table 561=((P.originalBucket .largeOrder 2 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=561 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (561:ℕ)≠0),dite_eq_right none]
    rfl
  have at555 : packedPoint P rfl table 555=((P.originalBucket .highPole 2 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=555 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (555:ℕ)≠0),dite_eq_right none]
    rfl
  have at549 : packedPoint P rfl table 549=((P.originalBucket .remainder 2 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=549 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (549:ℕ)≠0),dite_eq_right none]
    rfl
  have at579 : packedPoint P rfl table 579=((P.originalBucket .largeOrder 2 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=579 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (579:ℕ)≠0),dite_eq_right none]
    rfl
  have at573 : packedPoint P rfl table 573=((P.originalBucket .highPole 2 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=573 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (573:ℕ)≠0),dite_eq_right none]
    rfl
  have at567 : packedPoint P rfl table 567=((P.originalBucket .remainder 2 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=567 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (567:ℕ)≠0),dite_eq_right none]
    rfl
  have at597 : packedPoint P rfl table 597=((P.originalBucket .largeOrder 2 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=597 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (597:ℕ)≠0),dite_eq_right none]
    rfl
  have at591 : packedPoint P rfl table 591=((P.originalBucket .highPole 2 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=591 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (591:ℕ)≠0),dite_eq_right none]
    rfl
  have at585 : packedPoint P rfl table 585=((P.originalBucket .remainder 2 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=585 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (585:ℕ)≠0),dite_eq_right none]
    rfl
  have at615 : packedPoint P rfl table 615=((P.originalBucket .largeOrder 2 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=615 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (615:ℕ)≠0),dite_eq_right none]
    rfl
  have at609 : packedPoint P rfl table 609=((P.originalBucket .highPole 2 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=609 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (609:ℕ)≠0),dite_eq_right none]
    rfl
  have at603 : packedPoint P rfl table 603=((P.originalBucket .remainder 2 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=603 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (603:ℕ)≠0),dite_eq_right none]
    rfl
  have at633 : packedPoint P rfl table 633=((P.originalBucket .largeOrder 2 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=633 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (633:ℕ)≠0),dite_eq_right none]
    rfl
  have at627 : packedPoint P rfl table 627=((P.originalBucket .highPole 2 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=627 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (627:ℕ)≠0),dite_eq_right none]
    rfl
  have at621 : packedPoint P rfl table 621=((P.originalBucket .remainder 2 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=621 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (621:ℕ)≠0),dite_eq_right none]
    rfl
  have at525 : packedPoint P rfl table 525=((P.originalBucket .largeOrder 2 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=525 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (525:ℕ)≠0),dite_eq_right none]
    rfl
  have at519 : packedPoint P rfl table 519=((P.originalBucket .highPole 2 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=519 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (519:ℕ)≠0),dite_eq_right none]
    rfl
  have at513 : packedPoint P rfl table 513=((P.originalBucket .remainder 2 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=513 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (513:ℕ)≠0),dite_eq_right none]
    rfl
  have at365 : packedPoint P rfl table 365=((P.originalBucket .largeOrder 1 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=365 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (365:ℕ)≠0),dite_eq_right none]
    rfl
  have at359 : packedPoint P rfl table 359=((P.originalBucket .highPole 1 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=359 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (359:ℕ)≠0),dite_eq_right none]
    rfl
  have at353 : packedPoint P rfl table 353=((P.originalBucket .remainder 1 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=353 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (353:ℕ)≠0),dite_eq_right none]
    rfl
  have at383 : packedPoint P rfl table 383=((P.originalBucket .largeOrder 1 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=383 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (383:ℕ)≠0),dite_eq_right none]
    rfl
  have at377 : packedPoint P rfl table 377=((P.originalBucket .highPole 1 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=377 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (377:ℕ)≠0),dite_eq_right none]
    rfl
  have at371 : packedPoint P rfl table 371=((P.originalBucket .remainder 1 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=371 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (371:ℕ)≠0),dite_eq_right none]
    rfl
  have at347 : packedPoint P rfl table 347=((P.originalBucket .largeOrder 1 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=347 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (347:ℕ)≠0),dite_eq_right none]
    rfl
  have at341 : packedPoint P rfl table 341=((P.originalBucket .highPole 1 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=341 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (341:ℕ)≠0),dite_eq_right none]
    rfl
  have at335 : packedPoint P rfl table 335=((P.originalBucket .remainder 1 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=335 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (335:ℕ)≠0),dite_eq_right none]
    rfl
  have at401 : packedPoint P rfl table 401=((P.originalBucket .largeOrder 1 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=401 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (401:ℕ)≠0),dite_eq_right none]
    rfl
  have at395 : packedPoint P rfl table 395=((P.originalBucket .highPole 1 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=395 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (395:ℕ)≠0),dite_eq_right none]
    rfl
  have at389 : packedPoint P rfl table 389=((P.originalBucket .remainder 1 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=389 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (389:ℕ)≠0),dite_eq_right none]
    rfl
  have at419 : packedPoint P rfl table 419=((P.originalBucket .largeOrder 1 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=419 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (419:ℕ)≠0),dite_eq_right none]
    rfl
  have at413 : packedPoint P rfl table 413=((P.originalBucket .highPole 1 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=413 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (413:ℕ)≠0),dite_eq_right none]
    rfl
  have at407 : packedPoint P rfl table 407=((P.originalBucket .remainder 1 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=407 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (407:ℕ)≠0),dite_eq_right none]
    rfl
  have at437 : packedPoint P rfl table 437=((P.originalBucket .largeOrder 1 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=437 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (437:ℕ)≠0),dite_eq_right none]
    rfl
  have at431 : packedPoint P rfl table 431=((P.originalBucket .highPole 1 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=431 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (431:ℕ)≠0),dite_eq_right none]
    rfl
  have at425 : packedPoint P rfl table 425=((P.originalBucket .remainder 1 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=425 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (425:ℕ)≠0),dite_eq_right none]
    rfl
  have at455 : packedPoint P rfl table 455=((P.originalBucket .largeOrder 1 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=455 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (455:ℕ)≠0),dite_eq_right none]
    rfl
  have at449 : packedPoint P rfl table 449=((P.originalBucket .highPole 1 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=449 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (449:ℕ)≠0),dite_eq_right none]
    rfl
  have at443 : packedPoint P rfl table 443=((P.originalBucket .remainder 1 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=443 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (443:ℕ)≠0),dite_eq_right none]
    rfl
  simp only [at664,at488,at489,at490,at499,at500,at501,at502,at503,at504,at505,at506,at507,at508,at491,at509,at510,at511,at512,at492,at493,at494,at495,at496,at497,at498,at308,at309,at318,at319,at320,at321,at322,at323,at324,at325,at326,at327,at310,at328,at329,at330,at331,at332,at333,at334,at311,at312,at313,at314,at315,at316,at317,at639,at640,at649,at650,at651,at652,at653,at654,at655,at656,at657,at658,at641,at659,at642,at643,at644,at645,at646,at647,at648,at461,at462,at471,at472,at473,at474,at475,at476,at477,at478,at479,at480,at463,at481,at482,at483,at464,at465,at466,at467,at468,at469,at470,at10,at660,at484,at543,at537,at531,at561,at555,at549,at579,at573,at567,at597,at591,at585,at615,at609,at603,at633,at627,at621,at525,at519,at513,at365,at359,at353,at383,at377,at371,at347,at341,at335,at401,at395,at389,at419,at413,at407,at437,at431,at425,at455,at449,at443,empty488,empty664]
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
  try simp only [sum_fin3,sum_fin7,sum_fin32,sum_fin66,finiteSum24,finiteSum25,finiteSum27] at budget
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
  try rw [asNumeral32_29] at budget
  try rw [asNumeral66_29] at budget
  try rw [asNumeral32_28] at budget
  try rw [asNumeral66_28] at budget
  try rw [asNumeral32_27] at budget
  try rw [asNumeral66_27] at budget
  try rw [asNumeral27_26] at budget
  try rw [asNumeral32_26] at budget
  try rw [asNumeral66_26] at budget
  try rw [asNumeral27_25] at budget
  try rw [asNumeral32_25] at budget
  try rw [asNumeral66_25] at budget
  try rw [asNumeral25_24] at budget
  try rw [asNumeral27_24] at budget
  try rw [asNumeral32_24] at budget
  try rw [asNumeral66_24] at budget
  try rw [asNumeral24_23] at budget
  try rw [asNumeral25_23] at budget
  try rw [asNumeral27_23] at budget
  try rw [asNumeral32_23] at budget
  try rw [asNumeral66_23] at budget
  try rw [asNumeral24_22] at budget
  try rw [asNumeral25_22] at budget
  try rw [asNumeral27_22] at budget
  try rw [asNumeral32_22] at budget
  try rw [asNumeral66_22] at budget
  try rw [asNumeral24_21] at budget
  try rw [asNumeral25_21] at budget
  try rw [asNumeral27_21] at budget
  try rw [asNumeral32_21] at budget
  try rw [asNumeral66_21] at budget
  try rw [asNumeral24_20] at budget
  try rw [asNumeral25_20] at budget
  try rw [asNumeral27_20] at budget
  try rw [asNumeral32_20] at budget
  try rw [asNumeral66_20] at budget
  try rw [asNumeral24_19] at budget
  try rw [asNumeral25_19] at budget
  try rw [asNumeral27_19] at budget
  try rw [asNumeral32_19] at budget
  try rw [asNumeral66_19] at budget
  try rw [asNumeral24_18] at budget
  try rw [asNumeral25_18] at budget
  try rw [asNumeral27_18] at budget
  try rw [asNumeral32_18] at budget
  try rw [asNumeral66_18] at budget
  try rw [asNumeral24_17] at budget
  try rw [asNumeral25_17] at budget
  try rw [asNumeral27_17] at budget
  try rw [asNumeral32_17] at budget
  try rw [asNumeral66_17] at budget
  try rw [asNumeral24_16] at budget
  try rw [asNumeral25_16] at budget
  try rw [asNumeral27_16] at budget
  try rw [asNumeral32_16] at budget
  try rw [asNumeral66_16] at budget
  try rw [asNumeral24_15] at budget
  try rw [asNumeral25_15] at budget
  try rw [asNumeral27_15] at budget
  try rw [asNumeral32_15] at budget
  try rw [asNumeral66_15] at budget
  try rw [asNumeral24_14] at budget
  try rw [asNumeral25_14] at budget
  try rw [asNumeral27_14] at budget
  try rw [asNumeral32_14] at budget
  try rw [asNumeral66_14] at budget
  try rw [asNumeral24_13] at budget
  try rw [asNumeral25_13] at budget
  try rw [asNumeral27_13] at budget
  try rw [asNumeral32_13] at budget
  try rw [asNumeral66_13] at budget
  try rw [asNumeral24_12] at budget
  try rw [asNumeral25_12] at budget
  try rw [asNumeral27_12] at budget
  try rw [asNumeral32_12] at budget
  try rw [asNumeral66_12] at budget
  try rw [asNumeral24_11] at budget
  try rw [asNumeral25_11] at budget
  try rw [asNumeral27_11] at budget
  try rw [asNumeral32_11] at budget
  try rw [asNumeral66_11] at budget
  try rw [asNumeral24_10] at budget
  try rw [asNumeral25_10] at budget
  try rw [asNumeral27_10] at budget
  try rw [asNumeral32_10] at budget
  try rw [asNumeral66_10] at budget
  try rw [asNumeral24_9] at budget
  try rw [asNumeral25_9] at budget
  try rw [asNumeral27_9] at budget
  try rw [asNumeral32_9] at budget
  try rw [asNumeral66_9] at budget
  try rw [asNumeral24_8] at budget
  try rw [asNumeral25_8] at budget
  try rw [asNumeral27_8] at budget
  try rw [asNumeral32_8] at budget
  try rw [asNumeral66_8] at budget
  try rw [asNumeral24_7] at budget
  try rw [asNumeral25_7] at budget
  try rw [asNumeral27_7] at budget
  try rw [asNumeral32_7] at budget
  try rw [asNumeral66_7] at budget
  try rw [asNumeral7_6] at budget
  try rw [asNumeral24_6] at budget
  try rw [asNumeral25_6] at budget
  try rw [asNumeral27_6] at budget
  try rw [asNumeral32_6] at budget
  try rw [asNumeral66_6] at budget
  try rw [asNumeral7_5] at budget
  try rw [asNumeral24_5] at budget
  try rw [asNumeral25_5] at budget
  try rw [asNumeral27_5] at budget
  try rw [asNumeral32_5] at budget
  try rw [asNumeral66_5] at budget
  try rw [asNumeral7_4] at budget
  try rw [asNumeral24_4] at budget
  try rw [asNumeral25_4] at budget
  try rw [asNumeral27_4] at budget
  try rw [asNumeral32_4] at budget
  try rw [asNumeral66_4] at budget
  try rw [asNumeral7_3] at budget
  try rw [asNumeral24_3] at budget
  try rw [asNumeral25_3] at budget
  try rw [asNumeral27_3] at budget
  try rw [asNumeral32_3] at budget
  try rw [asNumeral66_3] at budget
  try rw [asNumeral3_2] at budget
  try rw [asNumeral7_2] at budget
  try rw [asNumeral24_2] at budget
  try rw [asNumeral25_2] at budget
  try rw [asNumeral27_2] at budget
  try rw [asNumeral32_2] at budget
  try rw [asNumeral66_2] at budget
  try rw [asNumeral3_1] at budget
  try rw [asNumeral7_1] at budget
  try rw [asNumeral24_1] at budget
  try rw [asNumeral25_1] at budget
  try rw [asNumeral27_1] at budget
  try rw [asNumeral32_1] at budget
  try rw [asNumeral66_1] at budget
  try simp only [knownExt0leading,knownExt0middle,knownExt0order,knownExt1leading,knownExt1middle,knownExt1order,knownExt2leading,knownExt2middle,knownExt2order,knownExt3leading,knownExt3middle,knownExt3order,knownExt4leading,knownExt4middle,knownExt4order,knownExt5leading,knownExt5middle,knownExt5order,knownExt6leading,knownExt6middle,knownExt6order,knownExt7leading,knownExt7middle,knownExt7order,knownExt8leading,knownExt8middle,knownExt8order,knownExt9leading,knownExt9middle,knownExt9order,knownExt10leading,knownExt10middle,knownExt10order,knownExt11leading,knownExt11middle,knownExt11order,knownExt12leading,knownExt12middle,knownExt12order,knownExt13leading,knownExt13middle,knownExt13order,knownExt14leading,knownExt14middle,knownExt14order,knownExt15leading,knownExt15middle,knownExt15order,knownExt16leading,knownExt16middle,knownExt16order,knownExt17leading,knownExt17middle,knownExt17order,knownExt18leading,knownExt18middle,knownExt18order,knownExt19leading,knownExt19middle,knownExt19order,knownExt20leading,knownExt20middle,knownExt20order,knownExt21leading,knownExt21middle,knownExt21order,knownExt22leading,knownExt22middle,knownExt22order,knownExt23leading,knownExt23middle,knownExt23order,knownExt24leading,knownExt24middle,knownExt24order,knownExt25leading,knownExt25middle,knownExt25order,knownExt26leading,knownExt26middle,knownExt26order,knownH0leading,knownH0middle,knownH0order,knownH1leading,knownH1middle,knownH1order,knownH2leading,knownH2middle,knownH2order,knownH3leading,knownH3middle,knownH3order,knownH4leading,knownH4middle,knownH4order,knownH5leading,knownH5middle,knownH5order,knownH6leading,knownH6middle,knownH6order,knownH7leading,knownH7middle,knownH7order,knownH8leading,knownH8middle,knownH8order,knownH9leading,knownH9middle,knownH9order,knownH10leading,knownH10middle,knownH10order,knownH11leading,knownH11middle,knownH11order,knownH12leading,knownH12middle,knownH12order,knownH13leading,knownH13middle,knownH13order,knownH14leading,knownH14middle,knownH14order,knownH15leading,knownH15middle,knownH15order,knownH16leading,knownH16middle,knownH16order,knownH17leading,knownH17middle,knownH17order,knownH18leading,knownH18middle,knownH18order,knownH19leading,knownH19middle,knownH19order,knownH20leading,knownH20middle,knownH20order,knownH21leading,knownH21middle,knownH21order,knownH22leading,knownH22middle,knownH22order,knownH23leading,knownH23middle,knownH23order,knownH24leading,knownH24middle,knownH24order,knownT0leading,knownT0middle,knownT0order,knownT1leading,knownT1middle,knownT1order,knownT2leading,knownT2middle,knownT2order,knownT3leading,knownT3middle,knownT3order,knownT4leading,knownT4middle,knownT4order,knownT5leading,knownT5middle,knownT5order,knownT6leading,knownT6middle,knownT6order,knownT7leading,knownT7middle,knownT7order,knownT8leading,knownT8middle,knownT8order,knownT9leading,knownT9middle,knownT9order,knownT10leading,knownT10middle,knownT10order,knownT11leading,knownT11middle,knownT11order,knownT12leading,knownT12middle,knownT12order,knownT13leading,knownT13middle,knownT13order,knownT14leading,knownT14middle,knownT14order,knownT15leading,knownT15middle,knownT15order,knownT16leading,knownT16middle,knownT16order,knownT17leading,knownT17middle,knownT17order,knownT18leading,knownT18middle,knownT18order,knownT19leading,knownT19middle,knownT19order,knownT20leading,knownT20middle,knownT20order,knownT21leading,knownT21middle,knownT21order,knownT22leading,knownT22middle,knownT22order,knownT23leading,knownT23middle,knownT23order,knownT24leading,knownT24middle,knownT24order,knownT25leading,knownT25middle,knownT25order,knownT26leading,knownT26middle,knownT26order,knownB0leading,knownB0middle,knownB0order,knownB1leading,knownB1middle,knownB1order,knownB2leading,knownB2middle,knownB2order,knownB3leading,knownB3middle,knownB3order,knownB4leading,knownB4middle,knownB4order,knownB5leading,knownB5middle,knownB5order,knownB6leading,knownB6middle,knownB6order,knownB7leading,knownB7middle,knownB7order,knownB8leading,knownB8middle,knownB8order,knownB9leading,knownB9middle,knownB9order,knownB10leading,knownB10middle,knownB10order,knownB11leading,knownB11middle,knownB11order,knownB12leading,knownB12middle,knownB12order,knownB13leading,knownB13middle,knownB13order,knownB14leading,knownB14middle,knownB14order,knownB15leading,knownB15middle,knownB15order,knownB16leading,knownB16middle,knownB16order,knownB17leading,knownB17middle,knownB17order,knownB18leading,knownB18middle,knownB18order,knownB19leading,knownB19middle,knownB19order,knownB20leading,knownB20middle,knownB20order,knownB21leading,knownB21middle,knownB21order,knownB22leading,knownB22middle,knownB22order,knownB23leading,knownB23middle,knownB23order,j0PaletteKind32,j0PaletteKind33,j0PaletteKind34,j0PaletteKind35,j0PaletteKind36,j0PaletteKind37,j0PaletteKind38,j0PaletteKind39,j0PaletteKind40,j0PaletteKind41,j0PaletteKind42,j0PaletteKind43,j0PaletteKind44,j0PaletteKind45,j0PaletteKind46,j0PaletteKind47,j0PaletteKind48,j0PaletteKind49,j0PaletteKind50,j0PaletteKind51,j0PaletteKind52,j0PaletteKind53,j0PaletteKind54,j0PaletteKind55,j0PaletteKind56,j0PaletteKind57,j0PaletteKind58,j0PaletteKind59,j0PaletteKind60,j0PaletteKind61,j0PaletteKind62,j0PaletteKind63,j0PaletteKind64,j0PaletteKind65,j0PaletteKind66,j0PaletteKind67,j0PaletteKind68,j0PaletteKind69,j0PaletteKind70,j0PaletteKind71,j0PaletteKind72,j0PaletteKind73,j0PaletteKind74,j0PaletteKind75,j0PaletteKind76,j0PaletteKind77,j0PaletteKind78,j0PaletteKind79,j0PaletteKind80,j0PaletteKind81,j0PaletteKind82,j0PaletteKind83,j0PaletteKind84,j0PaletteKind85,j0PaletteKind86,j0PaletteKind87,j0PaletteKind88,j0PaletteKind89,j0PaletteKind90,j0PaletteKind91,j0PaletteKind92,j0PaletteKind93,j0PaletteKind94,j0PaletteKind95,j0PaletteKind96,j0PaletteKind97] at budget
  try simp only [ordinalExt,ordinalH,ordinalT,ordinalB] at budget
  norm_num [AggregateWeights.measure,nodeShift,PositiveLedger.evenOrder,positiveRootBucketAt] at budget
  push_cast at budget
  linarith only [budget]
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint0

end Merged_BetaKernelPositiveModel0Wide126

-- merged module BetaKernelPositiveModel0Wide128
section Merged_BetaKernelPositiveModel0Wide128
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint0
open BetaKernelPositiveModel0Rows
open scoped Classical BigOperators
set_option maxHeartbeats 8500000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

private theorem semanticWide128 (x : ℕ→ℚ) (one : x 0=1) (h : (((x 97) + (x 99) + (x 100) + (x 103) + (x 105) + (x 108) + (x 110) + (x 112) + (x 113) + (x 115) + (x 117) + (x 118) + (x 121) + (x 123) + (x 126) + (x 131) + (x 132) + (x 133) + (x 134) + (x 135) + (x 136) + (x 137) + (x 138) + (x 139) + (x 140) + (x 141) + (x 142) + (x 143) + (x 144) + (x 145) + (x 146) + (x 147) + (x 148) + (x 149) + (x 150) + (x 151) + (x 152) + (x 153) + (x 154) + (x 155) + (x 156) + (x 162) + (x 168) + (x 174) + (x 180) + (x 186) + (x 192) + (x 198) + (x 204) + (x 210) + (x 216) + (x 222) + (x 228) + (x 234) + (x 240) + (x 246) + (x 252) + (x 258) + (x 264) + (x 270) + (x 276) + (x 308) + (x 309) + (x 310) + (x 311) + (x 312) + (x 313) + (x 314) + (x 315) + (x 316) + (x 317) + (x 318) + (x 319) + (x 320) + (x 321) + (x 322) + (x 323) + (x 324) + (x 325) + (x 326) + (x 327) + (x 328) + (x 329) + (x 330) + (x 331) + (x 332) + (x 333) + (x 334) + (x 335) + (x 341) + (x 347) + (x 353) + (x 359) + (x 365) + (x 371) + (x 377) + (x 383) + (x 389) + (x 395) + (x 401) + (x 407) + (x 413) + (x 419) + (x 425) + (x 431) + (x 437) + (x 443) + (x 449) + (x 455) + (x 489) + (x 490) + (x 491) + (x 492) + (x 493) + (x 494) + (x 495) + (x 496) + (x 497) + (x 498) + (x 499) + (x 500) + (x 501) + (x 502) + (x 503) + (x 504) + (x 505) + (x 506) + (x 507) + (x 508) + (x 509) + (x 510) + (x 511) + (x 512) + (x 513) + (x 519) + (x 525) + (x 531) + (x 537) + (x 543) + (x 549) + (x 555) + (x 561) + (x 567) + (x 573) + (x 579) + (x 585) + (x 591) + (x 597) + (x 603) + (x 609) + (x 615) + (x 621) + (x 627) + (x 633)) ≤ (((8 : ℚ) * (x 4)) + (x 5)))) :
    positiveBeta0.Holds x 128 := by
  change r128.Holds x
  norm_num [r128,Row.Holds,Form.eval,one]
  linarith only [h]

theorem packedWide128 {v : Fin 4} (P : PackedInput v) (hm : v=0) (table : Fin 49→ℚ)
    (budget : ((∑ i,(exteriorPalette i).sourceOrder*P.extPole i : ℤ):ℚ)+((∑ k,packedOriginalCount P k:ℤ):ℚ)≤8*P.scalar 4+P.scalar 5) : positiveBeta0.Holds (packedPoint P hm table) 128 := by
  subst v
  apply semanticWide128 (packedPoint P rfl table) (Table.overlay_zero Table.positiveBeta0.tableSlot table (packedBase P rfl))
  change (((packedPoint P rfl table 97) + (packedPoint P rfl table 99) + (packedPoint P rfl table 100) + (packedPoint P rfl table 103) + (packedPoint P rfl table 105) + (packedPoint P rfl table 108) + (packedPoint P rfl table 110) + (packedPoint P rfl table 112) + (packedPoint P rfl table 113) + (packedPoint P rfl table 115) + (packedPoint P rfl table 117) + (packedPoint P rfl table 118) + (packedPoint P rfl table 121) + (packedPoint P rfl table 123) + (packedPoint P rfl table 126) + (packedPoint P rfl table 131) + (packedPoint P rfl table 132) + (packedPoint P rfl table 133) + (packedPoint P rfl table 134) + (packedPoint P rfl table 135) + (packedPoint P rfl table 136) + (packedPoint P rfl table 137) + (packedPoint P rfl table 138) + (packedPoint P rfl table 139) + (packedPoint P rfl table 140) + (packedPoint P rfl table 141) + (packedPoint P rfl table 142) + (packedPoint P rfl table 143) + (packedPoint P rfl table 144) + (packedPoint P rfl table 145) + (packedPoint P rfl table 146) + (packedPoint P rfl table 147) + (packedPoint P rfl table 148) + (packedPoint P rfl table 149) + (packedPoint P rfl table 150) + (packedPoint P rfl table 151) + (packedPoint P rfl table 152) + (packedPoint P rfl table 153) + (packedPoint P rfl table 154) + (packedPoint P rfl table 155) + (packedPoint P rfl table 156) + (packedPoint P rfl table 162) + (packedPoint P rfl table 168) + (packedPoint P rfl table 174) + (packedPoint P rfl table 180) + (packedPoint P rfl table 186) + (packedPoint P rfl table 192) + (packedPoint P rfl table 198) + (packedPoint P rfl table 204) + (packedPoint P rfl table 210) + (packedPoint P rfl table 216) + (packedPoint P rfl table 222) + (packedPoint P rfl table 228) + (packedPoint P rfl table 234) + (packedPoint P rfl table 240) + (packedPoint P rfl table 246) + (packedPoint P rfl table 252) + (packedPoint P rfl table 258) + (packedPoint P rfl table 264) + (packedPoint P rfl table 270) + (packedPoint P rfl table 276) + (packedPoint P rfl table 308) + (packedPoint P rfl table 309) + (packedPoint P rfl table 310) + (packedPoint P rfl table 311) + (packedPoint P rfl table 312) + (packedPoint P rfl table 313) + (packedPoint P rfl table 314) + (packedPoint P rfl table 315) + (packedPoint P rfl table 316) + (packedPoint P rfl table 317) + (packedPoint P rfl table 318) + (packedPoint P rfl table 319) + (packedPoint P rfl table 320) + (packedPoint P rfl table 321) + (packedPoint P rfl table 322) + (packedPoint P rfl table 323) + (packedPoint P rfl table 324) + (packedPoint P rfl table 325) + (packedPoint P rfl table 326) + (packedPoint P rfl table 327) + (packedPoint P rfl table 328) + (packedPoint P rfl table 329) + (packedPoint P rfl table 330) + (packedPoint P rfl table 331) + (packedPoint P rfl table 332) + (packedPoint P rfl table 333) + (packedPoint P rfl table 334) + (packedPoint P rfl table 335) + (packedPoint P rfl table 341) + (packedPoint P rfl table 347) + (packedPoint P rfl table 353) + (packedPoint P rfl table 359) + (packedPoint P rfl table 365) + (packedPoint P rfl table 371) + (packedPoint P rfl table 377) + (packedPoint P rfl table 383) + (packedPoint P rfl table 389) + (packedPoint P rfl table 395) + (packedPoint P rfl table 401) + (packedPoint P rfl table 407) + (packedPoint P rfl table 413) + (packedPoint P rfl table 419) + (packedPoint P rfl table 425) + (packedPoint P rfl table 431) + (packedPoint P rfl table 437) + (packedPoint P rfl table 443) + (packedPoint P rfl table 449) + (packedPoint P rfl table 455) + (packedPoint P rfl table 489) + (packedPoint P rfl table 490) + (packedPoint P rfl table 491) + (packedPoint P rfl table 492) + (packedPoint P rfl table 493) + (packedPoint P rfl table 494) + (packedPoint P rfl table 495) + (packedPoint P rfl table 496) + (packedPoint P rfl table 497) + (packedPoint P rfl table 498) + (packedPoint P rfl table 499) + (packedPoint P rfl table 500) + (packedPoint P rfl table 501) + (packedPoint P rfl table 502) + (packedPoint P rfl table 503) + (packedPoint P rfl table 504) + (packedPoint P rfl table 505) + (packedPoint P rfl table 506) + (packedPoint P rfl table 507) + (packedPoint P rfl table 508) + (packedPoint P rfl table 509) + (packedPoint P rfl table 510) + (packedPoint P rfl table 511) + (packedPoint P rfl table 512) + (packedPoint P rfl table 513) + (packedPoint P rfl table 519) + (packedPoint P rfl table 525) + (packedPoint P rfl table 531) + (packedPoint P rfl table 537) + (packedPoint P rfl table 543) + (packedPoint P rfl table 549) + (packedPoint P rfl table 555) + (packedPoint P rfl table 561) + (packedPoint P rfl table 567) + (packedPoint P rfl table 573) + (packedPoint P rfl table 579) + (packedPoint P rfl table 585) + (packedPoint P rfl table 591) + (packedPoint P rfl table 597) + (packedPoint P rfl table 603) + (packedPoint P rfl table 609) + (packedPoint P rfl table 615) + (packedPoint P rfl table 621) + (packedPoint P rfl table 627) + (packedPoint P rfl table 633)) ≤ (((8 : ℚ) * (packedPoint P rfl table 4)) + (packedPoint P rfl table 5)))
  have at489 : packedPoint P rfl table 489=(P.nodeColumn .B ⟨0,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=489 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (489:ℕ)≠0),dite_eq_right none]
    rfl
  have at490 : packedPoint P rfl table 490=(P.nodeColumn .B ⟨1,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=490 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (490:ℕ)≠0),dite_eq_right none]
    rfl
  have at499 : packedPoint P rfl table 499=(P.nodeColumn .B ⟨10,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=499 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (499:ℕ)≠0),dite_eq_right none]
    rfl
  have at500 : packedPoint P rfl table 500=(P.nodeColumn .B ⟨11,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=500 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (500:ℕ)≠0),dite_eq_right none]
    rfl
  have at501 : packedPoint P rfl table 501=(P.nodeColumn .B ⟨12,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=501 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (501:ℕ)≠0),dite_eq_right none]
    rfl
  have at502 : packedPoint P rfl table 502=(P.nodeColumn .B ⟨13,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=502 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (502:ℕ)≠0),dite_eq_right none]
    rfl
  have at503 : packedPoint P rfl table 503=(P.nodeColumn .B ⟨14,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=503 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (503:ℕ)≠0),dite_eq_right none]
    rfl
  have at504 : packedPoint P rfl table 504=(P.nodeColumn .B ⟨15,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=504 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (504:ℕ)≠0),dite_eq_right none]
    rfl
  have at505 : packedPoint P rfl table 505=(P.nodeColumn .B ⟨16,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=505 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (505:ℕ)≠0),dite_eq_right none]
    rfl
  have at506 : packedPoint P rfl table 506=(P.nodeColumn .B ⟨17,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=506 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (506:ℕ)≠0),dite_eq_right none]
    rfl
  have at507 : packedPoint P rfl table 507=(P.nodeColumn .B ⟨18,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=507 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (507:ℕ)≠0),dite_eq_right none]
    rfl
  have at508 : packedPoint P rfl table 508=(P.nodeColumn .B ⟨19,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=508 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (508:ℕ)≠0),dite_eq_right none]
    rfl
  have at491 : packedPoint P rfl table 491=(P.nodeColumn .B ⟨2,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=491 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (491:ℕ)≠0),dite_eq_right none]
    rfl
  have at509 : packedPoint P rfl table 509=(P.nodeColumn .B ⟨20,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=509 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (509:ℕ)≠0),dite_eq_right none]
    rfl
  have at510 : packedPoint P rfl table 510=(P.nodeColumn .B ⟨21,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=510 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (510:ℕ)≠0),dite_eq_right none]
    rfl
  have at511 : packedPoint P rfl table 511=(P.nodeColumn .B ⟨22,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=511 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (511:ℕ)≠0),dite_eq_right none]
    rfl
  have at512 : packedPoint P rfl table 512=(P.nodeColumn .B ⟨23,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=512 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (512:ℕ)≠0),dite_eq_right none]
    rfl
  have at492 : packedPoint P rfl table 492=(P.nodeColumn .B ⟨3,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=492 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (492:ℕ)≠0),dite_eq_right none]
    rfl
  have at493 : packedPoint P rfl table 493=(P.nodeColumn .B ⟨4,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=493 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (493:ℕ)≠0),dite_eq_right none]
    rfl
  have at494 : packedPoint P rfl table 494=(P.nodeColumn .B ⟨5,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=494 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (494:ℕ)≠0),dite_eq_right none]
    rfl
  have at495 : packedPoint P rfl table 495=(P.nodeColumn .B ⟨6,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=495 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (495:ℕ)≠0),dite_eq_right none]
    rfl
  have at496 : packedPoint P rfl table 496=(P.nodeColumn .B ⟨7,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=496 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (496:ℕ)≠0),dite_eq_right none]
    rfl
  have at497 : packedPoint P rfl table 497=(P.nodeColumn .B ⟨8,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=497 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (497:ℕ)≠0),dite_eq_right none]
    rfl
  have at498 : packedPoint P rfl table 498=(P.nodeColumn .B ⟨9,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=498 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (498:ℕ)≠0),dite_eq_right none]
    rfl
  have at131 : packedPoint P rfl table 131=(P.nodeColumn .H ⟨0,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=131 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (131:ℕ)≠0),dite_eq_right none]
    rfl
  have at132 : packedPoint P rfl table 132=(P.nodeColumn .H ⟨1,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=132 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (132:ℕ)≠0),dite_eq_right none]
    rfl
  have at141 : packedPoint P rfl table 141=(P.nodeColumn .H ⟨10,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=141 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (141:ℕ)≠0),dite_eq_right none]
    rfl
  have at142 : packedPoint P rfl table 142=(P.nodeColumn .H ⟨11,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=142 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (142:ℕ)≠0),dite_eq_right none]
    rfl
  have at143 : packedPoint P rfl table 143=(P.nodeColumn .H ⟨12,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=143 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (143:ℕ)≠0),dite_eq_right none]
    rfl
  have at144 : packedPoint P rfl table 144=(P.nodeColumn .H ⟨13,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=144 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (144:ℕ)≠0),dite_eq_right none]
    rfl
  have at145 : packedPoint P rfl table 145=(P.nodeColumn .H ⟨14,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=145 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (145:ℕ)≠0),dite_eq_right none]
    rfl
  have at146 : packedPoint P rfl table 146=(P.nodeColumn .H ⟨15,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=146 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (146:ℕ)≠0),dite_eq_right none]
    rfl
  have at147 : packedPoint P rfl table 147=(P.nodeColumn .H ⟨16,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=147 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (147:ℕ)≠0),dite_eq_right none]
    rfl
  have at148 : packedPoint P rfl table 148=(P.nodeColumn .H ⟨17,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=148 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (148:ℕ)≠0),dite_eq_right none]
    rfl
  have at149 : packedPoint P rfl table 149=(P.nodeColumn .H ⟨18,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=149 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (149:ℕ)≠0),dite_eq_right none]
    rfl
  have at150 : packedPoint P rfl table 150=(P.nodeColumn .H ⟨19,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=150 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (150:ℕ)≠0),dite_eq_right none]
    rfl
  have at133 : packedPoint P rfl table 133=(P.nodeColumn .H ⟨2,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=133 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (133:ℕ)≠0),dite_eq_right none]
    rfl
  have at151 : packedPoint P rfl table 151=(P.nodeColumn .H ⟨20,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=151 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (151:ℕ)≠0),dite_eq_right none]
    rfl
  have at152 : packedPoint P rfl table 152=(P.nodeColumn .H ⟨21,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=152 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (152:ℕ)≠0),dite_eq_right none]
    rfl
  have at153 : packedPoint P rfl table 153=(P.nodeColumn .H ⟨22,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=153 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (153:ℕ)≠0),dite_eq_right none]
    rfl
  have at154 : packedPoint P rfl table 154=(P.nodeColumn .H ⟨23,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=154 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (154:ℕ)≠0),dite_eq_right none]
    rfl
  have at155 : packedPoint P rfl table 155=(P.nodeColumn .H ⟨24,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=155 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (155:ℕ)≠0),dite_eq_right none]
    rfl
  have at134 : packedPoint P rfl table 134=(P.nodeColumn .H ⟨3,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=134 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (134:ℕ)≠0),dite_eq_right none]
    rfl
  have at135 : packedPoint P rfl table 135=(P.nodeColumn .H ⟨4,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=135 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (135:ℕ)≠0),dite_eq_right none]
    rfl
  have at136 : packedPoint P rfl table 136=(P.nodeColumn .H ⟨5,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=136 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (136:ℕ)≠0),dite_eq_right none]
    rfl
  have at137 : packedPoint P rfl table 137=(P.nodeColumn .H ⟨6,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=137 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (137:ℕ)≠0),dite_eq_right none]
    rfl
  have at138 : packedPoint P rfl table 138=(P.nodeColumn .H ⟨7,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=138 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (138:ℕ)≠0),dite_eq_right none]
    rfl
  have at139 : packedPoint P rfl table 139=(P.nodeColumn .H ⟨8,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=139 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (139:ℕ)≠0),dite_eq_right none]
    rfl
  have at140 : packedPoint P rfl table 140=(P.nodeColumn .H ⟨9,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=140 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (140:ℕ)≠0),dite_eq_right none]
    rfl
  have at308 : packedPoint P rfl table 308=(P.nodeColumn .T ⟨0,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=308 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (308:ℕ)≠0),dite_eq_right none]
    rfl
  have at309 : packedPoint P rfl table 309=(P.nodeColumn .T ⟨1,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=309 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (309:ℕ)≠0),dite_eq_right none]
    rfl
  have at318 : packedPoint P rfl table 318=(P.nodeColumn .T ⟨10,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=318 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (318:ℕ)≠0),dite_eq_right none]
    rfl
  have at319 : packedPoint P rfl table 319=(P.nodeColumn .T ⟨11,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=319 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (319:ℕ)≠0),dite_eq_right none]
    rfl
  have at320 : packedPoint P rfl table 320=(P.nodeColumn .T ⟨12,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=320 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (320:ℕ)≠0),dite_eq_right none]
    rfl
  have at321 : packedPoint P rfl table 321=(P.nodeColumn .T ⟨13,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=321 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (321:ℕ)≠0),dite_eq_right none]
    rfl
  have at322 : packedPoint P rfl table 322=(P.nodeColumn .T ⟨14,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=322 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (322:ℕ)≠0),dite_eq_right none]
    rfl
  have at323 : packedPoint P rfl table 323=(P.nodeColumn .T ⟨15,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=323 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (323:ℕ)≠0),dite_eq_right none]
    rfl
  have at324 : packedPoint P rfl table 324=(P.nodeColumn .T ⟨16,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=324 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (324:ℕ)≠0),dite_eq_right none]
    rfl
  have at325 : packedPoint P rfl table 325=(P.nodeColumn .T ⟨17,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=325 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (325:ℕ)≠0),dite_eq_right none]
    rfl
  have at326 : packedPoint P rfl table 326=(P.nodeColumn .T ⟨18,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=326 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (326:ℕ)≠0),dite_eq_right none]
    rfl
  have at327 : packedPoint P rfl table 327=(P.nodeColumn .T ⟨19,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=327 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (327:ℕ)≠0),dite_eq_right none]
    rfl
  have at310 : packedPoint P rfl table 310=(P.nodeColumn .T ⟨2,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=310 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (310:ℕ)≠0),dite_eq_right none]
    rfl
  have at328 : packedPoint P rfl table 328=(P.nodeColumn .T ⟨20,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=328 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (328:ℕ)≠0),dite_eq_right none]
    rfl
  have at329 : packedPoint P rfl table 329=(P.nodeColumn .T ⟨21,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=329 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (329:ℕ)≠0),dite_eq_right none]
    rfl
  have at330 : packedPoint P rfl table 330=(P.nodeColumn .T ⟨22,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=330 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (330:ℕ)≠0),dite_eq_right none]
    rfl
  have at331 : packedPoint P rfl table 331=(P.nodeColumn .T ⟨23,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=331 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (331:ℕ)≠0),dite_eq_right none]
    rfl
  have at332 : packedPoint P rfl table 332=(P.nodeColumn .T ⟨24,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=332 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (332:ℕ)≠0),dite_eq_right none]
    rfl
  have at333 : packedPoint P rfl table 333=(P.nodeColumn .T ⟨25,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=333 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (333:ℕ)≠0),dite_eq_right none]
    rfl
  have at334 : packedPoint P rfl table 334=(P.nodeColumn .T ⟨26,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=334 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (334:ℕ)≠0),dite_eq_right none]
    rfl
  have at311 : packedPoint P rfl table 311=(P.nodeColumn .T ⟨3,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=311 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (311:ℕ)≠0),dite_eq_right none]
    rfl
  have at312 : packedPoint P rfl table 312=(P.nodeColumn .T ⟨4,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=312 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (312:ℕ)≠0),dite_eq_right none]
    rfl
  have at313 : packedPoint P rfl table 313=(P.nodeColumn .T ⟨5,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=313 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (313:ℕ)≠0),dite_eq_right none]
    rfl
  have at314 : packedPoint P rfl table 314=(P.nodeColumn .T ⟨6,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=314 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (314:ℕ)≠0),dite_eq_right none]
    rfl
  have at315 : packedPoint P rfl table 315=(P.nodeColumn .T ⟨7,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=315 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (315:ℕ)≠0),dite_eq_right none]
    rfl
  have at316 : packedPoint P rfl table 316=(P.nodeColumn .T ⟨8,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=316 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (316:ℕ)≠0),dite_eq_right none]
    rfl
  have at317 : packedPoint P rfl table 317=(P.nodeColumn .T ⟨9,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=317 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (317:ℕ)≠0),dite_eq_right none]
    rfl
  have at4 : packedPoint P rfl table 4=P.scalar 4 := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=4 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (4:ℕ)≠0),dite_eq_right none]
    rfl
  have at5 : packedPoint P rfl table 5=P.scalar 5 := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=5 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (5:ℕ)≠0),dite_eq_right none]
    rfl
  have at543 : packedPoint P rfl table 543=((P.originalBucket .largeOrder 2 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=543 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (543:ℕ)≠0),dite_eq_right none]
    rfl
  have at537 : packedPoint P rfl table 537=((P.originalBucket .highPole 2 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=537 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (537:ℕ)≠0),dite_eq_right none]
    rfl
  have at531 : packedPoint P rfl table 531=((P.originalBucket .remainder 2 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=531 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (531:ℕ)≠0),dite_eq_right none]
    rfl
  have at561 : packedPoint P rfl table 561=((P.originalBucket .largeOrder 2 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=561 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (561:ℕ)≠0),dite_eq_right none]
    rfl
  have at555 : packedPoint P rfl table 555=((P.originalBucket .highPole 2 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=555 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (555:ℕ)≠0),dite_eq_right none]
    rfl
  have at549 : packedPoint P rfl table 549=((P.originalBucket .remainder 2 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=549 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (549:ℕ)≠0),dite_eq_right none]
    rfl
  have at579 : packedPoint P rfl table 579=((P.originalBucket .largeOrder 2 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=579 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (579:ℕ)≠0),dite_eq_right none]
    rfl
  have at573 : packedPoint P rfl table 573=((P.originalBucket .highPole 2 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=573 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (573:ℕ)≠0),dite_eq_right none]
    rfl
  have at567 : packedPoint P rfl table 567=((P.originalBucket .remainder 2 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=567 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (567:ℕ)≠0),dite_eq_right none]
    rfl
  have at597 : packedPoint P rfl table 597=((P.originalBucket .largeOrder 2 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=597 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (597:ℕ)≠0),dite_eq_right none]
    rfl
  have at591 : packedPoint P rfl table 591=((P.originalBucket .highPole 2 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=591 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (591:ℕ)≠0),dite_eq_right none]
    rfl
  have at585 : packedPoint P rfl table 585=((P.originalBucket .remainder 2 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=585 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (585:ℕ)≠0),dite_eq_right none]
    rfl
  have at615 : packedPoint P rfl table 615=((P.originalBucket .largeOrder 2 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=615 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (615:ℕ)≠0),dite_eq_right none]
    rfl
  have at609 : packedPoint P rfl table 609=((P.originalBucket .highPole 2 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=609 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (609:ℕ)≠0),dite_eq_right none]
    rfl
  have at603 : packedPoint P rfl table 603=((P.originalBucket .remainder 2 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=603 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (603:ℕ)≠0),dite_eq_right none]
    rfl
  have at633 : packedPoint P rfl table 633=((P.originalBucket .largeOrder 2 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=633 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (633:ℕ)≠0),dite_eq_right none]
    rfl
  have at627 : packedPoint P rfl table 627=((P.originalBucket .highPole 2 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=627 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (627:ℕ)≠0),dite_eq_right none]
    rfl
  have at621 : packedPoint P rfl table 621=((P.originalBucket .remainder 2 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=621 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (621:ℕ)≠0),dite_eq_right none]
    rfl
  have at525 : packedPoint P rfl table 525=((P.originalBucket .largeOrder 2 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=525 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (525:ℕ)≠0),dite_eq_right none]
    rfl
  have at519 : packedPoint P rfl table 519=((P.originalBucket .highPole 2 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=519 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (519:ℕ)≠0),dite_eq_right none]
    rfl
  have at513 : packedPoint P rfl table 513=((P.originalBucket .remainder 2 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=513 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (513:ℕ)≠0),dite_eq_right none]
    rfl
  have at186 : packedPoint P rfl table 186=((P.originalBucket .largeOrder 0 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=186 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (186:ℕ)≠0),dite_eq_right none]
    rfl
  have at180 : packedPoint P rfl table 180=((P.originalBucket .highPole 0 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=180 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (180:ℕ)≠0),dite_eq_right none]
    rfl
  have at174 : packedPoint P rfl table 174=((P.originalBucket .remainder 0 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=174 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (174:ℕ)≠0),dite_eq_right none]
    rfl
  have at204 : packedPoint P rfl table 204=((P.originalBucket .largeOrder 0 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=204 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (204:ℕ)≠0),dite_eq_right none]
    rfl
  have at198 : packedPoint P rfl table 198=((P.originalBucket .highPole 0 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=198 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (198:ℕ)≠0),dite_eq_right none]
    rfl
  have at192 : packedPoint P rfl table 192=((P.originalBucket .remainder 0 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=192 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (192:ℕ)≠0),dite_eq_right none]
    rfl
  have at168 : packedPoint P rfl table 168=((P.originalBucket .largeOrder 0 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=168 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (168:ℕ)≠0),dite_eq_right none]
    rfl
  have at162 : packedPoint P rfl table 162=((P.originalBucket .highPole 0 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=162 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (162:ℕ)≠0),dite_eq_right none]
    rfl
  have at156 : packedPoint P rfl table 156=((P.originalBucket .remainder 0 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=156 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (156:ℕ)≠0),dite_eq_right none]
    rfl
  have at222 : packedPoint P rfl table 222=((P.originalBucket .largeOrder 0 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=222 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (222:ℕ)≠0),dite_eq_right none]
    rfl
  have at216 : packedPoint P rfl table 216=((P.originalBucket .highPole 0 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=216 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (216:ℕ)≠0),dite_eq_right none]
    rfl
  have at210 : packedPoint P rfl table 210=((P.originalBucket .remainder 0 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=210 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (210:ℕ)≠0),dite_eq_right none]
    rfl
  have at240 : packedPoint P rfl table 240=((P.originalBucket .largeOrder 0 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=240 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (240:ℕ)≠0),dite_eq_right none]
    rfl
  have at234 : packedPoint P rfl table 234=((P.originalBucket .highPole 0 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=234 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (234:ℕ)≠0),dite_eq_right none]
    rfl
  have at228 : packedPoint P rfl table 228=((P.originalBucket .remainder 0 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=228 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (228:ℕ)≠0),dite_eq_right none]
    rfl
  have at258 : packedPoint P rfl table 258=((P.originalBucket .largeOrder 0 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=258 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (258:ℕ)≠0),dite_eq_right none]
    rfl
  have at252 : packedPoint P rfl table 252=((P.originalBucket .highPole 0 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=252 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (252:ℕ)≠0),dite_eq_right none]
    rfl
  have at246 : packedPoint P rfl table 246=((P.originalBucket .remainder 0 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=246 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (246:ℕ)≠0),dite_eq_right none]
    rfl
  have at276 : packedPoint P rfl table 276=((P.originalBucket .largeOrder 0 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=276 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (276:ℕ)≠0),dite_eq_right none]
    rfl
  have at270 : packedPoint P rfl table 270=((P.originalBucket .highPole 0 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=270 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (270:ℕ)≠0),dite_eq_right none]
    rfl
  have at264 : packedPoint P rfl table 264=((P.originalBucket .remainder 0 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=264 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (264:ℕ)≠0),dite_eq_right none]
    rfl
  have at365 : packedPoint P rfl table 365=((P.originalBucket .largeOrder 1 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=365 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (365:ℕ)≠0),dite_eq_right none]
    rfl
  have at359 : packedPoint P rfl table 359=((P.originalBucket .highPole 1 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=359 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (359:ℕ)≠0),dite_eq_right none]
    rfl
  have at353 : packedPoint P rfl table 353=((P.originalBucket .remainder 1 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=353 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (353:ℕ)≠0),dite_eq_right none]
    rfl
  have at383 : packedPoint P rfl table 383=((P.originalBucket .largeOrder 1 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=383 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (383:ℕ)≠0),dite_eq_right none]
    rfl
  have at377 : packedPoint P rfl table 377=((P.originalBucket .highPole 1 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=377 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (377:ℕ)≠0),dite_eq_right none]
    rfl
  have at371 : packedPoint P rfl table 371=((P.originalBucket .remainder 1 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=371 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (371:ℕ)≠0),dite_eq_right none]
    rfl
  have at347 : packedPoint P rfl table 347=((P.originalBucket .largeOrder 1 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=347 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (347:ℕ)≠0),dite_eq_right none]
    rfl
  have at341 : packedPoint P rfl table 341=((P.originalBucket .highPole 1 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=341 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (341:ℕ)≠0),dite_eq_right none]
    rfl
  have at335 : packedPoint P rfl table 335=((P.originalBucket .remainder 1 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=335 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (335:ℕ)≠0),dite_eq_right none]
    rfl
  have at401 : packedPoint P rfl table 401=((P.originalBucket .largeOrder 1 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=401 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (401:ℕ)≠0),dite_eq_right none]
    rfl
  have at395 : packedPoint P rfl table 395=((P.originalBucket .highPole 1 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=395 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (395:ℕ)≠0),dite_eq_right none]
    rfl
  have at389 : packedPoint P rfl table 389=((P.originalBucket .remainder 1 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=389 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (389:ℕ)≠0),dite_eq_right none]
    rfl
  have at419 : packedPoint P rfl table 419=((P.originalBucket .largeOrder 1 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=419 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (419:ℕ)≠0),dite_eq_right none]
    rfl
  have at413 : packedPoint P rfl table 413=((P.originalBucket .highPole 1 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=413 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (413:ℕ)≠0),dite_eq_right none]
    rfl
  have at407 : packedPoint P rfl table 407=((P.originalBucket .remainder 1 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=407 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (407:ℕ)≠0),dite_eq_right none]
    rfl
  have at437 : packedPoint P rfl table 437=((P.originalBucket .largeOrder 1 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=437 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (437:ℕ)≠0),dite_eq_right none]
    rfl
  have at431 : packedPoint P rfl table 431=((P.originalBucket .highPole 1 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=431 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (431:ℕ)≠0),dite_eq_right none]
    rfl
  have at425 : packedPoint P rfl table 425=((P.originalBucket .remainder 1 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=425 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (425:ℕ)≠0),dite_eq_right none]
    rfl
  have at455 : packedPoint P rfl table 455=((P.originalBucket .largeOrder 1 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=455 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (455:ℕ)≠0),dite_eq_right none]
    rfl
  have at449 : packedPoint P rfl table 449=((P.originalBucket .highPole 1 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=449 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (449:ℕ)≠0),dite_eq_right none]
    rfl
  have at443 : packedPoint P rfl table 443=((P.originalBucket .remainder 1 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=443 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (443:ℕ)≠0),dite_eq_right none]
    rfl
  have at105 : packedPoint P rfl table 105=(P.extPole 10 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=105 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (105:ℕ)≠0),dite_eq_right none]
    rfl
  have at108 : packedPoint P rfl table 108=(P.extPole 13 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=108 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (108:ℕ)≠0),dite_eq_right none]
    rfl
  have at110 : packedPoint P rfl table 110=(P.extPole 15 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=110 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (110:ℕ)≠0),dite_eq_right none]
    rfl
  have at112 : packedPoint P rfl table 112=(P.extPole 17 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=112 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (112:ℕ)≠0),dite_eq_right none]
    rfl
  have at113 : packedPoint P rfl table 113=(P.extPole 18 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=113 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (113:ℕ)≠0),dite_eq_right none]
    rfl
  have at97 : packedPoint P rfl table 97=(P.extPole 2 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=97 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (97:ℕ)≠0),dite_eq_right none]
    rfl
  have at115 : packedPoint P rfl table 115=(P.extPole 20 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=115 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (115:ℕ)≠0),dite_eq_right none]
    rfl
  have at117 : packedPoint P rfl table 117=(P.extPole 22 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=117 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (117:ℕ)≠0),dite_eq_right none]
    rfl
  have at118 : packedPoint P rfl table 118=(P.extPole 23 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=118 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (118:ℕ)≠0),dite_eq_right none]
    rfl
  have at121 : packedPoint P rfl table 121=(P.extPole 26 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=121 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (121:ℕ)≠0),dite_eq_right none]
    rfl
  have at123 : packedPoint P rfl table 123=(P.extPole 28 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=123 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (123:ℕ)≠0),dite_eq_right none]
    rfl
  have at126 : packedPoint P rfl table 126=(P.extPole 31 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=126 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (126:ℕ)≠0),dite_eq_right none]
    rfl
  have at99 : packedPoint P rfl table 99=(P.extPole 4 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=99 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (99:ℕ)≠0),dite_eq_right none]
    rfl
  have at100 : packedPoint P rfl table 100=(P.extPole 5 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=100 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (100:ℕ)≠0),dite_eq_right none]
    rfl
  have at103 : packedPoint P rfl table 103=(P.extPole 8 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=103 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (103:ℕ)≠0),dite_eq_right none]
    rfl
  simp only [at489,at490,at499,at500,at501,at502,at503,at504,at505,at506,at507,at508,at491,at509,at510,at511,at512,at492,at493,at494,at495,at496,at497,at498,at131,at132,at141,at142,at143,at144,at145,at146,at147,at148,at149,at150,at133,at151,at152,at153,at154,at155,at134,at135,at136,at137,at138,at139,at140,at308,at309,at318,at319,at320,at321,at322,at323,at324,at325,at326,at327,at310,at328,at329,at330,at331,at332,at333,at334,at311,at312,at313,at314,at315,at316,at317,at4,at5,at543,at537,at531,at561,at555,at549,at579,at573,at567,at597,at591,at585,at615,at609,at603,at633,at627,at621,at525,at519,at513,at186,at180,at174,at204,at198,at192,at168,at162,at156,at222,at216,at210,at240,at234,at228,at258,at252,at246,at276,at270,at264,at365,at359,at353,at383,at377,at371,at347,at341,at335,at401,at395,at389,at419,at413,at407,at437,at431,at425,at455,at449,at443,at105,at108,at110,at112,at113,at97,at115,at117,at118,at121,at123,at126,at99,at100,at103]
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
  try simp only [sum_fin3,sum_fin7,sum_fin32,sum_fin66,finiteSum24,finiteSum25,finiteSum27] at budget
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
  try rw [asNumeral32_29] at budget
  try rw [asNumeral66_29] at budget
  try rw [asNumeral32_28] at budget
  try rw [asNumeral66_28] at budget
  try rw [asNumeral32_27] at budget
  try rw [asNumeral66_27] at budget
  try rw [asNumeral27_26] at budget
  try rw [asNumeral32_26] at budget
  try rw [asNumeral66_26] at budget
  try rw [asNumeral27_25] at budget
  try rw [asNumeral32_25] at budget
  try rw [asNumeral66_25] at budget
  try rw [asNumeral25_24] at budget
  try rw [asNumeral27_24] at budget
  try rw [asNumeral32_24] at budget
  try rw [asNumeral66_24] at budget
  try rw [asNumeral24_23] at budget
  try rw [asNumeral25_23] at budget
  try rw [asNumeral27_23] at budget
  try rw [asNumeral32_23] at budget
  try rw [asNumeral66_23] at budget
  try rw [asNumeral24_22] at budget
  try rw [asNumeral25_22] at budget
  try rw [asNumeral27_22] at budget
  try rw [asNumeral32_22] at budget
  try rw [asNumeral66_22] at budget
  try rw [asNumeral24_21] at budget
  try rw [asNumeral25_21] at budget
  try rw [asNumeral27_21] at budget
  try rw [asNumeral32_21] at budget
  try rw [asNumeral66_21] at budget
  try rw [asNumeral24_20] at budget
  try rw [asNumeral25_20] at budget
  try rw [asNumeral27_20] at budget
  try rw [asNumeral32_20] at budget
  try rw [asNumeral66_20] at budget
  try rw [asNumeral24_19] at budget
  try rw [asNumeral25_19] at budget
  try rw [asNumeral27_19] at budget
  try rw [asNumeral32_19] at budget
  try rw [asNumeral66_19] at budget
  try rw [asNumeral24_18] at budget
  try rw [asNumeral25_18] at budget
  try rw [asNumeral27_18] at budget
  try rw [asNumeral32_18] at budget
  try rw [asNumeral66_18] at budget
  try rw [asNumeral24_17] at budget
  try rw [asNumeral25_17] at budget
  try rw [asNumeral27_17] at budget
  try rw [asNumeral32_17] at budget
  try rw [asNumeral66_17] at budget
  try rw [asNumeral24_16] at budget
  try rw [asNumeral25_16] at budget
  try rw [asNumeral27_16] at budget
  try rw [asNumeral32_16] at budget
  try rw [asNumeral66_16] at budget
  try rw [asNumeral24_15] at budget
  try rw [asNumeral25_15] at budget
  try rw [asNumeral27_15] at budget
  try rw [asNumeral32_15] at budget
  try rw [asNumeral66_15] at budget
  try rw [asNumeral24_14] at budget
  try rw [asNumeral25_14] at budget
  try rw [asNumeral27_14] at budget
  try rw [asNumeral32_14] at budget
  try rw [asNumeral66_14] at budget
  try rw [asNumeral24_13] at budget
  try rw [asNumeral25_13] at budget
  try rw [asNumeral27_13] at budget
  try rw [asNumeral32_13] at budget
  try rw [asNumeral66_13] at budget
  try rw [asNumeral24_12] at budget
  try rw [asNumeral25_12] at budget
  try rw [asNumeral27_12] at budget
  try rw [asNumeral32_12] at budget
  try rw [asNumeral66_12] at budget
  try rw [asNumeral24_11] at budget
  try rw [asNumeral25_11] at budget
  try rw [asNumeral27_11] at budget
  try rw [asNumeral32_11] at budget
  try rw [asNumeral66_11] at budget
  try rw [asNumeral24_10] at budget
  try rw [asNumeral25_10] at budget
  try rw [asNumeral27_10] at budget
  try rw [asNumeral32_10] at budget
  try rw [asNumeral66_10] at budget
  try rw [asNumeral24_9] at budget
  try rw [asNumeral25_9] at budget
  try rw [asNumeral27_9] at budget
  try rw [asNumeral32_9] at budget
  try rw [asNumeral66_9] at budget
  try rw [asNumeral24_8] at budget
  try rw [asNumeral25_8] at budget
  try rw [asNumeral27_8] at budget
  try rw [asNumeral32_8] at budget
  try rw [asNumeral66_8] at budget
  try rw [asNumeral24_7] at budget
  try rw [asNumeral25_7] at budget
  try rw [asNumeral27_7] at budget
  try rw [asNumeral32_7] at budget
  try rw [asNumeral66_7] at budget
  try rw [asNumeral7_6] at budget
  try rw [asNumeral24_6] at budget
  try rw [asNumeral25_6] at budget
  try rw [asNumeral27_6] at budget
  try rw [asNumeral32_6] at budget
  try rw [asNumeral66_6] at budget
  try rw [asNumeral7_5] at budget
  try rw [asNumeral24_5] at budget
  try rw [asNumeral25_5] at budget
  try rw [asNumeral27_5] at budget
  try rw [asNumeral32_5] at budget
  try rw [asNumeral66_5] at budget
  try rw [asNumeral7_4] at budget
  try rw [asNumeral24_4] at budget
  try rw [asNumeral25_4] at budget
  try rw [asNumeral27_4] at budget
  try rw [asNumeral32_4] at budget
  try rw [asNumeral66_4] at budget
  try rw [asNumeral7_3] at budget
  try rw [asNumeral24_3] at budget
  try rw [asNumeral25_3] at budget
  try rw [asNumeral27_3] at budget
  try rw [asNumeral32_3] at budget
  try rw [asNumeral66_3] at budget
  try rw [asNumeral3_2] at budget
  try rw [asNumeral7_2] at budget
  try rw [asNumeral24_2] at budget
  try rw [asNumeral25_2] at budget
  try rw [asNumeral27_2] at budget
  try rw [asNumeral32_2] at budget
  try rw [asNumeral66_2] at budget
  try rw [asNumeral3_1] at budget
  try rw [asNumeral7_1] at budget
  try rw [asNumeral24_1] at budget
  try rw [asNumeral25_1] at budget
  try rw [asNumeral27_1] at budget
  try rw [asNumeral32_1] at budget
  try rw [asNumeral66_1] at budget
  try simp only [knownExt0leading,knownExt0middle,knownExt0order,knownExt1leading,knownExt1middle,knownExt1order,knownExt2leading,knownExt2middle,knownExt2order,knownExt3leading,knownExt3middle,knownExt3order,knownExt4leading,knownExt4middle,knownExt4order,knownExt5leading,knownExt5middle,knownExt5order,knownExt6leading,knownExt6middle,knownExt6order,knownExt7leading,knownExt7middle,knownExt7order,knownExt8leading,knownExt8middle,knownExt8order,knownExt9leading,knownExt9middle,knownExt9order,knownExt10leading,knownExt10middle,knownExt10order,knownExt11leading,knownExt11middle,knownExt11order,knownExt12leading,knownExt12middle,knownExt12order,knownExt13leading,knownExt13middle,knownExt13order,knownExt14leading,knownExt14middle,knownExt14order,knownExt15leading,knownExt15middle,knownExt15order,knownExt16leading,knownExt16middle,knownExt16order,knownExt17leading,knownExt17middle,knownExt17order,knownExt18leading,knownExt18middle,knownExt18order,knownExt19leading,knownExt19middle,knownExt19order,knownExt20leading,knownExt20middle,knownExt20order,knownExt21leading,knownExt21middle,knownExt21order,knownExt22leading,knownExt22middle,knownExt22order,knownExt23leading,knownExt23middle,knownExt23order,knownExt24leading,knownExt24middle,knownExt24order,knownExt25leading,knownExt25middle,knownExt25order,knownExt26leading,knownExt26middle,knownExt26order,knownH0leading,knownH0middle,knownH0order,knownH1leading,knownH1middle,knownH1order,knownH2leading,knownH2middle,knownH2order,knownH3leading,knownH3middle,knownH3order,knownH4leading,knownH4middle,knownH4order,knownH5leading,knownH5middle,knownH5order,knownH6leading,knownH6middle,knownH6order,knownH7leading,knownH7middle,knownH7order,knownH8leading,knownH8middle,knownH8order,knownH9leading,knownH9middle,knownH9order,knownH10leading,knownH10middle,knownH10order,knownH11leading,knownH11middle,knownH11order,knownH12leading,knownH12middle,knownH12order,knownH13leading,knownH13middle,knownH13order,knownH14leading,knownH14middle,knownH14order,knownH15leading,knownH15middle,knownH15order,knownH16leading,knownH16middle,knownH16order,knownH17leading,knownH17middle,knownH17order,knownH18leading,knownH18middle,knownH18order,knownH19leading,knownH19middle,knownH19order,knownH20leading,knownH20middle,knownH20order,knownH21leading,knownH21middle,knownH21order,knownH22leading,knownH22middle,knownH22order,knownH23leading,knownH23middle,knownH23order,knownH24leading,knownH24middle,knownH24order,knownT0leading,knownT0middle,knownT0order,knownT1leading,knownT1middle,knownT1order,knownT2leading,knownT2middle,knownT2order,knownT3leading,knownT3middle,knownT3order,knownT4leading,knownT4middle,knownT4order,knownT5leading,knownT5middle,knownT5order,knownT6leading,knownT6middle,knownT6order,knownT7leading,knownT7middle,knownT7order,knownT8leading,knownT8middle,knownT8order,knownT9leading,knownT9middle,knownT9order,knownT10leading,knownT10middle,knownT10order,knownT11leading,knownT11middle,knownT11order,knownT12leading,knownT12middle,knownT12order,knownT13leading,knownT13middle,knownT13order,knownT14leading,knownT14middle,knownT14order,knownT15leading,knownT15middle,knownT15order,knownT16leading,knownT16middle,knownT16order,knownT17leading,knownT17middle,knownT17order,knownT18leading,knownT18middle,knownT18order,knownT19leading,knownT19middle,knownT19order,knownT20leading,knownT20middle,knownT20order,knownT21leading,knownT21middle,knownT21order,knownT22leading,knownT22middle,knownT22order,knownT23leading,knownT23middle,knownT23order,knownT24leading,knownT24middle,knownT24order,knownT25leading,knownT25middle,knownT25order,knownT26leading,knownT26middle,knownT26order,knownB0leading,knownB0middle,knownB0order,knownB1leading,knownB1middle,knownB1order,knownB2leading,knownB2middle,knownB2order,knownB3leading,knownB3middle,knownB3order,knownB4leading,knownB4middle,knownB4order,knownB5leading,knownB5middle,knownB5order,knownB6leading,knownB6middle,knownB6order,knownB7leading,knownB7middle,knownB7order,knownB8leading,knownB8middle,knownB8order,knownB9leading,knownB9middle,knownB9order,knownB10leading,knownB10middle,knownB10order,knownB11leading,knownB11middle,knownB11order,knownB12leading,knownB12middle,knownB12order,knownB13leading,knownB13middle,knownB13order,knownB14leading,knownB14middle,knownB14order,knownB15leading,knownB15middle,knownB15order,knownB16leading,knownB16middle,knownB16order,knownB17leading,knownB17middle,knownB17order,knownB18leading,knownB18middle,knownB18order,knownB19leading,knownB19middle,knownB19order,knownB20leading,knownB20middle,knownB20order,knownB21leading,knownB21middle,knownB21order,knownB22leading,knownB22middle,knownB22order,knownB23leading,knownB23middle,knownB23order,j0PaletteSourceorder0,j0PaletteSourceorder1,j0PaletteSourceorder2,j0PaletteSourceorder3,j0PaletteSourceorder4,j0PaletteSourceorder5,j0PaletteSourceorder6,j0PaletteSourceorder7,j0PaletteSourceorder8,j0PaletteSourceorder9,j0PaletteSourceorder10,j0PaletteSourceorder11,j0PaletteSourceorder12,j0PaletteSourceorder13,j0PaletteSourceorder14,j0PaletteSourceorder15,j0PaletteSourceorder16,j0PaletteSourceorder17,j0PaletteSourceorder18,j0PaletteSourceorder19,j0PaletteSourceorder20,j0PaletteSourceorder21,j0PaletteSourceorder22,j0PaletteSourceorder23,j0PaletteSourceorder24,j0PaletteSourceorder25,j0PaletteSourceorder26,j0PaletteSourceorder27,j0PaletteSourceorder28,j0PaletteSourceorder29,j0PaletteSourceorder30,j0PaletteSourceorder31] at budget
  try simp only [ordinalExt,ordinalH,ordinalT,ordinalB] at budget
  norm_num [AggregateWeights.measure,nodeShift,PositiveLedger.evenOrder,positiveRootBucketAt] at budget
  push_cast at budget
  linarith only [budget]
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint0

end Merged_BetaKernelPositiveModel0Wide128

-- merged module BetaKernelPositiveModel0Wide240
section Merged_BetaKernelPositiveModel0Wide240
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint0
open BetaKernelPositiveModel0Rows
open scoped Classical BigOperators
set_option maxHeartbeats 8500000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

private theorem semanticWide240 (x : ℕ→ℚ) (one : x 0=1) (h : ((((2 : ℚ) * (x 14)) + ((2 : ℚ) * (x 15)) + ((2 : ℚ) * (x 16)) + ((2 : ℚ) * (x 17)) + ((2 : ℚ) * (x 18)) + ((2 : ℚ) * (x 19)) + ((2 : ℚ) * (x 20)) + ((2 : ℚ) * (x 21)) + ((2 : ℚ) * (x 22)) + ((2 : ℚ) * (x 23)) + ((2 : ℚ) * (x 24)) + ((2 : ℚ) * (x 25)) + ((2 : ℚ) * (x 26)) + ((2 : ℚ) * (x 27)) + ((2 : ℚ) * (x 28)) + ((2 : ℚ) * (x 29)) + ((2 : ℚ) * (x 30)) + ((2 : ℚ) * (x 31)) + ((2 : ℚ) * (x 32)) + ((2 : ℚ) * (x 33)) + ((2 : ℚ) * (x 34)) + ((2 : ℚ) * (x 35)) + ((2 : ℚ) * (x 36)) + ((2 : ℚ) * (x 37)) + ((2 : ℚ) * (x 38)) + ((2 : ℚ) * (x 39)) + ((2 : ℚ) * (x 40)) + (x 41) + (x 47) + (x 53) + (x 59) + (x 65) + (x 71) + (x 77) + (x 83) + (x 89) + ((2 : ℚ) * (x 131)) + ((2 : ℚ) * (x 132)) + ((2 : ℚ) * (x 133)) + ((2 : ℚ) * (x 134)) + ((2 : ℚ) * (x 135)) + ((2 : ℚ) * (x 136)) + ((2 : ℚ) * (x 137)) + ((2 : ℚ) * (x 138)) + ((2 : ℚ) * (x 139)) + ((2 : ℚ) * (x 140)) + ((2 : ℚ) * (x 141)) + ((2 : ℚ) * (x 142)) + ((2 : ℚ) * (x 143)) + ((2 : ℚ) * (x 144)) + ((2 : ℚ) * (x 145)) + ((2 : ℚ) * (x 146)) + ((2 : ℚ) * (x 147)) + ((2 : ℚ) * (x 148)) + ((2 : ℚ) * (x 149)) + ((2 : ℚ) * (x 150)) + ((2 : ℚ) * (x 151)) + ((2 : ℚ) * (x 152)) + ((2 : ℚ) * (x 153)) + ((2 : ℚ) * (x 154)) + ((2 : ℚ) * (x 155)) + (x 157) + (x 163) + (x 169) + (x 175) + (x 181) + (x 187) + (x 193) + (x 199) + (x 205) + (x 211) + (x 217) + (x 223) + (x 229) + (x 235) + (x 241) + (x 247) + (x 253) + (x 259) + (x 265) + (x 271) + (x 277) + ((2 : ℚ) * (x 308)) + ((2 : ℚ) * (x 309)) + ((2 : ℚ) * (x 310)) + ((2 : ℚ) * (x 311)) + ((2 : ℚ) * (x 312)) + ((2 : ℚ) * (x 313)) + ((2 : ℚ) * (x 314)) + ((2 : ℚ) * (x 315)) + ((2 : ℚ) * (x 316)) + ((2 : ℚ) * (x 317)) + ((2 : ℚ) * (x 318)) + ((2 : ℚ) * (x 319)) + ((2 : ℚ) * (x 320)) + ((2 : ℚ) * (x 321)) + ((2 : ℚ) * (x 322)) + ((2 : ℚ) * (x 323)) + ((2 : ℚ) * (x 324)) + ((2 : ℚ) * (x 325)) + ((2 : ℚ) * (x 326)) + ((2 : ℚ) * (x 327)) + ((2 : ℚ) * (x 328)) + ((2 : ℚ) * (x 329)) + ((2 : ℚ) * (x 330)) + ((2 : ℚ) * (x 331)) + ((2 : ℚ) * (x 332)) + ((2 : ℚ) * (x 333)) + ((2 : ℚ) * (x 334)) + (x 336) + (x 342) + (x 348) + (x 354) + (x 360) + (x 366) + (x 372) + (x 378) + (x 384) + (x 390) + (x 396) + (x 402) + (x 408) + (x 414) + (x 420) + (x 426) + (x 432) + (x 438) + (x 444) + (x 450) + (x 456) + ((2 : ℚ) * (x 489)) + ((2 : ℚ) * (x 490)) + ((2 : ℚ) * (x 491)) + ((2 : ℚ) * (x 492)) + ((2 : ℚ) * (x 493)) + ((2 : ℚ) * (x 494)) + ((2 : ℚ) * (x 495)) + ((2 : ℚ) * (x 496)) + ((2 : ℚ) * (x 497)) + ((2 : ℚ) * (x 498)) + ((2 : ℚ) * (x 499)) + ((2 : ℚ) * (x 500)) + ((2 : ℚ) * (x 501)) + ((2 : ℚ) * (x 502)) + ((2 : ℚ) * (x 503)) + ((2 : ℚ) * (x 504)) + ((2 : ℚ) * (x 505)) + ((2 : ℚ) * (x 506)) + ((2 : ℚ) * (x 507)) + ((2 : ℚ) * (x 508)) + ((2 : ℚ) * (x 509)) + ((2 : ℚ) * (x 510)) + ((2 : ℚ) * (x 511)) + ((2 : ℚ) * (x 512)) + (x 514) + (x 520) + (x 526) + (x 532) + (x 538) + (x 544) + (x 550) + (x 556) + (x 562) + (x 568) + (x 574) + (x 580) + (x 586) + (x 592) + (x 598) + (x 604) + (x 610) + (x 616) + (x 622) + (x 628) + (x 634)) = ((262144 : ℚ) + (x 4)))) :
    positiveBeta0.Holds x 240 := by
  change r240.Holds x
  norm_num [r240,Row.Holds,Form.eval,one]
  linarith only [h]

theorem packedWide240 {v : Fin 4} (P : PackedInput v) (hm : v=0) (table : Fin 49→ℚ)
    (budget : ((packedExteriorFold P (fun _ => 2) ⟨0,1,0,0,0⟩+packedOriginalFold P (fun _ => 2) ⟨0,1,0,0,0⟩ : ℤ):ℚ)=262144+P.scalar 4) : positiveBeta0.Holds (packedPoint P hm table) 240 := by
  subst v
  apply semanticWide240 (packedPoint P rfl table) (Table.overlay_zero Table.positiveBeta0.tableSlot table (packedBase P rfl))
  change ((((2 : ℚ) * (packedPoint P rfl table 14)) + ((2 : ℚ) * (packedPoint P rfl table 15)) + ((2 : ℚ) * (packedPoint P rfl table 16)) + ((2 : ℚ) * (packedPoint P rfl table 17)) + ((2 : ℚ) * (packedPoint P rfl table 18)) + ((2 : ℚ) * (packedPoint P rfl table 19)) + ((2 : ℚ) * (packedPoint P rfl table 20)) + ((2 : ℚ) * (packedPoint P rfl table 21)) + ((2 : ℚ) * (packedPoint P rfl table 22)) + ((2 : ℚ) * (packedPoint P rfl table 23)) + ((2 : ℚ) * (packedPoint P rfl table 24)) + ((2 : ℚ) * (packedPoint P rfl table 25)) + ((2 : ℚ) * (packedPoint P rfl table 26)) + ((2 : ℚ) * (packedPoint P rfl table 27)) + ((2 : ℚ) * (packedPoint P rfl table 28)) + ((2 : ℚ) * (packedPoint P rfl table 29)) + ((2 : ℚ) * (packedPoint P rfl table 30)) + ((2 : ℚ) * (packedPoint P rfl table 31)) + ((2 : ℚ) * (packedPoint P rfl table 32)) + ((2 : ℚ) * (packedPoint P rfl table 33)) + ((2 : ℚ) * (packedPoint P rfl table 34)) + ((2 : ℚ) * (packedPoint P rfl table 35)) + ((2 : ℚ) * (packedPoint P rfl table 36)) + ((2 : ℚ) * (packedPoint P rfl table 37)) + ((2 : ℚ) * (packedPoint P rfl table 38)) + ((2 : ℚ) * (packedPoint P rfl table 39)) + ((2 : ℚ) * (packedPoint P rfl table 40)) + (packedPoint P rfl table 41) + (packedPoint P rfl table 47) + (packedPoint P rfl table 53) + (packedPoint P rfl table 59) + (packedPoint P rfl table 65) + (packedPoint P rfl table 71) + (packedPoint P rfl table 77) + (packedPoint P rfl table 83) + (packedPoint P rfl table 89) + ((2 : ℚ) * (packedPoint P rfl table 131)) + ((2 : ℚ) * (packedPoint P rfl table 132)) + ((2 : ℚ) * (packedPoint P rfl table 133)) + ((2 : ℚ) * (packedPoint P rfl table 134)) + ((2 : ℚ) * (packedPoint P rfl table 135)) + ((2 : ℚ) * (packedPoint P rfl table 136)) + ((2 : ℚ) * (packedPoint P rfl table 137)) + ((2 : ℚ) * (packedPoint P rfl table 138)) + ((2 : ℚ) * (packedPoint P rfl table 139)) + ((2 : ℚ) * (packedPoint P rfl table 140)) + ((2 : ℚ) * (packedPoint P rfl table 141)) + ((2 : ℚ) * (packedPoint P rfl table 142)) + ((2 : ℚ) * (packedPoint P rfl table 143)) + ((2 : ℚ) * (packedPoint P rfl table 144)) + ((2 : ℚ) * (packedPoint P rfl table 145)) + ((2 : ℚ) * (packedPoint P rfl table 146)) + ((2 : ℚ) * (packedPoint P rfl table 147)) + ((2 : ℚ) * (packedPoint P rfl table 148)) + ((2 : ℚ) * (packedPoint P rfl table 149)) + ((2 : ℚ) * (packedPoint P rfl table 150)) + ((2 : ℚ) * (packedPoint P rfl table 151)) + ((2 : ℚ) * (packedPoint P rfl table 152)) + ((2 : ℚ) * (packedPoint P rfl table 153)) + ((2 : ℚ) * (packedPoint P rfl table 154)) + ((2 : ℚ) * (packedPoint P rfl table 155)) + (packedPoint P rfl table 157) + (packedPoint P rfl table 163) + (packedPoint P rfl table 169) + (packedPoint P rfl table 175) + (packedPoint P rfl table 181) + (packedPoint P rfl table 187) + (packedPoint P rfl table 193) + (packedPoint P rfl table 199) + (packedPoint P rfl table 205) + (packedPoint P rfl table 211) + (packedPoint P rfl table 217) + (packedPoint P rfl table 223) + (packedPoint P rfl table 229) + (packedPoint P rfl table 235) + (packedPoint P rfl table 241) + (packedPoint P rfl table 247) + (packedPoint P rfl table 253) + (packedPoint P rfl table 259) + (packedPoint P rfl table 265) + (packedPoint P rfl table 271) + (packedPoint P rfl table 277) + ((2 : ℚ) * (packedPoint P rfl table 308)) + ((2 : ℚ) * (packedPoint P rfl table 309)) + ((2 : ℚ) * (packedPoint P rfl table 310)) + ((2 : ℚ) * (packedPoint P rfl table 311)) + ((2 : ℚ) * (packedPoint P rfl table 312)) + ((2 : ℚ) * (packedPoint P rfl table 313)) + ((2 : ℚ) * (packedPoint P rfl table 314)) + ((2 : ℚ) * (packedPoint P rfl table 315)) + ((2 : ℚ) * (packedPoint P rfl table 316)) + ((2 : ℚ) * (packedPoint P rfl table 317)) + ((2 : ℚ) * (packedPoint P rfl table 318)) + ((2 : ℚ) * (packedPoint P rfl table 319)) + ((2 : ℚ) * (packedPoint P rfl table 320)) + ((2 : ℚ) * (packedPoint P rfl table 321)) + ((2 : ℚ) * (packedPoint P rfl table 322)) + ((2 : ℚ) * (packedPoint P rfl table 323)) + ((2 : ℚ) * (packedPoint P rfl table 324)) + ((2 : ℚ) * (packedPoint P rfl table 325)) + ((2 : ℚ) * (packedPoint P rfl table 326)) + ((2 : ℚ) * (packedPoint P rfl table 327)) + ((2 : ℚ) * (packedPoint P rfl table 328)) + ((2 : ℚ) * (packedPoint P rfl table 329)) + ((2 : ℚ) * (packedPoint P rfl table 330)) + ((2 : ℚ) * (packedPoint P rfl table 331)) + ((2 : ℚ) * (packedPoint P rfl table 332)) + ((2 : ℚ) * (packedPoint P rfl table 333)) + ((2 : ℚ) * (packedPoint P rfl table 334)) + (packedPoint P rfl table 336) + (packedPoint P rfl table 342) + (packedPoint P rfl table 348) + (packedPoint P rfl table 354) + (packedPoint P rfl table 360) + (packedPoint P rfl table 366) + (packedPoint P rfl table 372) + (packedPoint P rfl table 378) + (packedPoint P rfl table 384) + (packedPoint P rfl table 390) + (packedPoint P rfl table 396) + (packedPoint P rfl table 402) + (packedPoint P rfl table 408) + (packedPoint P rfl table 414) + (packedPoint P rfl table 420) + (packedPoint P rfl table 426) + (packedPoint P rfl table 432) + (packedPoint P rfl table 438) + (packedPoint P rfl table 444) + (packedPoint P rfl table 450) + (packedPoint P rfl table 456) + ((2 : ℚ) * (packedPoint P rfl table 489)) + ((2 : ℚ) * (packedPoint P rfl table 490)) + ((2 : ℚ) * (packedPoint P rfl table 491)) + ((2 : ℚ) * (packedPoint P rfl table 492)) + ((2 : ℚ) * (packedPoint P rfl table 493)) + ((2 : ℚ) * (packedPoint P rfl table 494)) + ((2 : ℚ) * (packedPoint P rfl table 495)) + ((2 : ℚ) * (packedPoint P rfl table 496)) + ((2 : ℚ) * (packedPoint P rfl table 497)) + ((2 : ℚ) * (packedPoint P rfl table 498)) + ((2 : ℚ) * (packedPoint P rfl table 499)) + ((2 : ℚ) * (packedPoint P rfl table 500)) + ((2 : ℚ) * (packedPoint P rfl table 501)) + ((2 : ℚ) * (packedPoint P rfl table 502)) + ((2 : ℚ) * (packedPoint P rfl table 503)) + ((2 : ℚ) * (packedPoint P rfl table 504)) + ((2 : ℚ) * (packedPoint P rfl table 505)) + ((2 : ℚ) * (packedPoint P rfl table 506)) + ((2 : ℚ) * (packedPoint P rfl table 507)) + ((2 : ℚ) * (packedPoint P rfl table 508)) + ((2 : ℚ) * (packedPoint P rfl table 509)) + ((2 : ℚ) * (packedPoint P rfl table 510)) + ((2 : ℚ) * (packedPoint P rfl table 511)) + ((2 : ℚ) * (packedPoint P rfl table 512)) + (packedPoint P rfl table 514) + (packedPoint P rfl table 520) + (packedPoint P rfl table 526) + (packedPoint P rfl table 532) + (packedPoint P rfl table 538) + (packedPoint P rfl table 544) + (packedPoint P rfl table 550) + (packedPoint P rfl table 556) + (packedPoint P rfl table 562) + (packedPoint P rfl table 568) + (packedPoint P rfl table 574) + (packedPoint P rfl table 580) + (packedPoint P rfl table 586) + (packedPoint P rfl table 592) + (packedPoint P rfl table 598) + (packedPoint P rfl table 604) + (packedPoint P rfl table 610) + (packedPoint P rfl table 616) + (packedPoint P rfl table 622) + (packedPoint P rfl table 628) + (packedPoint P rfl table 634)) = ((262144 : ℚ) + (packedPoint P rfl table 4)))
  have at489 : packedPoint P rfl table 489=(P.nodeColumn .B ⟨0,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=489 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (489:ℕ)≠0),dite_eq_right none]
    rfl
  have at490 : packedPoint P rfl table 490=(P.nodeColumn .B ⟨1,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=490 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (490:ℕ)≠0),dite_eq_right none]
    rfl
  have at499 : packedPoint P rfl table 499=(P.nodeColumn .B ⟨10,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=499 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (499:ℕ)≠0),dite_eq_right none]
    rfl
  have at500 : packedPoint P rfl table 500=(P.nodeColumn .B ⟨11,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=500 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (500:ℕ)≠0),dite_eq_right none]
    rfl
  have at501 : packedPoint P rfl table 501=(P.nodeColumn .B ⟨12,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=501 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (501:ℕ)≠0),dite_eq_right none]
    rfl
  have at502 : packedPoint P rfl table 502=(P.nodeColumn .B ⟨13,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=502 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (502:ℕ)≠0),dite_eq_right none]
    rfl
  have at503 : packedPoint P rfl table 503=(P.nodeColumn .B ⟨14,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=503 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (503:ℕ)≠0),dite_eq_right none]
    rfl
  have at504 : packedPoint P rfl table 504=(P.nodeColumn .B ⟨15,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=504 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (504:ℕ)≠0),dite_eq_right none]
    rfl
  have at505 : packedPoint P rfl table 505=(P.nodeColumn .B ⟨16,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=505 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (505:ℕ)≠0),dite_eq_right none]
    rfl
  have at506 : packedPoint P rfl table 506=(P.nodeColumn .B ⟨17,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=506 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (506:ℕ)≠0),dite_eq_right none]
    rfl
  have at507 : packedPoint P rfl table 507=(P.nodeColumn .B ⟨18,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=507 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (507:ℕ)≠0),dite_eq_right none]
    rfl
  have at508 : packedPoint P rfl table 508=(P.nodeColumn .B ⟨19,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=508 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (508:ℕ)≠0),dite_eq_right none]
    rfl
  have at491 : packedPoint P rfl table 491=(P.nodeColumn .B ⟨2,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=491 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (491:ℕ)≠0),dite_eq_right none]
    rfl
  have at509 : packedPoint P rfl table 509=(P.nodeColumn .B ⟨20,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=509 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (509:ℕ)≠0),dite_eq_right none]
    rfl
  have at510 : packedPoint P rfl table 510=(P.nodeColumn .B ⟨21,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=510 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (510:ℕ)≠0),dite_eq_right none]
    rfl
  have at511 : packedPoint P rfl table 511=(P.nodeColumn .B ⟨22,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=511 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (511:ℕ)≠0),dite_eq_right none]
    rfl
  have at512 : packedPoint P rfl table 512=(P.nodeColumn .B ⟨23,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=512 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (512:ℕ)≠0),dite_eq_right none]
    rfl
  have at492 : packedPoint P rfl table 492=(P.nodeColumn .B ⟨3,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=492 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (492:ℕ)≠0),dite_eq_right none]
    rfl
  have at493 : packedPoint P rfl table 493=(P.nodeColumn .B ⟨4,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=493 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (493:ℕ)≠0),dite_eq_right none]
    rfl
  have at494 : packedPoint P rfl table 494=(P.nodeColumn .B ⟨5,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=494 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (494:ℕ)≠0),dite_eq_right none]
    rfl
  have at495 : packedPoint P rfl table 495=(P.nodeColumn .B ⟨6,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=495 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (495:ℕ)≠0),dite_eq_right none]
    rfl
  have at496 : packedPoint P rfl table 496=(P.nodeColumn .B ⟨7,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=496 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (496:ℕ)≠0),dite_eq_right none]
    rfl
  have at497 : packedPoint P rfl table 497=(P.nodeColumn .B ⟨8,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=497 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (497:ℕ)≠0),dite_eq_right none]
    rfl
  have at498 : packedPoint P rfl table 498=(P.nodeColumn .B ⟨9,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=498 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (498:ℕ)≠0),dite_eq_right none]
    rfl
  have at131 : packedPoint P rfl table 131=(P.nodeColumn .H ⟨0,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=131 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (131:ℕ)≠0),dite_eq_right none]
    rfl
  have at132 : packedPoint P rfl table 132=(P.nodeColumn .H ⟨1,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=132 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (132:ℕ)≠0),dite_eq_right none]
    rfl
  have at141 : packedPoint P rfl table 141=(P.nodeColumn .H ⟨10,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=141 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (141:ℕ)≠0),dite_eq_right none]
    rfl
  have at142 : packedPoint P rfl table 142=(P.nodeColumn .H ⟨11,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=142 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (142:ℕ)≠0),dite_eq_right none]
    rfl
  have at143 : packedPoint P rfl table 143=(P.nodeColumn .H ⟨12,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=143 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (143:ℕ)≠0),dite_eq_right none]
    rfl
  have at144 : packedPoint P rfl table 144=(P.nodeColumn .H ⟨13,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=144 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (144:ℕ)≠0),dite_eq_right none]
    rfl
  have at145 : packedPoint P rfl table 145=(P.nodeColumn .H ⟨14,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=145 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (145:ℕ)≠0),dite_eq_right none]
    rfl
  have at146 : packedPoint P rfl table 146=(P.nodeColumn .H ⟨15,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=146 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (146:ℕ)≠0),dite_eq_right none]
    rfl
  have at147 : packedPoint P rfl table 147=(P.nodeColumn .H ⟨16,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=147 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (147:ℕ)≠0),dite_eq_right none]
    rfl
  have at148 : packedPoint P rfl table 148=(P.nodeColumn .H ⟨17,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=148 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (148:ℕ)≠0),dite_eq_right none]
    rfl
  have at149 : packedPoint P rfl table 149=(P.nodeColumn .H ⟨18,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=149 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (149:ℕ)≠0),dite_eq_right none]
    rfl
  have at150 : packedPoint P rfl table 150=(P.nodeColumn .H ⟨19,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=150 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (150:ℕ)≠0),dite_eq_right none]
    rfl
  have at133 : packedPoint P rfl table 133=(P.nodeColumn .H ⟨2,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=133 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (133:ℕ)≠0),dite_eq_right none]
    rfl
  have at151 : packedPoint P rfl table 151=(P.nodeColumn .H ⟨20,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=151 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (151:ℕ)≠0),dite_eq_right none]
    rfl
  have at152 : packedPoint P rfl table 152=(P.nodeColumn .H ⟨21,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=152 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (152:ℕ)≠0),dite_eq_right none]
    rfl
  have at153 : packedPoint P rfl table 153=(P.nodeColumn .H ⟨22,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=153 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (153:ℕ)≠0),dite_eq_right none]
    rfl
  have at154 : packedPoint P rfl table 154=(P.nodeColumn .H ⟨23,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=154 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (154:ℕ)≠0),dite_eq_right none]
    rfl
  have at155 : packedPoint P rfl table 155=(P.nodeColumn .H ⟨24,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=155 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (155:ℕ)≠0),dite_eq_right none]
    rfl
  have at134 : packedPoint P rfl table 134=(P.nodeColumn .H ⟨3,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=134 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (134:ℕ)≠0),dite_eq_right none]
    rfl
  have at135 : packedPoint P rfl table 135=(P.nodeColumn .H ⟨4,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=135 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (135:ℕ)≠0),dite_eq_right none]
    rfl
  have at136 : packedPoint P rfl table 136=(P.nodeColumn .H ⟨5,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=136 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (136:ℕ)≠0),dite_eq_right none]
    rfl
  have at137 : packedPoint P rfl table 137=(P.nodeColumn .H ⟨6,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=137 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (137:ℕ)≠0),dite_eq_right none]
    rfl
  have at138 : packedPoint P rfl table 138=(P.nodeColumn .H ⟨7,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=138 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (138:ℕ)≠0),dite_eq_right none]
    rfl
  have at139 : packedPoint P rfl table 139=(P.nodeColumn .H ⟨8,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=139 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (139:ℕ)≠0),dite_eq_right none]
    rfl
  have at140 : packedPoint P rfl table 140=(P.nodeColumn .H ⟨9,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=140 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (140:ℕ)≠0),dite_eq_right none]
    rfl
  have at308 : packedPoint P rfl table 308=(P.nodeColumn .T ⟨0,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=308 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (308:ℕ)≠0),dite_eq_right none]
    rfl
  have at309 : packedPoint P rfl table 309=(P.nodeColumn .T ⟨1,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=309 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (309:ℕ)≠0),dite_eq_right none]
    rfl
  have at318 : packedPoint P rfl table 318=(P.nodeColumn .T ⟨10,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=318 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (318:ℕ)≠0),dite_eq_right none]
    rfl
  have at319 : packedPoint P rfl table 319=(P.nodeColumn .T ⟨11,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=319 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (319:ℕ)≠0),dite_eq_right none]
    rfl
  have at320 : packedPoint P rfl table 320=(P.nodeColumn .T ⟨12,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=320 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (320:ℕ)≠0),dite_eq_right none]
    rfl
  have at321 : packedPoint P rfl table 321=(P.nodeColumn .T ⟨13,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=321 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (321:ℕ)≠0),dite_eq_right none]
    rfl
  have at322 : packedPoint P rfl table 322=(P.nodeColumn .T ⟨14,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=322 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (322:ℕ)≠0),dite_eq_right none]
    rfl
  have at323 : packedPoint P rfl table 323=(P.nodeColumn .T ⟨15,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=323 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (323:ℕ)≠0),dite_eq_right none]
    rfl
  have at324 : packedPoint P rfl table 324=(P.nodeColumn .T ⟨16,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=324 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (324:ℕ)≠0),dite_eq_right none]
    rfl
  have at325 : packedPoint P rfl table 325=(P.nodeColumn .T ⟨17,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=325 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (325:ℕ)≠0),dite_eq_right none]
    rfl
  have at326 : packedPoint P rfl table 326=(P.nodeColumn .T ⟨18,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=326 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (326:ℕ)≠0),dite_eq_right none]
    rfl
  have at327 : packedPoint P rfl table 327=(P.nodeColumn .T ⟨19,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=327 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (327:ℕ)≠0),dite_eq_right none]
    rfl
  have at310 : packedPoint P rfl table 310=(P.nodeColumn .T ⟨2,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=310 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (310:ℕ)≠0),dite_eq_right none]
    rfl
  have at328 : packedPoint P rfl table 328=(P.nodeColumn .T ⟨20,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=328 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (328:ℕ)≠0),dite_eq_right none]
    rfl
  have at329 : packedPoint P rfl table 329=(P.nodeColumn .T ⟨21,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=329 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (329:ℕ)≠0),dite_eq_right none]
    rfl
  have at330 : packedPoint P rfl table 330=(P.nodeColumn .T ⟨22,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=330 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (330:ℕ)≠0),dite_eq_right none]
    rfl
  have at331 : packedPoint P rfl table 331=(P.nodeColumn .T ⟨23,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=331 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (331:ℕ)≠0),dite_eq_right none]
    rfl
  have at332 : packedPoint P rfl table 332=(P.nodeColumn .T ⟨24,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=332 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (332:ℕ)≠0),dite_eq_right none]
    rfl
  have at333 : packedPoint P rfl table 333=(P.nodeColumn .T ⟨25,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=333 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (333:ℕ)≠0),dite_eq_right none]
    rfl
  have at334 : packedPoint P rfl table 334=(P.nodeColumn .T ⟨26,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=334 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (334:ℕ)≠0),dite_eq_right none]
    rfl
  have at311 : packedPoint P rfl table 311=(P.nodeColumn .T ⟨3,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=311 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (311:ℕ)≠0),dite_eq_right none]
    rfl
  have at312 : packedPoint P rfl table 312=(P.nodeColumn .T ⟨4,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=312 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (312:ℕ)≠0),dite_eq_right none]
    rfl
  have at313 : packedPoint P rfl table 313=(P.nodeColumn .T ⟨5,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=313 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (313:ℕ)≠0),dite_eq_right none]
    rfl
  have at314 : packedPoint P rfl table 314=(P.nodeColumn .T ⟨6,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=314 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (314:ℕ)≠0),dite_eq_right none]
    rfl
  have at315 : packedPoint P rfl table 315=(P.nodeColumn .T ⟨7,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=315 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (315:ℕ)≠0),dite_eq_right none]
    rfl
  have at316 : packedPoint P rfl table 316=(P.nodeColumn .T ⟨8,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=316 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (316:ℕ)≠0),dite_eq_right none]
    rfl
  have at317 : packedPoint P rfl table 317=(P.nodeColumn .T ⟨9,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=317 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (317:ℕ)≠0),dite_eq_right none]
    rfl
  have at14 : packedPoint P rfl table 14=(P.extColumn ⟨0,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=14 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (14:ℕ)≠0),dite_eq_right none]
    rfl
  have at15 : packedPoint P rfl table 15=(P.extColumn ⟨1,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=15 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (15:ℕ)≠0),dite_eq_right none]
    rfl
  have at24 : packedPoint P rfl table 24=(P.extColumn ⟨10,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=24 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (24:ℕ)≠0),dite_eq_right none]
    rfl
  have at25 : packedPoint P rfl table 25=(P.extColumn ⟨11,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=25 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (25:ℕ)≠0),dite_eq_right none]
    rfl
  have at26 : packedPoint P rfl table 26=(P.extColumn ⟨12,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=26 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (26:ℕ)≠0),dite_eq_right none]
    rfl
  have at27 : packedPoint P rfl table 27=(P.extColumn ⟨13,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=27 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (27:ℕ)≠0),dite_eq_right none]
    rfl
  have at28 : packedPoint P rfl table 28=(P.extColumn ⟨14,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=28 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (28:ℕ)≠0),dite_eq_right none]
    rfl
  have at29 : packedPoint P rfl table 29=(P.extColumn ⟨15,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=29 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (29:ℕ)≠0),dite_eq_right none]
    rfl
  have at30 : packedPoint P rfl table 30=(P.extColumn ⟨16,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=30 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (30:ℕ)≠0),dite_eq_right none]
    rfl
  have at31 : packedPoint P rfl table 31=(P.extColumn ⟨17,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=31 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (31:ℕ)≠0),dite_eq_right none]
    rfl
  have at32 : packedPoint P rfl table 32=(P.extColumn ⟨18,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=32 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (32:ℕ)≠0),dite_eq_right none]
    rfl
  have at33 : packedPoint P rfl table 33=(P.extColumn ⟨19,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=33 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (33:ℕ)≠0),dite_eq_right none]
    rfl
  have at16 : packedPoint P rfl table 16=(P.extColumn ⟨2,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=16 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (16:ℕ)≠0),dite_eq_right none]
    rfl
  have at34 : packedPoint P rfl table 34=(P.extColumn ⟨20,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=34 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (34:ℕ)≠0),dite_eq_right none]
    rfl
  have at35 : packedPoint P rfl table 35=(P.extColumn ⟨21,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=35 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (35:ℕ)≠0),dite_eq_right none]
    rfl
  have at36 : packedPoint P rfl table 36=(P.extColumn ⟨22,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=36 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (36:ℕ)≠0),dite_eq_right none]
    rfl
  have at37 : packedPoint P rfl table 37=(P.extColumn ⟨23,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=37 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (37:ℕ)≠0),dite_eq_right none]
    rfl
  have at38 : packedPoint P rfl table 38=(P.extColumn ⟨24,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=38 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (38:ℕ)≠0),dite_eq_right none]
    rfl
  have at39 : packedPoint P rfl table 39=(P.extColumn ⟨25,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=39 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (39:ℕ)≠0),dite_eq_right none]
    rfl
  have at40 : packedPoint P rfl table 40=(P.extColumn ⟨26,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=40 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (40:ℕ)≠0),dite_eq_right none]
    rfl
  have at17 : packedPoint P rfl table 17=(P.extColumn ⟨3,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=17 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (17:ℕ)≠0),dite_eq_right none]
    rfl
  have at18 : packedPoint P rfl table 18=(P.extColumn ⟨4,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=18 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (18:ℕ)≠0),dite_eq_right none]
    rfl
  have at19 : packedPoint P rfl table 19=(P.extColumn ⟨5,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=19 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (19:ℕ)≠0),dite_eq_right none]
    rfl
  have at20 : packedPoint P rfl table 20=(P.extColumn ⟨6,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=20 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (20:ℕ)≠0),dite_eq_right none]
    rfl
  have at21 : packedPoint P rfl table 21=(P.extColumn ⟨7,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=21 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (21:ℕ)≠0),dite_eq_right none]
    rfl
  have at22 : packedPoint P rfl table 22=(P.extColumn ⟨8,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=22 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (22:ℕ)≠0),dite_eq_right none]
    rfl
  have at23 : packedPoint P rfl table 23=(P.extColumn ⟨9,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=23 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (23:ℕ)≠0),dite_eq_right none]
    rfl
  have at4 : packedPoint P rfl table 4=P.scalar 4 := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=4 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (4:ℕ)≠0),dite_eq_right none]
    rfl
  have at544 : packedPoint P rfl table 544=((P.originalBucket .largeOrder 2 1).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=544 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (544:ℕ)≠0),dite_eq_right none]
    rfl
  have at538 : packedPoint P rfl table 538=((P.originalBucket .highPole 2 1).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=538 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (538:ℕ)≠0),dite_eq_right none]
    rfl
  have at532 : packedPoint P rfl table 532=((P.originalBucket .remainder 2 1).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=532 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (532:ℕ)≠0),dite_eq_right none]
    rfl
  have at562 : packedPoint P rfl table 562=((P.originalBucket .largeOrder 2 2).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=562 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (562:ℕ)≠0),dite_eq_right none]
    rfl
  have at556 : packedPoint P rfl table 556=((P.originalBucket .highPole 2 2).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=556 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (556:ℕ)≠0),dite_eq_right none]
    rfl
  have at550 : packedPoint P rfl table 550=((P.originalBucket .remainder 2 2).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=550 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (550:ℕ)≠0),dite_eq_right none]
    rfl
  have at580 : packedPoint P rfl table 580=((P.originalBucket .largeOrder 2 3).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=580 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (580:ℕ)≠0),dite_eq_right none]
    rfl
  have at574 : packedPoint P rfl table 574=((P.originalBucket .highPole 2 3).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=574 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (574:ℕ)≠0),dite_eq_right none]
    rfl
  have at568 : packedPoint P rfl table 568=((P.originalBucket .remainder 2 3).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=568 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (568:ℕ)≠0),dite_eq_right none]
    rfl
  have at598 : packedPoint P rfl table 598=((P.originalBucket .largeOrder 2 4).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=598 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (598:ℕ)≠0),dite_eq_right none]
    rfl
  have at592 : packedPoint P rfl table 592=((P.originalBucket .highPole 2 4).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=592 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (592:ℕ)≠0),dite_eq_right none]
    rfl
  have at586 : packedPoint P rfl table 586=((P.originalBucket .remainder 2 4).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=586 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (586:ℕ)≠0),dite_eq_right none]
    rfl
  have at616 : packedPoint P rfl table 616=((P.originalBucket .largeOrder 2 5).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=616 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (616:ℕ)≠0),dite_eq_right none]
    rfl
  have at610 : packedPoint P rfl table 610=((P.originalBucket .highPole 2 5).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=610 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (610:ℕ)≠0),dite_eq_right none]
    rfl
  have at604 : packedPoint P rfl table 604=((P.originalBucket .remainder 2 5).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=604 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (604:ℕ)≠0),dite_eq_right none]
    rfl
  have at634 : packedPoint P rfl table 634=((P.originalBucket .largeOrder 2 6).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=634 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (634:ℕ)≠0),dite_eq_right none]
    rfl
  have at628 : packedPoint P rfl table 628=((P.originalBucket .highPole 2 6).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=628 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (628:ℕ)≠0),dite_eq_right none]
    rfl
  have at622 : packedPoint P rfl table 622=((P.originalBucket .remainder 2 6).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=622 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (622:ℕ)≠0),dite_eq_right none]
    rfl
  have at526 : packedPoint P rfl table 526=((P.originalBucket .largeOrder 2 0).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=526 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (526:ℕ)≠0),dite_eq_right none]
    rfl
  have at520 : packedPoint P rfl table 520=((P.originalBucket .highPole 2 0).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=520 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (520:ℕ)≠0),dite_eq_right none]
    rfl
  have at514 : packedPoint P rfl table 514=((P.originalBucket .remainder 2 0).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=514 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (514:ℕ)≠0),dite_eq_right none]
    rfl
  have at187 : packedPoint P rfl table 187=((P.originalBucket .largeOrder 0 1).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=187 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (187:ℕ)≠0),dite_eq_right none]
    rfl
  have at181 : packedPoint P rfl table 181=((P.originalBucket .highPole 0 1).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=181 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (181:ℕ)≠0),dite_eq_right none]
    rfl
  have at175 : packedPoint P rfl table 175=((P.originalBucket .remainder 0 1).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=175 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (175:ℕ)≠0),dite_eq_right none]
    rfl
  have at205 : packedPoint P rfl table 205=((P.originalBucket .largeOrder 0 2).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=205 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (205:ℕ)≠0),dite_eq_right none]
    rfl
  have at199 : packedPoint P rfl table 199=((P.originalBucket .highPole 0 2).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=199 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (199:ℕ)≠0),dite_eq_right none]
    rfl
  have at193 : packedPoint P rfl table 193=((P.originalBucket .remainder 0 2).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=193 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (193:ℕ)≠0),dite_eq_right none]
    rfl
  have at169 : packedPoint P rfl table 169=((P.originalBucket .largeOrder 0 0).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=169 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (169:ℕ)≠0),dite_eq_right none]
    rfl
  have at163 : packedPoint P rfl table 163=((P.originalBucket .highPole 0 0).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=163 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (163:ℕ)≠0),dite_eq_right none]
    rfl
  have at157 : packedPoint P rfl table 157=((P.originalBucket .remainder 0 0).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=157 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (157:ℕ)≠0),dite_eq_right none]
    rfl
  have at223 : packedPoint P rfl table 223=((P.originalBucket .largeOrder 0 3).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=223 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (223:ℕ)≠0),dite_eq_right none]
    rfl
  have at217 : packedPoint P rfl table 217=((P.originalBucket .highPole 0 3).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=217 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (217:ℕ)≠0),dite_eq_right none]
    rfl
  have at211 : packedPoint P rfl table 211=((P.originalBucket .remainder 0 3).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=211 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (211:ℕ)≠0),dite_eq_right none]
    rfl
  have at241 : packedPoint P rfl table 241=((P.originalBucket .largeOrder 0 4).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=241 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (241:ℕ)≠0),dite_eq_right none]
    rfl
  have at235 : packedPoint P rfl table 235=((P.originalBucket .highPole 0 4).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=235 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (235:ℕ)≠0),dite_eq_right none]
    rfl
  have at229 : packedPoint P rfl table 229=((P.originalBucket .remainder 0 4).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=229 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (229:ℕ)≠0),dite_eq_right none]
    rfl
  have at259 : packedPoint P rfl table 259=((P.originalBucket .largeOrder 0 5).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=259 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (259:ℕ)≠0),dite_eq_right none]
    rfl
  have at253 : packedPoint P rfl table 253=((P.originalBucket .highPole 0 5).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=253 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (253:ℕ)≠0),dite_eq_right none]
    rfl
  have at247 : packedPoint P rfl table 247=((P.originalBucket .remainder 0 5).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=247 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (247:ℕ)≠0),dite_eq_right none]
    rfl
  have at277 : packedPoint P rfl table 277=((P.originalBucket .largeOrder 0 6).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=277 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (277:ℕ)≠0),dite_eq_right none]
    rfl
  have at271 : packedPoint P rfl table 271=((P.originalBucket .highPole 0 6).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=271 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (271:ℕ)≠0),dite_eq_right none]
    rfl
  have at265 : packedPoint P rfl table 265=((P.originalBucket .remainder 0 6).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=265 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (265:ℕ)≠0),dite_eq_right none]
    rfl
  have at366 : packedPoint P rfl table 366=((P.originalBucket .largeOrder 1 1).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=366 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (366:ℕ)≠0),dite_eq_right none]
    rfl
  have at360 : packedPoint P rfl table 360=((P.originalBucket .highPole 1 1).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=360 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (360:ℕ)≠0),dite_eq_right none]
    rfl
  have at354 : packedPoint P rfl table 354=((P.originalBucket .remainder 1 1).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=354 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (354:ℕ)≠0),dite_eq_right none]
    rfl
  have at384 : packedPoint P rfl table 384=((P.originalBucket .largeOrder 1 2).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=384 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (384:ℕ)≠0),dite_eq_right none]
    rfl
  have at378 : packedPoint P rfl table 378=((P.originalBucket .highPole 1 2).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=378 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (378:ℕ)≠0),dite_eq_right none]
    rfl
  have at372 : packedPoint P rfl table 372=((P.originalBucket .remainder 1 2).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=372 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (372:ℕ)≠0),dite_eq_right none]
    rfl
  have at348 : packedPoint P rfl table 348=((P.originalBucket .largeOrder 1 0).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=348 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (348:ℕ)≠0),dite_eq_right none]
    rfl
  have at342 : packedPoint P rfl table 342=((P.originalBucket .highPole 1 0).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=342 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (342:ℕ)≠0),dite_eq_right none]
    rfl
  have at336 : packedPoint P rfl table 336=((P.originalBucket .remainder 1 0).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=336 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (336:ℕ)≠0),dite_eq_right none]
    rfl
  have at402 : packedPoint P rfl table 402=((P.originalBucket .largeOrder 1 3).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=402 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (402:ℕ)≠0),dite_eq_right none]
    rfl
  have at396 : packedPoint P rfl table 396=((P.originalBucket .highPole 1 3).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=396 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (396:ℕ)≠0),dite_eq_right none]
    rfl
  have at390 : packedPoint P rfl table 390=((P.originalBucket .remainder 1 3).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=390 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (390:ℕ)≠0),dite_eq_right none]
    rfl
  have at420 : packedPoint P rfl table 420=((P.originalBucket .largeOrder 1 4).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=420 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (420:ℕ)≠0),dite_eq_right none]
    rfl
  have at414 : packedPoint P rfl table 414=((P.originalBucket .highPole 1 4).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=414 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (414:ℕ)≠0),dite_eq_right none]
    rfl
  have at408 : packedPoint P rfl table 408=((P.originalBucket .remainder 1 4).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=408 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (408:ℕ)≠0),dite_eq_right none]
    rfl
  have at438 : packedPoint P rfl table 438=((P.originalBucket .largeOrder 1 5).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=438 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (438:ℕ)≠0),dite_eq_right none]
    rfl
  have at432 : packedPoint P rfl table 432=((P.originalBucket .highPole 1 5).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=432 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (432:ℕ)≠0),dite_eq_right none]
    rfl
  have at426 : packedPoint P rfl table 426=((P.originalBucket .remainder 1 5).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=426 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (426:ℕ)≠0),dite_eq_right none]
    rfl
  have at456 : packedPoint P rfl table 456=((P.originalBucket .largeOrder 1 6).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=456 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (456:ℕ)≠0),dite_eq_right none]
    rfl
  have at450 : packedPoint P rfl table 450=((P.originalBucket .highPole 1 6).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=450 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (450:ℕ)≠0),dite_eq_right none]
    rfl
  have at444 : packedPoint P rfl table 444=((P.originalBucket .remainder 1 6).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=444 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (444:ℕ)≠0),dite_eq_right none]
    rfl
  have at53 : packedPoint P rfl table 53=((P.exteriorBucket .largeOrder 0).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=53 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (53:ℕ)≠0),dite_eq_right none]
    rfl
  have at71 : packedPoint P rfl table 71=((P.exteriorBucket .largeOrder 1).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=71 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (71:ℕ)≠0),dite_eq_right none]
    rfl
  have at89 : packedPoint P rfl table 89=((P.exteriorBucket .largeOrder 2).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=89 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (89:ℕ)≠0),dite_eq_right none]
    rfl
  have at47 : packedPoint P rfl table 47=((P.exteriorBucket .highPole 0).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=47 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (47:ℕ)≠0),dite_eq_right none]
    rfl
  have at65 : packedPoint P rfl table 65=((P.exteriorBucket .highPole 1).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=65 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (65:ℕ)≠0),dite_eq_right none]
    rfl
  have at83 : packedPoint P rfl table 83=((P.exteriorBucket .highPole 2).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=83 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (83:ℕ)≠0),dite_eq_right none]
    rfl
  have at41 : packedPoint P rfl table 41=((P.exteriorBucket .remainder 0).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=41 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (41:ℕ)≠0),dite_eq_right none]
    rfl
  have at59 : packedPoint P rfl table 59=((P.exteriorBucket .remainder 1).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=59 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (59:ℕ)≠0),dite_eq_right none]
    rfl
  have at77 : packedPoint P rfl table 77=((P.exteriorBucket .remainder 2).tau:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=77 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (77:ℕ)≠0),dite_eq_right none]
    rfl
  simp only [at489,at490,at499,at500,at501,at502,at503,at504,at505,at506,at507,at508,at491,at509,at510,at511,at512,at492,at493,at494,at495,at496,at497,at498,at131,at132,at141,at142,at143,at144,at145,at146,at147,at148,at149,at150,at133,at151,at152,at153,at154,at155,at134,at135,at136,at137,at138,at139,at140,at308,at309,at318,at319,at320,at321,at322,at323,at324,at325,at326,at327,at310,at328,at329,at330,at331,at332,at333,at334,at311,at312,at313,at314,at315,at316,at317,at14,at15,at24,at25,at26,at27,at28,at29,at30,at31,at32,at33,at16,at34,at35,at36,at37,at38,at39,at40,at17,at18,at19,at20,at21,at22,at23,at4,at544,at538,at532,at562,at556,at550,at580,at574,at568,at598,at592,at586,at616,at610,at604,at634,at628,at622,at526,at520,at514,at187,at181,at175,at205,at199,at193,at169,at163,at157,at223,at217,at211,at241,at235,at229,at259,at253,at247,at277,at271,at265,at366,at360,at354,at384,at378,at372,at348,at342,at336,at402,at396,at390,at420,at414,at408,at438,at432,at426,at456,at450,at444,at53,at71,at89,at47,at65,at83,at41,at59,at77]
  simp only [packedExcess,packedOriginalCost,packedOriginalCount,packedExteriorFold,packedOriginalFold,
    packedPoleLeading,packedPoleR,packedPoleEven,packedEligibleHigh] at budget
  rw [sumOriginalKinds P (fun _ => 2)] at budget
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
  try simp only [sum_fin3,sum_fin7,sum_fin32,sum_fin66,finiteSum24,finiteSum25,finiteSum27] at budget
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
  try rw [asNumeral32_29] at budget
  try rw [asNumeral66_29] at budget
  try rw [asNumeral32_28] at budget
  try rw [asNumeral66_28] at budget
  try rw [asNumeral32_27] at budget
  try rw [asNumeral66_27] at budget
  try rw [asNumeral27_26] at budget
  try rw [asNumeral32_26] at budget
  try rw [asNumeral66_26] at budget
  try rw [asNumeral27_25] at budget
  try rw [asNumeral32_25] at budget
  try rw [asNumeral66_25] at budget
  try rw [asNumeral25_24] at budget
  try rw [asNumeral27_24] at budget
  try rw [asNumeral32_24] at budget
  try rw [asNumeral66_24] at budget
  try rw [asNumeral24_23] at budget
  try rw [asNumeral25_23] at budget
  try rw [asNumeral27_23] at budget
  try rw [asNumeral32_23] at budget
  try rw [asNumeral66_23] at budget
  try rw [asNumeral24_22] at budget
  try rw [asNumeral25_22] at budget
  try rw [asNumeral27_22] at budget
  try rw [asNumeral32_22] at budget
  try rw [asNumeral66_22] at budget
  try rw [asNumeral24_21] at budget
  try rw [asNumeral25_21] at budget
  try rw [asNumeral27_21] at budget
  try rw [asNumeral32_21] at budget
  try rw [asNumeral66_21] at budget
  try rw [asNumeral24_20] at budget
  try rw [asNumeral25_20] at budget
  try rw [asNumeral27_20] at budget
  try rw [asNumeral32_20] at budget
  try rw [asNumeral66_20] at budget
  try rw [asNumeral24_19] at budget
  try rw [asNumeral25_19] at budget
  try rw [asNumeral27_19] at budget
  try rw [asNumeral32_19] at budget
  try rw [asNumeral66_19] at budget
  try rw [asNumeral24_18] at budget
  try rw [asNumeral25_18] at budget
  try rw [asNumeral27_18] at budget
  try rw [asNumeral32_18] at budget
  try rw [asNumeral66_18] at budget
  try rw [asNumeral24_17] at budget
  try rw [asNumeral25_17] at budget
  try rw [asNumeral27_17] at budget
  try rw [asNumeral32_17] at budget
  try rw [asNumeral66_17] at budget
  try rw [asNumeral24_16] at budget
  try rw [asNumeral25_16] at budget
  try rw [asNumeral27_16] at budget
  try rw [asNumeral32_16] at budget
  try rw [asNumeral66_16] at budget
  try rw [asNumeral24_15] at budget
  try rw [asNumeral25_15] at budget
  try rw [asNumeral27_15] at budget
  try rw [asNumeral32_15] at budget
  try rw [asNumeral66_15] at budget
  try rw [asNumeral24_14] at budget
  try rw [asNumeral25_14] at budget
  try rw [asNumeral27_14] at budget
  try rw [asNumeral32_14] at budget
  try rw [asNumeral66_14] at budget
  try rw [asNumeral24_13] at budget
  try rw [asNumeral25_13] at budget
  try rw [asNumeral27_13] at budget
  try rw [asNumeral32_13] at budget
  try rw [asNumeral66_13] at budget
  try rw [asNumeral24_12] at budget
  try rw [asNumeral25_12] at budget
  try rw [asNumeral27_12] at budget
  try rw [asNumeral32_12] at budget
  try rw [asNumeral66_12] at budget
  try rw [asNumeral24_11] at budget
  try rw [asNumeral25_11] at budget
  try rw [asNumeral27_11] at budget
  try rw [asNumeral32_11] at budget
  try rw [asNumeral66_11] at budget
  try rw [asNumeral24_10] at budget
  try rw [asNumeral25_10] at budget
  try rw [asNumeral27_10] at budget
  try rw [asNumeral32_10] at budget
  try rw [asNumeral66_10] at budget
  try rw [asNumeral24_9] at budget
  try rw [asNumeral25_9] at budget
  try rw [asNumeral27_9] at budget
  try rw [asNumeral32_9] at budget
  try rw [asNumeral66_9] at budget
  try rw [asNumeral24_8] at budget
  try rw [asNumeral25_8] at budget
  try rw [asNumeral27_8] at budget
  try rw [asNumeral32_8] at budget
  try rw [asNumeral66_8] at budget
  try rw [asNumeral24_7] at budget
  try rw [asNumeral25_7] at budget
  try rw [asNumeral27_7] at budget
  try rw [asNumeral32_7] at budget
  try rw [asNumeral66_7] at budget
  try rw [asNumeral7_6] at budget
  try rw [asNumeral24_6] at budget
  try rw [asNumeral25_6] at budget
  try rw [asNumeral27_6] at budget
  try rw [asNumeral32_6] at budget
  try rw [asNumeral66_6] at budget
  try rw [asNumeral7_5] at budget
  try rw [asNumeral24_5] at budget
  try rw [asNumeral25_5] at budget
  try rw [asNumeral27_5] at budget
  try rw [asNumeral32_5] at budget
  try rw [asNumeral66_5] at budget
  try rw [asNumeral7_4] at budget
  try rw [asNumeral24_4] at budget
  try rw [asNumeral25_4] at budget
  try rw [asNumeral27_4] at budget
  try rw [asNumeral32_4] at budget
  try rw [asNumeral66_4] at budget
  try rw [asNumeral7_3] at budget
  try rw [asNumeral24_3] at budget
  try rw [asNumeral25_3] at budget
  try rw [asNumeral27_3] at budget
  try rw [asNumeral32_3] at budget
  try rw [asNumeral66_3] at budget
  try rw [asNumeral3_2] at budget
  try rw [asNumeral7_2] at budget
  try rw [asNumeral24_2] at budget
  try rw [asNumeral25_2] at budget
  try rw [asNumeral27_2] at budget
  try rw [asNumeral32_2] at budget
  try rw [asNumeral66_2] at budget
  try rw [asNumeral3_1] at budget
  try rw [asNumeral7_1] at budget
  try rw [asNumeral24_1] at budget
  try rw [asNumeral25_1] at budget
  try rw [asNumeral27_1] at budget
  try rw [asNumeral32_1] at budget
  try rw [asNumeral66_1] at budget
  try simp only [knownExt0leading,knownExt0middle,knownExt0order,knownExt1leading,knownExt1middle,knownExt1order,knownExt2leading,knownExt2middle,knownExt2order,knownExt3leading,knownExt3middle,knownExt3order,knownExt4leading,knownExt4middle,knownExt4order,knownExt5leading,knownExt5middle,knownExt5order,knownExt6leading,knownExt6middle,knownExt6order,knownExt7leading,knownExt7middle,knownExt7order,knownExt8leading,knownExt8middle,knownExt8order,knownExt9leading,knownExt9middle,knownExt9order,knownExt10leading,knownExt10middle,knownExt10order,knownExt11leading,knownExt11middle,knownExt11order,knownExt12leading,knownExt12middle,knownExt12order,knownExt13leading,knownExt13middle,knownExt13order,knownExt14leading,knownExt14middle,knownExt14order,knownExt15leading,knownExt15middle,knownExt15order,knownExt16leading,knownExt16middle,knownExt16order,knownExt17leading,knownExt17middle,knownExt17order,knownExt18leading,knownExt18middle,knownExt18order,knownExt19leading,knownExt19middle,knownExt19order,knownExt20leading,knownExt20middle,knownExt20order,knownExt21leading,knownExt21middle,knownExt21order,knownExt22leading,knownExt22middle,knownExt22order,knownExt23leading,knownExt23middle,knownExt23order,knownExt24leading,knownExt24middle,knownExt24order,knownExt25leading,knownExt25middle,knownExt25order,knownExt26leading,knownExt26middle,knownExt26order,knownH0leading,knownH0middle,knownH0order,knownH1leading,knownH1middle,knownH1order,knownH2leading,knownH2middle,knownH2order,knownH3leading,knownH3middle,knownH3order,knownH4leading,knownH4middle,knownH4order,knownH5leading,knownH5middle,knownH5order,knownH6leading,knownH6middle,knownH6order,knownH7leading,knownH7middle,knownH7order,knownH8leading,knownH8middle,knownH8order,knownH9leading,knownH9middle,knownH9order,knownH10leading,knownH10middle,knownH10order,knownH11leading,knownH11middle,knownH11order,knownH12leading,knownH12middle,knownH12order,knownH13leading,knownH13middle,knownH13order,knownH14leading,knownH14middle,knownH14order,knownH15leading,knownH15middle,knownH15order,knownH16leading,knownH16middle,knownH16order,knownH17leading,knownH17middle,knownH17order,knownH18leading,knownH18middle,knownH18order,knownH19leading,knownH19middle,knownH19order,knownH20leading,knownH20middle,knownH20order,knownH21leading,knownH21middle,knownH21order,knownH22leading,knownH22middle,knownH22order,knownH23leading,knownH23middle,knownH23order,knownH24leading,knownH24middle,knownH24order,knownT0leading,knownT0middle,knownT0order,knownT1leading,knownT1middle,knownT1order,knownT2leading,knownT2middle,knownT2order,knownT3leading,knownT3middle,knownT3order,knownT4leading,knownT4middle,knownT4order,knownT5leading,knownT5middle,knownT5order,knownT6leading,knownT6middle,knownT6order,knownT7leading,knownT7middle,knownT7order,knownT8leading,knownT8middle,knownT8order,knownT9leading,knownT9middle,knownT9order,knownT10leading,knownT10middle,knownT10order,knownT11leading,knownT11middle,knownT11order,knownT12leading,knownT12middle,knownT12order,knownT13leading,knownT13middle,knownT13order,knownT14leading,knownT14middle,knownT14order,knownT15leading,knownT15middle,knownT15order,knownT16leading,knownT16middle,knownT16order,knownT17leading,knownT17middle,knownT17order,knownT18leading,knownT18middle,knownT18order,knownT19leading,knownT19middle,knownT19order,knownT20leading,knownT20middle,knownT20order,knownT21leading,knownT21middle,knownT21order,knownT22leading,knownT22middle,knownT22order,knownT23leading,knownT23middle,knownT23order,knownT24leading,knownT24middle,knownT24order,knownT25leading,knownT25middle,knownT25order,knownT26leading,knownT26middle,knownT26order,knownB0leading,knownB0middle,knownB0order,knownB1leading,knownB1middle,knownB1order,knownB2leading,knownB2middle,knownB2order,knownB3leading,knownB3middle,knownB3order,knownB4leading,knownB4middle,knownB4order,knownB5leading,knownB5middle,knownB5order,knownB6leading,knownB6middle,knownB6order,knownB7leading,knownB7middle,knownB7order,knownB8leading,knownB8middle,knownB8order,knownB9leading,knownB9middle,knownB9order,knownB10leading,knownB10middle,knownB10order,knownB11leading,knownB11middle,knownB11order,knownB12leading,knownB12middle,knownB12order,knownB13leading,knownB13middle,knownB13order,knownB14leading,knownB14middle,knownB14order,knownB15leading,knownB15middle,knownB15order,knownB16leading,knownB16middle,knownB16order,knownB17leading,knownB17middle,knownB17order,knownB18leading,knownB18middle,knownB18order,knownB19leading,knownB19middle,knownB19order,knownB20leading,knownB20middle,knownB20order,knownB21leading,knownB21middle,knownB21order,knownB22leading,knownB22middle,knownB22order,knownB23leading,knownB23middle,knownB23order] at budget
  try simp only [ordinalExt,ordinalH,ordinalT,ordinalB] at budget
  norm_num [AggregateWeights.measure,nodeShift,PositiveLedger.evenOrder,positiveRootBucketAt] at budget
  push_cast at budget
  linarith only [budget]
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint0

end Merged_BetaKernelPositiveModel0Wide240

-- merged module BetaKernelPositiveModel0Wide266
section Merged_BetaKernelPositiveModel0Wide266
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint0
open BetaKernelPositiveModel0Rows
open scoped Classical BigOperators
set_option maxHeartbeats 8500000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

private theorem semanticWide266 (x : ℕ→ℚ) (one : x 0=1) (h : ((x 2) = (((19 : ℚ) * (x 14)) + ((20 : ℚ) * (x 15)) + ((10 : ℚ) * (x 16)) + ((11 : ℚ) * (x 17)) + ((12 : ℚ) * (x 18)) + ((13 : ℚ) * (x 19)) + ((15 : ℚ) * (x 20)) + ((16 : ℚ) * (x 21)) + ((7 : ℚ) * (x 22)) + ((8 : ℚ) * (x 23)) + ((10 : ℚ) * (x 24)) + ((12 : ℚ) * (x 25)) + ((14 : ℚ) * (x 26)) + ((5 : ℚ) * (x 27)) + ((7 : ℚ) * (x 28)) + ((9 : ℚ) * (x 29)) + ((12 : ℚ) * (x 30)) + ((2 : ℚ) * (x 31)) + ((4 : ℚ) * (x 32)) + (x 34) + ((4 : ℚ) * (x 35)) + ((2 : ℚ) * (x 40)) + (x 43) + (x 49) + (x 55) + (x 61) + (x 67) + (x 73) + (x 79) + (x 85) + (x 91) + ((19 : ℚ) * (x 131)) + ((15 : ℚ) * (x 132)) + ((7 : ℚ) * (x 133)) + ((8 : ℚ) * (x 134)) + ((9 : ℚ) * (x 135)) + ((11 : ℚ) * (x 136)) + ((13 : ℚ) * (x 137)) + ((14 : ℚ) * (x 138)) + ((15 : ℚ) * (x 139)) + ((5 : ℚ) * (x 140)) + ((6 : ℚ) * (x 141)) + ((8 : ℚ) * (x 142)) + ((10 : ℚ) * (x 143)) + ((11 : ℚ) * (x 144)) + ((3 : ℚ) * (x 145)) + ((5 : ℚ) * (x 146)) + ((7 : ℚ) * (x 148)) + (x 149) + ((3 : ℚ) * (x 151)) + (x 153) + (x 155) + (x 158) + (x 164) + (x 170) + (x 176) + (x 182) + (x 188) + (x 194) + (x 200) + (x 206) + (x 212) + (x 218) + (x 224) + (x 230) + (x 236) + (x 242) + (x 248) + (x 254) + (x 260) + (x 266) + (x 272) + (x 278) + ((20 : ℚ) * (x 308)) + ((18 : ℚ) * (x 309)) + ((19 : ℚ) * (x 310)) + ((20 : ℚ) * (x 311)) + ((9 : ℚ) * (x 312)) + ((10 : ℚ) * (x 313)) + ((11 : ℚ) * (x 314)) + ((12 : ℚ) * (x 315)) + ((14 : ℚ) * (x 316)) + ((15 : ℚ) * (x 317)) + ((16 : ℚ) * (x 318)) + ((6 : ℚ) * (x 319)) + ((7 : ℚ) * (x 320)) + ((9 : ℚ) * (x 321)) + ((11 : ℚ) * (x 322)) + ((12 : ℚ) * (x 323)) + ((4 : ℚ) * (x 324)) + ((6 : ℚ) * (x 325)) + ((8 : ℚ) * (x 326)) + (x 327) + ((8 : ℚ) * (x 328)) + (x 330) + ((4 : ℚ) * (x 331)) + (x 337) + (x 343) + (x 349) + (x 355) + (x 361) + (x 367) + (x 373) + (x 379) + (x 385) + (x 391) + (x 397) + (x 403) + (x 409) + (x 415) + (x 421) + (x 427) + (x 433) + (x 439) + (x 445) + (x 451) + (x 457) + ((20 : ℚ) * (x 489)) + ((16 : ℚ) * (x 490)) + ((8 : ℚ) * (x 491)) + ((9 : ℚ) * (x 492)) + ((10 : ℚ) * (x 493)) + ((12 : ℚ) * (x 494)) + ((14 : ℚ) * (x 495)) + ((15 : ℚ) * (x 496)) + ((16 : ℚ) * (x 497)) + ((6 : ℚ) * (x 498)) + ((7 : ℚ) * (x 499)) + ((9 : ℚ) * (x 500)) + ((11 : ℚ) * (x 501)) + ((12 : ℚ) * (x 502)) + ((4 : ℚ) * (x 503)) + ((6 : ℚ) * (x 504)) + (x 505) + ((8 : ℚ) * (x 506)) + (x 508) + ((4 : ℚ) * (x 509)) + (x 515) + (x 521) + (x 527) + (x 533) + (x 539) + (x 545) + (x 551) + (x 557) + (x 563) + (x 569) + (x 575) + (x 581) + (x 587) + (x 593) + (x 599) + (x 605) + (x 611) + (x 617) + (x 623) + (x 629) + (x 635) + ((3 : ℚ) * (x 95)) + ((4 : ℚ) * (x 96)) + ((3 : ℚ) * (x 97)) + ((6 : ℚ) * (x 98)) + ((6 : ℚ) * (x 99)) + ((7 : ℚ) * (x 100)) + ((9 : ℚ) * (x 101)) + ((10 : ℚ) * (x 102)) + ((9 : ℚ) * (x 103)) + ((12 : ℚ) * (x 104)) + ((11 : ℚ) * (x 105)) + ((15 : ℚ) * (x 106)) + ((16 : ℚ) * (x 107)) + ((15 : ℚ) * (x 108)) + ((18 : ℚ) * (x 109)) + ((17 : ℚ) * (x 110)) + ((20 : ℚ) * (x 111)) + ((20 : ℚ) * (x 112)) + ((21 : ℚ) * (x 113)) + ((24 : ℚ) * (x 114)) + ((23 : ℚ) * (x 115)) + ((26 : ℚ) * (x 116)) + ((26 : ℚ) * (x 117)) + ((27 : ℚ) * (x 118)) + ((29 : ℚ) * (x 119)) + ((30 : ℚ) * (x 120)) + ((29 : ℚ) * (x 121)) + ((32 : ℚ) * (x 122)) + ((31 : ℚ) * (x 123)) + ((35 : ℚ) * (x 124)) + ((36 : ℚ) * (x 125)) + ((35 : ℚ) * (x 126)) + (x 127) + ((4 : ℚ) * (x 282)) + ((7 : ℚ) * (x 283)) + ((8 : ℚ) * (x 284)) + ((10 : ℚ) * (x 285)) + ((11 : ℚ) * (x 286)) + ((12 : ℚ) * (x 287)) + ((12 : ℚ) * (x 288)) + ((15 : ℚ) * (x 289)) + ((16 : ℚ) * (x 290)) + ((18 : ℚ) * (x 291)) + ((19 : ℚ) * (x 292)) + ((20 : ℚ) * (x 293)) + ((20 : ℚ) * (x 294)) + ((24 : ℚ) * (x 295)) + ((27 : ℚ) * (x 296)) + ((28 : ℚ) * (x 297)) + ((30 : ℚ) * (x 298)) + ((31 : ℚ) * (x 299)) + ((32 : ℚ) * (x 300)) + ((32 : ℚ) * (x 301)) + ((35 : ℚ) * (x 302)) + ((36 : ℚ) * (x 303)) + (x 305) + ((2 : ℚ) * (x 461)) + ((3 : ℚ) * (x 462)) + ((5 : ℚ) * (x 463)) + ((8 : ℚ) * (x 464)) + ((9 : ℚ) * (x 465)) + ((11 : ℚ) * (x 466)) + ((12 : ℚ) * (x 467)) + ((13 : ℚ) * (x 468)) + ((13 : ℚ) * (x 469)) + ((16 : ℚ) * (x 470)) + ((17 : ℚ) * (x 471)) + ((20 : ℚ) * (x 472)) + ((21 : ℚ) * (x 473)) + ((23 : ℚ) * (x 474)) + ((24 : ℚ) * (x 475)) + ((25 : ℚ) * (x 476)) + ((25 : ℚ) * (x 477)) + ((28 : ℚ) * (x 478)) + ((29 : ℚ) * (x 479)) + ((31 : ℚ) * (x 480)) + ((32 : ℚ) * (x 481)) + ((33 : ℚ) * (x 482)) + ((33 : ℚ) * (x 483)) + (x 485) + (x 488) + (x 639) + ((5 : ℚ) * (x 640)) + ((8 : ℚ) * (x 641)) + ((9 : ℚ) * (x 642)) + ((11 : ℚ) * (x 643)) + ((12 : ℚ) * (x 644)) + ((13 : ℚ) * (x 645)) + ((13 : ℚ) * (x 646)) + ((16 : ℚ) * (x 647)) + ((17 : ℚ) * (x 648)) + ((19 : ℚ) * (x 649)) + ((20 : ℚ) * (x 650)) + ((21 : ℚ) * (x 651)) + ((21 : ℚ) * (x 652)) + ((25 : ℚ) * (x 653)) + ((28 : ℚ) * (x 654)) + ((29 : ℚ) * (x 655)) + ((31 : ℚ) * (x 656)) + ((32 : ℚ) * (x 657)) + ((33 : ℚ) * (x 658)) + ((33 : ℚ) * (x 659)) + (x 661) + (x 664) + (x 9)))) :
    positiveBeta0.Holds x 266 := by
  change r266.Holds x
  norm_num [r266,Row.Holds,Form.eval,one]
  linarith only [h]

theorem packedWide266 {v : Fin 4} (P : PackedInput v) (hm : v=0) (table : Fin 49→ℚ)
    (empty488 : P.scalar 488=0)
    (empty664 : P.scalar 664=0)
    (budget : P.scalar 2=((packedExteriorFold P (LevelOneRootColumn.leading) ⟨0,0,1,0,0⟩+packedOriginalFold P (LevelOneRootColumn.leading) ⟨0,0,1,0,0⟩ : ℤ):ℚ)+packedPoleLeading P+P.scalar 9) : positiveBeta0.Holds (packedPoint P hm table) 266 := by
  subst v
  apply semanticWide266 (packedPoint P rfl table) (Table.overlay_zero Table.positiveBeta0.tableSlot table (packedBase P rfl))
  change ((packedPoint P rfl table 2) = (((19 : ℚ) * (packedPoint P rfl table 14)) + ((20 : ℚ) * (packedPoint P rfl table 15)) + ((10 : ℚ) * (packedPoint P rfl table 16)) + ((11 : ℚ) * (packedPoint P rfl table 17)) + ((12 : ℚ) * (packedPoint P rfl table 18)) + ((13 : ℚ) * (packedPoint P rfl table 19)) + ((15 : ℚ) * (packedPoint P rfl table 20)) + ((16 : ℚ) * (packedPoint P rfl table 21)) + ((7 : ℚ) * (packedPoint P rfl table 22)) + ((8 : ℚ) * (packedPoint P rfl table 23)) + ((10 : ℚ) * (packedPoint P rfl table 24)) + ((12 : ℚ) * (packedPoint P rfl table 25)) + ((14 : ℚ) * (packedPoint P rfl table 26)) + ((5 : ℚ) * (packedPoint P rfl table 27)) + ((7 : ℚ) * (packedPoint P rfl table 28)) + ((9 : ℚ) * (packedPoint P rfl table 29)) + ((12 : ℚ) * (packedPoint P rfl table 30)) + ((2 : ℚ) * (packedPoint P rfl table 31)) + ((4 : ℚ) * (packedPoint P rfl table 32)) + (packedPoint P rfl table 34) + ((4 : ℚ) * (packedPoint P rfl table 35)) + ((2 : ℚ) * (packedPoint P rfl table 40)) + (packedPoint P rfl table 43) + (packedPoint P rfl table 49) + (packedPoint P rfl table 55) + (packedPoint P rfl table 61) + (packedPoint P rfl table 67) + (packedPoint P rfl table 73) + (packedPoint P rfl table 79) + (packedPoint P rfl table 85) + (packedPoint P rfl table 91) + ((19 : ℚ) * (packedPoint P rfl table 131)) + ((15 : ℚ) * (packedPoint P rfl table 132)) + ((7 : ℚ) * (packedPoint P rfl table 133)) + ((8 : ℚ) * (packedPoint P rfl table 134)) + ((9 : ℚ) * (packedPoint P rfl table 135)) + ((11 : ℚ) * (packedPoint P rfl table 136)) + ((13 : ℚ) * (packedPoint P rfl table 137)) + ((14 : ℚ) * (packedPoint P rfl table 138)) + ((15 : ℚ) * (packedPoint P rfl table 139)) + ((5 : ℚ) * (packedPoint P rfl table 140)) + ((6 : ℚ) * (packedPoint P rfl table 141)) + ((8 : ℚ) * (packedPoint P rfl table 142)) + ((10 : ℚ) * (packedPoint P rfl table 143)) + ((11 : ℚ) * (packedPoint P rfl table 144)) + ((3 : ℚ) * (packedPoint P rfl table 145)) + ((5 : ℚ) * (packedPoint P rfl table 146)) + ((7 : ℚ) * (packedPoint P rfl table 148)) + (packedPoint P rfl table 149) + ((3 : ℚ) * (packedPoint P rfl table 151)) + (packedPoint P rfl table 153) + (packedPoint P rfl table 155) + (packedPoint P rfl table 158) + (packedPoint P rfl table 164) + (packedPoint P rfl table 170) + (packedPoint P rfl table 176) + (packedPoint P rfl table 182) + (packedPoint P rfl table 188) + (packedPoint P rfl table 194) + (packedPoint P rfl table 200) + (packedPoint P rfl table 206) + (packedPoint P rfl table 212) + (packedPoint P rfl table 218) + (packedPoint P rfl table 224) + (packedPoint P rfl table 230) + (packedPoint P rfl table 236) + (packedPoint P rfl table 242) + (packedPoint P rfl table 248) + (packedPoint P rfl table 254) + (packedPoint P rfl table 260) + (packedPoint P rfl table 266) + (packedPoint P rfl table 272) + (packedPoint P rfl table 278) + ((20 : ℚ) * (packedPoint P rfl table 308)) + ((18 : ℚ) * (packedPoint P rfl table 309)) + ((19 : ℚ) * (packedPoint P rfl table 310)) + ((20 : ℚ) * (packedPoint P rfl table 311)) + ((9 : ℚ) * (packedPoint P rfl table 312)) + ((10 : ℚ) * (packedPoint P rfl table 313)) + ((11 : ℚ) * (packedPoint P rfl table 314)) + ((12 : ℚ) * (packedPoint P rfl table 315)) + ((14 : ℚ) * (packedPoint P rfl table 316)) + ((15 : ℚ) * (packedPoint P rfl table 317)) + ((16 : ℚ) * (packedPoint P rfl table 318)) + ((6 : ℚ) * (packedPoint P rfl table 319)) + ((7 : ℚ) * (packedPoint P rfl table 320)) + ((9 : ℚ) * (packedPoint P rfl table 321)) + ((11 : ℚ) * (packedPoint P rfl table 322)) + ((12 : ℚ) * (packedPoint P rfl table 323)) + ((4 : ℚ) * (packedPoint P rfl table 324)) + ((6 : ℚ) * (packedPoint P rfl table 325)) + ((8 : ℚ) * (packedPoint P rfl table 326)) + (packedPoint P rfl table 327) + ((8 : ℚ) * (packedPoint P rfl table 328)) + (packedPoint P rfl table 330) + ((4 : ℚ) * (packedPoint P rfl table 331)) + (packedPoint P rfl table 337) + (packedPoint P rfl table 343) + (packedPoint P rfl table 349) + (packedPoint P rfl table 355) + (packedPoint P rfl table 361) + (packedPoint P rfl table 367) + (packedPoint P rfl table 373) + (packedPoint P rfl table 379) + (packedPoint P rfl table 385) + (packedPoint P rfl table 391) + (packedPoint P rfl table 397) + (packedPoint P rfl table 403) + (packedPoint P rfl table 409) + (packedPoint P rfl table 415) + (packedPoint P rfl table 421) + (packedPoint P rfl table 427) + (packedPoint P rfl table 433) + (packedPoint P rfl table 439) + (packedPoint P rfl table 445) + (packedPoint P rfl table 451) + (packedPoint P rfl table 457) + ((20 : ℚ) * (packedPoint P rfl table 489)) + ((16 : ℚ) * (packedPoint P rfl table 490)) + ((8 : ℚ) * (packedPoint P rfl table 491)) + ((9 : ℚ) * (packedPoint P rfl table 492)) + ((10 : ℚ) * (packedPoint P rfl table 493)) + ((12 : ℚ) * (packedPoint P rfl table 494)) + ((14 : ℚ) * (packedPoint P rfl table 495)) + ((15 : ℚ) * (packedPoint P rfl table 496)) + ((16 : ℚ) * (packedPoint P rfl table 497)) + ((6 : ℚ) * (packedPoint P rfl table 498)) + ((7 : ℚ) * (packedPoint P rfl table 499)) + ((9 : ℚ) * (packedPoint P rfl table 500)) + ((11 : ℚ) * (packedPoint P rfl table 501)) + ((12 : ℚ) * (packedPoint P rfl table 502)) + ((4 : ℚ) * (packedPoint P rfl table 503)) + ((6 : ℚ) * (packedPoint P rfl table 504)) + (packedPoint P rfl table 505) + ((8 : ℚ) * (packedPoint P rfl table 506)) + (packedPoint P rfl table 508) + ((4 : ℚ) * (packedPoint P rfl table 509)) + (packedPoint P rfl table 515) + (packedPoint P rfl table 521) + (packedPoint P rfl table 527) + (packedPoint P rfl table 533) + (packedPoint P rfl table 539) + (packedPoint P rfl table 545) + (packedPoint P rfl table 551) + (packedPoint P rfl table 557) + (packedPoint P rfl table 563) + (packedPoint P rfl table 569) + (packedPoint P rfl table 575) + (packedPoint P rfl table 581) + (packedPoint P rfl table 587) + (packedPoint P rfl table 593) + (packedPoint P rfl table 599) + (packedPoint P rfl table 605) + (packedPoint P rfl table 611) + (packedPoint P rfl table 617) + (packedPoint P rfl table 623) + (packedPoint P rfl table 629) + (packedPoint P rfl table 635) + ((3 : ℚ) * (packedPoint P rfl table 95)) + ((4 : ℚ) * (packedPoint P rfl table 96)) + ((3 : ℚ) * (packedPoint P rfl table 97)) + ((6 : ℚ) * (packedPoint P rfl table 98)) + ((6 : ℚ) * (packedPoint P rfl table 99)) + ((7 : ℚ) * (packedPoint P rfl table 100)) + ((9 : ℚ) * (packedPoint P rfl table 101)) + ((10 : ℚ) * (packedPoint P rfl table 102)) + ((9 : ℚ) * (packedPoint P rfl table 103)) + ((12 : ℚ) * (packedPoint P rfl table 104)) + ((11 : ℚ) * (packedPoint P rfl table 105)) + ((15 : ℚ) * (packedPoint P rfl table 106)) + ((16 : ℚ) * (packedPoint P rfl table 107)) + ((15 : ℚ) * (packedPoint P rfl table 108)) + ((18 : ℚ) * (packedPoint P rfl table 109)) + ((17 : ℚ) * (packedPoint P rfl table 110)) + ((20 : ℚ) * (packedPoint P rfl table 111)) + ((20 : ℚ) * (packedPoint P rfl table 112)) + ((21 : ℚ) * (packedPoint P rfl table 113)) + ((24 : ℚ) * (packedPoint P rfl table 114)) + ((23 : ℚ) * (packedPoint P rfl table 115)) + ((26 : ℚ) * (packedPoint P rfl table 116)) + ((26 : ℚ) * (packedPoint P rfl table 117)) + ((27 : ℚ) * (packedPoint P rfl table 118)) + ((29 : ℚ) * (packedPoint P rfl table 119)) + ((30 : ℚ) * (packedPoint P rfl table 120)) + ((29 : ℚ) * (packedPoint P rfl table 121)) + ((32 : ℚ) * (packedPoint P rfl table 122)) + ((31 : ℚ) * (packedPoint P rfl table 123)) + ((35 : ℚ) * (packedPoint P rfl table 124)) + ((36 : ℚ) * (packedPoint P rfl table 125)) + ((35 : ℚ) * (packedPoint P rfl table 126)) + (packedPoint P rfl table 127) + ((4 : ℚ) * (packedPoint P rfl table 282)) + ((7 : ℚ) * (packedPoint P rfl table 283)) + ((8 : ℚ) * (packedPoint P rfl table 284)) + ((10 : ℚ) * (packedPoint P rfl table 285)) + ((11 : ℚ) * (packedPoint P rfl table 286)) + ((12 : ℚ) * (packedPoint P rfl table 287)) + ((12 : ℚ) * (packedPoint P rfl table 288)) + ((15 : ℚ) * (packedPoint P rfl table 289)) + ((16 : ℚ) * (packedPoint P rfl table 290)) + ((18 : ℚ) * (packedPoint P rfl table 291)) + ((19 : ℚ) * (packedPoint P rfl table 292)) + ((20 : ℚ) * (packedPoint P rfl table 293)) + ((20 : ℚ) * (packedPoint P rfl table 294)) + ((24 : ℚ) * (packedPoint P rfl table 295)) + ((27 : ℚ) * (packedPoint P rfl table 296)) + ((28 : ℚ) * (packedPoint P rfl table 297)) + ((30 : ℚ) * (packedPoint P rfl table 298)) + ((31 : ℚ) * (packedPoint P rfl table 299)) + ((32 : ℚ) * (packedPoint P rfl table 300)) + ((32 : ℚ) * (packedPoint P rfl table 301)) + ((35 : ℚ) * (packedPoint P rfl table 302)) + ((36 : ℚ) * (packedPoint P rfl table 303)) + (packedPoint P rfl table 305) + ((2 : ℚ) * (packedPoint P rfl table 461)) + ((3 : ℚ) * (packedPoint P rfl table 462)) + ((5 : ℚ) * (packedPoint P rfl table 463)) + ((8 : ℚ) * (packedPoint P rfl table 464)) + ((9 : ℚ) * (packedPoint P rfl table 465)) + ((11 : ℚ) * (packedPoint P rfl table 466)) + ((12 : ℚ) * (packedPoint P rfl table 467)) + ((13 : ℚ) * (packedPoint P rfl table 468)) + ((13 : ℚ) * (packedPoint P rfl table 469)) + ((16 : ℚ) * (packedPoint P rfl table 470)) + ((17 : ℚ) * (packedPoint P rfl table 471)) + ((20 : ℚ) * (packedPoint P rfl table 472)) + ((21 : ℚ) * (packedPoint P rfl table 473)) + ((23 : ℚ) * (packedPoint P rfl table 474)) + ((24 : ℚ) * (packedPoint P rfl table 475)) + ((25 : ℚ) * (packedPoint P rfl table 476)) + ((25 : ℚ) * (packedPoint P rfl table 477)) + ((28 : ℚ) * (packedPoint P rfl table 478)) + ((29 : ℚ) * (packedPoint P rfl table 479)) + ((31 : ℚ) * (packedPoint P rfl table 480)) + ((32 : ℚ) * (packedPoint P rfl table 481)) + ((33 : ℚ) * (packedPoint P rfl table 482)) + ((33 : ℚ) * (packedPoint P rfl table 483)) + (packedPoint P rfl table 485) + (packedPoint P rfl table 488) + (packedPoint P rfl table 639) + ((5 : ℚ) * (packedPoint P rfl table 640)) + ((8 : ℚ) * (packedPoint P rfl table 641)) + ((9 : ℚ) * (packedPoint P rfl table 642)) + ((11 : ℚ) * (packedPoint P rfl table 643)) + ((12 : ℚ) * (packedPoint P rfl table 644)) + ((13 : ℚ) * (packedPoint P rfl table 645)) + ((13 : ℚ) * (packedPoint P rfl table 646)) + ((16 : ℚ) * (packedPoint P rfl table 647)) + ((17 : ℚ) * (packedPoint P rfl table 648)) + ((19 : ℚ) * (packedPoint P rfl table 649)) + ((20 : ℚ) * (packedPoint P rfl table 650)) + ((21 : ℚ) * (packedPoint P rfl table 651)) + ((21 : ℚ) * (packedPoint P rfl table 652)) + ((25 : ℚ) * (packedPoint P rfl table 653)) + ((28 : ℚ) * (packedPoint P rfl table 654)) + ((29 : ℚ) * (packedPoint P rfl table 655)) + ((31 : ℚ) * (packedPoint P rfl table 656)) + ((32 : ℚ) * (packedPoint P rfl table 657)) + ((33 : ℚ) * (packedPoint P rfl table 658)) + ((33 : ℚ) * (packedPoint P rfl table 659)) + (packedPoint P rfl table 661) + (packedPoint P rfl table 664) + (packedPoint P rfl table 9)))
  have at664 : packedPoint P rfl table 664=P.scalar 664 := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=664 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (664:ℕ)≠0),dite_eq_right none]
    rfl
  have at488 : packedPoint P rfl table 488=P.scalar 488 := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=488 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (488:ℕ)≠0),dite_eq_right none]
    rfl
  have at489 : packedPoint P rfl table 489=(P.nodeColumn .B ⟨0,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=489 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (489:ℕ)≠0),dite_eq_right none]
    rfl
  have at490 : packedPoint P rfl table 490=(P.nodeColumn .B ⟨1,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=490 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (490:ℕ)≠0),dite_eq_right none]
    rfl
  have at499 : packedPoint P rfl table 499=(P.nodeColumn .B ⟨10,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=499 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (499:ℕ)≠0),dite_eq_right none]
    rfl
  have at500 : packedPoint P rfl table 500=(P.nodeColumn .B ⟨11,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=500 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (500:ℕ)≠0),dite_eq_right none]
    rfl
  have at501 : packedPoint P rfl table 501=(P.nodeColumn .B ⟨12,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=501 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (501:ℕ)≠0),dite_eq_right none]
    rfl
  have at502 : packedPoint P rfl table 502=(P.nodeColumn .B ⟨13,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=502 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (502:ℕ)≠0),dite_eq_right none]
    rfl
  have at503 : packedPoint P rfl table 503=(P.nodeColumn .B ⟨14,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=503 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (503:ℕ)≠0),dite_eq_right none]
    rfl
  have at504 : packedPoint P rfl table 504=(P.nodeColumn .B ⟨15,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=504 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (504:ℕ)≠0),dite_eq_right none]
    rfl
  have at505 : packedPoint P rfl table 505=(P.nodeColumn .B ⟨16,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=505 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (505:ℕ)≠0),dite_eq_right none]
    rfl
  have at506 : packedPoint P rfl table 506=(P.nodeColumn .B ⟨17,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=506 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (506:ℕ)≠0),dite_eq_right none]
    rfl
  have at508 : packedPoint P rfl table 508=(P.nodeColumn .B ⟨19,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=508 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (508:ℕ)≠0),dite_eq_right none]
    rfl
  have at491 : packedPoint P rfl table 491=(P.nodeColumn .B ⟨2,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=491 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (491:ℕ)≠0),dite_eq_right none]
    rfl
  have at509 : packedPoint P rfl table 509=(P.nodeColumn .B ⟨20,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=509 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (509:ℕ)≠0),dite_eq_right none]
    rfl
  have at492 : packedPoint P rfl table 492=(P.nodeColumn .B ⟨3,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=492 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (492:ℕ)≠0),dite_eq_right none]
    rfl
  have at493 : packedPoint P rfl table 493=(P.nodeColumn .B ⟨4,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=493 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (493:ℕ)≠0),dite_eq_right none]
    rfl
  have at494 : packedPoint P rfl table 494=(P.nodeColumn .B ⟨5,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=494 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (494:ℕ)≠0),dite_eq_right none]
    rfl
  have at495 : packedPoint P rfl table 495=(P.nodeColumn .B ⟨6,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=495 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (495:ℕ)≠0),dite_eq_right none]
    rfl
  have at496 : packedPoint P rfl table 496=(P.nodeColumn .B ⟨7,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=496 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (496:ℕ)≠0),dite_eq_right none]
    rfl
  have at497 : packedPoint P rfl table 497=(P.nodeColumn .B ⟨8,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=497 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (497:ℕ)≠0),dite_eq_right none]
    rfl
  have at498 : packedPoint P rfl table 498=(P.nodeColumn .B ⟨9,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=498 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (498:ℕ)≠0),dite_eq_right none]
    rfl
  have at131 : packedPoint P rfl table 131=(P.nodeColumn .H ⟨0,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=131 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (131:ℕ)≠0),dite_eq_right none]
    rfl
  have at132 : packedPoint P rfl table 132=(P.nodeColumn .H ⟨1,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=132 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (132:ℕ)≠0),dite_eq_right none]
    rfl
  have at141 : packedPoint P rfl table 141=(P.nodeColumn .H ⟨10,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=141 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (141:ℕ)≠0),dite_eq_right none]
    rfl
  have at142 : packedPoint P rfl table 142=(P.nodeColumn .H ⟨11,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=142 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (142:ℕ)≠0),dite_eq_right none]
    rfl
  have at143 : packedPoint P rfl table 143=(P.nodeColumn .H ⟨12,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=143 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (143:ℕ)≠0),dite_eq_right none]
    rfl
  have at144 : packedPoint P rfl table 144=(P.nodeColumn .H ⟨13,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=144 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (144:ℕ)≠0),dite_eq_right none]
    rfl
  have at145 : packedPoint P rfl table 145=(P.nodeColumn .H ⟨14,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=145 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (145:ℕ)≠0),dite_eq_right none]
    rfl
  have at146 : packedPoint P rfl table 146=(P.nodeColumn .H ⟨15,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=146 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (146:ℕ)≠0),dite_eq_right none]
    rfl
  have at148 : packedPoint P rfl table 148=(P.nodeColumn .H ⟨17,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=148 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (148:ℕ)≠0),dite_eq_right none]
    rfl
  have at149 : packedPoint P rfl table 149=(P.nodeColumn .H ⟨18,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=149 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (149:ℕ)≠0),dite_eq_right none]
    rfl
  have at133 : packedPoint P rfl table 133=(P.nodeColumn .H ⟨2,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=133 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (133:ℕ)≠0),dite_eq_right none]
    rfl
  have at151 : packedPoint P rfl table 151=(P.nodeColumn .H ⟨20,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=151 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (151:ℕ)≠0),dite_eq_right none]
    rfl
  have at153 : packedPoint P rfl table 153=(P.nodeColumn .H ⟨22,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=153 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (153:ℕ)≠0),dite_eq_right none]
    rfl
  have at155 : packedPoint P rfl table 155=(P.nodeColumn .H ⟨24,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=155 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (155:ℕ)≠0),dite_eq_right none]
    rfl
  have at134 : packedPoint P rfl table 134=(P.nodeColumn .H ⟨3,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=134 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (134:ℕ)≠0),dite_eq_right none]
    rfl
  have at135 : packedPoint P rfl table 135=(P.nodeColumn .H ⟨4,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=135 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (135:ℕ)≠0),dite_eq_right none]
    rfl
  have at136 : packedPoint P rfl table 136=(P.nodeColumn .H ⟨5,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=136 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (136:ℕ)≠0),dite_eq_right none]
    rfl
  have at137 : packedPoint P rfl table 137=(P.nodeColumn .H ⟨6,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=137 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (137:ℕ)≠0),dite_eq_right none]
    rfl
  have at138 : packedPoint P rfl table 138=(P.nodeColumn .H ⟨7,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=138 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (138:ℕ)≠0),dite_eq_right none]
    rfl
  have at139 : packedPoint P rfl table 139=(P.nodeColumn .H ⟨8,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=139 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (139:ℕ)≠0),dite_eq_right none]
    rfl
  have at140 : packedPoint P rfl table 140=(P.nodeColumn .H ⟨9,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=140 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (140:ℕ)≠0),dite_eq_right none]
    rfl
  have at308 : packedPoint P rfl table 308=(P.nodeColumn .T ⟨0,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=308 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (308:ℕ)≠0),dite_eq_right none]
    rfl
  have at309 : packedPoint P rfl table 309=(P.nodeColumn .T ⟨1,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=309 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (309:ℕ)≠0),dite_eq_right none]
    rfl
  have at318 : packedPoint P rfl table 318=(P.nodeColumn .T ⟨10,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=318 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (318:ℕ)≠0),dite_eq_right none]
    rfl
  have at319 : packedPoint P rfl table 319=(P.nodeColumn .T ⟨11,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=319 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (319:ℕ)≠0),dite_eq_right none]
    rfl
  have at320 : packedPoint P rfl table 320=(P.nodeColumn .T ⟨12,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=320 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (320:ℕ)≠0),dite_eq_right none]
    rfl
  have at321 : packedPoint P rfl table 321=(P.nodeColumn .T ⟨13,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=321 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (321:ℕ)≠0),dite_eq_right none]
    rfl
  have at322 : packedPoint P rfl table 322=(P.nodeColumn .T ⟨14,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=322 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (322:ℕ)≠0),dite_eq_right none]
    rfl
  have at323 : packedPoint P rfl table 323=(P.nodeColumn .T ⟨15,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=323 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (323:ℕ)≠0),dite_eq_right none]
    rfl
  have at324 : packedPoint P rfl table 324=(P.nodeColumn .T ⟨16,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=324 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (324:ℕ)≠0),dite_eq_right none]
    rfl
  have at325 : packedPoint P rfl table 325=(P.nodeColumn .T ⟨17,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=325 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (325:ℕ)≠0),dite_eq_right none]
    rfl
  have at326 : packedPoint P rfl table 326=(P.nodeColumn .T ⟨18,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=326 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (326:ℕ)≠0),dite_eq_right none]
    rfl
  have at327 : packedPoint P rfl table 327=(P.nodeColumn .T ⟨19,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=327 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (327:ℕ)≠0),dite_eq_right none]
    rfl
  have at310 : packedPoint P rfl table 310=(P.nodeColumn .T ⟨2,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=310 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (310:ℕ)≠0),dite_eq_right none]
    rfl
  have at328 : packedPoint P rfl table 328=(P.nodeColumn .T ⟨20,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=328 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (328:ℕ)≠0),dite_eq_right none]
    rfl
  have at330 : packedPoint P rfl table 330=(P.nodeColumn .T ⟨22,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=330 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (330:ℕ)≠0),dite_eq_right none]
    rfl
  have at331 : packedPoint P rfl table 331=(P.nodeColumn .T ⟨23,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=331 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (331:ℕ)≠0),dite_eq_right none]
    rfl
  have at311 : packedPoint P rfl table 311=(P.nodeColumn .T ⟨3,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=311 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (311:ℕ)≠0),dite_eq_right none]
    rfl
  have at312 : packedPoint P rfl table 312=(P.nodeColumn .T ⟨4,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=312 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (312:ℕ)≠0),dite_eq_right none]
    rfl
  have at313 : packedPoint P rfl table 313=(P.nodeColumn .T ⟨5,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=313 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (313:ℕ)≠0),dite_eq_right none]
    rfl
  have at314 : packedPoint P rfl table 314=(P.nodeColumn .T ⟨6,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=314 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (314:ℕ)≠0),dite_eq_right none]
    rfl
  have at315 : packedPoint P rfl table 315=(P.nodeColumn .T ⟨7,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=315 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (315:ℕ)≠0),dite_eq_right none]
    rfl
  have at316 : packedPoint P rfl table 316=(P.nodeColumn .T ⟨8,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=316 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (316:ℕ)≠0),dite_eq_right none]
    rfl
  have at317 : packedPoint P rfl table 317=(P.nodeColumn .T ⟨9,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=317 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (317:ℕ)≠0),dite_eq_right none]
    rfl
  have at639 : packedPoint P rfl table 639=(P.nodePole (nodePaletteIndex 45) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=639 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (639:ℕ)≠0),dite_eq_right none]
    rfl
  have at640 : packedPoint P rfl table 640=(P.nodePole (nodePaletteIndex 46) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=640 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (640:ℕ)≠0),dite_eq_right none]
    rfl
  have at649 : packedPoint P rfl table 649=(P.nodePole (nodePaletteIndex 55) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=649 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (649:ℕ)≠0),dite_eq_right none]
    rfl
  have at650 : packedPoint P rfl table 650=(P.nodePole (nodePaletteIndex 56) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=650 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (650:ℕ)≠0),dite_eq_right none]
    rfl
  have at651 : packedPoint P rfl table 651=(P.nodePole (nodePaletteIndex 57) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=651 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (651:ℕ)≠0),dite_eq_right none]
    rfl
  have at652 : packedPoint P rfl table 652=(P.nodePole (nodePaletteIndex 58) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=652 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (652:ℕ)≠0),dite_eq_right none]
    rfl
  have at653 : packedPoint P rfl table 653=(P.nodePole (nodePaletteIndex 59) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=653 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (653:ℕ)≠0),dite_eq_right none]
    rfl
  have at654 : packedPoint P rfl table 654=(P.nodePole (nodePaletteIndex 60) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=654 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (654:ℕ)≠0),dite_eq_right none]
    rfl
  have at655 : packedPoint P rfl table 655=(P.nodePole (nodePaletteIndex 61) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=655 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (655:ℕ)≠0),dite_eq_right none]
    rfl
  have at656 : packedPoint P rfl table 656=(P.nodePole (nodePaletteIndex 62) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=656 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (656:ℕ)≠0),dite_eq_right none]
    rfl
  have at657 : packedPoint P rfl table 657=(P.nodePole (nodePaletteIndex 63) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=657 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (657:ℕ)≠0),dite_eq_right none]
    rfl
  have at658 : packedPoint P rfl table 658=(P.nodePole (nodePaletteIndex 64) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=658 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (658:ℕ)≠0),dite_eq_right none]
    rfl
  have at641 : packedPoint P rfl table 641=(P.nodePole (nodePaletteIndex 47) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=641 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (641:ℕ)≠0),dite_eq_right none]
    rfl
  have at659 : packedPoint P rfl table 659=(P.nodePole (nodePaletteIndex 65) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=659 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (659:ℕ)≠0),dite_eq_right none]
    rfl
  have at642 : packedPoint P rfl table 642=(P.nodePole (nodePaletteIndex 48) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=642 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (642:ℕ)≠0),dite_eq_right none]
    rfl
  have at643 : packedPoint P rfl table 643=(P.nodePole (nodePaletteIndex 49) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=643 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (643:ℕ)≠0),dite_eq_right none]
    rfl
  have at644 : packedPoint P rfl table 644=(P.nodePole (nodePaletteIndex 50) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=644 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (644:ℕ)≠0),dite_eq_right none]
    rfl
  have at645 : packedPoint P rfl table 645=(P.nodePole (nodePaletteIndex 51) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=645 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (645:ℕ)≠0),dite_eq_right none]
    rfl
  have at646 : packedPoint P rfl table 646=(P.nodePole (nodePaletteIndex 52) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=646 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (646:ℕ)≠0),dite_eq_right none]
    rfl
  have at647 : packedPoint P rfl table 647=(P.nodePole (nodePaletteIndex 53) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=647 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (647:ℕ)≠0),dite_eq_right none]
    rfl
  have at648 : packedPoint P rfl table 648=(P.nodePole (nodePaletteIndex 54) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=648 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (648:ℕ)≠0),dite_eq_right none]
    rfl
  have at282 : packedPoint P rfl table 282=(P.nodePole (nodePaletteIndex 0) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=282 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (282:ℕ)≠0),dite_eq_right none]
    rfl
  have at283 : packedPoint P rfl table 283=(P.nodePole (nodePaletteIndex 1) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=283 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (283:ℕ)≠0),dite_eq_right none]
    rfl
  have at292 : packedPoint P rfl table 292=(P.nodePole (nodePaletteIndex 10) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=292 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (292:ℕ)≠0),dite_eq_right none]
    rfl
  have at293 : packedPoint P rfl table 293=(P.nodePole (nodePaletteIndex 11) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=293 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (293:ℕ)≠0),dite_eq_right none]
    rfl
  have at294 : packedPoint P rfl table 294=(P.nodePole (nodePaletteIndex 12) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=294 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (294:ℕ)≠0),dite_eq_right none]
    rfl
  have at295 : packedPoint P rfl table 295=(P.nodePole (nodePaletteIndex 13) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=295 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (295:ℕ)≠0),dite_eq_right none]
    rfl
  have at296 : packedPoint P rfl table 296=(P.nodePole (nodePaletteIndex 14) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=296 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (296:ℕ)≠0),dite_eq_right none]
    rfl
  have at297 : packedPoint P rfl table 297=(P.nodePole (nodePaletteIndex 15) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=297 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (297:ℕ)≠0),dite_eq_right none]
    rfl
  have at298 : packedPoint P rfl table 298=(P.nodePole (nodePaletteIndex 16) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=298 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (298:ℕ)≠0),dite_eq_right none]
    rfl
  have at299 : packedPoint P rfl table 299=(P.nodePole (nodePaletteIndex 17) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=299 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (299:ℕ)≠0),dite_eq_right none]
    rfl
  have at300 : packedPoint P rfl table 300=(P.nodePole (nodePaletteIndex 18) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=300 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (300:ℕ)≠0),dite_eq_right none]
    rfl
  have at301 : packedPoint P rfl table 301=(P.nodePole (nodePaletteIndex 19) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=301 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (301:ℕ)≠0),dite_eq_right none]
    rfl
  have at284 : packedPoint P rfl table 284=(P.nodePole (nodePaletteIndex 2) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=284 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (284:ℕ)≠0),dite_eq_right none]
    rfl
  have at302 : packedPoint P rfl table 302=(P.nodePole (nodePaletteIndex 20) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=302 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (302:ℕ)≠0),dite_eq_right none]
    rfl
  have at303 : packedPoint P rfl table 303=(P.nodePole (nodePaletteIndex 21) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=303 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (303:ℕ)≠0),dite_eq_right none]
    rfl
  have at285 : packedPoint P rfl table 285=(P.nodePole (nodePaletteIndex 3) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=285 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (285:ℕ)≠0),dite_eq_right none]
    rfl
  have at286 : packedPoint P rfl table 286=(P.nodePole (nodePaletteIndex 4) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=286 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (286:ℕ)≠0),dite_eq_right none]
    rfl
  have at287 : packedPoint P rfl table 287=(P.nodePole (nodePaletteIndex 5) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=287 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (287:ℕ)≠0),dite_eq_right none]
    rfl
  have at288 : packedPoint P rfl table 288=(P.nodePole (nodePaletteIndex 6) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=288 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (288:ℕ)≠0),dite_eq_right none]
    rfl
  have at289 : packedPoint P rfl table 289=(P.nodePole (nodePaletteIndex 7) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=289 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (289:ℕ)≠0),dite_eq_right none]
    rfl
  have at290 : packedPoint P rfl table 290=(P.nodePole (nodePaletteIndex 8) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=290 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (290:ℕ)≠0),dite_eq_right none]
    rfl
  have at291 : packedPoint P rfl table 291=(P.nodePole (nodePaletteIndex 9) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=291 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (291:ℕ)≠0),dite_eq_right none]
    rfl
  have at461 : packedPoint P rfl table 461=(P.nodePole (nodePaletteIndex 22) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=461 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (461:ℕ)≠0),dite_eq_right none]
    rfl
  have at462 : packedPoint P rfl table 462=(P.nodePole (nodePaletteIndex 23) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=462 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (462:ℕ)≠0),dite_eq_right none]
    rfl
  have at471 : packedPoint P rfl table 471=(P.nodePole (nodePaletteIndex 32) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=471 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (471:ℕ)≠0),dite_eq_right none]
    rfl
  have at472 : packedPoint P rfl table 472=(P.nodePole (nodePaletteIndex 33) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=472 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (472:ℕ)≠0),dite_eq_right none]
    rfl
  have at473 : packedPoint P rfl table 473=(P.nodePole (nodePaletteIndex 34) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=473 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (473:ℕ)≠0),dite_eq_right none]
    rfl
  have at474 : packedPoint P rfl table 474=(P.nodePole (nodePaletteIndex 35) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=474 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (474:ℕ)≠0),dite_eq_right none]
    rfl
  have at475 : packedPoint P rfl table 475=(P.nodePole (nodePaletteIndex 36) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=475 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (475:ℕ)≠0),dite_eq_right none]
    rfl
  have at476 : packedPoint P rfl table 476=(P.nodePole (nodePaletteIndex 37) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=476 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (476:ℕ)≠0),dite_eq_right none]
    rfl
  have at477 : packedPoint P rfl table 477=(P.nodePole (nodePaletteIndex 38) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=477 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (477:ℕ)≠0),dite_eq_right none]
    rfl
  have at478 : packedPoint P rfl table 478=(P.nodePole (nodePaletteIndex 39) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=478 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (478:ℕ)≠0),dite_eq_right none]
    rfl
  have at479 : packedPoint P rfl table 479=(P.nodePole (nodePaletteIndex 40) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=479 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (479:ℕ)≠0),dite_eq_right none]
    rfl
  have at480 : packedPoint P rfl table 480=(P.nodePole (nodePaletteIndex 41) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=480 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (480:ℕ)≠0),dite_eq_right none]
    rfl
  have at463 : packedPoint P rfl table 463=(P.nodePole (nodePaletteIndex 24) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=463 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (463:ℕ)≠0),dite_eq_right none]
    rfl
  have at481 : packedPoint P rfl table 481=(P.nodePole (nodePaletteIndex 42) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=481 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (481:ℕ)≠0),dite_eq_right none]
    rfl
  have at482 : packedPoint P rfl table 482=(P.nodePole (nodePaletteIndex 43) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=482 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (482:ℕ)≠0),dite_eq_right none]
    rfl
  have at483 : packedPoint P rfl table 483=(P.nodePole (nodePaletteIndex 44) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=483 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (483:ℕ)≠0),dite_eq_right none]
    rfl
  have at464 : packedPoint P rfl table 464=(P.nodePole (nodePaletteIndex 25) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=464 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (464:ℕ)≠0),dite_eq_right none]
    rfl
  have at465 : packedPoint P rfl table 465=(P.nodePole (nodePaletteIndex 26) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=465 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (465:ℕ)≠0),dite_eq_right none]
    rfl
  have at466 : packedPoint P rfl table 466=(P.nodePole (nodePaletteIndex 27) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=466 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (466:ℕ)≠0),dite_eq_right none]
    rfl
  have at467 : packedPoint P rfl table 467=(P.nodePole (nodePaletteIndex 28) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=467 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (467:ℕ)≠0),dite_eq_right none]
    rfl
  have at468 : packedPoint P rfl table 468=(P.nodePole (nodePaletteIndex 29) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=468 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (468:ℕ)≠0),dite_eq_right none]
    rfl
  have at469 : packedPoint P rfl table 469=(P.nodePole (nodePaletteIndex 30) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=469 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (469:ℕ)≠0),dite_eq_right none]
    rfl
  have at470 : packedPoint P rfl table 470=(P.nodePole (nodePaletteIndex 31) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=470 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (470:ℕ)≠0),dite_eq_right none]
    rfl
  have at2 : packedPoint P rfl table 2=P.scalar 2 := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=2 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (2:ℕ)≠0),dite_eq_right none]
    rfl
  have at9 : packedPoint P rfl table 9=P.scalar 9 := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=9 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (9:ℕ)≠0),dite_eq_right none]
    rfl
  have at14 : packedPoint P rfl table 14=(P.extColumn ⟨0,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=14 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (14:ℕ)≠0),dite_eq_right none]
    rfl
  have at15 : packedPoint P rfl table 15=(P.extColumn ⟨1,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=15 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (15:ℕ)≠0),dite_eq_right none]
    rfl
  have at24 : packedPoint P rfl table 24=(P.extColumn ⟨10,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=24 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (24:ℕ)≠0),dite_eq_right none]
    rfl
  have at25 : packedPoint P rfl table 25=(P.extColumn ⟨11,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=25 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (25:ℕ)≠0),dite_eq_right none]
    rfl
  have at26 : packedPoint P rfl table 26=(P.extColumn ⟨12,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=26 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (26:ℕ)≠0),dite_eq_right none]
    rfl
  have at27 : packedPoint P rfl table 27=(P.extColumn ⟨13,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=27 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (27:ℕ)≠0),dite_eq_right none]
    rfl
  have at28 : packedPoint P rfl table 28=(P.extColumn ⟨14,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=28 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (28:ℕ)≠0),dite_eq_right none]
    rfl
  have at29 : packedPoint P rfl table 29=(P.extColumn ⟨15,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=29 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (29:ℕ)≠0),dite_eq_right none]
    rfl
  have at30 : packedPoint P rfl table 30=(P.extColumn ⟨16,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=30 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (30:ℕ)≠0),dite_eq_right none]
    rfl
  have at31 : packedPoint P rfl table 31=(P.extColumn ⟨17,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=31 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (31:ℕ)≠0),dite_eq_right none]
    rfl
  have at32 : packedPoint P rfl table 32=(P.extColumn ⟨18,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=32 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (32:ℕ)≠0),dite_eq_right none]
    rfl
  have at16 : packedPoint P rfl table 16=(P.extColumn ⟨2,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=16 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (16:ℕ)≠0),dite_eq_right none]
    rfl
  have at34 : packedPoint P rfl table 34=(P.extColumn ⟨20,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=34 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (34:ℕ)≠0),dite_eq_right none]
    rfl
  have at35 : packedPoint P rfl table 35=(P.extColumn ⟨21,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=35 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (35:ℕ)≠0),dite_eq_right none]
    rfl
  have at40 : packedPoint P rfl table 40=(P.extColumn ⟨26,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=40 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (40:ℕ)≠0),dite_eq_right none]
    rfl
  have at17 : packedPoint P rfl table 17=(P.extColumn ⟨3,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=17 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (17:ℕ)≠0),dite_eq_right none]
    rfl
  have at18 : packedPoint P rfl table 18=(P.extColumn ⟨4,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=18 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (18:ℕ)≠0),dite_eq_right none]
    rfl
  have at19 : packedPoint P rfl table 19=(P.extColumn ⟨5,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=19 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (19:ℕ)≠0),dite_eq_right none]
    rfl
  have at20 : packedPoint P rfl table 20=(P.extColumn ⟨6,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=20 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (20:ℕ)≠0),dite_eq_right none]
    rfl
  have at21 : packedPoint P rfl table 21=(P.extColumn ⟨7,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=21 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (21:ℕ)≠0),dite_eq_right none]
    rfl
  have at22 : packedPoint P rfl table 22=(P.extColumn ⟨8,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=22 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (22:ℕ)≠0),dite_eq_right none]
    rfl
  have at23 : packedPoint P rfl table 23=(P.extColumn ⟨9,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=23 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (23:ℕ)≠0),dite_eq_right none]
    rfl
  have at95 : packedPoint P rfl table 95=(P.extPole 0 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=95 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (95:ℕ)≠0),dite_eq_right none]
    rfl
  have at96 : packedPoint P rfl table 96=(P.extPole 1 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=96 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (96:ℕ)≠0),dite_eq_right none]
    rfl
  have at105 : packedPoint P rfl table 105=(P.extPole 10 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=105 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (105:ℕ)≠0),dite_eq_right none]
    rfl
  have at106 : packedPoint P rfl table 106=(P.extPole 11 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=106 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (106:ℕ)≠0),dite_eq_right none]
    rfl
  have at107 : packedPoint P rfl table 107=(P.extPole 12 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=107 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (107:ℕ)≠0),dite_eq_right none]
    rfl
  have at108 : packedPoint P rfl table 108=(P.extPole 13 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=108 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (108:ℕ)≠0),dite_eq_right none]
    rfl
  have at109 : packedPoint P rfl table 109=(P.extPole 14 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=109 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (109:ℕ)≠0),dite_eq_right none]
    rfl
  have at110 : packedPoint P rfl table 110=(P.extPole 15 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=110 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (110:ℕ)≠0),dite_eq_right none]
    rfl
  have at111 : packedPoint P rfl table 111=(P.extPole 16 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=111 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (111:ℕ)≠0),dite_eq_right none]
    rfl
  have at112 : packedPoint P rfl table 112=(P.extPole 17 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=112 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (112:ℕ)≠0),dite_eq_right none]
    rfl
  have at113 : packedPoint P rfl table 113=(P.extPole 18 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=113 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (113:ℕ)≠0),dite_eq_right none]
    rfl
  have at114 : packedPoint P rfl table 114=(P.extPole 19 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=114 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (114:ℕ)≠0),dite_eq_right none]
    rfl
  have at97 : packedPoint P rfl table 97=(P.extPole 2 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=97 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (97:ℕ)≠0),dite_eq_right none]
    rfl
  have at115 : packedPoint P rfl table 115=(P.extPole 20 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=115 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (115:ℕ)≠0),dite_eq_right none]
    rfl
  have at116 : packedPoint P rfl table 116=(P.extPole 21 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=116 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (116:ℕ)≠0),dite_eq_right none]
    rfl
  have at117 : packedPoint P rfl table 117=(P.extPole 22 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=117 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (117:ℕ)≠0),dite_eq_right none]
    rfl
  have at118 : packedPoint P rfl table 118=(P.extPole 23 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=118 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (118:ℕ)≠0),dite_eq_right none]
    rfl
  have at119 : packedPoint P rfl table 119=(P.extPole 24 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=119 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (119:ℕ)≠0),dite_eq_right none]
    rfl
  have at120 : packedPoint P rfl table 120=(P.extPole 25 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=120 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (120:ℕ)≠0),dite_eq_right none]
    rfl
  have at121 : packedPoint P rfl table 121=(P.extPole 26 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=121 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (121:ℕ)≠0),dite_eq_right none]
    rfl
  have at122 : packedPoint P rfl table 122=(P.extPole 27 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=122 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (122:ℕ)≠0),dite_eq_right none]
    rfl
  have at123 : packedPoint P rfl table 123=(P.extPole 28 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=123 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (123:ℕ)≠0),dite_eq_right none]
    rfl
  have at124 : packedPoint P rfl table 124=(P.extPole 29 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=124 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (124:ℕ)≠0),dite_eq_right none]
    rfl
  have at98 : packedPoint P rfl table 98=(P.extPole 3 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=98 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (98:ℕ)≠0),dite_eq_right none]
    rfl
  have at125 : packedPoint P rfl table 125=(P.extPole 30 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=125 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (125:ℕ)≠0),dite_eq_right none]
    rfl
  have at126 : packedPoint P rfl table 126=(P.extPole 31 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=126 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (126:ℕ)≠0),dite_eq_right none]
    rfl
  have at99 : packedPoint P rfl table 99=(P.extPole 4 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=99 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (99:ℕ)≠0),dite_eq_right none]
    rfl
  have at100 : packedPoint P rfl table 100=(P.extPole 5 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=100 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (100:ℕ)≠0),dite_eq_right none]
    rfl
  have at101 : packedPoint P rfl table 101=(P.extPole 6 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=101 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (101:ℕ)≠0),dite_eq_right none]
    rfl
  have at102 : packedPoint P rfl table 102=(P.extPole 7 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=102 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (102:ℕ)≠0),dite_eq_right none]
    rfl
  have at103 : packedPoint P rfl table 103=(P.extPole 8 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=103 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (103:ℕ)≠0),dite_eq_right none]
    rfl
  have at104 : packedPoint P rfl table 104=(P.extPole 9 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=104 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (104:ℕ)≠0),dite_eq_right none]
    rfl
  have at661 : packedPoint P rfl table 661=((P.originalBig 2).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=661 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (661:ℕ)≠0),dite_eq_right none]
    rfl
  have at305 : packedPoint P rfl table 305=((P.originalBig 0).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=305 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (305:ℕ)≠0),dite_eq_right none]
    rfl
  have at485 : packedPoint P rfl table 485=((P.originalBig 1).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=485 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (485:ℕ)≠0),dite_eq_right none]
    rfl
  have at545 : packedPoint P rfl table 545=((P.originalBucket .largeOrder 2 1).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=545 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (545:ℕ)≠0),dite_eq_right none]
    rfl
  have at539 : packedPoint P rfl table 539=((P.originalBucket .highPole 2 1).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=539 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (539:ℕ)≠0),dite_eq_right none]
    rfl
  have at533 : packedPoint P rfl table 533=((P.originalBucket .remainder 2 1).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=533 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (533:ℕ)≠0),dite_eq_right none]
    rfl
  have at563 : packedPoint P rfl table 563=((P.originalBucket .largeOrder 2 2).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=563 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (563:ℕ)≠0),dite_eq_right none]
    rfl
  have at557 : packedPoint P rfl table 557=((P.originalBucket .highPole 2 2).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=557 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (557:ℕ)≠0),dite_eq_right none]
    rfl
  have at551 : packedPoint P rfl table 551=((P.originalBucket .remainder 2 2).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=551 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (551:ℕ)≠0),dite_eq_right none]
    rfl
  have at581 : packedPoint P rfl table 581=((P.originalBucket .largeOrder 2 3).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=581 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (581:ℕ)≠0),dite_eq_right none]
    rfl
  have at575 : packedPoint P rfl table 575=((P.originalBucket .highPole 2 3).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=575 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (575:ℕ)≠0),dite_eq_right none]
    rfl
  have at569 : packedPoint P rfl table 569=((P.originalBucket .remainder 2 3).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=569 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (569:ℕ)≠0),dite_eq_right none]
    rfl
  have at599 : packedPoint P rfl table 599=((P.originalBucket .largeOrder 2 4).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=599 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (599:ℕ)≠0),dite_eq_right none]
    rfl
  have at593 : packedPoint P rfl table 593=((P.originalBucket .highPole 2 4).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=593 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (593:ℕ)≠0),dite_eq_right none]
    rfl
  have at587 : packedPoint P rfl table 587=((P.originalBucket .remainder 2 4).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=587 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (587:ℕ)≠0),dite_eq_right none]
    rfl
  have at617 : packedPoint P rfl table 617=((P.originalBucket .largeOrder 2 5).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=617 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (617:ℕ)≠0),dite_eq_right none]
    rfl
  have at611 : packedPoint P rfl table 611=((P.originalBucket .highPole 2 5).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=611 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (611:ℕ)≠0),dite_eq_right none]
    rfl
  have at605 : packedPoint P rfl table 605=((P.originalBucket .remainder 2 5).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=605 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (605:ℕ)≠0),dite_eq_right none]
    rfl
  have at635 : packedPoint P rfl table 635=((P.originalBucket .largeOrder 2 6).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=635 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (635:ℕ)≠0),dite_eq_right none]
    rfl
  have at629 : packedPoint P rfl table 629=((P.originalBucket .highPole 2 6).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=629 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (629:ℕ)≠0),dite_eq_right none]
    rfl
  have at623 : packedPoint P rfl table 623=((P.originalBucket .remainder 2 6).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=623 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (623:ℕ)≠0),dite_eq_right none]
    rfl
  have at527 : packedPoint P rfl table 527=((P.originalBucket .largeOrder 2 0).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=527 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (527:ℕ)≠0),dite_eq_right none]
    rfl
  have at521 : packedPoint P rfl table 521=((P.originalBucket .highPole 2 0).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=521 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (521:ℕ)≠0),dite_eq_right none]
    rfl
  have at515 : packedPoint P rfl table 515=((P.originalBucket .remainder 2 0).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=515 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (515:ℕ)≠0),dite_eq_right none]
    rfl
  have at188 : packedPoint P rfl table 188=((P.originalBucket .largeOrder 0 1).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=188 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (188:ℕ)≠0),dite_eq_right none]
    rfl
  have at182 : packedPoint P rfl table 182=((P.originalBucket .highPole 0 1).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=182 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (182:ℕ)≠0),dite_eq_right none]
    rfl
  have at176 : packedPoint P rfl table 176=((P.originalBucket .remainder 0 1).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=176 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (176:ℕ)≠0),dite_eq_right none]
    rfl
  have at206 : packedPoint P rfl table 206=((P.originalBucket .largeOrder 0 2).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=206 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (206:ℕ)≠0),dite_eq_right none]
    rfl
  have at200 : packedPoint P rfl table 200=((P.originalBucket .highPole 0 2).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=200 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (200:ℕ)≠0),dite_eq_right none]
    rfl
  have at194 : packedPoint P rfl table 194=((P.originalBucket .remainder 0 2).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=194 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (194:ℕ)≠0),dite_eq_right none]
    rfl
  have at170 : packedPoint P rfl table 170=((P.originalBucket .largeOrder 0 0).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=170 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (170:ℕ)≠0),dite_eq_right none]
    rfl
  have at164 : packedPoint P rfl table 164=((P.originalBucket .highPole 0 0).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=164 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (164:ℕ)≠0),dite_eq_right none]
    rfl
  have at158 : packedPoint P rfl table 158=((P.originalBucket .remainder 0 0).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=158 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (158:ℕ)≠0),dite_eq_right none]
    rfl
  have at224 : packedPoint P rfl table 224=((P.originalBucket .largeOrder 0 3).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=224 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (224:ℕ)≠0),dite_eq_right none]
    rfl
  have at218 : packedPoint P rfl table 218=((P.originalBucket .highPole 0 3).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=218 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (218:ℕ)≠0),dite_eq_right none]
    rfl
  have at212 : packedPoint P rfl table 212=((P.originalBucket .remainder 0 3).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=212 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (212:ℕ)≠0),dite_eq_right none]
    rfl
  have at242 : packedPoint P rfl table 242=((P.originalBucket .largeOrder 0 4).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=242 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (242:ℕ)≠0),dite_eq_right none]
    rfl
  have at236 : packedPoint P rfl table 236=((P.originalBucket .highPole 0 4).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=236 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (236:ℕ)≠0),dite_eq_right none]
    rfl
  have at230 : packedPoint P rfl table 230=((P.originalBucket .remainder 0 4).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=230 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (230:ℕ)≠0),dite_eq_right none]
    rfl
  have at260 : packedPoint P rfl table 260=((P.originalBucket .largeOrder 0 5).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=260 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (260:ℕ)≠0),dite_eq_right none]
    rfl
  have at254 : packedPoint P rfl table 254=((P.originalBucket .highPole 0 5).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=254 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (254:ℕ)≠0),dite_eq_right none]
    rfl
  have at248 : packedPoint P rfl table 248=((P.originalBucket .remainder 0 5).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=248 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (248:ℕ)≠0),dite_eq_right none]
    rfl
  have at278 : packedPoint P rfl table 278=((P.originalBucket .largeOrder 0 6).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=278 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (278:ℕ)≠0),dite_eq_right none]
    rfl
  have at272 : packedPoint P rfl table 272=((P.originalBucket .highPole 0 6).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=272 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (272:ℕ)≠0),dite_eq_right none]
    rfl
  have at266 : packedPoint P rfl table 266=((P.originalBucket .remainder 0 6).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=266 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (266:ℕ)≠0),dite_eq_right none]
    rfl
  have at367 : packedPoint P rfl table 367=((P.originalBucket .largeOrder 1 1).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=367 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (367:ℕ)≠0),dite_eq_right none]
    rfl
  have at361 : packedPoint P rfl table 361=((P.originalBucket .highPole 1 1).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=361 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (361:ℕ)≠0),dite_eq_right none]
    rfl
  have at355 : packedPoint P rfl table 355=((P.originalBucket .remainder 1 1).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=355 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (355:ℕ)≠0),dite_eq_right none]
    rfl
  have at385 : packedPoint P rfl table 385=((P.originalBucket .largeOrder 1 2).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=385 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (385:ℕ)≠0),dite_eq_right none]
    rfl
  have at379 : packedPoint P rfl table 379=((P.originalBucket .highPole 1 2).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=379 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (379:ℕ)≠0),dite_eq_right none]
    rfl
  have at373 : packedPoint P rfl table 373=((P.originalBucket .remainder 1 2).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=373 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (373:ℕ)≠0),dite_eq_right none]
    rfl
  have at349 : packedPoint P rfl table 349=((P.originalBucket .largeOrder 1 0).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=349 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (349:ℕ)≠0),dite_eq_right none]
    rfl
  have at343 : packedPoint P rfl table 343=((P.originalBucket .highPole 1 0).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=343 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (343:ℕ)≠0),dite_eq_right none]
    rfl
  have at337 : packedPoint P rfl table 337=((P.originalBucket .remainder 1 0).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=337 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (337:ℕ)≠0),dite_eq_right none]
    rfl
  have at403 : packedPoint P rfl table 403=((P.originalBucket .largeOrder 1 3).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=403 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (403:ℕ)≠0),dite_eq_right none]
    rfl
  have at397 : packedPoint P rfl table 397=((P.originalBucket .highPole 1 3).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=397 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (397:ℕ)≠0),dite_eq_right none]
    rfl
  have at391 : packedPoint P rfl table 391=((P.originalBucket .remainder 1 3).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=391 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (391:ℕ)≠0),dite_eq_right none]
    rfl
  have at421 : packedPoint P rfl table 421=((P.originalBucket .largeOrder 1 4).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=421 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (421:ℕ)≠0),dite_eq_right none]
    rfl
  have at415 : packedPoint P rfl table 415=((P.originalBucket .highPole 1 4).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=415 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (415:ℕ)≠0),dite_eq_right none]
    rfl
  have at409 : packedPoint P rfl table 409=((P.originalBucket .remainder 1 4).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=409 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (409:ℕ)≠0),dite_eq_right none]
    rfl
  have at439 : packedPoint P rfl table 439=((P.originalBucket .largeOrder 1 5).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=439 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (439:ℕ)≠0),dite_eq_right none]
    rfl
  have at433 : packedPoint P rfl table 433=((P.originalBucket .highPole 1 5).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=433 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (433:ℕ)≠0),dite_eq_right none]
    rfl
  have at427 : packedPoint P rfl table 427=((P.originalBucket .remainder 1 5).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=427 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (427:ℕ)≠0),dite_eq_right none]
    rfl
  have at457 : packedPoint P rfl table 457=((P.originalBucket .largeOrder 1 6).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=457 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (457:ℕ)≠0),dite_eq_right none]
    rfl
  have at451 : packedPoint P rfl table 451=((P.originalBucket .highPole 1 6).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=451 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (451:ℕ)≠0),dite_eq_right none]
    rfl
  have at445 : packedPoint P rfl table 445=((P.originalBucket .remainder 1 6).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=445 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (445:ℕ)≠0),dite_eq_right none]
    rfl
  have at127 : packedPoint P rfl table 127=(P.exteriorBig.leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=127 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (127:ℕ)≠0),dite_eq_right none]
    rfl
  have at55 : packedPoint P rfl table 55=((P.exteriorBucket .largeOrder 0).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=55 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (55:ℕ)≠0),dite_eq_right none]
    rfl
  have at73 : packedPoint P rfl table 73=((P.exteriorBucket .largeOrder 1).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=73 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (73:ℕ)≠0),dite_eq_right none]
    rfl
  have at91 : packedPoint P rfl table 91=((P.exteriorBucket .largeOrder 2).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=91 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (91:ℕ)≠0),dite_eq_right none]
    rfl
  have at49 : packedPoint P rfl table 49=((P.exteriorBucket .highPole 0).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=49 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (49:ℕ)≠0),dite_eq_right none]
    rfl
  have at67 : packedPoint P rfl table 67=((P.exteriorBucket .highPole 1).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=67 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (67:ℕ)≠0),dite_eq_right none]
    rfl
  have at85 : packedPoint P rfl table 85=((P.exteriorBucket .highPole 2).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=85 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (85:ℕ)≠0),dite_eq_right none]
    rfl
  have at43 : packedPoint P rfl table 43=((P.exteriorBucket .remainder 0).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=43 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (43:ℕ)≠0),dite_eq_right none]
    rfl
  have at61 : packedPoint P rfl table 61=((P.exteriorBucket .remainder 1).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=61 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (61:ℕ)≠0),dite_eq_right none]
    rfl
  have at79 : packedPoint P rfl table 79=((P.exteriorBucket .remainder 2).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=79 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (79:ℕ)≠0),dite_eq_right none]
    rfl
  simp only [at664,at488,at489,at490,at499,at500,at501,at502,at503,at504,at505,at506,at508,at491,at509,at492,at493,at494,at495,at496,at497,at498,at131,at132,at141,at142,at143,at144,at145,at146,at148,at149,at133,at151,at153,at155,at134,at135,at136,at137,at138,at139,at140,at308,at309,at318,at319,at320,at321,at322,at323,at324,at325,at326,at327,at310,at328,at330,at331,at311,at312,at313,at314,at315,at316,at317,at639,at640,at649,at650,at651,at652,at653,at654,at655,at656,at657,at658,at641,at659,at642,at643,at644,at645,at646,at647,at648,at282,at283,at292,at293,at294,at295,at296,at297,at298,at299,at300,at301,at284,at302,at303,at285,at286,at287,at288,at289,at290,at291,at461,at462,at471,at472,at473,at474,at475,at476,at477,at478,at479,at480,at463,at481,at482,at483,at464,at465,at466,at467,at468,at469,at470,at2,at9,at14,at15,at24,at25,at26,at27,at28,at29,at30,at31,at32,at16,at34,at35,at40,at17,at18,at19,at20,at21,at22,at23,at95,at96,at105,at106,at107,at108,at109,at110,at111,at112,at113,at114,at97,at115,at116,at117,at118,at119,at120,at121,at122,at123,at124,at98,at125,at126,at99,at100,at101,at102,at103,at104,at661,at305,at485,at545,at539,at533,at563,at557,at551,at581,at575,at569,at599,at593,at587,at617,at611,at605,at635,at629,at623,at527,at521,at515,at188,at182,at176,at206,at200,at194,at170,at164,at158,at224,at218,at212,at242,at236,at230,at260,at254,at248,at278,at272,at266,at367,at361,at355,at385,at379,at373,at349,at343,at337,at403,at397,at391,at421,at415,at409,at439,at433,at427,at457,at451,at445,at127,at55,at73,at91,at49,at67,at85,at43,at61,at79,empty488,empty664]
  simp only [packedExcess,packedOriginalCost,packedOriginalCount,packedExteriorFold,packedOriginalFold,
    packedPoleLeading,packedPoleR,packedPoleEven,packedEligibleHigh] at budget
  rw [sumOriginalKinds P (LevelOneRootColumn.leading)] at budget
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
  try simp only [sum_fin3,sum_fin7,sum_fin32,sum_fin66,finiteSum24,finiteSum25,finiteSum27] at budget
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
  try rw [asNumeral32_29] at budget
  try rw [asNumeral66_29] at budget
  try rw [asNumeral32_28] at budget
  try rw [asNumeral66_28] at budget
  try rw [asNumeral32_27] at budget
  try rw [asNumeral66_27] at budget
  try rw [asNumeral27_26] at budget
  try rw [asNumeral32_26] at budget
  try rw [asNumeral66_26] at budget
  try rw [asNumeral27_25] at budget
  try rw [asNumeral32_25] at budget
  try rw [asNumeral66_25] at budget
  try rw [asNumeral25_24] at budget
  try rw [asNumeral27_24] at budget
  try rw [asNumeral32_24] at budget
  try rw [asNumeral66_24] at budget
  try rw [asNumeral24_23] at budget
  try rw [asNumeral25_23] at budget
  try rw [asNumeral27_23] at budget
  try rw [asNumeral32_23] at budget
  try rw [asNumeral66_23] at budget
  try rw [asNumeral24_22] at budget
  try rw [asNumeral25_22] at budget
  try rw [asNumeral27_22] at budget
  try rw [asNumeral32_22] at budget
  try rw [asNumeral66_22] at budget
  try rw [asNumeral24_21] at budget
  try rw [asNumeral25_21] at budget
  try rw [asNumeral27_21] at budget
  try rw [asNumeral32_21] at budget
  try rw [asNumeral66_21] at budget
  try rw [asNumeral24_20] at budget
  try rw [asNumeral25_20] at budget
  try rw [asNumeral27_20] at budget
  try rw [asNumeral32_20] at budget
  try rw [asNumeral66_20] at budget
  try rw [asNumeral24_19] at budget
  try rw [asNumeral25_19] at budget
  try rw [asNumeral27_19] at budget
  try rw [asNumeral32_19] at budget
  try rw [asNumeral66_19] at budget
  try rw [asNumeral24_18] at budget
  try rw [asNumeral25_18] at budget
  try rw [asNumeral27_18] at budget
  try rw [asNumeral32_18] at budget
  try rw [asNumeral66_18] at budget
  try rw [asNumeral24_17] at budget
  try rw [asNumeral25_17] at budget
  try rw [asNumeral27_17] at budget
  try rw [asNumeral32_17] at budget
  try rw [asNumeral66_17] at budget
  try rw [asNumeral24_16] at budget
  try rw [asNumeral25_16] at budget
  try rw [asNumeral27_16] at budget
  try rw [asNumeral32_16] at budget
  try rw [asNumeral66_16] at budget
  try rw [asNumeral24_15] at budget
  try rw [asNumeral25_15] at budget
  try rw [asNumeral27_15] at budget
  try rw [asNumeral32_15] at budget
  try rw [asNumeral66_15] at budget
  try rw [asNumeral24_14] at budget
  try rw [asNumeral25_14] at budget
  try rw [asNumeral27_14] at budget
  try rw [asNumeral32_14] at budget
  try rw [asNumeral66_14] at budget
  try rw [asNumeral24_13] at budget
  try rw [asNumeral25_13] at budget
  try rw [asNumeral27_13] at budget
  try rw [asNumeral32_13] at budget
  try rw [asNumeral66_13] at budget
  try rw [asNumeral24_12] at budget
  try rw [asNumeral25_12] at budget
  try rw [asNumeral27_12] at budget
  try rw [asNumeral32_12] at budget
  try rw [asNumeral66_12] at budget
  try rw [asNumeral24_11] at budget
  try rw [asNumeral25_11] at budget
  try rw [asNumeral27_11] at budget
  try rw [asNumeral32_11] at budget
  try rw [asNumeral66_11] at budget
  try rw [asNumeral24_10] at budget
  try rw [asNumeral25_10] at budget
  try rw [asNumeral27_10] at budget
  try rw [asNumeral32_10] at budget
  try rw [asNumeral66_10] at budget
  try rw [asNumeral24_9] at budget
  try rw [asNumeral25_9] at budget
  try rw [asNumeral27_9] at budget
  try rw [asNumeral32_9] at budget
  try rw [asNumeral66_9] at budget
  try rw [asNumeral24_8] at budget
  try rw [asNumeral25_8] at budget
  try rw [asNumeral27_8] at budget
  try rw [asNumeral32_8] at budget
  try rw [asNumeral66_8] at budget
  try rw [asNumeral24_7] at budget
  try rw [asNumeral25_7] at budget
  try rw [asNumeral27_7] at budget
  try rw [asNumeral32_7] at budget
  try rw [asNumeral66_7] at budget
  try rw [asNumeral7_6] at budget
  try rw [asNumeral24_6] at budget
  try rw [asNumeral25_6] at budget
  try rw [asNumeral27_6] at budget
  try rw [asNumeral32_6] at budget
  try rw [asNumeral66_6] at budget
  try rw [asNumeral7_5] at budget
  try rw [asNumeral24_5] at budget
  try rw [asNumeral25_5] at budget
  try rw [asNumeral27_5] at budget
  try rw [asNumeral32_5] at budget
  try rw [asNumeral66_5] at budget
  try rw [asNumeral7_4] at budget
  try rw [asNumeral24_4] at budget
  try rw [asNumeral25_4] at budget
  try rw [asNumeral27_4] at budget
  try rw [asNumeral32_4] at budget
  try rw [asNumeral66_4] at budget
  try rw [asNumeral7_3] at budget
  try rw [asNumeral24_3] at budget
  try rw [asNumeral25_3] at budget
  try rw [asNumeral27_3] at budget
  try rw [asNumeral32_3] at budget
  try rw [asNumeral66_3] at budget
  try rw [asNumeral3_2] at budget
  try rw [asNumeral7_2] at budget
  try rw [asNumeral24_2] at budget
  try rw [asNumeral25_2] at budget
  try rw [asNumeral27_2] at budget
  try rw [asNumeral32_2] at budget
  try rw [asNumeral66_2] at budget
  try rw [asNumeral3_1] at budget
  try rw [asNumeral7_1] at budget
  try rw [asNumeral24_1] at budget
  try rw [asNumeral25_1] at budget
  try rw [asNumeral27_1] at budget
  try rw [asNumeral32_1] at budget
  try rw [asNumeral66_1] at budget
  try simp only [knownExt0leading,knownExt0middle,knownExt0order,knownExt1leading,knownExt1middle,knownExt1order,knownExt2leading,knownExt2middle,knownExt2order,knownExt3leading,knownExt3middle,knownExt3order,knownExt4leading,knownExt4middle,knownExt4order,knownExt5leading,knownExt5middle,knownExt5order,knownExt6leading,knownExt6middle,knownExt6order,knownExt7leading,knownExt7middle,knownExt7order,knownExt8leading,knownExt8middle,knownExt8order,knownExt9leading,knownExt9middle,knownExt9order,knownExt10leading,knownExt10middle,knownExt10order,knownExt11leading,knownExt11middle,knownExt11order,knownExt12leading,knownExt12middle,knownExt12order,knownExt13leading,knownExt13middle,knownExt13order,knownExt14leading,knownExt14middle,knownExt14order,knownExt15leading,knownExt15middle,knownExt15order,knownExt16leading,knownExt16middle,knownExt16order,knownExt17leading,knownExt17middle,knownExt17order,knownExt18leading,knownExt18middle,knownExt18order,knownExt19leading,knownExt19middle,knownExt19order,knownExt20leading,knownExt20middle,knownExt20order,knownExt21leading,knownExt21middle,knownExt21order,knownExt22leading,knownExt22middle,knownExt22order,knownExt23leading,knownExt23middle,knownExt23order,knownExt24leading,knownExt24middle,knownExt24order,knownExt25leading,knownExt25middle,knownExt25order,knownExt26leading,knownExt26middle,knownExt26order,knownH0leading,knownH0middle,knownH0order,knownH1leading,knownH1middle,knownH1order,knownH2leading,knownH2middle,knownH2order,knownH3leading,knownH3middle,knownH3order,knownH4leading,knownH4middle,knownH4order,knownH5leading,knownH5middle,knownH5order,knownH6leading,knownH6middle,knownH6order,knownH7leading,knownH7middle,knownH7order,knownH8leading,knownH8middle,knownH8order,knownH9leading,knownH9middle,knownH9order,knownH10leading,knownH10middle,knownH10order,knownH11leading,knownH11middle,knownH11order,knownH12leading,knownH12middle,knownH12order,knownH13leading,knownH13middle,knownH13order,knownH14leading,knownH14middle,knownH14order,knownH15leading,knownH15middle,knownH15order,knownH16leading,knownH16middle,knownH16order,knownH17leading,knownH17middle,knownH17order,knownH18leading,knownH18middle,knownH18order,knownH19leading,knownH19middle,knownH19order,knownH20leading,knownH20middle,knownH20order,knownH21leading,knownH21middle,knownH21order,knownH22leading,knownH22middle,knownH22order,knownH23leading,knownH23middle,knownH23order,knownH24leading,knownH24middle,knownH24order,knownT0leading,knownT0middle,knownT0order,knownT1leading,knownT1middle,knownT1order,knownT2leading,knownT2middle,knownT2order,knownT3leading,knownT3middle,knownT3order,knownT4leading,knownT4middle,knownT4order,knownT5leading,knownT5middle,knownT5order,knownT6leading,knownT6middle,knownT6order,knownT7leading,knownT7middle,knownT7order,knownT8leading,knownT8middle,knownT8order,knownT9leading,knownT9middle,knownT9order,knownT10leading,knownT10middle,knownT10order,knownT11leading,knownT11middle,knownT11order,knownT12leading,knownT12middle,knownT12order,knownT13leading,knownT13middle,knownT13order,knownT14leading,knownT14middle,knownT14order,knownT15leading,knownT15middle,knownT15order,knownT16leading,knownT16middle,knownT16order,knownT17leading,knownT17middle,knownT17order,knownT18leading,knownT18middle,knownT18order,knownT19leading,knownT19middle,knownT19order,knownT20leading,knownT20middle,knownT20order,knownT21leading,knownT21middle,knownT21order,knownT22leading,knownT22middle,knownT22order,knownT23leading,knownT23middle,knownT23order,knownT24leading,knownT24middle,knownT24order,knownT25leading,knownT25middle,knownT25order,knownT26leading,knownT26middle,knownT26order,knownB0leading,knownB0middle,knownB0order,knownB1leading,knownB1middle,knownB1order,knownB2leading,knownB2middle,knownB2order,knownB3leading,knownB3middle,knownB3order,knownB4leading,knownB4middle,knownB4order,knownB5leading,knownB5middle,knownB5order,knownB6leading,knownB6middle,knownB6order,knownB7leading,knownB7middle,knownB7order,knownB8leading,knownB8middle,knownB8order,knownB9leading,knownB9middle,knownB9order,knownB10leading,knownB10middle,knownB10order,knownB11leading,knownB11middle,knownB11order,knownB12leading,knownB12middle,knownB12order,knownB13leading,knownB13middle,knownB13order,knownB14leading,knownB14middle,knownB14order,knownB15leading,knownB15middle,knownB15order,knownB16leading,knownB16middle,knownB16order,knownB17leading,knownB17middle,knownB17order,knownB18leading,knownB18middle,knownB18order,knownB19leading,knownB19middle,knownB19order,knownB20leading,knownB20middle,knownB20order,knownB21leading,knownB21middle,knownB21order,knownB22leading,knownB22middle,knownB22order,knownB23leading,knownB23middle,knownB23order,j0PaletteLeading0,j0PaletteLeading1,j0PaletteLeading2,j0PaletteLeading3,j0PaletteLeading4,j0PaletteLeading5,j0PaletteLeading6,j0PaletteLeading7,j0PaletteLeading8,j0PaletteLeading9,j0PaletteLeading10,j0PaletteLeading11,j0PaletteLeading12,j0PaletteLeading13,j0PaletteLeading14,j0PaletteLeading15,j0PaletteLeading16,j0PaletteLeading17,j0PaletteLeading18,j0PaletteLeading19,j0PaletteLeading20,j0PaletteLeading21,j0PaletteLeading22,j0PaletteLeading23,j0PaletteLeading24,j0PaletteLeading25,j0PaletteLeading26,j0PaletteLeading27,j0PaletteLeading28,j0PaletteLeading29,j0PaletteLeading30,j0PaletteLeading31,j0PaletteLeading32,j0PaletteLeading33,j0PaletteLeading34,j0PaletteLeading35,j0PaletteLeading36,j0PaletteLeading37,j0PaletteLeading38,j0PaletteLeading39,j0PaletteLeading40,j0PaletteLeading41,j0PaletteLeading42,j0PaletteLeading43,j0PaletteLeading44,j0PaletteLeading45,j0PaletteLeading46,j0PaletteLeading47,j0PaletteLeading48,j0PaletteLeading49,j0PaletteLeading50,j0PaletteLeading51,j0PaletteLeading52,j0PaletteLeading53,j0PaletteLeading54,j0PaletteLeading55,j0PaletteLeading56,j0PaletteLeading57,j0PaletteLeading58,j0PaletteLeading59,j0PaletteLeading60,j0PaletteLeading61,j0PaletteLeading62,j0PaletteLeading63,j0PaletteLeading64,j0PaletteLeading65,j0PaletteLeading66,j0PaletteLeading67,j0PaletteLeading68,j0PaletteLeading69,j0PaletteLeading70,j0PaletteLeading71,j0PaletteLeading72,j0PaletteLeading73,j0PaletteLeading74,j0PaletteLeading75,j0PaletteLeading76,j0PaletteLeading77,j0PaletteLeading78,j0PaletteLeading79,j0PaletteLeading80,j0PaletteLeading81,j0PaletteLeading82,j0PaletteLeading83,j0PaletteLeading84,j0PaletteLeading85,j0PaletteLeading86,j0PaletteLeading87,j0PaletteLeading88,j0PaletteLeading89,j0PaletteLeading90,j0PaletteLeading91,j0PaletteLeading92,j0PaletteLeading93,j0PaletteLeading94,j0PaletteLeading95,j0PaletteLeading96,j0PaletteLeading97] at budget
  try simp only [ordinalExt,ordinalH,ordinalT,ordinalB] at budget
  norm_num [AggregateWeights.measure,nodeShift,PositiveLedger.evenOrder,positiveRootBucketAt] at budget
  push_cast at budget
  linarith only [budget]
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint0

end Merged_BetaKernelPositiveModel0Wide266

-- merged module BetaKernelPositiveModel0Wide269
section Merged_BetaKernelPositiveModel0Wide269
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint0
open BetaKernelPositiveModel0Rows
open scoped Classical BigOperators
set_option maxHeartbeats 8500000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

private theorem semanticWide269 (x : ℕ→ℚ) (one : x 0=1) (h : ((x 11) = (((-4 : ℚ) * (x 14)) + ((-4 : ℚ) * (x 15)) + ((-3 : ℚ) * (x 16)) + ((-3 : ℚ) * (x 17)) + ((-3 : ℚ) * (x 18)) + ((-3 : ℚ) * (x 19)) + ((-3 : ℚ) * (x 20)) + ((-3 : ℚ) * (x 21)) + ((-2 : ℚ) * (x 22)) + ((-2 : ℚ) * (x 23)) + ((-2 : ℚ) * (x 24)) + ((-2 : ℚ) * (x 25)) + ((-2 : ℚ) * (x 26)) + ((-1 : ℚ) * (x 27)) + ((-1 : ℚ) * (x 28)) + ((-1 : ℚ) * (x 29)) + ((-1 : ℚ) * (x 30)) + (x 33) + (x 34) + (x 35) + ((2 : ℚ) * (x 36)) + ((3 : ℚ) * (x 37)) + ((4 : ℚ) * (x 38)) + ((5 : ℚ) * (x 39)) + (x 46) + (x 52) + (x 58) + (x 64) + (x 70) + (x 76) + (x 82) + (x 88) + (x 94) + ((-4 : ℚ) * (x 131)) + ((-3 : ℚ) * (x 132)) + ((-2 : ℚ) * (x 133)) + ((-2 : ℚ) * (x 134)) + ((-2 : ℚ) * (x 135)) + ((-2 : ℚ) * (x 136)) + ((-2 : ℚ) * (x 137)) + ((-2 : ℚ) * (x 138)) + ((-2 : ℚ) * (x 139)) + ((-1 : ℚ) * (x 140)) + ((-1 : ℚ) * (x 141)) + ((-1 : ℚ) * (x 142)) + ((-1 : ℚ) * (x 143)) + ((-1 : ℚ) * (x 144)) + (x 147) + (x 148) + ((2 : ℚ) * (x 149)) + ((3 : ℚ) * (x 150)) + ((3 : ℚ) * (x 151)) + ((4 : ℚ) * (x 152)) + ((4 : ℚ) * (x 153)) + ((5 : ℚ) * (x 154)) + ((5 : ℚ) * (x 155)) + (x 161) + (x 167) + (x 173) + (x 179) + (x 185) + (x 191) + (x 197) + (x 203) + (x 209) + (x 215) + (x 221) + (x 227) + (x 233) + (x 239) + (x 245) + (x 251) + (x 257) + (x 263) + (x 269) + (x 275) + (x 281) + ((-5 : ℚ) * (x 308)) + ((-4 : ℚ) * (x 309)) + ((-4 : ℚ) * (x 310)) + ((-4 : ℚ) * (x 311)) + ((-3 : ℚ) * (x 312)) + ((-3 : ℚ) * (x 313)) + ((-3 : ℚ) * (x 314)) + ((-3 : ℚ) * (x 315)) + ((-3 : ℚ) * (x 316)) + ((-3 : ℚ) * (x 317)) + ((-3 : ℚ) * (x 318)) + ((-2 : ℚ) * (x 319)) + ((-2 : ℚ) * (x 320)) + ((-2 : ℚ) * (x 321)) + ((-2 : ℚ) * (x 322)) + ((-2 : ℚ) * (x 323)) + ((-1 : ℚ) * (x 324)) + ((-1 : ℚ) * (x 325)) + ((-1 : ℚ) * (x 326)) + (x 329) + ((2 : ℚ) * (x 330)) + ((2 : ℚ) * (x 331)) + ((3 : ℚ) * (x 332)) + ((4 : ℚ) * (x 333)) + ((5 : ℚ) * (x 334)) + (x 340) + (x 346) + (x 352) + (x 358) + (x 364) + (x 370) + (x 376) + (x 382) + (x 388) + (x 394) + (x 400) + (x 406) + (x 412) + (x 418) + (x 424) + (x 430) + (x 436) + (x 442) + (x 448) + (x 454) + (x 460) + ((-5 : ℚ) * (x 489)) + ((-4 : ℚ) * (x 490)) + ((-3 : ℚ) * (x 491)) + ((-3 : ℚ) * (x 492)) + ((-3 : ℚ) * (x 493)) + ((-3 : ℚ) * (x 494)) + ((-3 : ℚ) * (x 495)) + ((-3 : ℚ) * (x 496)) + ((-3 : ℚ) * (x 497)) + ((-2 : ℚ) * (x 498)) + ((-2 : ℚ) * (x 499)) + ((-2 : ℚ) * (x 500)) + ((-2 : ℚ) * (x 501)) + ((-2 : ℚ) * (x 502)) + ((-1 : ℚ) * (x 503)) + ((-1 : ℚ) * (x 504)) + (x 507) + ((2 : ℚ) * (x 508)) + ((2 : ℚ) * (x 509)) + ((3 : ℚ) * (x 510)) + ((4 : ℚ) * (x 511)) + ((5 : ℚ) * (x 512)) + (x 518) + (x 524) + (x 530) + (x 536) + (x 542) + (x 548) + (x 554) + (x 560) + (x 566) + (x 572) + (x 578) + (x 584) + (x 590) + (x 596) + (x 602) + (x 608) + (x 614) + (x 620) + (x 626) + (x 632) + (x 638) + (x 8) + ((-1 : ℚ) * (x 95)) + ((-1 : ℚ) * (x 96)) + ((-1 : ℚ) * (x 97)) + ((-2 : ℚ) * (x 98)) + ((-2 : ℚ) * (x 99)) + ((-2 : ℚ) * (x 100)) + ((-3 : ℚ) * (x 101)) + ((-3 : ℚ) * (x 102)) + ((-3 : ℚ) * (x 103)) + ((-4 : ℚ) * (x 104)) + ((-4 : ℚ) * (x 105)) + ((-5 : ℚ) * (x 106)) + ((-5 : ℚ) * (x 107)) + ((-5 : ℚ) * (x 108)) + ((-6 : ℚ) * (x 109)) + ((-6 : ℚ) * (x 110)) + ((-7 : ℚ) * (x 111)) + ((-7 : ℚ) * (x 112)) + ((-7 : ℚ) * (x 113)) + ((-8 : ℚ) * (x 114)) + ((-8 : ℚ) * (x 115)) + ((-9 : ℚ) * (x 116)) + ((-9 : ℚ) * (x 117)) + ((-9 : ℚ) * (x 118)) + ((-10 : ℚ) * (x 119)) + ((-10 : ℚ) * (x 120)) + ((-10 : ℚ) * (x 121)) + ((-11 : ℚ) * (x 122)) + ((-11 : ℚ) * (x 123)) + ((-12 : ℚ) * (x 124)) + ((-12 : ℚ) * (x 125)) + ((-12 : ℚ) * (x 126)) + ((-1 : ℚ) * (x 129)) + ((-1 : ℚ) * (x 282)) + ((-2 : ℚ) * (x 283)) + ((-2 : ℚ) * (x 284)) + ((-3 : ℚ) * (x 285)) + ((-3 : ℚ) * (x 286)) + ((-3 : ℚ) * (x 287)) + ((-4 : ℚ) * (x 288)) + ((-5 : ℚ) * (x 289)) + ((-5 : ℚ) * (x 290)) + ((-6 : ℚ) * (x 291)) + ((-6 : ℚ) * (x 292)) + ((-6 : ℚ) * (x 293)) + ((-7 : ℚ) * (x 294)) + ((-8 : ℚ) * (x 295)) + ((-9 : ℚ) * (x 296)) + ((-9 : ℚ) * (x 297)) + ((-10 : ℚ) * (x 298)) + ((-10 : ℚ) * (x 299)) + ((-10 : ℚ) * (x 300)) + ((-11 : ℚ) * (x 301)) + ((-12 : ℚ) * (x 302)) + ((-12 : ℚ) * (x 303)) + ((-1 : ℚ) * (x 307)) + ((-1 : ℚ) * (x 461)) + ((-1 : ℚ) * (x 462)) + ((-2 : ℚ) * (x 463)) + ((-3 : ℚ) * (x 464)) + ((-3 : ℚ) * (x 465)) + ((-4 : ℚ) * (x 466)) + ((-4 : ℚ) * (x 467)) + ((-4 : ℚ) * (x 468)) + ((-5 : ℚ) * (x 469)) + ((-6 : ℚ) * (x 470)) + ((-6 : ℚ) * (x 471)) + ((-7 : ℚ) * (x 472)) + ((-7 : ℚ) * (x 473)) + ((-8 : ℚ) * (x 474)) + ((-8 : ℚ) * (x 475)) + ((-8 : ℚ) * (x 476)) + ((-9 : ℚ) * (x 477)) + ((-10 : ℚ) * (x 478)) + ((-10 : ℚ) * (x 479)) + ((-11 : ℚ) * (x 480)) + ((-11 : ℚ) * (x 481)) + ((-11 : ℚ) * (x 482)) + ((-12 : ℚ) * (x 483)) + ((-1 : ℚ) * (x 487)) + ((-1 : ℚ) * (x 639)) + ((-2 : ℚ) * (x 640)) + ((-3 : ℚ) * (x 641)) + ((-3 : ℚ) * (x 642)) + ((-4 : ℚ) * (x 643)) + ((-4 : ℚ) * (x 644)) + ((-4 : ℚ) * (x 645)) + ((-5 : ℚ) * (x 646)) + ((-6 : ℚ) * (x 647)) + ((-6 : ℚ) * (x 648)) + ((-7 : ℚ) * (x 649)) + ((-7 : ℚ) * (x 650)) + ((-7 : ℚ) * (x 651)) + ((-8 : ℚ) * (x 652)) + ((-9 : ℚ) * (x 653)) + ((-10 : ℚ) * (x 654)) + ((-10 : ℚ) * (x 655)) + ((-11 : ℚ) * (x 656)) + ((-11 : ℚ) * (x 657)) + ((-11 : ℚ) * (x 658)) + ((-12 : ℚ) * (x 659)) + ((-1 : ℚ) * (x 663))))) :
    positiveBeta0.Holds x 269 := by
  change r269.Holds x
  norm_num [r269,Row.Holds,Form.eval,one]
  linarith only [h]

theorem packedWide269 {v : Fin 4} (P : PackedInput v) (hm : v=0) (table : Fin 49→ℚ)
    (budget : P.scalar 11=((packedExteriorFold P (LevelOneRootColumn.order) ⟨0,0,0,0,1⟩+packedOriginalFold P (LevelOneRootColumn.order) ⟨0,0,0,0,1⟩ : ℤ):ℚ)+packedPoleR P+P.scalar 8) : positiveBeta0.Holds (packedPoint P hm table) 269 := by
  subst v
  apply semanticWide269 (packedPoint P rfl table) (Table.overlay_zero Table.positiveBeta0.tableSlot table (packedBase P rfl))
  change ((packedPoint P rfl table 11) = (((-4 : ℚ) * (packedPoint P rfl table 14)) + ((-4 : ℚ) * (packedPoint P rfl table 15)) + ((-3 : ℚ) * (packedPoint P rfl table 16)) + ((-3 : ℚ) * (packedPoint P rfl table 17)) + ((-3 : ℚ) * (packedPoint P rfl table 18)) + ((-3 : ℚ) * (packedPoint P rfl table 19)) + ((-3 : ℚ) * (packedPoint P rfl table 20)) + ((-3 : ℚ) * (packedPoint P rfl table 21)) + ((-2 : ℚ) * (packedPoint P rfl table 22)) + ((-2 : ℚ) * (packedPoint P rfl table 23)) + ((-2 : ℚ) * (packedPoint P rfl table 24)) + ((-2 : ℚ) * (packedPoint P rfl table 25)) + ((-2 : ℚ) * (packedPoint P rfl table 26)) + ((-1 : ℚ) * (packedPoint P rfl table 27)) + ((-1 : ℚ) * (packedPoint P rfl table 28)) + ((-1 : ℚ) * (packedPoint P rfl table 29)) + ((-1 : ℚ) * (packedPoint P rfl table 30)) + (packedPoint P rfl table 33) + (packedPoint P rfl table 34) + (packedPoint P rfl table 35) + ((2 : ℚ) * (packedPoint P rfl table 36)) + ((3 : ℚ) * (packedPoint P rfl table 37)) + ((4 : ℚ) * (packedPoint P rfl table 38)) + ((5 : ℚ) * (packedPoint P rfl table 39)) + (packedPoint P rfl table 46) + (packedPoint P rfl table 52) + (packedPoint P rfl table 58) + (packedPoint P rfl table 64) + (packedPoint P rfl table 70) + (packedPoint P rfl table 76) + (packedPoint P rfl table 82) + (packedPoint P rfl table 88) + (packedPoint P rfl table 94) + ((-4 : ℚ) * (packedPoint P rfl table 131)) + ((-3 : ℚ) * (packedPoint P rfl table 132)) + ((-2 : ℚ) * (packedPoint P rfl table 133)) + ((-2 : ℚ) * (packedPoint P rfl table 134)) + ((-2 : ℚ) * (packedPoint P rfl table 135)) + ((-2 : ℚ) * (packedPoint P rfl table 136)) + ((-2 : ℚ) * (packedPoint P rfl table 137)) + ((-2 : ℚ) * (packedPoint P rfl table 138)) + ((-2 : ℚ) * (packedPoint P rfl table 139)) + ((-1 : ℚ) * (packedPoint P rfl table 140)) + ((-1 : ℚ) * (packedPoint P rfl table 141)) + ((-1 : ℚ) * (packedPoint P rfl table 142)) + ((-1 : ℚ) * (packedPoint P rfl table 143)) + ((-1 : ℚ) * (packedPoint P rfl table 144)) + (packedPoint P rfl table 147) + (packedPoint P rfl table 148) + ((2 : ℚ) * (packedPoint P rfl table 149)) + ((3 : ℚ) * (packedPoint P rfl table 150)) + ((3 : ℚ) * (packedPoint P rfl table 151)) + ((4 : ℚ) * (packedPoint P rfl table 152)) + ((4 : ℚ) * (packedPoint P rfl table 153)) + ((5 : ℚ) * (packedPoint P rfl table 154)) + ((5 : ℚ) * (packedPoint P rfl table 155)) + (packedPoint P rfl table 161) + (packedPoint P rfl table 167) + (packedPoint P rfl table 173) + (packedPoint P rfl table 179) + (packedPoint P rfl table 185) + (packedPoint P rfl table 191) + (packedPoint P rfl table 197) + (packedPoint P rfl table 203) + (packedPoint P rfl table 209) + (packedPoint P rfl table 215) + (packedPoint P rfl table 221) + (packedPoint P rfl table 227) + (packedPoint P rfl table 233) + (packedPoint P rfl table 239) + (packedPoint P rfl table 245) + (packedPoint P rfl table 251) + (packedPoint P rfl table 257) + (packedPoint P rfl table 263) + (packedPoint P rfl table 269) + (packedPoint P rfl table 275) + (packedPoint P rfl table 281) + ((-5 : ℚ) * (packedPoint P rfl table 308)) + ((-4 : ℚ) * (packedPoint P rfl table 309)) + ((-4 : ℚ) * (packedPoint P rfl table 310)) + ((-4 : ℚ) * (packedPoint P rfl table 311)) + ((-3 : ℚ) * (packedPoint P rfl table 312)) + ((-3 : ℚ) * (packedPoint P rfl table 313)) + ((-3 : ℚ) * (packedPoint P rfl table 314)) + ((-3 : ℚ) * (packedPoint P rfl table 315)) + ((-3 : ℚ) * (packedPoint P rfl table 316)) + ((-3 : ℚ) * (packedPoint P rfl table 317)) + ((-3 : ℚ) * (packedPoint P rfl table 318)) + ((-2 : ℚ) * (packedPoint P rfl table 319)) + ((-2 : ℚ) * (packedPoint P rfl table 320)) + ((-2 : ℚ) * (packedPoint P rfl table 321)) + ((-2 : ℚ) * (packedPoint P rfl table 322)) + ((-2 : ℚ) * (packedPoint P rfl table 323)) + ((-1 : ℚ) * (packedPoint P rfl table 324)) + ((-1 : ℚ) * (packedPoint P rfl table 325)) + ((-1 : ℚ) * (packedPoint P rfl table 326)) + (packedPoint P rfl table 329) + ((2 : ℚ) * (packedPoint P rfl table 330)) + ((2 : ℚ) * (packedPoint P rfl table 331)) + ((3 : ℚ) * (packedPoint P rfl table 332)) + ((4 : ℚ) * (packedPoint P rfl table 333)) + ((5 : ℚ) * (packedPoint P rfl table 334)) + (packedPoint P rfl table 340) + (packedPoint P rfl table 346) + (packedPoint P rfl table 352) + (packedPoint P rfl table 358) + (packedPoint P rfl table 364) + (packedPoint P rfl table 370) + (packedPoint P rfl table 376) + (packedPoint P rfl table 382) + (packedPoint P rfl table 388) + (packedPoint P rfl table 394) + (packedPoint P rfl table 400) + (packedPoint P rfl table 406) + (packedPoint P rfl table 412) + (packedPoint P rfl table 418) + (packedPoint P rfl table 424) + (packedPoint P rfl table 430) + (packedPoint P rfl table 436) + (packedPoint P rfl table 442) + (packedPoint P rfl table 448) + (packedPoint P rfl table 454) + (packedPoint P rfl table 460) + ((-5 : ℚ) * (packedPoint P rfl table 489)) + ((-4 : ℚ) * (packedPoint P rfl table 490)) + ((-3 : ℚ) * (packedPoint P rfl table 491)) + ((-3 : ℚ) * (packedPoint P rfl table 492)) + ((-3 : ℚ) * (packedPoint P rfl table 493)) + ((-3 : ℚ) * (packedPoint P rfl table 494)) + ((-3 : ℚ) * (packedPoint P rfl table 495)) + ((-3 : ℚ) * (packedPoint P rfl table 496)) + ((-3 : ℚ) * (packedPoint P rfl table 497)) + ((-2 : ℚ) * (packedPoint P rfl table 498)) + ((-2 : ℚ) * (packedPoint P rfl table 499)) + ((-2 : ℚ) * (packedPoint P rfl table 500)) + ((-2 : ℚ) * (packedPoint P rfl table 501)) + ((-2 : ℚ) * (packedPoint P rfl table 502)) + ((-1 : ℚ) * (packedPoint P rfl table 503)) + ((-1 : ℚ) * (packedPoint P rfl table 504)) + (packedPoint P rfl table 507) + ((2 : ℚ) * (packedPoint P rfl table 508)) + ((2 : ℚ) * (packedPoint P rfl table 509)) + ((3 : ℚ) * (packedPoint P rfl table 510)) + ((4 : ℚ) * (packedPoint P rfl table 511)) + ((5 : ℚ) * (packedPoint P rfl table 512)) + (packedPoint P rfl table 518) + (packedPoint P rfl table 524) + (packedPoint P rfl table 530) + (packedPoint P rfl table 536) + (packedPoint P rfl table 542) + (packedPoint P rfl table 548) + (packedPoint P rfl table 554) + (packedPoint P rfl table 560) + (packedPoint P rfl table 566) + (packedPoint P rfl table 572) + (packedPoint P rfl table 578) + (packedPoint P rfl table 584) + (packedPoint P rfl table 590) + (packedPoint P rfl table 596) + (packedPoint P rfl table 602) + (packedPoint P rfl table 608) + (packedPoint P rfl table 614) + (packedPoint P rfl table 620) + (packedPoint P rfl table 626) + (packedPoint P rfl table 632) + (packedPoint P rfl table 638) + (packedPoint P rfl table 8) + ((-1 : ℚ) * (packedPoint P rfl table 95)) + ((-1 : ℚ) * (packedPoint P rfl table 96)) + ((-1 : ℚ) * (packedPoint P rfl table 97)) + ((-2 : ℚ) * (packedPoint P rfl table 98)) + ((-2 : ℚ) * (packedPoint P rfl table 99)) + ((-2 : ℚ) * (packedPoint P rfl table 100)) + ((-3 : ℚ) * (packedPoint P rfl table 101)) + ((-3 : ℚ) * (packedPoint P rfl table 102)) + ((-3 : ℚ) * (packedPoint P rfl table 103)) + ((-4 : ℚ) * (packedPoint P rfl table 104)) + ((-4 : ℚ) * (packedPoint P rfl table 105)) + ((-5 : ℚ) * (packedPoint P rfl table 106)) + ((-5 : ℚ) * (packedPoint P rfl table 107)) + ((-5 : ℚ) * (packedPoint P rfl table 108)) + ((-6 : ℚ) * (packedPoint P rfl table 109)) + ((-6 : ℚ) * (packedPoint P rfl table 110)) + ((-7 : ℚ) * (packedPoint P rfl table 111)) + ((-7 : ℚ) * (packedPoint P rfl table 112)) + ((-7 : ℚ) * (packedPoint P rfl table 113)) + ((-8 : ℚ) * (packedPoint P rfl table 114)) + ((-8 : ℚ) * (packedPoint P rfl table 115)) + ((-9 : ℚ) * (packedPoint P rfl table 116)) + ((-9 : ℚ) * (packedPoint P rfl table 117)) + ((-9 : ℚ) * (packedPoint P rfl table 118)) + ((-10 : ℚ) * (packedPoint P rfl table 119)) + ((-10 : ℚ) * (packedPoint P rfl table 120)) + ((-10 : ℚ) * (packedPoint P rfl table 121)) + ((-11 : ℚ) * (packedPoint P rfl table 122)) + ((-11 : ℚ) * (packedPoint P rfl table 123)) + ((-12 : ℚ) * (packedPoint P rfl table 124)) + ((-12 : ℚ) * (packedPoint P rfl table 125)) + ((-12 : ℚ) * (packedPoint P rfl table 126)) + ((-1 : ℚ) * (packedPoint P rfl table 129)) + ((-1 : ℚ) * (packedPoint P rfl table 282)) + ((-2 : ℚ) * (packedPoint P rfl table 283)) + ((-2 : ℚ) * (packedPoint P rfl table 284)) + ((-3 : ℚ) * (packedPoint P rfl table 285)) + ((-3 : ℚ) * (packedPoint P rfl table 286)) + ((-3 : ℚ) * (packedPoint P rfl table 287)) + ((-4 : ℚ) * (packedPoint P rfl table 288)) + ((-5 : ℚ) * (packedPoint P rfl table 289)) + ((-5 : ℚ) * (packedPoint P rfl table 290)) + ((-6 : ℚ) * (packedPoint P rfl table 291)) + ((-6 : ℚ) * (packedPoint P rfl table 292)) + ((-6 : ℚ) * (packedPoint P rfl table 293)) + ((-7 : ℚ) * (packedPoint P rfl table 294)) + ((-8 : ℚ) * (packedPoint P rfl table 295)) + ((-9 : ℚ) * (packedPoint P rfl table 296)) + ((-9 : ℚ) * (packedPoint P rfl table 297)) + ((-10 : ℚ) * (packedPoint P rfl table 298)) + ((-10 : ℚ) * (packedPoint P rfl table 299)) + ((-10 : ℚ) * (packedPoint P rfl table 300)) + ((-11 : ℚ) * (packedPoint P rfl table 301)) + ((-12 : ℚ) * (packedPoint P rfl table 302)) + ((-12 : ℚ) * (packedPoint P rfl table 303)) + ((-1 : ℚ) * (packedPoint P rfl table 307)) + ((-1 : ℚ) * (packedPoint P rfl table 461)) + ((-1 : ℚ) * (packedPoint P rfl table 462)) + ((-2 : ℚ) * (packedPoint P rfl table 463)) + ((-3 : ℚ) * (packedPoint P rfl table 464)) + ((-3 : ℚ) * (packedPoint P rfl table 465)) + ((-4 : ℚ) * (packedPoint P rfl table 466)) + ((-4 : ℚ) * (packedPoint P rfl table 467)) + ((-4 : ℚ) * (packedPoint P rfl table 468)) + ((-5 : ℚ) * (packedPoint P rfl table 469)) + ((-6 : ℚ) * (packedPoint P rfl table 470)) + ((-6 : ℚ) * (packedPoint P rfl table 471)) + ((-7 : ℚ) * (packedPoint P rfl table 472)) + ((-7 : ℚ) * (packedPoint P rfl table 473)) + ((-8 : ℚ) * (packedPoint P rfl table 474)) + ((-8 : ℚ) * (packedPoint P rfl table 475)) + ((-8 : ℚ) * (packedPoint P rfl table 476)) + ((-9 : ℚ) * (packedPoint P rfl table 477)) + ((-10 : ℚ) * (packedPoint P rfl table 478)) + ((-10 : ℚ) * (packedPoint P rfl table 479)) + ((-11 : ℚ) * (packedPoint P rfl table 480)) + ((-11 : ℚ) * (packedPoint P rfl table 481)) + ((-11 : ℚ) * (packedPoint P rfl table 482)) + ((-12 : ℚ) * (packedPoint P rfl table 483)) + ((-1 : ℚ) * (packedPoint P rfl table 487)) + ((-1 : ℚ) * (packedPoint P rfl table 639)) + ((-2 : ℚ) * (packedPoint P rfl table 640)) + ((-3 : ℚ) * (packedPoint P rfl table 641)) + ((-3 : ℚ) * (packedPoint P rfl table 642)) + ((-4 : ℚ) * (packedPoint P rfl table 643)) + ((-4 : ℚ) * (packedPoint P rfl table 644)) + ((-4 : ℚ) * (packedPoint P rfl table 645)) + ((-5 : ℚ) * (packedPoint P rfl table 646)) + ((-6 : ℚ) * (packedPoint P rfl table 647)) + ((-6 : ℚ) * (packedPoint P rfl table 648)) + ((-7 : ℚ) * (packedPoint P rfl table 649)) + ((-7 : ℚ) * (packedPoint P rfl table 650)) + ((-7 : ℚ) * (packedPoint P rfl table 651)) + ((-8 : ℚ) * (packedPoint P rfl table 652)) + ((-9 : ℚ) * (packedPoint P rfl table 653)) + ((-10 : ℚ) * (packedPoint P rfl table 654)) + ((-10 : ℚ) * (packedPoint P rfl table 655)) + ((-11 : ℚ) * (packedPoint P rfl table 656)) + ((-11 : ℚ) * (packedPoint P rfl table 657)) + ((-11 : ℚ) * (packedPoint P rfl table 658)) + ((-12 : ℚ) * (packedPoint P rfl table 659)) + ((-1 : ℚ) * (packedPoint P rfl table 663))))
  have at489 : packedPoint P rfl table 489=(P.nodeColumn .B ⟨0,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=489 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (489:ℕ)≠0),dite_eq_right none]
    rfl
  have at490 : packedPoint P rfl table 490=(P.nodeColumn .B ⟨1,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=490 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (490:ℕ)≠0),dite_eq_right none]
    rfl
  have at499 : packedPoint P rfl table 499=(P.nodeColumn .B ⟨10,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=499 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (499:ℕ)≠0),dite_eq_right none]
    rfl
  have at500 : packedPoint P rfl table 500=(P.nodeColumn .B ⟨11,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=500 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (500:ℕ)≠0),dite_eq_right none]
    rfl
  have at501 : packedPoint P rfl table 501=(P.nodeColumn .B ⟨12,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=501 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (501:ℕ)≠0),dite_eq_right none]
    rfl
  have at502 : packedPoint P rfl table 502=(P.nodeColumn .B ⟨13,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=502 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (502:ℕ)≠0),dite_eq_right none]
    rfl
  have at503 : packedPoint P rfl table 503=(P.nodeColumn .B ⟨14,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=503 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (503:ℕ)≠0),dite_eq_right none]
    rfl
  have at504 : packedPoint P rfl table 504=(P.nodeColumn .B ⟨15,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=504 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (504:ℕ)≠0),dite_eq_right none]
    rfl
  have at507 : packedPoint P rfl table 507=(P.nodeColumn .B ⟨18,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=507 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (507:ℕ)≠0),dite_eq_right none]
    rfl
  have at508 : packedPoint P rfl table 508=(P.nodeColumn .B ⟨19,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=508 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (508:ℕ)≠0),dite_eq_right none]
    rfl
  have at491 : packedPoint P rfl table 491=(P.nodeColumn .B ⟨2,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=491 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (491:ℕ)≠0),dite_eq_right none]
    rfl
  have at509 : packedPoint P rfl table 509=(P.nodeColumn .B ⟨20,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=509 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (509:ℕ)≠0),dite_eq_right none]
    rfl
  have at510 : packedPoint P rfl table 510=(P.nodeColumn .B ⟨21,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=510 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (510:ℕ)≠0),dite_eq_right none]
    rfl
  have at511 : packedPoint P rfl table 511=(P.nodeColumn .B ⟨22,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=511 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (511:ℕ)≠0),dite_eq_right none]
    rfl
  have at512 : packedPoint P rfl table 512=(P.nodeColumn .B ⟨23,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=512 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (512:ℕ)≠0),dite_eq_right none]
    rfl
  have at492 : packedPoint P rfl table 492=(P.nodeColumn .B ⟨3,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=492 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (492:ℕ)≠0),dite_eq_right none]
    rfl
  have at493 : packedPoint P rfl table 493=(P.nodeColumn .B ⟨4,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=493 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (493:ℕ)≠0),dite_eq_right none]
    rfl
  have at494 : packedPoint P rfl table 494=(P.nodeColumn .B ⟨5,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=494 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (494:ℕ)≠0),dite_eq_right none]
    rfl
  have at495 : packedPoint P rfl table 495=(P.nodeColumn .B ⟨6,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=495 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (495:ℕ)≠0),dite_eq_right none]
    rfl
  have at496 : packedPoint P rfl table 496=(P.nodeColumn .B ⟨7,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=496 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (496:ℕ)≠0),dite_eq_right none]
    rfl
  have at497 : packedPoint P rfl table 497=(P.nodeColumn .B ⟨8,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=497 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (497:ℕ)≠0),dite_eq_right none]
    rfl
  have at498 : packedPoint P rfl table 498=(P.nodeColumn .B ⟨9,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=498 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (498:ℕ)≠0),dite_eq_right none]
    rfl
  have at131 : packedPoint P rfl table 131=(P.nodeColumn .H ⟨0,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=131 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (131:ℕ)≠0),dite_eq_right none]
    rfl
  have at132 : packedPoint P rfl table 132=(P.nodeColumn .H ⟨1,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=132 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (132:ℕ)≠0),dite_eq_right none]
    rfl
  have at141 : packedPoint P rfl table 141=(P.nodeColumn .H ⟨10,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=141 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (141:ℕ)≠0),dite_eq_right none]
    rfl
  have at142 : packedPoint P rfl table 142=(P.nodeColumn .H ⟨11,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=142 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (142:ℕ)≠0),dite_eq_right none]
    rfl
  have at143 : packedPoint P rfl table 143=(P.nodeColumn .H ⟨12,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=143 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (143:ℕ)≠0),dite_eq_right none]
    rfl
  have at144 : packedPoint P rfl table 144=(P.nodeColumn .H ⟨13,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=144 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (144:ℕ)≠0),dite_eq_right none]
    rfl
  have at147 : packedPoint P rfl table 147=(P.nodeColumn .H ⟨16,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=147 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (147:ℕ)≠0),dite_eq_right none]
    rfl
  have at148 : packedPoint P rfl table 148=(P.nodeColumn .H ⟨17,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=148 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (148:ℕ)≠0),dite_eq_right none]
    rfl
  have at149 : packedPoint P rfl table 149=(P.nodeColumn .H ⟨18,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=149 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (149:ℕ)≠0),dite_eq_right none]
    rfl
  have at150 : packedPoint P rfl table 150=(P.nodeColumn .H ⟨19,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=150 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (150:ℕ)≠0),dite_eq_right none]
    rfl
  have at133 : packedPoint P rfl table 133=(P.nodeColumn .H ⟨2,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=133 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (133:ℕ)≠0),dite_eq_right none]
    rfl
  have at151 : packedPoint P rfl table 151=(P.nodeColumn .H ⟨20,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=151 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (151:ℕ)≠0),dite_eq_right none]
    rfl
  have at152 : packedPoint P rfl table 152=(P.nodeColumn .H ⟨21,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=152 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (152:ℕ)≠0),dite_eq_right none]
    rfl
  have at153 : packedPoint P rfl table 153=(P.nodeColumn .H ⟨22,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=153 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (153:ℕ)≠0),dite_eq_right none]
    rfl
  have at154 : packedPoint P rfl table 154=(P.nodeColumn .H ⟨23,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=154 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (154:ℕ)≠0),dite_eq_right none]
    rfl
  have at155 : packedPoint P rfl table 155=(P.nodeColumn .H ⟨24,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=155 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (155:ℕ)≠0),dite_eq_right none]
    rfl
  have at134 : packedPoint P rfl table 134=(P.nodeColumn .H ⟨3,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=134 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (134:ℕ)≠0),dite_eq_right none]
    rfl
  have at135 : packedPoint P rfl table 135=(P.nodeColumn .H ⟨4,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=135 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (135:ℕ)≠0),dite_eq_right none]
    rfl
  have at136 : packedPoint P rfl table 136=(P.nodeColumn .H ⟨5,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=136 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (136:ℕ)≠0),dite_eq_right none]
    rfl
  have at137 : packedPoint P rfl table 137=(P.nodeColumn .H ⟨6,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=137 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (137:ℕ)≠0),dite_eq_right none]
    rfl
  have at138 : packedPoint P rfl table 138=(P.nodeColumn .H ⟨7,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=138 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (138:ℕ)≠0),dite_eq_right none]
    rfl
  have at139 : packedPoint P rfl table 139=(P.nodeColumn .H ⟨8,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=139 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (139:ℕ)≠0),dite_eq_right none]
    rfl
  have at140 : packedPoint P rfl table 140=(P.nodeColumn .H ⟨9,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=140 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (140:ℕ)≠0),dite_eq_right none]
    rfl
  have at308 : packedPoint P rfl table 308=(P.nodeColumn .T ⟨0,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=308 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (308:ℕ)≠0),dite_eq_right none]
    rfl
  have at309 : packedPoint P rfl table 309=(P.nodeColumn .T ⟨1,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=309 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (309:ℕ)≠0),dite_eq_right none]
    rfl
  have at318 : packedPoint P rfl table 318=(P.nodeColumn .T ⟨10,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=318 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (318:ℕ)≠0),dite_eq_right none]
    rfl
  have at319 : packedPoint P rfl table 319=(P.nodeColumn .T ⟨11,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=319 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (319:ℕ)≠0),dite_eq_right none]
    rfl
  have at320 : packedPoint P rfl table 320=(P.nodeColumn .T ⟨12,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=320 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (320:ℕ)≠0),dite_eq_right none]
    rfl
  have at321 : packedPoint P rfl table 321=(P.nodeColumn .T ⟨13,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=321 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (321:ℕ)≠0),dite_eq_right none]
    rfl
  have at322 : packedPoint P rfl table 322=(P.nodeColumn .T ⟨14,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=322 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (322:ℕ)≠0),dite_eq_right none]
    rfl
  have at323 : packedPoint P rfl table 323=(P.nodeColumn .T ⟨15,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=323 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (323:ℕ)≠0),dite_eq_right none]
    rfl
  have at324 : packedPoint P rfl table 324=(P.nodeColumn .T ⟨16,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=324 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (324:ℕ)≠0),dite_eq_right none]
    rfl
  have at325 : packedPoint P rfl table 325=(P.nodeColumn .T ⟨17,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=325 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (325:ℕ)≠0),dite_eq_right none]
    rfl
  have at326 : packedPoint P rfl table 326=(P.nodeColumn .T ⟨18,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=326 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (326:ℕ)≠0),dite_eq_right none]
    rfl
  have at310 : packedPoint P rfl table 310=(P.nodeColumn .T ⟨2,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=310 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (310:ℕ)≠0),dite_eq_right none]
    rfl
  have at329 : packedPoint P rfl table 329=(P.nodeColumn .T ⟨21,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=329 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (329:ℕ)≠0),dite_eq_right none]
    rfl
  have at330 : packedPoint P rfl table 330=(P.nodeColumn .T ⟨22,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=330 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (330:ℕ)≠0),dite_eq_right none]
    rfl
  have at331 : packedPoint P rfl table 331=(P.nodeColumn .T ⟨23,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=331 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (331:ℕ)≠0),dite_eq_right none]
    rfl
  have at332 : packedPoint P rfl table 332=(P.nodeColumn .T ⟨24,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=332 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (332:ℕ)≠0),dite_eq_right none]
    rfl
  have at333 : packedPoint P rfl table 333=(P.nodeColumn .T ⟨25,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=333 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (333:ℕ)≠0),dite_eq_right none]
    rfl
  have at334 : packedPoint P rfl table 334=(P.nodeColumn .T ⟨26,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=334 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (334:ℕ)≠0),dite_eq_right none]
    rfl
  have at311 : packedPoint P rfl table 311=(P.nodeColumn .T ⟨3,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=311 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (311:ℕ)≠0),dite_eq_right none]
    rfl
  have at312 : packedPoint P rfl table 312=(P.nodeColumn .T ⟨4,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=312 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (312:ℕ)≠0),dite_eq_right none]
    rfl
  have at313 : packedPoint P rfl table 313=(P.nodeColumn .T ⟨5,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=313 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (313:ℕ)≠0),dite_eq_right none]
    rfl
  have at314 : packedPoint P rfl table 314=(P.nodeColumn .T ⟨6,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=314 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (314:ℕ)≠0),dite_eq_right none]
    rfl
  have at315 : packedPoint P rfl table 315=(P.nodeColumn .T ⟨7,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=315 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (315:ℕ)≠0),dite_eq_right none]
    rfl
  have at316 : packedPoint P rfl table 316=(P.nodeColumn .T ⟨8,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=316 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (316:ℕ)≠0),dite_eq_right none]
    rfl
  have at317 : packedPoint P rfl table 317=(P.nodeColumn .T ⟨9,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=317 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (317:ℕ)≠0),dite_eq_right none]
    rfl
  have at639 : packedPoint P rfl table 639=(P.nodePole (nodePaletteIndex 45) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=639 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (639:ℕ)≠0),dite_eq_right none]
    rfl
  have at640 : packedPoint P rfl table 640=(P.nodePole (nodePaletteIndex 46) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=640 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (640:ℕ)≠0),dite_eq_right none]
    rfl
  have at649 : packedPoint P rfl table 649=(P.nodePole (nodePaletteIndex 55) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=649 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (649:ℕ)≠0),dite_eq_right none]
    rfl
  have at650 : packedPoint P rfl table 650=(P.nodePole (nodePaletteIndex 56) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=650 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (650:ℕ)≠0),dite_eq_right none]
    rfl
  have at651 : packedPoint P rfl table 651=(P.nodePole (nodePaletteIndex 57) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=651 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (651:ℕ)≠0),dite_eq_right none]
    rfl
  have at652 : packedPoint P rfl table 652=(P.nodePole (nodePaletteIndex 58) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=652 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (652:ℕ)≠0),dite_eq_right none]
    rfl
  have at653 : packedPoint P rfl table 653=(P.nodePole (nodePaletteIndex 59) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=653 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (653:ℕ)≠0),dite_eq_right none]
    rfl
  have at654 : packedPoint P rfl table 654=(P.nodePole (nodePaletteIndex 60) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=654 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (654:ℕ)≠0),dite_eq_right none]
    rfl
  have at655 : packedPoint P rfl table 655=(P.nodePole (nodePaletteIndex 61) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=655 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (655:ℕ)≠0),dite_eq_right none]
    rfl
  have at656 : packedPoint P rfl table 656=(P.nodePole (nodePaletteIndex 62) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=656 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (656:ℕ)≠0),dite_eq_right none]
    rfl
  have at657 : packedPoint P rfl table 657=(P.nodePole (nodePaletteIndex 63) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=657 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (657:ℕ)≠0),dite_eq_right none]
    rfl
  have at658 : packedPoint P rfl table 658=(P.nodePole (nodePaletteIndex 64) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=658 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (658:ℕ)≠0),dite_eq_right none]
    rfl
  have at641 : packedPoint P rfl table 641=(P.nodePole (nodePaletteIndex 47) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=641 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (641:ℕ)≠0),dite_eq_right none]
    rfl
  have at659 : packedPoint P rfl table 659=(P.nodePole (nodePaletteIndex 65) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=659 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (659:ℕ)≠0),dite_eq_right none]
    rfl
  have at642 : packedPoint P rfl table 642=(P.nodePole (nodePaletteIndex 48) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=642 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (642:ℕ)≠0),dite_eq_right none]
    rfl
  have at643 : packedPoint P rfl table 643=(P.nodePole (nodePaletteIndex 49) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=643 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (643:ℕ)≠0),dite_eq_right none]
    rfl
  have at644 : packedPoint P rfl table 644=(P.nodePole (nodePaletteIndex 50) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=644 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (644:ℕ)≠0),dite_eq_right none]
    rfl
  have at645 : packedPoint P rfl table 645=(P.nodePole (nodePaletteIndex 51) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=645 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (645:ℕ)≠0),dite_eq_right none]
    rfl
  have at646 : packedPoint P rfl table 646=(P.nodePole (nodePaletteIndex 52) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=646 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (646:ℕ)≠0),dite_eq_right none]
    rfl
  have at647 : packedPoint P rfl table 647=(P.nodePole (nodePaletteIndex 53) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=647 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (647:ℕ)≠0),dite_eq_right none]
    rfl
  have at648 : packedPoint P rfl table 648=(P.nodePole (nodePaletteIndex 54) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=648 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (648:ℕ)≠0),dite_eq_right none]
    rfl
  have at282 : packedPoint P rfl table 282=(P.nodePole (nodePaletteIndex 0) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=282 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (282:ℕ)≠0),dite_eq_right none]
    rfl
  have at283 : packedPoint P rfl table 283=(P.nodePole (nodePaletteIndex 1) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=283 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (283:ℕ)≠0),dite_eq_right none]
    rfl
  have at292 : packedPoint P rfl table 292=(P.nodePole (nodePaletteIndex 10) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=292 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (292:ℕ)≠0),dite_eq_right none]
    rfl
  have at293 : packedPoint P rfl table 293=(P.nodePole (nodePaletteIndex 11) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=293 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (293:ℕ)≠0),dite_eq_right none]
    rfl
  have at294 : packedPoint P rfl table 294=(P.nodePole (nodePaletteIndex 12) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=294 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (294:ℕ)≠0),dite_eq_right none]
    rfl
  have at295 : packedPoint P rfl table 295=(P.nodePole (nodePaletteIndex 13) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=295 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (295:ℕ)≠0),dite_eq_right none]
    rfl
  have at296 : packedPoint P rfl table 296=(P.nodePole (nodePaletteIndex 14) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=296 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (296:ℕ)≠0),dite_eq_right none]
    rfl
  have at297 : packedPoint P rfl table 297=(P.nodePole (nodePaletteIndex 15) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=297 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (297:ℕ)≠0),dite_eq_right none]
    rfl
  have at298 : packedPoint P rfl table 298=(P.nodePole (nodePaletteIndex 16) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=298 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (298:ℕ)≠0),dite_eq_right none]
    rfl
  have at299 : packedPoint P rfl table 299=(P.nodePole (nodePaletteIndex 17) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=299 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (299:ℕ)≠0),dite_eq_right none]
    rfl
  have at300 : packedPoint P rfl table 300=(P.nodePole (nodePaletteIndex 18) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=300 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (300:ℕ)≠0),dite_eq_right none]
    rfl
  have at301 : packedPoint P rfl table 301=(P.nodePole (nodePaletteIndex 19) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=301 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (301:ℕ)≠0),dite_eq_right none]
    rfl
  have at284 : packedPoint P rfl table 284=(P.nodePole (nodePaletteIndex 2) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=284 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (284:ℕ)≠0),dite_eq_right none]
    rfl
  have at302 : packedPoint P rfl table 302=(P.nodePole (nodePaletteIndex 20) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=302 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (302:ℕ)≠0),dite_eq_right none]
    rfl
  have at303 : packedPoint P rfl table 303=(P.nodePole (nodePaletteIndex 21) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=303 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (303:ℕ)≠0),dite_eq_right none]
    rfl
  have at285 : packedPoint P rfl table 285=(P.nodePole (nodePaletteIndex 3) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=285 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (285:ℕ)≠0),dite_eq_right none]
    rfl
  have at286 : packedPoint P rfl table 286=(P.nodePole (nodePaletteIndex 4) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=286 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (286:ℕ)≠0),dite_eq_right none]
    rfl
  have at287 : packedPoint P rfl table 287=(P.nodePole (nodePaletteIndex 5) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=287 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (287:ℕ)≠0),dite_eq_right none]
    rfl
  have at288 : packedPoint P rfl table 288=(P.nodePole (nodePaletteIndex 6) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=288 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (288:ℕ)≠0),dite_eq_right none]
    rfl
  have at289 : packedPoint P rfl table 289=(P.nodePole (nodePaletteIndex 7) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=289 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (289:ℕ)≠0),dite_eq_right none]
    rfl
  have at290 : packedPoint P rfl table 290=(P.nodePole (nodePaletteIndex 8) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=290 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (290:ℕ)≠0),dite_eq_right none]
    rfl
  have at291 : packedPoint P rfl table 291=(P.nodePole (nodePaletteIndex 9) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=291 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (291:ℕ)≠0),dite_eq_right none]
    rfl
  have at461 : packedPoint P rfl table 461=(P.nodePole (nodePaletteIndex 22) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=461 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (461:ℕ)≠0),dite_eq_right none]
    rfl
  have at462 : packedPoint P rfl table 462=(P.nodePole (nodePaletteIndex 23) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=462 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (462:ℕ)≠0),dite_eq_right none]
    rfl
  have at471 : packedPoint P rfl table 471=(P.nodePole (nodePaletteIndex 32) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=471 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (471:ℕ)≠0),dite_eq_right none]
    rfl
  have at472 : packedPoint P rfl table 472=(P.nodePole (nodePaletteIndex 33) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=472 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (472:ℕ)≠0),dite_eq_right none]
    rfl
  have at473 : packedPoint P rfl table 473=(P.nodePole (nodePaletteIndex 34) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=473 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (473:ℕ)≠0),dite_eq_right none]
    rfl
  have at474 : packedPoint P rfl table 474=(P.nodePole (nodePaletteIndex 35) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=474 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (474:ℕ)≠0),dite_eq_right none]
    rfl
  have at475 : packedPoint P rfl table 475=(P.nodePole (nodePaletteIndex 36) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=475 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (475:ℕ)≠0),dite_eq_right none]
    rfl
  have at476 : packedPoint P rfl table 476=(P.nodePole (nodePaletteIndex 37) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=476 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (476:ℕ)≠0),dite_eq_right none]
    rfl
  have at477 : packedPoint P rfl table 477=(P.nodePole (nodePaletteIndex 38) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=477 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (477:ℕ)≠0),dite_eq_right none]
    rfl
  have at478 : packedPoint P rfl table 478=(P.nodePole (nodePaletteIndex 39) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=478 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (478:ℕ)≠0),dite_eq_right none]
    rfl
  have at479 : packedPoint P rfl table 479=(P.nodePole (nodePaletteIndex 40) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=479 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (479:ℕ)≠0),dite_eq_right none]
    rfl
  have at480 : packedPoint P rfl table 480=(P.nodePole (nodePaletteIndex 41) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=480 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (480:ℕ)≠0),dite_eq_right none]
    rfl
  have at463 : packedPoint P rfl table 463=(P.nodePole (nodePaletteIndex 24) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=463 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (463:ℕ)≠0),dite_eq_right none]
    rfl
  have at481 : packedPoint P rfl table 481=(P.nodePole (nodePaletteIndex 42) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=481 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (481:ℕ)≠0),dite_eq_right none]
    rfl
  have at482 : packedPoint P rfl table 482=(P.nodePole (nodePaletteIndex 43) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=482 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (482:ℕ)≠0),dite_eq_right none]
    rfl
  have at483 : packedPoint P rfl table 483=(P.nodePole (nodePaletteIndex 44) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=483 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (483:ℕ)≠0),dite_eq_right none]
    rfl
  have at464 : packedPoint P rfl table 464=(P.nodePole (nodePaletteIndex 25) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=464 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (464:ℕ)≠0),dite_eq_right none]
    rfl
  have at465 : packedPoint P rfl table 465=(P.nodePole (nodePaletteIndex 26) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=465 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (465:ℕ)≠0),dite_eq_right none]
    rfl
  have at466 : packedPoint P rfl table 466=(P.nodePole (nodePaletteIndex 27) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=466 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (466:ℕ)≠0),dite_eq_right none]
    rfl
  have at467 : packedPoint P rfl table 467=(P.nodePole (nodePaletteIndex 28) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=467 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (467:ℕ)≠0),dite_eq_right none]
    rfl
  have at468 : packedPoint P rfl table 468=(P.nodePole (nodePaletteIndex 29) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=468 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (468:ℕ)≠0),dite_eq_right none]
    rfl
  have at469 : packedPoint P rfl table 469=(P.nodePole (nodePaletteIndex 30) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=469 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (469:ℕ)≠0),dite_eq_right none]
    rfl
  have at470 : packedPoint P rfl table 470=(P.nodePole (nodePaletteIndex 31) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=470 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (470:ℕ)≠0),dite_eq_right none]
    rfl
  have at663 : packedPoint P rfl table 663=((P.originalBig 2).pole:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=663 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (663:ℕ)≠0),dite_eq_right none]
    rfl
  have at307 : packedPoint P rfl table 307=((P.originalBig 0).pole:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=307 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (307:ℕ)≠0),dite_eq_right none]
    rfl
  have at487 : packedPoint P rfl table 487=((P.originalBig 1).pole:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=487 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (487:ℕ)≠0),dite_eq_right none]
    rfl
  have at129 : packedPoint P rfl table 129=(P.exteriorBig.pole:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=129 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (129:ℕ)≠0),dite_eq_right none]
    rfl
  have at8 : packedPoint P rfl table 8=P.scalar 8 := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=8 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (8:ℕ)≠0),dite_eq_right none]
    rfl
  have at14 : packedPoint P rfl table 14=(P.extColumn ⟨0,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=14 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (14:ℕ)≠0),dite_eq_right none]
    rfl
  have at15 : packedPoint P rfl table 15=(P.extColumn ⟨1,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=15 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (15:ℕ)≠0),dite_eq_right none]
    rfl
  have at24 : packedPoint P rfl table 24=(P.extColumn ⟨10,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=24 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (24:ℕ)≠0),dite_eq_right none]
    rfl
  have at25 : packedPoint P rfl table 25=(P.extColumn ⟨11,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=25 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (25:ℕ)≠0),dite_eq_right none]
    rfl
  have at26 : packedPoint P rfl table 26=(P.extColumn ⟨12,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=26 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (26:ℕ)≠0),dite_eq_right none]
    rfl
  have at27 : packedPoint P rfl table 27=(P.extColumn ⟨13,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=27 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (27:ℕ)≠0),dite_eq_right none]
    rfl
  have at28 : packedPoint P rfl table 28=(P.extColumn ⟨14,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=28 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (28:ℕ)≠0),dite_eq_right none]
    rfl
  have at29 : packedPoint P rfl table 29=(P.extColumn ⟨15,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=29 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (29:ℕ)≠0),dite_eq_right none]
    rfl
  have at30 : packedPoint P rfl table 30=(P.extColumn ⟨16,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=30 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (30:ℕ)≠0),dite_eq_right none]
    rfl
  have at33 : packedPoint P rfl table 33=(P.extColumn ⟨19,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=33 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (33:ℕ)≠0),dite_eq_right none]
    rfl
  have at16 : packedPoint P rfl table 16=(P.extColumn ⟨2,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=16 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (16:ℕ)≠0),dite_eq_right none]
    rfl
  have at34 : packedPoint P rfl table 34=(P.extColumn ⟨20,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=34 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (34:ℕ)≠0),dite_eq_right none]
    rfl
  have at35 : packedPoint P rfl table 35=(P.extColumn ⟨21,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=35 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (35:ℕ)≠0),dite_eq_right none]
    rfl
  have at36 : packedPoint P rfl table 36=(P.extColumn ⟨22,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=36 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (36:ℕ)≠0),dite_eq_right none]
    rfl
  have at37 : packedPoint P rfl table 37=(P.extColumn ⟨23,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=37 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (37:ℕ)≠0),dite_eq_right none]
    rfl
  have at38 : packedPoint P rfl table 38=(P.extColumn ⟨24,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=38 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (38:ℕ)≠0),dite_eq_right none]
    rfl
  have at39 : packedPoint P rfl table 39=(P.extColumn ⟨25,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=39 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (39:ℕ)≠0),dite_eq_right none]
    rfl
  have at17 : packedPoint P rfl table 17=(P.extColumn ⟨3,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=17 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (17:ℕ)≠0),dite_eq_right none]
    rfl
  have at18 : packedPoint P rfl table 18=(P.extColumn ⟨4,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=18 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (18:ℕ)≠0),dite_eq_right none]
    rfl
  have at19 : packedPoint P rfl table 19=(P.extColumn ⟨5,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=19 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (19:ℕ)≠0),dite_eq_right none]
    rfl
  have at20 : packedPoint P rfl table 20=(P.extColumn ⟨6,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=20 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (20:ℕ)≠0),dite_eq_right none]
    rfl
  have at21 : packedPoint P rfl table 21=(P.extColumn ⟨7,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=21 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (21:ℕ)≠0),dite_eq_right none]
    rfl
  have at22 : packedPoint P rfl table 22=(P.extColumn ⟨8,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=22 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (22:ℕ)≠0),dite_eq_right none]
    rfl
  have at23 : packedPoint P rfl table 23=(P.extColumn ⟨9,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=23 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (23:ℕ)≠0),dite_eq_right none]
    rfl
  have at95 : packedPoint P rfl table 95=(P.extPole 0 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=95 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (95:ℕ)≠0),dite_eq_right none]
    rfl
  have at96 : packedPoint P rfl table 96=(P.extPole 1 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=96 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (96:ℕ)≠0),dite_eq_right none]
    rfl
  have at105 : packedPoint P rfl table 105=(P.extPole 10 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=105 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (105:ℕ)≠0),dite_eq_right none]
    rfl
  have at106 : packedPoint P rfl table 106=(P.extPole 11 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=106 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (106:ℕ)≠0),dite_eq_right none]
    rfl
  have at107 : packedPoint P rfl table 107=(P.extPole 12 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=107 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (107:ℕ)≠0),dite_eq_right none]
    rfl
  have at108 : packedPoint P rfl table 108=(P.extPole 13 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=108 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (108:ℕ)≠0),dite_eq_right none]
    rfl
  have at109 : packedPoint P rfl table 109=(P.extPole 14 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=109 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (109:ℕ)≠0),dite_eq_right none]
    rfl
  have at110 : packedPoint P rfl table 110=(P.extPole 15 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=110 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (110:ℕ)≠0),dite_eq_right none]
    rfl
  have at111 : packedPoint P rfl table 111=(P.extPole 16 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=111 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (111:ℕ)≠0),dite_eq_right none]
    rfl
  have at112 : packedPoint P rfl table 112=(P.extPole 17 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=112 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (112:ℕ)≠0),dite_eq_right none]
    rfl
  have at113 : packedPoint P rfl table 113=(P.extPole 18 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=113 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (113:ℕ)≠0),dite_eq_right none]
    rfl
  have at114 : packedPoint P rfl table 114=(P.extPole 19 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=114 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (114:ℕ)≠0),dite_eq_right none]
    rfl
  have at97 : packedPoint P rfl table 97=(P.extPole 2 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=97 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (97:ℕ)≠0),dite_eq_right none]
    rfl
  have at115 : packedPoint P rfl table 115=(P.extPole 20 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=115 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (115:ℕ)≠0),dite_eq_right none]
    rfl
  have at116 : packedPoint P rfl table 116=(P.extPole 21 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=116 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (116:ℕ)≠0),dite_eq_right none]
    rfl
  have at117 : packedPoint P rfl table 117=(P.extPole 22 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=117 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (117:ℕ)≠0),dite_eq_right none]
    rfl
  have at118 : packedPoint P rfl table 118=(P.extPole 23 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=118 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (118:ℕ)≠0),dite_eq_right none]
    rfl
  have at119 : packedPoint P rfl table 119=(P.extPole 24 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=119 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (119:ℕ)≠0),dite_eq_right none]
    rfl
  have at120 : packedPoint P rfl table 120=(P.extPole 25 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=120 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (120:ℕ)≠0),dite_eq_right none]
    rfl
  have at121 : packedPoint P rfl table 121=(P.extPole 26 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=121 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (121:ℕ)≠0),dite_eq_right none]
    rfl
  have at122 : packedPoint P rfl table 122=(P.extPole 27 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=122 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (122:ℕ)≠0),dite_eq_right none]
    rfl
  have at123 : packedPoint P rfl table 123=(P.extPole 28 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=123 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (123:ℕ)≠0),dite_eq_right none]
    rfl
  have at124 : packedPoint P rfl table 124=(P.extPole 29 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=124 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (124:ℕ)≠0),dite_eq_right none]
    rfl
  have at98 : packedPoint P rfl table 98=(P.extPole 3 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=98 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (98:ℕ)≠0),dite_eq_right none]
    rfl
  have at125 : packedPoint P rfl table 125=(P.extPole 30 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=125 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (125:ℕ)≠0),dite_eq_right none]
    rfl
  have at126 : packedPoint P rfl table 126=(P.extPole 31 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=126 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (126:ℕ)≠0),dite_eq_right none]
    rfl
  have at99 : packedPoint P rfl table 99=(P.extPole 4 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=99 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (99:ℕ)≠0),dite_eq_right none]
    rfl
  have at100 : packedPoint P rfl table 100=(P.extPole 5 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=100 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (100:ℕ)≠0),dite_eq_right none]
    rfl
  have at101 : packedPoint P rfl table 101=(P.extPole 6 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=101 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (101:ℕ)≠0),dite_eq_right none]
    rfl
  have at102 : packedPoint P rfl table 102=(P.extPole 7 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=102 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (102:ℕ)≠0),dite_eq_right none]
    rfl
  have at103 : packedPoint P rfl table 103=(P.extPole 8 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=103 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (103:ℕ)≠0),dite_eq_right none]
    rfl
  have at104 : packedPoint P rfl table 104=(P.extPole 9 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=104 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (104:ℕ)≠0),dite_eq_right none]
    rfl
  have at548 : packedPoint P rfl table 548=((P.originalBucket .largeOrder 2 1).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=548 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (548:ℕ)≠0),dite_eq_right none]
    rfl
  have at542 : packedPoint P rfl table 542=((P.originalBucket .highPole 2 1).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=542 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (542:ℕ)≠0),dite_eq_right none]
    rfl
  have at536 : packedPoint P rfl table 536=((P.originalBucket .remainder 2 1).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=536 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (536:ℕ)≠0),dite_eq_right none]
    rfl
  have at566 : packedPoint P rfl table 566=((P.originalBucket .largeOrder 2 2).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=566 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (566:ℕ)≠0),dite_eq_right none]
    rfl
  have at560 : packedPoint P rfl table 560=((P.originalBucket .highPole 2 2).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=560 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (560:ℕ)≠0),dite_eq_right none]
    rfl
  have at554 : packedPoint P rfl table 554=((P.originalBucket .remainder 2 2).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=554 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (554:ℕ)≠0),dite_eq_right none]
    rfl
  have at584 : packedPoint P rfl table 584=((P.originalBucket .largeOrder 2 3).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=584 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (584:ℕ)≠0),dite_eq_right none]
    rfl
  have at578 : packedPoint P rfl table 578=((P.originalBucket .highPole 2 3).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=578 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (578:ℕ)≠0),dite_eq_right none]
    rfl
  have at572 : packedPoint P rfl table 572=((P.originalBucket .remainder 2 3).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=572 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (572:ℕ)≠0),dite_eq_right none]
    rfl
  have at602 : packedPoint P rfl table 602=((P.originalBucket .largeOrder 2 4).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=602 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (602:ℕ)≠0),dite_eq_right none]
    rfl
  have at596 : packedPoint P rfl table 596=((P.originalBucket .highPole 2 4).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=596 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (596:ℕ)≠0),dite_eq_right none]
    rfl
  have at590 : packedPoint P rfl table 590=((P.originalBucket .remainder 2 4).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=590 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (590:ℕ)≠0),dite_eq_right none]
    rfl
  have at620 : packedPoint P rfl table 620=((P.originalBucket .largeOrder 2 5).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=620 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (620:ℕ)≠0),dite_eq_right none]
    rfl
  have at614 : packedPoint P rfl table 614=((P.originalBucket .highPole 2 5).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=614 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (614:ℕ)≠0),dite_eq_right none]
    rfl
  have at608 : packedPoint P rfl table 608=((P.originalBucket .remainder 2 5).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=608 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (608:ℕ)≠0),dite_eq_right none]
    rfl
  have at638 : packedPoint P rfl table 638=((P.originalBucket .largeOrder 2 6).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=638 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (638:ℕ)≠0),dite_eq_right none]
    rfl
  have at632 : packedPoint P rfl table 632=((P.originalBucket .highPole 2 6).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=632 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (632:ℕ)≠0),dite_eq_right none]
    rfl
  have at626 : packedPoint P rfl table 626=((P.originalBucket .remainder 2 6).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=626 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (626:ℕ)≠0),dite_eq_right none]
    rfl
  have at530 : packedPoint P rfl table 530=((P.originalBucket .largeOrder 2 0).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=530 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (530:ℕ)≠0),dite_eq_right none]
    rfl
  have at524 : packedPoint P rfl table 524=((P.originalBucket .highPole 2 0).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=524 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (524:ℕ)≠0),dite_eq_right none]
    rfl
  have at518 : packedPoint P rfl table 518=((P.originalBucket .remainder 2 0).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=518 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (518:ℕ)≠0),dite_eq_right none]
    rfl
  have at191 : packedPoint P rfl table 191=((P.originalBucket .largeOrder 0 1).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=191 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (191:ℕ)≠0),dite_eq_right none]
    rfl
  have at185 : packedPoint P rfl table 185=((P.originalBucket .highPole 0 1).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=185 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (185:ℕ)≠0),dite_eq_right none]
    rfl
  have at179 : packedPoint P rfl table 179=((P.originalBucket .remainder 0 1).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=179 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (179:ℕ)≠0),dite_eq_right none]
    rfl
  have at209 : packedPoint P rfl table 209=((P.originalBucket .largeOrder 0 2).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=209 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (209:ℕ)≠0),dite_eq_right none]
    rfl
  have at203 : packedPoint P rfl table 203=((P.originalBucket .highPole 0 2).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=203 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (203:ℕ)≠0),dite_eq_right none]
    rfl
  have at197 : packedPoint P rfl table 197=((P.originalBucket .remainder 0 2).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=197 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (197:ℕ)≠0),dite_eq_right none]
    rfl
  have at173 : packedPoint P rfl table 173=((P.originalBucket .largeOrder 0 0).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=173 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (173:ℕ)≠0),dite_eq_right none]
    rfl
  have at167 : packedPoint P rfl table 167=((P.originalBucket .highPole 0 0).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=167 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (167:ℕ)≠0),dite_eq_right none]
    rfl
  have at161 : packedPoint P rfl table 161=((P.originalBucket .remainder 0 0).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=161 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (161:ℕ)≠0),dite_eq_right none]
    rfl
  have at227 : packedPoint P rfl table 227=((P.originalBucket .largeOrder 0 3).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=227 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (227:ℕ)≠0),dite_eq_right none]
    rfl
  have at221 : packedPoint P rfl table 221=((P.originalBucket .highPole 0 3).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=221 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (221:ℕ)≠0),dite_eq_right none]
    rfl
  have at215 : packedPoint P rfl table 215=((P.originalBucket .remainder 0 3).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=215 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (215:ℕ)≠0),dite_eq_right none]
    rfl
  have at245 : packedPoint P rfl table 245=((P.originalBucket .largeOrder 0 4).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=245 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (245:ℕ)≠0),dite_eq_right none]
    rfl
  have at239 : packedPoint P rfl table 239=((P.originalBucket .highPole 0 4).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=239 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (239:ℕ)≠0),dite_eq_right none]
    rfl
  have at233 : packedPoint P rfl table 233=((P.originalBucket .remainder 0 4).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=233 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (233:ℕ)≠0),dite_eq_right none]
    rfl
  have at263 : packedPoint P rfl table 263=((P.originalBucket .largeOrder 0 5).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=263 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (263:ℕ)≠0),dite_eq_right none]
    rfl
  have at257 : packedPoint P rfl table 257=((P.originalBucket .highPole 0 5).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=257 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (257:ℕ)≠0),dite_eq_right none]
    rfl
  have at251 : packedPoint P rfl table 251=((P.originalBucket .remainder 0 5).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=251 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (251:ℕ)≠0),dite_eq_right none]
    rfl
  have at281 : packedPoint P rfl table 281=((P.originalBucket .largeOrder 0 6).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=281 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (281:ℕ)≠0),dite_eq_right none]
    rfl
  have at275 : packedPoint P rfl table 275=((P.originalBucket .highPole 0 6).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=275 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (275:ℕ)≠0),dite_eq_right none]
    rfl
  have at269 : packedPoint P rfl table 269=((P.originalBucket .remainder 0 6).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=269 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (269:ℕ)≠0),dite_eq_right none]
    rfl
  have at370 : packedPoint P rfl table 370=((P.originalBucket .largeOrder 1 1).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=370 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (370:ℕ)≠0),dite_eq_right none]
    rfl
  have at364 : packedPoint P rfl table 364=((P.originalBucket .highPole 1 1).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=364 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (364:ℕ)≠0),dite_eq_right none]
    rfl
  have at358 : packedPoint P rfl table 358=((P.originalBucket .remainder 1 1).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=358 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (358:ℕ)≠0),dite_eq_right none]
    rfl
  have at388 : packedPoint P rfl table 388=((P.originalBucket .largeOrder 1 2).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=388 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (388:ℕ)≠0),dite_eq_right none]
    rfl
  have at382 : packedPoint P rfl table 382=((P.originalBucket .highPole 1 2).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=382 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (382:ℕ)≠0),dite_eq_right none]
    rfl
  have at376 : packedPoint P rfl table 376=((P.originalBucket .remainder 1 2).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=376 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (376:ℕ)≠0),dite_eq_right none]
    rfl
  have at352 : packedPoint P rfl table 352=((P.originalBucket .largeOrder 1 0).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=352 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (352:ℕ)≠0),dite_eq_right none]
    rfl
  have at346 : packedPoint P rfl table 346=((P.originalBucket .highPole 1 0).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=346 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (346:ℕ)≠0),dite_eq_right none]
    rfl
  have at340 : packedPoint P rfl table 340=((P.originalBucket .remainder 1 0).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=340 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (340:ℕ)≠0),dite_eq_right none]
    rfl
  have at406 : packedPoint P rfl table 406=((P.originalBucket .largeOrder 1 3).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=406 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (406:ℕ)≠0),dite_eq_right none]
    rfl
  have at400 : packedPoint P rfl table 400=((P.originalBucket .highPole 1 3).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=400 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (400:ℕ)≠0),dite_eq_right none]
    rfl
  have at394 : packedPoint P rfl table 394=((P.originalBucket .remainder 1 3).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=394 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (394:ℕ)≠0),dite_eq_right none]
    rfl
  have at424 : packedPoint P rfl table 424=((P.originalBucket .largeOrder 1 4).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=424 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (424:ℕ)≠0),dite_eq_right none]
    rfl
  have at418 : packedPoint P rfl table 418=((P.originalBucket .highPole 1 4).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=418 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (418:ℕ)≠0),dite_eq_right none]
    rfl
  have at412 : packedPoint P rfl table 412=((P.originalBucket .remainder 1 4).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=412 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (412:ℕ)≠0),dite_eq_right none]
    rfl
  have at442 : packedPoint P rfl table 442=((P.originalBucket .largeOrder 1 5).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=442 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (442:ℕ)≠0),dite_eq_right none]
    rfl
  have at436 : packedPoint P rfl table 436=((P.originalBucket .highPole 1 5).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=436 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (436:ℕ)≠0),dite_eq_right none]
    rfl
  have at430 : packedPoint P rfl table 430=((P.originalBucket .remainder 1 5).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=430 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (430:ℕ)≠0),dite_eq_right none]
    rfl
  have at460 : packedPoint P rfl table 460=((P.originalBucket .largeOrder 1 6).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=460 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (460:ℕ)≠0),dite_eq_right none]
    rfl
  have at454 : packedPoint P rfl table 454=((P.originalBucket .highPole 1 6).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=454 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (454:ℕ)≠0),dite_eq_right none]
    rfl
  have at448 : packedPoint P rfl table 448=((P.originalBucket .remainder 1 6).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=448 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (448:ℕ)≠0),dite_eq_right none]
    rfl
  have at58 : packedPoint P rfl table 58=((P.exteriorBucket .largeOrder 0).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=58 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (58:ℕ)≠0),dite_eq_right none]
    rfl
  have at76 : packedPoint P rfl table 76=((P.exteriorBucket .largeOrder 1).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=76 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (76:ℕ)≠0),dite_eq_right none]
    rfl
  have at94 : packedPoint P rfl table 94=((P.exteriorBucket .largeOrder 2).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=94 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (94:ℕ)≠0),dite_eq_right none]
    rfl
  have at52 : packedPoint P rfl table 52=((P.exteriorBucket .highPole 0).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=52 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (52:ℕ)≠0),dite_eq_right none]
    rfl
  have at70 : packedPoint P rfl table 70=((P.exteriorBucket .highPole 1).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=70 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (70:ℕ)≠0),dite_eq_right none]
    rfl
  have at88 : packedPoint P rfl table 88=((P.exteriorBucket .highPole 2).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=88 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (88:ℕ)≠0),dite_eq_right none]
    rfl
  have at46 : packedPoint P rfl table 46=((P.exteriorBucket .remainder 0).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=46 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (46:ℕ)≠0),dite_eq_right none]
    rfl
  have at64 : packedPoint P rfl table 64=((P.exteriorBucket .remainder 1).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=64 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (64:ℕ)≠0),dite_eq_right none]
    rfl
  have at82 : packedPoint P rfl table 82=((P.exteriorBucket .remainder 2).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=82 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (82:ℕ)≠0),dite_eq_right none]
    rfl
  have at11 : packedPoint P rfl table 11=P.scalar 11 := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=11 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (11:ℕ)≠0),dite_eq_right none]
    rfl
  simp only [at489,at490,at499,at500,at501,at502,at503,at504,at507,at508,at491,at509,at510,at511,at512,at492,at493,at494,at495,at496,at497,at498,at131,at132,at141,at142,at143,at144,at147,at148,at149,at150,at133,at151,at152,at153,at154,at155,at134,at135,at136,at137,at138,at139,at140,at308,at309,at318,at319,at320,at321,at322,at323,at324,at325,at326,at310,at329,at330,at331,at332,at333,at334,at311,at312,at313,at314,at315,at316,at317,at639,at640,at649,at650,at651,at652,at653,at654,at655,at656,at657,at658,at641,at659,at642,at643,at644,at645,at646,at647,at648,at282,at283,at292,at293,at294,at295,at296,at297,at298,at299,at300,at301,at284,at302,at303,at285,at286,at287,at288,at289,at290,at291,at461,at462,at471,at472,at473,at474,at475,at476,at477,at478,at479,at480,at463,at481,at482,at483,at464,at465,at466,at467,at468,at469,at470,at663,at307,at487,at129,at8,at14,at15,at24,at25,at26,at27,at28,at29,at30,at33,at16,at34,at35,at36,at37,at38,at39,at17,at18,at19,at20,at21,at22,at23,at95,at96,at105,at106,at107,at108,at109,at110,at111,at112,at113,at114,at97,at115,at116,at117,at118,at119,at120,at121,at122,at123,at124,at98,at125,at126,at99,at100,at101,at102,at103,at104,at548,at542,at536,at566,at560,at554,at584,at578,at572,at602,at596,at590,at620,at614,at608,at638,at632,at626,at530,at524,at518,at191,at185,at179,at209,at203,at197,at173,at167,at161,at227,at221,at215,at245,at239,at233,at263,at257,at251,at281,at275,at269,at370,at364,at358,at388,at382,at376,at352,at346,at340,at406,at400,at394,at424,at418,at412,at442,at436,at430,at460,at454,at448,at58,at76,at94,at52,at70,at88,at46,at64,at82,at11]
  simp only [packedExcess,packedOriginalCost,packedOriginalCount,packedExteriorFold,packedOriginalFold,
    packedPoleLeading,packedPoleR,packedPoleEven,packedEligibleHigh] at budget
  rw [sumOriginalKinds P (LevelOneRootColumn.order)] at budget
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
  try simp only [sum_fin3,sum_fin7,sum_fin32,sum_fin66,finiteSum24,finiteSum25,finiteSum27] at budget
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
  try rw [asNumeral32_29] at budget
  try rw [asNumeral66_29] at budget
  try rw [asNumeral32_28] at budget
  try rw [asNumeral66_28] at budget
  try rw [asNumeral32_27] at budget
  try rw [asNumeral66_27] at budget
  try rw [asNumeral27_26] at budget
  try rw [asNumeral32_26] at budget
  try rw [asNumeral66_26] at budget
  try rw [asNumeral27_25] at budget
  try rw [asNumeral32_25] at budget
  try rw [asNumeral66_25] at budget
  try rw [asNumeral25_24] at budget
  try rw [asNumeral27_24] at budget
  try rw [asNumeral32_24] at budget
  try rw [asNumeral66_24] at budget
  try rw [asNumeral24_23] at budget
  try rw [asNumeral25_23] at budget
  try rw [asNumeral27_23] at budget
  try rw [asNumeral32_23] at budget
  try rw [asNumeral66_23] at budget
  try rw [asNumeral24_22] at budget
  try rw [asNumeral25_22] at budget
  try rw [asNumeral27_22] at budget
  try rw [asNumeral32_22] at budget
  try rw [asNumeral66_22] at budget
  try rw [asNumeral24_21] at budget
  try rw [asNumeral25_21] at budget
  try rw [asNumeral27_21] at budget
  try rw [asNumeral32_21] at budget
  try rw [asNumeral66_21] at budget
  try rw [asNumeral24_20] at budget
  try rw [asNumeral25_20] at budget
  try rw [asNumeral27_20] at budget
  try rw [asNumeral32_20] at budget
  try rw [asNumeral66_20] at budget
  try rw [asNumeral24_19] at budget
  try rw [asNumeral25_19] at budget
  try rw [asNumeral27_19] at budget
  try rw [asNumeral32_19] at budget
  try rw [asNumeral66_19] at budget
  try rw [asNumeral24_18] at budget
  try rw [asNumeral25_18] at budget
  try rw [asNumeral27_18] at budget
  try rw [asNumeral32_18] at budget
  try rw [asNumeral66_18] at budget
  try rw [asNumeral24_17] at budget
  try rw [asNumeral25_17] at budget
  try rw [asNumeral27_17] at budget
  try rw [asNumeral32_17] at budget
  try rw [asNumeral66_17] at budget
  try rw [asNumeral24_16] at budget
  try rw [asNumeral25_16] at budget
  try rw [asNumeral27_16] at budget
  try rw [asNumeral32_16] at budget
  try rw [asNumeral66_16] at budget
  try rw [asNumeral24_15] at budget
  try rw [asNumeral25_15] at budget
  try rw [asNumeral27_15] at budget
  try rw [asNumeral32_15] at budget
  try rw [asNumeral66_15] at budget
  try rw [asNumeral24_14] at budget
  try rw [asNumeral25_14] at budget
  try rw [asNumeral27_14] at budget
  try rw [asNumeral32_14] at budget
  try rw [asNumeral66_14] at budget
  try rw [asNumeral24_13] at budget
  try rw [asNumeral25_13] at budget
  try rw [asNumeral27_13] at budget
  try rw [asNumeral32_13] at budget
  try rw [asNumeral66_13] at budget
  try rw [asNumeral24_12] at budget
  try rw [asNumeral25_12] at budget
  try rw [asNumeral27_12] at budget
  try rw [asNumeral32_12] at budget
  try rw [asNumeral66_12] at budget
  try rw [asNumeral24_11] at budget
  try rw [asNumeral25_11] at budget
  try rw [asNumeral27_11] at budget
  try rw [asNumeral32_11] at budget
  try rw [asNumeral66_11] at budget
  try rw [asNumeral24_10] at budget
  try rw [asNumeral25_10] at budget
  try rw [asNumeral27_10] at budget
  try rw [asNumeral32_10] at budget
  try rw [asNumeral66_10] at budget
  try rw [asNumeral24_9] at budget
  try rw [asNumeral25_9] at budget
  try rw [asNumeral27_9] at budget
  try rw [asNumeral32_9] at budget
  try rw [asNumeral66_9] at budget
  try rw [asNumeral24_8] at budget
  try rw [asNumeral25_8] at budget
  try rw [asNumeral27_8] at budget
  try rw [asNumeral32_8] at budget
  try rw [asNumeral66_8] at budget
  try rw [asNumeral24_7] at budget
  try rw [asNumeral25_7] at budget
  try rw [asNumeral27_7] at budget
  try rw [asNumeral32_7] at budget
  try rw [asNumeral66_7] at budget
  try rw [asNumeral7_6] at budget
  try rw [asNumeral24_6] at budget
  try rw [asNumeral25_6] at budget
  try rw [asNumeral27_6] at budget
  try rw [asNumeral32_6] at budget
  try rw [asNumeral66_6] at budget
  try rw [asNumeral7_5] at budget
  try rw [asNumeral24_5] at budget
  try rw [asNumeral25_5] at budget
  try rw [asNumeral27_5] at budget
  try rw [asNumeral32_5] at budget
  try rw [asNumeral66_5] at budget
  try rw [asNumeral7_4] at budget
  try rw [asNumeral24_4] at budget
  try rw [asNumeral25_4] at budget
  try rw [asNumeral27_4] at budget
  try rw [asNumeral32_4] at budget
  try rw [asNumeral66_4] at budget
  try rw [asNumeral7_3] at budget
  try rw [asNumeral24_3] at budget
  try rw [asNumeral25_3] at budget
  try rw [asNumeral27_3] at budget
  try rw [asNumeral32_3] at budget
  try rw [asNumeral66_3] at budget
  try rw [asNumeral3_2] at budget
  try rw [asNumeral7_2] at budget
  try rw [asNumeral24_2] at budget
  try rw [asNumeral25_2] at budget
  try rw [asNumeral27_2] at budget
  try rw [asNumeral32_2] at budget
  try rw [asNumeral66_2] at budget
  try rw [asNumeral3_1] at budget
  try rw [asNumeral7_1] at budget
  try rw [asNumeral24_1] at budget
  try rw [asNumeral25_1] at budget
  try rw [asNumeral27_1] at budget
  try rw [asNumeral32_1] at budget
  try rw [asNumeral66_1] at budget
  try simp only [knownExt0leading,knownExt0middle,knownExt0order,knownExt1leading,knownExt1middle,knownExt1order,knownExt2leading,knownExt2middle,knownExt2order,knownExt3leading,knownExt3middle,knownExt3order,knownExt4leading,knownExt4middle,knownExt4order,knownExt5leading,knownExt5middle,knownExt5order,knownExt6leading,knownExt6middle,knownExt6order,knownExt7leading,knownExt7middle,knownExt7order,knownExt8leading,knownExt8middle,knownExt8order,knownExt9leading,knownExt9middle,knownExt9order,knownExt10leading,knownExt10middle,knownExt10order,knownExt11leading,knownExt11middle,knownExt11order,knownExt12leading,knownExt12middle,knownExt12order,knownExt13leading,knownExt13middle,knownExt13order,knownExt14leading,knownExt14middle,knownExt14order,knownExt15leading,knownExt15middle,knownExt15order,knownExt16leading,knownExt16middle,knownExt16order,knownExt17leading,knownExt17middle,knownExt17order,knownExt18leading,knownExt18middle,knownExt18order,knownExt19leading,knownExt19middle,knownExt19order,knownExt20leading,knownExt20middle,knownExt20order,knownExt21leading,knownExt21middle,knownExt21order,knownExt22leading,knownExt22middle,knownExt22order,knownExt23leading,knownExt23middle,knownExt23order,knownExt24leading,knownExt24middle,knownExt24order,knownExt25leading,knownExt25middle,knownExt25order,knownExt26leading,knownExt26middle,knownExt26order,knownH0leading,knownH0middle,knownH0order,knownH1leading,knownH1middle,knownH1order,knownH2leading,knownH2middle,knownH2order,knownH3leading,knownH3middle,knownH3order,knownH4leading,knownH4middle,knownH4order,knownH5leading,knownH5middle,knownH5order,knownH6leading,knownH6middle,knownH6order,knownH7leading,knownH7middle,knownH7order,knownH8leading,knownH8middle,knownH8order,knownH9leading,knownH9middle,knownH9order,knownH10leading,knownH10middle,knownH10order,knownH11leading,knownH11middle,knownH11order,knownH12leading,knownH12middle,knownH12order,knownH13leading,knownH13middle,knownH13order,knownH14leading,knownH14middle,knownH14order,knownH15leading,knownH15middle,knownH15order,knownH16leading,knownH16middle,knownH16order,knownH17leading,knownH17middle,knownH17order,knownH18leading,knownH18middle,knownH18order,knownH19leading,knownH19middle,knownH19order,knownH20leading,knownH20middle,knownH20order,knownH21leading,knownH21middle,knownH21order,knownH22leading,knownH22middle,knownH22order,knownH23leading,knownH23middle,knownH23order,knownH24leading,knownH24middle,knownH24order,knownT0leading,knownT0middle,knownT0order,knownT1leading,knownT1middle,knownT1order,knownT2leading,knownT2middle,knownT2order,knownT3leading,knownT3middle,knownT3order,knownT4leading,knownT4middle,knownT4order,knownT5leading,knownT5middle,knownT5order,knownT6leading,knownT6middle,knownT6order,knownT7leading,knownT7middle,knownT7order,knownT8leading,knownT8middle,knownT8order,knownT9leading,knownT9middle,knownT9order,knownT10leading,knownT10middle,knownT10order,knownT11leading,knownT11middle,knownT11order,knownT12leading,knownT12middle,knownT12order,knownT13leading,knownT13middle,knownT13order,knownT14leading,knownT14middle,knownT14order,knownT15leading,knownT15middle,knownT15order,knownT16leading,knownT16middle,knownT16order,knownT17leading,knownT17middle,knownT17order,knownT18leading,knownT18middle,knownT18order,knownT19leading,knownT19middle,knownT19order,knownT20leading,knownT20middle,knownT20order,knownT21leading,knownT21middle,knownT21order,knownT22leading,knownT22middle,knownT22order,knownT23leading,knownT23middle,knownT23order,knownT24leading,knownT24middle,knownT24order,knownT25leading,knownT25middle,knownT25order,knownT26leading,knownT26middle,knownT26order,knownB0leading,knownB0middle,knownB0order,knownB1leading,knownB1middle,knownB1order,knownB2leading,knownB2middle,knownB2order,knownB3leading,knownB3middle,knownB3order,knownB4leading,knownB4middle,knownB4order,knownB5leading,knownB5middle,knownB5order,knownB6leading,knownB6middle,knownB6order,knownB7leading,knownB7middle,knownB7order,knownB8leading,knownB8middle,knownB8order,knownB9leading,knownB9middle,knownB9order,knownB10leading,knownB10middle,knownB10order,knownB11leading,knownB11middle,knownB11order,knownB12leading,knownB12middle,knownB12order,knownB13leading,knownB13middle,knownB13order,knownB14leading,knownB14middle,knownB14order,knownB15leading,knownB15middle,knownB15order,knownB16leading,knownB16middle,knownB16order,knownB17leading,knownB17middle,knownB17order,knownB18leading,knownB18middle,knownB18order,knownB19leading,knownB19middle,knownB19order,knownB20leading,knownB20middle,knownB20order,knownB21leading,knownB21middle,knownB21order,knownB22leading,knownB22middle,knownB22order,knownB23leading,knownB23middle,knownB23order,j0PaletteOrder0,j0PaletteOrder1,j0PaletteOrder2,j0PaletteOrder3,j0PaletteOrder4,j0PaletteOrder5,j0PaletteOrder6,j0PaletteOrder7,j0PaletteOrder8,j0PaletteOrder9,j0PaletteOrder10,j0PaletteOrder11,j0PaletteOrder12,j0PaletteOrder13,j0PaletteOrder14,j0PaletteOrder15,j0PaletteOrder16,j0PaletteOrder17,j0PaletteOrder18,j0PaletteOrder19,j0PaletteOrder20,j0PaletteOrder21,j0PaletteOrder22,j0PaletteOrder23,j0PaletteOrder24,j0PaletteOrder25,j0PaletteOrder26,j0PaletteOrder27,j0PaletteOrder28,j0PaletteOrder29,j0PaletteOrder30,j0PaletteOrder31,j0PaletteRho32,j0PaletteRho33,j0PaletteRho34,j0PaletteRho35,j0PaletteRho36,j0PaletteRho37,j0PaletteRho38,j0PaletteRho39,j0PaletteRho40,j0PaletteRho41,j0PaletteRho42,j0PaletteRho43,j0PaletteRho44,j0PaletteRho45,j0PaletteRho46,j0PaletteRho47,j0PaletteRho48,j0PaletteRho49,j0PaletteRho50,j0PaletteRho51,j0PaletteRho52,j0PaletteRho53,j0PaletteRho54,j0PaletteRho55,j0PaletteRho56,j0PaletteRho57,j0PaletteRho58,j0PaletteRho59,j0PaletteRho60,j0PaletteRho61,j0PaletteRho62,j0PaletteRho63,j0PaletteRho64,j0PaletteRho65,j0PaletteRho66,j0PaletteRho67,j0PaletteRho68,j0PaletteRho69,j0PaletteRho70,j0PaletteRho71,j0PaletteRho72,j0PaletteRho73,j0PaletteRho74,j0PaletteRho75,j0PaletteRho76,j0PaletteRho77,j0PaletteRho78,j0PaletteRho79,j0PaletteRho80,j0PaletteRho81,j0PaletteRho82,j0PaletteRho83,j0PaletteRho84,j0PaletteRho85,j0PaletteRho86,j0PaletteRho87,j0PaletteRho88,j0PaletteRho89,j0PaletteRho90,j0PaletteRho91,j0PaletteRho92,j0PaletteRho93,j0PaletteRho94,j0PaletteRho95,j0PaletteRho96,j0PaletteRho97] at budget
  try simp only [ordinalExt,ordinalH,ordinalT,ordinalB] at budget
  norm_num [AggregateWeights.measure,nodeShift,PositiveLedger.evenOrder,positiveRootBucketAt] at budget
  push_cast at budget
  linarith only [budget]
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint0

end Merged_BetaKernelPositiveModel0Wide269

-- merged module BetaKernelPositiveModel0Wide644
section Merged_BetaKernelPositiveModel0Wide644
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint0
open BetaKernelPositiveModel0Rows
open scoped Classical BigOperators
set_option maxHeartbeats 8500000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

private theorem semanticWide644 (x : ℕ→ℚ) (one : x 0=1) (h : (((x 674) + ((18 : ℚ) * (x 14)) + ((20 : ℚ) * (x 15)) + ((10 : ℚ) * (x 16)) + ((10 : ℚ) * (x 17)) + ((12 : ℚ) * (x 18)) + ((12 : ℚ) * (x 19)) + ((14 : ℚ) * (x 20)) + ((16 : ℚ) * (x 21)) + ((6 : ℚ) * (x 22)) + ((8 : ℚ) * (x 23)) + ((10 : ℚ) * (x 24)) + ((12 : ℚ) * (x 25)) + ((14 : ℚ) * (x 26)) + ((4 : ℚ) * (x 27)) + ((6 : ℚ) * (x 28)) + ((8 : ℚ) * (x 29)) + ((12 : ℚ) * (x 30)) + ((2 : ℚ) * (x 31)) + ((4 : ℚ) * (x 32)) + ((4 : ℚ) * (x 35)) + ((2 : ℚ) * (x 40)) + (x 43) + (-(x 42)) + (x 49) + (-(x 48)) + (x 55) + (-(x 54)) + (x 61) + (-(x 60)) + (x 67) + (-(x 66)) + (x 73) + (-(x 72)) + (x 79) + (-(x 78)) + (x 85) + (-(x 84)) + (x 91) + (-(x 90)) + ((18 : ℚ) * (x 131)) + ((14 : ℚ) * (x 132)) + ((6 : ℚ) * (x 133)) + ((8 : ℚ) * (x 134)) + ((8 : ℚ) * (x 135)) + ((10 : ℚ) * (x 136)) + ((12 : ℚ) * (x 137)) + ((14 : ℚ) * (x 138)) + ((14 : ℚ) * (x 139)) + ((4 : ℚ) * (x 140)) + ((6 : ℚ) * (x 141)) + ((8 : ℚ) * (x 142)) + ((10 : ℚ) * (x 143)) + ((10 : ℚ) * (x 144)) + ((2 : ℚ) * (x 145)) + ((4 : ℚ) * (x 146)) + ((6 : ℚ) * (x 148)) + ((2 : ℚ) * (x 151)) + (x 158) + (-(x 156)) + (x 164) + (-(x 162)) + (x 170) + (-(x 168)) + (x 176) + (-(x 174)) + (x 182) + (-(x 180)) + (x 188) + (-(x 186)) + (x 194) + (-(x 192)) + (x 200) + (-(x 198)) + (x 206) + (-(x 204)) + (x 212) + (-(x 210)) + (x 218) + (-(x 216)) + (x 224) + (-(x 222)) + (x 230) + (-(x 228)) + (x 236) + (-(x 234)) + (x 242) + (-(x 240)) + (x 248) + (-(x 246)) + (x 254) + (-(x 252)) + (x 260) + (-(x 258)) + (x 266) + (-(x 264)) + (x 272) + (-(x 270)) + (x 278) + (-(x 276)) + ((20 : ℚ) * (x 308)) + ((18 : ℚ) * (x 309)) + ((18 : ℚ) * (x 310)) + ((20 : ℚ) * (x 311)) + ((8 : ℚ) * (x 312)) + ((10 : ℚ) * (x 313)) + ((10 : ℚ) * (x 314)) + ((12 : ℚ) * (x 315)) + ((14 : ℚ) * (x 316)) + ((14 : ℚ) * (x 317)) + ((16 : ℚ) * (x 318)) + ((6 : ℚ) * (x 319)) + ((6 : ℚ) * (x 320)) + ((8 : ℚ) * (x 321)) + ((10 : ℚ) * (x 322)) + ((12 : ℚ) * (x 323)) + ((4 : ℚ) * (x 324)) + ((6 : ℚ) * (x 325)) + ((8 : ℚ) * (x 326)) + ((8 : ℚ) * (x 328)) + ((4 : ℚ) * (x 331)) + (x 337) + (-(x 335)) + (x 343) + (-(x 341)) + (x 349) + (-(x 347)) + (x 355) + (-(x 353)) + (x 361) + (-(x 359)) + (x 367) + (-(x 365)) + (x 373) + (-(x 371)) + (x 379) + (-(x 377)) + (x 385) + (-(x 383)) + (x 391) + (-(x 389)) + (x 397) + (-(x 395)) + (x 403) + (-(x 401)) + (x 409) + (-(x 407)) + (x 415) + (-(x 413)) + (x 421) + (-(x 419)) + (x 427) + (-(x 425)) + (x 433) + (-(x 431)) + (x 439) + (-(x 437)) + (x 445) + (-(x 443)) + (x 451) + (-(x 449)) + (x 457) + (-(x 455)) + ((20 : ℚ) * (x 489)) + ((16 : ℚ) * (x 490)) + ((8 : ℚ) * (x 491)) + ((8 : ℚ) * (x 492)) + ((10 : ℚ) * (x 493)) + ((12 : ℚ) * (x 494)) + ((14 : ℚ) * (x 495)) + ((14 : ℚ) * (x 496)) + ((16 : ℚ) * (x 497)) + ((6 : ℚ) * (x 498)) + ((6 : ℚ) * (x 499)) + ((8 : ℚ) * (x 500)) + ((10 : ℚ) * (x 501)) + ((12 : ℚ) * (x 502)) + ((4 : ℚ) * (x 503)) + ((6 : ℚ) * (x 504)) + ((8 : ℚ) * (x 506)) + ((4 : ℚ) * (x 509)) + (x 515) + (-(x 513)) + (x 521) + (-(x 519)) + (x 527) + (-(x 525)) + (x 533) + (-(x 531)) + (x 539) + (-(x 537)) + (x 545) + (-(x 543)) + (x 551) + (-(x 549)) + (x 557) + (-(x 555)) + (x 563) + (-(x 561)) + (x 569) + (-(x 567)) + (x 575) + (-(x 573)) + (x 581) + (-(x 579)) + (x 587) + (-(x 585)) + (x 593) + (-(x 591)) + (x 599) + (-(x 597)) + (x 605) + (-(x 603)) + (x 611) + (-(x 609)) + (x 617) + (-(x 615)) + (x 623) + (-(x 621)) + (x 629) + (-(x 627)) + (x 635) + (-(x 633)) + ((2 : ℚ) * (x 95)) + ((4 : ℚ) * (x 96)) + ((2 : ℚ) * (x 97)) + ((6 : ℚ) * (x 98)) + ((6 : ℚ) * (x 99)) + ((6 : ℚ) * (x 100)) + ((8 : ℚ) * (x 101)) + ((10 : ℚ) * (x 102)) + ((8 : ℚ) * (x 103)) + ((12 : ℚ) * (x 104)) + ((10 : ℚ) * (x 105)) + ((14 : ℚ) * (x 106)) + ((16 : ℚ) * (x 107)) + ((14 : ℚ) * (x 108)) + ((18 : ℚ) * (x 109)) + ((16 : ℚ) * (x 110)) + ((20 : ℚ) * (x 111)) + ((20 : ℚ) * (x 112)) + ((20 : ℚ) * (x 113)) + ((24 : ℚ) * (x 114)) + ((22 : ℚ) * (x 115)) + ((26 : ℚ) * (x 116)) + ((26 : ℚ) * (x 117)) + ((26 : ℚ) * (x 118)) + ((28 : ℚ) * (x 119)) + ((30 : ℚ) * (x 120)) + ((28 : ℚ) * (x 121)) + ((32 : ℚ) * (x 122)) + ((30 : ℚ) * (x 123)) + ((34 : ℚ) * (x 124)) + ((36 : ℚ) * (x 125)) + ((34 : ℚ) * (x 126)) + (x 127) + (-(x 130)) + ((4 : ℚ) * (x 282)) + ((6 : ℚ) * (x 283)) + ((8 : ℚ) * (x 284)) + ((10 : ℚ) * (x 285)) + ((10 : ℚ) * (x 286)) + ((12 : ℚ) * (x 287)) + ((12 : ℚ) * (x 288)) + ((14 : ℚ) * (x 289)) + ((16 : ℚ) * (x 290)) + ((18 : ℚ) * (x 291)) + ((18 : ℚ) * (x 292)) + ((20 : ℚ) * (x 293)) + ((20 : ℚ) * (x 294)) + ((24 : ℚ) * (x 295)) + ((26 : ℚ) * (x 296)) + ((28 : ℚ) * (x 297)) + ((30 : ℚ) * (x 298)) + ((30 : ℚ) * (x 299)) + ((32 : ℚ) * (x 300)) + ((32 : ℚ) * (x 301)) + ((34 : ℚ) * (x 302)) + ((36 : ℚ) * (x 303)) + (x 305) + (-(x 304)) + ((2 : ℚ) * (x 461)) + ((2 : ℚ) * (x 462)) + ((4 : ℚ) * (x 463)) + ((8 : ℚ) * (x 464)) + ((8 : ℚ) * (x 465)) + ((10 : ℚ) * (x 466)) + ((12 : ℚ) * (x 467)) + ((12 : ℚ) * (x 468)) + ((12 : ℚ) * (x 469)) + ((16 : ℚ) * (x 470)) + ((16 : ℚ) * (x 471)) + ((20 : ℚ) * (x 472)) + ((20 : ℚ) * (x 473)) + ((22 : ℚ) * (x 474)) + ((24 : ℚ) * (x 475)) + ((24 : ℚ) * (x 476)) + ((24 : ℚ) * (x 477)) + ((28 : ℚ) * (x 478)) + ((28 : ℚ) * (x 479)) + ((30 : ℚ) * (x 480)) + ((32 : ℚ) * (x 481)) + ((32 : ℚ) * (x 482)) + ((32 : ℚ) * (x 483)) + (x 485) + (-(x 484)) + ((4 : ℚ) * (x 640)) + ((8 : ℚ) * (x 641)) + ((8 : ℚ) * (x 642)) + ((10 : ℚ) * (x 643)) + ((12 : ℚ) * (x 644)) + ((12 : ℚ) * (x 645)) + ((12 : ℚ) * (x 646)) + ((16 : ℚ) * (x 647)) + ((16 : ℚ) * (x 648)) + ((18 : ℚ) * (x 649)) + ((20 : ℚ) * (x 650)) + ((20 : ℚ) * (x 651)) + ((20 : ℚ) * (x 652)) + ((24 : ℚ) * (x 653)) + ((28 : ℚ) * (x 654)) + ((28 : ℚ) * (x 655)) + ((30 : ℚ) * (x 656)) + ((32 : ℚ) * (x 657)) + ((32 : ℚ) * (x 658)) + ((32 : ℚ) * (x 659)) + (x 661) + (-(x 660))) ≤ (x 2))) :
    positiveBeta0.Holds x 644 := by
  change r644.Holds x
  norm_num [r644,Row.Holds,Form.eval,one]
  linarith only [h]

theorem packedWide644 {v : Fin 4} (P : PackedInput v) (hm : v=0) (table : Fin 49→ℚ)
    (budget : P.scalar 674+((packedExteriorFold P (fun c => PositiveLedger.evenOrder c.leading) ⟨-1,0,1,0,0⟩+packedOriginalFold P (fun c => PositiveLedger.evenOrder c.leading) ⟨-1,0,1,0,0⟩ : ℤ):ℚ)+packedPoleEven P≤P.scalar 2) : positiveBeta0.Holds (packedPoint P hm table) 644 := by
  subst v
  apply semanticWide644 (packedPoint P rfl table) (Table.overlay_zero Table.positiveBeta0.tableSlot table (packedBase P rfl))
  change (((packedPoint P rfl table 674) + ((18 : ℚ) * (packedPoint P rfl table 14)) + ((20 : ℚ) * (packedPoint P rfl table 15)) + ((10 : ℚ) * (packedPoint P rfl table 16)) + ((10 : ℚ) * (packedPoint P rfl table 17)) + ((12 : ℚ) * (packedPoint P rfl table 18)) + ((12 : ℚ) * (packedPoint P rfl table 19)) + ((14 : ℚ) * (packedPoint P rfl table 20)) + ((16 : ℚ) * (packedPoint P rfl table 21)) + ((6 : ℚ) * (packedPoint P rfl table 22)) + ((8 : ℚ) * (packedPoint P rfl table 23)) + ((10 : ℚ) * (packedPoint P rfl table 24)) + ((12 : ℚ) * (packedPoint P rfl table 25)) + ((14 : ℚ) * (packedPoint P rfl table 26)) + ((4 : ℚ) * (packedPoint P rfl table 27)) + ((6 : ℚ) * (packedPoint P rfl table 28)) + ((8 : ℚ) * (packedPoint P rfl table 29)) + ((12 : ℚ) * (packedPoint P rfl table 30)) + ((2 : ℚ) * (packedPoint P rfl table 31)) + ((4 : ℚ) * (packedPoint P rfl table 32)) + ((4 : ℚ) * (packedPoint P rfl table 35)) + ((2 : ℚ) * (packedPoint P rfl table 40)) + (packedPoint P rfl table 43) + (-(packedPoint P rfl table 42)) + (packedPoint P rfl table 49) + (-(packedPoint P rfl table 48)) + (packedPoint P rfl table 55) + (-(packedPoint P rfl table 54)) + (packedPoint P rfl table 61) + (-(packedPoint P rfl table 60)) + (packedPoint P rfl table 67) + (-(packedPoint P rfl table 66)) + (packedPoint P rfl table 73) + (-(packedPoint P rfl table 72)) + (packedPoint P rfl table 79) + (-(packedPoint P rfl table 78)) + (packedPoint P rfl table 85) + (-(packedPoint P rfl table 84)) + (packedPoint P rfl table 91) + (-(packedPoint P rfl table 90)) + ((18 : ℚ) * (packedPoint P rfl table 131)) + ((14 : ℚ) * (packedPoint P rfl table 132)) + ((6 : ℚ) * (packedPoint P rfl table 133)) + ((8 : ℚ) * (packedPoint P rfl table 134)) + ((8 : ℚ) * (packedPoint P rfl table 135)) + ((10 : ℚ) * (packedPoint P rfl table 136)) + ((12 : ℚ) * (packedPoint P rfl table 137)) + ((14 : ℚ) * (packedPoint P rfl table 138)) + ((14 : ℚ) * (packedPoint P rfl table 139)) + ((4 : ℚ) * (packedPoint P rfl table 140)) + ((6 : ℚ) * (packedPoint P rfl table 141)) + ((8 : ℚ) * (packedPoint P rfl table 142)) + ((10 : ℚ) * (packedPoint P rfl table 143)) + ((10 : ℚ) * (packedPoint P rfl table 144)) + ((2 : ℚ) * (packedPoint P rfl table 145)) + ((4 : ℚ) * (packedPoint P rfl table 146)) + ((6 : ℚ) * (packedPoint P rfl table 148)) + ((2 : ℚ) * (packedPoint P rfl table 151)) + (packedPoint P rfl table 158) + (-(packedPoint P rfl table 156)) + (packedPoint P rfl table 164) + (-(packedPoint P rfl table 162)) + (packedPoint P rfl table 170) + (-(packedPoint P rfl table 168)) + (packedPoint P rfl table 176) + (-(packedPoint P rfl table 174)) + (packedPoint P rfl table 182) + (-(packedPoint P rfl table 180)) + (packedPoint P rfl table 188) + (-(packedPoint P rfl table 186)) + (packedPoint P rfl table 194) + (-(packedPoint P rfl table 192)) + (packedPoint P rfl table 200) + (-(packedPoint P rfl table 198)) + (packedPoint P rfl table 206) + (-(packedPoint P rfl table 204)) + (packedPoint P rfl table 212) + (-(packedPoint P rfl table 210)) + (packedPoint P rfl table 218) + (-(packedPoint P rfl table 216)) + (packedPoint P rfl table 224) + (-(packedPoint P rfl table 222)) + (packedPoint P rfl table 230) + (-(packedPoint P rfl table 228)) + (packedPoint P rfl table 236) + (-(packedPoint P rfl table 234)) + (packedPoint P rfl table 242) + (-(packedPoint P rfl table 240)) + (packedPoint P rfl table 248) + (-(packedPoint P rfl table 246)) + (packedPoint P rfl table 254) + (-(packedPoint P rfl table 252)) + (packedPoint P rfl table 260) + (-(packedPoint P rfl table 258)) + (packedPoint P rfl table 266) + (-(packedPoint P rfl table 264)) + (packedPoint P rfl table 272) + (-(packedPoint P rfl table 270)) + (packedPoint P rfl table 278) + (-(packedPoint P rfl table 276)) + ((20 : ℚ) * (packedPoint P rfl table 308)) + ((18 : ℚ) * (packedPoint P rfl table 309)) + ((18 : ℚ) * (packedPoint P rfl table 310)) + ((20 : ℚ) * (packedPoint P rfl table 311)) + ((8 : ℚ) * (packedPoint P rfl table 312)) + ((10 : ℚ) * (packedPoint P rfl table 313)) + ((10 : ℚ) * (packedPoint P rfl table 314)) + ((12 : ℚ) * (packedPoint P rfl table 315)) + ((14 : ℚ) * (packedPoint P rfl table 316)) + ((14 : ℚ) * (packedPoint P rfl table 317)) + ((16 : ℚ) * (packedPoint P rfl table 318)) + ((6 : ℚ) * (packedPoint P rfl table 319)) + ((6 : ℚ) * (packedPoint P rfl table 320)) + ((8 : ℚ) * (packedPoint P rfl table 321)) + ((10 : ℚ) * (packedPoint P rfl table 322)) + ((12 : ℚ) * (packedPoint P rfl table 323)) + ((4 : ℚ) * (packedPoint P rfl table 324)) + ((6 : ℚ) * (packedPoint P rfl table 325)) + ((8 : ℚ) * (packedPoint P rfl table 326)) + ((8 : ℚ) * (packedPoint P rfl table 328)) + ((4 : ℚ) * (packedPoint P rfl table 331)) + (packedPoint P rfl table 337) + (-(packedPoint P rfl table 335)) + (packedPoint P rfl table 343) + (-(packedPoint P rfl table 341)) + (packedPoint P rfl table 349) + (-(packedPoint P rfl table 347)) + (packedPoint P rfl table 355) + (-(packedPoint P rfl table 353)) + (packedPoint P rfl table 361) + (-(packedPoint P rfl table 359)) + (packedPoint P rfl table 367) + (-(packedPoint P rfl table 365)) + (packedPoint P rfl table 373) + (-(packedPoint P rfl table 371)) + (packedPoint P rfl table 379) + (-(packedPoint P rfl table 377)) + (packedPoint P rfl table 385) + (-(packedPoint P rfl table 383)) + (packedPoint P rfl table 391) + (-(packedPoint P rfl table 389)) + (packedPoint P rfl table 397) + (-(packedPoint P rfl table 395)) + (packedPoint P rfl table 403) + (-(packedPoint P rfl table 401)) + (packedPoint P rfl table 409) + (-(packedPoint P rfl table 407)) + (packedPoint P rfl table 415) + (-(packedPoint P rfl table 413)) + (packedPoint P rfl table 421) + (-(packedPoint P rfl table 419)) + (packedPoint P rfl table 427) + (-(packedPoint P rfl table 425)) + (packedPoint P rfl table 433) + (-(packedPoint P rfl table 431)) + (packedPoint P rfl table 439) + (-(packedPoint P rfl table 437)) + (packedPoint P rfl table 445) + (-(packedPoint P rfl table 443)) + (packedPoint P rfl table 451) + (-(packedPoint P rfl table 449)) + (packedPoint P rfl table 457) + (-(packedPoint P rfl table 455)) + ((20 : ℚ) * (packedPoint P rfl table 489)) + ((16 : ℚ) * (packedPoint P rfl table 490)) + ((8 : ℚ) * (packedPoint P rfl table 491)) + ((8 : ℚ) * (packedPoint P rfl table 492)) + ((10 : ℚ) * (packedPoint P rfl table 493)) + ((12 : ℚ) * (packedPoint P rfl table 494)) + ((14 : ℚ) * (packedPoint P rfl table 495)) + ((14 : ℚ) * (packedPoint P rfl table 496)) + ((16 : ℚ) * (packedPoint P rfl table 497)) + ((6 : ℚ) * (packedPoint P rfl table 498)) + ((6 : ℚ) * (packedPoint P rfl table 499)) + ((8 : ℚ) * (packedPoint P rfl table 500)) + ((10 : ℚ) * (packedPoint P rfl table 501)) + ((12 : ℚ) * (packedPoint P rfl table 502)) + ((4 : ℚ) * (packedPoint P rfl table 503)) + ((6 : ℚ) * (packedPoint P rfl table 504)) + ((8 : ℚ) * (packedPoint P rfl table 506)) + ((4 : ℚ) * (packedPoint P rfl table 509)) + (packedPoint P rfl table 515) + (-(packedPoint P rfl table 513)) + (packedPoint P rfl table 521) + (-(packedPoint P rfl table 519)) + (packedPoint P rfl table 527) + (-(packedPoint P rfl table 525)) + (packedPoint P rfl table 533) + (-(packedPoint P rfl table 531)) + (packedPoint P rfl table 539) + (-(packedPoint P rfl table 537)) + (packedPoint P rfl table 545) + (-(packedPoint P rfl table 543)) + (packedPoint P rfl table 551) + (-(packedPoint P rfl table 549)) + (packedPoint P rfl table 557) + (-(packedPoint P rfl table 555)) + (packedPoint P rfl table 563) + (-(packedPoint P rfl table 561)) + (packedPoint P rfl table 569) + (-(packedPoint P rfl table 567)) + (packedPoint P rfl table 575) + (-(packedPoint P rfl table 573)) + (packedPoint P rfl table 581) + (-(packedPoint P rfl table 579)) + (packedPoint P rfl table 587) + (-(packedPoint P rfl table 585)) + (packedPoint P rfl table 593) + (-(packedPoint P rfl table 591)) + (packedPoint P rfl table 599) + (-(packedPoint P rfl table 597)) + (packedPoint P rfl table 605) + (-(packedPoint P rfl table 603)) + (packedPoint P rfl table 611) + (-(packedPoint P rfl table 609)) + (packedPoint P rfl table 617) + (-(packedPoint P rfl table 615)) + (packedPoint P rfl table 623) + (-(packedPoint P rfl table 621)) + (packedPoint P rfl table 629) + (-(packedPoint P rfl table 627)) + (packedPoint P rfl table 635) + (-(packedPoint P rfl table 633)) + ((2 : ℚ) * (packedPoint P rfl table 95)) + ((4 : ℚ) * (packedPoint P rfl table 96)) + ((2 : ℚ) * (packedPoint P rfl table 97)) + ((6 : ℚ) * (packedPoint P rfl table 98)) + ((6 : ℚ) * (packedPoint P rfl table 99)) + ((6 : ℚ) * (packedPoint P rfl table 100)) + ((8 : ℚ) * (packedPoint P rfl table 101)) + ((10 : ℚ) * (packedPoint P rfl table 102)) + ((8 : ℚ) * (packedPoint P rfl table 103)) + ((12 : ℚ) * (packedPoint P rfl table 104)) + ((10 : ℚ) * (packedPoint P rfl table 105)) + ((14 : ℚ) * (packedPoint P rfl table 106)) + ((16 : ℚ) * (packedPoint P rfl table 107)) + ((14 : ℚ) * (packedPoint P rfl table 108)) + ((18 : ℚ) * (packedPoint P rfl table 109)) + ((16 : ℚ) * (packedPoint P rfl table 110)) + ((20 : ℚ) * (packedPoint P rfl table 111)) + ((20 : ℚ) * (packedPoint P rfl table 112)) + ((20 : ℚ) * (packedPoint P rfl table 113)) + ((24 : ℚ) * (packedPoint P rfl table 114)) + ((22 : ℚ) * (packedPoint P rfl table 115)) + ((26 : ℚ) * (packedPoint P rfl table 116)) + ((26 : ℚ) * (packedPoint P rfl table 117)) + ((26 : ℚ) * (packedPoint P rfl table 118)) + ((28 : ℚ) * (packedPoint P rfl table 119)) + ((30 : ℚ) * (packedPoint P rfl table 120)) + ((28 : ℚ) * (packedPoint P rfl table 121)) + ((32 : ℚ) * (packedPoint P rfl table 122)) + ((30 : ℚ) * (packedPoint P rfl table 123)) + ((34 : ℚ) * (packedPoint P rfl table 124)) + ((36 : ℚ) * (packedPoint P rfl table 125)) + ((34 : ℚ) * (packedPoint P rfl table 126)) + (packedPoint P rfl table 127) + (-(packedPoint P rfl table 130)) + ((4 : ℚ) * (packedPoint P rfl table 282)) + ((6 : ℚ) * (packedPoint P rfl table 283)) + ((8 : ℚ) * (packedPoint P rfl table 284)) + ((10 : ℚ) * (packedPoint P rfl table 285)) + ((10 : ℚ) * (packedPoint P rfl table 286)) + ((12 : ℚ) * (packedPoint P rfl table 287)) + ((12 : ℚ) * (packedPoint P rfl table 288)) + ((14 : ℚ) * (packedPoint P rfl table 289)) + ((16 : ℚ) * (packedPoint P rfl table 290)) + ((18 : ℚ) * (packedPoint P rfl table 291)) + ((18 : ℚ) * (packedPoint P rfl table 292)) + ((20 : ℚ) * (packedPoint P rfl table 293)) + ((20 : ℚ) * (packedPoint P rfl table 294)) + ((24 : ℚ) * (packedPoint P rfl table 295)) + ((26 : ℚ) * (packedPoint P rfl table 296)) + ((28 : ℚ) * (packedPoint P rfl table 297)) + ((30 : ℚ) * (packedPoint P rfl table 298)) + ((30 : ℚ) * (packedPoint P rfl table 299)) + ((32 : ℚ) * (packedPoint P rfl table 300)) + ((32 : ℚ) * (packedPoint P rfl table 301)) + ((34 : ℚ) * (packedPoint P rfl table 302)) + ((36 : ℚ) * (packedPoint P rfl table 303)) + (packedPoint P rfl table 305) + (-(packedPoint P rfl table 304)) + ((2 : ℚ) * (packedPoint P rfl table 461)) + ((2 : ℚ) * (packedPoint P rfl table 462)) + ((4 : ℚ) * (packedPoint P rfl table 463)) + ((8 : ℚ) * (packedPoint P rfl table 464)) + ((8 : ℚ) * (packedPoint P rfl table 465)) + ((10 : ℚ) * (packedPoint P rfl table 466)) + ((12 : ℚ) * (packedPoint P rfl table 467)) + ((12 : ℚ) * (packedPoint P rfl table 468)) + ((12 : ℚ) * (packedPoint P rfl table 469)) + ((16 : ℚ) * (packedPoint P rfl table 470)) + ((16 : ℚ) * (packedPoint P rfl table 471)) + ((20 : ℚ) * (packedPoint P rfl table 472)) + ((20 : ℚ) * (packedPoint P rfl table 473)) + ((22 : ℚ) * (packedPoint P rfl table 474)) + ((24 : ℚ) * (packedPoint P rfl table 475)) + ((24 : ℚ) * (packedPoint P rfl table 476)) + ((24 : ℚ) * (packedPoint P rfl table 477)) + ((28 : ℚ) * (packedPoint P rfl table 478)) + ((28 : ℚ) * (packedPoint P rfl table 479)) + ((30 : ℚ) * (packedPoint P rfl table 480)) + ((32 : ℚ) * (packedPoint P rfl table 481)) + ((32 : ℚ) * (packedPoint P rfl table 482)) + ((32 : ℚ) * (packedPoint P rfl table 483)) + (packedPoint P rfl table 485) + (-(packedPoint P rfl table 484)) + ((4 : ℚ) * (packedPoint P rfl table 640)) + ((8 : ℚ) * (packedPoint P rfl table 641)) + ((8 : ℚ) * (packedPoint P rfl table 642)) + ((10 : ℚ) * (packedPoint P rfl table 643)) + ((12 : ℚ) * (packedPoint P rfl table 644)) + ((12 : ℚ) * (packedPoint P rfl table 645)) + ((12 : ℚ) * (packedPoint P rfl table 646)) + ((16 : ℚ) * (packedPoint P rfl table 647)) + ((16 : ℚ) * (packedPoint P rfl table 648)) + ((18 : ℚ) * (packedPoint P rfl table 649)) + ((20 : ℚ) * (packedPoint P rfl table 650)) + ((20 : ℚ) * (packedPoint P rfl table 651)) + ((20 : ℚ) * (packedPoint P rfl table 652)) + ((24 : ℚ) * (packedPoint P rfl table 653)) + ((28 : ℚ) * (packedPoint P rfl table 654)) + ((28 : ℚ) * (packedPoint P rfl table 655)) + ((30 : ℚ) * (packedPoint P rfl table 656)) + ((32 : ℚ) * (packedPoint P rfl table 657)) + ((32 : ℚ) * (packedPoint P rfl table 658)) + ((32 : ℚ) * (packedPoint P rfl table 659)) + (packedPoint P rfl table 661) + (-(packedPoint P rfl table 660))) ≤ (packedPoint P rfl table 2))
  have at489 : packedPoint P rfl table 489=(P.nodeColumn .B ⟨0,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=489 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (489:ℕ)≠0),dite_eq_right none]
    rfl
  have at490 : packedPoint P rfl table 490=(P.nodeColumn .B ⟨1,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=490 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (490:ℕ)≠0),dite_eq_right none]
    rfl
  have at499 : packedPoint P rfl table 499=(P.nodeColumn .B ⟨10,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=499 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (499:ℕ)≠0),dite_eq_right none]
    rfl
  have at500 : packedPoint P rfl table 500=(P.nodeColumn .B ⟨11,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=500 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (500:ℕ)≠0),dite_eq_right none]
    rfl
  have at501 : packedPoint P rfl table 501=(P.nodeColumn .B ⟨12,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=501 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (501:ℕ)≠0),dite_eq_right none]
    rfl
  have at502 : packedPoint P rfl table 502=(P.nodeColumn .B ⟨13,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=502 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (502:ℕ)≠0),dite_eq_right none]
    rfl
  have at503 : packedPoint P rfl table 503=(P.nodeColumn .B ⟨14,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=503 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (503:ℕ)≠0),dite_eq_right none]
    rfl
  have at504 : packedPoint P rfl table 504=(P.nodeColumn .B ⟨15,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=504 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (504:ℕ)≠0),dite_eq_right none]
    rfl
  have at506 : packedPoint P rfl table 506=(P.nodeColumn .B ⟨17,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=506 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (506:ℕ)≠0),dite_eq_right none]
    rfl
  have at491 : packedPoint P rfl table 491=(P.nodeColumn .B ⟨2,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=491 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (491:ℕ)≠0),dite_eq_right none]
    rfl
  have at509 : packedPoint P rfl table 509=(P.nodeColumn .B ⟨20,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=509 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (509:ℕ)≠0),dite_eq_right none]
    rfl
  have at492 : packedPoint P rfl table 492=(P.nodeColumn .B ⟨3,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=492 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (492:ℕ)≠0),dite_eq_right none]
    rfl
  have at493 : packedPoint P rfl table 493=(P.nodeColumn .B ⟨4,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=493 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (493:ℕ)≠0),dite_eq_right none]
    rfl
  have at494 : packedPoint P rfl table 494=(P.nodeColumn .B ⟨5,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=494 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (494:ℕ)≠0),dite_eq_right none]
    rfl
  have at495 : packedPoint P rfl table 495=(P.nodeColumn .B ⟨6,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=495 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (495:ℕ)≠0),dite_eq_right none]
    rfl
  have at496 : packedPoint P rfl table 496=(P.nodeColumn .B ⟨7,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=496 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (496:ℕ)≠0),dite_eq_right none]
    rfl
  have at497 : packedPoint P rfl table 497=(P.nodeColumn .B ⟨8,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=497 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (497:ℕ)≠0),dite_eq_right none]
    rfl
  have at498 : packedPoint P rfl table 498=(P.nodeColumn .B ⟨9,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=498 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (498:ℕ)≠0),dite_eq_right none]
    rfl
  have at131 : packedPoint P rfl table 131=(P.nodeColumn .H ⟨0,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=131 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (131:ℕ)≠0),dite_eq_right none]
    rfl
  have at132 : packedPoint P rfl table 132=(P.nodeColumn .H ⟨1,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=132 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (132:ℕ)≠0),dite_eq_right none]
    rfl
  have at141 : packedPoint P rfl table 141=(P.nodeColumn .H ⟨10,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=141 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (141:ℕ)≠0),dite_eq_right none]
    rfl
  have at142 : packedPoint P rfl table 142=(P.nodeColumn .H ⟨11,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=142 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (142:ℕ)≠0),dite_eq_right none]
    rfl
  have at143 : packedPoint P rfl table 143=(P.nodeColumn .H ⟨12,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=143 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (143:ℕ)≠0),dite_eq_right none]
    rfl
  have at144 : packedPoint P rfl table 144=(P.nodeColumn .H ⟨13,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=144 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (144:ℕ)≠0),dite_eq_right none]
    rfl
  have at145 : packedPoint P rfl table 145=(P.nodeColumn .H ⟨14,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=145 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (145:ℕ)≠0),dite_eq_right none]
    rfl
  have at146 : packedPoint P rfl table 146=(P.nodeColumn .H ⟨15,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=146 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (146:ℕ)≠0),dite_eq_right none]
    rfl
  have at148 : packedPoint P rfl table 148=(P.nodeColumn .H ⟨17,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=148 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (148:ℕ)≠0),dite_eq_right none]
    rfl
  have at133 : packedPoint P rfl table 133=(P.nodeColumn .H ⟨2,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=133 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (133:ℕ)≠0),dite_eq_right none]
    rfl
  have at151 : packedPoint P rfl table 151=(P.nodeColumn .H ⟨20,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=151 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (151:ℕ)≠0),dite_eq_right none]
    rfl
  have at134 : packedPoint P rfl table 134=(P.nodeColumn .H ⟨3,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=134 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (134:ℕ)≠0),dite_eq_right none]
    rfl
  have at135 : packedPoint P rfl table 135=(P.nodeColumn .H ⟨4,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=135 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (135:ℕ)≠0),dite_eq_right none]
    rfl
  have at136 : packedPoint P rfl table 136=(P.nodeColumn .H ⟨5,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=136 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (136:ℕ)≠0),dite_eq_right none]
    rfl
  have at137 : packedPoint P rfl table 137=(P.nodeColumn .H ⟨6,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=137 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (137:ℕ)≠0),dite_eq_right none]
    rfl
  have at138 : packedPoint P rfl table 138=(P.nodeColumn .H ⟨7,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=138 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (138:ℕ)≠0),dite_eq_right none]
    rfl
  have at139 : packedPoint P rfl table 139=(P.nodeColumn .H ⟨8,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=139 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (139:ℕ)≠0),dite_eq_right none]
    rfl
  have at140 : packedPoint P rfl table 140=(P.nodeColumn .H ⟨9,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=140 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (140:ℕ)≠0),dite_eq_right none]
    rfl
  have at308 : packedPoint P rfl table 308=(P.nodeColumn .T ⟨0,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=308 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (308:ℕ)≠0),dite_eq_right none]
    rfl
  have at309 : packedPoint P rfl table 309=(P.nodeColumn .T ⟨1,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=309 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (309:ℕ)≠0),dite_eq_right none]
    rfl
  have at318 : packedPoint P rfl table 318=(P.nodeColumn .T ⟨10,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=318 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (318:ℕ)≠0),dite_eq_right none]
    rfl
  have at319 : packedPoint P rfl table 319=(P.nodeColumn .T ⟨11,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=319 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (319:ℕ)≠0),dite_eq_right none]
    rfl
  have at320 : packedPoint P rfl table 320=(P.nodeColumn .T ⟨12,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=320 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (320:ℕ)≠0),dite_eq_right none]
    rfl
  have at321 : packedPoint P rfl table 321=(P.nodeColumn .T ⟨13,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=321 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (321:ℕ)≠0),dite_eq_right none]
    rfl
  have at322 : packedPoint P rfl table 322=(P.nodeColumn .T ⟨14,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=322 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (322:ℕ)≠0),dite_eq_right none]
    rfl
  have at323 : packedPoint P rfl table 323=(P.nodeColumn .T ⟨15,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=323 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (323:ℕ)≠0),dite_eq_right none]
    rfl
  have at324 : packedPoint P rfl table 324=(P.nodeColumn .T ⟨16,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=324 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (324:ℕ)≠0),dite_eq_right none]
    rfl
  have at325 : packedPoint P rfl table 325=(P.nodeColumn .T ⟨17,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=325 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (325:ℕ)≠0),dite_eq_right none]
    rfl
  have at326 : packedPoint P rfl table 326=(P.nodeColumn .T ⟨18,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=326 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (326:ℕ)≠0),dite_eq_right none]
    rfl
  have at310 : packedPoint P rfl table 310=(P.nodeColumn .T ⟨2,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=310 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (310:ℕ)≠0),dite_eq_right none]
    rfl
  have at328 : packedPoint P rfl table 328=(P.nodeColumn .T ⟨20,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=328 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (328:ℕ)≠0),dite_eq_right none]
    rfl
  have at331 : packedPoint P rfl table 331=(P.nodeColumn .T ⟨23,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=331 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (331:ℕ)≠0),dite_eq_right none]
    rfl
  have at311 : packedPoint P rfl table 311=(P.nodeColumn .T ⟨3,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=311 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (311:ℕ)≠0),dite_eq_right none]
    rfl
  have at312 : packedPoint P rfl table 312=(P.nodeColumn .T ⟨4,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=312 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (312:ℕ)≠0),dite_eq_right none]
    rfl
  have at313 : packedPoint P rfl table 313=(P.nodeColumn .T ⟨5,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=313 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (313:ℕ)≠0),dite_eq_right none]
    rfl
  have at314 : packedPoint P rfl table 314=(P.nodeColumn .T ⟨6,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=314 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (314:ℕ)≠0),dite_eq_right none]
    rfl
  have at315 : packedPoint P rfl table 315=(P.nodeColumn .T ⟨7,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=315 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (315:ℕ)≠0),dite_eq_right none]
    rfl
  have at316 : packedPoint P rfl table 316=(P.nodeColumn .T ⟨8,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=316 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (316:ℕ)≠0),dite_eq_right none]
    rfl
  have at317 : packedPoint P rfl table 317=(P.nodeColumn .T ⟨9,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=317 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (317:ℕ)≠0),dite_eq_right none]
    rfl
  have at640 : packedPoint P rfl table 640=(P.nodePole (nodePaletteIndex 46) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=640 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (640:ℕ)≠0),dite_eq_right none]
    rfl
  have at649 : packedPoint P rfl table 649=(P.nodePole (nodePaletteIndex 55) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=649 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (649:ℕ)≠0),dite_eq_right none]
    rfl
  have at650 : packedPoint P rfl table 650=(P.nodePole (nodePaletteIndex 56) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=650 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (650:ℕ)≠0),dite_eq_right none]
    rfl
  have at651 : packedPoint P rfl table 651=(P.nodePole (nodePaletteIndex 57) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=651 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (651:ℕ)≠0),dite_eq_right none]
    rfl
  have at652 : packedPoint P rfl table 652=(P.nodePole (nodePaletteIndex 58) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=652 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (652:ℕ)≠0),dite_eq_right none]
    rfl
  have at653 : packedPoint P rfl table 653=(P.nodePole (nodePaletteIndex 59) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=653 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (653:ℕ)≠0),dite_eq_right none]
    rfl
  have at654 : packedPoint P rfl table 654=(P.nodePole (nodePaletteIndex 60) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=654 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (654:ℕ)≠0),dite_eq_right none]
    rfl
  have at655 : packedPoint P rfl table 655=(P.nodePole (nodePaletteIndex 61) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=655 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (655:ℕ)≠0),dite_eq_right none]
    rfl
  have at656 : packedPoint P rfl table 656=(P.nodePole (nodePaletteIndex 62) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=656 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (656:ℕ)≠0),dite_eq_right none]
    rfl
  have at657 : packedPoint P rfl table 657=(P.nodePole (nodePaletteIndex 63) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=657 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (657:ℕ)≠0),dite_eq_right none]
    rfl
  have at658 : packedPoint P rfl table 658=(P.nodePole (nodePaletteIndex 64) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=658 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (658:ℕ)≠0),dite_eq_right none]
    rfl
  have at641 : packedPoint P rfl table 641=(P.nodePole (nodePaletteIndex 47) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=641 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (641:ℕ)≠0),dite_eq_right none]
    rfl
  have at659 : packedPoint P rfl table 659=(P.nodePole (nodePaletteIndex 65) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=659 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (659:ℕ)≠0),dite_eq_right none]
    rfl
  have at642 : packedPoint P rfl table 642=(P.nodePole (nodePaletteIndex 48) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=642 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (642:ℕ)≠0),dite_eq_right none]
    rfl
  have at643 : packedPoint P rfl table 643=(P.nodePole (nodePaletteIndex 49) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=643 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (643:ℕ)≠0),dite_eq_right none]
    rfl
  have at644 : packedPoint P rfl table 644=(P.nodePole (nodePaletteIndex 50) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=644 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (644:ℕ)≠0),dite_eq_right none]
    rfl
  have at645 : packedPoint P rfl table 645=(P.nodePole (nodePaletteIndex 51) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=645 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (645:ℕ)≠0),dite_eq_right none]
    rfl
  have at646 : packedPoint P rfl table 646=(P.nodePole (nodePaletteIndex 52) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=646 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (646:ℕ)≠0),dite_eq_right none]
    rfl
  have at647 : packedPoint P rfl table 647=(P.nodePole (nodePaletteIndex 53) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=647 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (647:ℕ)≠0),dite_eq_right none]
    rfl
  have at648 : packedPoint P rfl table 648=(P.nodePole (nodePaletteIndex 54) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=648 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (648:ℕ)≠0),dite_eq_right none]
    rfl
  have at282 : packedPoint P rfl table 282=(P.nodePole (nodePaletteIndex 0) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=282 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (282:ℕ)≠0),dite_eq_right none]
    rfl
  have at283 : packedPoint P rfl table 283=(P.nodePole (nodePaletteIndex 1) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=283 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (283:ℕ)≠0),dite_eq_right none]
    rfl
  have at292 : packedPoint P rfl table 292=(P.nodePole (nodePaletteIndex 10) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=292 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (292:ℕ)≠0),dite_eq_right none]
    rfl
  have at293 : packedPoint P rfl table 293=(P.nodePole (nodePaletteIndex 11) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=293 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (293:ℕ)≠0),dite_eq_right none]
    rfl
  have at294 : packedPoint P rfl table 294=(P.nodePole (nodePaletteIndex 12) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=294 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (294:ℕ)≠0),dite_eq_right none]
    rfl
  have at295 : packedPoint P rfl table 295=(P.nodePole (nodePaletteIndex 13) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=295 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (295:ℕ)≠0),dite_eq_right none]
    rfl
  have at296 : packedPoint P rfl table 296=(P.nodePole (nodePaletteIndex 14) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=296 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (296:ℕ)≠0),dite_eq_right none]
    rfl
  have at297 : packedPoint P rfl table 297=(P.nodePole (nodePaletteIndex 15) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=297 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (297:ℕ)≠0),dite_eq_right none]
    rfl
  have at298 : packedPoint P rfl table 298=(P.nodePole (nodePaletteIndex 16) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=298 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (298:ℕ)≠0),dite_eq_right none]
    rfl
  have at299 : packedPoint P rfl table 299=(P.nodePole (nodePaletteIndex 17) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=299 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (299:ℕ)≠0),dite_eq_right none]
    rfl
  have at300 : packedPoint P rfl table 300=(P.nodePole (nodePaletteIndex 18) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=300 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (300:ℕ)≠0),dite_eq_right none]
    rfl
  have at301 : packedPoint P rfl table 301=(P.nodePole (nodePaletteIndex 19) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=301 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (301:ℕ)≠0),dite_eq_right none]
    rfl
  have at284 : packedPoint P rfl table 284=(P.nodePole (nodePaletteIndex 2) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=284 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (284:ℕ)≠0),dite_eq_right none]
    rfl
  have at302 : packedPoint P rfl table 302=(P.nodePole (nodePaletteIndex 20) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=302 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (302:ℕ)≠0),dite_eq_right none]
    rfl
  have at303 : packedPoint P rfl table 303=(P.nodePole (nodePaletteIndex 21) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=303 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (303:ℕ)≠0),dite_eq_right none]
    rfl
  have at285 : packedPoint P rfl table 285=(P.nodePole (nodePaletteIndex 3) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=285 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (285:ℕ)≠0),dite_eq_right none]
    rfl
  have at286 : packedPoint P rfl table 286=(P.nodePole (nodePaletteIndex 4) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=286 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (286:ℕ)≠0),dite_eq_right none]
    rfl
  have at287 : packedPoint P rfl table 287=(P.nodePole (nodePaletteIndex 5) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=287 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (287:ℕ)≠0),dite_eq_right none]
    rfl
  have at288 : packedPoint P rfl table 288=(P.nodePole (nodePaletteIndex 6) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=288 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (288:ℕ)≠0),dite_eq_right none]
    rfl
  have at289 : packedPoint P rfl table 289=(P.nodePole (nodePaletteIndex 7) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=289 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (289:ℕ)≠0),dite_eq_right none]
    rfl
  have at290 : packedPoint P rfl table 290=(P.nodePole (nodePaletteIndex 8) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=290 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (290:ℕ)≠0),dite_eq_right none]
    rfl
  have at291 : packedPoint P rfl table 291=(P.nodePole (nodePaletteIndex 9) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=291 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (291:ℕ)≠0),dite_eq_right none]
    rfl
  have at461 : packedPoint P rfl table 461=(P.nodePole (nodePaletteIndex 22) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=461 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (461:ℕ)≠0),dite_eq_right none]
    rfl
  have at462 : packedPoint P rfl table 462=(P.nodePole (nodePaletteIndex 23) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=462 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (462:ℕ)≠0),dite_eq_right none]
    rfl
  have at471 : packedPoint P rfl table 471=(P.nodePole (nodePaletteIndex 32) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=471 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (471:ℕ)≠0),dite_eq_right none]
    rfl
  have at472 : packedPoint P rfl table 472=(P.nodePole (nodePaletteIndex 33) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=472 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (472:ℕ)≠0),dite_eq_right none]
    rfl
  have at473 : packedPoint P rfl table 473=(P.nodePole (nodePaletteIndex 34) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=473 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (473:ℕ)≠0),dite_eq_right none]
    rfl
  have at474 : packedPoint P rfl table 474=(P.nodePole (nodePaletteIndex 35) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=474 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (474:ℕ)≠0),dite_eq_right none]
    rfl
  have at475 : packedPoint P rfl table 475=(P.nodePole (nodePaletteIndex 36) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=475 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (475:ℕ)≠0),dite_eq_right none]
    rfl
  have at476 : packedPoint P rfl table 476=(P.nodePole (nodePaletteIndex 37) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=476 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (476:ℕ)≠0),dite_eq_right none]
    rfl
  have at477 : packedPoint P rfl table 477=(P.nodePole (nodePaletteIndex 38) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=477 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (477:ℕ)≠0),dite_eq_right none]
    rfl
  have at478 : packedPoint P rfl table 478=(P.nodePole (nodePaletteIndex 39) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=478 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (478:ℕ)≠0),dite_eq_right none]
    rfl
  have at479 : packedPoint P rfl table 479=(P.nodePole (nodePaletteIndex 40) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=479 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (479:ℕ)≠0),dite_eq_right none]
    rfl
  have at480 : packedPoint P rfl table 480=(P.nodePole (nodePaletteIndex 41) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=480 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (480:ℕ)≠0),dite_eq_right none]
    rfl
  have at463 : packedPoint P rfl table 463=(P.nodePole (nodePaletteIndex 24) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=463 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (463:ℕ)≠0),dite_eq_right none]
    rfl
  have at481 : packedPoint P rfl table 481=(P.nodePole (nodePaletteIndex 42) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=481 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (481:ℕ)≠0),dite_eq_right none]
    rfl
  have at482 : packedPoint P rfl table 482=(P.nodePole (nodePaletteIndex 43) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=482 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (482:ℕ)≠0),dite_eq_right none]
    rfl
  have at483 : packedPoint P rfl table 483=(P.nodePole (nodePaletteIndex 44) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=483 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (483:ℕ)≠0),dite_eq_right none]
    rfl
  have at464 : packedPoint P rfl table 464=(P.nodePole (nodePaletteIndex 25) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=464 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (464:ℕ)≠0),dite_eq_right none]
    rfl
  have at465 : packedPoint P rfl table 465=(P.nodePole (nodePaletteIndex 26) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=465 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (465:ℕ)≠0),dite_eq_right none]
    rfl
  have at466 : packedPoint P rfl table 466=(P.nodePole (nodePaletteIndex 27) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=466 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (466:ℕ)≠0),dite_eq_right none]
    rfl
  have at467 : packedPoint P rfl table 467=(P.nodePole (nodePaletteIndex 28) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=467 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (467:ℕ)≠0),dite_eq_right none]
    rfl
  have at468 : packedPoint P rfl table 468=(P.nodePole (nodePaletteIndex 29) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=468 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (468:ℕ)≠0),dite_eq_right none]
    rfl
  have at469 : packedPoint P rfl table 469=(P.nodePole (nodePaletteIndex 30) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=469 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (469:ℕ)≠0),dite_eq_right none]
    rfl
  have at470 : packedPoint P rfl table 470=(P.nodePole (nodePaletteIndex 31) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=470 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (470:ℕ)≠0),dite_eq_right none]
    rfl
  have at2 : packedPoint P rfl table 2=P.scalar 2 := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=2 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (2:ℕ)≠0),dite_eq_right none]
    rfl
  have at14 : packedPoint P rfl table 14=(P.extColumn ⟨0,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=14 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (14:ℕ)≠0),dite_eq_right none]
    rfl
  have at15 : packedPoint P rfl table 15=(P.extColumn ⟨1,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=15 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (15:ℕ)≠0),dite_eq_right none]
    rfl
  have at24 : packedPoint P rfl table 24=(P.extColumn ⟨10,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=24 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (24:ℕ)≠0),dite_eq_right none]
    rfl
  have at25 : packedPoint P rfl table 25=(P.extColumn ⟨11,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=25 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (25:ℕ)≠0),dite_eq_right none]
    rfl
  have at26 : packedPoint P rfl table 26=(P.extColumn ⟨12,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=26 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (26:ℕ)≠0),dite_eq_right none]
    rfl
  have at27 : packedPoint P rfl table 27=(P.extColumn ⟨13,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=27 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (27:ℕ)≠0),dite_eq_right none]
    rfl
  have at28 : packedPoint P rfl table 28=(P.extColumn ⟨14,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=28 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (28:ℕ)≠0),dite_eq_right none]
    rfl
  have at29 : packedPoint P rfl table 29=(P.extColumn ⟨15,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=29 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (29:ℕ)≠0),dite_eq_right none]
    rfl
  have at30 : packedPoint P rfl table 30=(P.extColumn ⟨16,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=30 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (30:ℕ)≠0),dite_eq_right none]
    rfl
  have at31 : packedPoint P rfl table 31=(P.extColumn ⟨17,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=31 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (31:ℕ)≠0),dite_eq_right none]
    rfl
  have at32 : packedPoint P rfl table 32=(P.extColumn ⟨18,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=32 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (32:ℕ)≠0),dite_eq_right none]
    rfl
  have at16 : packedPoint P rfl table 16=(P.extColumn ⟨2,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=16 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (16:ℕ)≠0),dite_eq_right none]
    rfl
  have at35 : packedPoint P rfl table 35=(P.extColumn ⟨21,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=35 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (35:ℕ)≠0),dite_eq_right none]
    rfl
  have at40 : packedPoint P rfl table 40=(P.extColumn ⟨26,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=40 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (40:ℕ)≠0),dite_eq_right none]
    rfl
  have at17 : packedPoint P rfl table 17=(P.extColumn ⟨3,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=17 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (17:ℕ)≠0),dite_eq_right none]
    rfl
  have at18 : packedPoint P rfl table 18=(P.extColumn ⟨4,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=18 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (18:ℕ)≠0),dite_eq_right none]
    rfl
  have at19 : packedPoint P rfl table 19=(P.extColumn ⟨5,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=19 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (19:ℕ)≠0),dite_eq_right none]
    rfl
  have at20 : packedPoint P rfl table 20=(P.extColumn ⟨6,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=20 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (20:ℕ)≠0),dite_eq_right none]
    rfl
  have at21 : packedPoint P rfl table 21=(P.extColumn ⟨7,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=21 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (21:ℕ)≠0),dite_eq_right none]
    rfl
  have at22 : packedPoint P rfl table 22=(P.extColumn ⟨8,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=22 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (22:ℕ)≠0),dite_eq_right none]
    rfl
  have at23 : packedPoint P rfl table 23=(P.extColumn ⟨9,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=23 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (23:ℕ)≠0),dite_eq_right none]
    rfl
  have at660 : packedPoint P rfl table 660=((P.originalBig 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=660 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (660:ℕ)≠0),dite_eq_right none]
    rfl
  have at304 : packedPoint P rfl table 304=((P.originalBig 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=304 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (304:ℕ)≠0),dite_eq_right none]
    rfl
  have at484 : packedPoint P rfl table 484=((P.originalBig 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=484 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (484:ℕ)≠0),dite_eq_right none]
    rfl
  have at543 : packedPoint P rfl table 543=((P.originalBucket .largeOrder 2 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=543 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (543:ℕ)≠0),dite_eq_right none]
    rfl
  have at537 : packedPoint P rfl table 537=((P.originalBucket .highPole 2 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=537 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (537:ℕ)≠0),dite_eq_right none]
    rfl
  have at531 : packedPoint P rfl table 531=((P.originalBucket .remainder 2 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=531 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (531:ℕ)≠0),dite_eq_right none]
    rfl
  have at561 : packedPoint P rfl table 561=((P.originalBucket .largeOrder 2 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=561 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (561:ℕ)≠0),dite_eq_right none]
    rfl
  have at555 : packedPoint P rfl table 555=((P.originalBucket .highPole 2 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=555 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (555:ℕ)≠0),dite_eq_right none]
    rfl
  have at549 : packedPoint P rfl table 549=((P.originalBucket .remainder 2 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=549 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (549:ℕ)≠0),dite_eq_right none]
    rfl
  have at579 : packedPoint P rfl table 579=((P.originalBucket .largeOrder 2 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=579 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (579:ℕ)≠0),dite_eq_right none]
    rfl
  have at573 : packedPoint P rfl table 573=((P.originalBucket .highPole 2 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=573 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (573:ℕ)≠0),dite_eq_right none]
    rfl
  have at567 : packedPoint P rfl table 567=((P.originalBucket .remainder 2 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=567 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (567:ℕ)≠0),dite_eq_right none]
    rfl
  have at597 : packedPoint P rfl table 597=((P.originalBucket .largeOrder 2 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=597 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (597:ℕ)≠0),dite_eq_right none]
    rfl
  have at591 : packedPoint P rfl table 591=((P.originalBucket .highPole 2 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=591 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (591:ℕ)≠0),dite_eq_right none]
    rfl
  have at585 : packedPoint P rfl table 585=((P.originalBucket .remainder 2 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=585 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (585:ℕ)≠0),dite_eq_right none]
    rfl
  have at615 : packedPoint P rfl table 615=((P.originalBucket .largeOrder 2 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=615 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (615:ℕ)≠0),dite_eq_right none]
    rfl
  have at609 : packedPoint P rfl table 609=((P.originalBucket .highPole 2 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=609 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (609:ℕ)≠0),dite_eq_right none]
    rfl
  have at603 : packedPoint P rfl table 603=((P.originalBucket .remainder 2 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=603 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (603:ℕ)≠0),dite_eq_right none]
    rfl
  have at633 : packedPoint P rfl table 633=((P.originalBucket .largeOrder 2 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=633 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (633:ℕ)≠0),dite_eq_right none]
    rfl
  have at627 : packedPoint P rfl table 627=((P.originalBucket .highPole 2 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=627 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (627:ℕ)≠0),dite_eq_right none]
    rfl
  have at621 : packedPoint P rfl table 621=((P.originalBucket .remainder 2 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=621 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (621:ℕ)≠0),dite_eq_right none]
    rfl
  have at525 : packedPoint P rfl table 525=((P.originalBucket .largeOrder 2 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=525 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (525:ℕ)≠0),dite_eq_right none]
    rfl
  have at519 : packedPoint P rfl table 519=((P.originalBucket .highPole 2 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=519 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (519:ℕ)≠0),dite_eq_right none]
    rfl
  have at513 : packedPoint P rfl table 513=((P.originalBucket .remainder 2 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=513 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (513:ℕ)≠0),dite_eq_right none]
    rfl
  have at186 : packedPoint P rfl table 186=((P.originalBucket .largeOrder 0 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=186 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (186:ℕ)≠0),dite_eq_right none]
    rfl
  have at180 : packedPoint P rfl table 180=((P.originalBucket .highPole 0 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=180 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (180:ℕ)≠0),dite_eq_right none]
    rfl
  have at174 : packedPoint P rfl table 174=((P.originalBucket .remainder 0 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=174 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (174:ℕ)≠0),dite_eq_right none]
    rfl
  have at204 : packedPoint P rfl table 204=((P.originalBucket .largeOrder 0 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=204 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (204:ℕ)≠0),dite_eq_right none]
    rfl
  have at198 : packedPoint P rfl table 198=((P.originalBucket .highPole 0 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=198 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (198:ℕ)≠0),dite_eq_right none]
    rfl
  have at192 : packedPoint P rfl table 192=((P.originalBucket .remainder 0 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=192 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (192:ℕ)≠0),dite_eq_right none]
    rfl
  have at168 : packedPoint P rfl table 168=((P.originalBucket .largeOrder 0 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=168 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (168:ℕ)≠0),dite_eq_right none]
    rfl
  have at162 : packedPoint P rfl table 162=((P.originalBucket .highPole 0 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=162 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (162:ℕ)≠0),dite_eq_right none]
    rfl
  have at156 : packedPoint P rfl table 156=((P.originalBucket .remainder 0 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=156 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (156:ℕ)≠0),dite_eq_right none]
    rfl
  have at222 : packedPoint P rfl table 222=((P.originalBucket .largeOrder 0 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=222 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (222:ℕ)≠0),dite_eq_right none]
    rfl
  have at216 : packedPoint P rfl table 216=((P.originalBucket .highPole 0 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=216 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (216:ℕ)≠0),dite_eq_right none]
    rfl
  have at210 : packedPoint P rfl table 210=((P.originalBucket .remainder 0 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=210 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (210:ℕ)≠0),dite_eq_right none]
    rfl
  have at240 : packedPoint P rfl table 240=((P.originalBucket .largeOrder 0 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=240 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (240:ℕ)≠0),dite_eq_right none]
    rfl
  have at234 : packedPoint P rfl table 234=((P.originalBucket .highPole 0 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=234 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (234:ℕ)≠0),dite_eq_right none]
    rfl
  have at228 : packedPoint P rfl table 228=((P.originalBucket .remainder 0 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=228 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (228:ℕ)≠0),dite_eq_right none]
    rfl
  have at258 : packedPoint P rfl table 258=((P.originalBucket .largeOrder 0 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=258 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (258:ℕ)≠0),dite_eq_right none]
    rfl
  have at252 : packedPoint P rfl table 252=((P.originalBucket .highPole 0 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=252 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (252:ℕ)≠0),dite_eq_right none]
    rfl
  have at246 : packedPoint P rfl table 246=((P.originalBucket .remainder 0 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=246 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (246:ℕ)≠0),dite_eq_right none]
    rfl
  have at276 : packedPoint P rfl table 276=((P.originalBucket .largeOrder 0 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=276 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (276:ℕ)≠0),dite_eq_right none]
    rfl
  have at270 : packedPoint P rfl table 270=((P.originalBucket .highPole 0 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=270 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (270:ℕ)≠0),dite_eq_right none]
    rfl
  have at264 : packedPoint P rfl table 264=((P.originalBucket .remainder 0 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=264 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (264:ℕ)≠0),dite_eq_right none]
    rfl
  have at365 : packedPoint P rfl table 365=((P.originalBucket .largeOrder 1 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=365 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (365:ℕ)≠0),dite_eq_right none]
    rfl
  have at359 : packedPoint P rfl table 359=((P.originalBucket .highPole 1 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=359 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (359:ℕ)≠0),dite_eq_right none]
    rfl
  have at353 : packedPoint P rfl table 353=((P.originalBucket .remainder 1 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=353 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (353:ℕ)≠0),dite_eq_right none]
    rfl
  have at383 : packedPoint P rfl table 383=((P.originalBucket .largeOrder 1 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=383 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (383:ℕ)≠0),dite_eq_right none]
    rfl
  have at377 : packedPoint P rfl table 377=((P.originalBucket .highPole 1 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=377 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (377:ℕ)≠0),dite_eq_right none]
    rfl
  have at371 : packedPoint P rfl table 371=((P.originalBucket .remainder 1 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=371 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (371:ℕ)≠0),dite_eq_right none]
    rfl
  have at347 : packedPoint P rfl table 347=((P.originalBucket .largeOrder 1 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=347 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (347:ℕ)≠0),dite_eq_right none]
    rfl
  have at341 : packedPoint P rfl table 341=((P.originalBucket .highPole 1 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=341 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (341:ℕ)≠0),dite_eq_right none]
    rfl
  have at335 : packedPoint P rfl table 335=((P.originalBucket .remainder 1 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=335 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (335:ℕ)≠0),dite_eq_right none]
    rfl
  have at401 : packedPoint P rfl table 401=((P.originalBucket .largeOrder 1 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=401 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (401:ℕ)≠0),dite_eq_right none]
    rfl
  have at395 : packedPoint P rfl table 395=((P.originalBucket .highPole 1 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=395 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (395:ℕ)≠0),dite_eq_right none]
    rfl
  have at389 : packedPoint P rfl table 389=((P.originalBucket .remainder 1 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=389 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (389:ℕ)≠0),dite_eq_right none]
    rfl
  have at419 : packedPoint P rfl table 419=((P.originalBucket .largeOrder 1 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=419 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (419:ℕ)≠0),dite_eq_right none]
    rfl
  have at413 : packedPoint P rfl table 413=((P.originalBucket .highPole 1 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=413 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (413:ℕ)≠0),dite_eq_right none]
    rfl
  have at407 : packedPoint P rfl table 407=((P.originalBucket .remainder 1 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=407 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (407:ℕ)≠0),dite_eq_right none]
    rfl
  have at437 : packedPoint P rfl table 437=((P.originalBucket .largeOrder 1 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=437 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (437:ℕ)≠0),dite_eq_right none]
    rfl
  have at431 : packedPoint P rfl table 431=((P.originalBucket .highPole 1 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=431 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (431:ℕ)≠0),dite_eq_right none]
    rfl
  have at425 : packedPoint P rfl table 425=((P.originalBucket .remainder 1 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=425 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (425:ℕ)≠0),dite_eq_right none]
    rfl
  have at455 : packedPoint P rfl table 455=((P.originalBucket .largeOrder 1 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=455 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (455:ℕ)≠0),dite_eq_right none]
    rfl
  have at449 : packedPoint P rfl table 449=((P.originalBucket .highPole 1 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=449 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (449:ℕ)≠0),dite_eq_right none]
    rfl
  have at443 : packedPoint P rfl table 443=((P.originalBucket .remainder 1 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=443 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (443:ℕ)≠0),dite_eq_right none]
    rfl
  have at130 : packedPoint P rfl table 130=(P.exteriorBig.count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=130 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (130:ℕ)≠0),dite_eq_right none]
    rfl
  have at54 : packedPoint P rfl table 54=((P.exteriorBucket .largeOrder 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=54 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (54:ℕ)≠0),dite_eq_right none]
    rfl
  have at72 : packedPoint P rfl table 72=((P.exteriorBucket .largeOrder 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=72 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (72:ℕ)≠0),dite_eq_right none]
    rfl
  have at90 : packedPoint P rfl table 90=((P.exteriorBucket .largeOrder 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=90 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (90:ℕ)≠0),dite_eq_right none]
    rfl
  have at48 : packedPoint P rfl table 48=((P.exteriorBucket .highPole 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=48 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (48:ℕ)≠0),dite_eq_right none]
    rfl
  have at66 : packedPoint P rfl table 66=((P.exteriorBucket .highPole 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=66 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (66:ℕ)≠0),dite_eq_right none]
    rfl
  have at84 : packedPoint P rfl table 84=((P.exteriorBucket .highPole 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=84 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (84:ℕ)≠0),dite_eq_right none]
    rfl
  have at42 : packedPoint P rfl table 42=((P.exteriorBucket .remainder 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=42 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (42:ℕ)≠0),dite_eq_right none]
    rfl
  have at60 : packedPoint P rfl table 60=((P.exteriorBucket .remainder 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=60 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (60:ℕ)≠0),dite_eq_right none]
    rfl
  have at78 : packedPoint P rfl table 78=((P.exteriorBucket .remainder 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=78 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (78:ℕ)≠0),dite_eq_right none]
    rfl
  have at95 : packedPoint P rfl table 95=(P.extPole 0 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=95 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (95:ℕ)≠0),dite_eq_right none]
    rfl
  have at96 : packedPoint P rfl table 96=(P.extPole 1 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=96 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (96:ℕ)≠0),dite_eq_right none]
    rfl
  have at105 : packedPoint P rfl table 105=(P.extPole 10 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=105 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (105:ℕ)≠0),dite_eq_right none]
    rfl
  have at106 : packedPoint P rfl table 106=(P.extPole 11 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=106 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (106:ℕ)≠0),dite_eq_right none]
    rfl
  have at107 : packedPoint P rfl table 107=(P.extPole 12 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=107 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (107:ℕ)≠0),dite_eq_right none]
    rfl
  have at108 : packedPoint P rfl table 108=(P.extPole 13 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=108 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (108:ℕ)≠0),dite_eq_right none]
    rfl
  have at109 : packedPoint P rfl table 109=(P.extPole 14 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=109 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (109:ℕ)≠0),dite_eq_right none]
    rfl
  have at110 : packedPoint P rfl table 110=(P.extPole 15 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=110 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (110:ℕ)≠0),dite_eq_right none]
    rfl
  have at111 : packedPoint P rfl table 111=(P.extPole 16 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=111 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (111:ℕ)≠0),dite_eq_right none]
    rfl
  have at112 : packedPoint P rfl table 112=(P.extPole 17 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=112 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (112:ℕ)≠0),dite_eq_right none]
    rfl
  have at113 : packedPoint P rfl table 113=(P.extPole 18 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=113 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (113:ℕ)≠0),dite_eq_right none]
    rfl
  have at114 : packedPoint P rfl table 114=(P.extPole 19 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=114 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (114:ℕ)≠0),dite_eq_right none]
    rfl
  have at97 : packedPoint P rfl table 97=(P.extPole 2 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=97 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (97:ℕ)≠0),dite_eq_right none]
    rfl
  have at115 : packedPoint P rfl table 115=(P.extPole 20 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=115 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (115:ℕ)≠0),dite_eq_right none]
    rfl
  have at116 : packedPoint P rfl table 116=(P.extPole 21 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=116 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (116:ℕ)≠0),dite_eq_right none]
    rfl
  have at117 : packedPoint P rfl table 117=(P.extPole 22 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=117 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (117:ℕ)≠0),dite_eq_right none]
    rfl
  have at118 : packedPoint P rfl table 118=(P.extPole 23 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=118 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (118:ℕ)≠0),dite_eq_right none]
    rfl
  have at119 : packedPoint P rfl table 119=(P.extPole 24 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=119 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (119:ℕ)≠0),dite_eq_right none]
    rfl
  have at120 : packedPoint P rfl table 120=(P.extPole 25 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=120 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (120:ℕ)≠0),dite_eq_right none]
    rfl
  have at121 : packedPoint P rfl table 121=(P.extPole 26 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=121 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (121:ℕ)≠0),dite_eq_right none]
    rfl
  have at122 : packedPoint P rfl table 122=(P.extPole 27 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=122 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (122:ℕ)≠0),dite_eq_right none]
    rfl
  have at123 : packedPoint P rfl table 123=(P.extPole 28 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=123 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (123:ℕ)≠0),dite_eq_right none]
    rfl
  have at124 : packedPoint P rfl table 124=(P.extPole 29 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=124 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (124:ℕ)≠0),dite_eq_right none]
    rfl
  have at98 : packedPoint P rfl table 98=(P.extPole 3 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=98 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (98:ℕ)≠0),dite_eq_right none]
    rfl
  have at125 : packedPoint P rfl table 125=(P.extPole 30 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=125 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (125:ℕ)≠0),dite_eq_right none]
    rfl
  have at126 : packedPoint P rfl table 126=(P.extPole 31 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=126 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (126:ℕ)≠0),dite_eq_right none]
    rfl
  have at99 : packedPoint P rfl table 99=(P.extPole 4 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=99 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (99:ℕ)≠0),dite_eq_right none]
    rfl
  have at100 : packedPoint P rfl table 100=(P.extPole 5 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=100 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (100:ℕ)≠0),dite_eq_right none]
    rfl
  have at101 : packedPoint P rfl table 101=(P.extPole 6 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=101 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (101:ℕ)≠0),dite_eq_right none]
    rfl
  have at102 : packedPoint P rfl table 102=(P.extPole 7 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=102 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (102:ℕ)≠0),dite_eq_right none]
    rfl
  have at103 : packedPoint P rfl table 103=(P.extPole 8 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=103 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (103:ℕ)≠0),dite_eq_right none]
    rfl
  have at104 : packedPoint P rfl table 104=(P.extPole 9 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=104 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (104:ℕ)≠0),dite_eq_right none]
    rfl
  have at661 : packedPoint P rfl table 661=((P.originalBig 2).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=661 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (661:ℕ)≠0),dite_eq_right none]
    rfl
  have at305 : packedPoint P rfl table 305=((P.originalBig 0).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=305 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (305:ℕ)≠0),dite_eq_right none]
    rfl
  have at485 : packedPoint P rfl table 485=((P.originalBig 1).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=485 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (485:ℕ)≠0),dite_eq_right none]
    rfl
  have at545 : packedPoint P rfl table 545=((P.originalBucket .largeOrder 2 1).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=545 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (545:ℕ)≠0),dite_eq_right none]
    rfl
  have at539 : packedPoint P rfl table 539=((P.originalBucket .highPole 2 1).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=539 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (539:ℕ)≠0),dite_eq_right none]
    rfl
  have at533 : packedPoint P rfl table 533=((P.originalBucket .remainder 2 1).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=533 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (533:ℕ)≠0),dite_eq_right none]
    rfl
  have at563 : packedPoint P rfl table 563=((P.originalBucket .largeOrder 2 2).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=563 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (563:ℕ)≠0),dite_eq_right none]
    rfl
  have at557 : packedPoint P rfl table 557=((P.originalBucket .highPole 2 2).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=557 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (557:ℕ)≠0),dite_eq_right none]
    rfl
  have at551 : packedPoint P rfl table 551=((P.originalBucket .remainder 2 2).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=551 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (551:ℕ)≠0),dite_eq_right none]
    rfl
  have at581 : packedPoint P rfl table 581=((P.originalBucket .largeOrder 2 3).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=581 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (581:ℕ)≠0),dite_eq_right none]
    rfl
  have at575 : packedPoint P rfl table 575=((P.originalBucket .highPole 2 3).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=575 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (575:ℕ)≠0),dite_eq_right none]
    rfl
  have at569 : packedPoint P rfl table 569=((P.originalBucket .remainder 2 3).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=569 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (569:ℕ)≠0),dite_eq_right none]
    rfl
  have at599 : packedPoint P rfl table 599=((P.originalBucket .largeOrder 2 4).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=599 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (599:ℕ)≠0),dite_eq_right none]
    rfl
  have at593 : packedPoint P rfl table 593=((P.originalBucket .highPole 2 4).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=593 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (593:ℕ)≠0),dite_eq_right none]
    rfl
  have at587 : packedPoint P rfl table 587=((P.originalBucket .remainder 2 4).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=587 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (587:ℕ)≠0),dite_eq_right none]
    rfl
  have at617 : packedPoint P rfl table 617=((P.originalBucket .largeOrder 2 5).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=617 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (617:ℕ)≠0),dite_eq_right none]
    rfl
  have at611 : packedPoint P rfl table 611=((P.originalBucket .highPole 2 5).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=611 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (611:ℕ)≠0),dite_eq_right none]
    rfl
  have at605 : packedPoint P rfl table 605=((P.originalBucket .remainder 2 5).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=605 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (605:ℕ)≠0),dite_eq_right none]
    rfl
  have at635 : packedPoint P rfl table 635=((P.originalBucket .largeOrder 2 6).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=635 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (635:ℕ)≠0),dite_eq_right none]
    rfl
  have at629 : packedPoint P rfl table 629=((P.originalBucket .highPole 2 6).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=629 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (629:ℕ)≠0),dite_eq_right none]
    rfl
  have at623 : packedPoint P rfl table 623=((P.originalBucket .remainder 2 6).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=623 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (623:ℕ)≠0),dite_eq_right none]
    rfl
  have at527 : packedPoint P rfl table 527=((P.originalBucket .largeOrder 2 0).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=527 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (527:ℕ)≠0),dite_eq_right none]
    rfl
  have at521 : packedPoint P rfl table 521=((P.originalBucket .highPole 2 0).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=521 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (521:ℕ)≠0),dite_eq_right none]
    rfl
  have at515 : packedPoint P rfl table 515=((P.originalBucket .remainder 2 0).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=515 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (515:ℕ)≠0),dite_eq_right none]
    rfl
  have at188 : packedPoint P rfl table 188=((P.originalBucket .largeOrder 0 1).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=188 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (188:ℕ)≠0),dite_eq_right none]
    rfl
  have at182 : packedPoint P rfl table 182=((P.originalBucket .highPole 0 1).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=182 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (182:ℕ)≠0),dite_eq_right none]
    rfl
  have at176 : packedPoint P rfl table 176=((P.originalBucket .remainder 0 1).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=176 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (176:ℕ)≠0),dite_eq_right none]
    rfl
  have at206 : packedPoint P rfl table 206=((P.originalBucket .largeOrder 0 2).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=206 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (206:ℕ)≠0),dite_eq_right none]
    rfl
  have at200 : packedPoint P rfl table 200=((P.originalBucket .highPole 0 2).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=200 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (200:ℕ)≠0),dite_eq_right none]
    rfl
  have at194 : packedPoint P rfl table 194=((P.originalBucket .remainder 0 2).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=194 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (194:ℕ)≠0),dite_eq_right none]
    rfl
  have at170 : packedPoint P rfl table 170=((P.originalBucket .largeOrder 0 0).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=170 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (170:ℕ)≠0),dite_eq_right none]
    rfl
  have at164 : packedPoint P rfl table 164=((P.originalBucket .highPole 0 0).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=164 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (164:ℕ)≠0),dite_eq_right none]
    rfl
  have at158 : packedPoint P rfl table 158=((P.originalBucket .remainder 0 0).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=158 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (158:ℕ)≠0),dite_eq_right none]
    rfl
  have at224 : packedPoint P rfl table 224=((P.originalBucket .largeOrder 0 3).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=224 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (224:ℕ)≠0),dite_eq_right none]
    rfl
  have at218 : packedPoint P rfl table 218=((P.originalBucket .highPole 0 3).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=218 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (218:ℕ)≠0),dite_eq_right none]
    rfl
  have at212 : packedPoint P rfl table 212=((P.originalBucket .remainder 0 3).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=212 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (212:ℕ)≠0),dite_eq_right none]
    rfl
  have at242 : packedPoint P rfl table 242=((P.originalBucket .largeOrder 0 4).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=242 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (242:ℕ)≠0),dite_eq_right none]
    rfl
  have at236 : packedPoint P rfl table 236=((P.originalBucket .highPole 0 4).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=236 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (236:ℕ)≠0),dite_eq_right none]
    rfl
  have at230 : packedPoint P rfl table 230=((P.originalBucket .remainder 0 4).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=230 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (230:ℕ)≠0),dite_eq_right none]
    rfl
  have at260 : packedPoint P rfl table 260=((P.originalBucket .largeOrder 0 5).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=260 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (260:ℕ)≠0),dite_eq_right none]
    rfl
  have at254 : packedPoint P rfl table 254=((P.originalBucket .highPole 0 5).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=254 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (254:ℕ)≠0),dite_eq_right none]
    rfl
  have at248 : packedPoint P rfl table 248=((P.originalBucket .remainder 0 5).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=248 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (248:ℕ)≠0),dite_eq_right none]
    rfl
  have at278 : packedPoint P rfl table 278=((P.originalBucket .largeOrder 0 6).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=278 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (278:ℕ)≠0),dite_eq_right none]
    rfl
  have at272 : packedPoint P rfl table 272=((P.originalBucket .highPole 0 6).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=272 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (272:ℕ)≠0),dite_eq_right none]
    rfl
  have at266 : packedPoint P rfl table 266=((P.originalBucket .remainder 0 6).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=266 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (266:ℕ)≠0),dite_eq_right none]
    rfl
  have at367 : packedPoint P rfl table 367=((P.originalBucket .largeOrder 1 1).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=367 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (367:ℕ)≠0),dite_eq_right none]
    rfl
  have at361 : packedPoint P rfl table 361=((P.originalBucket .highPole 1 1).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=361 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (361:ℕ)≠0),dite_eq_right none]
    rfl
  have at355 : packedPoint P rfl table 355=((P.originalBucket .remainder 1 1).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=355 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (355:ℕ)≠0),dite_eq_right none]
    rfl
  have at385 : packedPoint P rfl table 385=((P.originalBucket .largeOrder 1 2).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=385 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (385:ℕ)≠0),dite_eq_right none]
    rfl
  have at379 : packedPoint P rfl table 379=((P.originalBucket .highPole 1 2).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=379 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (379:ℕ)≠0),dite_eq_right none]
    rfl
  have at373 : packedPoint P rfl table 373=((P.originalBucket .remainder 1 2).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=373 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (373:ℕ)≠0),dite_eq_right none]
    rfl
  have at349 : packedPoint P rfl table 349=((P.originalBucket .largeOrder 1 0).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=349 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (349:ℕ)≠0),dite_eq_right none]
    rfl
  have at343 : packedPoint P rfl table 343=((P.originalBucket .highPole 1 0).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=343 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (343:ℕ)≠0),dite_eq_right none]
    rfl
  have at337 : packedPoint P rfl table 337=((P.originalBucket .remainder 1 0).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=337 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (337:ℕ)≠0),dite_eq_right none]
    rfl
  have at403 : packedPoint P rfl table 403=((P.originalBucket .largeOrder 1 3).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=403 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (403:ℕ)≠0),dite_eq_right none]
    rfl
  have at397 : packedPoint P rfl table 397=((P.originalBucket .highPole 1 3).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=397 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (397:ℕ)≠0),dite_eq_right none]
    rfl
  have at391 : packedPoint P rfl table 391=((P.originalBucket .remainder 1 3).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=391 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (391:ℕ)≠0),dite_eq_right none]
    rfl
  have at421 : packedPoint P rfl table 421=((P.originalBucket .largeOrder 1 4).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=421 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (421:ℕ)≠0),dite_eq_right none]
    rfl
  have at415 : packedPoint P rfl table 415=((P.originalBucket .highPole 1 4).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=415 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (415:ℕ)≠0),dite_eq_right none]
    rfl
  have at409 : packedPoint P rfl table 409=((P.originalBucket .remainder 1 4).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=409 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (409:ℕ)≠0),dite_eq_right none]
    rfl
  have at439 : packedPoint P rfl table 439=((P.originalBucket .largeOrder 1 5).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=439 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (439:ℕ)≠0),dite_eq_right none]
    rfl
  have at433 : packedPoint P rfl table 433=((P.originalBucket .highPole 1 5).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=433 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (433:ℕ)≠0),dite_eq_right none]
    rfl
  have at427 : packedPoint P rfl table 427=((P.originalBucket .remainder 1 5).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=427 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (427:ℕ)≠0),dite_eq_right none]
    rfl
  have at457 : packedPoint P rfl table 457=((P.originalBucket .largeOrder 1 6).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=457 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (457:ℕ)≠0),dite_eq_right none]
    rfl
  have at451 : packedPoint P rfl table 451=((P.originalBucket .highPole 1 6).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=451 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (451:ℕ)≠0),dite_eq_right none]
    rfl
  have at445 : packedPoint P rfl table 445=((P.originalBucket .remainder 1 6).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=445 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (445:ℕ)≠0),dite_eq_right none]
    rfl
  have at127 : packedPoint P rfl table 127=(P.exteriorBig.leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=127 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (127:ℕ)≠0),dite_eq_right none]
    rfl
  have at55 : packedPoint P rfl table 55=((P.exteriorBucket .largeOrder 0).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=55 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (55:ℕ)≠0),dite_eq_right none]
    rfl
  have at73 : packedPoint P rfl table 73=((P.exteriorBucket .largeOrder 1).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=73 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (73:ℕ)≠0),dite_eq_right none]
    rfl
  have at91 : packedPoint P rfl table 91=((P.exteriorBucket .largeOrder 2).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=91 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (91:ℕ)≠0),dite_eq_right none]
    rfl
  have at49 : packedPoint P rfl table 49=((P.exteriorBucket .highPole 0).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=49 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (49:ℕ)≠0),dite_eq_right none]
    rfl
  have at67 : packedPoint P rfl table 67=((P.exteriorBucket .highPole 1).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=67 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (67:ℕ)≠0),dite_eq_right none]
    rfl
  have at85 : packedPoint P rfl table 85=((P.exteriorBucket .highPole 2).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=85 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (85:ℕ)≠0),dite_eq_right none]
    rfl
  have at43 : packedPoint P rfl table 43=((P.exteriorBucket .remainder 0).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=43 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (43:ℕ)≠0),dite_eq_right none]
    rfl
  have at61 : packedPoint P rfl table 61=((P.exteriorBucket .remainder 1).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=61 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (61:ℕ)≠0),dite_eq_right none]
    rfl
  have at79 : packedPoint P rfl table 79=((P.exteriorBucket .remainder 2).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=79 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (79:ℕ)≠0),dite_eq_right none]
    rfl
  have at674 : packedPoint P rfl table 674=P.scalar 674 := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=674 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (674:ℕ)≠0),dite_eq_right none]
    rfl
  simp only [at489,at490,at499,at500,at501,at502,at503,at504,at506,at491,at509,at492,at493,at494,at495,at496,at497,at498,at131,at132,at141,at142,at143,at144,at145,at146,at148,at133,at151,at134,at135,at136,at137,at138,at139,at140,at308,at309,at318,at319,at320,at321,at322,at323,at324,at325,at326,at310,at328,at331,at311,at312,at313,at314,at315,at316,at317,at640,at649,at650,at651,at652,at653,at654,at655,at656,at657,at658,at641,at659,at642,at643,at644,at645,at646,at647,at648,at282,at283,at292,at293,at294,at295,at296,at297,at298,at299,at300,at301,at284,at302,at303,at285,at286,at287,at288,at289,at290,at291,at461,at462,at471,at472,at473,at474,at475,at476,at477,at478,at479,at480,at463,at481,at482,at483,at464,at465,at466,at467,at468,at469,at470,at2,at14,at15,at24,at25,at26,at27,at28,at29,at30,at31,at32,at16,at35,at40,at17,at18,at19,at20,at21,at22,at23,at660,at304,at484,at543,at537,at531,at561,at555,at549,at579,at573,at567,at597,at591,at585,at615,at609,at603,at633,at627,at621,at525,at519,at513,at186,at180,at174,at204,at198,at192,at168,at162,at156,at222,at216,at210,at240,at234,at228,at258,at252,at246,at276,at270,at264,at365,at359,at353,at383,at377,at371,at347,at341,at335,at401,at395,at389,at419,at413,at407,at437,at431,at425,at455,at449,at443,at130,at54,at72,at90,at48,at66,at84,at42,at60,at78,at95,at96,at105,at106,at107,at108,at109,at110,at111,at112,at113,at114,at97,at115,at116,at117,at118,at119,at120,at121,at122,at123,at124,at98,at125,at126,at99,at100,at101,at102,at103,at104,at661,at305,at485,at545,at539,at533,at563,at557,at551,at581,at575,at569,at599,at593,at587,at617,at611,at605,at635,at629,at623,at527,at521,at515,at188,at182,at176,at206,at200,at194,at170,at164,at158,at224,at218,at212,at242,at236,at230,at260,at254,at248,at278,at272,at266,at367,at361,at355,at385,at379,at373,at349,at343,at337,at403,at397,at391,at421,at415,at409,at439,at433,at427,at457,at451,at445,at127,at55,at73,at91,at49,at67,at85,at43,at61,at79,at674]
  simp only [packedExcess,packedOriginalCost,packedOriginalCount,packedExteriorFold,packedOriginalFold,
    packedPoleLeading,packedPoleR,packedPoleEven,packedEligibleHigh] at budget
  rw [sumOriginalKinds P (fun c => PositiveLedger.evenOrder c.leading)] at budget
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
  try simp only [sum_fin3,sum_fin7,sum_fin32,sum_fin66,finiteSum24,finiteSum25,finiteSum27] at budget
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
  try rw [asNumeral32_29] at budget
  try rw [asNumeral66_29] at budget
  try rw [asNumeral32_28] at budget
  try rw [asNumeral66_28] at budget
  try rw [asNumeral32_27] at budget
  try rw [asNumeral66_27] at budget
  try rw [asNumeral27_26] at budget
  try rw [asNumeral32_26] at budget
  try rw [asNumeral66_26] at budget
  try rw [asNumeral27_25] at budget
  try rw [asNumeral32_25] at budget
  try rw [asNumeral66_25] at budget
  try rw [asNumeral25_24] at budget
  try rw [asNumeral27_24] at budget
  try rw [asNumeral32_24] at budget
  try rw [asNumeral66_24] at budget
  try rw [asNumeral24_23] at budget
  try rw [asNumeral25_23] at budget
  try rw [asNumeral27_23] at budget
  try rw [asNumeral32_23] at budget
  try rw [asNumeral66_23] at budget
  try rw [asNumeral24_22] at budget
  try rw [asNumeral25_22] at budget
  try rw [asNumeral27_22] at budget
  try rw [asNumeral32_22] at budget
  try rw [asNumeral66_22] at budget
  try rw [asNumeral24_21] at budget
  try rw [asNumeral25_21] at budget
  try rw [asNumeral27_21] at budget
  try rw [asNumeral32_21] at budget
  try rw [asNumeral66_21] at budget
  try rw [asNumeral24_20] at budget
  try rw [asNumeral25_20] at budget
  try rw [asNumeral27_20] at budget
  try rw [asNumeral32_20] at budget
  try rw [asNumeral66_20] at budget
  try rw [asNumeral24_19] at budget
  try rw [asNumeral25_19] at budget
  try rw [asNumeral27_19] at budget
  try rw [asNumeral32_19] at budget
  try rw [asNumeral66_19] at budget
  try rw [asNumeral24_18] at budget
  try rw [asNumeral25_18] at budget
  try rw [asNumeral27_18] at budget
  try rw [asNumeral32_18] at budget
  try rw [asNumeral66_18] at budget
  try rw [asNumeral24_17] at budget
  try rw [asNumeral25_17] at budget
  try rw [asNumeral27_17] at budget
  try rw [asNumeral32_17] at budget
  try rw [asNumeral66_17] at budget
  try rw [asNumeral24_16] at budget
  try rw [asNumeral25_16] at budget
  try rw [asNumeral27_16] at budget
  try rw [asNumeral32_16] at budget
  try rw [asNumeral66_16] at budget
  try rw [asNumeral24_15] at budget
  try rw [asNumeral25_15] at budget
  try rw [asNumeral27_15] at budget
  try rw [asNumeral32_15] at budget
  try rw [asNumeral66_15] at budget
  try rw [asNumeral24_14] at budget
  try rw [asNumeral25_14] at budget
  try rw [asNumeral27_14] at budget
  try rw [asNumeral32_14] at budget
  try rw [asNumeral66_14] at budget
  try rw [asNumeral24_13] at budget
  try rw [asNumeral25_13] at budget
  try rw [asNumeral27_13] at budget
  try rw [asNumeral32_13] at budget
  try rw [asNumeral66_13] at budget
  try rw [asNumeral24_12] at budget
  try rw [asNumeral25_12] at budget
  try rw [asNumeral27_12] at budget
  try rw [asNumeral32_12] at budget
  try rw [asNumeral66_12] at budget
  try rw [asNumeral24_11] at budget
  try rw [asNumeral25_11] at budget
  try rw [asNumeral27_11] at budget
  try rw [asNumeral32_11] at budget
  try rw [asNumeral66_11] at budget
  try rw [asNumeral24_10] at budget
  try rw [asNumeral25_10] at budget
  try rw [asNumeral27_10] at budget
  try rw [asNumeral32_10] at budget
  try rw [asNumeral66_10] at budget
  try rw [asNumeral24_9] at budget
  try rw [asNumeral25_9] at budget
  try rw [asNumeral27_9] at budget
  try rw [asNumeral32_9] at budget
  try rw [asNumeral66_9] at budget
  try rw [asNumeral24_8] at budget
  try rw [asNumeral25_8] at budget
  try rw [asNumeral27_8] at budget
  try rw [asNumeral32_8] at budget
  try rw [asNumeral66_8] at budget
  try rw [asNumeral24_7] at budget
  try rw [asNumeral25_7] at budget
  try rw [asNumeral27_7] at budget
  try rw [asNumeral32_7] at budget
  try rw [asNumeral66_7] at budget
  try rw [asNumeral7_6] at budget
  try rw [asNumeral24_6] at budget
  try rw [asNumeral25_6] at budget
  try rw [asNumeral27_6] at budget
  try rw [asNumeral32_6] at budget
  try rw [asNumeral66_6] at budget
  try rw [asNumeral7_5] at budget
  try rw [asNumeral24_5] at budget
  try rw [asNumeral25_5] at budget
  try rw [asNumeral27_5] at budget
  try rw [asNumeral32_5] at budget
  try rw [asNumeral66_5] at budget
  try rw [asNumeral7_4] at budget
  try rw [asNumeral24_4] at budget
  try rw [asNumeral25_4] at budget
  try rw [asNumeral27_4] at budget
  try rw [asNumeral32_4] at budget
  try rw [asNumeral66_4] at budget
  try rw [asNumeral7_3] at budget
  try rw [asNumeral24_3] at budget
  try rw [asNumeral25_3] at budget
  try rw [asNumeral27_3] at budget
  try rw [asNumeral32_3] at budget
  try rw [asNumeral66_3] at budget
  try rw [asNumeral3_2] at budget
  try rw [asNumeral7_2] at budget
  try rw [asNumeral24_2] at budget
  try rw [asNumeral25_2] at budget
  try rw [asNumeral27_2] at budget
  try rw [asNumeral32_2] at budget
  try rw [asNumeral66_2] at budget
  try rw [asNumeral3_1] at budget
  try rw [asNumeral7_1] at budget
  try rw [asNumeral24_1] at budget
  try rw [asNumeral25_1] at budget
  try rw [asNumeral27_1] at budget
  try rw [asNumeral32_1] at budget
  try rw [asNumeral66_1] at budget
  try simp only [knownExt0leading,knownExt0middle,knownExt0order,knownExt1leading,knownExt1middle,knownExt1order,knownExt2leading,knownExt2middle,knownExt2order,knownExt3leading,knownExt3middle,knownExt3order,knownExt4leading,knownExt4middle,knownExt4order,knownExt5leading,knownExt5middle,knownExt5order,knownExt6leading,knownExt6middle,knownExt6order,knownExt7leading,knownExt7middle,knownExt7order,knownExt8leading,knownExt8middle,knownExt8order,knownExt9leading,knownExt9middle,knownExt9order,knownExt10leading,knownExt10middle,knownExt10order,knownExt11leading,knownExt11middle,knownExt11order,knownExt12leading,knownExt12middle,knownExt12order,knownExt13leading,knownExt13middle,knownExt13order,knownExt14leading,knownExt14middle,knownExt14order,knownExt15leading,knownExt15middle,knownExt15order,knownExt16leading,knownExt16middle,knownExt16order,knownExt17leading,knownExt17middle,knownExt17order,knownExt18leading,knownExt18middle,knownExt18order,knownExt19leading,knownExt19middle,knownExt19order,knownExt20leading,knownExt20middle,knownExt20order,knownExt21leading,knownExt21middle,knownExt21order,knownExt22leading,knownExt22middle,knownExt22order,knownExt23leading,knownExt23middle,knownExt23order,knownExt24leading,knownExt24middle,knownExt24order,knownExt25leading,knownExt25middle,knownExt25order,knownExt26leading,knownExt26middle,knownExt26order,knownH0leading,knownH0middle,knownH0order,knownH1leading,knownH1middle,knownH1order,knownH2leading,knownH2middle,knownH2order,knownH3leading,knownH3middle,knownH3order,knownH4leading,knownH4middle,knownH4order,knownH5leading,knownH5middle,knownH5order,knownH6leading,knownH6middle,knownH6order,knownH7leading,knownH7middle,knownH7order,knownH8leading,knownH8middle,knownH8order,knownH9leading,knownH9middle,knownH9order,knownH10leading,knownH10middle,knownH10order,knownH11leading,knownH11middle,knownH11order,knownH12leading,knownH12middle,knownH12order,knownH13leading,knownH13middle,knownH13order,knownH14leading,knownH14middle,knownH14order,knownH15leading,knownH15middle,knownH15order,knownH16leading,knownH16middle,knownH16order,knownH17leading,knownH17middle,knownH17order,knownH18leading,knownH18middle,knownH18order,knownH19leading,knownH19middle,knownH19order,knownH20leading,knownH20middle,knownH20order,knownH21leading,knownH21middle,knownH21order,knownH22leading,knownH22middle,knownH22order,knownH23leading,knownH23middle,knownH23order,knownH24leading,knownH24middle,knownH24order,knownT0leading,knownT0middle,knownT0order,knownT1leading,knownT1middle,knownT1order,knownT2leading,knownT2middle,knownT2order,knownT3leading,knownT3middle,knownT3order,knownT4leading,knownT4middle,knownT4order,knownT5leading,knownT5middle,knownT5order,knownT6leading,knownT6middle,knownT6order,knownT7leading,knownT7middle,knownT7order,knownT8leading,knownT8middle,knownT8order,knownT9leading,knownT9middle,knownT9order,knownT10leading,knownT10middle,knownT10order,knownT11leading,knownT11middle,knownT11order,knownT12leading,knownT12middle,knownT12order,knownT13leading,knownT13middle,knownT13order,knownT14leading,knownT14middle,knownT14order,knownT15leading,knownT15middle,knownT15order,knownT16leading,knownT16middle,knownT16order,knownT17leading,knownT17middle,knownT17order,knownT18leading,knownT18middle,knownT18order,knownT19leading,knownT19middle,knownT19order,knownT20leading,knownT20middle,knownT20order,knownT21leading,knownT21middle,knownT21order,knownT22leading,knownT22middle,knownT22order,knownT23leading,knownT23middle,knownT23order,knownT24leading,knownT24middle,knownT24order,knownT25leading,knownT25middle,knownT25order,knownT26leading,knownT26middle,knownT26order,knownB0leading,knownB0middle,knownB0order,knownB1leading,knownB1middle,knownB1order,knownB2leading,knownB2middle,knownB2order,knownB3leading,knownB3middle,knownB3order,knownB4leading,knownB4middle,knownB4order,knownB5leading,knownB5middle,knownB5order,knownB6leading,knownB6middle,knownB6order,knownB7leading,knownB7middle,knownB7order,knownB8leading,knownB8middle,knownB8order,knownB9leading,knownB9middle,knownB9order,knownB10leading,knownB10middle,knownB10order,knownB11leading,knownB11middle,knownB11order,knownB12leading,knownB12middle,knownB12order,knownB13leading,knownB13middle,knownB13order,knownB14leading,knownB14middle,knownB14order,knownB15leading,knownB15middle,knownB15order,knownB16leading,knownB16middle,knownB16order,knownB17leading,knownB17middle,knownB17order,knownB18leading,knownB18middle,knownB18order,knownB19leading,knownB19middle,knownB19order,knownB20leading,knownB20middle,knownB20order,knownB21leading,knownB21middle,knownB21order,knownB22leading,knownB22middle,knownB22order,knownB23leading,knownB23middle,knownB23order,j0PaletteLeading0,j0PaletteLeading1,j0PaletteLeading2,j0PaletteLeading3,j0PaletteLeading4,j0PaletteLeading5,j0PaletteLeading6,j0PaletteLeading7,j0PaletteLeading8,j0PaletteLeading9,j0PaletteLeading10,j0PaletteLeading11,j0PaletteLeading12,j0PaletteLeading13,j0PaletteLeading14,j0PaletteLeading15,j0PaletteLeading16,j0PaletteLeading17,j0PaletteLeading18,j0PaletteLeading19,j0PaletteLeading20,j0PaletteLeading21,j0PaletteLeading22,j0PaletteLeading23,j0PaletteLeading24,j0PaletteLeading25,j0PaletteLeading26,j0PaletteLeading27,j0PaletteLeading28,j0PaletteLeading29,j0PaletteLeading30,j0PaletteLeading31,j0PaletteLeading32,j0PaletteLeading33,j0PaletteLeading34,j0PaletteLeading35,j0PaletteLeading36,j0PaletteLeading37,j0PaletteLeading38,j0PaletteLeading39,j0PaletteLeading40,j0PaletteLeading41,j0PaletteLeading42,j0PaletteLeading43,j0PaletteLeading44,j0PaletteLeading45,j0PaletteLeading46,j0PaletteLeading47,j0PaletteLeading48,j0PaletteLeading49,j0PaletteLeading50,j0PaletteLeading51,j0PaletteLeading52,j0PaletteLeading53,j0PaletteLeading54,j0PaletteLeading55,j0PaletteLeading56,j0PaletteLeading57,j0PaletteLeading58,j0PaletteLeading59,j0PaletteLeading60,j0PaletteLeading61,j0PaletteLeading62,j0PaletteLeading63,j0PaletteLeading64,j0PaletteLeading65,j0PaletteLeading66,j0PaletteLeading67,j0PaletteLeading68,j0PaletteLeading69,j0PaletteLeading70,j0PaletteLeading71,j0PaletteLeading72,j0PaletteLeading73,j0PaletteLeading74,j0PaletteLeading75,j0PaletteLeading76,j0PaletteLeading77,j0PaletteLeading78,j0PaletteLeading79,j0PaletteLeading80,j0PaletteLeading81,j0PaletteLeading82,j0PaletteLeading83,j0PaletteLeading84,j0PaletteLeading85,j0PaletteLeading86,j0PaletteLeading87,j0PaletteLeading88,j0PaletteLeading89,j0PaletteLeading90,j0PaletteLeading91,j0PaletteLeading92,j0PaletteLeading93,j0PaletteLeading94,j0PaletteLeading95,j0PaletteLeading96,j0PaletteLeading97] at budget
  try simp only [ordinalExt,ordinalH,ordinalT,ordinalB] at budget
  norm_num [AggregateWeights.measure,nodeShift,PositiveLedger.evenOrder,positiveRootBucketAt] at budget
  push_cast at budget
  linarith only [budget]
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint0

end Merged_BetaKernelPositiveModel0Wide644

-- merged module BetaKernelPositiveModel0Wide645
section Merged_BetaKernelPositiveModel0Wide645
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint0
open BetaKernelPositiveModel0Rows
open scoped Classical BigOperators
set_option maxHeartbeats 8500000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

private theorem semanticWide645 (x : ℕ→ℚ) (one : x 0=1) (h : ((x 666) ≤ ((x 8) + (x 147) + (x 149) + (x 150) + (x 152) + (x 153) + (x 154) + (x 155) + (x 156) + (x 162) + (x 168) + (x 174) + (x 180) + (x 186) + (x 192) + (x 198) + (x 204) + (x 210) + (x 216) + (x 222) + (x 228) + (x 234) + (x 240) + (x 246) + (x 252) + (x 258) + (x 264) + (x 270) + (x 276)))) :
    positiveBeta0.Holds x 645 := by
  change r645.Holds x
  norm_num [r645,Row.Holds,Form.eval,one]
  linarith only [h]

theorem packedWide645 {v : Fin 4} (P : PackedInput v) (hm : v=0) (table : Fin 49→ℚ)
    (budget : P.scalar 666≤P.scalar 8+(packedEligibleHigh P:ℚ)) : positiveBeta0.Holds (packedPoint P hm table) 645 := by
  subst v
  apply semanticWide645 (packedPoint P rfl table) (Table.overlay_zero Table.positiveBeta0.tableSlot table (packedBase P rfl))
  change ((packedPoint P rfl table 666) ≤ ((packedPoint P rfl table 8) + (packedPoint P rfl table 147) + (packedPoint P rfl table 149) + (packedPoint P rfl table 150) + (packedPoint P rfl table 152) + (packedPoint P rfl table 153) + (packedPoint P rfl table 154) + (packedPoint P rfl table 155) + (packedPoint P rfl table 156) + (packedPoint P rfl table 162) + (packedPoint P rfl table 168) + (packedPoint P rfl table 174) + (packedPoint P rfl table 180) + (packedPoint P rfl table 186) + (packedPoint P rfl table 192) + (packedPoint P rfl table 198) + (packedPoint P rfl table 204) + (packedPoint P rfl table 210) + (packedPoint P rfl table 216) + (packedPoint P rfl table 222) + (packedPoint P rfl table 228) + (packedPoint P rfl table 234) + (packedPoint P rfl table 240) + (packedPoint P rfl table 246) + (packedPoint P rfl table 252) + (packedPoint P rfl table 258) + (packedPoint P rfl table 264) + (packedPoint P rfl table 270) + (packedPoint P rfl table 276)))
  have at147 : packedPoint P rfl table 147=(P.nodeColumn .H ⟨16,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=147 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (147:ℕ)≠0),dite_eq_right none]
    rfl
  have at149 : packedPoint P rfl table 149=(P.nodeColumn .H ⟨18,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=149 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (149:ℕ)≠0),dite_eq_right none]
    rfl
  have at150 : packedPoint P rfl table 150=(P.nodeColumn .H ⟨19,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=150 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (150:ℕ)≠0),dite_eq_right none]
    rfl
  have at152 : packedPoint P rfl table 152=(P.nodeColumn .H ⟨21,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=152 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (152:ℕ)≠0),dite_eq_right none]
    rfl
  have at153 : packedPoint P rfl table 153=(P.nodeColumn .H ⟨22,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=153 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (153:ℕ)≠0),dite_eq_right none]
    rfl
  have at154 : packedPoint P rfl table 154=(P.nodeColumn .H ⟨23,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=154 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (154:ℕ)≠0),dite_eq_right none]
    rfl
  have at155 : packedPoint P rfl table 155=(P.nodeColumn .H ⟨24,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=155 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (155:ℕ)≠0),dite_eq_right none]
    rfl
  have at8 : packedPoint P rfl table 8=P.scalar 8 := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=8 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (8:ℕ)≠0),dite_eq_right none]
    rfl
  have at186 : packedPoint P rfl table 186=((P.originalBucket .largeOrder 0 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=186 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (186:ℕ)≠0),dite_eq_right none]
    rfl
  have at180 : packedPoint P rfl table 180=((P.originalBucket .highPole 0 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=180 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (180:ℕ)≠0),dite_eq_right none]
    rfl
  have at174 : packedPoint P rfl table 174=((P.originalBucket .remainder 0 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=174 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (174:ℕ)≠0),dite_eq_right none]
    rfl
  have at204 : packedPoint P rfl table 204=((P.originalBucket .largeOrder 0 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=204 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (204:ℕ)≠0),dite_eq_right none]
    rfl
  have at198 : packedPoint P rfl table 198=((P.originalBucket .highPole 0 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=198 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (198:ℕ)≠0),dite_eq_right none]
    rfl
  have at192 : packedPoint P rfl table 192=((P.originalBucket .remainder 0 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=192 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (192:ℕ)≠0),dite_eq_right none]
    rfl
  have at168 : packedPoint P rfl table 168=((P.originalBucket .largeOrder 0 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=168 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (168:ℕ)≠0),dite_eq_right none]
    rfl
  have at162 : packedPoint P rfl table 162=((P.originalBucket .highPole 0 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=162 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (162:ℕ)≠0),dite_eq_right none]
    rfl
  have at156 : packedPoint P rfl table 156=((P.originalBucket .remainder 0 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=156 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (156:ℕ)≠0),dite_eq_right none]
    rfl
  have at222 : packedPoint P rfl table 222=((P.originalBucket .largeOrder 0 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=222 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (222:ℕ)≠0),dite_eq_right none]
    rfl
  have at216 : packedPoint P rfl table 216=((P.originalBucket .highPole 0 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=216 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (216:ℕ)≠0),dite_eq_right none]
    rfl
  have at210 : packedPoint P rfl table 210=((P.originalBucket .remainder 0 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=210 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (210:ℕ)≠0),dite_eq_right none]
    rfl
  have at240 : packedPoint P rfl table 240=((P.originalBucket .largeOrder 0 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=240 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (240:ℕ)≠0),dite_eq_right none]
    rfl
  have at234 : packedPoint P rfl table 234=((P.originalBucket .highPole 0 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=234 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (234:ℕ)≠0),dite_eq_right none]
    rfl
  have at228 : packedPoint P rfl table 228=((P.originalBucket .remainder 0 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=228 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (228:ℕ)≠0),dite_eq_right none]
    rfl
  have at258 : packedPoint P rfl table 258=((P.originalBucket .largeOrder 0 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=258 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (258:ℕ)≠0),dite_eq_right none]
    rfl
  have at252 : packedPoint P rfl table 252=((P.originalBucket .highPole 0 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=252 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (252:ℕ)≠0),dite_eq_right none]
    rfl
  have at246 : packedPoint P rfl table 246=((P.originalBucket .remainder 0 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=246 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (246:ℕ)≠0),dite_eq_right none]
    rfl
  have at276 : packedPoint P rfl table 276=((P.originalBucket .largeOrder 0 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=276 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (276:ℕ)≠0),dite_eq_right none]
    rfl
  have at270 : packedPoint P rfl table 270=((P.originalBucket .highPole 0 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=270 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (270:ℕ)≠0),dite_eq_right none]
    rfl
  have at264 : packedPoint P rfl table 264=((P.originalBucket .remainder 0 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=264 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (264:ℕ)≠0),dite_eq_right none]
    rfl
  have at666 : packedPoint P rfl table 666=P.scalar 666 := by
    have none : ¬∃ k,Table.positiveBeta0.tableSlot k=666 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta0.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (666:ℕ)≠0),dite_eq_right none]
    rfl
  simp only [at147,at149,at150,at152,at153,at154,at155,at8,at186,at180,at174,at204,at198,at192,at168,at162,at156,at222,at216,at210,at240,at234,at228,at258,at252,at246,at276,at270,at264,at666]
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
  try simp only [sum_fin3,sum_fin7,sum_fin32,sum_fin66,finiteSum24,finiteSum25,finiteSum27] at budget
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
  try rw [asNumeral32_29] at budget
  try rw [asNumeral66_29] at budget
  try rw [asNumeral32_28] at budget
  try rw [asNumeral66_28] at budget
  try rw [asNumeral32_27] at budget
  try rw [asNumeral66_27] at budget
  try rw [asNumeral27_26] at budget
  try rw [asNumeral32_26] at budget
  try rw [asNumeral66_26] at budget
  try rw [asNumeral27_25] at budget
  try rw [asNumeral32_25] at budget
  try rw [asNumeral66_25] at budget
  try rw [asNumeral25_24] at budget
  try rw [asNumeral27_24] at budget
  try rw [asNumeral32_24] at budget
  try rw [asNumeral66_24] at budget
  try rw [asNumeral24_23] at budget
  try rw [asNumeral25_23] at budget
  try rw [asNumeral27_23] at budget
  try rw [asNumeral32_23] at budget
  try rw [asNumeral66_23] at budget
  try rw [asNumeral24_22] at budget
  try rw [asNumeral25_22] at budget
  try rw [asNumeral27_22] at budget
  try rw [asNumeral32_22] at budget
  try rw [asNumeral66_22] at budget
  try rw [asNumeral24_21] at budget
  try rw [asNumeral25_21] at budget
  try rw [asNumeral27_21] at budget
  try rw [asNumeral32_21] at budget
  try rw [asNumeral66_21] at budget
  try rw [asNumeral24_20] at budget
  try rw [asNumeral25_20] at budget
  try rw [asNumeral27_20] at budget
  try rw [asNumeral32_20] at budget
  try rw [asNumeral66_20] at budget
  try rw [asNumeral24_19] at budget
  try rw [asNumeral25_19] at budget
  try rw [asNumeral27_19] at budget
  try rw [asNumeral32_19] at budget
  try rw [asNumeral66_19] at budget
  try rw [asNumeral24_18] at budget
  try rw [asNumeral25_18] at budget
  try rw [asNumeral27_18] at budget
  try rw [asNumeral32_18] at budget
  try rw [asNumeral66_18] at budget
  try rw [asNumeral24_17] at budget
  try rw [asNumeral25_17] at budget
  try rw [asNumeral27_17] at budget
  try rw [asNumeral32_17] at budget
  try rw [asNumeral66_17] at budget
  try rw [asNumeral24_16] at budget
  try rw [asNumeral25_16] at budget
  try rw [asNumeral27_16] at budget
  try rw [asNumeral32_16] at budget
  try rw [asNumeral66_16] at budget
  try rw [asNumeral24_15] at budget
  try rw [asNumeral25_15] at budget
  try rw [asNumeral27_15] at budget
  try rw [asNumeral32_15] at budget
  try rw [asNumeral66_15] at budget
  try rw [asNumeral24_14] at budget
  try rw [asNumeral25_14] at budget
  try rw [asNumeral27_14] at budget
  try rw [asNumeral32_14] at budget
  try rw [asNumeral66_14] at budget
  try rw [asNumeral24_13] at budget
  try rw [asNumeral25_13] at budget
  try rw [asNumeral27_13] at budget
  try rw [asNumeral32_13] at budget
  try rw [asNumeral66_13] at budget
  try rw [asNumeral24_12] at budget
  try rw [asNumeral25_12] at budget
  try rw [asNumeral27_12] at budget
  try rw [asNumeral32_12] at budget
  try rw [asNumeral66_12] at budget
  try rw [asNumeral24_11] at budget
  try rw [asNumeral25_11] at budget
  try rw [asNumeral27_11] at budget
  try rw [asNumeral32_11] at budget
  try rw [asNumeral66_11] at budget
  try rw [asNumeral24_10] at budget
  try rw [asNumeral25_10] at budget
  try rw [asNumeral27_10] at budget
  try rw [asNumeral32_10] at budget
  try rw [asNumeral66_10] at budget
  try rw [asNumeral24_9] at budget
  try rw [asNumeral25_9] at budget
  try rw [asNumeral27_9] at budget
  try rw [asNumeral32_9] at budget
  try rw [asNumeral66_9] at budget
  try rw [asNumeral24_8] at budget
  try rw [asNumeral25_8] at budget
  try rw [asNumeral27_8] at budget
  try rw [asNumeral32_8] at budget
  try rw [asNumeral66_8] at budget
  try rw [asNumeral24_7] at budget
  try rw [asNumeral25_7] at budget
  try rw [asNumeral27_7] at budget
  try rw [asNumeral32_7] at budget
  try rw [asNumeral66_7] at budget
  try rw [asNumeral7_6] at budget
  try rw [asNumeral24_6] at budget
  try rw [asNumeral25_6] at budget
  try rw [asNumeral27_6] at budget
  try rw [asNumeral32_6] at budget
  try rw [asNumeral66_6] at budget
  try rw [asNumeral7_5] at budget
  try rw [asNumeral24_5] at budget
  try rw [asNumeral25_5] at budget
  try rw [asNumeral27_5] at budget
  try rw [asNumeral32_5] at budget
  try rw [asNumeral66_5] at budget
  try rw [asNumeral7_4] at budget
  try rw [asNumeral24_4] at budget
  try rw [asNumeral25_4] at budget
  try rw [asNumeral27_4] at budget
  try rw [asNumeral32_4] at budget
  try rw [asNumeral66_4] at budget
  try rw [asNumeral7_3] at budget
  try rw [asNumeral24_3] at budget
  try rw [asNumeral25_3] at budget
  try rw [asNumeral27_3] at budget
  try rw [asNumeral32_3] at budget
  try rw [asNumeral66_3] at budget
  try rw [asNumeral3_2] at budget
  try rw [asNumeral7_2] at budget
  try rw [asNumeral24_2] at budget
  try rw [asNumeral25_2] at budget
  try rw [asNumeral27_2] at budget
  try rw [asNumeral32_2] at budget
  try rw [asNumeral66_2] at budget
  try rw [asNumeral3_1] at budget
  try rw [asNumeral7_1] at budget
  try rw [asNumeral24_1] at budget
  try rw [asNumeral25_1] at budget
  try rw [asNumeral27_1] at budget
  try rw [asNumeral32_1] at budget
  try rw [asNumeral66_1] at budget
  try simp only [knownExt0leading,knownExt0middle,knownExt0order,knownExt1leading,knownExt1middle,knownExt1order,knownExt2leading,knownExt2middle,knownExt2order,knownExt3leading,knownExt3middle,knownExt3order,knownExt4leading,knownExt4middle,knownExt4order,knownExt5leading,knownExt5middle,knownExt5order,knownExt6leading,knownExt6middle,knownExt6order,knownExt7leading,knownExt7middle,knownExt7order,knownExt8leading,knownExt8middle,knownExt8order,knownExt9leading,knownExt9middle,knownExt9order,knownExt10leading,knownExt10middle,knownExt10order,knownExt11leading,knownExt11middle,knownExt11order,knownExt12leading,knownExt12middle,knownExt12order,knownExt13leading,knownExt13middle,knownExt13order,knownExt14leading,knownExt14middle,knownExt14order,knownExt15leading,knownExt15middle,knownExt15order,knownExt16leading,knownExt16middle,knownExt16order,knownExt17leading,knownExt17middle,knownExt17order,knownExt18leading,knownExt18middle,knownExt18order,knownExt19leading,knownExt19middle,knownExt19order,knownExt20leading,knownExt20middle,knownExt20order,knownExt21leading,knownExt21middle,knownExt21order,knownExt22leading,knownExt22middle,knownExt22order,knownExt23leading,knownExt23middle,knownExt23order,knownExt24leading,knownExt24middle,knownExt24order,knownExt25leading,knownExt25middle,knownExt25order,knownExt26leading,knownExt26middle,knownExt26order,knownH0leading,knownH0middle,knownH0order,knownH1leading,knownH1middle,knownH1order,knownH2leading,knownH2middle,knownH2order,knownH3leading,knownH3middle,knownH3order,knownH4leading,knownH4middle,knownH4order,knownH5leading,knownH5middle,knownH5order,knownH6leading,knownH6middle,knownH6order,knownH7leading,knownH7middle,knownH7order,knownH8leading,knownH8middle,knownH8order,knownH9leading,knownH9middle,knownH9order,knownH10leading,knownH10middle,knownH10order,knownH11leading,knownH11middle,knownH11order,knownH12leading,knownH12middle,knownH12order,knownH13leading,knownH13middle,knownH13order,knownH14leading,knownH14middle,knownH14order,knownH15leading,knownH15middle,knownH15order,knownH16leading,knownH16middle,knownH16order,knownH17leading,knownH17middle,knownH17order,knownH18leading,knownH18middle,knownH18order,knownH19leading,knownH19middle,knownH19order,knownH20leading,knownH20middle,knownH20order,knownH21leading,knownH21middle,knownH21order,knownH22leading,knownH22middle,knownH22order,knownH23leading,knownH23middle,knownH23order,knownH24leading,knownH24middle,knownH24order,knownT0leading,knownT0middle,knownT0order,knownT1leading,knownT1middle,knownT1order,knownT2leading,knownT2middle,knownT2order,knownT3leading,knownT3middle,knownT3order,knownT4leading,knownT4middle,knownT4order,knownT5leading,knownT5middle,knownT5order,knownT6leading,knownT6middle,knownT6order,knownT7leading,knownT7middle,knownT7order,knownT8leading,knownT8middle,knownT8order,knownT9leading,knownT9middle,knownT9order,knownT10leading,knownT10middle,knownT10order,knownT11leading,knownT11middle,knownT11order,knownT12leading,knownT12middle,knownT12order,knownT13leading,knownT13middle,knownT13order,knownT14leading,knownT14middle,knownT14order,knownT15leading,knownT15middle,knownT15order,knownT16leading,knownT16middle,knownT16order,knownT17leading,knownT17middle,knownT17order,knownT18leading,knownT18middle,knownT18order,knownT19leading,knownT19middle,knownT19order,knownT20leading,knownT20middle,knownT20order,knownT21leading,knownT21middle,knownT21order,knownT22leading,knownT22middle,knownT22order,knownT23leading,knownT23middle,knownT23order,knownT24leading,knownT24middle,knownT24order,knownT25leading,knownT25middle,knownT25order,knownT26leading,knownT26middle,knownT26order,knownB0leading,knownB0middle,knownB0order,knownB1leading,knownB1middle,knownB1order,knownB2leading,knownB2middle,knownB2order,knownB3leading,knownB3middle,knownB3order,knownB4leading,knownB4middle,knownB4order,knownB5leading,knownB5middle,knownB5order,knownB6leading,knownB6middle,knownB6order,knownB7leading,knownB7middle,knownB7order,knownB8leading,knownB8middle,knownB8order,knownB9leading,knownB9middle,knownB9order,knownB10leading,knownB10middle,knownB10order,knownB11leading,knownB11middle,knownB11order,knownB12leading,knownB12middle,knownB12order,knownB13leading,knownB13middle,knownB13order,knownB14leading,knownB14middle,knownB14order,knownB15leading,knownB15middle,knownB15order,knownB16leading,knownB16middle,knownB16order,knownB17leading,knownB17middle,knownB17order,knownB18leading,knownB18middle,knownB18order,knownB19leading,knownB19middle,knownB19order,knownB20leading,knownB20middle,knownB20order,knownB21leading,knownB21middle,knownB21order,knownB22leading,knownB22middle,knownB22order,knownB23leading,knownB23middle,knownB23order] at budget
  try simp only [ordinalExt,ordinalH,ordinalT,ordinalB] at budget
  norm_num [AggregateWeights.measure,nodeShift,PositiveLedger.evenOrder,positiveRootBucketAt] at budget
  push_cast at budget
  linarith only [budget]
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint0

end Merged_BetaKernelPositiveModel0Wide645
