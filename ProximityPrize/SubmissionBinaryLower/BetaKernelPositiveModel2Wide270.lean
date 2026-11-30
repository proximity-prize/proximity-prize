import ProximityPrize.SubmissionBinaryLower.BetaKernelPositiveModel2Wide262
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint2
open BetaKernelPositiveModel2Rows
open scoped Classical BigOperators
set_option maxHeartbeats 8500000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

private theorem semanticWide270 (x : ℕ→ℚ) (one : x 0=1) (h : ((x 11) = (((-3 : ℚ) * (x 14)) + ((-3 : ℚ) * (x 15)) + ((-3 : ℚ) * (x 16)) + ((-3 : ℚ) * (x 17)) + ((-3 : ℚ) * (x 18)) + ((-3 : ℚ) * (x 19)) + ((-3 : ℚ) * (x 20)) + ((-3 : ℚ) * (x 21)) + ((-2 : ℚ) * (x 22)) + ((-2 : ℚ) * (x 23)) + ((-2 : ℚ) * (x 24)) + ((-2 : ℚ) * (x 25)) + ((-2 : ℚ) * (x 26)) + ((-2 : ℚ) * (x 27)) + ((-2 : ℚ) * (x 28)) + ((-1 : ℚ) * (x 29)) + ((-1 : ℚ) * (x 30)) + ((-1 : ℚ) * (x 31)) + ((-1 : ℚ) * (x 32)) + ((-1 : ℚ) * (x 33)) + ((-1 : ℚ) * (x 34)) + ((-1 : ℚ) * (x 35)) + (x 41) + (x 42) + (x 43) + (x 44) + (x 45) + ((2 : ℚ) * (x 46)) + ((2 : ℚ) * (x 47)) + ((3 : ℚ) * (x 48)) + ((3 : ℚ) * (x 49)) + ((4 : ℚ) * (x 50)) + ((5 : ℚ) * (x 51)) + ((6 : ℚ) * (x 52)) + ((7 : ℚ) * (x 53)) + ((8 : ℚ) * (x 54)) + (x 60) + (x 66) + (x 72) + (x 78) + (x 84) + (x 90) + (x 96) + (x 102) + (x 108) + ((-2 : ℚ) * (x 145)) + ((-2 : ℚ) * (x 146)) + ((-2 : ℚ) * (x 147)) + ((-2 : ℚ) * (x 148)) + ((-2 : ℚ) * (x 149)) + ((-2 : ℚ) * (x 150)) + ((-2 : ℚ) * (x 151)) + ((-2 : ℚ) * (x 152)) + ((-1 : ℚ) * (x 153)) + ((-1 : ℚ) * (x 154)) + ((-1 : ℚ) * (x 155)) + ((-1 : ℚ) * (x 156)) + ((-1 : ℚ) * (x 157)) + ((-1 : ℚ) * (x 158)) + (x 164) + (x 165) + (x 166) + (x 167) + (x 168) + ((2 : ℚ) * (x 169)) + ((2 : ℚ) * (x 170)) + ((2 : ℚ) * (x 171)) + ((3 : ℚ) * (x 172)) + ((3 : ℚ) * (x 173)) + ((4 : ℚ) * (x 174)) + ((5 : ℚ) * (x 175)) + ((5 : ℚ) * (x 176)) + ((6 : ℚ) * (x 177)) + ((7 : ℚ) * (x 178)) + ((7 : ℚ) * (x 179)) + ((8 : ℚ) * (x 180)) + (x 186) + (x 192) + (x 198) + (x 204) + (x 210) + (x 216) + (x 222) + (x 228) + (x 234) + (x 240) + (x 246) + (x 252) + (x 258) + (x 264) + (x 270) + (x 276) + (x 282) + (x 288) + (x 294) + (x 300) + (x 306) + ((-3 : ℚ) * (x 333)) + ((-3 : ℚ) * (x 334)) + ((-3 : ℚ) * (x 335)) + ((-3 : ℚ) * (x 336)) + ((-3 : ℚ) * (x 337)) + ((-3 : ℚ) * (x 338)) + ((-3 : ℚ) * (x 339)) + ((-3 : ℚ) * (x 340)) + ((-2 : ℚ) * (x 341)) + ((-2 : ℚ) * (x 342)) + ((-2 : ℚ) * (x 343)) + ((-2 : ℚ) * (x 344)) + ((-2 : ℚ) * (x 345)) + ((-2 : ℚ) * (x 346)) + ((-1 : ℚ) * (x 347)) + ((-1 : ℚ) * (x 348)) + ((-1 : ℚ) * (x 349)) + ((-1 : ℚ) * (x 350)) + ((-1 : ℚ) * (x 351)) + ((-1 : ℚ) * (x 352)) + (x 358) + (x 359) + (x 360) + ((2 : ℚ) * (x 361)) + ((2 : ℚ) * (x 362)) + ((3 : ℚ) * (x 363)) + ((4 : ℚ) * (x 364)) + ((4 : ℚ) * (x 365)) + ((5 : ℚ) * (x 366)) + ((6 : ℚ) * (x 367)) + ((6 : ℚ) * (x 368)) + ((7 : ℚ) * (x 369)) + ((8 : ℚ) * (x 370)) + ((8 : ℚ) * (x 371)) + (x 377) + (x 383) + (x 389) + (x 395) + (x 401) + (x 407) + (x 413) + (x 419) + (x 425) + (x 431) + (x 437) + (x 443) + (x 449) + (x 455) + (x 461) + (x 467) + (x 473) + (x 479) + (x 485) + (x 491) + (x 497) + ((-3 : ℚ) * (x 526)) + ((-3 : ℚ) * (x 527)) + ((-3 : ℚ) * (x 528)) + ((-3 : ℚ) * (x 529)) + ((-3 : ℚ) * (x 530)) + ((-3 : ℚ) * (x 531)) + ((-3 : ℚ) * (x 532)) + ((-3 : ℚ) * (x 533)) + ((-2 : ℚ) * (x 534)) + ((-2 : ℚ) * (x 535)) + ((-2 : ℚ) * (x 536)) + ((-2 : ℚ) * (x 537)) + ((-2 : ℚ) * (x 538)) + ((-2 : ℚ) * (x 539)) + ((-1 : ℚ) * (x 540)) + ((-1 : ℚ) * (x 541)) + ((-1 : ℚ) * (x 542)) + ((-1 : ℚ) * (x 543)) + ((-1 : ℚ) * (x 544)) + (x 550) + (x 551) + (x 552) + ((2 : ℚ) * (x 553)) + ((2 : ℚ) * (x 554)) + ((3 : ℚ) * (x 555)) + ((4 : ℚ) * (x 556)) + ((4 : ℚ) * (x 557)) + ((5 : ℚ) * (x 558)) + ((6 : ℚ) * (x 559)) + ((6 : ℚ) * (x 560)) + ((7 : ℚ) * (x 561)) + ((8 : ℚ) * (x 562)) + ((8 : ℚ) * (x 563)) + (x 569) + (x 575) + (x 581) + (x 587) + (x 593) + (x 599) + (x 605) + (x 611) + (x 617) + (x 623) + (x 629) + (x 635) + (x 641) + (x 647) + (x 653) + (x 659) + (x 665) + (x 671) + (x 677) + (x 683) + (x 689) + (x 8) + ((-1 : ℚ) * (x 109)) + ((-1 : ℚ) * (x 110)) + ((-1 : ℚ) * (x 111)) + ((-2 : ℚ) * (x 112)) + ((-2 : ℚ) * (x 113)) + ((-2 : ℚ) * (x 114)) + ((-3 : ℚ) * (x 115)) + ((-3 : ℚ) * (x 116)) + ((-3 : ℚ) * (x 117)) + ((-4 : ℚ) * (x 118)) + ((-4 : ℚ) * (x 119)) + ((-5 : ℚ) * (x 120)) + ((-5 : ℚ) * (x 121)) + ((-5 : ℚ) * (x 122)) + ((-6 : ℚ) * (x 123)) + ((-6 : ℚ) * (x 124)) + ((-7 : ℚ) * (x 125)) + ((-7 : ℚ) * (x 126)) + ((-7 : ℚ) * (x 127)) + ((-8 : ℚ) * (x 128)) + ((-8 : ℚ) * (x 129)) + ((-9 : ℚ) * (x 130)) + ((-9 : ℚ) * (x 131)) + ((-9 : ℚ) * (x 132)) + ((-10 : ℚ) * (x 133)) + ((-10 : ℚ) * (x 134)) + ((-10 : ℚ) * (x 135)) + ((-11 : ℚ) * (x 136)) + ((-11 : ℚ) * (x 137)) + ((-12 : ℚ) * (x 138)) + ((-12 : ℚ) * (x 139)) + ((-12 : ℚ) * (x 140)) + ((-1 : ℚ) * (x 143)) + ((-1 : ℚ) * (x 307)) + ((-2 : ℚ) * (x 308)) + ((-2 : ℚ) * (x 309)) + ((-3 : ℚ) * (x 310)) + ((-3 : ℚ) * (x 311)) + ((-3 : ℚ) * (x 312)) + ((-4 : ℚ) * (x 313)) + ((-5 : ℚ) * (x 314)) + ((-5 : ℚ) * (x 315)) + ((-6 : ℚ) * (x 316)) + ((-6 : ℚ) * (x 317)) + ((-6 : ℚ) * (x 318)) + ((-7 : ℚ) * (x 319)) + ((-8 : ℚ) * (x 320)) + ((-9 : ℚ) * (x 321)) + ((-9 : ℚ) * (x 322)) + ((-10 : ℚ) * (x 323)) + ((-10 : ℚ) * (x 324)) + ((-10 : ℚ) * (x 325)) + ((-11 : ℚ) * (x 326)) + ((-12 : ℚ) * (x 327)) + ((-12 : ℚ) * (x 328)) + ((-1 : ℚ) * (x 332)) + ((-1 : ℚ) * (x 498)) + ((-1 : ℚ) * (x 499)) + ((-2 : ℚ) * (x 500)) + ((-3 : ℚ) * (x 501)) + ((-3 : ℚ) * (x 502)) + ((-4 : ℚ) * (x 503)) + ((-4 : ℚ) * (x 504)) + ((-4 : ℚ) * (x 505)) + ((-5 : ℚ) * (x 506)) + ((-6 : ℚ) * (x 507)) + ((-6 : ℚ) * (x 508)) + ((-7 : ℚ) * (x 509)) + ((-7 : ℚ) * (x 510)) + ((-8 : ℚ) * (x 511)) + ((-8 : ℚ) * (x 512)) + ((-8 : ℚ) * (x 513)) + ((-9 : ℚ) * (x 514)) + ((-10 : ℚ) * (x 515)) + ((-10 : ℚ) * (x 516)) + ((-11 : ℚ) * (x 517)) + ((-11 : ℚ) * (x 518)) + ((-11 : ℚ) * (x 519)) + ((-12 : ℚ) * (x 520)) + ((-1 : ℚ) * (x 524)) + ((-1 : ℚ) * (x 690)) + ((-2 : ℚ) * (x 691)) + ((-3 : ℚ) * (x 692)) + ((-3 : ℚ) * (x 693)) + ((-4 : ℚ) * (x 694)) + ((-4 : ℚ) * (x 695)) + ((-4 : ℚ) * (x 696)) + ((-5 : ℚ) * (x 697)) + ((-6 : ℚ) * (x 698)) + ((-6 : ℚ) * (x 699)) + ((-7 : ℚ) * (x 700)) + ((-7 : ℚ) * (x 701)) + ((-7 : ℚ) * (x 702)) + ((-8 : ℚ) * (x 703)) + ((-9 : ℚ) * (x 704)) + ((-10 : ℚ) * (x 705)) + ((-10 : ℚ) * (x 706)) + ((-11 : ℚ) * (x 707)) + ((-11 : ℚ) * (x 708)) + ((-11 : ℚ) * (x 709)) + ((-12 : ℚ) * (x 710)) + ((-1 : ℚ) * (x 714))))) :
    positiveBeta2.Holds x 270 := by
  change r270.Holds x
  norm_num [r270,Row.Holds,Form.eval,one]
  linarith only [h]

theorem packedWide270 {v : Fin 4} (P : PackedInput v) (hm : v=2) (table : Fin 49→ℚ)
    (budget : P.scalar 11=((packedExteriorFold P (LevelOneRootColumn.order) ⟨0,0,0,0,1⟩+packedOriginalFold P (LevelOneRootColumn.order) ⟨0,0,0,0,1⟩ : ℤ):ℚ)+packedPoleR P+P.scalar 8) : positiveBeta2.Holds (packedPoint P hm table) 270 := by
  subst v
  apply semanticWide270 (packedPoint P rfl table) (Table.overlay_zero Table.positiveBeta2.tableSlot table (packedBase P rfl))
  change ((packedPoint P rfl table 11) = (((-3 : ℚ) * (packedPoint P rfl table 14)) + ((-3 : ℚ) * (packedPoint P rfl table 15)) + ((-3 : ℚ) * (packedPoint P rfl table 16)) + ((-3 : ℚ) * (packedPoint P rfl table 17)) + ((-3 : ℚ) * (packedPoint P rfl table 18)) + ((-3 : ℚ) * (packedPoint P rfl table 19)) + ((-3 : ℚ) * (packedPoint P rfl table 20)) + ((-3 : ℚ) * (packedPoint P rfl table 21)) + ((-2 : ℚ) * (packedPoint P rfl table 22)) + ((-2 : ℚ) * (packedPoint P rfl table 23)) + ((-2 : ℚ) * (packedPoint P rfl table 24)) + ((-2 : ℚ) * (packedPoint P rfl table 25)) + ((-2 : ℚ) * (packedPoint P rfl table 26)) + ((-2 : ℚ) * (packedPoint P rfl table 27)) + ((-2 : ℚ) * (packedPoint P rfl table 28)) + ((-1 : ℚ) * (packedPoint P rfl table 29)) + ((-1 : ℚ) * (packedPoint P rfl table 30)) + ((-1 : ℚ) * (packedPoint P rfl table 31)) + ((-1 : ℚ) * (packedPoint P rfl table 32)) + ((-1 : ℚ) * (packedPoint P rfl table 33)) + ((-1 : ℚ) * (packedPoint P rfl table 34)) + ((-1 : ℚ) * (packedPoint P rfl table 35)) + (packedPoint P rfl table 41) + (packedPoint P rfl table 42) + (packedPoint P rfl table 43) + (packedPoint P rfl table 44) + (packedPoint P rfl table 45) + ((2 : ℚ) * (packedPoint P rfl table 46)) + ((2 : ℚ) * (packedPoint P rfl table 47)) + ((3 : ℚ) * (packedPoint P rfl table 48)) + ((3 : ℚ) * (packedPoint P rfl table 49)) + ((4 : ℚ) * (packedPoint P rfl table 50)) + ((5 : ℚ) * (packedPoint P rfl table 51)) + ((6 : ℚ) * (packedPoint P rfl table 52)) + ((7 : ℚ) * (packedPoint P rfl table 53)) + ((8 : ℚ) * (packedPoint P rfl table 54)) + (packedPoint P rfl table 60) + (packedPoint P rfl table 66) + (packedPoint P rfl table 72) + (packedPoint P rfl table 78) + (packedPoint P rfl table 84) + (packedPoint P rfl table 90) + (packedPoint P rfl table 96) + (packedPoint P rfl table 102) + (packedPoint P rfl table 108) + ((-2 : ℚ) * (packedPoint P rfl table 145)) + ((-2 : ℚ) * (packedPoint P rfl table 146)) + ((-2 : ℚ) * (packedPoint P rfl table 147)) + ((-2 : ℚ) * (packedPoint P rfl table 148)) + ((-2 : ℚ) * (packedPoint P rfl table 149)) + ((-2 : ℚ) * (packedPoint P rfl table 150)) + ((-2 : ℚ) * (packedPoint P rfl table 151)) + ((-2 : ℚ) * (packedPoint P rfl table 152)) + ((-1 : ℚ) * (packedPoint P rfl table 153)) + ((-1 : ℚ) * (packedPoint P rfl table 154)) + ((-1 : ℚ) * (packedPoint P rfl table 155)) + ((-1 : ℚ) * (packedPoint P rfl table 156)) + ((-1 : ℚ) * (packedPoint P rfl table 157)) + ((-1 : ℚ) * (packedPoint P rfl table 158)) + (packedPoint P rfl table 164) + (packedPoint P rfl table 165) + (packedPoint P rfl table 166) + (packedPoint P rfl table 167) + (packedPoint P rfl table 168) + ((2 : ℚ) * (packedPoint P rfl table 169)) + ((2 : ℚ) * (packedPoint P rfl table 170)) + ((2 : ℚ) * (packedPoint P rfl table 171)) + ((3 : ℚ) * (packedPoint P rfl table 172)) + ((3 : ℚ) * (packedPoint P rfl table 173)) + ((4 : ℚ) * (packedPoint P rfl table 174)) + ((5 : ℚ) * (packedPoint P rfl table 175)) + ((5 : ℚ) * (packedPoint P rfl table 176)) + ((6 : ℚ) * (packedPoint P rfl table 177)) + ((7 : ℚ) * (packedPoint P rfl table 178)) + ((7 : ℚ) * (packedPoint P rfl table 179)) + ((8 : ℚ) * (packedPoint P rfl table 180)) + (packedPoint P rfl table 186) + (packedPoint P rfl table 192) + (packedPoint P rfl table 198) + (packedPoint P rfl table 204) + (packedPoint P rfl table 210) + (packedPoint P rfl table 216) + (packedPoint P rfl table 222) + (packedPoint P rfl table 228) + (packedPoint P rfl table 234) + (packedPoint P rfl table 240) + (packedPoint P rfl table 246) + (packedPoint P rfl table 252) + (packedPoint P rfl table 258) + (packedPoint P rfl table 264) + (packedPoint P rfl table 270) + (packedPoint P rfl table 276) + (packedPoint P rfl table 282) + (packedPoint P rfl table 288) + (packedPoint P rfl table 294) + (packedPoint P rfl table 300) + (packedPoint P rfl table 306) + ((-3 : ℚ) * (packedPoint P rfl table 333)) + ((-3 : ℚ) * (packedPoint P rfl table 334)) + ((-3 : ℚ) * (packedPoint P rfl table 335)) + ((-3 : ℚ) * (packedPoint P rfl table 336)) + ((-3 : ℚ) * (packedPoint P rfl table 337)) + ((-3 : ℚ) * (packedPoint P rfl table 338)) + ((-3 : ℚ) * (packedPoint P rfl table 339)) + ((-3 : ℚ) * (packedPoint P rfl table 340)) + ((-2 : ℚ) * (packedPoint P rfl table 341)) + ((-2 : ℚ) * (packedPoint P rfl table 342)) + ((-2 : ℚ) * (packedPoint P rfl table 343)) + ((-2 : ℚ) * (packedPoint P rfl table 344)) + ((-2 : ℚ) * (packedPoint P rfl table 345)) + ((-2 : ℚ) * (packedPoint P rfl table 346)) + ((-1 : ℚ) * (packedPoint P rfl table 347)) + ((-1 : ℚ) * (packedPoint P rfl table 348)) + ((-1 : ℚ) * (packedPoint P rfl table 349)) + ((-1 : ℚ) * (packedPoint P rfl table 350)) + ((-1 : ℚ) * (packedPoint P rfl table 351)) + ((-1 : ℚ) * (packedPoint P rfl table 352)) + (packedPoint P rfl table 358) + (packedPoint P rfl table 359) + (packedPoint P rfl table 360) + ((2 : ℚ) * (packedPoint P rfl table 361)) + ((2 : ℚ) * (packedPoint P rfl table 362)) + ((3 : ℚ) * (packedPoint P rfl table 363)) + ((4 : ℚ) * (packedPoint P rfl table 364)) + ((4 : ℚ) * (packedPoint P rfl table 365)) + ((5 : ℚ) * (packedPoint P rfl table 366)) + ((6 : ℚ) * (packedPoint P rfl table 367)) + ((6 : ℚ) * (packedPoint P rfl table 368)) + ((7 : ℚ) * (packedPoint P rfl table 369)) + ((8 : ℚ) * (packedPoint P rfl table 370)) + ((8 : ℚ) * (packedPoint P rfl table 371)) + (packedPoint P rfl table 377) + (packedPoint P rfl table 383) + (packedPoint P rfl table 389) + (packedPoint P rfl table 395) + (packedPoint P rfl table 401) + (packedPoint P rfl table 407) + (packedPoint P rfl table 413) + (packedPoint P rfl table 419) + (packedPoint P rfl table 425) + (packedPoint P rfl table 431) + (packedPoint P rfl table 437) + (packedPoint P rfl table 443) + (packedPoint P rfl table 449) + (packedPoint P rfl table 455) + (packedPoint P rfl table 461) + (packedPoint P rfl table 467) + (packedPoint P rfl table 473) + (packedPoint P rfl table 479) + (packedPoint P rfl table 485) + (packedPoint P rfl table 491) + (packedPoint P rfl table 497) + ((-3 : ℚ) * (packedPoint P rfl table 526)) + ((-3 : ℚ) * (packedPoint P rfl table 527)) + ((-3 : ℚ) * (packedPoint P rfl table 528)) + ((-3 : ℚ) * (packedPoint P rfl table 529)) + ((-3 : ℚ) * (packedPoint P rfl table 530)) + ((-3 : ℚ) * (packedPoint P rfl table 531)) + ((-3 : ℚ) * (packedPoint P rfl table 532)) + ((-3 : ℚ) * (packedPoint P rfl table 533)) + ((-2 : ℚ) * (packedPoint P rfl table 534)) + ((-2 : ℚ) * (packedPoint P rfl table 535)) + ((-2 : ℚ) * (packedPoint P rfl table 536)) + ((-2 : ℚ) * (packedPoint P rfl table 537)) + ((-2 : ℚ) * (packedPoint P rfl table 538)) + ((-2 : ℚ) * (packedPoint P rfl table 539)) + ((-1 : ℚ) * (packedPoint P rfl table 540)) + ((-1 : ℚ) * (packedPoint P rfl table 541)) + ((-1 : ℚ) * (packedPoint P rfl table 542)) + ((-1 : ℚ) * (packedPoint P rfl table 543)) + ((-1 : ℚ) * (packedPoint P rfl table 544)) + (packedPoint P rfl table 550) + (packedPoint P rfl table 551) + (packedPoint P rfl table 552) + ((2 : ℚ) * (packedPoint P rfl table 553)) + ((2 : ℚ) * (packedPoint P rfl table 554)) + ((3 : ℚ) * (packedPoint P rfl table 555)) + ((4 : ℚ) * (packedPoint P rfl table 556)) + ((4 : ℚ) * (packedPoint P rfl table 557)) + ((5 : ℚ) * (packedPoint P rfl table 558)) + ((6 : ℚ) * (packedPoint P rfl table 559)) + ((6 : ℚ) * (packedPoint P rfl table 560)) + ((7 : ℚ) * (packedPoint P rfl table 561)) + ((8 : ℚ) * (packedPoint P rfl table 562)) + ((8 : ℚ) * (packedPoint P rfl table 563)) + (packedPoint P rfl table 569) + (packedPoint P rfl table 575) + (packedPoint P rfl table 581) + (packedPoint P rfl table 587) + (packedPoint P rfl table 593) + (packedPoint P rfl table 599) + (packedPoint P rfl table 605) + (packedPoint P rfl table 611) + (packedPoint P rfl table 617) + (packedPoint P rfl table 623) + (packedPoint P rfl table 629) + (packedPoint P rfl table 635) + (packedPoint P rfl table 641) + (packedPoint P rfl table 647) + (packedPoint P rfl table 653) + (packedPoint P rfl table 659) + (packedPoint P rfl table 665) + (packedPoint P rfl table 671) + (packedPoint P rfl table 677) + (packedPoint P rfl table 683) + (packedPoint P rfl table 689) + (packedPoint P rfl table 8) + ((-1 : ℚ) * (packedPoint P rfl table 109)) + ((-1 : ℚ) * (packedPoint P rfl table 110)) + ((-1 : ℚ) * (packedPoint P rfl table 111)) + ((-2 : ℚ) * (packedPoint P rfl table 112)) + ((-2 : ℚ) * (packedPoint P rfl table 113)) + ((-2 : ℚ) * (packedPoint P rfl table 114)) + ((-3 : ℚ) * (packedPoint P rfl table 115)) + ((-3 : ℚ) * (packedPoint P rfl table 116)) + ((-3 : ℚ) * (packedPoint P rfl table 117)) + ((-4 : ℚ) * (packedPoint P rfl table 118)) + ((-4 : ℚ) * (packedPoint P rfl table 119)) + ((-5 : ℚ) * (packedPoint P rfl table 120)) + ((-5 : ℚ) * (packedPoint P rfl table 121)) + ((-5 : ℚ) * (packedPoint P rfl table 122)) + ((-6 : ℚ) * (packedPoint P rfl table 123)) + ((-6 : ℚ) * (packedPoint P rfl table 124)) + ((-7 : ℚ) * (packedPoint P rfl table 125)) + ((-7 : ℚ) * (packedPoint P rfl table 126)) + ((-7 : ℚ) * (packedPoint P rfl table 127)) + ((-8 : ℚ) * (packedPoint P rfl table 128)) + ((-8 : ℚ) * (packedPoint P rfl table 129)) + ((-9 : ℚ) * (packedPoint P rfl table 130)) + ((-9 : ℚ) * (packedPoint P rfl table 131)) + ((-9 : ℚ) * (packedPoint P rfl table 132)) + ((-10 : ℚ) * (packedPoint P rfl table 133)) + ((-10 : ℚ) * (packedPoint P rfl table 134)) + ((-10 : ℚ) * (packedPoint P rfl table 135)) + ((-11 : ℚ) * (packedPoint P rfl table 136)) + ((-11 : ℚ) * (packedPoint P rfl table 137)) + ((-12 : ℚ) * (packedPoint P rfl table 138)) + ((-12 : ℚ) * (packedPoint P rfl table 139)) + ((-12 : ℚ) * (packedPoint P rfl table 140)) + ((-1 : ℚ) * (packedPoint P rfl table 143)) + ((-1 : ℚ) * (packedPoint P rfl table 307)) + ((-2 : ℚ) * (packedPoint P rfl table 308)) + ((-2 : ℚ) * (packedPoint P rfl table 309)) + ((-3 : ℚ) * (packedPoint P rfl table 310)) + ((-3 : ℚ) * (packedPoint P rfl table 311)) + ((-3 : ℚ) * (packedPoint P rfl table 312)) + ((-4 : ℚ) * (packedPoint P rfl table 313)) + ((-5 : ℚ) * (packedPoint P rfl table 314)) + ((-5 : ℚ) * (packedPoint P rfl table 315)) + ((-6 : ℚ) * (packedPoint P rfl table 316)) + ((-6 : ℚ) * (packedPoint P rfl table 317)) + ((-6 : ℚ) * (packedPoint P rfl table 318)) + ((-7 : ℚ) * (packedPoint P rfl table 319)) + ((-8 : ℚ) * (packedPoint P rfl table 320)) + ((-9 : ℚ) * (packedPoint P rfl table 321)) + ((-9 : ℚ) * (packedPoint P rfl table 322)) + ((-10 : ℚ) * (packedPoint P rfl table 323)) + ((-10 : ℚ) * (packedPoint P rfl table 324)) + ((-10 : ℚ) * (packedPoint P rfl table 325)) + ((-11 : ℚ) * (packedPoint P rfl table 326)) + ((-12 : ℚ) * (packedPoint P rfl table 327)) + ((-12 : ℚ) * (packedPoint P rfl table 328)) + ((-1 : ℚ) * (packedPoint P rfl table 332)) + ((-1 : ℚ) * (packedPoint P rfl table 498)) + ((-1 : ℚ) * (packedPoint P rfl table 499)) + ((-2 : ℚ) * (packedPoint P rfl table 500)) + ((-3 : ℚ) * (packedPoint P rfl table 501)) + ((-3 : ℚ) * (packedPoint P rfl table 502)) + ((-4 : ℚ) * (packedPoint P rfl table 503)) + ((-4 : ℚ) * (packedPoint P rfl table 504)) + ((-4 : ℚ) * (packedPoint P rfl table 505)) + ((-5 : ℚ) * (packedPoint P rfl table 506)) + ((-6 : ℚ) * (packedPoint P rfl table 507)) + ((-6 : ℚ) * (packedPoint P rfl table 508)) + ((-7 : ℚ) * (packedPoint P rfl table 509)) + ((-7 : ℚ) * (packedPoint P rfl table 510)) + ((-8 : ℚ) * (packedPoint P rfl table 511)) + ((-8 : ℚ) * (packedPoint P rfl table 512)) + ((-8 : ℚ) * (packedPoint P rfl table 513)) + ((-9 : ℚ) * (packedPoint P rfl table 514)) + ((-10 : ℚ) * (packedPoint P rfl table 515)) + ((-10 : ℚ) * (packedPoint P rfl table 516)) + ((-11 : ℚ) * (packedPoint P rfl table 517)) + ((-11 : ℚ) * (packedPoint P rfl table 518)) + ((-11 : ℚ) * (packedPoint P rfl table 519)) + ((-12 : ℚ) * (packedPoint P rfl table 520)) + ((-1 : ℚ) * (packedPoint P rfl table 524)) + ((-1 : ℚ) * (packedPoint P rfl table 690)) + ((-2 : ℚ) * (packedPoint P rfl table 691)) + ((-3 : ℚ) * (packedPoint P rfl table 692)) + ((-3 : ℚ) * (packedPoint P rfl table 693)) + ((-4 : ℚ) * (packedPoint P rfl table 694)) + ((-4 : ℚ) * (packedPoint P rfl table 695)) + ((-4 : ℚ) * (packedPoint P rfl table 696)) + ((-5 : ℚ) * (packedPoint P rfl table 697)) + ((-6 : ℚ) * (packedPoint P rfl table 698)) + ((-6 : ℚ) * (packedPoint P rfl table 699)) + ((-7 : ℚ) * (packedPoint P rfl table 700)) + ((-7 : ℚ) * (packedPoint P rfl table 701)) + ((-7 : ℚ) * (packedPoint P rfl table 702)) + ((-8 : ℚ) * (packedPoint P rfl table 703)) + ((-9 : ℚ) * (packedPoint P rfl table 704)) + ((-10 : ℚ) * (packedPoint P rfl table 705)) + ((-10 : ℚ) * (packedPoint P rfl table 706)) + ((-11 : ℚ) * (packedPoint P rfl table 707)) + ((-11 : ℚ) * (packedPoint P rfl table 708)) + ((-11 : ℚ) * (packedPoint P rfl table 709)) + ((-12 : ℚ) * (packedPoint P rfl table 710)) + ((-1 : ℚ) * (packedPoint P rfl table 714))))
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
  have at528 : packedPoint P rfl table 528=(P.nodeColumn .B ⟨2,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=528 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (528:ℕ)≠0),dite_eq_right none]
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
  have at307 : packedPoint P rfl table 307=(P.nodePole (nodePaletteIndex 0) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=307 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (307:ℕ)≠0),dite_eq_right none]
    rfl
  have at308 : packedPoint P rfl table 308=(P.nodePole (nodePaletteIndex 1) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=308 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (308:ℕ)≠0),dite_eq_right none]
    rfl
  have at317 : packedPoint P rfl table 317=(P.nodePole (nodePaletteIndex 10) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=317 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (317:ℕ)≠0),dite_eq_right none]
    rfl
  have at318 : packedPoint P rfl table 318=(P.nodePole (nodePaletteIndex 11) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=318 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (318:ℕ)≠0),dite_eq_right none]
    rfl
  have at319 : packedPoint P rfl table 319=(P.nodePole (nodePaletteIndex 12) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=319 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (319:ℕ)≠0),dite_eq_right none]
    rfl
  have at320 : packedPoint P rfl table 320=(P.nodePole (nodePaletteIndex 13) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=320 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (320:ℕ)≠0),dite_eq_right none]
    rfl
  have at321 : packedPoint P rfl table 321=(P.nodePole (nodePaletteIndex 14) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=321 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (321:ℕ)≠0),dite_eq_right none]
    rfl
  have at322 : packedPoint P rfl table 322=(P.nodePole (nodePaletteIndex 15) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=322 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (322:ℕ)≠0),dite_eq_right none]
    rfl
  have at323 : packedPoint P rfl table 323=(P.nodePole (nodePaletteIndex 16) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=323 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (323:ℕ)≠0),dite_eq_right none]
    rfl
  have at324 : packedPoint P rfl table 324=(P.nodePole (nodePaletteIndex 17) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=324 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (324:ℕ)≠0),dite_eq_right none]
    rfl
  have at325 : packedPoint P rfl table 325=(P.nodePole (nodePaletteIndex 18) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=325 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (325:ℕ)≠0),dite_eq_right none]
    rfl
  have at326 : packedPoint P rfl table 326=(P.nodePole (nodePaletteIndex 19) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=326 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (326:ℕ)≠0),dite_eq_right none]
    rfl
  have at309 : packedPoint P rfl table 309=(P.nodePole (nodePaletteIndex 2) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=309 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (309:ℕ)≠0),dite_eq_right none]
    rfl
  have at327 : packedPoint P rfl table 327=(P.nodePole (nodePaletteIndex 20) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=327 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (327:ℕ)≠0),dite_eq_right none]
    rfl
  have at328 : packedPoint P rfl table 328=(P.nodePole (nodePaletteIndex 21) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=328 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (328:ℕ)≠0),dite_eq_right none]
    rfl
  have at310 : packedPoint P rfl table 310=(P.nodePole (nodePaletteIndex 3) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=310 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (310:ℕ)≠0),dite_eq_right none]
    rfl
  have at311 : packedPoint P rfl table 311=(P.nodePole (nodePaletteIndex 4) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=311 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (311:ℕ)≠0),dite_eq_right none]
    rfl
  have at312 : packedPoint P rfl table 312=(P.nodePole (nodePaletteIndex 5) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=312 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (312:ℕ)≠0),dite_eq_right none]
    rfl
  have at313 : packedPoint P rfl table 313=(P.nodePole (nodePaletteIndex 6) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=313 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (313:ℕ)≠0),dite_eq_right none]
    rfl
  have at314 : packedPoint P rfl table 314=(P.nodePole (nodePaletteIndex 7) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=314 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (314:ℕ)≠0),dite_eq_right none]
    rfl
  have at315 : packedPoint P rfl table 315=(P.nodePole (nodePaletteIndex 8) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=315 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (315:ℕ)≠0),dite_eq_right none]
    rfl
  have at316 : packedPoint P rfl table 316=(P.nodePole (nodePaletteIndex 9) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=316 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (316:ℕ)≠0),dite_eq_right none]
    rfl
  have at498 : packedPoint P rfl table 498=(P.nodePole (nodePaletteIndex 22) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=498 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (498:ℕ)≠0),dite_eq_right none]
    rfl
  have at499 : packedPoint P rfl table 499=(P.nodePole (nodePaletteIndex 23) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=499 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (499:ℕ)≠0),dite_eq_right none]
    rfl
  have at508 : packedPoint P rfl table 508=(P.nodePole (nodePaletteIndex 32) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=508 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (508:ℕ)≠0),dite_eq_right none]
    rfl
  have at509 : packedPoint P rfl table 509=(P.nodePole (nodePaletteIndex 33) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=509 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (509:ℕ)≠0),dite_eq_right none]
    rfl
  have at510 : packedPoint P rfl table 510=(P.nodePole (nodePaletteIndex 34) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=510 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (510:ℕ)≠0),dite_eq_right none]
    rfl
  have at511 : packedPoint P rfl table 511=(P.nodePole (nodePaletteIndex 35) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=511 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (511:ℕ)≠0),dite_eq_right none]
    rfl
  have at512 : packedPoint P rfl table 512=(P.nodePole (nodePaletteIndex 36) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=512 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (512:ℕ)≠0),dite_eq_right none]
    rfl
  have at513 : packedPoint P rfl table 513=(P.nodePole (nodePaletteIndex 37) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=513 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (513:ℕ)≠0),dite_eq_right none]
    rfl
  have at514 : packedPoint P rfl table 514=(P.nodePole (nodePaletteIndex 38) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=514 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (514:ℕ)≠0),dite_eq_right none]
    rfl
  have at515 : packedPoint P rfl table 515=(P.nodePole (nodePaletteIndex 39) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=515 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (515:ℕ)≠0),dite_eq_right none]
    rfl
  have at516 : packedPoint P rfl table 516=(P.nodePole (nodePaletteIndex 40) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=516 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (516:ℕ)≠0),dite_eq_right none]
    rfl
  have at517 : packedPoint P rfl table 517=(P.nodePole (nodePaletteIndex 41) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=517 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (517:ℕ)≠0),dite_eq_right none]
    rfl
  have at500 : packedPoint P rfl table 500=(P.nodePole (nodePaletteIndex 24) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=500 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (500:ℕ)≠0),dite_eq_right none]
    rfl
  have at518 : packedPoint P rfl table 518=(P.nodePole (nodePaletteIndex 42) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=518 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (518:ℕ)≠0),dite_eq_right none]
    rfl
  have at519 : packedPoint P rfl table 519=(P.nodePole (nodePaletteIndex 43) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=519 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (519:ℕ)≠0),dite_eq_right none]
    rfl
  have at520 : packedPoint P rfl table 520=(P.nodePole (nodePaletteIndex 44) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=520 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (520:ℕ)≠0),dite_eq_right none]
    rfl
  have at501 : packedPoint P rfl table 501=(P.nodePole (nodePaletteIndex 25) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=501 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (501:ℕ)≠0),dite_eq_right none]
    rfl
  have at502 : packedPoint P rfl table 502=(P.nodePole (nodePaletteIndex 26) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=502 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (502:ℕ)≠0),dite_eq_right none]
    rfl
  have at503 : packedPoint P rfl table 503=(P.nodePole (nodePaletteIndex 27) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=503 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (503:ℕ)≠0),dite_eq_right none]
    rfl
  have at504 : packedPoint P rfl table 504=(P.nodePole (nodePaletteIndex 28) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=504 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (504:ℕ)≠0),dite_eq_right none]
    rfl
  have at505 : packedPoint P rfl table 505=(P.nodePole (nodePaletteIndex 29) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=505 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (505:ℕ)≠0),dite_eq_right none]
    rfl
  have at506 : packedPoint P rfl table 506=(P.nodePole (nodePaletteIndex 30) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=506 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (506:ℕ)≠0),dite_eq_right none]
    rfl
  have at507 : packedPoint P rfl table 507=(P.nodePole (nodePaletteIndex 31) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=507 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (507:ℕ)≠0),dite_eq_right none]
    rfl
  have at714 : packedPoint P rfl table 714=((P.originalBig 2).pole:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=714 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (714:ℕ)≠0),dite_eq_right none]
    rfl
  have at332 : packedPoint P rfl table 332=((P.originalBig 0).pole:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=332 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (332:ℕ)≠0),dite_eq_right none]
    rfl
  have at524 : packedPoint P rfl table 524=((P.originalBig 1).pole:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=524 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (524:ℕ)≠0),dite_eq_right none]
    rfl
  have at143 : packedPoint P rfl table 143=(P.exteriorBig.pole:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=143 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (143:ℕ)≠0),dite_eq_right none]
    rfl
  have at8 : packedPoint P rfl table 8=P.scalar 8 := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=8 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (8:ℕ)≠0),dite_eq_right none]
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
  have at109 : packedPoint P rfl table 109=(P.extPole 0 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=109 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (109:ℕ)≠0),dite_eq_right none]
    rfl
  have at110 : packedPoint P rfl table 110=(P.extPole 1 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=110 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (110:ℕ)≠0),dite_eq_right none]
    rfl
  have at119 : packedPoint P rfl table 119=(P.extPole 10 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=119 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (119:ℕ)≠0),dite_eq_right none]
    rfl
  have at120 : packedPoint P rfl table 120=(P.extPole 11 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=120 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (120:ℕ)≠0),dite_eq_right none]
    rfl
  have at121 : packedPoint P rfl table 121=(P.extPole 12 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=121 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (121:ℕ)≠0),dite_eq_right none]
    rfl
  have at122 : packedPoint P rfl table 122=(P.extPole 13 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=122 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (122:ℕ)≠0),dite_eq_right none]
    rfl
  have at123 : packedPoint P rfl table 123=(P.extPole 14 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=123 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (123:ℕ)≠0),dite_eq_right none]
    rfl
  have at124 : packedPoint P rfl table 124=(P.extPole 15 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=124 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (124:ℕ)≠0),dite_eq_right none]
    rfl
  have at125 : packedPoint P rfl table 125=(P.extPole 16 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=125 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (125:ℕ)≠0),dite_eq_right none]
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
  have at128 : packedPoint P rfl table 128=(P.extPole 19 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=128 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (128:ℕ)≠0),dite_eq_right none]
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
  have at130 : packedPoint P rfl table 130=(P.extPole 21 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=130 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (130:ℕ)≠0),dite_eq_right none]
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
  have at133 : packedPoint P rfl table 133=(P.extPole 24 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=133 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (133:ℕ)≠0),dite_eq_right none]
    rfl
  have at134 : packedPoint P rfl table 134=(P.extPole 25 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=134 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (134:ℕ)≠0),dite_eq_right none]
    rfl
  have at135 : packedPoint P rfl table 135=(P.extPole 26 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=135 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (135:ℕ)≠0),dite_eq_right none]
    rfl
  have at136 : packedPoint P rfl table 136=(P.extPole 27 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=136 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (136:ℕ)≠0),dite_eq_right none]
    rfl
  have at137 : packedPoint P rfl table 137=(P.extPole 28 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=137 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (137:ℕ)≠0),dite_eq_right none]
    rfl
  have at138 : packedPoint P rfl table 138=(P.extPole 29 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=138 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (138:ℕ)≠0),dite_eq_right none]
    rfl
  have at112 : packedPoint P rfl table 112=(P.extPole 3 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=112 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (112:ℕ)≠0),dite_eq_right none]
    rfl
  have at139 : packedPoint P rfl table 139=(P.extPole 30 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=139 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (139:ℕ)≠0),dite_eq_right none]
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
  have at115 : packedPoint P rfl table 115=(P.extPole 6 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=115 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (115:ℕ)≠0),dite_eq_right none]
    rfl
  have at116 : packedPoint P rfl table 116=(P.extPole 7 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=116 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (116:ℕ)≠0),dite_eq_right none]
    rfl
  have at117 : packedPoint P rfl table 117=(P.extPole 8 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=117 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (117:ℕ)≠0),dite_eq_right none]
    rfl
  have at118 : packedPoint P rfl table 118=(P.extPole 9 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=118 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (118:ℕ)≠0),dite_eq_right none]
    rfl
  have at599 : packedPoint P rfl table 599=((P.originalBucket .largeOrder 2 1).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=599 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (599:ℕ)≠0),dite_eq_right none]
    rfl
  have at593 : packedPoint P rfl table 593=((P.originalBucket .highPole 2 1).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=593 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (593:ℕ)≠0),dite_eq_right none]
    rfl
  have at587 : packedPoint P rfl table 587=((P.originalBucket .remainder 2 1).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=587 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (587:ℕ)≠0),dite_eq_right none]
    rfl
  have at617 : packedPoint P rfl table 617=((P.originalBucket .largeOrder 2 2).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=617 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (617:ℕ)≠0),dite_eq_right none]
    rfl
  have at611 : packedPoint P rfl table 611=((P.originalBucket .highPole 2 2).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=611 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (611:ℕ)≠0),dite_eq_right none]
    rfl
  have at605 : packedPoint P rfl table 605=((P.originalBucket .remainder 2 2).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=605 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (605:ℕ)≠0),dite_eq_right none]
    rfl
  have at635 : packedPoint P rfl table 635=((P.originalBucket .largeOrder 2 3).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=635 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (635:ℕ)≠0),dite_eq_right none]
    rfl
  have at629 : packedPoint P rfl table 629=((P.originalBucket .highPole 2 3).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=629 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (629:ℕ)≠0),dite_eq_right none]
    rfl
  have at623 : packedPoint P rfl table 623=((P.originalBucket .remainder 2 3).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=623 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (623:ℕ)≠0),dite_eq_right none]
    rfl
  have at653 : packedPoint P rfl table 653=((P.originalBucket .largeOrder 2 4).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=653 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (653:ℕ)≠0),dite_eq_right none]
    rfl
  have at647 : packedPoint P rfl table 647=((P.originalBucket .highPole 2 4).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=647 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (647:ℕ)≠0),dite_eq_right none]
    rfl
  have at641 : packedPoint P rfl table 641=((P.originalBucket .remainder 2 4).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=641 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (641:ℕ)≠0),dite_eq_right none]
    rfl
  have at671 : packedPoint P rfl table 671=((P.originalBucket .largeOrder 2 5).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=671 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (671:ℕ)≠0),dite_eq_right none]
    rfl
  have at665 : packedPoint P rfl table 665=((P.originalBucket .highPole 2 5).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=665 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (665:ℕ)≠0),dite_eq_right none]
    rfl
  have at659 : packedPoint P rfl table 659=((P.originalBucket .remainder 2 5).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=659 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (659:ℕ)≠0),dite_eq_right none]
    rfl
  have at689 : packedPoint P rfl table 689=((P.originalBucket .largeOrder 2 6).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=689 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (689:ℕ)≠0),dite_eq_right none]
    rfl
  have at683 : packedPoint P rfl table 683=((P.originalBucket .highPole 2 6).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=683 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (683:ℕ)≠0),dite_eq_right none]
    rfl
  have at677 : packedPoint P rfl table 677=((P.originalBucket .remainder 2 6).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=677 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (677:ℕ)≠0),dite_eq_right none]
    rfl
  have at581 : packedPoint P rfl table 581=((P.originalBucket .largeOrder 2 0).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=581 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (581:ℕ)≠0),dite_eq_right none]
    rfl
  have at575 : packedPoint P rfl table 575=((P.originalBucket .highPole 2 0).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=575 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (575:ℕ)≠0),dite_eq_right none]
    rfl
  have at569 : packedPoint P rfl table 569=((P.originalBucket .remainder 2 0).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=569 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (569:ℕ)≠0),dite_eq_right none]
    rfl
  have at216 : packedPoint P rfl table 216=((P.originalBucket .largeOrder 0 1).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=216 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (216:ℕ)≠0),dite_eq_right none]
    rfl
  have at210 : packedPoint P rfl table 210=((P.originalBucket .highPole 0 1).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=210 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (210:ℕ)≠0),dite_eq_right none]
    rfl
  have at204 : packedPoint P rfl table 204=((P.originalBucket .remainder 0 1).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=204 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (204:ℕ)≠0),dite_eq_right none]
    rfl
  have at234 : packedPoint P rfl table 234=((P.originalBucket .largeOrder 0 2).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=234 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (234:ℕ)≠0),dite_eq_right none]
    rfl
  have at228 : packedPoint P rfl table 228=((P.originalBucket .highPole 0 2).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=228 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (228:ℕ)≠0),dite_eq_right none]
    rfl
  have at222 : packedPoint P rfl table 222=((P.originalBucket .remainder 0 2).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=222 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (222:ℕ)≠0),dite_eq_right none]
    rfl
  have at198 : packedPoint P rfl table 198=((P.originalBucket .largeOrder 0 0).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=198 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (198:ℕ)≠0),dite_eq_right none]
    rfl
  have at192 : packedPoint P rfl table 192=((P.originalBucket .highPole 0 0).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=192 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (192:ℕ)≠0),dite_eq_right none]
    rfl
  have at186 : packedPoint P rfl table 186=((P.originalBucket .remainder 0 0).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=186 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (186:ℕ)≠0),dite_eq_right none]
    rfl
  have at252 : packedPoint P rfl table 252=((P.originalBucket .largeOrder 0 3).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=252 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (252:ℕ)≠0),dite_eq_right none]
    rfl
  have at246 : packedPoint P rfl table 246=((P.originalBucket .highPole 0 3).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=246 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (246:ℕ)≠0),dite_eq_right none]
    rfl
  have at240 : packedPoint P rfl table 240=((P.originalBucket .remainder 0 3).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=240 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (240:ℕ)≠0),dite_eq_right none]
    rfl
  have at270 : packedPoint P rfl table 270=((P.originalBucket .largeOrder 0 4).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=270 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (270:ℕ)≠0),dite_eq_right none]
    rfl
  have at264 : packedPoint P rfl table 264=((P.originalBucket .highPole 0 4).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=264 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (264:ℕ)≠0),dite_eq_right none]
    rfl
  have at258 : packedPoint P rfl table 258=((P.originalBucket .remainder 0 4).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=258 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (258:ℕ)≠0),dite_eq_right none]
    rfl
  have at288 : packedPoint P rfl table 288=((P.originalBucket .largeOrder 0 5).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=288 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (288:ℕ)≠0),dite_eq_right none]
    rfl
  have at282 : packedPoint P rfl table 282=((P.originalBucket .highPole 0 5).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=282 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (282:ℕ)≠0),dite_eq_right none]
    rfl
  have at276 : packedPoint P rfl table 276=((P.originalBucket .remainder 0 5).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=276 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (276:ℕ)≠0),dite_eq_right none]
    rfl
  have at306 : packedPoint P rfl table 306=((P.originalBucket .largeOrder 0 6).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=306 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (306:ℕ)≠0),dite_eq_right none]
    rfl
  have at300 : packedPoint P rfl table 300=((P.originalBucket .highPole 0 6).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=300 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (300:ℕ)≠0),dite_eq_right none]
    rfl
  have at294 : packedPoint P rfl table 294=((P.originalBucket .remainder 0 6).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=294 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (294:ℕ)≠0),dite_eq_right none]
    rfl
  have at407 : packedPoint P rfl table 407=((P.originalBucket .largeOrder 1 1).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=407 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (407:ℕ)≠0),dite_eq_right none]
    rfl
  have at401 : packedPoint P rfl table 401=((P.originalBucket .highPole 1 1).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=401 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (401:ℕ)≠0),dite_eq_right none]
    rfl
  have at395 : packedPoint P rfl table 395=((P.originalBucket .remainder 1 1).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=395 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (395:ℕ)≠0),dite_eq_right none]
    rfl
  have at425 : packedPoint P rfl table 425=((P.originalBucket .largeOrder 1 2).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=425 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (425:ℕ)≠0),dite_eq_right none]
    rfl
  have at419 : packedPoint P rfl table 419=((P.originalBucket .highPole 1 2).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=419 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (419:ℕ)≠0),dite_eq_right none]
    rfl
  have at413 : packedPoint P rfl table 413=((P.originalBucket .remainder 1 2).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=413 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (413:ℕ)≠0),dite_eq_right none]
    rfl
  have at389 : packedPoint P rfl table 389=((P.originalBucket .largeOrder 1 0).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=389 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (389:ℕ)≠0),dite_eq_right none]
    rfl
  have at383 : packedPoint P rfl table 383=((P.originalBucket .highPole 1 0).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=383 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (383:ℕ)≠0),dite_eq_right none]
    rfl
  have at377 : packedPoint P rfl table 377=((P.originalBucket .remainder 1 0).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=377 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (377:ℕ)≠0),dite_eq_right none]
    rfl
  have at443 : packedPoint P rfl table 443=((P.originalBucket .largeOrder 1 3).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=443 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (443:ℕ)≠0),dite_eq_right none]
    rfl
  have at437 : packedPoint P rfl table 437=((P.originalBucket .highPole 1 3).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=437 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (437:ℕ)≠0),dite_eq_right none]
    rfl
  have at431 : packedPoint P rfl table 431=((P.originalBucket .remainder 1 3).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=431 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (431:ℕ)≠0),dite_eq_right none]
    rfl
  have at461 : packedPoint P rfl table 461=((P.originalBucket .largeOrder 1 4).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=461 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (461:ℕ)≠0),dite_eq_right none]
    rfl
  have at455 : packedPoint P rfl table 455=((P.originalBucket .highPole 1 4).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=455 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (455:ℕ)≠0),dite_eq_right none]
    rfl
  have at449 : packedPoint P rfl table 449=((P.originalBucket .remainder 1 4).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=449 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (449:ℕ)≠0),dite_eq_right none]
    rfl
  have at479 : packedPoint P rfl table 479=((P.originalBucket .largeOrder 1 5).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=479 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (479:ℕ)≠0),dite_eq_right none]
    rfl
  have at473 : packedPoint P rfl table 473=((P.originalBucket .highPole 1 5).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=473 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (473:ℕ)≠0),dite_eq_right none]
    rfl
  have at467 : packedPoint P rfl table 467=((P.originalBucket .remainder 1 5).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=467 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (467:ℕ)≠0),dite_eq_right none]
    rfl
  have at497 : packedPoint P rfl table 497=((P.originalBucket .largeOrder 1 6).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=497 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (497:ℕ)≠0),dite_eq_right none]
    rfl
  have at491 : packedPoint P rfl table 491=((P.originalBucket .highPole 1 6).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=491 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (491:ℕ)≠0),dite_eq_right none]
    rfl
  have at485 : packedPoint P rfl table 485=((P.originalBucket .remainder 1 6).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=485 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (485:ℕ)≠0),dite_eq_right none]
    rfl
  have at72 : packedPoint P rfl table 72=((P.exteriorBucket .largeOrder 0).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=72 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (72:ℕ)≠0),dite_eq_right none]
    rfl
  have at90 : packedPoint P rfl table 90=((P.exteriorBucket .largeOrder 1).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=90 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (90:ℕ)≠0),dite_eq_right none]
    rfl
  have at108 : packedPoint P rfl table 108=((P.exteriorBucket .largeOrder 2).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=108 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (108:ℕ)≠0),dite_eq_right none]
    rfl
  have at66 : packedPoint P rfl table 66=((P.exteriorBucket .highPole 0).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=66 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (66:ℕ)≠0),dite_eq_right none]
    rfl
  have at84 : packedPoint P rfl table 84=((P.exteriorBucket .highPole 1).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=84 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (84:ℕ)≠0),dite_eq_right none]
    rfl
  have at102 : packedPoint P rfl table 102=((P.exteriorBucket .highPole 2).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=102 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (102:ℕ)≠0),dite_eq_right none]
    rfl
  have at60 : packedPoint P rfl table 60=((P.exteriorBucket .remainder 0).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=60 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (60:ℕ)≠0),dite_eq_right none]
    rfl
  have at78 : packedPoint P rfl table 78=((P.exteriorBucket .remainder 1).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=78 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (78:ℕ)≠0),dite_eq_right none]
    rfl
  have at96 : packedPoint P rfl table 96=((P.exteriorBucket .remainder 2).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=96 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (96:ℕ)≠0),dite_eq_right none]
    rfl
  have at11 : packedPoint P rfl table 11=P.scalar 11 := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=11 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (11:ℕ)≠0),dite_eq_right none]
    rfl
  simp only [at526,at527,at536,at537,at538,at539,at540,at541,at542,at543,at544,at528,at550,at551,at552,at553,at554,at555,at529,at556,at557,at558,at559,at560,at561,at562,at563,at530,at531,at532,at533,at534,at535,at145,at146,at155,at156,at157,at158,at164,at147,at165,at166,at167,at168,at169,at170,at171,at172,at173,at174,at148,at175,at176,at177,at178,at179,at180,at149,at150,at151,at152,at153,at154,at333,at334,at343,at344,at345,at346,at347,at348,at349,at350,at351,at352,at335,at358,at359,at360,at361,at362,at336,at363,at364,at365,at366,at367,at368,at369,at370,at371,at337,at338,at339,at340,at341,at342,at690,at691,at700,at701,at702,at703,at704,at705,at706,at707,at708,at709,at692,at710,at693,at694,at695,at696,at697,at698,at699,at307,at308,at317,at318,at319,at320,at321,at322,at323,at324,at325,at326,at309,at327,at328,at310,at311,at312,at313,at314,at315,at316,at498,at499,at508,at509,at510,at511,at512,at513,at514,at515,at516,at517,at500,at518,at519,at520,at501,at502,at503,at504,at505,at506,at507,at714,at332,at524,at143,at8,at14,at15,at24,at25,at26,at27,at28,at29,at30,at31,at32,at33,at16,at34,at35,at41,at42,at43,at17,at44,at45,at46,at47,at48,at49,at50,at51,at52,at53,at18,at54,at19,at20,at21,at22,at23,at109,at110,at119,at120,at121,at122,at123,at124,at125,at126,at127,at128,at111,at129,at130,at131,at132,at133,at134,at135,at136,at137,at138,at112,at139,at140,at113,at114,at115,at116,at117,at118,at599,at593,at587,at617,at611,at605,at635,at629,at623,at653,at647,at641,at671,at665,at659,at689,at683,at677,at581,at575,at569,at216,at210,at204,at234,at228,at222,at198,at192,at186,at252,at246,at240,at270,at264,at258,at288,at282,at276,at306,at300,at294,at407,at401,at395,at425,at419,at413,at389,at383,at377,at443,at437,at431,at461,at455,at449,at479,at473,at467,at497,at491,at485,at72,at90,at108,at66,at84,at102,at60,at78,at96,at11]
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
  try simp only [knownExt0leading,knownExt0middle,knownExt0order,knownExt1leading,knownExt1middle,knownExt1order,knownExt2leading,knownExt2middle,knownExt2order,knownExt3leading,knownExt3middle,knownExt3order,knownExt4leading,knownExt4middle,knownExt4order,knownExt5leading,knownExt5middle,knownExt5order,knownExt6leading,knownExt6middle,knownExt6order,knownExt7leading,knownExt7middle,knownExt7order,knownExt8leading,knownExt8middle,knownExt8order,knownExt9leading,knownExt9middle,knownExt9order,knownExt10leading,knownExt10middle,knownExt10order,knownExt11leading,knownExt11middle,knownExt11order,knownExt12leading,knownExt12middle,knownExt12order,knownExt13leading,knownExt13middle,knownExt13order,knownExt14leading,knownExt14middle,knownExt14order,knownExt15leading,knownExt15middle,knownExt15order,knownExt16leading,knownExt16middle,knownExt16order,knownExt17leading,knownExt17middle,knownExt17order,knownExt18leading,knownExt18middle,knownExt18order,knownExt19leading,knownExt19middle,knownExt19order,knownExt20leading,knownExt20middle,knownExt20order,knownExt21leading,knownExt21middle,knownExt21order,knownExt22leading,knownExt22middle,knownExt22order,knownExt23leading,knownExt23middle,knownExt23order,knownExt24leading,knownExt24middle,knownExt24order,knownExt25leading,knownExt25middle,knownExt25order,knownExt26leading,knownExt26middle,knownExt26order,knownExt27leading,knownExt27middle,knownExt27order,knownExt28leading,knownExt28middle,knownExt28order,knownExt29leading,knownExt29middle,knownExt29order,knownExt30leading,knownExt30middle,knownExt30order,knownExt31leading,knownExt31middle,knownExt31order,knownExt32leading,knownExt32middle,knownExt32order,knownExt33leading,knownExt33middle,knownExt33order,knownExt34leading,knownExt34middle,knownExt34order,knownExt35leading,knownExt35middle,knownExt35order,knownExt36leading,knownExt36middle,knownExt36order,knownExt37leading,knownExt37middle,knownExt37order,knownExt38leading,knownExt38middle,knownExt38order,knownExt39leading,knownExt39middle,knownExt39order,knownExt40leading,knownExt40middle,knownExt40order,knownH0leading,knownH0middle,knownH0order,knownH1leading,knownH1middle,knownH1order,knownH2leading,knownH2middle,knownH2order,knownH3leading,knownH3middle,knownH3order,knownH4leading,knownH4middle,knownH4order,knownH5leading,knownH5middle,knownH5order,knownH6leading,knownH6middle,knownH6order,knownH7leading,knownH7middle,knownH7order,knownH8leading,knownH8middle,knownH8order,knownH9leading,knownH9middle,knownH9order,knownH10leading,knownH10middle,knownH10order,knownH11leading,knownH11middle,knownH11order,knownH12leading,knownH12middle,knownH12order,knownH13leading,knownH13middle,knownH13order,knownH14leading,knownH14middle,knownH14order,knownH15leading,knownH15middle,knownH15order,knownH16leading,knownH16middle,knownH16order,knownH17leading,knownH17middle,knownH17order,knownH18leading,knownH18middle,knownH18order,knownH19leading,knownH19middle,knownH19order,knownH20leading,knownH20middle,knownH20order,knownH21leading,knownH21middle,knownH21order,knownH22leading,knownH22middle,knownH22order,knownH23leading,knownH23middle,knownH23order,knownH24leading,knownH24middle,knownH24order,knownH25leading,knownH25middle,knownH25order,knownH26leading,knownH26middle,knownH26order,knownH27leading,knownH27middle,knownH27order,knownH28leading,knownH28middle,knownH28order,knownH29leading,knownH29middle,knownH29order,knownH30leading,knownH30middle,knownH30order,knownH31leading,knownH31middle,knownH31order,knownH32leading,knownH32middle,knownH32order,knownH33leading,knownH33middle,knownH33order,knownH34leading,knownH34middle,knownH34order,knownH35leading,knownH35middle,knownH35order,knownT0leading,knownT0middle,knownT0order,knownT1leading,knownT1middle,knownT1order,knownT2leading,knownT2middle,knownT2order,knownT3leading,knownT3middle,knownT3order,knownT4leading,knownT4middle,knownT4order,knownT5leading,knownT5middle,knownT5order,knownT6leading,knownT6middle,knownT6order,knownT7leading,knownT7middle,knownT7order,knownT8leading,knownT8middle,knownT8order,knownT9leading,knownT9middle,knownT9order,knownT10leading,knownT10middle,knownT10order,knownT11leading,knownT11middle,knownT11order,knownT12leading,knownT12middle,knownT12order,knownT13leading,knownT13middle,knownT13order,knownT14leading,knownT14middle,knownT14order,knownT15leading,knownT15middle,knownT15order,knownT16leading,knownT16middle,knownT16order,knownT17leading,knownT17middle,knownT17order,knownT18leading,knownT18middle,knownT18order,knownT19leading,knownT19middle,knownT19order,knownT20leading,knownT20middle,knownT20order,knownT21leading,knownT21middle,knownT21order,knownT22leading,knownT22middle,knownT22order,knownT23leading,knownT23middle,knownT23order,knownT24leading,knownT24middle,knownT24order,knownT25leading,knownT25middle,knownT25order,knownT26leading,knownT26middle,knownT26order,knownT27leading,knownT27middle,knownT27order,knownT28leading,knownT28middle,knownT28order,knownT29leading,knownT29middle,knownT29order,knownT30leading,knownT30middle,knownT30order,knownT31leading,knownT31middle,knownT31order,knownT32leading,knownT32middle,knownT32order,knownT33leading,knownT33middle,knownT33order,knownT34leading,knownT34middle,knownT34order,knownT35leading,knownT35middle,knownT35order,knownT36leading,knownT36middle,knownT36order,knownT37leading,knownT37middle,knownT37order,knownT38leading,knownT38middle,knownT38order,knownB0leading,knownB0middle,knownB0order,knownB1leading,knownB1middle,knownB1order,knownB2leading,knownB2middle,knownB2order,knownB3leading,knownB3middle,knownB3order,knownB4leading,knownB4middle,knownB4order,knownB5leading,knownB5middle,knownB5order,knownB6leading,knownB6middle,knownB6order,knownB7leading,knownB7middle,knownB7order,knownB8leading,knownB8middle,knownB8order,knownB9leading,knownB9middle,knownB9order,knownB10leading,knownB10middle,knownB10order,knownB11leading,knownB11middle,knownB11order,knownB12leading,knownB12middle,knownB12order,knownB13leading,knownB13middle,knownB13order,knownB14leading,knownB14middle,knownB14order,knownB15leading,knownB15middle,knownB15order,knownB16leading,knownB16middle,knownB16order,knownB17leading,knownB17middle,knownB17order,knownB18leading,knownB18middle,knownB18order,knownB19leading,knownB19middle,knownB19order,knownB20leading,knownB20middle,knownB20order,knownB21leading,knownB21middle,knownB21order,knownB22leading,knownB22middle,knownB22order,knownB23leading,knownB23middle,knownB23order,knownB24leading,knownB24middle,knownB24order,knownB25leading,knownB25middle,knownB25order,knownB26leading,knownB26middle,knownB26order,knownB27leading,knownB27middle,knownB27order,knownB28leading,knownB28middle,knownB28order,knownB29leading,knownB29middle,knownB29order,knownB30leading,knownB30middle,knownB30order,knownB31leading,knownB31middle,knownB31order,knownB32leading,knownB32middle,knownB32order,knownB33leading,knownB33middle,knownB33order,knownB34leading,knownB34middle,knownB34order,knownB35leading,knownB35middle,knownB35order,knownB36leading,knownB36middle,knownB36order,knownB37leading,knownB37middle,knownB37order,j0PaletteOrder0,j0PaletteOrder1,j0PaletteOrder2,j0PaletteOrder3,j0PaletteOrder4,j0PaletteOrder5,j0PaletteOrder6,j0PaletteOrder7,j0PaletteOrder8,j0PaletteOrder9,j0PaletteOrder10,j0PaletteOrder11,j0PaletteOrder12,j0PaletteOrder13,j0PaletteOrder14,j0PaletteOrder15,j0PaletteOrder16,j0PaletteOrder17,j0PaletteOrder18,j0PaletteOrder19,j0PaletteOrder20,j0PaletteOrder21,j0PaletteOrder22,j0PaletteOrder23,j0PaletteOrder24,j0PaletteOrder25,j0PaletteOrder26,j0PaletteOrder27,j0PaletteOrder28,j0PaletteOrder29,j0PaletteOrder30,j0PaletteOrder31,j0PaletteRho32,j0PaletteRho33,j0PaletteRho34,j0PaletteRho35,j0PaletteRho36,j0PaletteRho37,j0PaletteRho38,j0PaletteRho39,j0PaletteRho40,j0PaletteRho41,j0PaletteRho42,j0PaletteRho43,j0PaletteRho44,j0PaletteRho45,j0PaletteRho46,j0PaletteRho47,j0PaletteRho48,j0PaletteRho49,j0PaletteRho50,j0PaletteRho51,j0PaletteRho52,j0PaletteRho53,j0PaletteRho54,j0PaletteRho55,j0PaletteRho56,j0PaletteRho57,j0PaletteRho58,j0PaletteRho59,j0PaletteRho60,j0PaletteRho61,j0PaletteRho62,j0PaletteRho63,j0PaletteRho64,j0PaletteRho65,j0PaletteRho66,j0PaletteRho67,j0PaletteRho68,j0PaletteRho69,j0PaletteRho70,j0PaletteRho71,j0PaletteRho72,j0PaletteRho73,j0PaletteRho74,j0PaletteRho75,j0PaletteRho76,j0PaletteRho77,j0PaletteRho78,j0PaletteRho79,j0PaletteRho80,j0PaletteRho81,j0PaletteRho82,j0PaletteRho83,j0PaletteRho84,j0PaletteRho85,j0PaletteRho86,j0PaletteRho87,j0PaletteRho88,j0PaletteRho89,j0PaletteRho90,j0PaletteRho91,j0PaletteRho92,j0PaletteRho93,j0PaletteRho94,j0PaletteRho95,j0PaletteRho96,j0PaletteRho97] at budget
  try simp only [ordinalExt,ordinalH,ordinalT,ordinalB] at budget
  norm_num [AggregateWeights.measure,nodeShift,PositiveLedger.evenOrder,positiveRootBucketAt] at budget
  push_cast at budget
  linarith only [budget]
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint2
